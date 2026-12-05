module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Bender, Aum Desai, Jialin He, Oliver
   Thompson, Pramithas Upreti, "Dynamic Pricing Algorithms for Online Set Cover",
   arXiv:2409.15094, https://arxiv.org/abs/2409.15094. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_15094.Defs
import Cslib.Foundations.Relation.Basic
import CslibFrontier.Foundations.Relation.Acyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence of Monotonicity and Priceability via PATHPRICE (Section 3)

This module formalizes Section 3 of
*Dynamic Pricing Algorithms for Online Set Cover* (`arXiv:2409.15094`):

* **Lemma 2** (`lemma_pricing_implies_monotone`): every pricing scheme mimicking an assignment
  scheme induces an acyclic preference graph (and similarly under consistent tie-breaking,
  `lemma_pricing_with_tiebreak_implies_monotone`).
* Directed paths and exact longest-path lengths (`longestPathLen`) in finite acyclic `Digraph`s.
* **Definitions of `NextPath` and `PathPrice`** (`nextPath`, `pathPriceLength`,
  `pathPriceSurcharge`, `pathPriceDynamicPricing`), implementing the exact iterative
  longest-path extraction and edge-deletion algorithm from Section 3.
* **Lemma 3** (`lemma_pathPrice_longestPath`, `lemma_pathPrice_length_of_incident`): `PathPrice`
  computes the exact longest directed path length stemming from every vertex of an acyclic
  preference graph.
* **Lemma 4** (`lemma_pathPrice_mimics`): the nonnegative surcharges produced by `PathPrice`
  yield prices that strictly mimic any monotone assignment scheme.
* **Theorem 2** (`theorem_priceable_iff_monotone`): a deterministic online algorithm for OSC is
  priceable if and only if it is monotone.
-/

public section

namespace Papers.arxiv_2409_15094

universe u v

/-! ### Lemma 2: Every pricing scheme induces a monotone assignment scheme -/

section Lemma2

variable {X : Type u} {ι : Type v} [Fintype ι] {I : OSCInstance X ι} {active : Set X}

/-- **Lemma 2** (Section 3): Every pricing scheme that mimics an assignment scheme `A` induces a
monotone assignment scheme (acyclic preference graph). -/
theorem lemma_pricing_implies_monotone {π : ι → ℝ} {A : AssignmentScheme I active}
    (h : Mimics π A) : A.IsMonotone := by
  rw [AssignmentScheme.isMonotone_iff]
  have hdec : ∀ S T : ι, (preferenceGraph A).Adj S T → π T < π S := by
    intro S T hadj
    rw [preferenceGraph_adj_iff] at hadj
    obtain ⟨hne, η, hη, hS, _, hassign⟩ := hadj
    rw [← hassign]
    exact (mimics_iff π A).1 h η hη S hS (hassign ▸ hne)
  have htrans : ∀ S T : ι, Relation.TransGen (preferenceGraph A).Adj S T → π T < π S := by
    intro S T htr
    induction htr with
    | single hadj => exact hdec _ _ hadj
    | tail _ hadj ih => exact (hdec _ _ hadj).trans ih
  exact ⟨fun S hloop ↦ lt_irrefl (π S) (htrans S S hloop)⟩

/-- Variant of Lemma 2 under fixed linear-order tie-breaking: if every active element `η` selects
the unique lexicographic minimizer of `(π S, S)` over `𝒮_η`, the assignment scheme is monotone. -/
theorem lemma_pricing_with_tiebreak_implies_monotone [LinearOrder ι]
    {π : ι → ℝ} {A : AssignmentScheme I active}
    (h : ∀ η ∈ active, ∀ i : ι, η ∈ I.sets i → i ≠ A.assign η →
      π (A.assign η) < π i ∨ (π (A.assign η) = π i ∧ A.assign η < i)) :
    A.IsMonotone := by
  rw [AssignmentScheme.isMonotone_iff]
  let ltRel : ι → ι → Prop := fun T S ↦ π T < π S ∨ (π T = π S ∧ T < S)
  have hlt_trans : ∀ {a b c : ι}, ltRel a b → ltRel b c → ltRel a c := by
    intro a b c hab hbc
    rcases hab with h1 | ⟨heq1, hlt1⟩ <;> rcases hbc with h2 | ⟨heq2, hlt2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (heq2 ▸ h1)
    · exact Or.inl (heq1.symm ▸ h2)
    · exact Or.inr ⟨heq1.trans heq2, hlt1.trans hlt2⟩
  have hdec : ∀ S T : ι, (preferenceGraph A).Adj S T → ltRel T S := by
    intro S T hadj
    rw [preferenceGraph_adj_iff] at hadj
    obtain ⟨hne, η, hη, hS, _, hassign⟩ := hadj
    rw [← hassign]
    exact h η hη S hS (hassign ▸ hne)
  have htrans : ∀ S T : ι, Relation.TransGen (preferenceGraph A).Adj S T → ltRel T S := by
    intro S T htr
    induction htr with
    | single hadj => exact hdec _ _ hadj
    | tail _ hadj ih => exact hlt_trans (hdec _ _ hadj) ih
  refine ⟨fun S hloop ↦ ?_⟩
  rcases htrans S S hloop with hlt | ⟨_, hlt⟩
  · exact lt_irrefl _ hlt
  · exact lt_irrefl _ hlt

/-- Every priceable online algorithm is monotone. -/
theorem OnlineAlgorithm.isMonotone_of_isPriceable {alg : OnlineAlgorithm I}
    (h : alg.IsPriceable) : alg.IsMonotone := by
  rw [OnlineAlgorithm.isPriceable_iff] at h
  obtain ⟨dp, hdp⟩ := h
  rw [OnlineAlgorithm.isMonotone_iff]
  intro hist
  exact lemma_pricing_implies_monotone ((dp.mimicsAlg_iff alg).1 hdp hist)

end Lemma2

/-! ### Directed paths and longest-path lengths in finite acyclic digraphs -/

section DirectedPathsBasic

variable {ι : Type v}

/-- A directed path in a digraph `G` is a nonempty list of vertices whose consecutive pairs are
directed edges of `G`. -/
def IsDirectedPath (G : Digraph ι) (p : List ι) : Prop :=
  p ≠ [] ∧ p.IsChain G.Adj

/-- Characterization of `IsDirectedPath`. -/
theorem isDirectedPath_iff (G : Digraph ι) (p : List ι) :
    IsDirectedPath G p ↔ p ≠ [] ∧ p.IsChain G.Adj := by
  rfl

/-- A singleton vertex is a directed path. -/
theorem isDirectedPath_singleton (G : Digraph ι) (v : ι) : IsDirectedPath G [v] :=
  ⟨List.cons_ne_nil v [], List.isChain_singleton v⟩

/-- Prepending a vertex with a directed edge to the head of a directed path yields a directed
path. -/
theorem isDirectedPath_cons {G : Digraph ι} {u v : ι} {rest : List ι}
    (huv : G.Adj u v) (hp : IsDirectedPath G (v :: rest)) :
    IsDirectedPath G (u :: v :: rest) :=
  ⟨List.cons_ne_nil u _, List.isChain_cons_cons.2 ⟨huv, hp.2⟩⟩

/-- Subgraph monotonicity for directed paths. -/
theorem IsDirectedPath.mono {G₁ G₂ : Digraph ι} (h : G₁ ≤ G₂) {p : List ι}
    (hp : IsDirectedPath G₁ p) : IsDirectedPath G₂ p :=
  ⟨hp.1, hp.2.imp (fun _ _ hadj ↦ h hadj)⟩

/-- Any vertex appearing after the head of a directed chain is reachable via `TransGen`. -/
private theorem transGen_of_isChain_cons {G : Digraph ι} {a : ι} {l : List ι}
    (hch : (a :: l).IsChain G.Adj) {b : ι} (hb : b ∈ l) :
    Relation.TransGen G.Adj a b := by
  induction l generalizing a with
  | nil => simp at hb
  | cons c rest ih =>
    rw [List.isChain_cons_cons] at hch
    rw [List.mem_cons] at hb
    rcases hb with rfl | hmem
    · exact Relation.TransGen.single hch.1
    · exact Relation.TransGen.head hch.1 (ih hch.2 hmem)

private theorem nodup_of_isChain {G : Digraph ι} (hA : Relation.Acyclic G.Adj) {p : List ι}
    (hch : p.IsChain G.Adj) : p.Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons]
    refine ⟨fun ha ↦ hA.irrefl a (transGen_of_isChain_cons hch ha), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons b rest =>
      rw [List.isChain_cons_cons] at hch
      exact ih hch.2

/-- Every directed path in an acyclic digraph has no repeated vertices. -/
theorem IsDirectedPath.nodup {G : Digraph ι} (hA : Relation.Acyclic G.Adj) {p : List ι}
    (hp : IsDirectedPath G p) : p.Nodup :=
  nodup_of_isChain hA hp.2

/-- Every directed path in a finite acyclic digraph has length at most `Fintype.card ι`. -/
theorem IsDirectedPath.length_le_card [Fintype ι] {G : Digraph ι} (hA : Relation.Acyclic G.Adj)
    {p : List ι} (hp : IsDirectedPath G p) : p.length ≤ Fintype.card ι :=
  (hp.nodup hA).length_le_card

/-- If `pref ++ v :: rest` is a directed chain and `v :: q` is a directed chain, then replacing
the suffix `v :: rest` with `v :: q` preserves the directed-chain property. -/
private theorem isChain_append_replace {G : Digraph ι} {pref rest q : List ι} {v : ι}
    (h1 : (pref ++ v :: rest).IsChain G.Adj) (h2 : (v :: q).IsChain G.Adj) :
    (pref ++ v :: q).IsChain G.Adj := by
  induction pref with
  | nil => exact h2
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons_append] at h1 ⊢
      rw [List.isChain_cons_cons] at h1 ⊢
      exact ⟨h1.1, h2⟩
    | cons b l' =>
      simp only [List.cons_append] at h1 ⊢
      rw [List.isChain_cons_cons] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩

private theorem isChain_suffix {G : Digraph ι} {pref suf : List ι}
    (hch : (pref ++ suf).IsChain G.Adj) : suf.IsChain G.Adj := by
  induction pref with
  | nil => exact hch
  | cons a l ih =>
    cases l with
    | nil =>
      cases suf with
      | nil => exact List.isChain_nil
      | cons b rest =>
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch
        exact hch.2
    | cons b l' =>
      simp only [List.cons_append, List.isChain_cons_cons] at hch
      exact ih hch.2

/-- Any nonempty suffix of a directed path is a directed path. -/
private theorem isDirectedPath_suffix {G : Digraph ι} {pref suf : List ι}
    (hp : IsDirectedPath G (pref ++ suf)) (hsuf : suf ≠ []) :
    IsDirectedPath G suf :=
  ⟨hsuf, isChain_suffix hp.2⟩

/-- The length (in number of edges) of the longest directed path starting at vertex `v` in `G`. -/
noncomputable def longestPathLen (G : Digraph ι) (v : ι) : ℕ :=
  sSup {k : ℕ | ∃ p : List ι, IsDirectedPath G p ∧ p.head? = some v ∧ p.length = k + 1}

private theorem longestPathLen_set_nonempty (G : Digraph ι) (v : ι) :
    {k : ℕ | ∃ p : List ι, IsDirectedPath G p ∧ p.head? = some v ∧ p.length = k + 1}.Nonempty :=
  ⟨0, [v], isDirectedPath_singleton G v, rfl, rfl⟩

end DirectedPathsBasic

section DirectedPathsFinite

variable {ι : Type v} [Finite ι]

private theorem longestPathLen_set_bddAbove {G : Digraph ι} (hA : Relation.Acyclic G.Adj) (v : ι) :
    BddAbove
      {k : ℕ | ∃ p : List ι, IsDirectedPath G p ∧ p.head? = some v ∧ p.length = k + 1} := by
  have := Fintype.ofFinite ι
  refine ⟨Fintype.card ι, ?_⟩
  rintro k ⟨p, hp, _, hlen⟩
  have hle := hp.length_le_card hA
  omega

/-- Every directed path starting at `v` has at most `longestPathLen G v` edges. -/
theorem length_sub_one_le_longestPathLen {G : Digraph ι} (hA : Relation.Acyclic G.Adj)
    {v : ι} {p : List ι} (hp : IsDirectedPath G p) (hhead : p.head? = some v) :
    p.length - 1 ≤ longestPathLen G v := by
  apply le_csSup (longestPathLen_set_bddAbove hA v)
  refine ⟨p, hp, hhead, ?_⟩
  have hpos : 1 ≤ p.length := List.length_pos_of_ne_nil hp.1
  omega

/-- For every vertex `v` in a finite acyclic digraph `G`, there exists a directed path starting
at `v` of edge-length `longestPathLen G v`. -/
theorem exists_longestPath {G : Digraph ι} (hA : Relation.Acyclic G.Adj) (v : ι) :
    ∃ p : List ι, IsDirectedPath G p ∧ p.head? = some v ∧ p.length = longestPathLen G v + 1 :=
  Nat.sSup_mem (longestPathLen_set_nonempty G v) (longestPathLen_set_bddAbove hA v)

/-- Along any edge `u → v` in an acyclic digraph, `longestPathLen G v + 1 ≤ longestPathLen G u`. -/
theorem longestPathLen_succ_le_of_adj {G : Digraph ι} (hA : Relation.Acyclic G.Adj)
    {u v : ι} (hadj : G.Adj u v) :
    longestPathLen G v + 1 ≤ longestPathLen G u := by
  obtain ⟨p, hp, hhead, hlen⟩ := exists_longestPath hA v
  cases p with
  | nil => exact (hp.1 rfl).elim
  | cons w rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hup : IsDirectedPath G (u :: w :: rest) := isDirectedPath_cons hadj hp
    have hle := length_sub_one_le_longestPathLen hA hup rfl
    simp only [List.length_cons] at hle hlen
    omega

/-- Along any edge `u → v` in an acyclic digraph, `longestPathLen G v < longestPathLen G u`. -/
theorem longestPathLen_lt_of_adj {G : Digraph ι} (hA : Relation.Acyclic G.Adj)
    {u v : ι} (hadj : G.Adj u v) :
    longestPathLen G v < longestPathLen G u :=
  Nat.lt_of_succ_le (longestPathLen_succ_le_of_adj hA hadj)

/-- A vertex with no outgoing edges has `longestPathLen G v = 0`. -/
theorem longestPathLen_eq_zero_of_no_out {G : Digraph ι} (hA : Relation.Acyclic G.Adj)
    {v : ι} (hno : ∀ w : ι, ¬ G.Adj v w) :
    longestPathLen G v = 0 := by
  obtain ⟨p, hp, hhead, hlen⟩ := exists_longestPath hA v
  cases p with
  | nil => exact (hp.1 rfl).elim
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.length_singleton] at hlen
      omega
    | cons b rest' =>
      have hadj : G.Adj a b := (List.isChain_cons_cons.1 hp.2).1
      exact (hno b hadj).elim

/-- Any suffix of a longest directed path from `v` is itself a longest directed path from its
starting vertex. -/
private theorem suffix_eq_longestPathLen {G : Digraph ι} (hA : Relation.Acyclic G.Adj)
    {v u : ι} {pref rest : List ι}
    (hp : IsDirectedPath G (pref ++ u :: rest))
    (hhead : (pref ++ u :: rest).head? = some v)
    (hlen : (pref ++ u :: rest).length = longestPathLen G v + 1) :
    rest.length = longestPathLen G u := by
  have hsuf : IsDirectedPath G (u :: rest) :=
    isDirectedPath_suffix hp (List.cons_ne_nil u rest)
  apply le_antisymm
  · have hle := length_sub_one_le_longestPathLen hA hsuf rfl
    simpa only [List.length_cons, Nat.add_sub_cancel] using hle
  · obtain ⟨q, hq, hqhead, hqlen⟩ := exists_longestPath hA u
    cases q with
    | nil => exact (hq.1 rfl).elim
    | cons w qrest =>
      simp only [List.head?_cons, Option.some.injEq] at hqhead
      subst hqhead
      have hnew : IsDirectedPath G (pref ++ w :: qrest) := by
        refine ⟨by simp, isChain_append_replace hp.2 hq.2⟩
      have hnewHead : (pref ++ w :: qrest).head? = some v := by
        cases pref with
        | nil =>
          simp only [List.nil_append, List.head?_cons] at hhead ⊢
          exact hhead
        | cons a l =>
          simp only [List.cons_append, List.head?_cons] at hhead ⊢
          exact hhead
      have hle := length_sub_one_le_longestPathLen hA hnew hnewHead
      simp only [List.length_append, List.length_cons] at hle hlen hqlen
      omega

end DirectedPathsFinite

/-! ### `NextPath` and `PathPrice` (Section 3, Definitions 3–4 and Lemmas 3–4) -/

section PathPriceHelpers

variable {ι : Type v}

/-- The path score used by `NextPath`: `(# of vertices in p) + (l v).getD 0`, where `v` is the
last vertex of `p` and `none` (`NaN`) evaluates to `0` (Section 3, Definition 3). -/
def pathScore (l : ι → Option ℕ) (p : List ι) : ℕ :=
  p.length + (p.getLast?.bind l).getD 0

/-- Specification of `NextPath(G, l)` (Section 3, Definition 3): a directed path `p` in `G` with
at least one edge (`2 ≤ p.length`) maximizing `pathScore l`. -/
def IsNextPath (G : Digraph ι) (l : ι → Option ℕ) (p : List ι) : Prop :=
  IsDirectedPath G p ∧ 2 ≤ p.length ∧
    ∀ q : List ι, IsDirectedPath G q → 2 ≤ q.length → pathScore l q ≤ pathScore l p

/-- Backwards length update along a path `p = [v_1, ..., v_k]` as in lines 10–14 of `PathPrice`
(Section 3, Definition 4): initializes `l(v_k) := 0` if unset (`none`), and for `i = k - 1, ..., 1`
sets `l(v_i) := l(v_{i+1}) + 1` whenever `l(v_i)` is unset (`none`). -/
noncomputable def updateLengths (l : ι → Option ℕ) : List ι → ι → Option ℕ
  | [] => l
  | [v] => fun u ↦ by
      classical
      exact if u = v then some ((l v).getD 0) else l u
  | v :: w :: rest =>
      let l' := updateLengths l (w :: rest)
      fun u ↦ by
        classical
        exact if u = v then
          match l v with
          | some x => some x
          | none => some ((l' w).getD 0 + 1)
        else
          l' u

private theorem updateLengths_isSome_of_mem (l : ι → Option ℕ) (p : List ι) {u : ι}
    (hu : u ∈ p) : (updateLengths l p u).isSome := by
  induction p with
  | nil => simp at hu
  | cons a rest ih =>
    cases rest with
    | nil =>
      have hEq : u = a := by simpa using hu
      subst hEq
      unfold updateLengths
      simp
    | cons b rest' =>
      unfold updateLengths
      by_cases hEq : u = a
      · subst hEq
        simp only [↓reduceIte]
        cases l u <;> simp
      · simp only [hEq, ↓reduceIte]
        have hmem : u ∈ b :: rest' := by
          rcases List.mem_cons.1 hu with rfl | h
          · exact (hEq rfl).elim
          · exact h
        exact ih hmem

private theorem updateLengths_eq_of_isSome (l : ι → Option ℕ) (p : List ι) {u : ι} {n : ℕ}
    (h : l u = some n) : updateLengths l p u = some n := by
  induction p with
  | nil => exact h
  | cons a rest ih =>
    cases rest with
    | nil =>
      unfold updateLengths
      by_cases hEq : u = a
      · subst hEq; simp [h]
      · simp [hEq, h]
    | cons b rest' =>
      unfold updateLengths
      by_cases hEq : u = a
      · subst hEq; simp [h]
      · simp [hEq, ih]

/-- Predicate expressing that `(u, v)` occurs as a consecutive directed edge along path `p`. -/
def hasConsecEdge : List ι → ι → ι → Prop
  | [], _, _ => False
  | [_], _, _ => False
  | a :: b :: rest, u, v => (a = u ∧ b = v) ∨ hasConsecEdge (b :: rest) u v

private theorem hasConsecEdge_mem {p : List ι} {u v : ι} (h : hasConsecEdge p u v) :
    u ∈ p ∧ v ∈ p := by
  induction p with
  | nil => exact h.elim
  | cons a rest ih =>
    cases rest with
    | nil => exact h.elim
    | cons b rest' =>
      rcases h with ⟨rfl, rfl⟩ | h'
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · obtain ⟨hu, hv⟩ := ih h'
        exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩

/-- Delete all consecutive edges along path `p` from digraph `G` (line 15 of `PathPrice`). -/
def deletePathEdges (G : Digraph ι) (p : List ι) : Digraph ι where
  Adj u v := G.Adj u v ∧ ¬ hasConsecEdge p u v

private theorem deletePathEdges_le (G : Digraph ι) (p : List ι) :
    deletePathEdges G p ≤ G :=
  fun _ _ h ↦ h.1

end PathPriceHelpers

section PathPriceAlg

variable {ι : Type v} [Finite ι]

/-- Whenever a finite acyclic digraph `G` has at least one edge, `NextPath(G, l)` exists. -/
theorem exists_isNextPath {G : Digraph ι} (hA : Relation.Acyclic G.Adj)
    (hE : ∃ u v : ι, G.Adj u v) (l : ι → Option ℕ) :
    ∃ p : List ι, IsNextPath G l p := by
  have := Fintype.ofFinite ι
  let S : Set ℕ :=
    {s : ℕ | ∃ p : List ι, IsDirectedPath G p ∧ 2 ≤ p.length ∧ pathScore l p = s}
  have hne : S.Nonempty := by
    obtain ⟨u, v, huv⟩ := hE
    refine ⟨pathScore l [u, v], [u, v], ?_, le_rfl, rfl⟩
    exact isDirectedPath_cons huv (isDirectedPath_singleton G v)
  have hbdd : BddAbove S := by
    refine ⟨Fintype.card ι + ∑ w : ι, (l w).getD 0, ?_⟩
    rintro s ⟨p, hp, _, rfl⟩
    have h1 : p.length ≤ Fintype.card ι := hp.length_le_card hA
    have h2 : (p.getLast?.bind l).getD 0 ≤ ∑ w : ι, (l w).getD 0 := by
      cases hlast : p.getLast? with
      | none => simp
      | some w =>
        simp only [Option.bind_some]
        exact Finset.single_le_sum (f := fun x : ι ↦ (l x).getD 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
    exact Nat.add_le_add h1 h2
  obtain ⟨p, hp, hlen, hscore⟩ := Nat.sSup_mem hne hbdd
  refine ⟨p, hp, hlen, fun q hq hqlen ↦ ?_⟩
  rw [hscore]
  exact le_csSup hbdd ⟨q, hq, hqlen, rfl⟩

/-- **`NextPath`** (Section 3, Definition 3): returns a directed path in `G` of at least one edge
maximizing `(# of vertices) + (l (last v)).getD 0`. -/
noncomputable def nextPath (G : Digraph ι) (hA : Relation.Acyclic G.Adj)
    (hE : ∃ u v : ι, G.Adj u v) (l : ι → Option ℕ) : List ι :=
  Classical.choose (exists_isNextPath hA hE l)

/-- `nextPath` satisfies `IsNextPath`. -/
theorem nextPath_spec (G : Digraph ι) (hA : Relation.Acyclic G.Adj)
    (hE : ∃ u v : ι, G.Adj u v) (l : ι → Option ℕ) :
    IsNextPath G l (nextPath G hA hE l) :=
  Classical.choose_spec (exists_isNextPath hA hE l)

/-- Number of directed edges in a finite digraph `G`. -/
private noncomputable def edgeCount (G : Digraph ι) : ℕ :=
  Nat.card {e : ι × ι // G.Adj e.1 e.2}

private theorem edgeCount_deletePathEdges_lt {G : Digraph ι} {p : List ι}
    (hp : IsDirectedPath G p) (hlen : 2 ≤ p.length) :
    edgeCount (deletePathEdges G p) < edgeCount G := by
  classical
  have := Fintype.ofFinite ι
  cases p with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b rest' =>
      have hab : G.Adj a b := (List.isChain_cons_cons.1 hp.2).1
      unfold edgeCount
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Fintype.card_subtype]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        exact ⟨Finset.mem_univ e, he.2.1⟩
      · intro hEq
        have hmem : (a, b) ∈ Finset.univ.filter
            (fun e : ι × ι ↦ (deletePathEdges G (a :: b :: rest')).Adj e.1 e.2) := by
          rw [hEq, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hab⟩
        rw [Finset.mem_filter] at hmem
        exact hmem.2.2 (Or.inl ⟨rfl, rfl⟩)

/-- The main while-loop of `PathPrice` (Section 3, Definition 4, lines 7–15): while `G` has
remaining edges, extract `p = NextPath(G, l)`, update lengths backwards along `p`, and delete the
edges of `p` from `G`. -/
noncomputable def pathPriceLoop (G : Digraph ι) (hA : Relation.Acyclic G.Adj)
    (l : ι → Option ℕ) : ι → Option ℕ := by
  classical
  exact if hE : ∃ u v : ι, G.Adj u v then
    let p := nextPath G hA hE l
    let l' := updateLengths l p
    let G' := deletePathEdges G p
    have hA' : Relation.Acyclic G'.Adj := Relation.acyclic_le (deletePathEdges_le G p) hA
    have _hlt : edgeCount G' < edgeCount G :=
      edgeCount_deletePathEdges_lt (nextPath_spec G hA hE l).1 (nextPath_spec G hA hE l).2.1
    pathPriceLoop G' hA' l'
  else
    l
termination_by edgeCount G

/-- The vertex-length map `l : ι → Option ℕ` computed by `PathPrice` on an acyclic digraph `G`,
initialized to `none` (`NaN`) everywhere (Section 3, Definition 4). -/
noncomputable def pathPriceLength (G : Digraph ι) (hA : Relation.Acyclic G.Adj) :
    ι → Option ℕ :=
  pathPriceLoop G hA (fun _ ↦ none)

/-- Loop invariant for `PathPrice` (proof of Lemma 3):
1. Remaining graph `G` is a subgraph of original preference graph `G₀`.
2. Every set vertex length `l v = some n` equals `longestPathLen G₀ v`.
3. Every deleted edge `(u, v)` of `G₀` has both endpoints already assigned a value in `l`. -/
private structure PathPriceInv (G₀ G : Digraph ι) (l : ι → Option ℕ) : Prop where
  sub : G ≤ G₀
  valid : ∀ v n, l v = some n → n = longestPathLen G₀ v
  deleted_set : ∀ u v, G₀.Adj u v → ¬ G.Adj u v → (l u).isSome ∧ (l v).isSome

/-- Key reachability lemma for `PathPrice`: if `l u = none`, then a longest directed path from
`u` in `G₀` has a prefix `r` lying entirely inside the remaining graph `G` whose edge-length plus
terminal label `(r.getLast?.bind l).getD 0` equals `longestPathLen G₀ u`. -/
private theorem exists_remaining_prefix_of_none {G₀ G : Digraph ι}
    (hA₀ : Relation.Acyclic G₀.Adj) {l : ι → Option ℕ} (hInv : PathPriceInv G₀ G l)
    {u : ι} (hu : l u = none) :
    ∃ r : List ι, IsDirectedPath G r ∧ r.head? = some u ∧
      (r.length - 1) + (r.getLast?.bind l).getD 0 = longestPathLen G₀ u := by
  obtain ⟨q, hq, hqhead, hqlen⟩ := exists_longestPath hA₀ u
  cases q with
  | nil => exact (hq.1 rfl).elim
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hqhead
    subst hqhead
    have haux : ∀ (rest : List ι) (a : ι),
        IsDirectedPath G₀ (a :: rest) →
        rest.length = longestPathLen G₀ a →
        l a = none →
        ∃ r : List ι, IsDirectedPath G r ∧ r.head? = some a ∧
          (r.length - 1) + (r.getLast?.bind l).getD 0 = longestPathLen G₀ a := by
      intro rest
      induction rest with
      | nil =>
        intro a _ hlen ha
        refine ⟨[a], isDirectedPath_singleton G a, rfl, ?_⟩
        simp only [List.length_singleton, Nat.sub_self, List.getLast?_singleton, Option.bind_some,
          ha, Option.getD_none, add_zero]
        exact hlen
      | cons b rest' ih =>
        intro a hp hlen ha
        have hab₀ : G₀.Adj a b := (List.isChain_cons_cons.1 hp.2).1
        have hab : G.Adj a b := by
          by_contra hnot
          have hsome := (hInv.deleted_set a b hab₀ hnot).1
          rw [ha] at hsome
          simp at hsome
        have hblen : rest'.length = longestPathLen G₀ b := by
          have hfull : ([a] ++ b :: rest').length = longestPathLen G₀ a + 1 := by
            simpa only [List.singleton_append, List.length_cons] using congrArg (· + 1) hlen
          exact suffix_eq_longestPathLen hA₀ (pref := [a]) (v := a) hp rfl hfull
        have haleneq : longestPathLen G₀ a = longestPathLen G₀ b + 1 := by
          simp only [List.length_cons] at hlen
          omega
        cases hlb : l b with
        | some m =>
          have hm : m = longestPathLen G₀ b := hInv.valid b m hlb
          refine ⟨[a, b], isDirectedPath_cons hab (isDirectedPath_singleton G b), rfl, ?_⟩
          simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel,
            List.getLast?_cons_cons, List.getLast?_singleton, Option.bind_some, hlb,
            Option.getD_some]
          omega
        | none =>
          have hbp : IsDirectedPath G₀ (b :: rest') :=
            isDirectedPath_suffix (pref := [a]) hp (List.cons_ne_nil b rest')
          obtain ⟨r', hr', hr'head, hr'eq⟩ := ih b hbp hblen hlb
          cases r' with
          | nil => exact (hr'.1 rfl).elim
          | cons c r'' =>
            simp only [List.head?_cons, Option.some.injEq] at hr'head
            subst hr'head
            refine ⟨a :: c :: r'', isDirectedPath_cons hab hr', rfl, ?_⟩
            have hlastEq : (a :: c :: r'').getLast? = (c :: r'').getLast? :=
              List.getLast?_cons_cons
            rw [hlastEq]
            simp only [List.length_cons, Nat.add_sub_cancel] at hr'eq ⊢
            omega
    exact haux rest a hq (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hqlen) hu

/-- Upper bound on the terminal contribution of any directed path suffix `w :: rest` in `G` under
a valid length map `l`. -/
private theorem suffix_score_le_longestPathLen {G₀ G : Digraph ι}
    (hA₀ : Relation.Acyclic G₀.Adj) {l : ι → Option ℕ} (hInv : PathPriceInv G₀ G l)
    {w : ι} {rest : List ι} (hp : IsDirectedPath G (w :: rest)) :
    rest.length + ((w :: rest).getLast?.bind l).getD 0 ≤ longestPathLen G₀ w := by
  have hp₀ : IsDirectedPath G₀ (w :: rest) := hp.mono hInv.sub
  have hlast : ∃ z : ι, (w :: rest).getLast? = some z :=
    Option.ne_none_iff_exists'.1 (by simp [List.getLast?_eq_none_iff])
  obtain ⟨z, hz⟩ := hlast
  rw [hz, Option.bind_some]
  cases hlz : l z with
  | none =>
    simp only [Option.getD_none, add_zero]
    have hle := length_sub_one_le_longestPathLen hA₀ hp₀ rfl
    simpa only [List.length_cons, Nat.add_sub_cancel] using hle
  | some d =>
    simp only [Option.getD_some]
    have hd : d = longestPathLen G₀ z := hInv.valid z d hlz
    obtain ⟨q, hq, hqhead, hqlen⟩ := exists_longestPath hA₀ z
    cases q with
    | nil => exact (hq.1 rfl).elim
    | cons z' qrest =>
      simp only [List.head?_cons, Option.some.injEq] at hqhead
      subst hqhead
      have hsplit : (w :: rest).dropLast ++ [z'] = w :: rest := by
        have hlast_eq : (w :: rest).getLast (List.cons_ne_nil w rest) = z' := by
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil w rest)] at hz
          exact Option.some.inj hz
        rw [← hlast_eq]
        exact List.dropLast_append_getLast (List.cons_ne_nil w rest)
      have hcat : IsDirectedPath G₀ ((w :: rest).dropLast ++ z' :: qrest) := by
        refine ⟨by simp, isChain_append_replace (hsplit.symm ▸ hp₀.2) hq.2⟩
      have hcatHead : ((w :: rest).dropLast ++ z' :: qrest).head? = some w := by
        have h1 : ((w :: rest).dropLast ++ [z']).head? = some w := by rw [hsplit]; rfl
        cases hdl : (w :: rest).dropLast with
        | nil => simpa [hdl] using h1
        | cons a l => simpa [hdl] using h1
      have hle := length_sub_one_le_longestPathLen hA₀ hcat hcatHead
      have hlen_dl : (w :: rest).dropLast.length = rest.length := by
        simp [List.length_dropLast]
      simp only [List.length_append, List.length_cons, hlen_dl] at hle hqlen
      omega

/-- One-step soundness of `updateLengths` along a path `p` returned by `NextPath(G, l)` (the
inductive step of Lemma 3). -/
private theorem updateLengths_valid_of_isNextPath {G₀ G : Digraph ι}
    (hA₀ : Relation.Acyclic G₀.Adj) {l : ι → Option ℕ} (hInv : PathPriceInv G₀ G l)
    {p : List ι} (hp : IsNextPath G l p) :
    ∀ v n, updateLengths l p v = some n → n = longestPathLen G₀ v := by
  have hsuf : ∀ (suf pref : List ι), p = pref ++ suf → suf ≠ [] →
      ∀ v n, updateLengths l suf v = some n → n = longestPathLen G₀ v := by
    intro suf
    induction suf with
    | nil => intro _ _ hne; exact (hne rfl).elim
    | cons a rest ih =>
      intro pref hpEq _ v n hval
      cases rest with
      | nil =>
        unfold updateLengths at hval
        by_cases hva : v = a
        · subst hva
          simp only [↓reduceIte, Option.some.injEq] at hval
          cases hla : l v with
          | some x =>
            rw [hla, Option.getD_some] at hval
            exact hval ▸ hInv.valid v x hla
          | none =>
            rw [hla, Option.getD_none] at hval
            rw [← hval]
            symm
            by_contra hpos
            have hgt : 0 < longestPathLen G₀ v := Nat.pos_of_ne_zero hpos
            obtain ⟨r, hr, hrhead, hreq⟩ := exists_remaining_prefix_of_none hA₀ hInv hla
            cases r with
            | nil => exact (hr.1 rfl).elim
            | cons a' r' =>
              simp only [List.head?_cons, Option.some.injEq] at hrhead
              subst hrhead
              have hr'ne : r' ≠ [] := by
                intro hnil
                subst hnil
                simp [hla] at hreq
                omega
              have hnew : IsDirectedPath G (pref ++ a' :: r') := by
                refine ⟨by simp, isChain_append_replace (hpEq ▸ hp.1.2) hr.2⟩
              have hnewLen : 2 ≤ (pref ++ a' :: r').length := by
                cases r' with
                | nil => exact (hr'ne rfl).elim
                | cons _ _ => simp; omega
              have hbound := hp.2.2 (pref ++ a' :: r') hnew hnewLen
              have hlast_new : (pref ++ a' :: r').getLast? = (a' :: r').getLast? :=
                List.getLast?_append_of_ne_nil pref (List.cons_ne_nil a' r')
              have hlast_p : p.getLast? = some a' := by
                rw [hpEq, List.getLast?_append_of_ne_nil pref (List.cons_ne_nil a' [])]
                rfl
              rw [pathScore, pathScore, hlast_new, hlast_p, hpEq] at hbound
              simp only [Option.bind_some, hla, Option.getD_none, add_zero,
                List.length_append, List.length_cons, List.length_nil] at hbound
              simp only [List.length_cons, Nat.add_sub_cancel] at hreq
              omega
        · simp only [hva, ↓reduceIte] at hval
          exact hInv.valid v n hval
      | cons b rest' =>
        have hsplit : p = (pref ++ [a]) ++ (b :: rest') := by
          rw [List.append_assoc, List.singleton_append]
          exact hpEq
        have ih' := ih (pref ++ [a]) hsplit (List.cons_ne_nil b rest')
        unfold updateLengths at hval
        by_cases hva : v = a
        · subst hva
          simp only [↓reduceIte] at hval
          cases hla : l v with
          | some x =>
            rw [hla] at hval
            exact (Option.some.inj hval) ▸ hInv.valid v x hla
          | none =>
            rw [hla, Option.some.injEq] at hval
            have hb_some : (updateLengths l (b :: rest') b).isSome :=
              updateLengths_isSome_of_mem l (b :: rest') List.mem_cons_self
            obtain ⟨mb, hmb⟩ := Option.isSome_iff_exists.1 hb_some
            have hmb_eq : mb = longestPathLen G₀ b := ih' b mb hmb
            rw [hmb, Option.getD_some] at hval
            rw [← hval, hmb_eq]
            have hsub : IsDirectedPath G (v :: b :: rest') :=
              isDirectedPath_suffix (hpEq ▸ hp.1) (List.cons_ne_nil v _)
            have hvb : G.Adj v b := (List.isChain_cons_cons.1 hsub.2).1
            have hvb₀ : G₀.Adj v b := hInv.sub hvb
            apply le_antisymm (longestPathLen_succ_le_of_adj hA₀ hvb₀)
            by_contra hlt
            push Not at hlt
            obtain ⟨r, hr, hrhead, hreq⟩ := exists_remaining_prefix_of_none hA₀ hInv hla
            cases r with
            | nil => exact (hr.1 rfl).elim
            | cons a' r' =>
              simp only [List.head?_cons, Option.some.injEq] at hrhead
              subst hrhead
              have hr'ne : r' ≠ [] := by
                intro hnil
                subst hnil
                simp [hla] at hreq
                omega
              have hnew : IsDirectedPath G (pref ++ a' :: r') := by
                refine ⟨by simp, isChain_append_replace (hpEq ▸ hp.1.2) hr.2⟩
              have hnewLen : 2 ≤ (pref ++ a' :: r').length := by
                cases r' with
                | nil => exact (hr'ne rfl).elim
                | cons _ _ => simp; omega
              have hbound := hp.2.2 (pref ++ a' :: r') hnew hnewLen
              have hlast_new : (pref ++ a' :: r').getLast? = (a' :: r').getLast? :=
                List.getLast?_append_of_ne_nil pref (List.cons_ne_nil a' r')
              have hlast_p : p.getLast? = (b :: rest').getLast? := by
                rw [hsplit]
                exact List.getLast?_append_of_ne_nil (pref ++ [a']) (List.cons_ne_nil b rest')
              have hbp : IsDirectedPath G (b :: rest') :=
                isDirectedPath_suffix (hsplit ▸ hp.1) (List.cons_ne_nil b rest')
              have hsuf_le := suffix_score_le_longestPathLen hA₀ hInv hbp
              rw [pathScore, pathScore, hlast_new, hlast_p, hpEq] at hbound
              simp only [List.length_append, List.length_cons] at hbound
              simp only [List.length_cons, Nat.add_sub_cancel] at hreq
              omega
        · simp only [hva, ↓reduceIte] at hval
          exact ih' v n hval
  exact hsuf p [] (List.nil_append p).symm hp.1.1

/-- Preservation of `PathPriceInv` through the entire `pathPriceLoop` execution. -/
private theorem pathPriceLoop_inv {G₀ G : Digraph ι} (hA₀ : Relation.Acyclic G₀.Adj)
    (hA : Relation.Acyclic G.Adj) {l : ι → Option ℕ} (hInv : PathPriceInv G₀ G l) :
    (∀ v n, pathPriceLoop G hA l v = some n → n = longestPathLen G₀ v) ∧
    (∀ u v, G₀.Adj u v → (pathPriceLoop G hA l u).isSome ∧ (pathPriceLoop G hA l v).isSome) := by
  classical
  unfold pathPriceLoop
  split_ifs with hE
  · set p := nextPath G hA hE l
    let l' := updateLengths l p
    let G' := deletePathEdges G p
    have hA' : Relation.Acyclic G'.Adj := Relation.acyclic_le (deletePathEdges_le G p) hA
    have hp : IsNextPath G l p := nextPath_spec G hA hE l
    have _hlt : edgeCount G' < edgeCount G := edgeCount_deletePathEdges_lt hp.1 hp.2.1
    have hInv' : PathPriceInv G₀ G' l' := by
      refine ⟨(deletePathEdges_le G p).trans hInv.sub,
        updateLengths_valid_of_isNextPath hA₀ hInv hp, ?_⟩
      intro u v huv₀ hnot'
      by_cases huv : G.Adj u v
      · have hconsec : hasConsecEdge p u v := by
          by_contra hnc
          exact hnot' ⟨huv, hnc⟩
        obtain ⟨hu, hv⟩ := hasConsecEdge_mem hconsec
        exact ⟨updateLengths_isSome_of_mem l p hu, updateLengths_isSome_of_mem l p hv⟩
      · obtain ⟨hu, hv⟩ := hInv.deleted_set u v huv₀ huv
        obtain ⟨nu, hnu⟩ := Option.isSome_iff_exists.1 hu
        obtain ⟨nv, hnv⟩ := Option.isSome_iff_exists.1 hv
        exact ⟨by simp only [l', updateLengths_eq_of_isSome l p hnu]; rfl,
          by simp only [l', updateLengths_eq_of_isSome l p hnv]; rfl⟩
    exact pathPriceLoop_inv hA₀ hA' hInv'
  · refine ⟨hInv.valid, fun u v huv₀ ↦ ?_⟩
    have hnot : ¬ G.Adj u v := fun huv ↦ hE ⟨u, v, huv⟩
    exact hInv.deleted_set u v huv₀ hnot
termination_by edgeCount G

/-- **Lemma 3 (incident vertices)** (Section 3): For every vertex `v` incident to at least one
edge of an acyclic preference graph `G`, `PathPrice` sets `l(v) = some (longestPathLen G v)`. -/
theorem lemma_pathPrice_length_of_incident {G : Digraph ι} (hA : Relation.Acyclic G.Adj)
    {v : ι} (hinc : ∃ w : ι, G.Adj v w ∨ G.Adj w v) :
    pathPriceLength G hA v = some (longestPathLen G v) := by
  have hInv0 : PathPriceInv G G (fun _ ↦ none) :=
    ⟨le_rfl, fun _ _ h ↦ by simp at h, fun _ _ h hnot ↦ (hnot h).elim⟩
  obtain ⟨hvalid, hset⟩ := pathPriceLoop_inv hA hA hInv0
  have hsome : (pathPriceLength G hA v).isSome := by
    obtain ⟨w, hvw | hwv⟩ := hinc
    · exact (hset v w hvw).1
    · exact (hset w v hwv).2
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hsome
  rw [hn, hvalid v n hn]

/-- **Lemma 3 (all vertices)** (Section 3): Given an acyclic preference graph `G`, `PathPrice`
evaluates `(pathPriceLength G hA v).getD 0` to `longestPathLen G v` for every vertex `v ∈ G`
(including isolated vertices, whose unset `none`/`NaN` value evaluates to `0`). -/
theorem lemma_pathPrice_longestPath {G : Digraph ι} (hA : Relation.Acyclic G.Adj) (v : ι) :
    (pathPriceLength G hA v).getD 0 = longestPathLen G v := by
  by_cases hinc : ∃ w : ι, G.Adj v w ∨ G.Adj w v
  · rw [lemma_pathPrice_length_of_incident hA hinc, Option.getD_some]
  · have hno : ∀ w : ι, ¬ G.Adj v w := fun w hvw ↦ hinc ⟨w, Or.inl hvw⟩
    rw [longestPathLen_eq_zero_of_no_out hA hno]
    have hInv0 : PathPriceInv G G (fun _ ↦ none) :=
      ⟨le_rfl, fun _ _ h ↦ by simp at h, fun _ _ h hnot ↦ (hnot h).elim⟩
    obtain ⟨hvalid, _⟩ := pathPriceLoop_inv hA hA hInv0
    cases hval : pathPriceLength G hA v with
    | none => rfl
    | some n =>
      rw [Option.getD_some, hvalid v n hval, longestPathLen_eq_zero_of_no_out hA hno]

end PathPriceAlg

/-! ### `PathPrice` Surcharges, Lemma 4, and Theorem 2 -/

section Theorem2

variable {X : Type u} {ι : Type v} [Fintype ι]

/-- **`PathPrice` Surcharge Function** (Section 3, Definition 4, line 18):
`ρ(S_u) = l(u) + (C_max - c_{S_u})`, where `l(u)` is computed by `pathPriceLength` (with `none`
evaluated as `0`). -/
noncomputable def pathPriceSurcharge {I : OSCInstance X ι} {active : Set X}
    (A : AssignmentScheme I active) (hA : A.IsMonotone) (u : ι) : ℝ :=
  ((pathPriceLength (preferenceGraph A) (A.isMonotone_iff.1 hA) u).getD 0 : ℝ) +
    (I.maxCost - I.cost u)

/-- Every surcharge produced by `PathPrice` is nonnegative (`ρ : 𝒮 → ℝ_{\ge 0}`). -/
theorem pathPriceSurcharge_nonneg {I : OSCInstance X ι} {active : Set X}
    (A : AssignmentScheme I active) (hA : A.IsMonotone) (u : ι) :
    0 ≤ pathPriceSurcharge A hA u := by
  unfold pathPriceSurcharge
  exact add_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (I.cost_le_maxCost u))

/-- The combined price `π(S_u) = c_{S_u} + ρ(S_u)` under `PathPrice` simplifies to
`longestPathLen G u + C_max`. -/
theorem pathPrice_totalPrice_eq {I : OSCInstance X ι} {active : Set X}
    (A : AssignmentScheme I active) (hA : A.IsMonotone) (u : ι) :
    I.cost u + pathPriceSurcharge A hA u =
      (longestPathLen (preferenceGraph A) u : ℝ) + I.maxCost := by
  unfold pathPriceSurcharge
  rw [lemma_pathPrice_longestPath (A.isMonotone_iff.1 hA) u]
  ring

/-- **Lemma 4 (edge inequality)** (Section 3): For every directed edge `u → v` in the preference
graph of a monotone assignment scheme `A`, `PathPrice` assigns `π(S_v) < π(S_u)`. -/
theorem lemma_pathPrice_edge_lt {I : OSCInstance X ι} {active : Set X}
    (A : AssignmentScheme I active) (hA : A.IsMonotone) {u v : ι}
    (hadj : (preferenceGraph A).Adj u v) :
    I.cost v + pathPriceSurcharge A hA v < I.cost u + pathPriceSurcharge A hA u := by
  rw [pathPrice_totalPrice_eq, pathPrice_totalPrice_eq]
  have hlt : longestPathLen (preferenceGraph A) v < longestPathLen (preferenceGraph A) u :=
    longestPathLen_lt_of_adj (A.isMonotone_iff.1 hA) hadj
  have hlt_real : (longestPathLen (preferenceGraph A) v : ℝ) <
      (longestPathLen (preferenceGraph A) u : ℝ) := by exact_mod_cast hlt
  linarith

/-- **Lemma 4** (Section 3): A greedy agent responding to the prices set by `PathPrice` on a
monotone assignment scheme `A` chooses precisely the set chosen by `A` (i.e., the total price
function `fun u ↦ c_u + ρ(u)` strictly mimics `A`). -/
theorem lemma_pathPrice_mimics {I : OSCInstance X ι} {active : Set X}
    (A : AssignmentScheme I active) (hA : A.IsMonotone) :
    Mimics (fun u ↦ I.cost u + pathPriceSurcharge A hA u) A := by
  rw [mimics_iff]
  intro η hη i hi hne
  have hadj : (preferenceGraph A).Adj i (A.assign η) := by
    rw [preferenceGraph_adj_iff]
    exact ⟨hne, η, hη, hi, A.assign_mem η hη, rfl⟩
  exact lemma_pathPrice_edge_lt A hA hadj

/-- The dynamic pricing algorithm obtained by applying `PathPrice` at every request history `hist`
of a monotone online algorithm `alg`. -/
noncomputable def pathPriceDynamicPricing {I : OSCInstance X ι}
    (alg : OnlineAlgorithm I) (hM : alg.IsMonotone) : DynamicPricingAlgorithm I where
  surcharge hist := pathPriceSurcharge (alg.assignmentSchemeAt hist)
    ((alg.isMonotone_iff).1 hM hist)
  surcharge_nonneg _ u := pathPriceSurcharge_nonneg _ _ u

/-- Applying `PathPrice` to a monotone online algorithm produces a dynamic pricing algorithm that
mimics `alg` at every history (and hence induces identical purchases and identical costs for every
greedy client). -/
theorem pathPriceDynamicPricing_mimicsAlg {I : OSCInstance X ι}
    (alg : OnlineAlgorithm I) (hM : alg.IsMonotone) :
    (pathPriceDynamicPricing alg hM).MimicsAlg alg := by
  rw [DynamicPricingAlgorithm.mimicsAlg_iff]
  intro hist
  have hEq : (pathPriceDynamicPricing alg hM).totalPrice hist =
      fun u ↦ I.cost u + pathPriceSurcharge (alg.assignmentSchemeAt hist)
        ((alg.isMonotone_iff).1 hM hist) u := by
    funext u
    rw [DynamicPricingAlgorithm.totalPrice_eq]
    rfl
  rw [hEq]
  exact lemma_pathPrice_mimics (alg.assignmentSchemeAt hist) ((alg.isMonotone_iff).1 hM hist)

/-- Every monotone online algorithm is priceable (via `PathPrice`). -/
theorem OnlineAlgorithm.isPriceable_of_isMonotone {I : OSCInstance X ι}
    {alg : OnlineAlgorithm I} (hM : alg.IsMonotone) : alg.IsPriceable := by
  rw [OnlineAlgorithm.isPriceable_iff]
  exact ⟨pathPriceDynamicPricing alg hM, pathPriceDynamicPricing_mimicsAlg alg hM⟩

/-- **Theorem 2** (Section 3): An algorithm for the Online Set Cover problem is priceable if and
only if it is monotone. -/
theorem theorem_priceable_iff_monotone {I : OSCInstance X ι} (alg : OnlineAlgorithm I) :
    alg.IsPriceable ↔ alg.IsMonotone :=
  ⟨alg.isMonotone_of_isPriceable, alg.isPriceable_of_isMonotone⟩

end Theorem2

end Papers.arxiv_2409_15094
