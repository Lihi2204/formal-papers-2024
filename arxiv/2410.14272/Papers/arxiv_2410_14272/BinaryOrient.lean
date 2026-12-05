module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2410_14272.BinaryAlgoDefs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card

/-!
# Graph-Theoretic Invariants of `orientBinaryLoop`

This module proves the loop invariants (`ValidState`, `GoodVertex`, `SingletonEFXInv`) and
termination theorem (`orientBinaryLoop_spec`) for the unified binary orientation algorithm
`orientBinaryLoop`.
-/

public section

namespace Papers.arxiv_2410_14272

open Finset
open scoped BigOperators

section OrientInvariants

/-- Connected component of `v` in a finite `SimpleGraph` as a `Finset`. -/
noncomputable def reachComp {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w => G.Reachable v w

theorem mem_reachComp {V : Type*} [Fintype V] {G : SimpleGraph V} {v w : V} :
    w ∈ reachComp G v ↔ G.Reachable v w := by
  classical
  simp [reachComp]

/-- Active `(1, 1)`-edge subgraph on `Fin I.numAgents` at state `owners`. -/
def activeGraph (I : EncodedGraphicalInstance) (owners : List (Option ℕ)) :
    SimpleGraph (Fin I.numAgents) :=
  SimpleGraph.fromRel fun a b =>
    ∃ idx : Fin I.edges.length,
      isActiveEdge I.edges[idx.val] (owners.getD idx.val none) = true ∧
      s(I.edges[idx.val].u, I.edges[idx.val].v) = s(a.val, b.val)

theorem activeGraph_adj_iff (I : EncodedGraphicalInstance) (owners : List (Option ℕ))
    (a b : Fin I.numAgents) :
    (activeGraph I owners).Adj a b ↔
      a ≠ b ∧ ∃ idx : Fin I.edges.length,
        isActiveEdge I.edges[idx.val] (owners.getD idx.val none) = true ∧
        s(I.edges[idx.val].u, I.edges[idx.val].v) = s(a.val, b.val) := by
  simp only [activeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · rcases h with ⟨idx, hact, hsym⟩
      exact ⟨hne, idx, hact, hsym.trans Sym2.eq_swap⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

instance instDecidableRelActiveGraph (I : EncodedGraphicalInstance)
    (owners : List (Option ℕ)) : DecidableRel (activeGraph I owners).Adj := fun a b =>
  decidable_of_iff' _ (activeGraph_adj_iff I owners a b)

/-- Satisfied vertices at state `owners`: those owning at least one edge. -/
def satSet (I : EncodedGraphicalInstance) (owners : List (Option ℕ)) : Set (Fin I.numAgents) :=
  {v | isSatBool owners v.val = true}

theorem mem_satSet {I : EncodedGraphicalInstance} {owners : List (Option ℕ)}
    {v : Fin I.numAgents} : v ∈ satSet I owners ↔ isSatBool owners v.val = true := by
  rfl

theorem mem_satSet_iff {I : EncodedGraphicalInstance} {owners : List (Option ℕ)}
    {v : Fin I.numAgents} (hlen : owners.length = I.edges.length) :
    v ∈ satSet I owners ↔ ∃ idx : Fin I.edges.length, owners.getD idx.val none = some v.val := by
  rw [mem_satSet, isSatBool_eq_true_iff]
  constructor
  · rintro ⟨idx, hidx⟩
    exact ⟨⟨idx.val, by omega⟩, hidx⟩
  · rintro ⟨idx, hidx⟩
    exact ⟨⟨idx.val, by omega⟩, hidx⟩

/-- Valid partial orientation invariant for `owners` during `orientBinaryLoop`. -/
structure ValidState (I : EncodedGraphicalInstance) (owners : List (Option ℕ)) : Prop where
  /-- Length matches `I.edges.length`. -/
  len_eq : owners.length = I.edges.length
  /-- Every assigned edge goes to an endpoint valuing it at `1`. -/
  owner_valid : ∀ idx : Fin I.edges.length, ∀ w : ℕ,
    owners.getD idx.val none = some w →
      (w = I.edges[idx.val].u ∧ I.edges[idx.val].valU = 1) ∨
        (w = I.edges[idx.val].v ∧ I.edges[idx.val].valV = 1)
  /-- Every asymmetric `(1, 0)` / `(0, 1)` edge is oriented to its `1`-endpoint. -/
  asym_done : ∀ idx : Fin I.edges.length,
    (I.edges[idx.val].valU = 1 ∧ I.edges[idx.val].valV = 0 →
      owners.getD idx.val none = some I.edges[idx.val].u) ∧
    (I.edges[idx.val].valU = 0 ∧ I.edges[idx.val].valV = 1 →
      owners.getD idx.val none = some I.edges[idx.val].v)

theorem validState_init {I : EncodedGraphicalInstance} :
    ValidState I (initBinaryOwners I) where
  len_eq := initBinaryOwners_length I
  owner_valid idx w hw := by
    rw [initBinaryOwners_getD I idx] at hw
    split_ifs at hw with h1 h2
    · cases hw; exact Or.inl ⟨rfl, h1.1⟩
    · cases hw; exact Or.inr ⟨rfl, h2.2⟩
  asym_done idx := by
    rw [initBinaryOwners_getD I idx]
    refine ⟨fun h => by rw [ite_eq_left h], fun h => ?_⟩
    have hnot : ¬(I.edges[idx.val].valU = 1 ∧ I.edges[idx.val].valV = 0) := by omega
    rw [ite_eq_right hnot, ite_eq_left h]

/-- Edges of `G` touching a finite vertex subset `C`. -/
noncomputable def compEdges {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Finset V) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e => ∃ w ∈ C, w ∈ e

theorem mem_compEdges {V : Type*} [Fintype V] {G : SimpleGraph V} {C : Finset V} {e : Sym2 V} :
    e ∈ compEdges G C ↔ e ∈ G.edgeSet ∧ ∃ w ∈ C, w ∈ e := by
  classical
  simp [compEdges]

/-- Key monotone vertex property: `v` is either satisfied, or its active connected component either
contains a satisfied vertex or has at least as many active edges as vertices. -/
def GoodVertex (I : EncodedGraphicalInstance) (owners : List (Option ℕ))
    (v : Fin I.numAgents) : Prop :=
  let G := activeGraph I owners
  let C := reachComp G v
  v ∈ satSet I owners ∨
    (∃ w ∈ C, w ∈ satSet I owners) ∨
    C.card ≤ (compEdges G C).card

theorem goodVertex_iff {I : EncodedGraphicalInstance} {owners : List (Option ℕ)}
    {v : Fin I.numAgents} :
    GoodVertex I owners v ↔
      v ∈ satSet I owners ∨
        (∃ w ∈ reachComp (activeGraph I owners) v, w ∈ satSet I owners) ∨
        (reachComp (activeGraph I owners) v).card ≤
          (compEdges (activeGraph I owners) (reachComp (activeGraph I owners) v)).card := by
  rfl

/-- `activeDeg I owners v.val` equals the degree of `v` in `activeGraph I owners`. -/
theorem activeDeg_eq_degree {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    {owners : List (Option ℕ)} (hlen : owners.length = I.edges.length)
    (v : Fin I.numAgents) :
    activeDeg I owners v.val = (activeGraph I owners).degree v := by
  classical
  have hzip_len : (I.edges.zip owners).length = I.edges.length := by simp [hlen]
  rw [activeDeg_eq_countP, List.countP_eq_length_filter]
  let idxSet : Finset (Fin I.edges.length) :=
    Finset.univ.filter fun idx =>
      isActiveEdge I.edges[idx.val] (owners.getD idx.val none) = true ∧
        (I.edges[idx.val].u = v.val ∨ I.edges[idx.val].v = v.val)
  have hcount_eq :
      ((I.edges.zip owners).filter fun p =>
        isActiveEdge p.1 p.2 && (decide (p.1.u = v.val) || decide (p.1.v = v.val))).length =
      idxSet.card := by
    have h1 : ∀ l : List (WeightedEdge × Option ℕ),
        ∀ P : WeightedEdge × Option ℕ → Bool,
        (l.filter P).length =
          (Finset.univ.filter fun i : Fin l.length => P l[i.val] = true).card := by
      intro l P
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.filter_cons]
        cases hPa : P a
        · simp only [Bool.false_eq_true, ↓reduceIte, ih]
          refine Finset.card_bij (fun i _ => i.succ) ?_ ?_ ?_
          · intro i hi; simpa using hi
          · intro _ _ _ _ h; exact Fin.succ_injective _ h
          · intro j hj
            cases j using Fin.cases with
            | zero => simp [hPa] at hj
            | succ i => exact ⟨i, by simpa using hj, rfl⟩
        · simp only [↓reduceIte, List.length_cons, ih]
          have h0 : (0 : Fin (t.length + 1)) ∈
              Finset.univ.filter (fun i : Fin (t.length + 1) => P (a :: t)[i.val] = true) := by
            simp [hPa]
          rw [← Finset.card_erase_add_one h0]
          congr 1
          refine Finset.card_bij (fun i _ => i.succ) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact ⟨Fin.succ_ne_zero i, by simpa using hi⟩
          · intro _ _ _ _ h; exact Fin.succ_injective _ h
          · intro j hj
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            cases j using Fin.cases with
            | zero => exact absurd rfl hj.1
            | succ i => exact ⟨i, by simpa using hj.2, rfl⟩
    rw [h1]
    refine Finset.card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, idxSet] at hi ⊢
      have hi_lt : i.val < owners.length := by omega
      have hget : (I.edges.zip owners)[i.val] =
          (I.edges[i.val]'(by omega), owners.getD i.val none) := by
        rw [List.getElem_zip, list_getD_of_lt owners none hi_lt]
      rw [hget] at hi
      simpa [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro idx hidx
      refine ⟨⟨idx.val, by omega⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, idxSet] at hidx ⊢
      have hi_lt : idx.val < owners.length := by omega
      have hget : (I.edges.zip owners)[idx.val]'(by omega) =
          (I.edges[idx.val], owners.getD idx.val none) := by
        rw [List.getElem_zip, list_getD_of_lt owners none hi_lt]
      rw [hget]
      simpa [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hidx
  rw [hcount_eq, SimpleGraph.degree]
  refine Finset.card_bij
    (fun idx _ =>
      if h : I.edges[idx.val].u = v.val then
        ⟨I.edges[idx.val].v, (hwf.1 _ (List.getElem_mem idx.isLt)).2.1⟩
      else
        ⟨I.edges[idx.val].u, (hwf.1 _ (List.getElem_mem idx.isLt)).1⟩)
    ?_ ?_ ?_
  · intro idx hidx
    simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    rw [SimpleGraph.mem_neighborFinset, activeGraph_adj_iff]
    have hwf_e := hwf.1 _ (List.getElem_mem idx.isLt)
    split_ifs with hu
    · refine ⟨fun heq => hwf_e.2.2 (hu.trans (congrArg Fin.val heq)), idx, hidx.1, ?_⟩
      simp [hu]
    · have hv : I.edges[idx.val].v = v.val := hidx.2.resolve_left hu
      refine ⟨fun heq => hwf_e.2.2 (hv.trans (congrArg Fin.val heq)).symm, idx, hidx.1, ?_⟩
      simp [hv, Sym2.eq_swap]
  · intro idx₁ hidx₁ idx₂ hidx₂ heq
    simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hidx₁ hidx₂
    have hsym : s(I.edges[idx₁.val].u, I.edges[idx₁.val].v) =
        s(I.edges[idx₂.val].u, I.edges[idx₂.val].v) := by
      split_ifs at heq with hu₁ hu₂ hu₂
      · have hv := congrArg Fin.val heq; simp only at hv; rw [hu₁, hu₂, hv]
      · have h2 : I.edges[idx₂.val].v = v.val := hidx₂.2.resolve_left hu₂
        have hv := congrArg Fin.val heq; simp only at hv; rw [hu₁, h2, hv, Sym2.eq_swap]
      · have h1 : I.edges[idx₁.val].v = v.val := hidx₁.2.resolve_left hu₁
        have hv := congrArg Fin.val heq; simp only at hv; rw [h1, hu₂, hv, Sym2.eq_swap]
      · have h1 : I.edges[idx₁.val].v = v.val := hidx₁.2.resolve_left hu₁
        have h2 : I.edges[idx₂.val].v = v.val := hidx₂.2.resolve_left hu₂
        have hv := congrArg Fin.val heq; simp only at hv; rw [h1, h2, hv]
    have hnd := List.nodup_iff_injective_getElem.1 hwf.2
    have hfin : (⟨idx₁.val, by simp⟩ : Fin (I.edges.map fun e => s(e.u, e.v)).length) =
        ⟨idx₂.val, by simp⟩ := hnd (by simpa using hsym)
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset, activeGraph_adj_iff] at hw
    obtain ⟨hvw, idx, hact, hsym⟩ := hw
    have hmem : v.val ∈ s(I.edges[idx.val].u, I.edges[idx.val].v) := by
      rw [hsym]; exact Sym2.mem_mk_left _ _
    have hidx : idx ∈ idxSet := by
      simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hact, (Sym2.mem_iff.1 hmem).imp Eq.symm Eq.symm⟩
    refine ⟨idx, hidx, ?_⟩
    rw [Sym2.eq_iff] at hsym
    split_ifs with hu
    · rcases hsym with ⟨_, hv⟩ | ⟨h1, _⟩
      · exact Fin.ext hv
      · exact absurd (Fin.ext (hu.symm.trans h1)) hvw
    · rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 hu
      · exact Fin.ext h1

private theorem reachable_deleteEdge_or {V : Type*} {G : SimpleGraph V} {u v x : V}
    (hreach : G.Reachable x u) :
    (G \ SimpleGraph.fromEdgeSet {s(u, v)}).Reachable x u ∨
      (G \ SimpleGraph.fromEdgeSet {s(u, v)}).Reachable x v := by
  have hwalk : ∀ {a b : V} (p : G.Walk a b), b = u →
      (G \ SimpleGraph.fromEdgeSet {s(u, v)}).Reachable a u ∨
        (G \ SimpleGraph.fromEdgeSet {s(u, v)}).Reachable a v := by
    intro a b p
    induction p with
    | nil =>
      rintro rfl
      exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b c hab p ih =>
      intro hcu
      by_cases hEdge : s(a, b) = s(u, v)
      · rw [Sym2.eq_iff] at hEdge
        rcases hEdge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (SimpleGraph.Reachable.refl _)
        · exact Or.inr (SimpleGraph.Reachable.refl _)
      · have hab' : (G \ SimpleGraph.fromEdgeSet {s(u, v)}).Adj a b :=
          ⟨hab, by simp [SimpleGraph.fromEdgeSet_adj, hEdge]⟩
        rcases ih hcu with hru | hrv
        · exact Or.inl (hab'.reachable.trans hru)
        · exact Or.inr (hab'.reachable.trans hrv)
  obtain ⟨p⟩ := hreach
  exact hwalk p rfl

private theorem reachable_deleteEdge_of_deg_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v x y : V}
    (huv : G.Adj u v) (hdeg : G.degree u = 1)
    (hx : x ≠ u) (hy : y ≠ u) (hxy : G.Reachable x y) :
    (G \ SimpleGraph.fromEdgeSet {s(u, v)}).Reachable x y := by
  classical
  have hunique : ∀ w : V, G.Adj u w → w = v := by
    intro w hw
    have hv_mem : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).2 huv
    have hw_mem : w ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u w).2 hw
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hdeg
    rw [hz, Finset.mem_singleton] at hv_mem hw_mem
    exact hw_mem.trans hv_mem.symm
  have hnotMem_path : ∀ {a b : V} (q : G.Walk a b), q.IsPath → a ≠ u → b ≠ u → u ∉ q.support := by
    intro a b q
    induction q with
    | nil => intro _ ha _; simpa using ha.symm
    | @cons a b c hab p ih =>
      intro hpath ha hc hu
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact ha rfl
      · by_cases hbu : b = u
        · subst hbu
          cases p with
          | nil => exact hc rfl
          | @cons _ d _ hbd p' =>
            have ha_eq : a = v := hunique a hab.symm
            have hd_eq : d = v := hunique d hbd
            have hnd := hpath.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
            exact hnd.1 (Or.inr (ha_eq.trans hd_eq.symm ▸ SimpleGraph.Walk.start_mem_support p'))
        · exact ih hpath.of_cons hbu hc hu'
  obtain ⟨p⟩ := hxy
  let q := p.bypass
  have hnotMem : u ∉ q.support := hnotMem_path q p.bypass_isPath hx hy
  refine ⟨q.transfer (G \ SimpleGraph.fromEdgeSet {s(u, v)}) ?_⟩
  intro e he
  refine Sym2.ind (fun a b hab => ?_) e he
  have hadj : G.Adj a b := q.adj_of_mem_edges hab
  have hne : s(a, b) ≠ s(u, v) := by
    intro hEq
    have hu_in : u ∈ s(a, b) := by rw [hEq]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 hu_in with rfl | rfl
    · exact hnotMem (q.fst_mem_support_of_mem_edges hab)
    · exact hnotMem (q.snd_mem_support_of_mem_edges hab)
  exact ⟨hadj, by simp [SimpleGraph.fromEdgeSet_adj, hne]⟩

private theorem activeGraph_set_eq_sdiff {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    {owners : List (Option ℕ)} (hlen : owners.length = I.edges.length)
    {idx : Fin I.edges.length}
    (hact : isActiveEdge I.edges[idx.val] (owners.getD idx.val none) = true) (w : ℕ) :
    let u : Fin I.numAgents := ⟨I.edges[idx.val].u, (hwf.1 _ (List.getElem_mem idx.isLt)).1⟩
    let v : Fin I.numAgents := ⟨I.edges[idx.val].v, (hwf.1 _ (List.getElem_mem idx.isLt)).2.1⟩
    activeGraph I (owners.set idx.val (some w)) =
      activeGraph I owners \ SimpleGraph.fromEdgeSet {s(u, v)} := by
  intro u v
  ext a b
  rw [SimpleGraph.sdiff_adj, activeGraph_adj_iff, activeGraph_adj_iff, SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_singleton_iff, not_and, Classical.not_not]
  constructor
  · rintro ⟨hab, j, hact_j, hsym_j⟩
    have hj_ne : j ≠ idx := by
      intro hEq
      subst hEq
      have hget : (owners.set j.val (some w)).getD j.val none = some w := by
        rw [list_getD_of_lt _ _ (by simp [hlen, j.isLt]), List.getElem_set_self]
      rw [hget, isActiveEdge_some] at hact_j
      cases hact_j
    have hget_j : (owners.set idx.val (some w)).getD j.val none = owners.getD j.val none := by
      rw [list_getD_of_lt _ _ (by simp [hlen, j.isLt]),
        list_getD_of_lt _ _ (by omega),
        List.getElem_set_of_ne (fun h => hj_ne (Fin.ext h.symm))]
    rw [hget_j] at hact_j
    refine ⟨⟨hab, j, hact_j, hsym_j⟩, ?_⟩
    intro hEq
    exfalso
    have hsym_uv : s(I.edges[j.val].u, I.edges[j.val].v) =
        s(I.edges[idx.val].u, I.edges[idx.val].v) := by
      rw [hsym_j]
      simpa [u, v] using congrArg (Sym2.map Fin.val) hEq
    have hnd := List.nodup_iff_injective_getElem.1 hwf.2
    have hfin : (⟨j.val, by simp⟩ : Fin (I.edges.map fun e => s(e.u, e.v)).length) =
        ⟨idx.val, by simp⟩ := hnd (by simpa using hsym_uv)
    exact hj_ne (Fin.ext (by simpa using congrArg Fin.val hfin))
  · rintro ⟨⟨hab, j, hact_j, hsym_j⟩, hnot⟩
    refine ⟨hab, j, ?_, hsym_j⟩
    have hj_ne : j ≠ idx := by
      intro hEq
      subst hEq
      have hsym_eq : s(a, b) = s(u, v) := sym2_fin_eq hsym_j
      exact absurd rfl (hnot hsym_eq ▸ hab)
    have hget_j : (owners.set idx.val (some w)).getD j.val none = owners.getD j.val none := by
      rw [list_getD_of_lt _ _ (by simp [hlen, j.isLt]),
        list_getD_of_lt _ _ (by omega),
        List.getElem_set_of_ne (fun h => hj_ne (Fin.ext h.symm))]
    rw [hget_j]
    exact hact_j

private theorem twice_card_component_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    2 * (compEdges G (reachComp G v)).card = ∑ w ∈ reachComp G v, G.degree w := by
  classical
  let C := reachComp G v
  let H : SimpleGraph C := G.induce (C : Set V)
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ x : C, H.degree x = G.degree x.1 := by
    intro x
    simp only [SimpleGraph.degree]
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hy
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      have hxC : G.Reachable v x.1 := mem_reachComp.1 x.2
      have hzC : z ∈ C := mem_reachComp.2 (hxC.trans hz.reachable)
      exact ⟨⟨z, hzC⟩, (SimpleGraph.mem_neighborFinset H x ⟨z, hzC⟩).2 hz, rfl⟩
  have hsum : ∑ x : C, H.degree x = ∑ w ∈ C, G.degree w := by
    rw [← Finset.sum_attach C (fun w => G.degree w)]
    exact Finset.sum_congr rfl fun x _ => hdeg x
  have hedge : H.edgeFinset.card = (compEdges G C).card := by
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      refine Sym2.ind (fun a b hab => ?_) e he
      rw [mem_compEdges]
      exact ⟨hab, a.1, a.2, Sym2.mem_mk_left _ _⟩
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      rw [mem_compEdges] at he
      obtain ⟨hedge_G, w, hwC, hwe⟩ := he
      refine Sym2.ind (fun a b hab hwa => ?_) e hedge_G hwe
      have haC : a ∈ C := by
        rcases Sym2.mem_iff.1 hwa with rfl | rfl
        · exact hwC
        · exact mem_reachComp.2 ((mem_reachComp.1 hwC).trans hab.symm.reachable)
      have hbC : b ∈ C := mem_reachComp.2 ((mem_reachComp.1 haC).trans hab.reachable)
      refine ⟨s(⟨a, haC⟩, ⟨b, hbC⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact hab
  change 2 * (compEdges G C).card = ∑ w ∈ C, G.degree w
  omega

/-- EFX singleton invariant on already-oriented `(1, 1)`-edges incident to non-`GoodVertex`
agents. -/
def SingletonEFXInv (I : EncodedGraphicalInstance) (owners : List (Option ℕ)) : Prop :=
  ∀ x y : Fin I.numAgents, ¬GoodVertex I owners x →
    ∀ idx : Fin I.edges.length,
      I.edges[idx.val].valU = 1 → I.edges[idx.val].valV = 1 →
      s(I.edges[idx.val].u, I.edges[idx.val].v) = s(x.val, y.val) →
      owners.getD idx.val none = some y.val →
      (∀ idx' : Fin I.edges.length, owners.getD idx'.val none = some y.val → idx' = idx) ∧
        activeDeg I owners y.val = 0

theorem singletonEFXInv_iff {I : EncodedGraphicalInstance} {owners : List (Option ℕ)} :
    SingletonEFXInv I owners ↔
      ∀ x y : Fin I.numAgents, ¬GoodVertex I owners x →
        ∀ idx : Fin I.edges.length,
          I.edges[idx.val].valU = 1 → I.edges[idx.val].valV = 1 →
          s(I.edges[idx.val].u, I.edges[idx.val].v) = s(x.val, y.val) →
          owners.getD idx.val none = some y.val →
          (∀ idx' : Fin I.edges.length, owners.getD idx'.val none = some y.val → idx' = idx) ∧
            activeDeg I owners y.val = 0 := by
  rfl

theorem singletonEFXInv_init {I : EncodedGraphicalInstance} :
    SingletonEFXInv I (initBinaryOwners I) := by
  intro x y _ idx hU hV _ hown
  rw [initBinaryOwners_getD I idx] at hown
  have h1 : ¬(I.edges[idx.val].valU = 1 ∧ I.edges[idx.val].valV = 0) := by omega
  have h2 : ¬(I.edges[idx.val].valU = 0 ∧ I.edges[idx.val].valV = 1) := by omega
  rw [ite_eq_right h1, ite_eq_right h2] at hown
  cases hown

/-- When `activeCount = 0`, `GoodVertex` reduces strictly to membership in `satSet`. -/
theorem goodVertex_iff_mem_satSet_of_activeCount_zero {I : EncodedGraphicalInstance}
    {owners : List (Option ℕ)} (hlen : owners.length = I.edges.length)
    (hzero : activeCount I owners = 0) (x : Fin I.numAgents) :
    GoodVertex I owners x ↔ x ∈ satSet I owners := by
  have hno_adj : ∀ a b : Fin I.numAgents, ¬(activeGraph I owners).Adj a b := by
    intro a b hab
    obtain ⟨_, j, hjact, _⟩ := (activeGraph_adj_iff I owners a b).1 hab
    have hpos : 0 < activeCount I owners := by
      rw [activeCount_eq_countP, List.countP_pos_iff]
      refine ⟨(I.edges[j.val], owners.getD j.val none), ?_, hjact⟩
      have hmem : (I.edges.zip owners)[j.val]'(by simp [hlen, j.isLt]) ∈ I.edges.zip owners :=
        List.getElem_mem _
      rwa [List.getElem_zip, ← list_getD_of_lt _ none (by omega)] at hmem
    omega
  have hcomp_sing : reachComp (activeGraph I owners) x = {x} := by
    ext w
    rw [mem_reachComp, Finset.mem_singleton]
    exact ⟨fun ⟨p⟩ => by
        cases p with | nil => rfl | cons hab _ => exact absurd hab (hno_adj _ _),
      fun h => h ▸ SimpleGraph.Reachable.refl _⟩
  constructor
  · intro hgx
    rcases goodVertex_iff.1 hgx with hxs | ⟨w, hwC, hws⟩ | hcard
    · exact hxs
    · rw [hcomp_sing, Finset.mem_singleton] at hwC
      exact hwC ▸ hws
    · have hE0 : compEdges (activeGraph I owners) (reachComp (activeGraph I owners) x) = ∅ := by
        ext e
        simp only [mem_compEdges, Finset.notMem_empty, iff_false, not_and]
        intro he
        exact Sym2.ind (fun a b hab => absurd hab (hno_adj a b)) e he
      rw [hE0, hcomp_sing] at hcard
      simp at hcard
  · exact fun hx => goodVertex_iff.2 (Or.inl hx)

private theorem activeCount_set_lt {I : EncodedGraphicalInstance} {owners : List (Option ℕ)}
    (hlen : owners.length = I.edges.length) {idx : ℕ} (hlt : idx < I.edges.length)
    (hact : isActiveEdge I.edges[idx] (owners.getD idx none) = true) (w : ℕ) :
    activeCount I (owners.set idx (some w)) + 1 = activeCount I owners := by
  have hcount : ∀ l₁ : List WeightedEdge, ∀ l₂ : List (Option ℕ),
      l₂.length = l₁.length → ∀ i, (hi : i < l₁.length) →
      isActiveEdge l₁[i] (l₂.getD i none) = true →
      ((l₁.zip (l₂.set i (some w))).countP fun p => isActiveEdge p.1 p.2) + 1 =
        ((l₁.zip l₂).countP fun p => isActiveEdge p.1 p.2) := by
    intro l₁
    induction l₁ with
    | nil => intro _ _ i hi; exact absurd hi (Nat.not_lt_zero i)
    | cons e es ih =>
      intro l₂ hl₂ i hi hact_i
      cases l₂ with
      | nil => simp at hl₂
      | cons o os =>
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getD_cons_zero] at hact_i
          simp only [List.set_cons_zero, List.zip_cons_cons, List.countP_cons, hact_i,
            isActiveEdge_some]
          simp
        | succ j =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl₂
          simp only [List.getElem_cons_succ, List.getD_cons_succ] at hact_i
          have hsub := ih os hl₂ j (Nat.lt_of_succ_lt_succ hi) hact_i
          simp only [List.set_cons_succ, List.zip_cons_cons, List.countP_cons]
          omega
  rw [activeCount_eq_countP, activeCount_eq_countP]
  exact hcount I.edges owners hlen idx hlt hact

private theorem orientBinaryStep_spec {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    {owners : List (Option ℕ)} (hv : ValidState I owners) (hefx : SingletonEFXInv I owners) :
    let owners' := orientBinaryStep I owners
    ValidState I owners' ∧
      (∀ x : Fin I.numAgents, x ∈ satSet I owners → x ∈ satSet I owners') ∧
      (∀ x : Fin I.numAgents, GoodVertex I owners x → GoodVertex I owners' x) ∧
      SingletonEFXInv I owners' ∧
      (activeCount I owners = 0 ∨ activeCount I owners' + 1 = activeCount I owners) := by
  classical
  intro owners'
  cases hmv : chooseOrientMove I owners with
  | none =>
    have hEq : owners' = owners := orientBinaryStep_of_none hmv
    rw [hEq]
    exact ⟨hv, fun _ h => h, fun _ h => h, hefx,
      Or.inl (activeCount_eq_zero_of_chooseOrientMove_none hmv)⟩
  | some mv =>
    rcases mv with ⟨idx, w⟩
    have hEq : owners' = owners.set idx (some w) := orientBinaryStep_of_some hmv
    obtain ⟨hlt, hact, hw_end, hcases⟩ := chooseOrientMove_spec hv.len_eq hmv
    have hact_parts : owners.getD idx none = none ∧ I.edges[idx].valU = 1 ∧
        I.edges[idx].valV = 1 := (isActiveEdge_eq_true_iff _ _).1 hact
    have hlen' : owners'.length = I.edges.length := by simp [hEq, hv.len_eq]
    have hget_self : owners'.getD idx none = some w := by
      rw [hEq, list_getD_of_lt _ _ (by simp [hv.len_eq, hlt]), List.getElem_set_self]
    have hget_ne : ∀ j : Fin I.edges.length, j.val ≠ idx →
        owners'.getD j.val none = owners.getD j.val none := by
      intro j hji
      rw [hEq, list_getD_of_lt _ _ (by simp [hv.len_eq, j.isLt]),
        list_getD_of_lt _ _ (by have := hv.len_eq; omega),
        List.getElem_set_of_ne (Ne.symm hji)]
    have hv' : ValidState I owners' := {
      len_eq := hlen'
      owner_valid := fun j w' hw' => by
        by_cases hji : j.val = idx
        · rw [hji, hget_self] at hw'
          cases hw'
          rcases hw_end with rfl | rfl
          · exact Or.inl ⟨by simp [hji], by simp [hji, hact_parts.2.1]⟩
          · exact Or.inr ⟨by simp [hji], by simp [hji, hact_parts.2.2]⟩
        · rw [hget_ne j hji] at hw'
          exact hv.owner_valid j w' hw'
      asym_done := fun j => by
        by_cases hji : j.val = idx
        · refine ⟨fun h => ?_, fun h => ?_⟩
          · have : I.edges[j.val].valV = 1 := by simpa [hji] using hact_parts.2.2
            omega
          · have : I.edges[j.val].valU = 1 := by simpa [hji] using hact_parts.2.1
            omega
        · rw [hget_ne j hji]
          exact hv.asym_done j
    }
    have hsat_mono : ∀ x : Fin I.numAgents, x ∈ satSet I owners → x ∈ satSet I owners' := by
      intro x hx
      rw [mem_satSet_iff hv.len_eq] at hx
      rw [mem_satSet_iff hlen']
      obtain ⟨j, hj⟩ := hx
      have hji : j.val ≠ idx := by
        intro hEqj
        rw [hEqj, hact_parts.1] at hj
        cases hj
      exact ⟨j, (hget_ne j hji).trans hj⟩
    have hwf_e := hwf.1 _ (List.getElem_mem hlt)
    let u : Fin I.numAgents := ⟨I.edges[idx].u, hwf_e.1⟩
    let v : Fin I.numAgents := ⟨I.edges[idx].v, hwf_e.2.1⟩
    let wf : Fin I.numAgents :=
      ⟨w, by rcases hw_end with rfl | rfl <;> [exact hwf_e.1; exact hwf_e.2.1]⟩
    have hwf_sat : wf ∈ satSet I owners' := by
      rw [mem_satSet_iff hlen']
      exact ⟨⟨idx, hlt⟩, hget_self⟩
    have hG_eq : activeGraph I owners' =
        activeGraph I owners \ SimpleGraph.fromEdgeSet {s(u, v)} := by
      rw [hEq]
      exact activeGraph_set_eq_sdiff hwf hv.len_eq (idx := ⟨idx, hlt⟩) hact w
    have huv_adj : (activeGraph I owners).Adj u v := by
      rw [activeGraph_adj_iff]
      exact ⟨fun h => hwf_e.2.2 (congrArg Fin.val h), ⟨idx, hlt⟩, hact, rfl⟩
    have hgood : ∀ x : Fin I.numAgents, GoodVertex I owners x → GoodVertex I owners' x := by
      intro x hgx
      have hunchanged : ¬(activeGraph I owners).Reachable x u → GoodVertex I owners' x := by
        intro hnr
        have hcomp_eq :
            reachComp (activeGraph I owners') x = reachComp (activeGraph I owners) x := by
          ext y
          rw [mem_reachComp, mem_reachComp]
          constructor
          · intro hy
            exact hy.mono (by rw [hG_eq]; exact sdiff_le)
          · intro hy
            obtain ⟨p⟩ := hy
            rw [hG_eq]
            refine ⟨p.transfer _ fun e he => ?_⟩
            refine Sym2.ind (fun a b hab => ?_) e he
            refine ⟨p.adj_of_mem_edges hab, ?_⟩
            simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, not_and]
            intro hEq_e _
            have hxa : (activeGraph I owners).Reachable x a :=
              (p.takeUntil a (p.fst_mem_support_of_mem_edges hab)).reachable
            have hxb : (activeGraph I owners).Reachable x b :=
              (p.takeUntil b (p.snd_mem_support_of_mem_edges hab)).reachable
            rw [Sym2.eq_iff] at hEq_e
            rcases hEq_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnr hxa
            · exact hnr hxb
        have hedges_eq : compEdges (activeGraph I owners') (reachComp (activeGraph I owners') x) =
            compEdges (activeGraph I owners) (reachComp (activeGraph I owners) x) := by
          rw [hcomp_eq]
          ext e
          rw [mem_compEdges, mem_compEdges]
          constructor
          · rintro ⟨he', y, hy, hye⟩
            rw [hG_eq] at he'
            exact ⟨SimpleGraph.edgeSet_mono sdiff_le he', y, hy, hye⟩
          · rintro ⟨he, y, hy, hye⟩
            refine ⟨?_, y, hy, hye⟩
            rw [hG_eq]
            refine Sym2.ind (fun a b hab hya => ?_) e he hye
            refine ⟨hab, ?_⟩
            simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, not_and]
            intro hEq_e _
            have hyr : (activeGraph I owners).Reachable x y := mem_reachComp.1 hy
            have har : (activeGraph I owners).Reachable x a := by
              rcases Sym2.mem_iff.1 hya with rfl | rfl
              · exact hyr
              · exact hyr.trans hab.symm.reachable
            have hbr : (activeGraph I owners).Reachable x b := har.trans hab.reachable
            rw [Sym2.eq_iff] at hEq_e
            rcases hEq_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnr har
            · exact hnr hbr
        rcases hgx with hxs | ⟨z, hzC, hzs⟩ | hcard
        · exact Or.inl (hsat_mono x hxs)
        · exact Or.inr (Or.inl ⟨z, hcomp_eq.symm ▸ hzC, hsat_mono z hzs⟩)
        · exact Or.inr (Or.inr (by rw [hedges_eq, hcomp_eq]; exact hcard))
      by_cases hxr : (activeGraph I owners).Reachable x u
      · rcases hcases with ⟨hsat_uv, hw_ite⟩ | ⟨hno1, hdeg_w⟩ | ⟨hno2, hw_u⟩
        · have hu_sat' : u ∈ satSet I owners' := by
            by_cases hus : isSatBool owners u.val = true
            · exact hsat_mono u (mem_satSet.2 hus)
            · have hweq : wf = u := by
                apply Fin.ext
                change w = I.edges[idx].u
                rw [hw_ite]
                have hfb : isSatBool owners I.edges[idx].u = false := Bool.eq_false_iff.2 hus
                simp [hfb]
              exact hweq ▸ hwf_sat
          have hv_sat' : v ∈ satSet I owners' := by
            by_cases hvs : isSatBool owners v.val = true
            · exact hsat_mono v (mem_satSet.2 hvs)
            · have hus : isSatBool owners u.val = true := hsat_uv.resolve_right hvs
              have hweq : wf = v := by
                apply Fin.ext
                change w = I.edges[idx].v
                rw [hw_ite]
                have hfb : isSatBool owners I.edges[idx].v = false := Bool.eq_false_iff.2 hvs
                have htb : isSatBool owners I.edges[idx].u = true := hus
                simp [htb, hfb]
              exact hweq ▸ hwf_sat
          rcases reachable_deleteEdge_or (v := v) hxr with hru' | hrv'
          · exact Or.inr (Or.inl ⟨u, mem_reachComp.2 (hG_eq.symm ▸ hru'), hu_sat'⟩)
          · exact Or.inr (Or.inl ⟨v, mem_reachComp.2 (hG_eq.symm ▸ hrv'), hv_sat'⟩)
        · by_cases hxwf : x = wf
          · exact Or.inl (hxwf ▸ hwf_sat)
          · rcases hgx with hxs | ⟨z, hzC, hzs⟩ | hcard
            · exact Or.inl (hsat_mono x hxs)
            · exfalso
              have hzr : (activeGraph I owners).Reachable x z := mem_reachComp.1 hzC
              have hzu : (activeGraph I owners).Reachable z u := hzr.symm.trans hxr
              obtain ⟨p⟩ := hzu
              cases p with
              | nil =>
                have hno := (hno1 ⟨idx, hlt⟩ hact).1
                exact absurd (mem_satSet.1 hzs) (by simp [u, hno])
              | @cons _ b _ hab _ =>
                obtain ⟨_, j, hjact, hjsym⟩ := (activeGraph_adj_iff I owners z b).1 hab
                have hmem_z : z.val ∈ s(I.edges[j.val].u, I.edges[j.val].v) := by
                  rw [hjsym]; exact Sym2.mem_mk_left _ _
                rcases Sym2.mem_iff.1 hmem_z with hzu | hzv
                · exact absurd (mem_satSet.1 hzs) (by simp [hzu, (hno1 j hjact).1])
                · exact absurd (mem_satSet.1 hzs) (by simp [hzv, (hno1 j hjact).2])
            · have hdeg1 : (activeGraph I owners).degree wf = 1 := by
                rw [← activeDeg_eq_degree hwf hv.len_eq wf]
                exact hdeg_w
              let other : Fin I.numAgents := if wf = u then v else u
              have hwf_other : (activeGraph I owners).Adj wf other := by
                dsimp only [other]
                split_ifs with hwu
                · exact hwu ▸ huv_adj
                · have hne : wf = v := by
                    rcases hw_end with h1 | h2
                    · exact absurd (Fin.ext h1) hwu
                    · exact Fin.ext h2
                  exact hne ▸ huv_adj.symm
              have hsym_pair : s(wf, other) = s(u, v) := by
                dsimp only [other]
                split_ifs with hwu
                · rw [hwu]
                · have hne : wf = v := by
                    rcases hw_end with h1 | h2
                    · exact absurd (Fin.ext h1) hwu
                    · exact Fin.ext h2
                  rw [hne, Sym2.eq_swap]
              let C := reachComp (activeGraph I owners) x
              let C' := reachComp (activeGraph I owners') x
              have hwfC : wf ∈ C := by
                rw [mem_reachComp]
                rcases hw_end with h1 | h2
                · exact (Fin.ext h1 : wf = u) ▸ hxr
                · exact (Fin.ext h2 : wf = v) ▸ hxr.trans huv_adj.reachable
              have hC'_eq : C' = C.erase wf := by
                ext y
                rw [Finset.mem_erase, mem_reachComp, mem_reachComp]
                constructor
                · intro hy
                  refine ⟨?_, hy.mono (by rw [hG_eq]; exact sdiff_le)⟩
                  intro hywf
                  subst hywf
                  have hiso : ∀ z, ¬(activeGraph I owners').Adj wf z := by
                    intro z hz
                    rw [hG_eq, SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj] at hz
                    have huniq : z = other := by
                      have hm1 := (SimpleGraph.mem_neighborFinset _ wf other).2 hwf_other
                      have hm2 := (SimpleGraph.mem_neighborFinset _ wf z).2 hz.1
                      obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hdeg1
                      rw [hq, Finset.mem_singleton] at hm1 hm2
                      exact hm2.trans hm1.symm
                    exact hz.2 ⟨by rw [huniq, hsym_pair]; rfl, hz.1.ne⟩
                  have hwf_only : ∀ a, (activeGraph I owners').Reachable wf a → a = wf := by
                    intro a ⟨p⟩
                    cases p with
                    | nil => rfl
                    | cons h _ => exact absurd h (hiso _)
                  exact hxwf (hwf_only x hy.symm)
                · rintro ⟨hywf, hy⟩
                  rw [hG_eq, ← hsym_pair]
                  exact reachable_deleteEdge_of_deg_one hwf_other hdeg1 hxwf hywf hy
              let E := compEdges (activeGraph I owners) C
              let E' := compEdges (activeGraph I owners') C'
              have huvE : s(u, v) ∈ E := by
                rw [mem_compEdges]
                exact ⟨huv_adj, u, mem_reachComp.2 hxr, Sym2.mem_mk_left _ _⟩
              have hE'_eq : E' = E.erase s(u, v) := by
                ext e
                simp only [E', E, Finset.mem_erase, mem_compEdges]
                constructor
                · rintro ⟨he', y, hy', hye⟩
                  rw [hG_eq] at he'
                  refine ⟨?_, SimpleGraph.edgeSet_mono sdiff_le he', y,
                    (Finset.mem_erase.1 (hC'_eq ▸ hy')).2, hye⟩
                  refine Sym2.ind (fun a b hab heq => ?_) e he'
                  exact hab.2 (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨heq, hab.1.ne⟩)
                · rintro ⟨hne, he, y, hyC, hye⟩
                  refine ⟨?_, ?_⟩
                  · rw [hG_eq]
                    refine Sym2.ind (fun a b hab hne' => ?_) e he hne
                    exact ⟨hab, fun h => hne' (by simpa [SimpleGraph.fromEdgeSet_adj] using h.1)⟩
                  · refine Sym2.ind (fun a b hab hya hne' => ?_) e he hye hne
                    have hadj : (activeGraph I owners).Adj a b := hab
                    have ha_ne : a ≠ wf := by
                      intro haw
                      subst haw
                      have hm1 := (SimpleGraph.mem_neighborFinset _ wf other).2 hwf_other
                      have hm2 := (SimpleGraph.mem_neighborFinset _ wf b).2 hadj
                      obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hdeg1
                      rw [hq, Finset.mem_singleton] at hm1 hm2
                      exact hne' (by rw [hm2.trans hm1.symm, hsym_pair])
                    have haC : a ∈ C := by
                      rcases Sym2.mem_iff.1 hya with rfl | rfl
                      · exact hyC
                      · exact mem_reachComp.2 ((mem_reachComp.1 hyC).trans hadj.symm.reachable)
                    exact ⟨a, hC'_eq ▸ Finset.mem_erase.2 ⟨ha_ne, haC⟩, Sym2.mem_mk_left _ _⟩
              right; right
              change C.card ≤ E.card at hcard
              change C'.card ≤ E'.card
              rw [hC'_eq, hE'_eq, Finset.card_erase_of_mem hwfC, Finset.card_erase_of_mem huvE]
              omega
        · have hu_sat' : u ∈ satSet I owners' := (Fin.ext hw_u : wf = u) ▸ hwf_sat
          let C' := reachComp (activeGraph I owners') x
          by_cases huC' : u ∈ C'
          · exact Or.inr (Or.inl ⟨u, huC', hu_sat'⟩)
          · right; right
            have hhand := twice_card_component_edges (activeGraph I owners') x
            have hdeg_ge : ∀ y ∈ C',
                (activeGraph I owners').degree y ≥ if y = v then 1 else 2 := by
              intro y hy
              have hyu : y ≠ u := fun h => huC' (h ▸ hy)
              have hyr : (activeGraph I owners).Reachable y u :=
                ((mem_reachComp.1 hy).mono (by rw [hG_eq]; exact sdiff_le)).symm.trans hxr
              have hdeg_pos : 0 < (activeGraph I owners).degree y := by
                obtain ⟨p⟩ := hyr
                cases p with
                | nil => exact absurd rfl hyu
                | cons hab _ =>
                  exact Finset.card_pos.2 ⟨_, (SimpleGraph.mem_neighborFinset _ y _).2 hab⟩
              have hdeg_ne1 : (activeGraph I owners).degree y ≠ 1 := by
                obtain ⟨z, hz⟩ := Finset.card_pos.1 hdeg_pos
                rw [SimpleGraph.mem_neighborFinset, activeGraph_adj_iff] at hz
                obtain ⟨_, j, hjact, hjsym⟩ := hz
                rw [← activeDeg_eq_degree hwf hv.len_eq y]
                have hmem_y : y.val ∈ s(I.edges[j.val].u, I.edges[j.val].v) := by
                  rw [hjsym]; exact Sym2.mem_mk_left _ _
                rcases Sym2.mem_iff.1 hmem_y with hy1 | hy2
                · exact hy1 ▸ (hno2 j hjact).2.2.1
                · exact hy2 ▸ (hno2 j hjact).2.2.2
              have hdeg_ge2 : 2 ≤ (activeGraph I owners).degree y := by omega
              split_ifs with hyv
              · have hsub : ((activeGraph I owners).neighborFinset y).erase u ⊆
                    (activeGraph I owners').neighborFinset y := by
                  intro z hz
                  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz
                  rw [SimpleGraph.mem_neighborFinset, hG_eq, SimpleGraph.sdiff_adj,
                    SimpleGraph.fromEdgeSet_adj]
                  refine ⟨hz.2, fun h => ?_⟩
                  have hsym_e := h.1
                  rw [Set.mem_singleton_iff, Sym2.eq_iff] at hsym_e
                  rcases hsym_e with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact hyu h1
                  · exact hz.1 h2
                have hle := Finset.card_le_card hsub
                have hcard_er : (((activeGraph I owners).neighborFinset y).erase u).card ≥
                    (activeGraph I owners).degree y - 1 := by
                  rw [SimpleGraph.degree]; exact Finset.pred_card_le_card_erase
                rw [SimpleGraph.degree]
                omega
              · have hsub : (activeGraph I owners).neighborFinset y ⊆
                    (activeGraph I owners').neighborFinset y := by
                  intro z hz
                  rw [SimpleGraph.mem_neighborFinset] at hz ⊢
                  rw [hG_eq, SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj]
                  refine ⟨hz, fun h => ?_⟩
                  have hsym_e := h.1
                  rw [Set.mem_singleton_iff, Sym2.eq_iff] at hsym_e
                  rcases hsym_e with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact hyu h1
                  · exact hyv h1
                have hle := Finset.card_le_card hsub
                rw [SimpleGraph.degree] at hdeg_ge2 ⊢
                omega
            have hsum_lb : 2 * C'.card - 1 ≤ ∑ y ∈ C', (activeGraph I owners').degree y := by
              have h1 : ∑ y ∈ C', (if y = v then 1 else 2) ≤
                  ∑ y ∈ C', (activeGraph I owners').degree y :=
                Finset.sum_le_sum hdeg_ge
              have h2 : ∑ y ∈ C', (if y = v then 1 else 2) =
                  if v ∈ C' then 2 * C'.card - 1 else 2 * C'.card := by
                by_cases hvC' : v ∈ C'
                · rw [ite_eq_left hvC', ← Finset.add_sum_erase _ _ hvC', ite_eq_left rfl]
                  have hrest : ∑ y ∈ C'.erase v, (if y = v then 1 else 2) =
                      2 * (C'.erase v).card := by
                    rw [Finset.sum_congr rfl fun y hy => ite_eq_right (Finset.ne_of_mem_erase hy),
                      Finset.sum_const, smul_eq_mul, mul_comm]
                  rw [hrest, Finset.card_erase_of_mem hvC']
                  have hpos : 1 ≤ C'.card := Finset.card_pos.2 ⟨v, hvC'⟩
                  omega
                · rw [ite_eq_right hvC',
                    Finset.sum_congr rfl fun y hy => ite_eq_right (fun h : y = v => hvC' (h ▸ hy)),
                    Finset.sum_const, smul_eq_mul, mul_comm]
              rw [h2] at h1
              split_ifs at h1 <;> omega
            change 2 * (compEdges (activeGraph I owners') C').card =
              ∑ y ∈ C', (activeGraph I owners').degree y at hhand
            change C'.card ≤ (compEdges (activeGraph I owners') C').card
            omega
      · exact hunchanged hxr
    have hefx' : SingletonEFXInv I owners' := by
      intro x y hng' j hU hV hsym hown'
      have hng : ¬GoodVertex I owners x := fun hg => hng' (hgood x hg)
      by_cases hj : j.val = idx
      · have hywf : y = wf := by
          rw [hj, hget_self] at hown'
          exact Fin.ext (Option.some.inj hown').symm
        have hj_eq : j = ⟨idx, hlt⟩ := Fin.ext hj
        have hxy_adj : (activeGraph I owners).Adj x y := by
          rw [activeGraph_adj_iff]
          refine ⟨fun h => ?_, j, ?_, hsym⟩
          · have hwf_j := hwf.1 _ (List.getElem_mem j.isLt)
            rw [h, Sym2.eq_iff] at hsym
            rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hwf_j.2.2 (h1.trans h2.symm)
          · rw [hj_eq]; exact hact
        have hsym_xy : s(x, y) = s(u, v) :=
          sym2_fin_eq (by simpa [u, v, hj] using hsym)
        have hx_reach_u : (activeGraph I owners).Reachable x u := by
          rw [Sym2.eq_iff] at hsym_xy
          rcases hsym_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact SimpleGraph.Reachable.refl _
          · exact hxy_adj.reachable
        rcases hcases with ⟨hsat_uv, _⟩ | ⟨hno1, hdeg_w⟩ | ⟨hno2, _⟩
        · exfalso
          apply hng
          right; left
          rcases hsat_uv with hus | hvs
          · exact ⟨u, mem_reachComp.2 hx_reach_u, mem_satSet.2 hus⟩
          · exact ⟨v, mem_reachComp.2 (hx_reach_u.trans huv_adj.reachable), mem_satSet.2 hvs⟩
        · have hy_notsat : y ∉ satSet I owners := by
            have hno := hno1 ⟨idx, hlt⟩ hact
            rw [mem_satSet]
            rcases hw_end with h1 | h2
            · simp [hywf, wf, h1, hno.1]
            · simp [hywf, wf, h2, hno.2]
          refine ⟨?_, ?_⟩
          · intro j' hj'
            by_cases hj'idx : j'.val = idx
            · exact Fin.ext (hj'idx.trans hj.symm)
            · exfalso
              rw [hget_ne j' hj'idx] at hj'
              exact hy_notsat ((mem_satSet_iff hv.len_eq).2 ⟨j', hj'⟩)
          · rw [activeDeg_eq_degree hwf hlen' y, SimpleGraph.degree, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            have hdeg1 : (activeGraph I owners).degree y = 1 := by
              rw [← activeDeg_eq_degree hwf hv.len_eq y, hywf]
              exact hdeg_w
            intro z hz
            rw [SimpleGraph.mem_neighborFinset, hG_eq, SimpleGraph.sdiff_adj,
              SimpleGraph.fromEdgeSet_adj] at hz
            have huniq : z = x := by
              have hm1 := (SimpleGraph.mem_neighborFinset _ y x).2 hxy_adj.symm
              have hm2 := (SimpleGraph.mem_neighborFinset _ y z).2 hz.1
              obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hdeg1
              rw [hq, Finset.mem_singleton] at hm1 hm2
              exact hm2.trans hm1.symm
            exact hz.2 ⟨by
              rw [huniq, show s(y, x) = s(x, y) from Sym2.eq_swap, hsym_xy]
              exact Set.mem_singleton _, hz.1.ne⟩
        · exfalso
          apply hng
          right; right
          let C := reachComp (activeGraph I owners) x
          have hhand := twice_card_component_edges (activeGraph I owners) x
          have hdeg_ge2 : ∀ z ∈ C, 2 ≤ (activeGraph I owners).degree z := by
            intro z hz
            have hzr : (activeGraph I owners).Reachable x z := mem_reachComp.1 hz
            have hz_pos : 0 < (activeGraph I owners).degree z := by
              by_cases hzx : z = x
              · subst hzx
                exact Finset.card_pos.2 ⟨y, (SimpleGraph.mem_neighborFinset _ z y).2 hxy_adj⟩
              · obtain ⟨p⟩ := hzr.symm
                cases p with
                | nil => exact absurd rfl hzx
                | cons hab _ =>
                  exact Finset.card_pos.2 ⟨_, (SimpleGraph.mem_neighborFinset _ z _).2 hab⟩
            obtain ⟨z', hz'⟩ := Finset.card_pos.1 hz_pos
            rw [SimpleGraph.mem_neighborFinset, activeGraph_adj_iff] at hz'
            obtain ⟨_, k, hkact, hksym⟩ := hz'
            have hne1 : (activeGraph I owners).degree z ≠ 1 := by
              rw [← activeDeg_eq_degree hwf hv.len_eq z]
              have hmem_z : z.val ∈ s(I.edges[k.val].u, I.edges[k.val].v) := by
                rw [hksym]; exact Sym2.mem_mk_left _ _
              rcases Sym2.mem_iff.1 hmem_z with hz1 | hz2
              · exact hz1 ▸ (hno2 k hkact).2.2.1
              · exact hz2 ▸ (hno2 k hkact).2.2.2
            omega
          have hsum_ge : 2 * C.card ≤ ∑ z ∈ C, (activeGraph I owners).degree z := by
            calc 2 * C.card = ∑ _ ∈ C, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ z ∈ C, (activeGraph I owners).degree z := Finset.sum_le_sum hdeg_ge2
          change 2 * (compEdges (activeGraph I owners) C).card =
            ∑ z ∈ C, (activeGraph I owners).degree z at hhand
          change C.card ≤ (compEdges (activeGraph I owners) C).card
          omega
      · have hown : owners.getD j.val none = some y.val := (hget_ne j hj).symm.trans hown'
        obtain ⟨huniq, hdeg0⟩ := hefx x y hng j hU hV hsym hown
        have hy_ne_w : y.val ≠ w := by
          intro hyw
          have hact_pos : 0 < activeDeg I owners y.val := by
            rw [activeDeg_eq_degree hwf hv.len_eq y]
            rcases hw_end with h1 | h2
            · have hyu : y = u := Fin.ext (hyw.trans h1)
              exact Finset.card_pos.2 ⟨v, (SimpleGraph.mem_neighborFinset _ y v).2 (hyu ▸ huv_adj)⟩
            · have hyv : y = v := Fin.ext (hyw.trans h2)
              exact Finset.card_pos.2
                ⟨u, (SimpleGraph.mem_neighborFinset _ y u).2 (hyv ▸ huv_adj.symm)⟩
          omega
        refine ⟨?_, ?_⟩
        · intro j' hj'
          by_cases hj'idx : j'.val = idx
          · exfalso
            rw [hj'idx, hget_self] at hj'
            exact hy_ne_w (Option.some.inj hj').symm
          · rw [hget_ne j' hj'idx] at hj'
            exact huniq j' hj'
        · rw [activeDeg_eq_degree hwf hlen' y, SimpleGraph.degree]
          rw [activeDeg_eq_degree hwf hv.len_eq y, SimpleGraph.degree] at hdeg0
          have hle : ((activeGraph I owners').neighborFinset y).card ≤
              ((activeGraph I owners).neighborFinset y).card :=
            Finset.card_le_card fun z hz => by
              rw [SimpleGraph.mem_neighborFinset] at hz ⊢
              rw [hG_eq] at hz
              exact hz.1
          omega
    exact ⟨hv', hsat_mono, hgood, hefx', Or.inr (hEq ▸ activeCount_set_lt hv.len_eq hlt hact w)⟩

/-- After `|E|` steps of `orientBinaryStep`, `activeCount` reaches `0` while preserving all
invariants. -/
theorem orientBinaryLoop_spec {I : EncodedGraphicalInstance} (hwf : I.WellFormed) :
    let owners := orientBinaryLoop I
    ValidState I owners ∧
      (∀ x : Fin I.numAgents, GoodVertex I (initBinaryOwners I) x → x ∈ satSet I owners) ∧
      SingletonEFXInv I owners ∧
      activeCount I owners = 0 := by
  classical
  have hiter : ∀ k : ℕ,
      let st := (orientBinaryStep I)^[k] (initBinaryOwners I)
      (ValidState I st ∧
        (∀ x : Fin I.numAgents, GoodVertex I (initBinaryOwners I) x → GoodVertex I st x) ∧
        SingletonEFXInv I st ∧
        activeCount I st + k ≤ activeCount I (initBinaryOwners I)) ∨
        (ValidState I st ∧
          (∀ x : Fin I.numAgents, GoodVertex I (initBinaryOwners I) x → GoodVertex I st x) ∧
          SingletonEFXInv I st ∧ activeCount I st = 0) := by
    intro k
    induction k with
    | zero =>
      exact Or.inl ⟨validState_init, fun _ h => h, singletonEFXInv_init, by simp⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      rcases ih with ⟨hv, hgood, hefx, hcnt⟩ | ⟨hv, hgood, hefx, h0⟩
      · obtain ⟨hv', -, hgood', hefx', hstep⟩ := orientBinaryStep_spec hwf hv hefx
        rcases hstep with h0 | hdec
        · exact Or.inr ⟨hv', fun x hx => hgood' x (hgood x hx), hefx', by
            have hmv :
                chooseOrientMove I ((orientBinaryStep I)^[k] (initBinaryOwners I)) = none := by
              by_contra hne
              obtain ⟨⟨idx, w⟩, hmv⟩ := Option.ne_none_iff_exists'.1 hne
              obtain ⟨hlt, hact, -, -⟩ := chooseOrientMove_spec hv.len_eq hmv
              have := activeCount_set_lt hv.len_eq hlt hact w
              omega
            rw [orientBinaryStep_of_none hmv, h0]⟩
        · exact Or.inl ⟨hv', fun x hx => hgood' x (hgood x hx), hefx', by omega⟩
      · obtain ⟨hv', -, hgood', hefx', _⟩ := orientBinaryStep_spec hwf hv hefx
        have hmv : chooseOrientMove I ((orientBinaryStep I)^[k] (initBinaryOwners I)) = none := by
          by_contra hne
          obtain ⟨⟨idx, w⟩, hmv⟩ := Option.ne_none_iff_exists'.1 hne
          obtain ⟨hlt, hact, -, -⟩ := chooseOrientMove_spec hv.len_eq hmv
          have := activeCount_set_lt hv.len_eq hlt hact w
          omega
        exact Or.inr ⟨hv', fun x hx => hgood' x (hgood x hx), hefx', by
          rw [orientBinaryStep_of_none hmv, h0]⟩
  have hbound : activeCount I (initBinaryOwners I) ≤ I.edges.length := by
    rw [activeCount_eq_countP]
    calc (I.edges.zip (initBinaryOwners I)).countP (fun p => isActiveEdge p.1 p.2)
        ≤ (I.edges.zip (initBinaryOwners I)).length := List.countP_le_length
      _ = I.edges.length := by simp [initBinaryOwners_length]
  have hfin := hiter I.edges.length
  have hloop : orientBinaryLoop I = (orientBinaryStep I)^[I.edges.length] (initBinaryOwners I) :=
    orientBinaryLoop_eq_iterate I
  rw [← hloop] at hfin
  have hzero : activeCount I (orientBinaryLoop I) = 0 := by
    rcases hfin with ⟨_, _, _, hcnt⟩ | ⟨_, _, _, h0⟩
    · omega
    · exact h0
  have hv : ValidState I (orientBinaryLoop I) := by rcases hfin with h | h <;> exact h.1
  have hgood : ∀ x : Fin I.numAgents,
      GoodVertex I (initBinaryOwners I) x → GoodVertex I (orientBinaryLoop I) x := by
    rcases hfin with h | h <;> exact h.2.1
  have hefx : SingletonEFXInv I (orientBinaryLoop I) := by
    rcases hfin with h | h <;> exact h.2.2.1
  refine ⟨hv, fun x hx => ?_, hefx, hzero⟩
  exact (goodVertex_iff_mem_satSet_of_activeCount_zero hv.len_eq hzero x).1 (hgood x hx)

end OrientInvariants

end Papers.arxiv_2410_14272
