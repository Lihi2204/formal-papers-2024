module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianle Jiang, Yuhao Zhang, "Edge Arrival
   Online Matching: The Power of Free Disposal on Acyclic Graphs", arXiv:2410.21727,
   https://arxiv.org/abs/2410.21727. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge Arrival Online Matching with Free Disposal: Graphs, Matchings, and Primal-Dual

Core graph, arrival-sequence, matching, and online primal-dual definitions and lemmas for
*Edge Arrival Online Matching: The Power of Free Disposal on Acyclic Graphs*
(`arXiv:2410.21727`, Section 2).

## Main definitions

* `graphOfEdges`, `activeVerts`, `activeVertsFinset`: Underlying simple graph and active vertices
  of an edge-arrival sequence.
* `IsSimpleArrival`, `IsForestArrival`, `IsGrowingTreeArrival`, `IsWeightedGrowingTreeArrival`:
  Simple, forest (`SimpleGraph.IsAcyclic`), and growing-tree edge-arrival sequences.
* `IsEdgeMatching`, `IsFractionalMatching`, `incidentSum`, `fracCard`, `edgeWeight`,
  `matchingWeight`, `fracWeight`: Integral and fractional matchings for MCM and MWM.

## Main results

* `IsGrowingTreeArrival.isForestArrival`, `IsGrowingTreeArrival.isTree_induce`: Every growing-tree
  arrival is acyclic and every non-empty prefix induces a `SimpleGraph.IsTree`.
* `primalDual_weighted_frac`, `primalDual_weighted`, `primalDual_unweighted`: The Online
  Primal-Dual Framework lemma (Section 2.2, `main.tex:220-226`).
-/

public section

namespace Papers.arxiv_2410_21727

open scoped BigOperators

section GraphsAndArrivals

variable {V : Type*}

/-- The simple graph induced by a list of undirected edges `L`. -/
def graphOfEdges (L : List (Sym2 V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s(u, v) ∈ L
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem graphOfEdges_adj {L : List (Sym2 V)} {u v : V} :
    (graphOfEdges L).Adj u v ↔ u ≠ v ∧ s(u, v) ∈ L :=
  Iff.rfl

theorem graphOfEdges_nil : graphOfEdges ([] : List (Sym2 V)) = ⊥ := by
  ext u v
  simp

theorem graphOfEdges_mono {L₁ L₂ : List (Sym2 V)} (h : ∀ e ∈ L₁, e ∈ L₂) :
    graphOfEdges L₁ ≤ graphOfEdges L₂ :=
  fun _ _ huv ↦ ⟨huv.1, h _ huv.2⟩

theorem graphOfEdges_take_le (L : List (Sym2 V)) (k : ℕ) :
    graphOfEdges (L.take k) ≤ graphOfEdges L :=
  graphOfEdges_mono fun _ he ↦ List.mem_of_mem_take he

/-- The set of vertices incident to at least one edge in `L`. -/
def activeVerts (L : List (Sym2 V)) : Set V :=
  {v | ∃ e ∈ L, v ∈ e}

@[simp]
theorem mem_activeVerts_iff {L : List (Sym2 V)} {v : V} :
    v ∈ activeVerts L ↔ ∃ e ∈ L, v ∈ e :=
  Iff.rfl

theorem activeVerts_nil : activeVerts ([] : List (Sym2 V)) = ∅ := by
  ext v
  simp

theorem activeVerts_mono {L₁ L₂ : List (Sym2 V)} (h : ∀ e ∈ L₁, e ∈ L₂) :
    activeVerts L₁ ⊆ activeVerts L₂ :=
  fun _ ⟨e, he, hv⟩ ↦ ⟨e, h e he, hv⟩

/-- The finite set of vertices incident to at least one edge in `L`. -/
def activeVertsFinset [DecidableEq V] (L : List (Sym2 V)) : Finset V :=
  L.toFinset.biUnion Sym2.toFinset

@[simp]
theorem mem_activeVertsFinset_iff [DecidableEq V] {L : List (Sym2 V)} {v : V} :
    v ∈ activeVertsFinset L ↔ v ∈ activeVerts L := by
  simp [activeVertsFinset, activeVerts]

/-- An arrival sequence is simple if edges do not repeat and contain no self-loops. -/
structure IsSimpleArrival (L : List (Sym2 V)) : Prop where
  /-- No edge arrives more than once. -/
  nodup : L.Nodup
  /-- No edge is a self-loop. -/
  not_isDiag : ∀ e ∈ L, ¬ e.IsDiag

theorem IsSimpleArrival.nil : IsSimpleArrival ([] : List (Sym2 V)) :=
  ⟨List.nodup_nil, by simp⟩

theorem IsSimpleArrival.take {L : List (Sym2 V)} (h : IsSimpleArrival L) (k : ℕ) :
    IsSimpleArrival (L.take k) :=
  ⟨h.nodup.take, fun e he ↦ h.not_isDiag e (List.mem_of_mem_take he)⟩

theorem IsSimpleArrival.prefix {L₁ L₂ : List (Sym2 V)} (h : IsSimpleArrival L₂)
    (hp : L₁ <+: L₂) : IsSimpleArrival L₁ := by
  obtain ⟨t, rfl⟩ := hp
  exact ⟨(List.nodup_append.mp h.nodup).1,
    fun e he ↦ h.not_isDiag e (List.mem_append_left t he)⟩

theorem IsSimpleArrival.not_mem_of_append_singleton {L : List (Sym2 V)} {e : Sym2 V}
    (h : IsSimpleArrival (L ++ [e])) : e ∉ L := by
  have hnd := List.nodup_append.mp h.nodup
  intro hm
  exact hnd.2.2 e hm e (List.mem_singleton_self _) rfl

/-- A forest edge-arrival sequence: simple edge arrivals whose underlying graph is acyclic. -/
structure IsForestArrival (L : List (Sym2 V)) : Prop where
  /-- Simple edge sequence without duplicates or loops. -/
  simple : IsSimpleArrival L
  /-- The underlying graph is acyclic (a forest). -/
  acyclic : (graphOfEdges L).IsAcyclic

theorem IsForestArrival.nil : IsForestArrival ([] : List (Sym2 V)) := by
  refine ⟨IsSimpleArrival.nil, ?_⟩
  intro v p hp
  have hne := hp.ne_nil
  cases p with
  | nil => exact hne rfl
  | cons hadj _ => simp at hadj

theorem IsForestArrival.take {L : List (Sym2 V)} (h : IsForestArrival L) (k : ℕ) :
    IsForestArrival (L.take k) :=
  ⟨h.simple.take k, h.acyclic.anti (graphOfEdges_take_le L k)⟩

theorem IsForestArrival.prefix {L₁ L₂ : List (Sym2 V)} (h : IsForestArrival L₂)
    (hp : L₁ <+: L₂) : IsForestArrival L₁ :=
  ⟨h.simple.prefix hp, h.acyclic.anti (graphOfEdges_mono fun _ he ↦ hp.subset he)⟩

theorem IsForestArrival.of_append_singleton {L : List (Sym2 V)} {e : Sym2 V}
    (h : IsForestArrival (L ++ [e])) : IsForestArrival L := by
  simpa [List.take_left] using h.take L.length

theorem IsForestArrival.not_reachable_of_append_singleton {L : List (Sym2 V)} {u v : V}
    (h : IsForestArrival (L ++ [s(u, v)])) :
    u ≠ v ∧ s(u, v) ∉ L ∧ ¬ (graphOfEdges L).Reachable u v := by
  classical
  have hnotmem : s(u, v) ∉ L := h.simple.not_mem_of_append_singleton
  have hne : u ≠ v := by
    have hnd := h.simple.not_isDiag s(u, v) (by simp)
    simpa [Sym2.mk_isDiag_iff] using hnd
  refine ⟨hne, hnotmem, ?_⟩
  intro hreach
  obtain ⟨p⟩ := hreach
  let q := p.toPath
  have hle : graphOfEdges L ≤ graphOfEdges (L ++ [s(u, v)]) :=
    graphOfEdges_mono fun e he ↦ List.mem_append_left _ he
  have hadj : (graphOfEdges (L ++ [s(u, v)])).Adj v u :=
    ⟨hne.symm, by simp [Sym2.eq_swap]⟩
  have hnot_in_q : s(v, u) ∉ (q.1.mapLe hle).edges := by
    intro hmem
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hmem
    have hq_edge : (graphOfEdges L).Adj v u := by
      have hwalk : ∀ {a b : V} (r : (graphOfEdges L).Walk a b),
          s(v, u) ∈ r.edges → (graphOfEdges L).Adj v u := by
        intro a b r hr
        induction r with
        | nil => simp at hr
        | cons hstep rest ih =>
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hr
          rcases hr with heq | hr'
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hstep
            · exact hstep.symm
          · exact ih hr'
      exact hwalk q.1 hmem
    exact hnotmem (by simpa [Sym2.eq_swap] using hq_edge.2)
  have hpath_mapped : (q.1.mapLe hle).IsPath := q.2.mapLe hle
  have hcyc : (SimpleGraph.Walk.cons hadj (q.1.mapLe hle)).IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff (q.1.mapLe hle) hadj).mpr ⟨hpath_mapped, hnot_in_q⟩
  exact h.acyclic (SimpleGraph.Walk.cons hadj (q.1.mapLe hle)) hcyc

/-- A growing-tree arrival sequence: simple arrivals where every edge after the first
connects one previously active vertex (its parent) to one fresh vertex (a new leaf). -/
structure IsGrowingTreeArrival (L : List (Sym2 V)) : Prop where
  /-- Simple edge sequence without duplicates or loops. -/
  simple : IsSimpleArrival L
  /-- Every arriving edge after the first grows a new leaf from an existing vertex. -/
  grow : ∀ k, 0 < k → (hk : k < L.length) →
    ∃ u v, L[k] = s(u, v) ∧ u ∈ activeVerts (L.take k) ∧ v ∉ activeVerts (L.take k)

theorem IsGrowingTreeArrival.nil : IsGrowingTreeArrival ([] : List (Sym2 V)) :=
  ⟨IsSimpleArrival.nil, fun _ _ hk ↦ by simp at hk⟩

theorem IsGrowingTreeArrival.singleton {u v : V} (huv : u ≠ v) :
    IsGrowingTreeArrival [s(u, v)] := by
  refine ⟨⟨List.nodup_singleton _, fun e he ↦ ?_⟩, fun k hk0 hk ↦ ?_⟩
  · simp only [List.mem_singleton] at he
    subst he
    simpa [Sym2.mk_isDiag_iff] using huv
  · simp only [List.length_singleton] at hk
    omega

theorem IsGrowingTreeArrival.take {L : List (Sym2 V)} (h : IsGrowingTreeArrival L) (m : ℕ) :
    IsGrowingTreeArrival (L.take m) := by
  refine ⟨h.simple.take m, fun k hk0 hk ↦ ?_⟩
  have hkm : k < m := (lt_min_iff.mp (by simpa using hk)).1
  have hkL : k < L.length := (lt_min_iff.mp (by simpa using hk)).2
  obtain ⟨u, v, heq, hu, hv⟩ := h.grow k hk0 hkL
  refine ⟨u, v, ?_, ?_, ?_⟩
  · simpa [List.getElem_take] using heq
  · simpa [List.take_take, Nat.min_eq_left hkm.le] using hu
  · simpa [List.take_take, Nat.min_eq_left hkm.le] using hv

theorem IsGrowingTreeArrival.of_append_singleton {L : List (Sym2 V)} {e : Sym2 V}
    (h : IsGrowingTreeArrival (L ++ [e])) : IsGrowingTreeArrival L := by
  simpa [List.take_left] using h.take L.length

theorem IsGrowingTreeArrival.append_singleton {L : List (Sym2 V)} {u v : V}
    (hL : IsGrowingTreeArrival L) (huv : u ≠ v)
    (hstep : L = [] ∨ (u ∈ activeVerts L ∧ v ∉ activeVerts L)) :
    IsGrowingTreeArrival (L ++ [s(u, v)]) := by
  rcases hstep with rfl | ⟨hu, hv⟩
  · simpa using IsGrowingTreeArrival.singleton huv
  · have hnotmem : s(u, v) ∉ L := fun hmem ↦ hv ⟨s(u, v), hmem, by simp⟩
    refine ⟨⟨List.nodup_append.mpr ⟨hL.simple.nodup, List.nodup_singleton _,
      fun x hx y hy heq ↦ ?_⟩, fun e he ↦ ?_⟩, fun k hk0 hk ↦ ?_⟩
    · simp only [List.mem_singleton] at hy
      subst hy heq
      exact hnotmem hx
    · simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hL.simple.not_isDiag e he
      · simpa [Sym2.mk_isDiag_iff] using huv
    · rw [List.length_append, List.length_singleton] at hk
      by_cases hlt : k < L.length
      · obtain ⟨a, b, heq, ha, hb⟩ := hL.grow k hk0 hlt
        refine ⟨a, b, ?_, ?_, ?_⟩
        · rw [List.getElem_append_left hlt]; exact heq
        · rw [List.take_append_of_le_length hlt.le]; exact ha
        · rw [List.take_append_of_le_length hlt.le]; exact hb
      · have hkeq : k = L.length := by omega
        subst hkeq
        refine ⟨u, v, by simp, ?_, ?_⟩
        · simpa [List.take_left] using hu
        · simpa [List.take_left] using hv

private theorem isAcyclic_append_fresh_leaf {L : List (Sym2 V)} {u v : V}
    (hacyc : (graphOfEdges L).IsAcyclic) (hv : v ∉ activeVerts L) :
    (graphOfEdges (L ++ [s(u, v)])).IsAcyclic := by
  classical
  intro w p hp
  have hv_adj_only : ∀ x, (graphOfEdges (L ++ [s(u, v)])).Adj v x → x = u := by
    intro x hx
    simp only [graphOfEdges_adj, List.mem_append, List.mem_singleton] at hx
    rcases hx.2 with hmem | heq
    · exact absurd ⟨s(v, x), hmem, by simp⟩ hv
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hxv⟩ | ⟨_, hxu⟩
      · exact absurd hxv.symm hx.1
      · exact hxu
  have hno_v : v ∉ p.support := by
    intro hv_supp
    have hdeg2 : ∃ x y, x ≠ y ∧ (graphOfEdges (L ++ [s(u, v)])).Adj v x ∧
        (graphOfEdges (L ++ [s(u, v)])).Adj v y := by
      let p' := p.rotate v hv_supp
      have hp' : p'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hv_supp).mpr hp
      cases hpeq : p' with
      | nil => exact (hp'.ne_nil hpeq).elim
      | cons h1 rest =>
        cases hreq : rest with
        | nil => exact absurd rfl h1.ne
        | cons h2 rest2 =>
          rename_i x y
          rw [hpeq, hreq] at hp'
          set c := SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 rest2)
          have hpen_adj : (graphOfEdges (L ++ [s(u, v)])).Adj v c.penultimate :=
            (c.adj_penultimate hp'.not_nil).symm
          have hne_xy : x ≠ c.penultimate := by
            intro heq
            have hnodup := hp'.support_nodup
            have hlen3 : 3 ≤ c.length := hp'.three_le_length
            have htail_nodup : (x :: (SimpleGraph.Walk.cons h2 rest2).support.tail).Nodup := by
              simpa [c, SimpleGraph.Walk.support_cons] using hnodup
            have hpen_mem :
                c.penultimate ∈ (SimpleGraph.Walk.cons h2 rest2).support.tail := by
              have hlen_rest : 2 ≤ (SimpleGraph.Walk.cons h2 rest2).length := by
                have h1 : c.length = (SimpleGraph.Walk.cons h2 rest2).length + 1 := rfl
                omega
              have hpen_eq : c.penultimate = (SimpleGraph.Walk.cons h2 rest2).penultimate := by
                simp [c, SimpleGraph.Walk.penultimate]
              rw [hpen_eq]
              have hnotnil : ¬ (SimpleGraph.Walk.cons h2 rest2).Nil := by simp
              have hne0 : (SimpleGraph.Walk.cons h2 rest2).length - 1 ≠ 0 := by omega
              exact SimpleGraph.Walk.getVert_mem_tail_support hnotnil hne0
            rw [List.nodup_cons] at htail_nodup
            have hmem : ∀ (s : List V) {a b : V}, a = b → b ∈ s → a ∈ s :=
              fun _ _ _ h hm ↦ h ▸ hm
            exact htail_nodup.1 (hmem _ heq hpen_mem)
          exact ⟨x, c.penultimate, hne_xy, h1, hpen_adj⟩
    obtain ⟨x, y, hxy, hx, hy⟩ := hdeg2
    exact hxy ((hv_adj_only x hx).trans (hv_adj_only y hy).symm)
  have htransfer : ∀ {a b : V} (q : (graphOfEdges (L ++ [s(u, v)])).Walk a b),
      v ∉ q.support → ∃ q' : (graphOfEdges L).Walk a b, q'.edges = q.edges ∧
        q'.support = q.support := by
    intro a b q hq
    induction q with
    | nil => exact ⟨.nil, rfl, rfl⟩
    | cons hadj rest ih =>
      rename_i a₁ b₁ c₁
      have ha_ne : a₁ ≠ v := fun heq ↦ hq (by rw [SimpleGraph.Walk.support_cons, heq]; simp)
      have hrest_no : v ∉ rest.support := fun hm ↦ hq (by simp [hm])
      have hb_ne : b₁ ≠ v := fun heq ↦ hrest_no (heq ▸ rest.start_mem_support)
      have hadjL : (graphOfEdges L).Adj a₁ b₁ := by
        refine ⟨hadj.1, ?_⟩
        have hm := hadj.2
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | heq
        · exact hm
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact absurd rfl hb_ne
          · exact absurd rfl ha_ne
      obtain ⟨r', hre, hrs⟩ := ih hrest_no
      exact ⟨.cons hadjL r', by simp [hre], by simp [hrs]⟩
  obtain ⟨p', hpe, hps⟩ := htransfer p hno_v
  have hp'_cyc : p'.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨by rw [hpe]; exact hp.edges_nodup⟩, ?_, by rw [hps]; exact hp.support_nodup⟩
    intro hnil
    rw [hnil] at hpe
    have hlen := hp.three_le_length
    rw [← SimpleGraph.Walk.length_edges, ← hpe] at hlen
    simp at hlen
  exact hacyc p' hp'_cyc

/-- Every growing-tree arrival sequence is a forest arrival sequence. -/
theorem IsGrowingTreeArrival.isForestArrival {L : List (Sym2 V)}
    (h : IsGrowingTreeArrival L) : IsForestArrival L := by
  refine ⟨h.simple, ?_⟩
  induction L using List.reverseRecOn with
  | nil => exact IsForestArrival.nil.acyclic
  | append_singleton L e ih =>
    have hL : IsGrowingTreeArrival L := h.of_append_singleton
    by_cases hnil : L = []
    · subst hnil
      intro w p hp
      induction e using Sym2.ind with
      | _ u v =>
        have hlen3 : 3 ≤ p.edges.length := by
          rw [SimpleGraph.Walk.length_edges]
          exact hp.three_le_length
        have hsub : ∀ {a b : V} (r : (graphOfEdges [s(u, v)]).Walk a b),
            ∀ x ∈ r.edges, x = s(u, v) := by
          intro a b r x hx
          induction r with
          | nil => simp at hx
          | cons hadj rest ihp =>
            simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hx
            rcases hx with rfl | hx'
            · simpa using hadj.2
            · exact ihp hx'
        have hnodup := hp.edges_nodup
        have h0 : p.edges[0]'(by omega) = s(u, v) := hsub p _ (List.getElem_mem _)
        have h1 : p.edges[1]'(by omega) = s(u, v) := hsub p _ (List.getElem_mem _)
        have hneq : p.edges[0]'(by omega) ≠ p.edges[1]'(by omega) :=
          hnodup.getElem_inj_iff.ne.mpr (by omega)
        exact hneq (h0.trans h1.symm)
    · have hlen_pos : 0 < L.length := List.length_pos_iff.mpr hnil
      have hk : L.length < (L ++ [e]).length := by simp
      obtain ⟨u, v, heq, _, hv⟩ := h.grow L.length hlen_pos hk
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton] at heq
      rw [List.take_left] at hv
      subst heq
      exact isAcyclic_append_fresh_leaf (ih hL) hv

/-- Every non-empty prefix of a growing-tree arrival induces a `SimpleGraph.IsTree` on its
active vertex set. -/
theorem IsGrowingTreeArrival.isTree_induce {L : List (Sym2 V)}
    (h : IsGrowingTreeArrival L) (hne : L ≠ []) :
    ((graphOfEdges L).induce (activeVerts L)).IsTree := by
  refine ⟨?_, ?_⟩
  · induction L using List.reverseRecOn with
    | nil => exact absurd rfl hne
    | append_singleton L e ih =>
      by_cases hLnil : L = []
      · subst hLnil
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by
            have := h.simple.not_isDiag s(u, v) (by simp)
            simpa [Sym2.mk_isDiag_iff] using this
          have hu_mem : u ∈ activeVerts ([] ++ [s(u, v)]) := ⟨s(u, v), by simp, by simp⟩
          have : Nonempty (activeVerts ([] ++ [s(u, v)])) := ⟨⟨u, hu_mem⟩⟩
          refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
          simp only [List.nil_append, mem_activeVerts_iff, List.mem_singleton, exists_eq_left,
            Sym2.mem_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable ⟨huv, by simp⟩
          · exact SimpleGraph.Adj.reachable ⟨huv.symm, by simp [Sym2.eq_swap]⟩
          · exact SimpleGraph.Reachable.refl _
      · have hL : IsGrowingTreeArrival L := h.of_append_singleton
        have hconnL := ih hL hLnil
        have hlen_pos : 0 < L.length := List.length_pos_iff.mpr hLnil
        obtain ⟨u, v, heq, hu, hv⟩ := h.grow L.length hlen_pos (by simp)
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_singleton] at heq
        rw [List.take_left] at hu hv
        subst heq
        have huv : u ≠ v := fun heq ↦ hv (heq ▸ hu)
        have hu' : u ∈ activeVerts (L ++ [s(u, v)]) :=
          activeVerts_mono (fun _ hx ↦ List.mem_append_left _ hx) hu
        have : Nonempty (activeVerts (L ++ [s(u, v)])) := ⟨⟨u, hu'⟩⟩
        have hlift : ∀ x y : activeVerts L,
            ((graphOfEdges (L ++ [s(u, v)])).induce (activeVerts (L ++ [s(u, v)]))).Reachable
              ⟨x.1, activeVerts_mono (fun _ hm ↦ List.mem_append_left _ hm) x.2⟩
              ⟨y.1, activeVerts_mono (fun _ hm ↦ List.mem_append_left _ hm) y.2⟩ := by
          intro x y
          obtain ⟨p⟩ := hconnL x y
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons hadj rest ihr =>
            rename_i a b c
            have hadj' :
                ((graphOfEdges (L ++ [s(u, v)])).induce (activeVerts (L ++ [s(u, v)]))).Adj
                  ⟨a.1, activeVerts_mono (fun _ hm ↦ List.mem_append_left _ hm) a.2⟩
                  ⟨b.1, activeVerts_mono (fun _ hm ↦ List.mem_append_left _ hm) b.2⟩ :=
              ⟨hadj.1, List.mem_append_left _ hadj.2⟩
            exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadj') ihr
        have hreach_u : ∀ x : activeVerts (L ++ [s(u, v)]),
            ((graphOfEdges (L ++ [s(u, v)])).induce (activeVerts (L ++ [s(u, v)]))).Reachable
              x ⟨u, hu'⟩ := by
          intro ⟨x, hx⟩
          obtain ⟨e', he', hxe'⟩ := hx
          simp only [List.mem_append, List.mem_singleton] at he'
          rcases he' with he' | rfl
          · exact hlift ⟨x, ⟨e', he', hxe'⟩⟩ ⟨u, hu⟩
          · simp only [Sym2.mem_iff] at hxe'
            rcases hxe' with rfl | rfl
            · exact SimpleGraph.Reachable.refl _
            · exact SimpleGraph.Adj.reachable ⟨huv.symm, by simp [Sym2.eq_swap]⟩
        exact ⟨fun x y ↦ (hreach_u x).trans (hreach_u y).symm⟩
  · have hacyc := h.isForestArrival.acyclic
    intro w p hp
    let f : ((graphOfEdges L).induce (activeVerts L)) ↪g graphOfEdges L :=
      SimpleGraph.Embedding.induce (activeVerts L)
    exact hacyc (p.map f.toHom) (hp.map f.injective)

end GraphsAndArrivals

section MatchingsAndPrimalDual

variable {V : Type*}

/-- A finite set of edges `M` is an integral matching on arrival sequence `L` if every edge of `M`
belongs to `L`, is not a self-loop, and distinct edges in `M` share no vertices. -/
structure IsEdgeMatching (L : List (Sym2 V)) (M : Finset (Sym2 V)) : Prop where
  /-- Every edge in `M` arrived in `L`. -/
  mem_edges : ∀ e ∈ M, e ∈ L
  /-- No edge in `M` is a self-loop. -/
  not_isDiag : ∀ e ∈ M, ¬ e.IsDiag
  /-- Distinct edges in `M` share no common vertex. -/
  disjoint : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂

theorem IsEdgeMatching.empty (L : List (Sym2 V)) : IsEdgeMatching L ∅ :=
  ⟨by simp, by simp, by simp⟩

theorem IsEdgeMatching.subset {L : List (Sym2 V)} {M₁ M₂ : Finset (Sym2 V)}
    (hM₂ : IsEdgeMatching L M₂) (hsub : M₁ ⊆ M₂) : IsEdgeMatching L M₁ :=
  ⟨fun e he ↦ hM₂.mem_edges e (hsub he), fun e he ↦ hM₂.not_isDiag e (hsub he),
    fun e₁ h1 e₂ h2 hne v hv ↦ hM₂.disjoint e₁ (hsub h1) e₂ (hsub h2) hne v hv⟩

theorem IsEdgeMatching.mono {L₁ L₂ : List (Sym2 V)} {M : Finset (Sym2 V)}
    (hM : IsEdgeMatching L₁ M) (hsub : ∀ e ∈ L₁, e ∈ L₂) : IsEdgeMatching L₂ M :=
  ⟨fun e he ↦ hsub e (hM.mem_edges e he), hM.not_isDiag, hM.disjoint⟩

/-- Every `IsEdgeMatching L M` induces a Mathlib `SimpleGraph.Subgraph.IsMatching` on
`graphOfEdges L`. -/
def IsEdgeMatching.toSubgraph {L : List (Sym2 V)} {M : Finset (Sym2 V)}
    (hM : IsEdgeMatching L M) : (graphOfEdges L).Subgraph where
  verts := {v | ∃ e ∈ M, v ∈ e}
  Adj u v := u ≠ v ∧ s(u, v) ∈ M
  adj_sub {u v} h := ⟨h.1, hM.mem_edges s(u, v) h.2⟩
  edge_vert {u v} h := ⟨s(u, v), h.2, by simp⟩
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩

theorem IsEdgeMatching.toSubgraph_isMatching {L : List (Sym2 V)} {M : Finset (Sym2 V)}
    (hM : IsEdgeMatching L M) : hM.toSubgraph.IsMatching := by
  intro v ⟨e, he, hve⟩
  classical
  let w := Sym2.Mem.other' hve
  have heq : s(v, w) = e := Sym2.other_spec' hve
  have hvw : v ≠ w := by
    intro h
    have hdiag : e.IsDiag := by
      rw [← heq, h]
      exact Sym2.mk_isDiag_iff.mpr rfl
    exact hM.not_isDiag e he hdiag
  refine ⟨w, ⟨hvw, heq.symm ▸ he⟩, ?_⟩
  intro w' ⟨_, hw'M⟩
  by_contra hne
  have he_ne : s(v, w') ≠ e := by
    intro heq'
    rw [← heq, Sym2.eq_iff] at heq'
    rcases heq' with ⟨_, hww'⟩ | ⟨hvw'', _⟩
    · exact hne hww'
    · exact hvw hvw''
  exact hM.disjoint s(v, w') hw'M e he he_ne v (by simp) hve

/-- The total fractional matching mass incident to vertex `v` over edges in `L`. -/
def incidentSum [DecidableEq V] (L : List (Sym2 V)) (x : Sym2 V → ℝ) (v : V) : ℝ :=
  ∑ e ∈ L.toFinset.filter (v ∈ ·), x e

theorem incidentSum_eq_sum [DecidableEq V] (L : List (Sym2 V)) (x : Sym2 V → ℝ) (v : V) :
    incidentSum L x v = ∑ e ∈ L.toFinset.filter (v ∈ ·), x e := by rfl

theorem incidentSum_congr [DecidableEq V] {L : List (Sym2 V)} {x y : Sym2 V → ℝ} {v : V}
    (h : ∀ e ∈ L, v ∈ e → x e = y e) :
    incidentSum L x v = incidentSum L y v :=
  Finset.sum_congr rfl fun e he ↦
    h e (List.mem_toFinset.mp (Finset.mem_filter.mp he).1) (Finset.mem_filter.mp he).2

theorem incidentSum_append_singleton [DecidableEq V] {L : List (Sym2 V)} {e : Sym2 V}
    (hnot : e ∉ L) (x : Sym2 V → ℝ) {w : V} (hw : w ∈ e) :
    incidentSum (L ++ [e]) x w = incidentSum L x w + x e := by
  unfold incidentSum
  have hfilt : (L ++ [e]).toFinset.filter (w ∈ ·) = insert e (L.toFinset.filter (w ∈ ·)) := by
    ext a
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_append, List.mem_singleton,
      Finset.mem_insert]
    constructor
    · rintro ⟨ha | rfl, hwa⟩
      · exact Or.inr ⟨ha, hwa⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨ha, hwa⟩)
      · exact ⟨Or.inr rfl, hw⟩
      · exact ⟨Or.inl ha, hwa⟩
  rw [hfilt, Finset.sum_insert (by simp [hnot]), add_comm]

/-- A fractional matching on `L` assigns non-negative fractions supported on `L` with
incident sum at most `1` at every vertex. -/
structure IsFractionalMatching [DecidableEq V] (L : List (Sym2 V)) (x : Sym2 V → ℝ) : Prop where
  /-- Every edge fraction is non-negative. -/
  nonneg : ∀ e, 0 ≤ x e
  /-- Unarrived edges have zero matched fraction. -/
  zero_of_notMem : ∀ e, e ∉ L → x e = 0
  /-- Total incident matched fraction at each vertex is at most `1`. -/
  incident_le_one : ∀ v, incidentSum L x v ≤ 1

/-- The total fractional cardinality of `x` on `L`. -/
def fracCard [DecidableEq V] (L : List (Sym2 V)) (x : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ L.toFinset, x e

theorem fracCard_eq_sum [DecidableEq V] (L : List (Sym2 V)) (x : Sym2 V → ℝ) :
    fracCard L x = ∑ e ∈ L.toFinset, x e := by rfl

/-- The indicator fractional matching of an integral matching `M`. -/
def matchingIndicator [DecidableEq V] (M : Finset (Sym2 V)) : Sym2 V → ℝ :=
  fun e ↦ if e ∈ M then 1 else 0

theorem IsEdgeMatching.indicator_isFractionalMatching [DecidableEq V]
    {L : List (Sym2 V)} {M : Finset (Sym2 V)} (hM : IsEdgeMatching L M) :
    IsFractionalMatching L (matchingIndicator M) := by
  refine ⟨fun e ↦ by unfold matchingIndicator; split_ifs <;> norm_num,
    fun e he ↦ by
      unfold matchingIndicator
      split_ifs with hm
      · exact absurd (hM.mem_edges e hm) he
      · rfl,
    fun v ↦ ?_⟩
  unfold incidentSum matchingIndicator
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : ({e ∈ L.toFinset.filter (v ∈ ·) | e ∈ M}).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro e₁ h1 e₂ h2
    simp only [Finset.mem_filter] at h1 h2
    by_contra hne
    exact hM.disjoint e₁ h1.2 e₂ h2.2 hne v h1.1.2 h2.1.2
  exact_mod_cast hcard

/-- Extract the edge list of a weighted arrival sequence. -/
def arrivalEdges (L : List (Sym2 V × ℝ)) : List (Sym2 V) :=
  L.map Prod.fst

theorem arrivalEdges_eq_map (L : List (Sym2 V × ℝ)) : arrivalEdges L = L.map Prod.fst := by rfl

@[simp]
theorem arrivalEdges_nil : arrivalEdges ([] : List (Sym2 V × ℝ)) = [] := by rfl

@[simp]
theorem arrivalEdges_append (L₁ L₂ : List (Sym2 V × ℝ)) :
    arrivalEdges (L₁ ++ L₂) = arrivalEdges L₁ ++ arrivalEdges L₂ :=
  List.map_append

@[simp]
theorem arrivalEdges_singleton (p : Sym2 V × ℝ) : arrivalEdges [p] = [p.1] := by rfl

theorem arrivalEdges_take (L : List (Sym2 V × ℝ)) (k : ℕ) :
    arrivalEdges (L.take k) = (arrivalEdges L).take k := by
  simp [arrivalEdges, List.map_take]

theorem length_arrivalEdges (L : List (Sym2 V × ℝ)) : (arrivalEdges L).length = L.length := by
  simp [arrivalEdges]

/-- A weighted arrival sequence is valid if its edges form a simple arrival and all weights are
non-negative. -/
structure IsValidWeightedArrival (L : List (Sym2 V × ℝ)) : Prop where
  /-- The underlying edges form a simple arrival. -/
  simple : IsSimpleArrival (arrivalEdges L)
  /-- All edge weights are non-negative. -/
  nonneg : ∀ p ∈ L, 0 ≤ p.2

/-- A valid weighted growing-tree arrival sequence. -/
structure IsWeightedGrowingTreeArrival (L : List (Sym2 V × ℝ)) : Prop where
  /-- The underlying edges form a growing-tree arrival. -/
  growingTree : IsGrowingTreeArrival (arrivalEdges L)
  /-- All edge weights are non-negative. -/
  nonneg : ∀ p ∈ L, 0 ≤ p.2

theorem IsWeightedGrowingTreeArrival.take {L : List (Sym2 V × ℝ)}
    (h : IsWeightedGrowingTreeArrival L) (k : ℕ) :
    IsWeightedGrowingTreeArrival (L.take k) :=
  ⟨by rw [arrivalEdges_take]; exact h.growingTree.take k,
    fun p hp ↦ h.nonneg p (List.mem_of_mem_take hp)⟩

theorem IsWeightedGrowingTreeArrival.of_append_singleton {L : List (Sym2 V × ℝ)}
    {p : Sym2 V × ℝ} (h : IsWeightedGrowingTreeArrival (L ++ [p])) :
    IsWeightedGrowingTreeArrival L := by
  simpa [List.take_left] using h.take L.length

/-- Look up the weight of edge `e` in a weighted arrival sequence `L`
(defaulting to `0` if absent). -/
def edgeWeight [DecidableEq V] (L : List (Sym2 V × ℝ)) (e : Sym2 V) : ℝ :=
  ((L.find? (fun p ↦ decide (p.1 = e))).map Prod.snd).getD 0

theorem edgeWeight_eq_of_mem [DecidableEq V] {L : List (Sym2 V × ℝ)}
    (hnodup : (arrivalEdges L).Nodup) {e : Sym2 V} {w : ℝ} (hmem : (e, w) ∈ L) :
    edgeWeight L e = w := by
  induction L with
  | nil => simp at hmem
  | cons p rest ih =>
    simp only [arrivalEdges, List.map_cons, List.nodup_cons] at hnodup
    simp only [List.mem_cons] at hmem
    unfold edgeWeight
    rcases hmem with rfl | hmem'
    · simp
    · have hne : p.1 ≠ e := by
        intro heq
        apply hnodup.1
        rw [heq]
        exact List.mem_map_of_mem hmem'
      rw [List.find?_cons_of_neg (by simp [hne])]
      exact ih hnodup.2 hmem'

theorem edgeWeight_nonneg [DecidableEq V] {L : List (Sym2 V × ℝ)}
    (hw : ∀ p ∈ L, 0 ≤ p.2) (e : Sym2 V) : 0 ≤ edgeWeight L e := by
  unfold edgeWeight
  cases hfind : L.find? (fun p ↦ decide (p.1 = e)) with
  | none => simp
  | some p =>
    simp only [Option.map_some, Option.getD_some]
    exact hw p (List.mem_of_find?_eq_some hfind)

theorem edgeWeight_append_of_mem [DecidableEq V] {L₁ L₂ : List (Sym2 V × ℝ)}
    (hnodup : (arrivalEdges (L₁ ++ L₂)).Nodup) {e : Sym2 V} (he : e ∈ arrivalEdges L₁) :
    edgeWeight (L₁ ++ L₂) e = edgeWeight L₁ e := by
  obtain ⟨⟨e', w⟩, hmem, rfl⟩ := List.mem_map.mp he
  have hnodup1 : (arrivalEdges L₁).Nodup := by
    rw [arrivalEdges_append, List.nodup_append] at hnodup
    exact hnodup.1
  rw [edgeWeight_eq_of_mem hnodup (List.mem_append_left _ hmem),
    edgeWeight_eq_of_mem hnodup1 hmem]

/-- Total weight of an integral matching `M` on weighted arrival `L`. -/
def matchingWeight [DecidableEq V] (L : List (Sym2 V × ℝ)) (M : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ M, edgeWeight L e

theorem matchingWeight_eq_sum [DecidableEq V] (L : List (Sym2 V × ℝ)) (M : Finset (Sym2 V)) :
    matchingWeight L M = ∑ e ∈ M, edgeWeight L e := by rfl

/-- Total weight of a fractional matching `x` on weighted arrival `L`. -/
def fracWeight [DecidableEq V] (L : List (Sym2 V × ℝ)) (x : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ (arrivalEdges L).toFinset, x e * edgeWeight L e

theorem fracWeight_eq_sum [DecidableEq V] (L : List (Sym2 V × ℝ)) (x : Sym2 V → ℝ) :
    fracWeight L x = ∑ e ∈ (arrivalEdges L).toFinset, x e * edgeWeight L e := by rfl

theorem fracWeight_matchingIndicator [DecidableEq V] {L : List (Sym2 V × ℝ)}
    {M : Finset (Sym2 V)} (hM : IsEdgeMatching (arrivalEdges L) M) :
    fracWeight L (matchingIndicator M) = matchingWeight L M := by
  unfold fracWeight matchingWeight matchingIndicator
  have hsub : M ⊆ (arrivalEdges L).toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (hM.mem_edges e he)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun e he ↦ by simp [he]
  · intro e _ hnot
    simp [hnot]

/-- Online Primal-Dual Framework (Section 2.2, `main.tex:220-226`), weighted fractional version:
if non-negative dual variables `α` satisfy reverse weak duality `∑ α ≤ P` and `c`-approximate
dual feasibility `α(u) + α(v) ≥ c · w(u, v)` on every arrived edge, then `P ≥ c · P'` for every
feasible fractional matching `y`. -/
theorem primalDual_weighted_frac [DecidableEq V] {L : List (Sym2 V × ℝ)}
    (hL : IsSimpleArrival (arrivalEdges L)) {x y : Sym2 V → ℝ}
    (hy : IsFractionalMatching (arrivalEdges L) y)
    {c : ℝ} {α : V → ℝ}
    (hα_nonneg : ∀ v, 0 ≤ α v)
    (hrev : ∑ v ∈ activeVertsFinset (arrivalEdges L), α v ≤ fracWeight L x)
    (hdual : ∀ e ∈ arrivalEdges L, ∀ u v, e = s(u, v) →
      c * edgeWeight L e ≤ α u + α v) :
    c * fracWeight L y ≤ fracWeight L x := by
  have hstep1 : c * fracWeight L y ≤
      ∑ e ∈ (arrivalEdges L).toFinset, y e * (∑ v ∈ e.toFinset, α v) := by
    unfold fracWeight
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    have heL : e ∈ arrivalEdges L := List.mem_toFinset.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by
        have := hL.not_isDiag s(u, v) heL
        simpa [Sym2.mk_isDiag_iff] using this
      have hsum_e : ∑ z ∈ s(u, v).toFinset, α z = α u + α v := by
        rw [Sym2.toFinset_mk_eq, Finset.sum_pair huv]
      rw [hsum_e]
      have hdu := hdual s(u, v) heL u v rfl
      have hy0 : 0 ≤ y s(u, v) := hy.nonneg s(u, v)
      calc c * (y s(u, v) * edgeWeight L s(u, v))
          = y s(u, v) * (c * edgeWeight L s(u, v)) := by ring
        _ ≤ y s(u, v) * (α u + α v) := mul_le_mul_of_nonneg_left hdu hy0
  have hstep2 : ∑ e ∈ (arrivalEdges L).toFinset, y e * (∑ v ∈ e.toFinset, α v) =
      ∑ v ∈ activeVertsFinset (arrivalEdges L), α v * incidentSum (arrivalEdges L) y v := by
    have h1 : ∀ e ∈ (arrivalEdges L).toFinset,
        y e * (∑ v ∈ e.toFinset, α v) =
          ∑ v ∈ activeVertsFinset (arrivalEdges L), if v ∈ e then α v * y e else 0 := by
      intro e he
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : (activeVertsFinset (arrivalEdges L)).filter (fun v ↦ v ∈ e) = e.toFinset := by
        ext v
        simp only [Finset.mem_filter, mem_activeVertsFinset_iff, mem_activeVerts_iff,
          Sym2.mem_toFinset]
        exact ⟨fun h ↦ h.2, fun hv ↦ ⟨⟨e, List.mem_toFinset.mp he, hv⟩, hv⟩⟩
      rw [hfilt]
      exact Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    unfold incidentSum
    rw [Finset.mul_sum, Finset.sum_filter]
  have hstep3 : ∑ v ∈ activeVertsFinset (arrivalEdges L), α v * incidentSum (arrivalEdges L) y v ≤
      ∑ v ∈ activeVertsFinset (arrivalEdges L), α v := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    calc α v * incidentSum (arrivalEdges L) y v
        ≤ α v * 1 := mul_le_mul_of_nonneg_left (hy.incident_le_one v) (hα_nonneg v)
      _ = α v := mul_one _
  linarith

/-- Online Primal-Dual Framework (Section 2.2, `main.tex:220-226`), weighted integral version. -/
theorem primalDual_weighted [DecidableEq V] {L : List (Sym2 V × ℝ)}
    (hL : IsSimpleArrival (arrivalEdges L)) {x : Sym2 V → ℝ}
    {M : Finset (Sym2 V)} (hM : IsEdgeMatching (arrivalEdges L) M)
    {c : ℝ} {α : V → ℝ}
    (hα_nonneg : ∀ v, 0 ≤ α v)
    (hrev : ∑ v ∈ activeVertsFinset (arrivalEdges L), α v ≤ fracWeight L x)
    (hdual : ∀ e ∈ arrivalEdges L, ∀ u v, e = s(u, v) →
      c * edgeWeight L e ≤ α u + α v) :
    c * matchingWeight L M ≤ fracWeight L x := by
  rw [← fracWeight_matchingIndicator hM]
  exact primalDual_weighted_frac hL hM.indicator_isFractionalMatching hα_nonneg hrev hdual

/-- Online Primal-Dual Framework (Section 2.2, `main.tex:220-226`), unweighted MCM version. -/
theorem primalDual_unweighted [DecidableEq V] {L : List (Sym2 V)}
    (hL : IsSimpleArrival L) {x : Sym2 V → ℝ}
    {M : Finset (Sym2 V)} (hM : IsEdgeMatching L M)
    {c : ℝ} {α : V → ℝ}
    (hα_nonneg : ∀ v, 0 ≤ α v)
    (hrev : ∑ v ∈ activeVertsFinset L, α v ≤ fracCard L x)
    (hdual : ∀ e ∈ L, ∀ u v, e = s(u, v) → c ≤ α u + α v) :
    c * (M.card : ℝ) ≤ fracCard L x := by
  let Lw : List (Sym2 V × ℝ) := L.map (fun e ↦ (e, (1 : ℝ)))
  have hedges : arrivalEdges Lw = L := by
    simp [Lw, arrivalEdges, Function.comp_def]
  have hw1 : ∀ e ∈ L, edgeWeight Lw e = 1 := by
    intro e he
    have hnodup : (arrivalEdges Lw).Nodup := hedges ▸ hL.nodup
    exact edgeWeight_eq_of_mem hnodup (List.mem_map_of_mem he)
  have hM' : IsEdgeMatching (arrivalEdges Lw) M := hedges.symm ▸ hM
  have hfrac : fracWeight Lw x = fracCard L x := by
    unfold fracWeight fracCard
    rw [hedges]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [hw1 e (List.mem_toFinset.mp he), mul_one]
  have hmwt : matchingWeight Lw M = (M.card : ℝ) := by
    unfold matchingWeight
    calc ∑ e ∈ M, edgeWeight Lw e
        = ∑ _e ∈ M, (1 : ℝ) := Finset.sum_congr rfl fun e he ↦ hw1 e (hM.mem_edges e he)
      _ = (M.card : ℝ) := by simp
  have hrev' : ∑ v ∈ activeVertsFinset (arrivalEdges Lw), α v ≤ fracWeight Lw x := by
    rw [hedges, hfrac]
    exact hrev
  rw [← hmwt, ← hfrac]
  refine primalDual_weighted (hedges.symm ▸ hL) hM' hα_nonneg hrev' ?_
  intro e he u v heq
  rw [hedges] at he
  rw [hw1 e he, mul_one]
  exact hdual e he u v heq

end MatchingsAndPrimalDual

end Papers.arxiv_2410_21727

end
