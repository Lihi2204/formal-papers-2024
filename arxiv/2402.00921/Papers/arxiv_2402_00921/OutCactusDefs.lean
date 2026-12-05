module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Allocation of
   Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction",
   arXiv:2402.00921, https://arxiv.org/abs/2402.00921. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00921.Defs
public import Papers.arxiv_2402_00921.OutTree
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Section 5 (Part 2a): Cactus and Out-Cactus Definitions and Structural Lemmas

Definitions of undirected cactus graphs (`IsCactus`) and directed out-cacti (`IsOutCactus`) from
Section 5 of `arXiv:2402.00921` (*Allocation of Indivisible Items with a Common Preference Graph:
Minimizing Total Dissatisfaction*), together with their structural properties (chordlessness,
cycle-incidence degree 2, in-degree at most 2, non-sink unique parents, and closure under deleting
sink-closed sets).

## Main definitions

* `Papers.arxiv_2402_00921.IsCactus`: undirected graph in which every edge lies in at most one
  simple cycle.
* `Papers.arxiv_2402_00921.IsOutCactus`: DAG `G` with dedicated root `r` whose underlying
  undirected graph is a cactus, `r` is the unique source, and every simple cycle `C` has a unique
  source `s`, a unique sink `t`, and all arcs entering `C` from outside `C` have head `s`.

## Main results

* `Papers.arxiv_2402_00921.IsCactus.no_chord`: every simple cycle in a cactus is chordless.
* `Papers.arxiv_2402_00921.IsOutCactus.card_inNeighbors_le_two`: every vertex in a finite
  out-cactus has in-degree at most 2 (`main.tex` line 1208).
* `Papers.arxiv_2402_00921.IsOutCactus.induce_of_sinkClosed`: deleting a sink-closed subset
  avoiding the root preserves `IsOutCactus`.

## References

* N. Chiarelli, C. Dallard, A. Darmann, S. Lendl, M. Milanič, P. Muršič, U. Pferschy,
  *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total
  Dissatisfaction*, arXiv:2402.00921, Section 5.
-/

namespace Papers.arxiv_2402_00921

open Relation

public section

/-! ### Cactus graphs and out-cactus digraphs -/

/-- An undirected simple graph `H` is a *cactus graph* (`main.tex` line 1177) if every edge lies
in at most one simple cycle (equivalently, any two simple cycles sharing an edge have the same
edge set). -/
def IsCactus {V : Type*} (H : SimpleGraph V) : Prop :=
  ∀ {u₁ u₂ : V} (c₁ : H.Walk u₁ u₁) (c₂ : H.Walk u₂ u₂),
    c₁.IsCycle → c₂.IsCycle →
    (∃ e, e ∈ c₁.edges ∧ e ∈ c₂.edges) →
    ∀ e, e ∈ c₁.edges ↔ e ∈ c₂.edges

theorem isCactus_iff {V : Type*} {H : SimpleGraph V} :
    IsCactus H ↔
      ∀ {u₁ u₂ : V} (c₁ : H.Walk u₁ u₁) (c₂ : H.Walk u₂ u₂),
        c₁.IsCycle → c₂.IsCycle →
        (∃ e, e ∈ c₁.edges ∧ e ∈ c₂.edges) →
        ∀ e, e ∈ c₁.edges ↔ e ∈ c₂.edges := by rfl

/-- A directed graph `G` with dedicated root vertex `r` is an *out-cactus* (`main.tex`
line 1179) if:
1. `G` is a DAG whose underlying undirected graph is a cactus;
2. `r` is the unique source of `G`;
3. For every simple cycle `c` of `underlying G`, the subgraph on `c.support` has a unique source
   `s` and a unique sink `t`, and every arc entering `c` from outside `c.support` has head `s`. -/
def IsOutCactus {V : Type*} (G : Digraph V) (r : V) : Prop :=
  IsDAG G ∧
  IsCactus (underlying G) ∧
  (IsSource G r ∧ ∀ v : V, IsSource G v → v = r) ∧
  ∀ {u : V} (c : (underlying G).Walk u u), c.IsCycle →
    (∃ s ∈ c.support,
      (∀ x ∈ c.support, ¬ G.Adj x s) ∧
      (∀ v ∈ c.support, (∀ x ∈ c.support, ¬ G.Adj x v) → v = s) ∧
      (∀ a b : V, a ∉ c.support → b ∈ c.support → G.Adj a b → b = s)) ∧
    (∃ t ∈ c.support,
      (∀ x ∈ c.support, ¬ G.Adj t x) ∧
      (∀ v ∈ c.support, (∀ x ∈ c.support, ¬ G.Adj v x) → v = t))

theorem isOutCactus_iff {V : Type*} {G : Digraph V} {r : V} :
    IsOutCactus G r ↔
      IsDAG G ∧
      IsCactus (underlying G) ∧
      (IsSource G r ∧ ∀ v : V, IsSource G v → v = r) ∧
      ∀ {u : V} (c : (underlying G).Walk u u), c.IsCycle →
        (∃ s ∈ c.support,
          (∀ x ∈ c.support, ¬ G.Adj x s) ∧
          (∀ v ∈ c.support, (∀ x ∈ c.support, ¬ G.Adj x v) → v = s) ∧
          (∀ a b : V, a ∉ c.support → b ∈ c.support → G.Adj a b → b = s)) ∧
        (∃ t ∈ c.support,
          (∀ x ∈ c.support, ¬ G.Adj t x) ∧
          (∀ v ∈ c.support, (∀ x ∈ c.support, ¬ G.Adj v x) → v = t)) := by rfl

theorem IsOutCactus.isDAG {V : Type*} {G : Digraph V} {r : V} (h : IsOutCactus G r) : IsDAG G :=
  h.1

theorem IsOutCactus.isCactus {V : Type*} {G : Digraph V} {r : V} (h : IsOutCactus G r) :
    IsCactus (underlying G) := h.2.1

theorem IsOutCactus.root_isSource {V : Type*} {G : Digraph V} {r : V} (h : IsOutCactus G r) :
    IsSource G r := h.2.2.1.1

theorem IsOutCactus.eq_root_of_isSource {V : Type*} {G : Digraph V} {r : V} (h : IsOutCactus G r)
    {v : V} (hv : IsSource G v) : v = r := h.2.2.1.2 v hv

theorem IsOutCactus.not_adj_root {V : Type*} {G : Digraph V} {r : V} (h : IsOutCactus G r)
    (v : V) : ¬ G.Adj v r := (isSource_iff.mp h.root_isSource) v

theorem IsOutCactus.cycle_spec {V : Type*} {G : Digraph V} {r : V} (h : IsOutCactus G r)
    {u : V} (c : (underlying G).Walk u u) (hc : c.IsCycle) :
    (∃ s ∈ c.support,
      (∀ x ∈ c.support, ¬ G.Adj x s) ∧
      (∀ v ∈ c.support, (∀ x ∈ c.support, ¬ G.Adj x v) → v = s) ∧
      (∀ a b : V, a ∉ c.support → b ∈ c.support → G.Adj a b → b = s)) ∧
    (∃ t ∈ c.support,
      (∀ x ∈ c.support, ¬ G.Adj t x) ∧
      (∀ v ∈ c.support, (∀ x ∈ c.support, ¬ G.Adj v x) → v = t)) :=
  h.2.2.2 c hc

theorem IsCactus.edges_iff_of_share {V : Type*} {H : SimpleGraph V} (h : IsCactus H)
    {u₁ u₂ : V} (c₁ : H.Walk u₁ u₁) (c₂ : H.Walk u₂ u₂) (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hshare : ∃ e, e ∈ c₁.edges ∧ e ∈ c₂.edges) (e : Sym2 V) :
    e ∈ c₁.edges ↔ e ∈ c₂.edges :=
  h c₁ c₂ hc₁ hc₂ hshare e

/-! ### Cycle, chordlessness, and degree lemmas for cactus graphs -/

section CactusLemmas

variable {V : Type*} {H : SimpleGraph V}

theorem walk_mem_support_of_mem_edges {u v : V} {p : H.Walk u v} {e : Sym2 V}
    (he : e ∈ p.edges) {x : V} (hx : x ∈ e) : x ∈ p.support := by
  induction p with
  | nil => simp at he
  | @cons a b c hab p ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases he with rfl | hp
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr p.start_mem_support
    · exact Or.inr (ih hp)

private theorem walk_support_eq_cons {u v : V} (p : H.Walk u v) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

theorem walk_exists_mem_edges_of_mem_support {u v : V} {p : H.Walk u v} (hp : ¬ p.Nil)
    {x : V} (hx : x ∈ p.support) : ∃ e ∈ p.edges, x ∈ e := by
  induction p with
  | nil => exact (hp SimpleGraph.Walk.Nil.nil).elim
  | @cons a b c hab p ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxp
    · exact ⟨s(x, b), by simp, by simp⟩
    · cases p with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hxp
        subst hxp
        exact ⟨s(a, x), by simp, by simp⟩
      | cons hbc q =>
        obtain ⟨e, he, hxe⟩ := ih (by simp) hxp
        exact ⟨e, List.mem_cons_of_mem _ he, hxe⟩

private theorem isCycle_rotate [DecidableEq V] {u : V} {c : H.Walk u u} (hc : c.IsCycle)
    {v : V} (hv : v ∈ c.support) : (c.rotate v hv).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨(c.rotate_edges v hv).perm.nodup_iff.mpr hc.edges_nodup⟩
  · intro hnil
    exact hc.not_nil ((SimpleGraph.Walk.nil_rotate hv).mp (hnil ▸ SimpleGraph.Walk.Nil.nil))
  · exact (c.support_rotate v hv).perm.nodup_iff.mpr hc.support_nodup

/-- Every non-nil path `p : H.Walk a v` has a unique edge incident to its endpoint `v`. -/
private theorem isPath_unique_end_edge {a v : V} {p : H.Walk a v} (hp : p.IsPath)
    (hne : ¬ p.Nil) :
    ∃ w : V, s(v, w) ∈ p.edges ∧ ∀ e ∈ p.edges, v ∈ e → e = s(v, w) := by
  induction p with
  | nil => exact (hne SimpleGraph.Walk.Nil.nil).elim
  | @cons x y z hxy q ih =>
    have hnd : (x :: q.support).Nodup := by simpa using hp.support_nodup
    have hxz : x ≠ z := fun h => (List.nodup_cons.mp hnd).1 (h ▸ q.end_mem_support)
    cases q with
    | nil =>
      refine ⟨x, by simp [Sym2.eq_swap], fun e he hze => ?_⟩
      simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton] at he
      rw [he, Sym2.eq_swap]
    | cons hy' q' =>
      have hq_path : (SimpleGraph.Walk.cons hy' q').IsPath := hp.of_cons
      obtain ⟨w, hw, huniq⟩ := ih hq_path (by simp)
      refine ⟨w, List.mem_cons_of_mem _ hw, fun e he hze => ?_⟩
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | heq
      · exfalso
        rcases Sym2.mem_iff.mp hze with h1 | h2
        · exact hxz h1.symm
        · have hnd' : (y :: q'.support).Nodup := by simpa using hq_path.support_nodup
          exact (List.nodup_cons.mp hnd').1 (h2 ▸ q'.end_mem_support)
      · exact huniq e heq hze

/-- Every vertex on a simple cycle `c` is incident to exactly two distinct edges of `c`. -/
theorem isCycle_incident_edges {u : V} {c : H.Walk u u} (hc : c.IsCycle)
    {v : V} (hv : v ∈ c.support) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ s(v, w₁) ∈ c.edges ∧ s(v, w₂) ∈ c.edges ∧
      ∀ e ∈ c.edges, v ∈ e → e = s(v, w₁) ∨ e = s(v, w₂) := by
  classical
  let c' := c.rotate v hv
  have hc' : c'.IsCycle := isCycle_rotate hc hv
  have hedges_iff : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := fun e =>
    (c.rotate_edges v hv).perm.mem_iff
  cases hc'eq : c' with
  | nil => exact (hc'.ne_nil hc'eq).elim
  | @cons _ w₁ _ hvw₁ p =>
    have hp_path : p.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hnd := hc'.support_nodup
      rw [hc'eq] at hnd
      simpa using hnd
    have hp_ne : ¬ p.Nil := by
      intro hp0; cases hp0; exact hvw₁.ne rfl
    obtain ⟨w₂, hw₂, huniq⟩ := isPath_unique_end_edge hp_path hp_ne
    have htrail : (SimpleGraph.Walk.cons hvw₁ p).IsTrail := hc'eq ▸ hc'.isTrail
    have hnotmem : s(v, w₁) ∉ p.edges := (SimpleGraph.Walk.isTrail_cons hvw₁ p).mp htrail |>.2
    have hne : w₁ ≠ w₂ := fun h => hnotmem (h ▸ hw₂)
    refine ⟨w₁, w₂, hne, ?_, ?_, fun e he hve => ?_⟩
    · rw [← hedges_iff, hc'eq]; simp
    · rw [← hedges_iff, hc'eq]; simp [hw₂]
    · rw [← hedges_iff, hc'eq] at he
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | hep
      · exact Or.inl rfl
      · exact Or.inr (huniq e hep hve)

/-- Two simple cycles with the same edges have the same vertex set. -/
theorem support_iff_of_edges_iff {u₁ u₂ : V} {c₁ : H.Walk u₁ u₁} {c₂ : H.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) (he : ∀ e, e ∈ c₁.edges ↔ e ∈ c₂.edges) :
    ∀ x : V, x ∈ c₁.support ↔ x ∈ c₂.support := by
  intro x
  constructor
  · intro hx
    obtain ⟨e, he1, hxe⟩ := walk_exists_mem_edges_of_mem_support hc₁.not_nil hx
    exact walk_mem_support_of_mem_edges ((he e).mp he1) hxe
  · intro hx
    obtain ⟨e, he2, hxe⟩ := walk_exists_mem_edges_of_mem_support hc₂.not_nil hx
    exact walk_mem_support_of_mem_edges ((he e).mpr he2) hxe

/-- Every simple cycle in a cactus graph is chordless (`no_chord`). -/
theorem IsCactus.no_chord (hC : IsCactus H) {u : V} {c : H.Walk u u} (hc : c.IsCycle)
    {x y : V} (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : H.Adj x y) :
    s(x, y) ∈ c.edges := by
  classical
  by_contra hnot
  let c' := c.rotate x hx
  have hc' : c'.IsCycle := isCycle_rotate hc hx
  have hedges_iff : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := fun e =>
    (c.rotate_edges x hx).perm.mem_iff
  have hy' : y ∈ c'.support := (c.mem_support_rotate_iff x hx).mpr hy
  have hnot' : s(x, y) ∉ c'.edges := fun h => hnot ((hedges_iff _).mp h)
  let p₁ := c'.takeUntil y hy'
  let p₂ := c'.dropUntil y hy'
  have hspec : p₁.append p₂ = c' := c'.take_spec hy'
  have hedges_app : c'.edges = p₁.edges ++ p₂.edges := by
    rw [← hspec, SimpleGraph.Walk.edges_append]
  have hp₁_not : s(x, y) ∉ p₁.edges := fun h => hnot' (hedges_app ▸ List.mem_append_left _ h)
  have hp₂_not : s(x, y) ∉ p₂.edges := fun h => hnot' (hedges_app ▸ List.mem_append_right _ h)
  have hp₁_path : p₁.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hpref := c'.support_takeUntil_prefix_support hy'
    have hp1c : p₁.support = x :: p₁.support.tail := walk_support_eq_cons p₁
    have hc'c : c'.support = x :: c'.support.tail := walk_support_eq_cons c'
    rw [hp1c]
    have hl_pref : p₁.support.tail <+: c'.support.tail := by
      rw [hc'c, hp1c] at hpref
      exact (List.cons_prefix_cons.mp hpref).2
    have hl_nodup : p₁.support.tail.Nodup := hc'.support_nodup.sublist hl_pref.sublist
    rw [List.nodup_cons]
    refine ⟨?_, hl_nodup⟩
    intro hxl
    have hlen_lt : p₁.length < c'.length := c'.length_takeUntil_lt_length hy' hxy.ne.symm
    have hlen_l : p₁.support.tail.length < c'.support.tail.length := by
      have h1 : p₁.support.length = p₁.length + 1 := p₁.length_support
      have h2 : c'.support.length = c'.length + 1 := c'.length_support
      rw [List.length_tail, List.length_tail, h1, h2]
      omega
    have hne_tail : c'.support.tail ≠ [] := by
      intro hnil
      have h1 : c'.support.length = c'.length + 1 := c'.length_support
      have h2 : c'.length ≠ 0 := fun h0 =>
        hc'.not_nil (SimpleGraph.Walk.length_eq_zero_iff.mp h0)
      have h3 : c'.support.length = 1 := by
        calc c'.support.length = (x :: c'.support.tail).length := congrArg List.length hc'c
          _ = 1 := by simp [hnil]
      omega
    have hlast : c'.support.tail.getLast hne_tail = x := by
      have hgl := c'.getLast_support
      have hgl_eq : ∀ {l₁ l₂ : List V} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), l₁ = l₂ →
          l₁.getLast h₁ = l₂.getLast h₂ := by
        intro l₁ l₂ h₁ h₂ heq; subst heq; rfl
      have hgl' : (x :: c'.support.tail).getLast (List.cons_ne_nil _ _) = x :=
        (hgl_eq _ c'.support_ne_nil hc'c.symm).trans hgl
      rwa [List.getLast_cons hne_tail] at hgl'
    obtain ⟨k, hk_lt, hkx⟩ := List.getElem_of_mem hxl
    have hk_tail : c'.support.tail[k]'(lt_trans hk_lt hlen_l) = x := by
      rw [← hl_pref.getElem hk_lt]; exact hkx
    have hlast_idx : c'.support.tail[c'.support.tail.length - 1]'(by omega) = x := by
      rw [← List.getLast_eq_getElem]; exact hlast
    have hinj := List.nodup_iff_injective_getElem.mp hc'.support_nodup
    have heq_fin : (⟨k, lt_trans hk_lt hlen_l⟩ : Fin c'.support.tail.length) =
        ⟨c'.support.tail.length - 1, by omega⟩ :=
      hinj (hk_tail.trans hlast_idx.symm)
    have : k = c'.support.tail.length - 1 := congrArg Fin.val heq_fin
    omega
  have hp₂_path : p₂.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hsuff := c'.support_dropUntil_suffix_support hy'
    have hc'c : c'.support = x :: c'.support.tail := walk_support_eq_cons c'
    have hsub : p₂.support <:+ c'.support.tail := by
      have hne_p1 : p₁.length ≠ 0 := by
        intro h0
        have := (SimpleGraph.Walk.nil_takeUntil c' hy').mp
          (SimpleGraph.Walk.length_eq_zero_iff.mp h0)
        exact hxy.ne this
      have hlen_p2 : p₂.support.length ≤ c'.support.tail.length := by
        have h1 : p₂.support.length = p₂.length + 1 := p₂.length_support
        have h2 : c'.support.length = c'.length + 1 := c'.length_support
        have h3 : p₁.length + p₂.length = c'.length := by
          rw [← SimpleGraph.Walk.length_append, hspec]
        rw [List.length_tail, h2]
        omega
      rw [hc'c] at hsuff
      rcases hsuff with ⟨t, ht⟩
      cases t with
      | nil =>
        simp only [List.nil_append] at ht
        have hlen_eq : p₂.support.length = c'.support.tail.length + 1 := by
          simpa [List.length_cons] using congrArg List.length ht
        omega
      | cons hd tl =>
        exact ⟨tl, (List.cons.inj ht).2⟩
    exact hc'.support_nodup.sublist hsub.sublist
  let cyc₁ : H.Walk y y := SimpleGraph.Walk.cons hxy.symm p₁
  let cyc₂ : H.Walk x x := SimpleGraph.Walk.cons hxy p₂
  have hcyc₁ : cyc₁.IsCycle :=
    SimpleGraph.Path.cons_isCycle ⟨p₁, hp₁_path⟩ hxy.symm (by simpa [Sym2.eq_swap] using hp₁_not)
  have hcyc₂ : cyc₂.IsCycle :=
    SimpleGraph.Path.cons_isCycle ⟨p₂, hp₂_path⟩ hxy hp₂_not
  have hshare : ∃ e, e ∈ cyc₁.edges ∧ e ∈ cyc₂.edges :=
    ⟨s(x, y), by simp [cyc₁, Sym2.eq_swap], by simp [cyc₂]⟩
  have hsame := hC cyc₁ cyc₂ hcyc₁ hcyc₂ hshare
  have hp₁_ne : ¬ p₁.Nil := fun h0 =>
    hxy.ne ((SimpleGraph.Walk.nil_takeUntil c' hy').mp h0)
  obtain ⟨e, he1, -⟩ := walk_exists_mem_edges_of_mem_support hp₁_ne p₁.start_mem_support
  have he_c2 : e ∈ cyc₂.edges := (hsame e).mp (by simp [cyc₁, he1])
  simp only [cyc₂, SimpleGraph.Walk.edges_cons, List.mem_cons] at he_c2
  rcases he_c2 with rfl | he2
  · exact hp₁_not he1
  · have hnd := hc'.edges_nodup
    rw [hedges_app, List.nodup_append] at hnd
    exact hnd.2.2 e he1 e he2 rfl

end CactusLemmas

/-! ### Structural properties of finite out-cacti -/

section OutCactusStructure

variable {V : Type*} {G : Digraph V} {r : V}

/-- Every vertex in a finite out-cactus is dominated by the unique root `r`. -/
theorem IsOutCactus.root_dominates [Finite V] (h : IsOutCactus G r) (v : V) :
    ReflTransGen G.Adj r v := by
  obtain ⟨s, hs, hreach⟩ := h.isDAG.exists_source_reaching v
  rw [← h.eq_root_of_isSource hs]
  exact hreach

/-- Inside a finite DAG, if a finite nonempty set `S` has a unique minimal element `s` (no
incoming arc from `S`), then `s` reaches every vertex of `S` via arcs inside `S`. -/
private theorem exists_rtg_in_set_from_source [Finite V] (hG : IsDAG G) {S : Finset V}
    {s : V} (huniq : ∀ v ∈ S, (∀ x ∈ S, ¬ G.Adj x v) → v = s) :
    ∀ v ∈ S, ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ G.Adj a b) s v := by
  have hwf := hG.wellFounded_transGen
  intro v
  induction v using hwf.induction with
  | h v ih =>
    intro hv
    by_cases hmin : ∀ x ∈ S, ¬ G.Adj x v
    · rw [huniq v hv hmin]
    · push Not at hmin
      obtain ⟨x, hxS, hxv⟩ := hmin
      have hih := ih x (TransGen.single hxv) hxS
      exact ReflTransGen.tail hih ⟨hxS, hv, hxv⟩

/-- Dually, if `S` has a unique maximal element `t` (no outgoing arc in `S`), then every vertex
of `S` reaches `t` via arcs inside `S`. -/
private theorem exists_rtg_in_set_to_sink [Finite V] (hG : IsDAG G) {S : Finset V}
    {t : V} (huniq : ∀ v ∈ S, (∀ x ∈ S, ¬ G.Adj v x) → v = t) :
    ∀ v ∈ S, ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ G.Adj a b) v t := by
  have hGrev : IsDAG (Digraph.mk fun a b => G.Adj b a) := by
    rw [isDAG_iff]
    intro v hv
    have htr : ∀ a b, TransGen (fun x y => G.Adj y x) a b → TransGen G.Adj b a := by
      intro a b hab
      induction hab with
      | single e => exact TransGen.single e
      | tail _ e ih => exact TransGen.head e ih
    exact (isDAG_iff.mp hG) v (htr v v hv)
  have hrev := exists_rtg_in_set_from_source hGrev huniq
  intro v hv
  have h := hrev v hv
  clear hv hrev
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ e ih => exact ReflTransGen.head ⟨e.2.1, e.1, e.2.2⟩ ih

theorem IsOutCactus.cycle_source_dominates [Finite V] (h : IsOutCactus G r) {u : V}
    {c : (underlying G).Walk u u} {s : V}
    (huniq : ∀ v ∈ c.support, (∀ x ∈ c.support, ¬ G.Adj x v) → v = s)
    {v : V} (hv : v ∈ c.support) : ReflTransGen G.Adj s v := by
  classical
  have hrtg := exists_rtg_in_set_from_source h.isDAG (S := c.support.toFinset)
    (fun w hw hmin => huniq w (List.mem_toFinset.mp hw) fun x hx =>
      hmin x (List.mem_toFinset.mpr hx))
    v (List.mem_toFinset.mpr hv)
  clear hv
  induction hrtg with
  | refl => exact ReflTransGen.refl
  | tail _ e ih => exact ReflTransGen.tail ih e.2.2

theorem IsOutCactus.cycle_dominates_sink [Finite V] (h : IsOutCactus G r) {u : V}
    {c : (underlying G).Walk u u} {t : V}
    (huniq : ∀ v ∈ c.support, (∀ x ∈ c.support, ¬ G.Adj v x) → v = t)
    {v : V} (hv : v ∈ c.support) : ReflTransGen G.Adj v t := by
  classical
  have hrtg := exists_rtg_in_set_to_sink h.isDAG (S := c.support.toFinset)
    (fun w hw hmax => huniq w (List.mem_toFinset.mp hw) fun x hx =>
      hmax x (List.mem_toFinset.mpr hx))
    v (List.mem_toFinset.mpr hv)
  clear huniq hv
  induction hrtg with
  | refl => exact ReflTransGen.refl
  | tail _ e ih => exact ReflTransGen.tail ih e.2.2

/-- Directed walk in `underlying G` corresponding to `ReflTransGen G.Adj a b`, with `IsPath` and
every vertex dominated by `a` and dominating `b`. -/
private theorem directed_path_of_rtg (hG : IsDAG G) {a b : V} (hab : ReflTransGen G.Adj a b) :
    ∃ p : (underlying G).Walk a b, p.IsPath ∧
      ∀ x ∈ p.support, ReflTransGen G.Adj a x ∧ ReflTransGen G.Adj x b := by
  classical
  obtain ⟨w, hw⟩ := walk_of_reflTransGen hG hab
  exact ⟨w.toPath, w.toPath.isPath, fun x hx => hw x (w.support_toPath_subset_support hx)⟩

/-- If `v` has two distinct in-neighbors `u₁ ≠ u₂` in a finite out-cactus, then there exists a
simple cycle in `underlying G` containing both edges `s(u₁, v)` and `s(u₂, v)`. -/
theorem IsOutCactus.exists_cycle_of_two_inNeighbors [Finite V] (h : IsOutCactus G r) {v u₁ u₂ : V}
    (h1 : G.Adj u₁ v) (h2 : G.Adj u₂ v) (hne : u₁ ≠ u₂) :
    ∃ c : (underlying G).Walk v v, c.IsCycle ∧
      s(u₁, v) ∈ c.edges ∧ s(u₂, v) ∈ c.edges := by
  classical
  obtain ⟨p₁, hp₁, hdom₁⟩ := directed_path_of_rtg h.isDAG (h.root_dominates u₁)
  obtain ⟨p₂, hp₂, hdom₂⟩ := directed_path_of_rtg h.isDAG (h.root_dominates u₂)
  let common : Finset V := p₁.support.toFinset.filter fun x => x ∈ p₂.support
  have hcommon_ne : common.Nonempty :=
    ⟨r, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr p₁.start_mem_support, p₂.start_mem_support⟩⟩
  obtain ⟨w, hw_mem, hw_max⟩ := common.exists_max_image (fun x => p₁.support.idxOf x) hcommon_ne
  have hw1 : w ∈ p₁.support := List.mem_toFinset.mp (Finset.mem_filter.mp hw_mem).1
  have hw2 : w ∈ p₂.support := (Finset.mem_filter.mp hw_mem).2
  let d₁ := p₁.dropUntil w hw1
  let d₂ := p₂.dropUntil w hw2
  have hd₁_path : d₁.IsPath := hp₁.dropUntil hw1
  have hd₂_path : d₂.IsPath := hp₂.dropUntil hw2
  have hv_not_p1 : v ∉ p₁.support := fun hv =>
    (isDAG_iff.mp h.isDAG) v (TransGen.tail' (hdom₁ v hv).2 h1)
  have hv_not_p2 : v ∉ p₂.support := fun hv =>
    (isDAG_iff.mp h.isDAG) v (TransGen.tail' (hdom₂ v hv).2 h2)
  have hv_not_d1 : v ∉ d₁.support := fun hv =>
    hv_not_p1 (p₁.support_dropUntil_subset_support hw1 hv)
  have hv_not_d2 : v ∉ d₂.support := fun hv =>
    hv_not_p2 (p₂.support_dropUntil_subset_support hw2 hv)
  have h_u1v : (underlying G).Adj u₁ v := underlying_adj.mpr ⟨h.isDAG.ne_of_adj h1, Or.inl h1⟩
  have h_u2v : (underlying G).Adj u₂ v := underlying_adj.mpr ⟨h.isDAG.ne_of_adj h2, Or.inl h2⟩
  let a : (underlying G).Walk w v := d₁.concat h_u1v
  let b : (underlying G).Walk v w := (d₂.concat h_u2v).reverse
  have ha_path : a.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.nodup_append]
    exact ⟨hd₁_path.support_nodup, List.nodup_singleton v, fun x hx y hy heq => by
      simp only [List.mem_singleton] at hy; subst hy; exact hv_not_d1 (heq ▸ hx)⟩
  have hb_path : b.IsPath := by
    rw [SimpleGraph.Walk.isPath_reverse_iff, SimpleGraph.Walk.isPath_def,
      SimpleGraph.Walk.support_concat, List.nodup_append]
    exact ⟨hd₂_path.support_nodup, List.nodup_singleton v, fun x hx y hy heq => by
      simp only [List.mem_singleton] at hy; subst hy; exact hv_not_d2 (heq ▸ hx)⟩
  have hd1c : d₁.support = w :: d₁.support.tail := walk_support_eq_cons d₁
  have htail_disj : ∀ x ∈ d₁.support.tail, x ∉ p₂.support := by
    intro x hxd hxp2
    have hxp1 : x ∈ p₁.support :=
      p₁.support_dropUntil_subset_support hw1 (List.mem_of_mem_tail hxd)
    have hx_com : x ∈ common := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hxp1, hxp2⟩
    have hle := hw_max x hx_com
    have hspec := p₁.take_spec hw1
    have hsupp : p₁.support = (p₁.takeUntil w hw1).support.dropLast ++ d₁.support := by
      have h1' := SimpleGraph.Walk.support_append (p₁.takeUntil w hw1) d₁
      rw [hspec] at h1'
      have hdl : (p₁.takeUntil w hw1).support = (p₁.takeUntil w hw1).support.dropLast ++ [w] := by
        conv_lhs => rw [← List.dropLast_append_getLast (p₁.takeUntil w hw1).support_ne_nil,
          SimpleGraph.Walk.getLast_support]
      calc p₁.support
          = (p₁.takeUntil w hw1).support ++ d₁.support.tail := h1'
        _ = ((p₁.takeUntil w hw1).support.dropLast ++ [w]) ++ d₁.support.tail := by
            exact congrArg (· ++ d₁.support.tail) hdl
        _ = (p₁.takeUntil w hw1).support.dropLast ++ (w :: d₁.support.tail) := by
            rw [List.append_assoc, List.singleton_append]
        _ = (p₁.takeUntil w hw1).support.dropLast ++ d₁.support := by
            exact congrArg ((p₁.takeUntil w hw1).support.dropLast ++ ·) hd1c.symm
    have hxw : x ≠ w := by
      have hnd := hd₁_path.support_nodup
      rw [hd1c, List.nodup_cons] at hnd
      exact fun heq => hnd.1 (heq ▸ hxd)
    have hnot_pre : ∀ y ∈ d₁.support, y ∉ (p₁.takeUntil w hw1).support.dropLast := by
      intro y hy hpre
      have hnd := hp₁.support_nodup
      rw [hsupp, List.nodup_append] at hnd
      exact hnd.2.2 y hpre y hy rfl
    have hw_idx : p₁.support.idxOf w = (p₁.takeUntil w hw1).support.dropLast.length := by
      rw [hsupp, List.idxOf_append_of_notMem (hnot_pre w d₁.start_mem_support),
        hd1c, List.idxOf_cons_self]
      omega
    have hx_idx : p₁.support.idxOf x =
        (p₁.takeUntil w hw1).support.dropLast.length + d₁.support.idxOf x := by
      rw [hsupp, List.idxOf_append_of_notMem (hnot_pre x (List.mem_of_mem_tail hxd))]
    have hpos_idx : 0 < d₁.support.idxOf x := by
      rw [hd1c, List.idxOf_cons_ne _ hxw.symm]
      exact Nat.zero_lt_succ _
    omega
  have hab_disj : a.support.tail.Disjoint b.support.tail := by
    intro x hxa hxb
    have hxa' : x ∈ d₁.support.tail ∨ x = v := by
      have ha_supp : a.support = d₁.support ++ [v] := SimpleGraph.Walk.support_concat d₁ h_u1v
      rw [ha_supp, hd1c, List.cons_append, List.tail_cons, List.mem_append,
        List.mem_singleton] at hxa
      exact hxa
    have hxb' : x ∈ d₂.support := by
      have hb_supp : b.support = (d₂.support ++ [v]).reverse := by
        simp [b, SimpleGraph.Walk.support_reverse]
      rw [hb_supp, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.tail_cons, List.mem_reverse] at hxb
      exact hxb
    rcases hxa' with hxt | rfl
    · exact htail_disj x hxt (p₂.support_dropUntil_subset_support hw2 hxb')
    · exact hv_not_d2 hxb'
  have hlen : 1 < a.length ∨ 1 < b.length := by
    by_contra hle
    push Not at hle
    have ha1 : d₁.length = 0 := by
      have h1' : a.length = d₁.length + 1 := by simp [a]
      omega
    have hb1 : d₂.length = 0 := by
      have h2' : b.length = d₂.length + 1 := by simp [b]
      omega
    have hw_u1 : w = u₁ := SimpleGraph.Walk.eq_of_length_eq_zero ha1
    have hw_u2 : w = u₂ := SimpleGraph.Walk.eq_of_length_eq_zero hb1
    exact hne (hw_u1.symm.trans hw_u2)
  have hab_cyc : (a.append b).IsCycle :=
    SimpleGraph.Walk.IsPath.isCycle_append ha_path hb_path hab_disj hlen
  have hv_mem : v ∈ (a.append b).support :=
    SimpleGraph.Walk.support_subset_support_append_left a b a.end_mem_support
  let c : (underlying G).Walk v v := (a.append b).rotate v hv_mem
  have hc : c.IsCycle := isCycle_rotate hab_cyc hv_mem
  have hedges_iff : ∀ e, e ∈ c.edges ↔ e ∈ (a.append b).edges := fun e =>
    ((a.append b).rotate_edges v hv_mem).perm.mem_iff
  refine ⟨c, hc, ?_, ?_⟩
  · rw [hedges_iff, SimpleGraph.Walk.edges_append, List.mem_append]
    left; simp [a, SimpleGraph.Walk.edges_concat]
  · rw [hedges_iff, SimpleGraph.Walk.edges_append, List.mem_append]
    right; simp [b, SimpleGraph.Walk.edges_reverse]

/-- **In-degree bound (`main.tex` line 1208)**: every vertex in a finite out-cactus has at most
two parents (`|inNeighbors G v| ≤ 2`). -/
theorem IsOutCactus.card_inNeighbors_le_two [Fintype V] (h : IsOutCactus G r) (v : V) :
    (inNeighbors G v).card ≤ 2 := by
  classical
  by_contra hgt
  push Not at hgt
  obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ :
      ∃ u₁ ∈ inNeighbors G v, ∃ u₂ ∈ inNeighbors G v, ∃ u₃ ∈ inNeighbors G v,
        u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < (inNeighbors G v).card)
    have hcard1 : 1 < ((inNeighbors G v).erase u₁).card := by
      rw [Finset.card_erase_of_mem hu₁]; omega
    obtain ⟨u₂, hu₂'⟩ := Finset.card_pos.mp (by omega : 0 < ((inNeighbors G v).erase u₁).card)
    have hu₂ := (Finset.mem_erase.mp hu₂').2
    have h12 : u₁ ≠ u₂ := (Finset.mem_erase.mp hu₂').1.symm
    have hcard2 : 0 < (((inNeighbors G v).erase u₁).erase u₂).card := by
      rw [Finset.card_erase_of_mem hu₂']; omega
    obtain ⟨u₃, hu₃'⟩ := Finset.card_pos.mp hcard2
    have h23 : u₂ ≠ u₃ := (Finset.mem_erase.mp hu₃').1.symm
    have hu₃'' := (Finset.mem_erase.mp hu₃').2
    have h13 : u₁ ≠ u₃ := (Finset.mem_erase.mp hu₃'').1.symm
    have hu₃ := (Finset.mem_erase.mp hu₃'').2
    exact ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩
  rw [mem_inNeighbors] at hu₁ hu₂ hu₃
  obtain ⟨c₁₂, hc₁₂, he1, he2⟩ := h.exists_cycle_of_two_inNeighbors hu₁ hu₂ h12
  obtain ⟨c₁₃, hc₁₃, he1', he3⟩ := h.exists_cycle_of_two_inNeighbors hu₁ hu₃ h13
  have hsame := h.isCactus c₁₂ c₁₃ hc₁₂ hc₁₃ ⟨s(u₁, v), he1, he1'⟩
  have he3_in : s(u₃, v) ∈ c₁₂.edges := (hsame _).mpr he3
  obtain ⟨w₁, w₂, -, -, -, huniq⟩ := isCycle_incident_edges hc₁₂ c₁₂.start_mem_support
  have hcase : ∀ u, s(u, v) ∈ c₁₂.edges → u = w₁ ∨ u = w₂ := by
    intro u hu
    rcases huniq s(u, v) hu (by simp) with hvw | hvw <;>
    · rw [Sym2.eq_swap] at hvw
      rcases (Sym2.eq_iff.mp hvw) with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · first | exact Or.inl rfl | exact Or.inr rfl
      · first | exact Or.inl rfl | exact Or.inr rfl
  rcases hcase u₁ he1 with rfl | rfl <;>
  rcases hcase u₂ he2 with rfl | rfl <;>
  rcases hcase u₃ he3_in with rfl | rfl <;>
  first | exact h12 rfl | exact h13 rfl | exact h23 rfl

/-- On any simple cycle `c` of an out-cactus with unique source `s` and unique sink `t`, every
non-source vertex `v ∈ c.support \ {s}` has all its parents in `c.support`, and if `v ≠ t` then
`v` has a unique parent in `G` (which lies in `c.support`). -/
theorem IsOutCactus.cycle_inNeighbors_nonSink [Fintype V] (h : IsOutCactus G r) {u : V}
    {c : (underlying G).Walk u u} (hc : c.IsCycle) {s t : V}
    (hs_enter : ∀ a b, a ∉ c.support → b ∈ c.support → G.Adj a b → b = s)
    (ht_uniq : ∀ v ∈ c.support, (∀ x ∈ c.support, ¬ G.Adj v x) → v = t)
    (hs_uniq : ∀ v ∈ c.support, (∀ x ∈ c.support, ¬ G.Adj x v) → v = s)
    {v : V} (hv : v ∈ c.support) (hvs : v ≠ s) (hvt : v ≠ t) :
    ∃ p ∈ c.support, inNeighbors G v = {p} := by
  have h_in_sub : ∀ w, G.Adj w v → w ∈ c.support := by
    intro w hwv
    by_contra hnot
    exact hvs (hs_enter w v hnot hv hwv)
  have hex_in : ∃ p ∈ c.support, G.Adj p v := by
    by_contra hnone; push Not at hnone
    exact hvs (hs_uniq v hv hnone)
  have hex_out : ∃ q ∈ c.support, G.Adj v q := by
    by_contra hnone; push Not at hnone
    exact hvt (ht_uniq v hv hnone)
  obtain ⟨p, hp_mem, hpv⟩ := hex_in
  obtain ⟨q, hq_mem, hvq⟩ := hex_out
  have hp_edge : s(v, p) ∈ c.edges :=
    IsCactus.no_chord h.isCactus hc hv hp_mem
      (underlying_adj.mpr ⟨(h.isDAG.ne_of_adj hpv).symm, Or.inr hpv⟩)
  have hq_edge : s(v, q) ∈ c.edges :=
    IsCactus.no_chord h.isCactus hc hv hq_mem
      (underlying_adj.mpr ⟨h.isDAG.ne_of_adj hvq, Or.inl hvq⟩)
  have hpq : p ≠ q := fun h0 =>
    (isDAG_iff.mp h.isDAG) v (TransGen.tail (TransGen.single hvq) (h0 ▸ hpv))
  obtain ⟨w₁, w₂, -, -, -, huniq⟩ := isCycle_incident_edges hc hv
  refine ⟨p, hp_mem, ?_⟩
  ext w
  rw [mem_inNeighbors, Finset.mem_singleton]
  constructor
  · intro hwv
    have hw_mem := h_in_sub w hwv
    have hw_edge : s(v, w) ∈ c.edges :=
      IsCactus.no_chord h.isCactus hc hv hw_mem
        (underlying_adj.mpr ⟨(h.isDAG.ne_of_adj hwv).symm, Or.inr hwv⟩)
    have hmatch : ∀ x, s(v, x) ∈ c.edges → x = w₁ ∨ x = w₂ := by
      intro x hx
      rcases huniq s(v, x) hx (by simp) with heq | heq <;>
      · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · first | exact Or.inl rfl | exact Or.inr rfl
        · first | exact Or.inl rfl | exact Or.inr rfl
    have hwq : w ≠ q := fun h0 =>
      (isDAG_iff.mp h.isDAG) v (TransGen.tail (TransGen.single hvq) (h0 ▸ hwv))
    rcases hmatch p hp_edge with rfl | rfl <;>
    rcases hmatch q hq_edge with rfl | rfl <;>
    rcases hmatch w hw_edge with rfl | rfl <;>
    first | rfl | exact (hpq rfl).elim | exact (hwq rfl).elim
  · rintro rfl; exact hpv

/-- Deleting any sink-closed set `D` (not containing `r`) from an out-cactus yields a smaller
out-cactus rooted at `r`. -/
theorem IsOutCactus.induce_of_sinkClosed (h : IsOutCactus G r) {D : Set V}
    (hr : r ∉ D) (hclosed : ∀ x ∈ D, ∀ z : V, G.Adj x z → z ∈ D) :
    IsOutCactus (Digraph.mk fun a b : {x : V // x ∉ D} => G.Adj a.1 b.1) ⟨r, hr⟩ := by
  let G' : Digraph {x : V // x ∉ D} := ⟨fun a b => G.Adj a.1 b.1⟩
  let emb : (underlying G') ↪g (underlying G) :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_rel_iff' := by
        intro a b
        simp only [Function.Embedding.coeFn_mk, underlying_adj, G', ne_eq, Subtype.ext_iff] }
  have hemb : (emb.toHom : {x : V // x ∉ D} → V) = Subtype.val := rfl
  have hmap_cyc : ∀ {u : {x : V // x ∉ D}} (c : (underlying G').Walk u u),
      c.IsCycle → (c.map emb.toHom).IsCycle := by
    intro u c hc
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_⟩
      rw [SimpleGraph.Walk.edges_map, hemb]
      exact hc.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
    · intro hnil
      exact hc.not_nil ((SimpleGraph.Walk.nil_map_iff emb.toHom).mp
        (hnil ▸ SimpleGraph.Walk.Nil.nil))
    · rw [SimpleGraph.Walk.support_map, hemb, ← List.map_tail]
      exact hc.support_nodup.map Subtype.val_injective
  rw [isOutCactus_iff]
  refine ⟨h.isDAG.induce, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [isCactus_iff]
    intro u₁ u₂ c₁ c₂ hc₁ hc₂ ⟨e, he1, he2⟩ e'
    have hc1m := hmap_cyc c₁ hc₁
    have hc2m := hmap_cyc c₂ hc₂
    have hshare : ∃ e₀, e₀ ∈ (c₁.map emb.toHom).edges ∧ e₀ ∈ (c₂.map emb.toHom).edges := by
      refine ⟨e.map Subtype.val, ?_, ?_⟩
      · rw [SimpleGraph.Walk.edges_map, hemb]; exact List.mem_map_of_mem he1
      · rw [SimpleGraph.Walk.edges_map, hemb]; exact List.mem_map_of_mem he2
    have hsame := h.isCactus _ _ hc1m hc2m hshare (e'.map Subtype.val)
    rw [SimpleGraph.Walk.edges_map, SimpleGraph.Walk.edges_map, hemb,
      List.mem_map_of_injective (Sym2.map.injective Subtype.val_injective),
      List.mem_map_of_injective (Sym2.map.injective Subtype.val_injective)] at hsame
    exact hsame
  · rw [isSource_iff]
    intro x hxr
    exact (isSource_iff.mp h.root_isSource) x.1 hxr
  · intro ⟨v, hv⟩ hsrc
    apply Subtype.ext
    apply h.eq_root_of_isSource
    rw [isSource_iff]
    intro x hxv
    have hx_notD : x ∉ D := fun hxD => hv (hclosed x hxD v hxv)
    exact (isSource_iff.mp hsrc) ⟨x, hx_notD⟩ hxv
  · -- Cycle condition on G'
    intro u c hc
    have hcm := hmap_cyc c hc
    obtain ⟨⟨s, hs_mem, hs_src, hs_uniq, hs_enter⟩, ⟨t, ht_mem, ht_snk, ht_uniq⟩⟩ :=
      h.2.2.2 _ hcm
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hs_mem ht_mem
    obtain ⟨s', hs'_mem, rfl⟩ := hs_mem
    obtain ⟨t', ht'_mem, rfl⟩ := ht_mem
    refine ⟨⟨s', hs'_mem, ?_, ?_, ?_⟩, ⟨t', ht'_mem, ?_, ?_⟩⟩
    · intro x hx
      exact hs_src x.1 (by rw [SimpleGraph.Walk.support_map]; exact List.mem_map_of_mem hx)
    · intro v hv hmin
      apply Subtype.ext
      refine hs_uniq v.1 (by rw [SimpleGraph.Walk.support_map]; exact List.mem_map_of_mem hv) ?_
      intro x hx
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
      obtain ⟨x', hx', rfl⟩ := hx
      exact hmin x' hx'
    · intro a b ha hb hab
      apply Subtype.ext
      refine hs_enter a.1 b.1 ?_
        (by rw [SimpleGraph.Walk.support_map]; exact List.mem_map_of_mem hb) hab
      rw [SimpleGraph.Walk.support_map, List.mem_map]
      rintro ⟨x', hx', hx'eq⟩
      exact ha (Subtype.ext hx'eq ▸ hx')
    · intro x hx
      exact ht_snk x.1 (by rw [SimpleGraph.Walk.support_map]; exact List.mem_map_of_mem hx)
    · intro v hv hmax
      apply Subtype.ext
      refine ht_uniq v.1 (by rw [SimpleGraph.Walk.support_map]; exact List.mem_map_of_mem hv) ?_
      intro x hx
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
      obtain ⟨x', hx', rfl⟩ := hx
      exact hmax x' hx'


end OutCactusStructure

end

end Papers.arxiv_2402_00921
