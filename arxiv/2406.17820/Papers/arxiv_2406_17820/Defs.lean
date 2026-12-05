module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Cycle Chord Predicates and the 5-Vertex Fan Graph

This module defines chorded cycles, doubly chorded cycles (`DCC`), and doubly chorded cycles with
two chords incident to a common vertex (`DCC₁`), together with the 5-vertex fan graph
$K_1 \vee P_4$, for the formalization of Xu and Zhou (`arXiv:2406.17820`).

## Main declarations

* **Cycle chord predicates**: `IsChordedCycle`, `HasChordedCycle`, `IsDoublyChordedCycle`,
  `HasDoublyChordedCycle`, `IsDCC1At`, `IsDCC1`, `HasDCC1`.
* **Structural cycle lemmas**: `exists_two_cycle_neighbors`,
  `isDCC1At_iff_exists_finset_four_neighbors`, `isDCC1At_iff_four_neighbors_mem_support`,
  `hasDCC1_of_cycle_four_neighbors`, length lower bounds (`four_le_length`, `five_le_length`),
  monotonicity, copy/embedding/isomorphism invariance, induced-subgraph transfer, single-overlap
  (cut-vertex) and single-bridge cycle splitting (`cycle_support_subset_of_subsingleton_inter`,
  `cycle_support_subset_of_at_most_one_bridge`), and disjoint-sum / bridge-sum equivalences.
* **5-vertex fan pattern**: `fanFourGraph` ($K_1 \vee P_4$), `hasDCC1_fanFourGraph`,
  `isContained_fanFourGraph_of_isDCC1At_length_five`, and
  `five_vertex_hasDCC1_iff_not_free_fanFourGraph`.

## Source correspondence

* Section 1: definitions of
  chorded cycle, doubly chorded cycle (`DCC`), `DCC₁`, and $K_1 \vee P_4$ as the unique 5-vertex
  `DCC₁`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph

/-! ### 1. Chords, Chorded Cycles, DCC, and DCC₁ -/

section CycleChords

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {u : V}

/-- A closed walk `c` is a *chorded cycle* if it is a simple cycle admitting at least one chord. -/
def IsChordedCycle (c : G.Walk u u) : Prop :=
  c.IsCycle ∧ ∃ e : Sym2 V, c.IsChord e

/-- Definitional unfolding of `IsChordedCycle`. -/
lemma isChordedCycle_def (c : G.Walk u u) :
    IsChordedCycle c = (c.IsCycle ∧ ∃ e : Sym2 V, c.IsChord e) := by rfl

/-- Characterization of `IsChordedCycle`. -/
@[simp, grind =]
lemma isChordedCycle_iff {c : G.Walk u u} :
    IsChordedCycle c ↔ c.IsCycle ∧ ∃ e : Sym2 V, c.IsChord e := by rfl

/-- A simple graph `G` *has a chorded cycle* if some vertex hosts a chorded cycle. -/
def HasChordedCycle (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (c : G.Walk u u), IsChordedCycle c

/-- Definitional unfolding of `HasChordedCycle`. -/
lemma hasChordedCycle_def (G : SimpleGraph V) :
    HasChordedCycle G = (∃ (u : V) (c : G.Walk u u), IsChordedCycle c) := by rfl

/-- Characterization of `HasChordedCycle`. -/
lemma hasChordedCycle_iff {G : SimpleGraph V} :
    HasChordedCycle G ↔ ∃ (u : V) (c : G.Walk u u), IsChordedCycle c := by rfl

/-- A closed walk `c` is a *doubly chorded cycle* (`DCC`) if it is a simple cycle with at least
two distinct chords. -/
def IsDoublyChordedCycle (c : G.Walk u u) : Prop :=
  c.IsCycle ∧ ∃ e₁ e₂ : Sym2 V, e₁ ≠ e₂ ∧ c.IsChord e₁ ∧ c.IsChord e₂

/-- Definitional unfolding of `IsDoublyChordedCycle`. -/
lemma isDoublyChordedCycle_def (c : G.Walk u u) :
    IsDoublyChordedCycle c =
      (c.IsCycle ∧ ∃ e₁ e₂ : Sym2 V, e₁ ≠ e₂ ∧ c.IsChord e₁ ∧ c.IsChord e₂) := by rfl

/-- Characterization of `IsDoublyChordedCycle`. -/
@[simp, grind =]
lemma isDoublyChordedCycle_iff {c : G.Walk u u} :
    IsDoublyChordedCycle c ↔
      c.IsCycle ∧ ∃ e₁ e₂ : Sym2 V, e₁ ≠ e₂ ∧ c.IsChord e₁ ∧ c.IsChord e₂ := by rfl

/-- A simple graph `G` *has a doubly chorded cycle* (`DCC`) if some closed walk is a doubly
chorded cycle. -/
def HasDoublyChordedCycle (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (c : G.Walk u u), IsDoublyChordedCycle c

/-- Definitional unfolding of `HasDoublyChordedCycle`. -/
lemma hasDoublyChordedCycle_def (G : SimpleGraph V) :
    HasDoublyChordedCycle G = (∃ (u : V) (c : G.Walk u u), IsDoublyChordedCycle c) := by rfl

/-- Characterization of `HasDoublyChordedCycle`. -/
lemma hasDoublyChordedCycle_iff {G : SimpleGraph V} :
    HasDoublyChordedCycle G ↔ ∃ (u : V) (c : G.Walk u u), IsDoublyChordedCycle c := by rfl

/-- A closed walk `c` is a *`DCC₁` centered at `v`* if `c` is a simple cycle with at least two
distinct chords incident to `v`. -/
def IsDCC1At (c : G.Walk u u) (v : V) : Prop :=
  c.IsCycle ∧ ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ c.IsChord s(v, w₁) ∧ c.IsChord s(v, w₂)

/-- Definitional unfolding of `IsDCC1At`. -/
lemma isDCC1At_def (c : G.Walk u u) (v : V) :
    IsDCC1At c v =
      (c.IsCycle ∧ ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ c.IsChord s(v, w₁) ∧ c.IsChord s(v, w₂)) := by rfl

/-- Characterization of `IsDCC1At`. -/
@[simp, grind =]
lemma isDCC1At_iff {c : G.Walk u u} {v : V} :
    IsDCC1At c v ↔
      c.IsCycle ∧ ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ c.IsChord s(v, w₁) ∧ c.IsChord s(v, w₂) := by rfl

/-- A closed walk `c` is a *`DCC₁`* if it is a simple cycle with two distinct chords incident to
some common vertex. -/
def IsDCC1 (c : G.Walk u u) : Prop :=
  ∃ v : V, IsDCC1At c v

/-- Definitional unfolding of `IsDCC1`. -/
lemma isDCC1_def (c : G.Walk u u) : IsDCC1 c = (∃ v : V, IsDCC1At c v) := by rfl

/-- Characterization of `IsDCC1`. -/
@[simp, grind =]
lemma isDCC1_iff {c : G.Walk u u} : IsDCC1 c ↔ ∃ v : V, IsDCC1At c v := by rfl

/-- A simple graph `G` *has a `DCC₁`* if some closed walk is a doubly chorded cycle with two
chords incident to a vertex. -/
def HasDCC1 (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (c : G.Walk u u), IsDCC1 c

/-- Definitional unfolding of `HasDCC1`. -/
lemma hasDCC1_def (G : SimpleGraph V) :
    HasDCC1 G = (∃ (u : V) (c : G.Walk u u), IsDCC1 c) := by rfl

/-- Characterization of `HasDCC1`. -/
lemma hasDCC1_iff {G : SimpleGraph V} :
    HasDCC1 G ↔ ∃ (u : V) (c : G.Walk u u), IsDCC1 c := by rfl

private lemma sym2_mk_left_ne_of_ne {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) :
    s(x, y) ≠ s(x, z) := by
  intro heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, hyz'⟩ | ⟨_, hyx⟩
  · exact hyz hyz'
  · exact hxy hyx.symm

/-- Every doubly chorded cycle is a chorded cycle. -/
lemma IsDoublyChordedCycle.isChordedCycle {c : G.Walk u u} (hc : IsDoublyChordedCycle c) :
    IsChordedCycle c := ⟨hc.1, let ⟨e₁, _, _, h₁, _⟩ := hc.2; ⟨e₁, h₁⟩⟩

/-- Any graph with a doubly chorded cycle has a chorded cycle. -/
lemma HasDoublyChordedCycle.hasChordedCycle (h : HasDoublyChordedCycle G) : HasChordedCycle G :=
  let ⟨u, c, hc⟩ := h; ⟨u, c, hc.isChordedCycle⟩

/-- The chord hub `v` of `IsDCC1At c v` belongs to the support of `c`. -/
lemma IsDCC1At.mem_support {c : G.Walk u u} {v : V} (hc : IsDCC1At c v) : v ∈ c.support :=
  let ⟨_, _, _, _, h₁, _⟩ := hc; (Walk.isChord_sym2Mk.mp h₁).2.2.1

/-- Every `DCC₁` centered at `v` is a doubly chorded cycle. -/
lemma IsDCC1At.isDoublyChordedCycle {c : G.Walk u u} {v : V} (hc : IsDCC1At c v) :
    IsDoublyChordedCycle c :=
  let ⟨hcyc, w₁, w₂, hne, h₁, h₂⟩ := hc
  ⟨hcyc, s(v, w₁), s(v, w₂), sym2_mk_left_ne_of_ne (Walk.isChord_sym2Mk.mp h₁).1.ne hne, h₁, h₂⟩

/-- Every `DCC₁` is a doubly chorded cycle. -/
lemma IsDCC1.isDoublyChordedCycle {c : G.Walk u u} (hc : IsDCC1 c) : IsDoublyChordedCycle c :=
  let ⟨_, hv⟩ := hc; hv.isDoublyChordedCycle

/-- Any graph containing a `DCC₁` contains a doubly chorded cycle. -/
lemma HasDCC1.hasDoublyChordedCycle (h : HasDCC1 G) : HasDoublyChordedCycle G :=
  let ⟨u, c, hc⟩ := h; ⟨u, c, hc.isDoublyChordedCycle⟩

/-- Every chorded cycle has length at least `4`. -/
lemma IsChordedCycle.four_le_length {c : G.Walk u u} (hc : IsChordedCycle c) :
    4 ≤ c.length := by
  obtain ⟨hcyc, e, he⟩ := hc
  induction e using Sym2.ind with | _ x y
  rw [Walk.isChord_sym2Mk] at he
  rcases he with ⟨hadj, hnot, hx, hy⟩
  have h3 := hcyc.three_le_length
  by_contra! hlt
  have hlen : c.length = 3 := by omega
  match c with
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
    simp at hlen
  | .cons _ (.cons _ (.cons _ .nil)) =>
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      at hx hy
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hnot
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact hadj.ne rfl | exact hnot (by simp [Sym2.eq_swap])

/-- Every doubly chorded cycle has length at least `4`. -/
lemma IsDoublyChordedCycle.four_le_length {c : G.Walk u u} (hc : IsDoublyChordedCycle c) :
    4 ≤ c.length := hc.isChordedCycle.four_le_length

private lemma exists_two_cycle_neighbors_of_start {c : G.Walk u u} (hc : c.IsCycle) :
    c.snd ≠ c.penultimate ∧ c.snd ∈ c.support ∧ c.penultimate ∈ c.support ∧
      G.Adj u c.snd ∧ G.Adj u c.penultimate ∧
      ∀ w : V, s(u, w) ∈ c.edges ↔ w = c.snd ∨ w = c.penultimate := by
  have h3 := hc.three_le_length
  have hnil := hc.not_nil
  have htail_nil : ¬ c.tail.Nil := by rw [Walk.not_nil_iff_lt_length, Walk.length_tail]; omega
  refine ⟨hc.snd_ne_penultimate, Walk.getVert_mem_support _ _, Walk.getVert_mem_support _ _,
    c.adj_snd hnil, (c.adj_penultimate hnil).symm, fun w ↦ ?_⟩
  conv_lhs => rw [← c.cons_tail_eq hnil, Walk.edges_cons, List.mem_cons]
  have hhead : s(u, w) = s(u, c.snd) ↔ w = c.snd := by
    rw [Sym2.eq_iff]
    exact ⟨fun h ↦ h.elim (·.2) fun h' ↦ False.elim ((c.adj_snd hnil).ne h'.1),
      fun h ↦ Or.inl ⟨rfl, h⟩⟩
  have htail : s(u, w) ∈ c.tail.edges ↔ w = c.penultimate := by
    have hp := hc.isPath_tail.mk_end_mem_edges_iff (w := w)
    rw [c.penultimate_tail_eq_penultimate (by omega)] at hp
    simpa [htail_nil] using hp
  exact or_congr hhead htail

/-- Any vertex `v` on a simple cycle `c` has exactly two distinct cycle-edge neighbors `p₁ ≠ p₂`
in `c.support` such that `s(v, w) ∈ c.edges ↔ w = p₁ ∨ w = p₂`. -/
lemma exists_two_cycle_neighbors {c : G.Walk u u} (hc : c.IsCycle) {v : V}
    (hv : v ∈ c.support) :
    ∃ p₁ p₂ : V, p₁ ≠ p₂ ∧ p₁ ∈ c.support ∧ p₂ ∈ c.support ∧ G.Adj v p₁ ∧ G.Adj v p₂ ∧
      ∀ w : V, s(v, w) ∈ c.edges ↔ w = p₁ ∨ w = p₂ := by
  classical
  let c' := c.rotate v hv
  obtain ⟨hne, hp1, hp2, ha1, ha2, hedge⟩ := exists_two_cycle_neighbors_of_start (hc.rotate hv)
  refine ⟨c'.snd, c'.penultimate, hne, (c.mem_support_rotate_iff v hv).mp hp1,
    (c.mem_support_rotate_iff v hv).mp hp2, ha1, ha2, fun w ↦ ?_⟩
  rw [(c.rotate_edges v hv).perm.mem_iff.symm]; exact hedge w

/-- **4-neighbor-on-cycle characterization (Finset existence)**: `IsDCC1At c v` holds for a cycle
`c` and `v ∈ c.support` iff `v` has a 4-element finset of neighbors in `c.support`. -/
theorem isDCC1At_iff_exists_finset_four_neighbors {c : G.Walk u u} (hc : c.IsCycle)
    {v : V} (hv : v ∈ c.support) :
    IsDCC1At c v ↔ ∃ s : Finset V, 4 ≤ s.card ∧ ∀ w ∈ s, w ∈ c.support ∧ G.Adj v w := by
  classical
  obtain ⟨p₁, p₂, hp12, hp1s, hp2s, hp1a, hp2a, hedge⟩ := exists_two_cycle_neighbors hc hv
  refine ⟨fun ⟨_, w₁, w₂, hw12, h1, h2⟩ ↦ ?_, fun ⟨s, hs4, hs⟩ ↦ ?_⟩
  · rw [Walk.isChord_sym2Mk] at h1 h2
    have hnot : ∀ {w}, s(v, w) ∉ c.edges → w ∉ ({p₁, p₂} : Finset V) := fun hn hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hn ((hedge _).mpr hm)
    refine ⟨insert w₁ (insert w₂ {p₁, p₂}), ?_, fun w hw ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hw12, hnot h1.2.1]),
        Finset.card_insert_of_notMem (hnot h2.2.1), Finset.card_pair hp12]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;>
        first | exact ⟨h1.2.2.2, h1.1⟩ | exact ⟨h2.2.2.2, h2.1⟩ |
          exact ⟨hp1s, hp1a⟩ | exact ⟨hp2s, hp2a⟩
  · have ht2 : 2 ≤ (s \ {p₁, p₂}).card := by
      have h1 := Finset.card_le_card_sdiff_add_card (s := s) (t := {p₁, p₂})
      have h2 := Finset.card_le_two (a := p₁) (b := p₂)
      omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < (s \ {p₁, p₂}).card)
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw₁ hw₂
    exact ⟨hc, w₁, w₂, hw12,
      Walk.isChord_sym2Mk.mpr ⟨(hs w₁ hw₁.1).2, fun hm ↦ ((hedge w₁).mp hm).elim hw₁.2.1 hw₁.2.2,
        hv, (hs w₁ hw₁.1).1⟩,
      Walk.isChord_sym2Mk.mpr ⟨(hs w₂ hw₂.1).2, fun hm ↦ ((hedge w₂).mp hm).elim hw₂.2.1 hw₂.2.2,
        hv, (hs w₂ hw₂.1).1⟩⟩

/-- **4-neighbor-on-cycle characterization (Finset filter)**: `IsDCC1At c v` holds iff `v` has at
least 4 neighbors in `c.support.toFinset`. -/
theorem isDCC1At_iff_four_neighbors_mem_support [DecidableEq V] [DecidableRel G.Adj]
    {c : G.Walk u u} (hc : c.IsCycle) {v : V} (hv : v ∈ c.support) :
    IsDCC1At c v ↔ 4 ≤ (c.support.toFinset.filter (G.Adj v)).card := by
  rw [isDCC1At_iff_exists_finset_four_neighbors hc hv]
  exact ⟨fun ⟨s, hs4, hs⟩ ↦ hs4.trans (Finset.card_le_card fun w hw ↦ by
      simpa only [Finset.mem_filter, List.mem_toFinset] using hs w hw),
    fun h4 ↦ ⟨c.support.toFinset.filter (G.Adj v), h4, fun w hw ↦ by
      simpa only [Finset.mem_filter, List.mem_toFinset] using hw⟩⟩

/-- A simple cycle `c` and a 4-element finset of neighbors of `v ∈ c.support` on `c` witness
`HasDCC1 G`. -/
theorem hasDCC1_of_cycle_four_neighbors {c : G.Walk u u} (hc : c.IsCycle) {v : V}
    (hv : v ∈ c.support) (s : Finset V) (hs4 : 4 ≤ s.card)
    (hs : ∀ w ∈ s, w ∈ c.support ∧ G.Adj v w) : HasDCC1 G :=
  ⟨u, c, v, (isDCC1At_iff_exists_finset_four_neighbors hc hv).mpr ⟨s, hs4, hs⟩⟩

private lemma isCycle_length_tail_support {c : G.Walk u u} (hc : c.IsCycle) :
    c.support.tail.length = c.length := by
  rw [← c.support_tail_of_not_nil hc.not_nil, Walk.length_support, Walk.length_tail]
  have := hc.three_le_length; omega

/-- Every `DCC₁` centered at `v` has length at least `5`. -/
lemma IsDCC1At.five_le_length {c : G.Walk u u} {v : V} (hc : IsDCC1At c v) : 5 ≤ c.length := by
  classical
  obtain ⟨s, hs4, hs⟩ := (isDCC1At_iff_exists_finset_four_neighbors hc.1 hc.mem_support).mp hc
  have hsub : insert v s ⊆ c.support.tail.toFinset := fun w hw ↦ by
    rw [List.mem_toFinset]
    have hmem : w ∈ c.support :=
      (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hc.mem_support) (fun h ↦ (hs w h).1)
    rcases eq_or_ne w u with rfl | hwu
    · exact c.end_mem_tail_support hc.1.not_nil
    · exact (List.mem_cons.mp (c.cons_support_tail hc.1.not_nil ▸ hmem)).resolve_left hwu
  have h5 : 5 ≤ (insert v s).card := by
    rw [Finset.card_insert_of_notMem (fun h ↦ G.loopless.irrefl v (hs v h).2)]; omega
  have hcard : c.support.tail.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.1.support_nodup, isCycle_length_tail_support hc.1]
  exact h5.trans ((Finset.card_le_card hsub).trans hcard.le)

/-- Every `DCC₁` has length at least `5`. -/
lemma IsDCC1.five_le_length {c : G.Walk u u} (hc : IsDCC1 c) : 5 ≤ c.length :=
  let ⟨_, hv⟩ := hc; hv.five_le_length

/-- No graph on at most `3` vertices contains a doubly chorded cycle. -/
theorem not_hasDoublyChordedCycle_of_card_le_three [Fintype V] (hcard : Fintype.card V ≤ 3) :
    ¬ HasDoublyChordedCycle G := by
  rintro ⟨u, c, hc⟩
  have h4 := hc.four_le_length
  have hle : c.length ≤ Fintype.card V :=
    isCycle_length_tail_support hc.1 ▸ hc.1.support_nodup.length_le_card
  omega

/-- No graph on at most `4` vertices contains a `DCC₁`. -/
theorem not_hasDCC1_of_card_le_four [Fintype V] (hcard : Fintype.card V ≤ 4) :
    ¬ HasDCC1 G := by
  rintro ⟨u, c, hc⟩
  have h5 := hc.five_le_length
  have hcyc := hc.isDoublyChordedCycle.1
  have hle : c.length ≤ Fintype.card V :=
    isCycle_length_tail_support hcyc ▸ hcyc.support_nodup.length_le_card
  omega

/-- Chords of a walk persist along subgraph inclusions `G₁ ≤ G₂`. -/
lemma Walk.isChord_mapLe {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {u v : V} {p : G₁.Walk u v}
    {e : Sym2 V} (he : p.IsChord e) : (p.mapLe hle).IsChord e := by
  induction e using Sym2.ind with | _ x y
  rw [Walk.isChord_sym2Mk] at he ⊢
  exact ⟨hle he.1, by simpa [Walk.edges_mapLe_eq_edges] using he.2.1,
    by simpa [Walk.support_mapLe_eq_support] using he.2.2⟩

/-- `IsChordedCycle` persists under `G₁ ≤ G₂`. -/
lemma IsChordedCycle.mapLe {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {u : V} {c : G₁.Walk u u}
    (hc : IsChordedCycle c) : IsChordedCycle (c.mapLe hle) :=
  ⟨hc.1.mapLe hle, let ⟨e, he⟩ := hc.2; ⟨e, Walk.isChord_mapLe hle he⟩⟩

/-- `IsDoublyChordedCycle` persists under `G₁ ≤ G₂`. -/
lemma IsDoublyChordedCycle.mapLe {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {u : V}
    {c : G₁.Walk u u} (hc : IsDoublyChordedCycle c) : IsDoublyChordedCycle (c.mapLe hle) :=
  ⟨hc.1.mapLe hle, let ⟨e₁, e₂, hne, h₁, h₂⟩ := hc.2
    ⟨e₁, e₂, hne, Walk.isChord_mapLe hle h₁, Walk.isChord_mapLe hle h₂⟩⟩

/-- `IsDCC1At` persists under `G₁ ≤ G₂`. -/
lemma IsDCC1At.mapLe {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {u v : V} {c : G₁.Walk u u}
    (hc : IsDCC1At c v) : IsDCC1At (c.mapLe hle) v :=
  ⟨hc.1.mapLe hle, let ⟨w₁, w₂, hne, h₁, h₂⟩ := hc.2
    ⟨w₁, w₂, hne, Walk.isChord_mapLe hle h₁, Walk.isChord_mapLe hle h₂⟩⟩

/-- `IsDCC1` persists under `G₁ ≤ G₂`. -/
lemma IsDCC1.mapLe {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {u : V} {c : G₁.Walk u u}
    (hc : IsDCC1 c) : IsDCC1 (c.mapLe hle) :=
  let ⟨v, hv⟩ := hc; ⟨v, hv.mapLe hle⟩

/-- `HasChordedCycle` is monotone with respect to `G₁ ≤ G₂`. -/
theorem HasChordedCycle.mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (h : HasChordedCycle G₁) : HasChordedCycle G₂ :=
  let ⟨u, c, hc⟩ := h; ⟨u, c.mapLe hle, hc.mapLe hle⟩

/-- `HasDoublyChordedCycle` is monotone with respect to `G₁ ≤ G₂`. -/
theorem HasDoublyChordedCycle.mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (h : HasDoublyChordedCycle G₁) : HasDoublyChordedCycle G₂ :=
  let ⟨u, c, hc⟩ := h; ⟨u, c.mapLe hle, hc.mapLe hle⟩

/-- `HasDCC1` is monotone with respect to `G₁ ≤ G₂`. -/
theorem HasDCC1.mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (h : HasDCC1 G₁) : HasDCC1 G₂ :=
  let ⟨u, c, hc⟩ := h; ⟨u, c.mapLe hle, hc.mapLe hle⟩

/-- Injective graph homomorphisms preserve walk chords. -/
lemma Walk.isChord_map_of_injective {f : H →g G} (hf : Function.Injective f) {u v : W}
    {p : H.Walk u v} {e : Sym2 W} (he : p.IsChord e) : (p.map f).IsChord (e.map f) := by
  induction e using Sym2.ind with | _ x y
  rw [Walk.isChord_sym2Mk] at he; rw [Sym2.map_mk, Walk.isChord_sym2Mk]
  refine ⟨f.map_adj he.1, ?_,
    Walk.support_map f p ▸ List.mem_map_of_mem he.2.2.1,
    Walk.support_map f p ▸ List.mem_map_of_mem he.2.2.2⟩
  rw [Walk.edges_map, List.mem_map]
  rintro ⟨e', he', heq⟩
  exact he.2.1 (Sym2.map.injective hf (heq.trans (Sym2.map_mk f x y).symm) ▸ he')

/-- Injective graph homomorphisms preserve `IsChordedCycle`. -/
lemma IsChordedCycle.map_of_injective {f : H →g G} (hf : Function.Injective f) {u : W}
    {c : H.Walk u u} (hc : IsChordedCycle c) : IsChordedCycle (c.map f) :=
  ⟨hc.1.map hf, let ⟨e, he⟩ := hc.2; ⟨e.map f, Walk.isChord_map_of_injective hf he⟩⟩

/-- Injective graph homomorphisms preserve `IsDoublyChordedCycle`. -/
lemma IsDoublyChordedCycle.map_of_injective {f : H →g G} (hf : Function.Injective f) {u : W}
    {c : H.Walk u u} (hc : IsDoublyChordedCycle c) : IsDoublyChordedCycle (c.map f) :=
  ⟨hc.1.map hf, let ⟨e₁, e₂, hne, h₁, h₂⟩ := hc.2
    ⟨e₁.map f, e₂.map f, (Sym2.map.injective hf).ne hne,
      Walk.isChord_map_of_injective hf h₁, Walk.isChord_map_of_injective hf h₂⟩⟩

/-- Injective graph homomorphisms preserve `IsDCC1At`. -/
lemma IsDCC1At.map_of_injective {f : H →g G} (hf : Function.Injective f) {u v : W}
    {c : H.Walk u u} (hc : IsDCC1At c v) : IsDCC1At (c.map f) (f v) :=
  ⟨hc.1.map hf, let ⟨w₁, w₂, hne, h₁, h₂⟩ := hc.2
    ⟨f w₁, f w₂, hf.ne hne,
      by simpa [Sym2.map_mk] using Walk.isChord_map_of_injective hf h₁,
      by simpa [Sym2.map_mk] using Walk.isChord_map_of_injective hf h₂⟩⟩

/-- Injective graph homomorphisms preserve `IsDCC1`. -/
lemma IsDCC1.map_of_injective {f : H →g G} (hf : Function.Injective f) {u : W}
    {c : H.Walk u u} (hc : IsDCC1 c) : IsDCC1 (c.map f) :=
  let ⟨v, hv⟩ := hc; ⟨f v, hv.map_of_injective hf⟩

/-- `HasChordedCycle` transfers along `SimpleGraph.Copy`. -/
theorem HasChordedCycle.of_copy (f : Copy H G) (h : HasChordedCycle H) : HasChordedCycle G :=
  let ⟨u, c, hc⟩ := h; ⟨f u, c.map f.toHom, hc.map_of_injective f.injective⟩

/-- `HasDoublyChordedCycle` transfers along `SimpleGraph.Copy`. -/
theorem HasDoublyChordedCycle.of_copy (f : Copy H G) (h : HasDoublyChordedCycle H) :
    HasDoublyChordedCycle G :=
  let ⟨u, c, hc⟩ := h; ⟨f u, c.map f.toHom, hc.map_of_injective f.injective⟩

/-- `HasDCC1` transfers along `SimpleGraph.Copy`. -/
theorem HasDCC1.of_copy (f : Copy H G) (h : HasDCC1 H) : HasDCC1 G :=
  let ⟨u, c, hc⟩ := h; ⟨f u, c.map f.toHom, hc.map_of_injective f.injective⟩

/-- `HasChordedCycle` transfers along induced embeddings `H ↪g G`. -/
theorem HasChordedCycle.of_embedding (f : H ↪g G) (h : HasChordedCycle H) : HasChordedCycle G :=
  .of_copy f.toCopy h

/-- `HasDoublyChordedCycle` transfers along induced embeddings `H ↪g G`. -/
theorem HasDoublyChordedCycle.of_embedding (f : H ↪g G) (h : HasDoublyChordedCycle H) :
    HasDoublyChordedCycle G := .of_copy f.toCopy h

/-- `HasDCC1` transfers along induced embeddings `H ↪g G`. -/
theorem HasDCC1.of_embedding (f : H ↪g G) (h : HasDCC1 H) : HasDCC1 G := .of_copy f.toCopy h

/-- Graph isomorphisms preserve `HasChordedCycle`. -/
theorem Iso.hasChordedCycle_iff (e : G ≃g H) : HasChordedCycle G ↔ HasChordedCycle H :=
  ⟨.of_copy e.toCopy, .of_copy e.symm.toCopy⟩

/-- Graph isomorphisms preserve `HasDoublyChordedCycle`. -/
theorem Iso.hasDoublyChordedCycle_iff (e : G ≃g H) :
    HasDoublyChordedCycle G ↔ HasDoublyChordedCycle H := ⟨.of_copy e.toCopy, .of_copy e.symm.toCopy⟩

/-- Graph isomorphisms preserve `HasDCC1`. -/
theorem Iso.hasDCC1_iff (e : G ≃g H) : HasDCC1 G ↔ HasDCC1 H :=
  ⟨.of_copy e.toCopy, .of_copy e.symm.toCopy⟩

/-- Rotating a closed walk preserves its chords. -/
lemma Walk.isChord_rotate_iff [DecidableEq V] {c : G.Walk u u} {x : V} (hx : x ∈ c.support)
    {e : Sym2 V} : (c.rotate x hx).IsChord e ↔ c.IsChord e := by
  induction e using Sym2.ind with | _ a b
  simp only [Walk.isChord_sym2Mk, Walk.mem_support_rotate_iff, (c.rotate_edges x hx).perm.mem_iff]

/-- Rotating a cycle preserves `IsDCC1At`. -/
lemma isDCC1At_rotate_iff [DecidableEq V] {c : G.Walk u u} {x v : V} (hx : x ∈ c.support) :
    IsDCC1At (c.rotate x hx) v ↔ IsDCC1At c v := by
  simp only [isDCC1At_iff, Walk.isCycle_rotate, Walk.isChord_rotate_iff]

private lemma isCycle_induce_iff {s : Set V} {u : V} {c : G.Walk u u}
    (hc : ∀ x ∈ c.support, x ∈ s) : (c.induce s hc).IsCycle ↔ c.IsCycle := by
  have hmap := c.map_induce hc
  conv_rhs => rw [← hmap]
  exact (Walk.isCycle_map_iff_of_injective Subtype.val_injective).symm

/-- `Walk.IsChord` is preserved under restricting a walk to an induced subgraph containing its
support. -/
lemma Walk.isChord_induce_iff {s : Set V} {u v : V} {p : G.Walk u v}
    (hp : ∀ x ∈ p.support, x ∈ s) {x y : s} :
    (p.induce s hp).IsChord s(x, y) ↔ p.IsChord s(x.1, y.1) := by
  have hmem : ∀ a b : s, s(a, b) ∈ (p.induce s hp).edges ↔ s(a.1, b.1) ∈ p.edges := fun a b ↦ by
    have hmap : (p.induce s hp).edges.map (Sym2.map Subtype.val) = p.edges := by
      have := congrArg Walk.edges (p.map_induce hp)
      rwa [Walk.edges_map] at this
    refine ⟨fun h ↦ hmap ▸ List.mem_map.mpr ⟨s(a, b), h, rfl⟩, fun h ↦ ?_⟩
    obtain ⟨e', he', heq⟩ := List.mem_map.mp (hmap ▸ h)
    exact Sym2.map.injective Subtype.val_injective
      (heq.trans (Sym2.map_mk Subtype.val a b).symm) ▸ he'
  have hsup : ∀ a : s, a ∈ (p.induce s hp).support ↔ a.1 ∈ p.support := fun a ↦ by
    rw [Walk.support_induce]; simp
  simp only [Walk.isChord_sym2Mk, induce_adj, hmem, hsup]

/-- `IsChordedCycle` is preserved under `Walk.induce`. -/
lemma isChordedCycle_induce_iff {s : Set V} {u : V} {c : G.Walk u u}
    (hc : ∀ x ∈ c.support, x ∈ s) : IsChordedCycle (c.induce s hc) ↔ IsChordedCycle c := by
  refine and_congr (isCycle_induce_iff hc) ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · induction e using Sym2.ind with | _ x y
    exact ⟨s(x.1, y.1), (Walk.isChord_induce_iff hc).mp he⟩
  · induction e using Sym2.ind with | _ x y
    have hxy := Walk.isChord_sym2Mk.mp he
    exact ⟨s(⟨x, hc x hxy.2.2.1⟩, ⟨y, hc y hxy.2.2.2⟩), (Walk.isChord_induce_iff hc).mpr he⟩

/-- `IsDoublyChordedCycle` is preserved under `Walk.induce`. -/
lemma isDoublyChordedCycle_induce_iff {s : Set V} {u : V} {c : G.Walk u u}
    (hc : ∀ x ∈ c.support, x ∈ s) :
    IsDoublyChordedCycle (c.induce s hc) ↔ IsDoublyChordedCycle c := by
  refine and_congr (isCycle_induce_iff hc)
    ⟨fun ⟨e₁, e₂, hne, h₁, h₂⟩ ↦ ?_, fun ⟨e₁, e₂, hne, h₁, h₂⟩ ↦ ?_⟩
  · induction e₁ using Sym2.ind with | _ x₁ y₁
    induction e₂ using Sym2.ind with | _ x₂ y₂
    exact ⟨s(x₁.1, y₁.1), s(x₂.1, y₂.1), (Sym2.map.injective Subtype.val_injective).ne hne,
      (Walk.isChord_induce_iff hc).mp h₁, (Walk.isChord_induce_iff hc).mp h₂⟩
  · induction e₁ using Sym2.ind with | _ x₁ y₁
    induction e₂ using Sym2.ind with | _ x₂ y₂
    have hxy₁ := Walk.isChord_sym2Mk.mp h₁; have hxy₂ := Walk.isChord_sym2Mk.mp h₂
    exact ⟨s(⟨x₁, hc x₁ hxy₁.2.2.1⟩, ⟨y₁, hc y₁ hxy₁.2.2.2⟩),
      s(⟨x₂, hc x₂ hxy₂.2.2.1⟩, ⟨y₂, hc y₂ hxy₂.2.2.2⟩),
      fun heq ↦ hne (congrArg (Sym2.map Subtype.val) heq),
      (Walk.isChord_induce_iff hc).mpr h₁, (Walk.isChord_induce_iff hc).mpr h₂⟩

/-- `IsDCC1At` is preserved under `Walk.induce`. -/
lemma isDCC1At_induce_iff {s : Set V} {u : V} {c : G.Walk u u}
    (hc : ∀ x ∈ c.support, x ∈ s) (v : s) : IsDCC1At (c.induce s hc) v ↔ IsDCC1At c v.1 := by
  refine and_congr (isCycle_induce_iff hc)
    ⟨fun ⟨w₁, w₂, hne, h₁, h₂⟩ ↦ ⟨w₁.1, w₂.1, Subtype.val_injective.ne hne,
      (Walk.isChord_induce_iff hc).mp h₁, (Walk.isChord_induce_iff hc).mp h₂⟩,
    fun ⟨w₁, w₂, hne, h₁, h₂⟩ ↦ ?_⟩
  have hxy₁ := Walk.isChord_sym2Mk.mp h₁; have hxy₂ := Walk.isChord_sym2Mk.mp h₂
  exact ⟨⟨w₁, hc w₁ hxy₁.2.2.2⟩, ⟨w₂, hc w₂ hxy₂.2.2.2⟩, fun heq ↦ hne (congrArg Subtype.val heq),
    (Walk.isChord_induce_iff hc).mpr h₁, (Walk.isChord_induce_iff hc).mpr h₂⟩

/-- `IsDCC1` is preserved under `Walk.induce`. -/
lemma isDCC1_induce_iff {s : Set V} {u : V} {c : G.Walk u u}
    (hc : ∀ x ∈ c.support, x ∈ s) : IsDCC1 (c.induce s hc) ↔ IsDCC1 c :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨v.1, (isDCC1At_induce_iff hc v).mp hv⟩,
    fun ⟨v, hv⟩ ↦ ⟨⟨v, hc v hv.mem_support⟩, (isDCC1At_induce_iff hc _).mpr hv⟩⟩

/-- **Cut-vertex / single-overlap cycle containment**: if `(A ∩ B).Subsingleton` and every edge of
`G` has both endpoints in `A` or both in `B`, then every simple cycle `c` lies entirely in `A` or
entirely in `B`. -/
theorem cycle_support_subset_of_subsingleton_inter {A B : Set V}
    (hinter : (A ∩ B).Subsingleton)
    (hsep : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    (∀ x ∈ c.support, x ∈ A) ∨ (∀ x ∈ c.support, x ∈ B) := by
  classical
  by_contra! hnot
  obtain ⟨⟨b, hb_sup, hb_notA⟩, ⟨a, ha_sup, ha_notB⟩⟩ := hnot
  have ha_A : a ∈ A := by
    by_contra ha_notA
    rcases hsep ((c.rotate a ha_sup).adj_snd (hc.rotate ha_sup).not_nil) with ⟨h, _⟩ | ⟨h, _⟩
    · exact ha_notA h
    · exact ha_notB h
  have hab : a ≠ b := fun heq ↦ hb_notA (heq ▸ ha_A)
  let c' : G.Walk a a := c.rotate a ha_sup
  have hc' : c'.IsCycle := hc.rotate ha_sup
  have hb_sup' : b ∈ c'.support := (c.mem_support_rotate_iff a ha_sup).mpr hb_sup
  let p : G.Walk a b := c'.takeUntil b hb_sup'
  let q : G.Walk b a := c'.dropUntil b hb_sup'
  have hdisj : p.support.tail.Disjoint q.support.tail := by
    have hnodup := hc'.support_nodup
    rw [← c'.take_spec hb_sup', Walk.tail_support_append, List.nodup_append'] at hnodup
    exact hnodup.2.2
  obtain ⟨d₁, hd₁_mem, hd₁_fst, hd₁_snd⟩ := p.exists_boundary_dart A ha_A hb_notA
  obtain ⟨d₂, hd₂_mem, hd₂_fst, hd₂_snd⟩ := q.exists_boundary_dart Aᶜ hb_notA (by simpa using ha_A)
  have hd₁_B := (hsep d₁.adj).resolve_left fun ⟨_, h⟩ ↦ hd₁_snd h
  have hd₂_B := (hsep d₂.adj).resolve_left fun ⟨h, _⟩ ↦ hd₂_fst h
  have hd_eq : d₁.fst = d₂.snd :=
    hinter ⟨hd₁_fst, hd₁_B.1⟩ ⟨by simpa using hd₂_snd, hd₂_B.2⟩
  have hd₁_tail : d₁.fst ∈ p.support.tail := by
    have hmem := p.dart_fst_mem_support_of_mem_darts hd₁_mem
    rw [← p.cons_support_tail (Walk.not_nil_of_ne hab),
      p.support_tail_of_not_nil (Walk.not_nil_of_ne hab), List.mem_cons] at hmem
    exact hmem.resolve_left fun h ↦ ha_notB (h ▸ hd₁_B.1)
  have hd₂_tail : d₂.snd ∈ q.support.tail := by
    have hmem := q.dart_snd_mem_support_of_mem_darts hd₂_mem
    rw [← q.cons_support_tail (Walk.not_nil_of_ne hab.symm),
      q.support_tail_of_not_nil (Walk.not_nil_of_ne hab.symm), List.mem_cons] at hmem
    exact hmem.resolve_left fun h ↦ hb_notA (h ▸ (by simpa using hd₂_snd))
  exact hdisj hd₁_tail (hd_eq ▸ hd₂_tail)

/-- **Cut-vertex / single-overlap decomposition for `HasChordedCycle`**: under
`(A ∩ B).Subsingleton` and no edge between `A \ B` and `B \ A`, `HasChordedCycle` splits over
`G.induce A` and `G.induce B`. -/
theorem hasChordedCycle_iff_of_subsingleton_inter {A B : Set V}
    (hinter : (A ∩ B).Subsingleton)
    (hsep : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) :
    HasChordedCycle G ↔ HasChordedCycle (G.induce A) ∨ HasChordedCycle (G.induce B) := by
  refine ⟨fun ⟨u, c, hc⟩ ↦ ?_, fun h ↦ h.elim (HasChordedCycle.of_embedding (.induce A))
    (HasChordedCycle.of_embedding (.induce B))⟩
  rcases cycle_support_subset_of_subsingleton_inter hinter hsep hc.1 with hA | hB
  · exact Or.inl
      ⟨⟨u, hA u c.start_mem_support⟩, c.induce A hA, (isChordedCycle_induce_iff hA).mpr hc⟩
  · exact Or.inr
      ⟨⟨u, hB u c.start_mem_support⟩, c.induce B hB, (isChordedCycle_induce_iff hB).mpr hc⟩

/-- **Cut-vertex / single-overlap decomposition for `HasDoublyChordedCycle`**. -/
theorem hasDoublyChordedCycle_iff_of_subsingleton_inter {A B : Set V}
    (hinter : (A ∩ B).Subsingleton)
    (hsep : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) :
    HasDoublyChordedCycle G ↔
      HasDoublyChordedCycle (G.induce A) ∨ HasDoublyChordedCycle (G.induce B) := by
  refine ⟨fun ⟨u, c, hc⟩ ↦ ?_, fun h ↦ h.elim (HasDoublyChordedCycle.of_embedding (.induce A))
    (HasDoublyChordedCycle.of_embedding (.induce B))⟩
  rcases cycle_support_subset_of_subsingleton_inter hinter hsep hc.1 with hA | hB
  · exact Or.inl ⟨⟨u, hA u c.start_mem_support⟩, c.induce A hA,
      (isDoublyChordedCycle_induce_iff hA).mpr hc⟩
  · exact Or.inr ⟨⟨u, hB u c.start_mem_support⟩, c.induce B hB,
      (isDoublyChordedCycle_induce_iff hB).mpr hc⟩

/-- **Cut-vertex / single-overlap decomposition for `HasDCC1`**. -/
theorem hasDCC1_iff_of_subsingleton_inter {A B : Set V}
    (hinter : (A ∩ B).Subsingleton)
    (hsep : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) :
    HasDCC1 G ↔ HasDCC1 (G.induce A) ∨ HasDCC1 (G.induce B) := by
  refine ⟨fun ⟨u, c, hc⟩ ↦ ?_, fun h ↦ h.elim (HasDCC1.of_embedding (.induce A))
    (HasDCC1.of_embedding (.induce B))⟩
  rcases cycle_support_subset_of_subsingleton_inter hinter hsep hc.isDoublyChordedCycle.1 with
    hA | hB
  · exact Or.inl ⟨⟨u, hA u c.start_mem_support⟩, c.induce A hA, (isDCC1_induce_iff hA).mpr hc⟩
  · exact Or.inr ⟨⟨u, hB u c.start_mem_support⟩, c.induce B hB, (isDCC1_induce_iff hB).mpr hc⟩

/-- **Bridge cycle containment**: if `A` and `B` are disjoint and at most one edge `s(a₀, b₀)`
crosses between `A` and `B`, then every simple cycle `c` has `c.support ⊆ A` or `c.support ⊆ B`. -/
theorem cycle_support_subset_of_at_most_one_bridge {A B : Set V} (hdisj : Disjoint A B)
    (hcover : ∀ x : V, x ∈ A ∨ x ∈ B) (a₀ b₀ : V)
    (hbridge : ∀ ⦃x y : V⦄, G.Adj x y →
      (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) ∨ s(x, y) = s(a₀, b₀))
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    (∀ x ∈ c.support, x ∈ A) ∨ (∀ x ∈ c.support, x ∈ B) := by
  classical
  by_contra! hnot
  obtain ⟨⟨b, hb_sup, hb_notA⟩, ⟨a, ha_sup, ha_notB⟩⟩ := hnot
  have ha_A : a ∈ A := (hcover a).resolve_right ha_notB
  let c' := c.rotate a ha_sup
  have hc' : c'.IsCycle := hc.rotate ha_sup
  have hb_sup' : b ∈ c'.support := (c.mem_support_rotate_iff a ha_sup).mpr hb_sup
  let p := c'.takeUntil b hb_sup'; let q := c'.dropUntil b hb_sup'
  have hdisj_edges : p.edges.Disjoint q.edges := by
    have hnodup := hc'.isTrail.edges_nodup
    rw [← c'.take_spec hb_sup', Walk.edges_append, List.nodup_append'] at hnodup; exact hnodup.2.2
  obtain ⟨d₁, hd₁_mem, hd₁_fst, hd₁_snd⟩ := p.exists_boundary_dart A ha_A hb_notA
  obtain ⟨d₂, hd₂_mem, hd₂_fst, hd₂_snd⟩ := q.exists_boundary_dart Aᶜ hb_notA (by simpa using ha_A)
  have hd₁_eq : d₁.edge = s(a₀, b₀) :=
    (hbridge d₁.adj).elim (fun ⟨_, h⟩ ↦ absurd h hd₁_snd)
      (fun h ↦ h.elim (fun ⟨h', _⟩ ↦ absurd h' (Set.disjoint_left.mp hdisj hd₁_fst)) id)
  have hd₂_eq : d₂.edge = s(a₀, b₀) :=
    (hbridge d₂.adj).elim (fun ⟨h, _⟩ ↦ absurd h hd₂_fst)
      (fun h ↦ h.elim (fun ⟨_, h'⟩ ↦ absurd h'
        (Set.disjoint_left.mp hdisj (by simpa using hd₂_snd))) id)
  exact hdisj_edges (List.mem_map_of_mem hd₁_mem)
    ((hd₁_eq.trans hd₂_eq.symm) ▸ List.mem_map_of_mem hd₂_mem)

private lemma sum_split_sets :
    let A : Set (V ⊕ W) := Set.range Sum.inl
    let B : Set (V ⊕ W) := Set.range Sum.inr
    (A ∩ B).Subsingleton ∧
      (∀ ⦃x y : V ⊕ W⦄, (G ⊕g H).Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) :=
  ⟨fun _ ⟨⟨_, hx⟩, ⟨_, hy⟩⟩ ↦ False.elim (by cases hx.trans hy.symm), fun {x y} hadj ↦ by
    rcases x with x | x <;> rcases y with y | y <;>
      first | exact Or.inl ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ | exact Or.inr ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ | simp at hadj⟩

/-- Disjoint union `G ⊕g H` contains a doubly chorded cycle iff `G` or `H` does. -/
theorem hasDoublyChordedCycle_sum_iff :
    HasDoublyChordedCycle (G ⊕g H) ↔ HasDoublyChordedCycle G ∨ HasDoublyChordedCycle H := by
  obtain ⟨hinter, hsep⟩ := sum_split_sets (G := G) (H := H)
  have eL : (G ⊕g H).induce (Set.range Sum.inl) ≃g G :=
    (Embedding.sumInl (G := G) (H := H)).isoInduceRange.symm
  have eR : (G ⊕g H).induce (Set.range Sum.inr) ≃g H :=
    (Embedding.sumInr (G := G) (H := H)).isoInduceRange.symm
  rw [hasDoublyChordedCycle_iff_of_subsingleton_inter hinter hsep,
    Iso.hasDoublyChordedCycle_iff eL, Iso.hasDoublyChordedCycle_iff eR]

/-- Disjoint union `G ⊕g H` contains a `DCC₁` iff `G` or `H` does. -/
theorem hasDCC1_sum_iff : HasDCC1 (G ⊕g H) ↔ HasDCC1 G ∨ HasDCC1 H := by
  obtain ⟨hinter, hsep⟩ := sum_split_sets (G := G) (H := H)
  have eL : (G ⊕g H).induce (Set.range Sum.inl) ≃g G :=
    (Embedding.sumInl (G := G) (H := H)).isoInduceRange.symm
  have eR : (G ⊕g H).induce (Set.range Sum.inr) ≃g H :=
    (Embedding.sumInr (G := G) (H := H)).isoInduceRange.symm
  rw [hasDCC1_iff_of_subsingleton_inter hinter hsep, Iso.hasDCC1_iff eL, Iso.hasDCC1_iff eR]

private lemma sum_sup_edge_cycle_subset (v₀ : V) (w₀ : W) {u : V ⊕ W}
    {c : ((G ⊕g H) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr w₀)).Walk u u} (hc : c.IsCycle) :
    (∀ x ∈ c.support, x ∈ Set.range (Sum.inl : V → V ⊕ W)) ∨
      (∀ x ∈ c.support, x ∈ Set.range (Sum.inr : W → V ⊕ W)) := by
  refine cycle_support_subset_of_at_most_one_bridge (A := Set.range Sum.inl)
    (B := Set.range Sum.inr) (by rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨y, h⟩; cases h)
    (by rintro (x | y) <;> [exact Or.inl ⟨x, rfl⟩; exact Or.inr ⟨y, rfl⟩])
    (Sum.inl v₀) (Sum.inr w₀) (fun {x y} hadj ↦ ?_) hc
  rcases x with x | x <;> rcases y with y | y
  · exact Or.inl ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
  · simp only [sup_adj, sum_adj, edge_adj] at hadj
    rcases hadj with h | ⟨(⟨h1, h2⟩ | ⟨h1, _⟩), -⟩
    · cases h
    · cases Sum.inl.inj h1; cases Sum.inr.inj h2; exact Or.inr (Or.inr rfl)
    · cases h1
  · simp only [sup_adj, sum_adj, edge_adj] at hadj
    rcases hadj with h | ⟨(⟨h1, _⟩ | ⟨h1, h2⟩), -⟩
    · cases h
    · cases h1
    · cases Sum.inr.inj h1; cases Sum.inl.inj h2; exact Or.inr (Or.inr Sym2.eq_swap)
  · exact Or.inr (Or.inl ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩)

private def sumSupEdgeInduceLeftIso (v₀ : V) (w₀ : W) :
    ((G ⊕g H) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr w₀)).induce (Set.range Sum.inl) ≃g G where
  toFun := fun ⟨z, hz⟩ ↦ match z, hz with
    | .inl x, _ => x
    | .inr _, hz => False.elim (by rcases hz with ⟨_, h⟩; cases h)
  invFun := fun x ↦ ⟨.inl x, ⟨x, rfl⟩⟩
  left_inv := fun ⟨z, hz⟩ ↦ by
    cases z with
    | inl _ => rfl
    | inr _ => rcases hz with ⟨_, h⟩; cases h
  right_inv := fun _ ↦ rfl
  map_rel_iff' := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
    · dsimp; simp [edge_adj]
    · rcases hb with ⟨_, h⟩; cases h
    · rcases ha with ⟨_, h⟩; cases h
    · rcases ha with ⟨_, h⟩; cases h

private def sumSupEdgeInduceRightIso (v₀ : V) (w₀ : W) :
    ((G ⊕g H) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr w₀)).induce (Set.range Sum.inr) ≃g H where
  toFun := fun ⟨z, hz⟩ ↦ match z, hz with
    | .inr y, _ => y
    | .inl _, hz => False.elim (by rcases hz with ⟨_, h⟩; cases h)
  invFun := fun y ↦ ⟨.inr y, ⟨y, rfl⟩⟩
  left_inv := fun ⟨z, hz⟩ ↦ by
    cases z with
    | inl _ => rcases hz with ⟨_, h⟩; cases h
    | inr _ => rfl
  right_inv := fun _ ↦ rfl
  map_rel_iff' := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
    · rcases ha with ⟨_, h⟩; cases h
    · rcases ha with ⟨_, h⟩; cases h
    · rcases hb with ⟨_, h⟩; cases h
    · dsimp; simp [edge_adj]

/-- Bridging disjoint graphs `G` and `H` by a single edge preserves `HasDoublyChordedCycle`
iff `G` or `H` contains one. -/
theorem hasDoublyChordedCycle_sum_sup_edge_iff (v₀ : V) (w₀ : W) :
    HasDoublyChordedCycle ((G ⊕g H) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr w₀)) ↔
      HasDoublyChordedCycle G ∨ HasDoublyChordedCycle H := by
  refine ⟨fun ⟨u, c, hc⟩ ↦ ?_, fun h ↦
    (HasDoublyChordedCycle.mono le_sup_left) (hasDoublyChordedCycle_sum_iff.mpr h)⟩
  rcases sum_sup_edge_cycle_subset v₀ w₀ hc.1 with hA | hB
  · exact Or.inl <| (Iso.hasDoublyChordedCycle_iff (sumSupEdgeInduceLeftIso v₀ w₀)).mp
      ⟨⟨u, hA u c.start_mem_support⟩, c.induce _ hA, (isDoublyChordedCycle_induce_iff hA).mpr hc⟩
  · exact Or.inr <| (Iso.hasDoublyChordedCycle_iff (sumSupEdgeInduceRightIso v₀ w₀)).mp
      ⟨⟨u, hB u c.start_mem_support⟩, c.induce _ hB, (isDoublyChordedCycle_induce_iff hB).mpr hc⟩

/-- Bridging disjoint graphs `G` and `H` by a single edge preserves `HasDCC1` iff `G` or `H`
contains one. -/
theorem hasDCC1_sum_sup_edge_iff (v₀ : V) (w₀ : W) :
    HasDCC1 ((G ⊕g H) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr w₀)) ↔
      HasDCC1 G ∨ HasDCC1 H := by
  refine ⟨fun ⟨u, c, hc⟩ ↦ ?_, fun h ↦
    (HasDCC1.mono le_sup_left) (hasDCC1_sum_iff.mpr h)⟩
  rcases sum_sup_edge_cycle_subset v₀ w₀ hc.isDoublyChordedCycle.1 with hA | hB
  · exact Or.inl <| (Iso.hasDCC1_iff (sumSupEdgeInduceLeftIso v₀ w₀)).mp
      ⟨⟨u, hA u c.start_mem_support⟩, c.induce _ hA, (isDCC1_induce_iff hA).mpr hc⟩
  · exact Or.inr <| (Iso.hasDCC1_iff (sumSupEdgeInduceRightIso v₀ w₀)).mp
      ⟨⟨u, hB u c.start_mem_support⟩, c.induce _ hB, (isDCC1_induce_iff hB).mpr hc⟩

end CycleChords

/-! ### 2. The 5-Vertex Pattern `K₁ ∨ P₄` and 5-Vertex `DCC₁` Equivalence -/

section FanFour

/-- The 5-vertex fan graph $K_1 \vee P_4$. -/
def fanFourGraph : SimpleGraph (Unit ⊕ Fin 4) :=
  SimpleGraph.join (⊥ : SimpleGraph Unit) (SimpleGraph.pathGraph 4)

/-- Definitional unfolding of `fanFourGraph`. -/
lemma fanFourGraph_def :
    fanFourGraph = SimpleGraph.join (⊥ : SimpleGraph Unit) (SimpleGraph.pathGraph 4) := by rfl

/-- Decidable adjacency on `fanFourGraph`. -/
instance instDecidableRelFanFourGraphAdj : DecidableRel fanFourGraph.Adj :=
  fun a b ↦ decidable_of_iff
    ((SimpleGraph.join (⊥ : SimpleGraph Unit) (SimpleGraph.pathGraph 4)).Adj a b)
    (by rw [fanFourGraph_def])

@[simp]
lemma fanFourGraph_adj_inl_inr (u : Unit) (k : Fin 4) :
    fanFourGraph.Adj (Sum.inl u) (Sum.inr k) := by
  trivial

@[simp]
lemma fanFourGraph_adj_inr_inl (k : Fin 4) (u : Unit) :
    fanFourGraph.Adj (Sum.inr k) (Sum.inl u) := by
  trivial

lemma fanFourGraph_adj_inl_inl (u v : Unit) :
    ¬ fanFourGraph.Adj (Sum.inl u) (Sum.inl v) := by
  cases u; cases v; exact fanFourGraph.loopless.irrefl _

@[simp, grind =]
lemma fanFourGraph_adj_inr_inr (j k : Fin 4) :
    fanFourGraph.Adj (Sum.inr j) (Sum.inr k) ↔ (pathGraph 4).Adj j k := by
  rfl

private lemma card_fanFourGraph_vertex : Fintype.card (Unit ⊕ Fin 4) = 5 := by simp

private def fanFourCycle : fanFourGraph.Walk (Sum.inl ()) (Sum.inl ()) :=
  .cons (fanFourGraph_adj_inl_inr () 0) <|
    .cons ((fanFourGraph_adj_inr_inr 0 1).mpr (by simp [pathGraph_adj])) <|
    .cons ((fanFourGraph_adj_inr_inr 1 2).mpr (by simp [pathGraph_adj])) <|
    .cons ((fanFourGraph_adj_inr_inr 2 3).mpr (by simp [pathGraph_adj])) <|
    .cons (fanFourGraph_adj_inr_inl 3 ()) .nil

private lemma fanFourCycle_support :
    fanFourCycle.support =
      [Sum.inl (), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inl ()] := rfl

private lemma fanFourCycle_edges :
    fanFourCycle.edges =
      [s(Sum.inl (), Sum.inr 0), s(Sum.inr 0, Sum.inr 1), s(Sum.inr 1, Sum.inr 2),
        s(Sum.inr 2, Sum.inr 3), s(Sum.inr 3, Sum.inl ())] := rfl

/-- `fanFourGraph` ($K_1 \vee P_4$) contains a `DCC₁` (on its Hamiltonian 5-cycle). -/
theorem hasDCC1_fanFourGraph : HasDCC1 fanFourGraph := by
  refine ⟨Sum.inl (), fanFourCycle, Sum.inl (), ?_, Sum.inr 1, Sum.inr 2, by decide, ?_, ?_⟩
  · refine ⟨⟨?_, by rintro ⟨⟩⟩, ?_⟩
    · rw [Walk.isTrail_def, fanFourCycle_edges]; simp
    · rw [fanFourCycle_support]; simp
  · rw [Walk.isChord_sym2Mk]
    refine ⟨fanFourGraph_adj_inl_inr () 1, ?_, ?_⟩
    · rw [fanFourCycle_edges]; simp
    · rw [fanFourCycle_support]; simp
  · rw [Walk.isChord_sym2Mk]
    refine ⟨fanFourGraph_adj_inl_inr () 2, ?_, ?_⟩
    · rw [fanFourCycle_edges]; simp
    · rw [fanFourCycle_support]; simp

/-- Any graph containing a copy of `fanFourGraph` ($K_1 \vee P_4$) contains a `DCC₁`. -/
theorem hasDCC1_of_copy_fanFourGraph {V : Type*} {G : SimpleGraph V}
    (f : SimpleGraph.Copy fanFourGraph G) : HasDCC1 G :=
  hasDCC1_fanFourGraph.of_copy f

/-- Any graph that is not `fanFourGraph`-free contains a `DCC₁`. -/
theorem hasDCC1_of_not_free_fanFourGraph {V : Type*} {G : SimpleGraph V}
    (h : ¬ fanFourGraph.Free G) : HasDCC1 G := by
  rw [SimpleGraph.not_free] at h
  obtain ⟨f⟩ := h
  exact hasDCC1_of_copy_fanFourGraph f

/-- Any simple graph with a length-5 `DCC₁` contains a copy of `K₁ ∨ P₄` (`fanFourGraph`). -/
theorem isContained_fanFourGraph_of_isDCC1At_length_five {V : Type*} {G : SimpleGraph V}
    {u v : V} {c : G.Walk u u} (hc : IsDCC1At c v) (hlen : c.length = 5) :
    fanFourGraph ⊑ G := by
  classical
  have hv : v ∈ c.support := hc.mem_support
  let c' := c.rotate v hv
  have hc' : c'.IsCycle := hc.1.rotate hv
  have hlen' : c'.length = 5 := (c.length_rotate v hv).trans hlen
  obtain ⟨s, hs4, hs⟩ :=
    (isDCC1At_iff_exists_finset_four_neighbors hc' c'.start_mem_support).mp
      ((isDCC1At_rotate_iff hv).mpr hc)
  let t : Finset V := Finset.univ.image fun k : Fin 4 ↦ c'.getVert (k.val + 1)
  have hsub : s ⊆ t := by
    intro w hw
    obtain ⟨n, hn_eq, hn_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hs w hw).1
    have hne0 : n ≠ 0 := fun h0 ↦ by
      rw [h0, Walk.getVert_zero] at hn_eq
      exact G.loopless.irrefl v (hn_eq ▸ (hs w hw).2)
    have hne5 : n ≠ 5 := fun h5 ↦ by
      rw [h5, ← hlen', Walk.getVert_length] at hn_eq
      exact G.loopless.irrefl v (hn_eq ▸ (hs w hw).2)
    refine Finset.mem_image.mpr ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hne0)] using hn_eq
  have hs_eq : s = t :=
    Finset.eq_of_subset_of_card_le hsub (((Finset.card_image_le).trans (by simp)).trans hs4)
  have hadj_v : ∀ k : Fin 4, G.Adj v (c'.getVert (k.val + 1)) := fun k ↦
    (hs _ (hs_eq ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)).2
  let f : Unit ⊕ Fin 4 → V
    | .inl () => v
    | .inr k => c'.getVert (k.val + 1)
  have hinj : Function.Injective f := by
    let idx : Unit ⊕ Fin 4 → ℕ | .inl () => 0 | .inr k => k.val + 1
    have hidx_inj : Function.Injective idx := by
      rintro (_ | j) (_ | k) h
      · rfl
      · simp [idx] at h
      · simp [idx] at h
      · simp only [idx, Nat.add_right_cancel_iff] at h
        exact congrArg Sum.inr (Fin.ext h)
    intro x y hxy
    apply hidx_inj
    apply hc'.getVert_injOn'
    · rcases x with _ | j <;> simp [idx, hlen']
    · rcases y with _ | k <;> simp [idx, hlen']
    · simpa [show ∀ z, f z = c'.getVert (idx z) by rintro (_ | k) <;> simp [f, idx]] using hxy
  refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, hinj⟩⟩
  rcases x with _ | j <;> rcases y with _ | k
  · simp at hxy
  · exact hadj_v k
  · exact (hadj_v j).symm
  · rw [fanFourGraph_adj_inr_inr, pathGraph_adj] at hxy
    rcases hxy with hjk | hkj
    · simpa [f, hjk] using c'.adj_getVert_succ (i := j.val + 1) (by omega)
    · simpa [f, hkj] using (c'.adj_getVert_succ (i := k.val + 1) (by omega)).symm

/-- On any `5`-vertex graph, `HasDCC1 G` holds iff `G` contains a copy of `fanFourGraph`. -/
theorem five_vertex_hasDCC1_iff_isContained_fanFourGraph {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 5) (G : SimpleGraph V) :
    HasDCC1 G ↔ fanFourGraph ⊑ G := by
  refine ⟨fun ⟨u, c, v, hc⟩ ↦ ?_, fun ⟨f⟩ ↦ hasDCC1_of_copy_fanFourGraph f⟩
  have h5 : 5 ≤ c.length := hc.five_le_length
  have hle : c.length ≤ 5 := by
    have hlen : c.support.tail.length = c.length := by
      rw [← c.support_tail_of_not_nil hc.1.not_nil, Walk.length_support, Walk.length_tail]
      have := hc.1.three_le_length
      omega
    exact hcard ▸ hlen ▸ hc.1.support_nodup.length_le_card
  exact isContained_fanFourGraph_of_isDCC1At_length_five hc (by omega)

/-- On any `5`-vertex graph, `HasDCC1 G` holds iff `G` is not `(K₁ ∨ P₄)`-free. -/
theorem five_vertex_hasDCC1_iff_not_free_fanFourGraph {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 5) (G : SimpleGraph V) :
    HasDCC1 G ↔ ¬ fanFourGraph.Free G := by
  rw [SimpleGraph.not_free]
  exact five_vertex_hasDCC1_iff_isContained_fanFourGraph hcard G

end FanFour

end Papers.arxiv_2406_17820

end
