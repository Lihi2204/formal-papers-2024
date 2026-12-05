module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fernando Casas Torres, "Completely
   Reachable Almost Group Automata", arXiv:2409.19172, https://arxiv.org/abs/2409.19172.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2409_19172.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# Rystsov Graphs and the Bondar–Volkov Characterization

Formalizes the inductive construction of the Rystsov graphs $\Gamma_k(\mathcal{A})$ and
$\Gamma(\mathcal{A})$ (Section 4.1 of `arXiv:2409.19172`) on an arbitrary finite deterministic
automaton `A : Cslib.FLTS Q α`, together with a complete proof under standard Lean axioms of:

- **Theorem 2** (`\label{bondar2018}`, Bondar–Volkov 2018): if $\Gamma(\mathcal{A}) =
  \Gamma_k(\mathcal{A})$ is strongly connected, then $\mathcal{A}$ is completely reachable; more
  precisely, every non-empty subset $P \subseteq Q$ is the image of $Q$ under a product of words
  of defect at most $k$.

Vertices of $\Gamma_k(\mathcal{A})$ are represented canonically by their foliages (`Set Q`),
which form a partition of `Q` at every level `k ≥ 1` (isomorphic to the nested-SCC tree via
`V ↦ leaf(V)`).
-/

public section

namespace Papers.arxiv_2409_19172

section DigraphHelpers

variable {V : Type*}

/-- Along a cycle through `u` and `v`, if `u ∉ W` and `v ∈ W`, there is an edge `a → b` inside
the strongly connected component of `u` crossing from `Wᶜ` to `W`. -/
theorem exists_adj_crossing_of_mutually_reachable {R : V → V → Prop} {W : Set V} {u v : V}
    (huv : Relation.ReflTransGen R u v) (hvu : Relation.ReflTransGen R v u)
    (hu : u ∉ W) (hv : v ∈ W) :
    ∃ a b : V, R a b ∧
      Relation.ReflTransGen R u a ∧ Relation.ReflTransGen R a u ∧
      Relation.ReflTransGen R u b ∧ Relation.ReflTransGen R b u ∧
      a ∉ W ∧ b ∈ W := by
  induction huv using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hu hv).elim
  | head hstep hrest ih =>
    rename_i x y
    by_cases hy : y ∈ W
    · exact ⟨x, y, hstep, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl,
        Relation.ReflTransGen.single hstep, hrest.trans hvu, hu, hy⟩
    · have hvy : Relation.ReflTransGen R v y := hvu.tail hstep
      obtain ⟨a, b, hab, hya, hay, hyb, hby, haW, hbW⟩ := ih hvy hy
      exact ⟨a, b, hab, hya.head hstep, hay.trans (hrest.trans hvu),
        hyb.head hstep, hby.trans (hrest.trans hvu), haW, hbW⟩

end DigraphHelpers

section RystsovConstruction

variable {Q : Type*} {α : Type*}

/-- One stage of the inductive Rystsov graph construction, recording the foliage partition
`verts ⊆ Set Q` and the directed adjacency relation `adj` on `verts`. -/
@[ext]
structure RystsovLevel (Q : Type*) where
  /-- Foliage sets of the vertices at this stage. -/
  verts : Set (Set Q)
  /-- Directed edges between foliage sets at this stage. -/
  adj : Set Q → Set Q → Prop

/-- The foliage of the strongly connected component of `V` in a Rystsov level `L`. -/
def sccFoliage (L : RystsovLevel Q) (V : Set Q) : Set Q :=
  ⋃ U ∈ {U : Set Q | U ∈ L.verts ∧
    Relation.ReflTransGen L.adj V U ∧ Relation.ReflTransGen L.adj U V}, U

theorem subset_sccFoliage {L : RystsovLevel Q} {V : Set Q} (hV : V ∈ L.verts) :
    V ⊆ sccFoliage L V := by
  intro q hq
  exact Set.mem_biUnion ⟨hV, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩ hq

theorem sccFoliage_eq_of_mutually_reachable {L : RystsovLevel Q} {U V : Set Q}
    (hUV : Relation.ReflTransGen L.adj U V) (hVU : Relation.ReflTransGen L.adj V U) :
    sccFoliage L U = sccFoliage L V := by
  ext q
  simp only [sccFoliage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨W, ⟨hW, hUW, hWU⟩, hqW⟩
    exact ⟨W, ⟨hW, hVU.trans hUW, hWU.trans hUV⟩, hqW⟩
  · rintro ⟨W, ⟨hW, hVW, hWV⟩, hqW⟩
    exact ⟨W, ⟨hW, hUV.trans hVW, hWV.trans hVU⟩, hqW⟩

/-- One inductive step constructing `Γ_{k+1}(A)` from `Γ_k(A)`. -/
def nextRystsovLevel (A : Cslib.FLTS Q α) (k : ℕ) (L : RystsovLevel Q) : RystsovLevel Q :=
  let verts' : Set (Set Q) := sccFoliage L '' L.verts
  { verts := verts'
    adj := fun C D ↦
      C ∈ verts' ∧ D ∈ verts' ∧ C ≠ D ∧
        ((∃ U ∈ L.verts, ∃ W ∈ L.verts, U ⊆ C ∧ W ⊆ D ∧ L.adj U W) ∨
          (∃ w : List α, defect A w = k + 1 ∧ exclSet A w ⊆ C ∧ (duplSet A w ∩ D).Nonempty)) }

/-- The `k`-th Rystsov level `Γ_k(A)` (for `k ≥ 1`; level `0` is the edgeless singleton base so
that `rystsovLevel A 1` has vertices `{{q} | q ∈ Q}` and edges `E₁(A)`). -/
def rystsovLevel (A : Cslib.FLTS Q α) : ℕ → RystsovLevel Q
  | 0 => { verts := Set.range Singleton.singleton, adj := fun _ _ ↦ False }
  | k + 1 => nextRystsovLevel A k (rystsovLevel A k)

/-- The foliage vertex set `Q_k` of `Γ_k(A)`. -/
def rystsovVerts (A : Cslib.FLTS Q α) (k : ℕ) : Set (Set Q) :=
  (rystsovLevel A k).verts

/-- The directed adjacency relation of `Γ_k(A)` on foliage sets. -/
def rystsovAdj (A : Cslib.FLTS Q α) (k : ℕ) (C D : Set Q) : Prop :=
  (rystsovLevel A k).adj C D

/-- The new edges `E_k(A)` added at level `k ≥ 1` using words of exact defect `k`. -/
def rystsovNewEdge (A : Cslib.FLTS Q α) (k : ℕ) (C D : Set Q) : Prop :=
  C ∈ rystsovVerts A k ∧ D ∈ rystsovVerts A k ∧ C ≠ D ∧
    ∃ w : List α, defect A w = k ∧ exclSet A w ⊆ C ∧ (duplSet A w ∩ D).Nonempty

theorem rystsovNewEdge_iff (A : Cslib.FLTS Q α) (k : ℕ) (C D : Set Q) :
    rystsovNewEdge A k C D ↔
      C ∈ rystsovVerts A k ∧ D ∈ rystsovVerts A k ∧ C ≠ D ∧
        ∃ w : List α, defect A w = k ∧ exclSet A w ⊆ C ∧ (duplSet A w ∩ D).Nonempty := by
  rfl

theorem rystsovAdj_succ_iff (A : Cslib.FLTS Q α) (k : ℕ) (C D : Set Q) :
    rystsovAdj A (k + 1) C D ↔
      C ∈ rystsovVerts A (k + 1) ∧ D ∈ rystsovVerts A (k + 1) ∧ C ≠ D ∧
        ((∃ U ∈ rystsovVerts A k, ∃ W ∈ rystsovVerts A k, U ⊆ C ∧ W ⊆ D ∧ rystsovAdj A k U W) ∨
          (∃ w : List α, defect A w = k + 1 ∧ exclSet A w ⊆ C ∧ (duplSet A w ∩ D).Nonempty)) := by
  rfl

/-- The `k`-th Rystsov graph `Γ_k(A)` as a `Mathlib` `Digraph` on its vertex set `Q_k`. -/
def rystsovDigraph (A : Cslib.FLTS Q α) (k : ℕ) : Digraph (rystsovVerts A k) where
  Adj u v := rystsovAdj A k u.1 v.1

/-- `Γ_k(A)` is strongly connected if every vertex can reach every other vertex. -/
def IsStronglyConnectedLevel (A : Cslib.FLTS Q α) (k : ℕ) : Prop :=
  ∀ u v : rystsovVerts A k, Relation.ReflTransGen (rystsovDigraph A k).Adj u v

/-- The foliage `leaf(C_q^{[k]})` of the strongly connected component of `Γ_k(A)` containing `q`,
with `rystsovComp A 0 q = {q}` (`C_q^{[0]} = {q}`). -/
def rystsovComp (A : Cslib.FLTS Q α) : ℕ → Q → Set Q
  | 0, q => {q}
  | k + 1, q => sccFoliage (rystsovLevel A (k + 1)) (rystsovComp A k q)

@[simp]
theorem rystsovComp_zero (A : Cslib.FLTS Q α) (q : Q) : rystsovComp A 0 q = {q} := by
  rfl

theorem rystsovLevel_zero_verts (A : Cslib.FLTS Q α) :
    rystsovVerts A 0 = Set.range Singleton.singleton := by
  rfl

theorem rystsovVerts_one (A : Cslib.FLTS Q α) :
    rystsovVerts A 1 = Set.range Singleton.singleton := by
  ext C
  simp only [rystsovVerts, rystsovLevel, nextRystsovLevel, Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    refine ⟨q, ?_⟩
    ext x
    simp only [sccFoliage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨{x}, ⟨⟨x, rfl⟩, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩, rfl⟩
    · rintro ⟨U, ⟨⟨r, rfl⟩, hqr, _⟩, hxr⟩
      rcases Relation.ReflTransGen.cases_tail hqr with hsr | ⟨_, _, hstep⟩
      · rw [hsr] at hxr; exact hxr
      · exact hstep.elim
  · rintro ⟨q, rfl⟩
    refine ⟨{q}, ⟨q, rfl⟩, ?_⟩
    ext x
    simp only [sccFoliage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, Set.mem_singleton_iff]
    constructor
    · rintro ⟨U, ⟨⟨r, rfl⟩, hqr, _⟩, hxr⟩
      rcases Relation.ReflTransGen.cases_tail hqr with hsr | ⟨_, _, hstep⟩
      · rw [hsr] at hxr; exact hxr
      · exact hstep.elim
    · rintro rfl
      exact ⟨{x}, ⟨⟨x, rfl⟩, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩, rfl⟩

theorem rystsovAdj_one_iff (A : Cslib.FLTS Q α) (C D : Set Q) :
    rystsovAdj A 1 C D ↔ rystsovNewEdge A 1 C D := by
  simp only [rystsovAdj, rystsovNewEdge, rystsovLevel, nextRystsovLevel, rystsovVerts]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro (⟨_, _, _, _, _, _, h⟩ | h)
    · exact h.elim
    · exact h
  · exact Or.inr

/-- Concrete characterization of edges in `Γ₁(A)`: `{p} → {q}` iff there is a defect-1 word `w`
with `excl(w) = {p}` and `dupl(w) = {q}`. -/
theorem rystsovAdj_one_singleton_iff [Finite Q] (A : Cslib.FLTS Q α) (p q : Q) :
    rystsovAdj A 1 {p} {q} ↔
      ∃ w : List α, defect A w = 1 ∧ exclSet A w = {p} ∧ duplSet A w = {q} := by
  rw [rystsovAdj_one_iff, rystsovNewEdge]
  have hp : ({p} : Set Q) ∈ rystsovVerts A 1 := by rw [rystsovVerts_one]; exact ⟨p, rfl⟩
  have hq : ({q} : Set Q) ∈ rystsovVerts A 1 := by rw [rystsovVerts_one]; exact ⟨q, rfl⟩
  constructor
  · rintro ⟨_, _, _, w, hdef, hex, hdu⟩
    obtain ⟨e, d, _, hex_eq, hdu_eq, _⟩ := defect_one_word_structure A hdef
    have hep : e = p := by
      have : e ∈ ({p} : Set Q) := hex (by rw [hex_eq]; exact Set.mem_singleton e)
      exact Set.mem_singleton_iff.mp this
    have hdq : d = q := by
      obtain ⟨x, hx1, hx2⟩ := hdu
      rw [hdu_eq, Set.mem_singleton_iff] at hx1
      rw [Set.mem_singleton_iff] at hx2
      exact hx1.symm.trans hx2
    exact ⟨w, hdef, by rw [hex_eq, hep], by rw [hdu_eq, hdq]⟩
  · rintro ⟨w, hdef, hex, hdu⟩
    have hne : ({p} : Set Q) ≠ {q} := by
      intro heq
      have hpq : p = q := Set.singleton_eq_singleton_iff.mp heq
      have hdisj := disjoint_exclSet_duplSet A w
      rw [hex, hdu, hpq, Set.disjoint_singleton] at hdisj
      exact hdisj rfl
    exact ⟨hp, hq, hne, w, hdef, hex.subset, ⟨q, by rw [hdu]; exact Set.mem_singleton q, rfl⟩⟩

theorem rystsovAdj_mem_left {A : Cslib.FLTS Q α} {k : ℕ} {C D : Set Q}
    (h : rystsovAdj A k C D) : C ∈ rystsovVerts A k := by
  cases k with
  | zero => exact h.elim
  | succ k => exact h.1

theorem rystsovAdj_mem_right {A : Cslib.FLTS Q α} {k : ℕ} {C D : Set Q}
    (h : rystsovAdj A k C D) : D ∈ rystsovVerts A k := by
  cases k with
  | zero => exact h.elim
  | succ k => exact h.2.1

theorem rystsovAdj_ne {A : Cslib.FLTS Q α} {k : ℕ} {C D : Set Q}
    (h : rystsovAdj A k C D) : C ≠ D := by
  cases k with
  | zero => exact h.elim
  | succ k => exact h.2.2.1

/-- Lifting `ReflTransGen` between the ambient `rystsovAdj A k` and `rystsovDigraph A k`. -/
theorem reflTransGen_rystsovDigraph_iff {A : Cslib.FLTS Q α} {k : ℕ}
    (u v : rystsovVerts A k) :
    Relation.ReflTransGen (rystsovDigraph A k).Adj u v ↔
      Relation.ReflTransGen (rystsovAdj A k) u.1 v.1 := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail hstep
  · intro h
    suffices ∀ C D : Set Q, Relation.ReflTransGen (rystsovAdj A k) C D →
        ∀ (hC : C ∈ rystsovVerts A k) (hD : D ∈ rystsovVerts A k),
          Relation.ReflTransGen (rystsovDigraph A k).Adj ⟨C, hC⟩ ⟨D, hD⟩ from
      this u.1 v.1 h u.2 v.2
    intro C D hCD
    induction hCD with
    | refl => intro hC _; exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      intro hC hD
      have hmid := rystsovAdj_mem_left hstep
      exact (ih hC hmid).tail hstep

/-- Every level `rystsovVerts A k` is a partition of `Q`, and `rystsovComp A k q` is the unique
vertex of `rystsovVerts A (k + 1)` containing `q`. -/
theorem isPartition_and_comp_invariants (A : Cslib.FLTS Q α) :
    ∀ k : ℕ,
      Setoid.IsPartition (rystsovVerts A (k + 1)) ∧
      (∀ q : Q, rystsovComp A k q ∈ rystsovVerts A (k + 1)) ∧
      (∀ q : Q, q ∈ rystsovComp A k q) ∧
      (rystsovVerts A (k + 1) = Set.range (rystsovComp A k)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rystsovVerts_one]
      refine ⟨?_, fun q ↦ ⟨{q}, ⟨⟨q, rfl⟩, rfl⟩, ?_⟩⟩
      · rintro ⟨q, hq⟩
        exact Set.singleton_ne_empty q hq
      · rintro B ⟨⟨r, rfl⟩, hqr⟩
        rw [Set.mem_singleton_iff] at hqr
        rw [hqr]
    · intro q
      rw [rystsovVerts_one, rystsovComp_zero]
      exact ⟨q, rfl⟩
    · intro q
      exact Set.mem_singleton q
    · exact rystsovVerts_one A
  | succ k ih =>
    obtain ⟨hpart, hmem, hself, hrange⟩ := ih
    have hcomp_mem : ∀ q : Q, rystsovComp A (k + 1) q ∈ rystsovVerts A (k + 2) := by
      intro q
      exact ⟨rystsovComp A k q, hmem q, rfl⟩
    have hcomp_self : ∀ q : Q, q ∈ rystsovComp A (k + 1) q := by
      intro q
      exact subset_sccFoliage (hmem q) (hself q)
    have hverts_range : rystsovVerts A (k + 2) = Set.range (rystsovComp A (k + 1)) := by
      ext C
      constructor
      · rintro ⟨V, hV, rfl⟩
        have hV' : V ∈ rystsovVerts A (k + 1) := hV
        rw [hrange] at hV'
        obtain ⟨q, rfl⟩ := hV'
        exact ⟨q, rfl⟩
      · rintro ⟨q, rfl⟩
        exact hcomp_mem q
    have hpart_succ : Setoid.IsPartition (rystsovVerts A (k + 2)) := by
      refine ⟨?_, fun q ↦ ⟨rystsovComp A (k + 1) q, ⟨hcomp_mem q, hcomp_self q⟩, ?_⟩⟩
      · rw [hverts_range]
        rintro ⟨q, hq⟩
        have := hcomp_self q
        rw [hq] at this
        exact this
      · rintro C ⟨hC, hqC⟩
        rw [hverts_range] at hC
        obtain ⟨r, rfl⟩ := hC
        simp only [rystsovComp, sccFoliage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hqC
        obtain ⟨U, ⟨hU, hrU, hUr⟩, hqU⟩ := hqC
        have hUq : U = rystsovComp A k q := by
          obtain ⟨D, _, hDuniq⟩ := hpart.2 q
          exact (hDuniq U ⟨hU, hqU⟩).trans (hDuniq _ ⟨hmem q, hself q⟩).symm
        rw [hUq] at hrU hUr
        exact sccFoliage_eq_of_mutually_reachable hrU hUr
    exact ⟨hpart_succ, hcomp_mem, hcomp_self, hverts_range⟩

theorem isPartition_rystsovVerts (A : Cslib.FLTS Q α) (k : ℕ) :
    Setoid.IsPartition (rystsovVerts A k) := by
  cases k with
  | zero =>
    refine ⟨?_, fun q ↦ ⟨{q}, ⟨⟨q, rfl⟩, rfl⟩, ?_⟩⟩
    · rintro ⟨q, hq⟩; exact Set.singleton_ne_empty q hq
    · rintro B ⟨⟨r, rfl⟩, hqr⟩; rw [Set.mem_singleton_iff.mp hqr]
  | succ k => exact (isPartition_and_comp_invariants A k).1

theorem rystsovComp_mem_verts (A : Cslib.FLTS Q α) (k : ℕ) (q : Q) :
    rystsovComp A k q ∈ rystsovVerts A (k + 1) :=
  (isPartition_and_comp_invariants A k).2.1 q

theorem mem_rystsovComp_self (A : Cslib.FLTS Q α) (k : ℕ) (q : Q) :
    q ∈ rystsovComp A k q :=
  (isPartition_and_comp_invariants A k).2.2.1 q

theorem rystsovVerts_succ_eq_range (A : Cslib.FLTS Q α) (k : ℕ) :
    rystsovVerts A (k + 1) = Set.range (rystsovComp A k) :=
  (isPartition_and_comp_invariants A k).2.2.2

theorem rystsovComp_subset_succ (A : Cslib.FLTS Q α) (k : ℕ) (q : Q) :
    rystsovComp A k q ⊆ rystsovComp A (k + 1) q :=
  subset_sccFoliage (rystsovComp_mem_verts A k q)

theorem rystsovComp_mono (A : Cslib.FLTS Q α) {j k : ℕ} (hjk : j ≤ k) (q : Q) :
    rystsovComp A j q ⊆ rystsovComp A k q := by
  induction hjk with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (rystsovComp_subset_succ A _ q)

theorem eq_rystsovComp_of_mem {A : Cslib.FLTS Q α} {k : ℕ} {C : Set Q} {q : Q}
    (hC : C ∈ rystsovVerts A (k + 1)) (hq : q ∈ C) :
    C = rystsovComp A k q := by
  obtain ⟨D, _, hDuniq⟩ := (isPartition_rystsovVerts A (k + 1)).2 q
  exact (hDuniq C ⟨hC, hq⟩).trans
    (hDuniq _ ⟨rystsovComp_mem_verts A k q, mem_rystsovComp_self A k q⟩).symm

theorem rystsovComp_eq_of_mem {A : Cslib.FLTS Q α} {k : ℕ} {p q : Q}
    (hp : p ∈ rystsovComp A k q) :
    rystsovComp A k p = rystsovComp A k q :=
  (eq_rystsovComp_of_mem (rystsovComp_mem_verts A k q) hp).symm

theorem mem_rystsovComp_succ_iff (A : Cslib.FLTS Q α) (k : ℕ) (p q : Q) :
    p ∈ rystsovComp A (k + 1) q ↔
      Relation.ReflTransGen (rystsovAdj A (k + 1)) (rystsovComp A k q) (rystsovComp A k p) ∧
      Relation.ReflTransGen (rystsovAdj A (k + 1)) (rystsovComp A k p) (rystsovComp A k q) := by
  constructor
  · intro hp
    simp only [rystsovComp, sccFoliage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hp
    obtain ⟨U, ⟨hU, h1, h2⟩, hpU⟩ := hp
    have hUp : U = rystsovComp A k p := eq_rystsovComp_of_mem hU hpU
    rw [← hUp]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact Set.mem_biUnion ⟨rystsovComp_mem_verts A k p, h1, h2⟩ (mem_rystsovComp_self A k p)

/-- Every edge `C → D` in `Γ_k(A)` is witnessed by a word `w` of defect `1 ≤ defect(w) ≤ k` with
`excl(w) ⊆ C` and `dupl(w) ∩ D ≠ ∅`. -/
theorem exists_word_of_rystsovAdj (A : Cslib.FLTS Q α) :
    ∀ (k : ℕ) (C D : Set Q), rystsovAdj A k C D →
      ∃ w : List α, 1 ≤ defect A w ∧ defect A w ≤ k ∧
        exclSet A w ⊆ C ∧ (duplSet A w ∩ D).Nonempty := by
  intro k
  induction k with
  | zero => intro _ _ h; exact h.elim
  | succ k ih =>
    rintro C D ⟨_, _, _, h⟩
    rcases h with ⟨U, _, W, _, hUC, hWD, hUW⟩ | ⟨w, hdef, hex, hdu⟩
    · obtain ⟨w, h1, hle, hex, ⟨q, hq1, hq2⟩⟩ := ih U W hUW
      exact ⟨w, h1, Nat.le_succ_of_le hle, hex.trans hUC, ⟨q, hq1, hWD hq2⟩⟩
    · exact ⟨w, by omega, hdef.le, hex, hdu⟩

/-- If `Γ_k(A)` is strongly connected and `Q` is nonempty, then
`Set.univ ∈ rystsovVerts A (k + 1)`. -/
theorem univ_mem_rystsovVerts_of_isStronglyConnectedLevel [Nonempty Q] {A : Cslib.FLTS Q α}
    {k : ℕ} (hk : 1 ≤ k) (hsc : IsStronglyConnectedLevel A k) :
    Set.univ ∈ rystsovVerts A (k + 1) := by
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hcomp : rystsovComp A (m + 1) q₀ = Set.univ := by
    ext p
    simp only [Set.mem_univ, iff_true]
    rw [mem_rystsovComp_succ_iff]
    have h1 := hsc ⟨rystsovComp A m q₀, rystsovComp_mem_verts A m q₀⟩
      ⟨rystsovComp A m p, rystsovComp_mem_verts A m p⟩
    have h2 := hsc ⟨rystsovComp A m p, rystsovComp_mem_verts A m p⟩
      ⟨rystsovComp A m q₀, rystsovComp_mem_verts A m q₀⟩
    exact ⟨(reflTransGen_rystsovDigraph_iff _ _).mp h1,
      (reflTransGen_rystsovDigraph_iff _ _).mp h2⟩
  rw [← hcomp]
  exact rystsovComp_mem_verts A (m + 1) q₀

theorem isStronglyConnectedLevel_iff_comp_eq_univ (A : Cslib.FLTS Q α)
    (k : ℕ) (q₀ : Q) :
    IsStronglyConnectedLevel A (k + 1) ↔ rystsovComp A (k + 1) q₀ = Set.univ := by
  constructor
  · intro hsc
    ext p
    simp only [Set.mem_univ, iff_true]
    rw [mem_rystsovComp_succ_iff]
    have h1 := hsc ⟨rystsovComp A k q₀, rystsovComp_mem_verts A k q₀⟩
      ⟨rystsovComp A k p, rystsovComp_mem_verts A k p⟩
    have h2 := hsc ⟨rystsovComp A k p, rystsovComp_mem_verts A k p⟩
      ⟨rystsovComp A k q₀, rystsovComp_mem_verts A k q₀⟩
    exact ⟨(reflTransGen_rystsovDigraph_iff _ _).mp h1,
      (reflTransGen_rystsovDigraph_iff _ _).mp h2⟩
  · intro huniv u v
    have hu : u.1 ∈ Set.range (rystsovComp A k) := rystsovVerts_succ_eq_range A k ▸ u.2
    have hv : v.1 ∈ Set.range (rystsovComp A k) := rystsovVerts_succ_eq_range A k ▸ v.2
    obtain ⟨p, hp⟩ := hu
    obtain ⟨r, hr⟩ := hv
    have hp_mem : p ∈ rystsovComp A (k + 1) q₀ := by rw [huniv]; trivial
    have hr_mem : r ∈ rystsovComp A (k + 1) q₀ := by rw [huniv]; trivial
    rw [mem_rystsovComp_succ_iff] at hp_mem hr_mem
    rw [reflTransGen_rystsovDigraph_iff, ← hp, ← hr]
    exact hp_mem.2.trans hr_mem.1

/-- Stopping condition for the inductive construction of `Γ(A)`: at step `k ≥ 1`, either `Γ_k(A)`
is strongly connected, or every SCC of `Γ_k(A)` has foliage size `< k + 1`. -/
def rystsovStops (A : Cslib.FLTS Q α) (k : ℕ) : Prop :=
  1 ≤ k ∧ (IsStronglyConnectedLevel A k ∨ ∀ C ∈ rystsovVerts A (k + 1), C.ncard < k + 1)

theorem rystsovStops_iff (A : Cslib.FLTS Q α) (k : ℕ) :
    rystsovStops A k ↔
      1 ≤ k ∧ (IsStronglyConnectedLevel A k ∨ ∀ C ∈ rystsovVerts A (k + 1), C.ncard < k + 1) := by
  rfl

theorem exists_rystsovStops [Finite Q] (A : Cslib.FLTS Q α) : ∃ k : ℕ, rystsovStops A k := by
  refine ⟨max 1 (Nat.card Q), le_max_left _ _, Or.inr fun C _ ↦ ?_⟩
  have hle : C.ncard ≤ Nat.card Q := Set.ncard_le_card C
  have hmax : Nat.card Q ≤ max 1 (Nat.card Q) := le_max_right _ _
  omega

/-- The termination index `k ≥ 1` at which `Γ(A) := Γ_k(A)`. -/
noncomputable def rystsovStopIndex [Finite Q] (A : Cslib.FLTS Q α) : ℕ :=
  @Nat.find (rystsovStops A) (Classical.decPred _) (exists_rystsovStops A)

theorem rystsovStopIndex_spec [Finite Q] (A : Cslib.FLTS Q α) :
    rystsovStops A (rystsovStopIndex A) :=
  @Nat.find_spec (rystsovStops A) (Classical.decPred _) (exists_rystsovStops A)

theorem rystsovStopIndex_le_of_stops [Finite Q] (A : Cslib.FLTS Q α) {k : ℕ}
    (hk : rystsovStops A k) : rystsovStopIndex A ≤ k :=
  @Nat.find_min' (rystsovStops A) (Classical.decPred _) (exists_rystsovStops A) k hk

theorem one_le_rystsovStopIndex [Finite Q] (A : Cslib.FLTS Q α) :
    1 ≤ rystsovStopIndex A :=
  (rystsovStopIndex_spec A).1

/-- The final Rystsov graph `Γ(A) := Γ_{rystsovStopIndex A}(A)`. -/
noncomputable def rystsovGraph [Finite Q] (A : Cslib.FLTS Q α) :
    Digraph (rystsovVerts A (rystsovStopIndex A)) :=
  rystsovDigraph A (rystsovStopIndex A)

/-- Inherited edges between distinct SCCs of `Γ_j(A)` are acyclic: if `E_{j+1}` is empty, then
every SCC of `Γ_{j+1}(A)` is a singleton `{C}`, so `rystsovComp A (j + 1) q = rystsovComp A j q`. -/
theorem rystsovComp_succ_eq_of_no_new_edges {A : Cslib.FLTS Q α} {j : ℕ}
    (hno : ∀ C D : Set Q, ¬ rystsovNewEdge A (j + 1) C D) (q : Q) :
    rystsovComp A (j + 1) q = rystsovComp A j q := by
  apply Set.Subset.antisymm _ (rystsovComp_subset_succ A j q)
  intro p hp
  rw [mem_rystsovComp_succ_iff] at hp
  obtain ⟨h1, h2⟩ := hp
  cases j with
  | zero =>
    rcases Relation.ReflTransGen.cases_tail h1 with heq | ⟨_, _, hstep⟩
    · rw [← heq]; exact mem_rystsovComp_self A 0 p
    · exact (hno _ _ ((rystsovAdj_one_iff A _ _).mp hstep)).elim
  | succ m =>
    have hlift : ∀ C D : Set Q,
        Relation.ReflTransGen (rystsovAdj A (m + 2)) C D →
          C ∈ rystsovVerts A (m + 2) →
          ∀ c d : Q, c ∈ C → d ∈ D →
            Relation.ReflTransGen (rystsovAdj A (m + 1)) (rystsovComp A m c)
              (rystsovComp A m d) := by
      intro C D hCD
      induction hCD with
      | refl =>
        intro hC c d hc hd
        have hCc : C = rystsovComp A (m + 1) c := eq_rystsovComp_of_mem hC hc
        rw [hCc] at hd
        exact ((mem_rystsovComp_succ_iff A m d c).mp hd).1
      | tail hrest hstep ih =>
        rename_i B E
        intro hC c d hc hd
        have hB : B ∈ rystsovVerts A (m + 2) := rystsovAdj_mem_left hstep
        have hE : E ∈ rystsovVerts A (m + 2) := rystsovAdj_mem_right hstep
        rcases hstep.2.2.2 with ⟨U, hU, W, hW, hUB, hWE, hUW⟩ | hnew
        · obtain ⟨u, hu⟩ : U.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
            (isPartition_rystsovVerts A (m + 1)).1 (h ▸ hU)
          obtain ⟨w, hw⟩ : W.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
            (isPartition_rystsovVerts A (m + 1)).1 (h ▸ hW)
          have hUu : U = rystsovComp A m u := eq_rystsovComp_of_mem hU hu
          have hWw : W = rystsovComp A m w := eq_rystsovComp_of_mem hW hw
          have hcu : Relation.ReflTransGen (rystsovAdj A (m + 1))
              (rystsovComp A m c) (rystsovComp A m u) := ih hC c u hc (hUB hu)
          have huw : rystsovAdj A (m + 1) (rystsovComp A m u) (rystsovComp A m w) := by
            rwa [← hUu, ← hWw]
          have hwd : Relation.ReflTransGen (rystsovAdj A (m + 1))
              (rystsovComp A m w) (rystsovComp A m d) := by
            have hEw : E = rystsovComp A (m + 1) w := eq_rystsovComp_of_mem hE (hWE hw)
            rw [hEw] at hd
            exact ((mem_rystsovComp_succ_iff A m d w).mp hd).1
          exact (hcu.tail huw).trans hwd
        · exact (hno B E ⟨hB, hE, hstep.2.2.1, hnew⟩).elim
    have hqp : Relation.ReflTransGen (rystsovAdj A (m + 1))
        (rystsovComp A m q) (rystsovComp A m p) :=
      hlift _ _ h1 (rystsovComp_mem_verts A (m + 1) q) q p
        (mem_rystsovComp_self A (m + 1) q) (mem_rystsovComp_self A (m + 1) p)
    have hpq : Relation.ReflTransGen (rystsovAdj A (m + 1))
        (rystsovComp A m p) (rystsovComp A m q) :=
      hlift _ _ h2 (rystsovComp_mem_verts A (m + 1) p) p q
        (mem_rystsovComp_self A (m + 1) p) (mem_rystsovComp_self A (m + 1) q)
    exact (mem_rystsovComp_succ_iff A m p q).mpr ⟨hqp, hpq⟩

/-- If `Γ(A) = Γ_k(A)` is not strongly connected (so every SCC of `Γ_k(A)` has foliage size
`< k + 1`), then for all `j ≥ k` the SCCs stabilize: `rystsovComp A j q = rystsovComp A k q`. -/
theorem rystsovComp_stabilizes_of_not_stronglyConnected [Finite Q] (A : Cslib.FLTS Q α)
    (hnsc : ¬ IsStronglyConnectedLevel A (rystsovStopIndex A)) :
    ∀ j : ℕ, rystsovStopIndex A ≤ j →
      ∀ q : Q, rystsovComp A j q = rystsovComp A (rystsovStopIndex A) q := by
  have hsmall : ∀ C ∈ rystsovVerts A (rystsovStopIndex A + 1),
      C.ncard < rystsovStopIndex A + 1 :=
    (rystsovStopIndex_spec A).2.resolve_left hnsc
  intro j hkj
  induction hkj with
  | refl => intro _; rfl
  | @step j hkj ih =>
    have hno : ∀ C D : Set Q, ¬ rystsovNewEdge A (j + 1) C D := by
      rintro C D ⟨hC, _, _, w, hdef, hex, _⟩
      rw [rystsovVerts_succ_eq_range] at hC
      obtain ⟨r, rfl⟩ := hC
      rw [ih r] at hex
      have hcard := Set.ncard_le_ncard hex (Set.toFinite _)
      have hlt := hsmall (rystsovComp A (rystsovStopIndex A) r)
        (rystsovComp_mem_verts A (rystsovStopIndex A) r)
      have hkj' : rystsovStopIndex A ≤ j := hkj
      rw [← defect_eq_ncard] at hcard
      omega
    intro q
    rw [rystsovComp_succ_eq_of_no_new_edges hno q, ih q]

/-- **Theorem 2** (`\label{bondar2018}`, Bondar–Volkov 2018): if `Γ_k(A)` is strongly connected
(with `k ≥ 1`), then for every non-empty subset `P ⊆ Q` there is a product `ws.flatten` of words
of defect at most `k` such that `Q · ws.flatten = P`. -/
theorem exists_product_defect_le_of_isStronglyConnectedLevel [Finite Q] (A : Cslib.FLTS Q α)
    {k : ℕ} (hk : 1 ≤ k) (hsc : IsStronglyConnectedLevel A k) :
    ∀ P : Set Q, P.Nonempty →
      ∃ ws : List (List α), (∀ w ∈ ws, defect A w ≤ k) ∧ setAct A Set.univ ws.flatten = P := by
  classical
  have := Fintype.ofFinite Q
  intro P hPne
  have hQne : Nonempty Q := ⟨hPne.some⟩
  -- Strong induction on `Nat.card Q - P.ncard`.
  suffices ∀ n : ℕ, ∀ P : Set Q, P.Nonempty → Nat.card Q - P.ncard = n →
      ∃ ws : List (List α), (∀ w ∈ ws, defect A w ≤ k) ∧ setAct A Set.univ ws.flatten = P from
    this (Nat.card Q - P.ncard) P hPne rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P hPne hdiff
    by_cases hPuniv : P = Set.univ
    · refine ⟨[], ?_, by simp [hPuniv]⟩
      intro _ h
      cases h
    · have hPcne : Pᶜ.Nonempty := Set.nonempty_compl.mpr hPuniv
      -- Mixed predicate on foliage sets: intersects both `P` and `Pᶜ`.
      let Mixed : Set Q → Prop := fun C ↦ (C ∩ P).Nonempty ∧ (C ∩ Pᶜ).Nonempty
      have hex_mixed : ∃ j : ℕ, ∃ M ∈ rystsovVerts A (j + 1), Mixed M := by
        refine ⟨k, Set.univ, univ_mem_rystsovVerts_of_isStronglyConnectedLevel hk hsc, ?_⟩
        simpa [Mixed] using ⟨hPne, hPcne⟩
      let j := Nat.find hex_mixed
      have hj_spec : ∃ M ∈ rystsovVerts A (j + 1), Mixed M := Nat.find_spec hex_mixed
      have hj_le : j ≤ k := Nat.find_min' hex_mixed
        ⟨Set.univ, univ_mem_rystsovVerts_of_isStronglyConnectedLevel hk hsc, by
          simpa [Mixed] using ⟨hPne, hPcne⟩⟩
      have hj_pos : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        obtain ⟨M, hM, ⟨x, hxM, hxP⟩, ⟨y, hyM, hyPc⟩⟩ := hj_spec
        rw [hj0, rystsovVerts_one] at hM
        obtain ⟨r, rfl⟩ := hM
        have hxr : x = r := Set.mem_singleton_iff.mp hxM
        have hyr : y = r := Set.mem_singleton_iff.mp hyM
        exact hyPc (hyr ▸ hxr ▸ hxP)
      have hno_mixed_prev : ∀ V ∈ rystsovVerts A j, ¬ Mixed V := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hmin := Nat.find_min hex_mixed (show m < j by omega)
        intro V hV hVm
        have hm' : j = m + 1 := hm
        have hV' : V ∈ rystsovVerts A (m + 1) := by rwa [← hm']
        exact hmin ⟨V, hV', hVm⟩
      obtain ⟨M, hM, ⟨p, hpM, hpP⟩, ⟨s, hsM, hsPc⟩⟩ := hj_spec
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hMp : M = rystsovComp A (m + 1) p := by
        have hM' : M ∈ rystsovVerts A (m + 2) := by
          have : j + 1 = m + 2 := by omega
          rwa [← this]
        exact eq_rystsovComp_of_mem hM' hpM
      have hs_in : s ∈ rystsovComp A (m + 1) p := hMp ▸ hsM
      rw [mem_rystsovComp_succ_iff] at hs_in
      -- Every vertex in `rystsovVerts A j` is either contained in `P` or contained in `Pᶜ`.
      let W : Set (Set Q) := {V : Set Q | V ⊆ P}
      have hV_s_not : rystsovComp A m s ∉ W := by
        intro hsub
        exact hsPc (hsub (mem_rystsovComp_self A m s))
      have hV_p_in : rystsovComp A m p ∈ W := by
        intro x hx
        by_contra hxPc
        apply hno_mixed_prev (rystsovComp A m p) (by rw [hm]; exact rystsovComp_mem_verts A m p)
        exact ⟨⟨p, mem_rystsovComp_self A m p, hpP⟩, ⟨x, hx, hxPc⟩⟩
      obtain ⟨U, V, hUV, _, _, _, _, hU_not, hV_in⟩ :=
        exists_adj_crossing_of_mutually_reachable hs_in.2 hs_in.1 hV_s_not hV_p_in
      have hU_mem : U ∈ rystsovVerts A j := by rw [hm]; exact rystsovAdj_mem_left hUV
      have hU_black : U ⊆ Pᶜ := by
        intro x hx hxP
        have hU_not_sub : ¬ U ⊆ P := hU_not
        rw [Set.not_subset] at hU_not_sub
        obtain ⟨y, hyU, hyPc⟩ := hU_not_sub
        exact hno_mixed_prev U hU_mem ⟨⟨x, hx, hxP⟩, ⟨y, hyU, hyPc⟩⟩
      have hUV' : rystsovAdj A j U V := by rwa [hm]
      obtain ⟨w, _, hw_le, hex_w, ⟨d, hd_dupl, hd_V⟩⟩ := exists_word_of_rystsovAdj A j U V hUV'
      have hd_P : d ∈ P := hV_in hd_V
      have hex_Pc : exclSet A w ⊆ Pᶜ := hex_w.trans hU_black
      let P' : Set Q := wordAct A w ⁻¹' P
      have hP'_act : setAct A P' w = P := by
        ext z
        rw [mem_setAct_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hzP
          have hz_not_ex : z ∉ exclSet A w := fun hzex ↦ hex_Pc hzex hzP
          rw [exclSet_eq_compl_range, Set.mem_compl_iff, not_not] at hz_not_ex
          obtain ⟨x, rfl⟩ := hz_not_ex
          exact ⟨x, hzP, rfl⟩
      have hP'_ne : P'.Nonempty := by
        obtain ⟨x, hx⟩ := hPne
        rw [← hP'_act, mem_setAct_iff] at hx
        obtain ⟨y, hy, _⟩ := hx
        exact ⟨y, hy⟩
      -- Show `P.ncard < P'.ncard` because `d ∈ P` has at least two preimages in `P'`.
      have hcard_lt : P.ncard < P'.ncard := by
        obtain ⟨p₁, p₂, hpne, hp1, hp2⟩ := (mem_duplSet_iff A w d).mp hd_dupl
        have hp1_in : p₁ ∈ P' := by simp [P', hp1, hd_P]
        have hp2_in : p₂ ∈ P' := by simp [P', hp2, hd_P]
        have hP'_sub : wordAct A w '' (P' \ {p₁}) = P := by
          ext z
          simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨x, ⟨hx, _⟩, rfl⟩; exact hx
          · intro hzP
            by_cases hzd : z = d
            · exact ⟨p₂, ⟨hp2_in, hpne.symm⟩, hp2.trans hzd.symm⟩
            · have hz_in : z ∈ setAct A P' w := hP'_act ▸ hzP
              rw [mem_setAct_iff] at hz_in
              obtain ⟨x, hxP', hxw⟩ := hz_in
              refine ⟨x, ⟨hxP', fun hxp1 ↦ hzd ?_⟩, hxw⟩
              rw [← hxw, hxp1, hp1]
        have h1 : P.ncard ≤ (P' \ {p₁}).ncard := by
          rw [← hP'_sub]
          exact Set.ncard_image_le (Set.toFinite _)
        have h2 : (P' \ {p₁}).ncard + 1 = P'.ncard := by
          rw [Set.ncard_sdiff_singleton_of_mem hp1_in]
          have hpos : 0 < P'.ncard := (Set.ncard_pos (Set.toFinite P')).mpr hP'_ne
          omega
        omega
      have hP'_le : P'.ncard ≤ Nat.card Q := Set.ncard_le_card P'
      have hlt_n : Nat.card Q - P'.ncard < n := by omega
      obtain ⟨ws, hws_def, hws_act⟩ := ih (Nat.card Q - P'.ncard) hlt_n P' hP'_ne rfl
      refine ⟨ws ++ [w], ?_, ?_⟩
      · intro u hu
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact hws_def u hu
        · exact hw_le.trans hj_le
      · rw [List.flatten_append, List.flatten_singleton, setAct_append, hws_act, hP'_act]

/-- **Theorem 2** (`\label{bondar2018}`, `main.tex:390-393`): if `Γ(A) = Γ_k(A)` is strongly
connected, then `A` is completely reachable, and every non-empty subset `P ⊆ Q` is reached by a
product of words of defect at most `k`. -/
theorem isCompletelyReachable_of_rystsovGraph_stronglyConnected [Finite Q] (A : Cslib.FLTS Q α)
    (hsc : IsStronglyConnectedLevel A (rystsovStopIndex A)) :
    IsCompletelyReachable A ∧
      ∀ P : Set Q, P.Nonempty →
        ∃ ws : List (List α), (∀ w ∈ ws, defect A w ≤ rystsovStopIndex A) ∧
          setAct A Set.univ ws.flatten = P := by
  have hprod := exists_product_defect_le_of_isStronglyConnectedLevel A
    (one_le_rystsovStopIndex A) hsc
  refine ⟨(isCompletelyReachable_iff A).mpr fun P hP ↦ ?_, hprod⟩
  obtain ⟨ws, _, hact⟩ := hprod P hP
  exact (isReachable_iff A P).mpr ⟨ws.flatten, hact⟩

end RystsovConstruction

end Papers.arxiv_2409_19172
