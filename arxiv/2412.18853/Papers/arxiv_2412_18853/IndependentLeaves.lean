module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Mei Lu, "Generalized Tur\'an
   problems for a matching and long cycles", arXiv:2412.18853, https://arxiv.org/abs/2412.18853.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2412_18853.Defs
public import Papers.arxiv_2412_18853.TutteBerge

import PaperLib.Combinatorics.ExtremalGraphTheory.ExtremalSplitGraph
import PaperLib.Combinatorics.ExtremalGraphTheory.ExtremalSplitConnectivity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent Leaves, Main Clique `S₀`, and Connectedness of Extremal Graphs

Formalizes Section 2 structural results for Xiamiao Zhao and Mei Lu, *Generalized Turán problems
for a matching and long cycles* (`arXiv:2412.18853`):
- `JSet`, `ISet`, and Lemma 2.5 (`card_X_add_sum_JSet_le`, `card_ISet_ge`),
- Lemma 2.6 (`exists_main_clique_and_leaves`, `exists_main_clique_and_leaves_ge`), and
- Connectedness of every sufficiently large extremal graph (`connected_of_isExtremalGraph`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_18853

open SimpleGraph Finset

/-! ### Section 1: Lemma 2.5 (`lem: almost all vertices independent`) -/

/-- The family `J_X(G)` of connected components of `G - X` having at least `2` vertices. -/
noncomputable def JSet {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    Finset (G.induce (X : Set V)ᶜ).ConnectedComponent :=
  let _ : Fintype (G.induce (X : Set V)ᶜ).ConnectedComponent := Fintype.ofFinite _
  let _ : DecidablePred (fun C : (G.induce (X : Set V)ᶜ).ConnectedComponent ↦
      2 ≤ Nat.card C.supp) := Classical.decPred _
  Finset.univ.filter fun C ↦ 2 ≤ Nat.card C.supp

/-- Definitional expansion of `JSet`. -/
theorem JSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V)
    [Fintype (G.induce (X : Set V)ᶜ).ConnectedComponent]
    [DecidablePred (fun C : (G.induce (X : Set V)ᶜ).ConnectedComponent ↦ 2 ≤ Nat.card C.supp)] :
    JSet G X = Finset.univ.filter fun C ↦ 2 ≤ Nat.card C.supp := by ext C; simp [JSet]

/-- Membership characterization for `JSet`. -/
@[simp] theorem mem_JSet_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {X : Finset V}
    {C : (G.induce (X : Set V)ᶜ).ConnectedComponent} :
    C ∈ JSet G X ↔ 2 ≤ Nat.card C.supp := by simp [JSet]

/-- The set `I_X(G)` of vertices outside `X` that are isolated in `G - X`, i.e., all of whose
neighbors lie in `X`. -/
def ISet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ v ∉ X ∧ ∀ w, G.Adj v w → w ∈ X

/-- Definitional expansion of `ISet`. -/
theorem ISet_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) :
    ISet G X = Finset.univ.filter fun v ↦ v ∉ X ∧ ∀ w, G.Adj v w → w ∈ X := by ext v; simp [ISet]

/-- Membership characterization for `ISet`. -/
@[simp] theorem mem_ISet_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} {v : V} :
    v ∈ ISet G X ↔ v ∉ X ∧ ∀ w, G.Adj v w → w ∈ X := by simp [ISet_def]

/-- `X` and `ISet G X` are disjoint. -/
theorem disjoint_ISet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) : Disjoint X (ISet G X) :=
  Finset.disjoint_left.mpr fun _ hvX hvI ↦ (mem_ISet_iff.mp hvI).1 hvX

/-- `ISet G X` is an independent set of `G`. -/
theorem isIndepSet_ISet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) : G.IsIndepSet (ISet G X : Set V) :=
  fun _ hu _ hv _ huv ↦ (mem_ISet_iff.mp hv).1 ((mem_ISet_iff.mp hu).2 _ huv)

/-- Every neighbor of a vertex in `ISet G X` belongs to `X`. -/
theorem adj_mem_of_mem_ISet {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} {v w : V} (hv : v ∈ ISet G X) (hvw : G.Adj v w) :
    w ∈ X := (mem_ISet_iff.mp hv).2 w hvw

/-- **Lemma 2.5 (component form)**: if `tutteBergeSum G X ≤ s`, then
`|X| + ∑ C ∈ JSet G X, |V(C)| ≤ 3 * s`. -/
theorem card_X_add_sum_JSet_le {V : Type*} [Fintype V] (G : SimpleGraph V) {X : Finset V} {s : ℕ}
    (hX : tutteBergeSum G X ≤ s) :
    X.card + ∑ C ∈ JSet G X, Nat.card C.supp ≤ 3 * s := by
  classical
  let H := G.induce (X : Set V)ᶜ
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  rw [tutteBergeSum_def] at hX
  have h1 : ∑ C ∈ JSet G X, Nat.card C.supp ≤ ∑ C ∈ JSet G X, 3 * (Nat.card C.supp / 2) :=
    Finset.sum_le_sum fun C hC ↦ by have := mem_JSet_iff.mp hC; omega
  have h2 : ∑ C ∈ JSet G X, Nat.card C.supp / 2 ≤
      ∑ C : H.ConnectedComponent, Nat.card C.supp / 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  rw [← Finset.mul_sum] at h1
  change X.card + ∑ C : H.ConnectedComponent, Nat.card C.supp / 2 ≤ s at hX; omega

/-- The non-isolated vertices outside `X` have the same cardinality as
`∑ C ∈ JSet G X, |V(C)|`. -/
theorem card_nonIsolated_eq_sum_JSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (Finset.univ \ (X ∪ ISet G X)).card = ∑ C ∈ JSet G X, Nat.card C.supp := by
  classical
  let H := G.induce (X : Set V)ᶜ
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let compFin (C : H.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v ↦ ∃ hv : v ∈ (X : Set V)ᶜ, H.connectedComponentMk ⟨v, hv⟩ = C
  have hcard_comp : ∀ C : H.ConnectedComponent, (compFin C).card = Nat.card C.supp := fun C ↦ by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_bij
      (fun v hv ↦
        ⟨⟨v, (Finset.mem_filter.mp hv).2.choose⟩, (Finset.mem_filter.mp hv).2.choose_spec⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ congrArg (fun x : C.supp ↦ x.1.1) heq)
      (fun ⟨⟨v, hv⟩, hC⟩ _ ↦ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hC⟩, rfl⟩)
  have hpart : Finset.univ \ (X ∪ ISet G X) = (JSet G X).biUnion compFin := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, mem_ISet_iff,
      Finset.mem_biUnion, mem_JSet_iff, compFin, Finset.mem_filter]
    constructor
    · intro h
      have hvX : v ∉ X := fun hx ↦ h (Or.inl hx)
      have hnotI : ¬ (v ∉ X ∧ ∀ w, G.Adj v w → w ∈ X) := fun hI ↦ h (Or.inr hI)
      push Not at hnotI; obtain ⟨w, hvw, hwX⟩ := hnotI hvX
      have hv' : v ∈ (X : Set V)ᶜ := by simpa using hvX
      have hw' : w ∈ (X : Set V)ᶜ := by simpa using hwX
      refine ⟨H.connectedComponentMk ⟨v, hv'⟩, ?_, hv', rfl⟩
      rw [← hcard_comp]; have hvwH : H.Adj ⟨v, hv'⟩ ⟨w, hw'⟩ := hvw
      exact Finset.one_lt_card.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv', rfl⟩,
        w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw',
          SimpleGraph.ConnectedComponent.eq.mpr hvwH.reachable.symm⟩, hvw.ne⟩
    · rintro ⟨C, hC2, hv', rfl⟩
      rw [← hcard_comp] at hC2
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hC2
      obtain ⟨w, hwC, hwv⟩ : ∃ w ∈ compFin (H.connectedComponentMk ⟨v, hv'⟩), w ≠ v :=
        if hav : a = v then ⟨b, hb, fun h ↦ hab (hav.trans h.symm)⟩ else ⟨a, ha, hav⟩
      obtain ⟨_, hreach⟩ := (Finset.mem_filter.mp hwC).2
      obtain ⟨p⟩ := (SimpleGraph.ConnectedComponent.eq.mp hreach).symm
      cases p with
      | nil => exact (hwv rfl).elim
      | @cons _ y _ hvy _ =>
        rintro (h1 | ⟨_, hall⟩)
        · exact hv' h1
        · exact y.2 (hall y.1 hvy)
  rw [hpart, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun C _ ↦ hcard_comp C
  · intro C₁ _ C₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((Finset.mem_filter.mp hv₁).2.choose_spec.symm.trans
      (Finset.mem_filter.mp hv₂).2.choose_spec)

/-- **Lemma 2.5 (set form)**: if `tutteBergeSum G X ≤ s`, then
`|X| + |V \ (X ∪ ISet G X)| ≤ 3 * s`. -/
theorem card_X_add_nonIsolated_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X : Finset V} {s : ℕ}
    (hX : tutteBergeSum G X ≤ s) :
    X.card + (Finset.univ \ (X ∪ ISet G X)).card ≤ 3 * s := by
  rw [card_nonIsolated_eq_sum_JSet]; exact card_X_add_sum_JSet_le G hX

/-- **Lemma 2.5 (independent-set lower bound)**: if `tutteBergeSum G X ≤ s`, then
`Fintype.card V - 3 * s ≤ (ISet G X).card`. -/
theorem card_ISet_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X : Finset V} {s : ℕ}
    (hX : tutteBergeSum G X ≤ s) :
    Fintype.card V - 3 * s ≤ (ISet G X).card := by
  have hle := card_X_add_nonIsolated_le G hX
  have hcard : (X ∪ ISet G X).card + (Finset.univ \ (X ∪ ISet G X)).card = Fintype.card V := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  rw [Finset.card_union_of_disjoint (disjoint_ISet G X)] at hcard; omega

/-! ### Section 2: Walk, Path, Cycle, and Matching Helpers -/

private lemma isPath_concat {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} (hp : p.IsPath) (h : G.Adj v w) (hw : w ∉ p.support) :
    (p.concat h).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.nodup_append]
  exact ⟨hp.support_nodup, List.nodup_singleton w, fun x hx y hy hxy ↦
    hw ((hxy.trans (List.mem_singleton.mp hy)) ▸ hx)⟩

private lemma isCycle_cons_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk v u} (hp : p.IsPath) (h : G.Adj u v) (he : s(u, v) ∉ p.edges) :
    (SimpleGraph.Walk.cons h p).IsCycle :=
  ⟨⟨⟨by rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]; exact ⟨he, hp.isTrail.edges_nodup⟩⟩,
    fun hnil ↦ by cases hnil⟩, by simpa [SimpleGraph.Walk.support_cons] using hp.support_nodup⟩

private lemma isPath_length_le_two_mul_matchingNumber_add_one {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.length ≤ 2 * G.matchingNumber + 1 := by
  set m := p.length / 2
  have hget_inj : ∀ {a b : ℕ}, a ≤ p.length → b ≤ p.length →
      p.getVert a = p.getVert b → a = b := fun {a b} ha hb heq ↦ by
    have ha' : a < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    have hb' : b < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    rw [SimpleGraph.Walk.getVert_eq_support_getElem p ha,
      SimpleGraph.Walk.getVert_eq_support_getElem p hb] at heq
    exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq
  have hm_le : m ≤ G.matchingNumber := by
    rw [SimpleGraph.le_matchingNumber_iff, SimpleGraph.cliqueUnion_two_isContained_iff]
    refine ⟨fun i : Fin m ↦ p.getVert (2 * i.1), fun i : Fin m ↦ p.getVert (2 * i.1 + 1),
      fun _ _ h ↦ Fin.ext (by have := hget_inj (by omega) (by omega) h; omega),
      fun _ _ h ↦ Fin.ext (by have := hget_inj (by omega) (by omega) h; omega),
      fun _ _ h ↦ by have := hget_inj (by omega) (by omega) h; omega,
      fun i ↦ p.adj_getVert_succ (by omega)⟩
  omega

private def altWalk {V : Type*} {G : SimpleGraph V} {m : ℕ} (f g : Fin m → V)
    (hadj : ∀ i j, G.Adj (f i) (g j)) :
    ∀ (k : ℕ) (hk : k < m), G.Walk (f ⟨0, by omega⟩) (g ⟨k, hk⟩)
  | 0, hk => .cons (hadj ⟨0, hk⟩ ⟨0, hk⟩) .nil
  | k + 1, hk =>
      ((altWalk f g hadj k (by omega)).concat (hadj ⟨k + 1, hk⟩ ⟨k, by omega⟩).symm).concat
        (hadj ⟨k + 1, hk⟩ ⟨k + 1, hk⟩)

private lemma altWalk_length {V : Type*} {G : SimpleGraph V} {m : ℕ} (f g : Fin m → V)
    (hadj : ∀ i j, G.Adj (f i) (g j)) :
    ∀ (k : ℕ) (hk : k < m), (altWalk f g hadj k hk).length = 2 * k + 1
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [altWalk, SimpleGraph.Walk.length_concat, altWalk_length f g hadj k (by omega)]; omega

private lemma altWalk_support_le {V : Type*} {G : SimpleGraph V} {m : ℕ} (f g : Fin m → V)
    (hadj : ∀ i j, G.Adj (f i) (g j)) :
    ∀ (k : ℕ) (hk : k < m) {z : V}, z ∈ (altWalk f g hadj k hk).support →
      (∃ i : Fin m, i.1 ≤ k ∧ z = f i) ∨ (∃ j : Fin m, j.1 ≤ k ∧ z = g j)
  | 0, hk, z, hz => by
    simp only [altWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Or.inl ⟨⟨0, hk⟩, le_rfl, rfl⟩
    · exact Or.inr ⟨⟨0, hk⟩, le_rfl, rfl⟩
  | k + 1, hk, z, hz => by
    simp only [altWalk, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with (hz' | rfl) | rfl
    · rcases altWalk_support_le f g hadj k (by omega) hz' with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · exact Or.inl ⟨i, by omega, rfl⟩
      · exact Or.inr ⟨j, by omega, rfl⟩
    · exact Or.inl ⟨⟨k + 1, hk⟩, le_rfl, rfl⟩
    · exact Or.inr ⟨⟨k + 1, hk⟩, le_rfl, rfl⟩

private lemma altWalk_isPath {V : Type*} {G : SimpleGraph V} {m : ℕ} (f g : Fin m → V)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ i j, f i ≠ g j) (hadj : ∀ i j, G.Adj (f i) (g j)) :
    ∀ (k : ℕ) (hk : k < m), (altWalk f g hadj k hk).IsPath
  | 0, hk => SimpleGraph.Walk.IsPath.cons .nil (by simp [hfg])
  | k + 1, hk => by
    have hf_not : f ⟨k + 1, hk⟩ ∉ (altWalk f g hadj k (by omega)).support := fun hmem ↦ by
      rcases altWalk_support_le f g hadj k (by omega) hmem with ⟨i, hi, heq⟩ | ⟨j, _, heq⟩
      · have := congrArg Fin.val (hf heq); dsimp at this; omega
      · exact hfg ⟨k + 1, hk⟩ j heq
    have hstep := isPath_concat (altWalk_isPath f g hf hg hfg hadj k (by omega))
      (hadj ⟨k + 1, hk⟩ ⟨k, by omega⟩).symm hf_not
    refine isPath_concat hstep (hadj ⟨k + 1, hk⟩ ⟨k + 1, hk⟩) ?_
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]; push Not
    refine ⟨fun hmem ↦ ?_, fun h ↦ hfg ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ h.symm⟩
    rcases altWalk_support_le f g hadj k (by omega) hmem with ⟨i, _, heq⟩ | ⟨j, hj, heq⟩
    · exact hfg i ⟨k + 1, hk⟩ heq.symm
    · have := congrArg Fin.val (hg heq); dsimp at this; omega

private lemma exists_cycle_of_complete_bipartite {V : Type*} {G : SimpleGraph V}
    {m : ℕ} (hm : 2 ≤ m) (f g : Fin m → V)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ i j, f i ≠ g j) (hadj : ∀ i j, G.Adj (f i) (g j)) :
    ∃ c : G.Walk (f ⟨0, by omega⟩) (f ⟨0, by omega⟩), c.IsCycle ∧ c.length = 2 * m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  let p := altWalk f g hadj (k + 1) (by omega)
  have hplen : p.length = 2 * (k + 1) + 1 := altWalk_length f g hadj (k + 1) (by omega)
  have he_not : s(f ⟨0, by omega⟩, g ⟨k + 1, by omega⟩) ∉ p.reverse.edges := by
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]; intro hmem
    simp only [p, altWalk, SimpleGraph.Walk.edges_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (h1 | h2) | h3
    · rcases altWalk_support_le f g hadj k (by omega)
          (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ h1) with ⟨i, _, heq⟩ | ⟨j, hj, heq⟩
      · exact hfg i ⟨k + 1, by omega⟩ heq.symm
      · have := congrArg Fin.val (hg heq); dsimp at this; omega
    · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact hfg ⟨0, by omega⟩ ⟨k, by omega⟩ h
      · have := congrArg Fin.val (hf h); dsimp at this; omega
    · rw [Sym2.eq_iff] at h3; rcases h3 with ⟨h, _⟩ | ⟨h, _⟩
      · have := congrArg Fin.val (hf h); dsimp at this; omega
      · exact hfg ⟨0, by omega⟩ ⟨k + 1, by omega⟩ h
  refine ⟨.cons (hadj ⟨0, by omega⟩ ⟨k + 1, by omega⟩) p.reverse,
    isCycle_cons_of_isPath (altWalk_isPath f g hf hg hfg hadj (k + 1) (by omega)).reverse
      (hadj ⟨0, by omega⟩ ⟨k + 1, by omega⟩) he_not, ?_⟩
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse, hplen]; omega

private lemma exists_path_avoiding_edge_of_isCycle {V : Type*} {G : SimpleGraph V}
    {w u v : V} {c : G.Walk w w} (hc : c.IsCycle) (huv : s(u, v) ∈ c.edges) (hne : u ≠ v) :
    ∃ p : G.Walk v u, p.IsPath ∧ p.length + 1 = c.length ∧ s(u, v) ∉ p.edges := by
  classical
  have hu_in : u ∈ c.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges c huv
  let c₁ : G.Walk u u := c.rotate u hu_in
  have hc₁ : c₁.IsCycle := hc.rotate hu_in
  have hc₁_len : c₁.length = c.length := SimpleGraph.Walk.length_rotate c u hu_in
  have huv1 : s(u, v) ∈ c₁.edges := (SimpleGraph.Walk.rotate_edges c u hu_in).mem_iff.mpr huv
  cases hc1_eq : c₁ with
  | nil => exact (hc₁.ne_nil hc1_eq).elim
  | @cons _ z _ hadj q =>
    have hq_path : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]; have hnd := hc₁.support_nodup; rwa [hc1_eq] at hnd
    by_cases hzv : z = v
    · subst z
      have hnd_e := hc₁.edges_nodup; rw [hc1_eq, SimpleGraph.Walk.edges_cons,
        List.nodup_cons] at hnd_e
      have hlen := congrArg SimpleGraph.Walk.length hc1_eq
      simp only [SimpleGraph.Walk.length_cons, hc₁_len] at hlen
      exact ⟨q, hq_path, by omega, hnd_e.1⟩
    · have huv_qr : s(u, v) ∈ q.reverse.edges := by
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
        rw [hc1_eq, SimpleGraph.Walk.edges_cons, List.mem_cons] at huv1
        refine huv1.resolve_left fun heq ↦ ?_
        rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨_, h⟩
        · exact hzv h.symm
        · exact hne h.symm
      cases hqr_eq : q.reverse with
      | nil => simp [hqr_eq] at huv_qr
      | @cons _ y _ hadj' r =>
        have hyv : y = v := by
          rw [hqr_eq, SimpleGraph.Walk.edges_cons, List.mem_cons] at huv_qr
          rcases huv_qr with heq | hmem_r
          · rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨_, h⟩
            · exact h.symm
            · exact (hne h.symm).elim
          · have hnd := hq_path.reverse.support_nodup
            rw [hqr_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact (hnd.1 (SimpleGraph.Walk.fst_mem_support_of_mem_edges r hmem_r)).elim
        subst y
        let p : G.Walk v u := r.concat hadj.symm
        have hcr_eq : c₁.reverse = .cons hadj' p := by
          rw [hc1_eq, SimpleGraph.Walk.reverse_cons, hqr_eq]; rfl
        have hc₁r := hc₁.reverse
        have hnd_e := hc₁r.edges_nodup
        rw [hcr_eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd_e
        have hlen := congrArg SimpleGraph.Walk.length hcr_eq
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons, hc₁_len] at hlen
        exact ⟨p, by rw [SimpleGraph.Walk.isPath_def]; have h :=
          hc₁r.support_nodup; rwa [hcr_eq] at h,
          by omega, hnd_e.1⟩

private lemma cycle_split_at_vertex {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ (u₁ u₂ : V) (_ : G.Adj u u₁) (_ : G.Adj u u₂) (q : G.Walk u₁ u₂),
      q.IsPath ∧ u₁ ≠ u₂ ∧ u ∉ q.support ∧ q.length + 2 = c.length ∧
      ∀ z, z ∈ c.support ↔ z = u ∨ z ∈ q.support := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ u₁ _ h1 q1 =>
    cases hq1r : q1.reverse with
    | nil =>
      have hlen1 := hc.three_le_length
      have hq1len : q1.length = 0 := by
        simpa [SimpleGraph.Walk.length_reverse] using congrArg SimpleGraph.Walk.length hq1r
      simp only [SimpleGraph.Walk.length_cons, hq1len] at hlen1; omega
    | @cons _ u₂ _ h2 q2r =>
      let q : G.Walk u₁ u₂ := q2r.reverse
      have hq1_eq : q1 = q.concat h2.symm := by
        have := congrArg SimpleGraph.Walk.reverse hq1r
        rw [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons] at this
        simpa [q, SimpleGraph.Walk.concat_eq_append] using this
      have htail : (q.support ++ [u]).Nodup := by
        have hnd := hc.support_nodup
        rwa [SimpleGraph.Walk.support_cons, List.tail_cons, hq1_eq,
          SimpleGraph.Walk.support_concat] at hnd
      have hq_path : q.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]; exact (List.nodup_append.mp htail).1
      have hlen : q.length + 2 = (SimpleGraph.Walk.cons h1 q1).length := by
        rw [SimpleGraph.Walk.length_cons, hq1_eq, SimpleGraph.Walk.length_concat]
      have hu12 : u₁ ≠ u₂ := fun heq ↦ by
        subst heq
        have hq0 : q.length = 0 := by
          cases hq_eq : q with
          | nil => rfl
          | cons _ q' =>
            have hnd := hq_path.support_nodup
            rw [hq_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact (hnd.1 (SimpleGraph.Walk.end_mem_support q')).elim
        have := hc.three_le_length; omega
      refine ⟨u₁, u₂, h1, h2, q, hq_path, hu12,
        fun hu ↦ (List.nodup_append.mp htail).2.2 u hu u (by simp) rfl, hlen, fun z ↦ ?_⟩
      rw [SimpleGraph.Walk.support_cons, hq1_eq, SimpleGraph.Walk.support_concat]; simp [or_comm]

private lemma liftWalk_of_adj_sub {V : Type*} {G₁ G₂ : SimpleGraph V} {P : V → Prop}
    (hsub : ∀ x y, P x → P y → G₁.Adj x y → G₂.Adj x y) :
    ∀ {u v : V} (q : G₁.Walk u v), (∀ z ∈ q.support, P z) →
      ∃ q' : G₂.Walk u v, q'.length = q.length ∧ q'.support = q.support ∧ q'.edges = q.edges
  | _, _, .nil, _ => ⟨.nil, rfl, rfl, rfl⟩
  | u, _, .cons hadj q', hP => by
    obtain ⟨q'', hl, hs, he⟩ := liftWalk_of_adj_sub hsub q' (fun z hz ↦ hP z (by simp [hz]))
    exact ⟨.cons (hsub _ _ (hP u (by simp))
      (hP _ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q'))) hadj) q'',
      by simp [hl], by simp [hs], by simp [he]⟩

private lemma exists_walk_induce {V : Type*} {G : SimpleGraph V} (S : Set V) :
    ∀ {u v : V} (q : G.Walk u v) (h : ∀ z ∈ q.support, z ∈ S),
      ∃ q' : (G.induce S).Walk ⟨u, h u (by simp)⟩ ⟨v, h v (by simp)⟩,
        q'.length = q.length ∧ q'.support.map Subtype.val = q.support ∧
        q'.edges.map (Sym2.map Subtype.val) = q.edges
  | _, _, .nil, _ => ⟨.nil, rfl, rfl, rfl⟩
  | u, _, .cons (v := w) hadj q', h => by
    obtain ⟨q'', hl, hs, he⟩ := exists_walk_induce S q' (fun z hz ↦ h z (by simp [hz]))
    exact ⟨.cons (show (G.induce S).Adj ⟨u, h u (by simp)⟩ ⟨w, h w (by simp)⟩ from hadj) q'',
      by simp [hl], by simp [hs], by simp [he]⟩

private lemma path_length_add_two_lt_of_leaves {V : Type*} [Finite V]
    {G : SimpleGraph V} {a s : ℕ} (hcyc : G.IsLongCycleFree a) (hmatch : G.matchingNumber ≤ s)
    {Y : Finset V} (hY : 2 * s + 3 ≤ Y.card) {u₁ u₂ : V} (hne : u₁ ≠ u₂)
    (hu₁ : ∀ y ∈ Y, G.Adj y u₁) (hu₂ : ∀ y ∈ Y, G.Adj y u₂)
    {p : G.Walk u₁ u₂} (hp : p.IsPath) :
    p.length + 2 < a := by
  classical
  have hlen_le := isPath_length_le_two_mul_matchingNumber_add_one hp
  have hsupp_card : p.support.toFinset.card ≤ 2 * s + 2 :=
    le_trans (List.toFinset_card_le _) (by rw [SimpleGraph.Walk.length_support]; omega)
  have hex_y : ∃ y₀ ∈ Y, y₀ ∉ p.support := by
    by_contra hall; push Not at hall
    have := Finset.card_le_card (show Y ⊆ p.support.toFinset from
      fun y hy ↦ List.mem_toFinset.mpr (hall y hy)); omega
  obtain ⟨y₀, hy₀Y, hy₀_not⟩ := hex_y
  have hy₀u₁ := hu₁ y₀ hy₀Y; have hu₂y₀ := (hu₂ y₀ hy₀Y).symm
  have he_not : s(u₂, y₀) ∉ (SimpleGraph.Walk.cons hy₀u₁ p).edges := by
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons]; push Not
    refine ⟨fun heq ↦ ?_, fun hmem ↦ hy₀_not (SimpleGraph.Walk.snd_mem_support_of_mem_edges p hmem)⟩
    rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hu₂y₀.ne h
    · exact hne h.symm
  simpa only [SimpleGraph.Walk.length_cons] using
    (SimpleGraph.isLongCycleFree_def G a).mp hcyc (.cons hu₂y₀ (.cons hy₀u₁ p))
      (isCycle_cons_of_isPath (SimpleGraph.Walk.IsPath.cons hp hy₀_not) hu₂y₀ he_not)

private lemma exists_mem_not_in_matching {V : Type*} {s : ℕ}
    {Y : Finset V} (hY : 2 * s + 3 ≤ Y.card) (f g : Fin (s + 1) → V) :
    ∃ y₀ ∈ Y, (∀ i, f i ≠ y₀) ∧ (∀ i, g i ≠ y₀) := by
  classical
  have hused : ((Finset.univ.image f) ∪ (Finset.univ.image g)).card ≤ 2 * s + 2 :=
    le_trans (Finset.card_union_le _ _)
      (le_trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le) (by simp; omega))
  have hex : ∃ y₀ ∈ Y, y₀ ∉ (Finset.univ.image f) ∪ (Finset.univ.image g) := by
    by_contra hall; push Not at hall
    have := Finset.card_le_card (show Y ⊆ (Finset.univ.image f) ∪ (Finset.univ.image g) from hall)
    omega
  obtain ⟨y₀, hy₀Y, hy₀_not⟩ := hex
  exact ⟨y₀, hy₀Y,
    fun i h ↦ hy₀_not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)),
    fun i h ↦ hy₀_not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩))⟩

/-! ### Section 3: Lemma 2.6 (`lem: the main block in G`) -/

private lemma card_common_nbrs_le_of_isLongCycleFree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : ℕ} (ha : 5 ≤ a) (hcyc : G.IsLongCycleFree a)
    {T U : Finset V} (hTcard : T.card = (a - 1) / 2 + 1) (hdisj : Disjoint T U)
    (hadj : ∀ y ∈ U, T ⊆ G.neighborFinset y) :
    U.card ≤ (a - 1) / 2 := by
  classical
  by_contra hgt; set m := (a - 1) / 2 + 1
  obtain ⟨U', hU'sub, hU'card⟩ := Finset.exists_subset_card_eq (show m ≤ U.card by omega)
  let eT : Fin m ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard, m])).symm
  let eU : Fin m ≃ U' := (Fintype.equivFinOfCardEq (by simp [hU'card])).symm
  obtain ⟨c, hc, hclen⟩ := exists_cycle_of_complete_bipartite (show 2 ≤ m by omega)
    (fun i ↦ (eT i).1) (fun j ↦ (eU j).1)
    (fun _ _ h ↦ eT.injective (Subtype.ext h)) (fun _ _ h ↦ eU.injective (Subtype.ext h))
    (fun i j h ↦ Finset.disjoint_left.mp hdisj (eT i).2 (h ▸ hU'sub (eU j).2))
    (fun i j ↦ ((SimpleGraph.mem_neighborFinset G _ _).mp
      (hadj _ (hU'sub (eU j).2) (eT i).2)).symm)
  have hlt := (SimpleGraph.isLongCycleFree_def G a).mp hcyc c hc; omega

private lemma isClique_of_two_extremal_leaves {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a s : ℕ}
    (hExt : IsExtremalGraph G 2 a s) {S₀ Y : Finset V} (hY : 2 * s + 3 ≤ Y.card)
    (hNbr : ∀ y ∈ Y, G.neighborFinset y = S₀) :
    G.IsClique (S₀ : Set V) := by
  classical
  have hGcmf := (isExtremalGraph_iff.mp hExt).1
  have hGcyc : G.IsLongCycleFree a := (isCycleMatchingFree_iff.mp hGcmf).1
  have hGmatch : G.matchingNumber ≤ s := (isCycleMatchingFree_iff.mp hGcmf).2
  intro u hu v hv huv; by_contra hnotadj
  let G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hG'adj : ∀ x y : V,
      G'.Adj x y ↔ G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := fun x y ↦ by
    simp only [G', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
      Sym2.eq_iff]
    refine ⟨fun h ↦ by rcases h with h | ⟨h | h, _⟩ <;> tauto, fun h ↦ ?_⟩
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩
  have hG'_gt : (G.cliqueFinset 2).card < (G'.cliqueFinset 2).card := by
    refine Finset.card_lt_card ⟨fun T hT ↦ ?_, fun hsub ↦ ?_⟩
    · rw [SimpleGraph.mem_cliqueFinset_iff] at hT ⊢; exact ⟨hT.1.mono le_sup_left, hT.2⟩
    · have huv_mem : ({u, v} : Finset V) ∈ G'.cliqueFinset 2 := by
        rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
        refine ⟨fun x hx y hy hxy ↦ ?_, Finset.card_pair huv⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst hx <;> subst hy
        · exact (hxy rfl).elim
        · exact (hG'adj _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact (hG'adj _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact (hxy rfl).elim
      exact hnotadj ((SimpleGraph.mem_cliqueFinset_iff.mp (hsub huv_mem)).1 (by simp) (by simp) huv)
  have hlift_no_uv : ∀ {a₁ a₂ : V} (q : G'.Walk a₁ a₂), s(u, v) ∉ q.edges →
      ∃ qG : G.Walk a₁ a₂, qG.length = q.length ∧ qG.support = q.support ∧
        qG.edges = q.edges := by
    intro a₁ a₂ q; induction q with
    | nil => intro _; exact ⟨.nil, rfl, rfl, rfl⟩
    | @cons x y z hxy q' ih =>
      intro hnot; rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hnot; push Not at hnot
      have hxyG : G.Adj x y := by
        rcases (hG'adj x y).mp hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact (hnot.1 rfl).elim
        · exact (hnot.1 Sym2.eq_swap).elim
      obtain ⟨qG', hl, hs, he⟩ := ih hnot.2
      exact ⟨.cons hxyG qG', by simp [hl], by simp [hs], by simp [he]⟩
  have hG'_cyc : G'.IsLongCycleFree a := by
    rw [SimpleGraph.isLongCycleFree_def]; intro w c hc
    by_cases huv_in : s(u, v) ∈ c.edges
    · obtain ⟨p, hp, hplen, hp_not⟩ := exists_path_avoiding_edge_of_isCycle hc huv_in huv
      obtain ⟨pG, hpG_len, hpG_supp, _⟩ := hlift_no_uv p hp_not
      have hlt := path_length_add_two_lt_of_leaves hGcyc hGmatch (Y := Y) hY huv.symm
        (fun y hy ↦ (SimpleGraph.mem_neighborFinset G y v).mp (by rw [hNbr y hy]; exact hv))
        (fun y hy ↦ (SimpleGraph.mem_neighborFinset G y u).mp (by rw [hNbr y hy]; exact hu))
        (by rw [SimpleGraph.Walk.isPath_def, hpG_supp]; exact hp.support_nodup)
      omega
    · obtain ⟨cG, hlenG, hsuppG, hedgesG⟩ := hlift_no_uv c huv_in
      have hcG : cG.IsCycle :=
        ⟨⟨⟨hedgesG ▸ hc.edges_nodup⟩, fun hnil ↦ by
            have := hc.three_le_length; rw [hnil] at hlenG; simp at hlenG; omega⟩,
          by rw [hsuppG]; exact hc.support_nodup⟩
      have hlt := (SimpleGraph.isLongCycleFree_def G a).mp hGcyc cG hcG; omega
  have hG'_match : G'.matchingNumber ≤ s := by
    by_contra hgt; push Not at hgt
    obtain ⟨f, g, hf, hg, hfg, hadj⟩ := SimpleGraph.cliqueUnion_two_isContained_iff.mp
      (SimpleGraph.le_matchingNumber_iff.mp (show s + 1 ≤ G'.matchingNumber by omega))
    obtain ⟨y₀, hy₀Y, hy₀_f, hy₀_g⟩ := exists_mem_not_in_matching (Y := Y) hY f g
    have huy₀ : G.Adj u y₀ :=
      ((SimpleGraph.mem_neighborFinset G y₀ u).mp (by rw [hNbr y₀ hy₀Y]; exact hu)).symm
    have hvy₀ : G.Adj v y₀ :=
      ((SimpleGraph.mem_neighborFinset G y₀ v).mp (by rw [hNbr y₀ hy₀Y]; exact hv)).symm
    let g' : Fin (s + 1) → V := fun i ↦
      if (f i = u ∧ g i = v) ∨ (f i = v ∧ g i = u) then y₀ else g i
    have hge_G : s + 1 ≤ G.matchingNumber := by
      rw [SimpleGraph.le_matchingNumber_iff, SimpleGraph.cliqueUnion_two_isContained_iff]
      refine ⟨f, g', hf, ?_, ?_, ?_⟩
      · intro i j heq; dsimp only [g'] at heq; split_ifs at heq with hi hj hj
        · rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj with ⟨k1, k2⟩ | ⟨k1, k2⟩
          · exact hf (h1.trans k1.symm)
          · exact (hfg i j (h1.trans k2.symm)).elim
          · exact (hfg j i (k1.trans h2.symm)).elim
          · exact hf (h1.trans k1.symm)
        · exact (hy₀_g j heq.symm).elim
        · exact (hy₀_g i heq).elim
        · exact hg heq
      · intro i j heq; dsimp only [g'] at heq; split_ifs at heq with hj
        · exact hy₀_f i heq
        · exact hfg i j heq
      · intro i; dsimp only [g']; split_ifs with hi
        · rcases hi with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1.symm ▸ huy₀
          · exact h1.symm ▸ hvy₀
        · rcases (hG'adj (f i) (g i)).mp (hadj i) with h | h | h
          · exact h
          · exact (hi (Or.inl h)).elim
          · exact (hi (Or.inr h)).elim
    omega
  have hle := card_cliqueFinset_le_genTuranNum (r := 2) G'
    (isCycleMatchingFree_iff.mpr ⟨hG'_cyc, hG'_match⟩)
  rw [← (isExtremalGraph_iff.mp hExt).2] at hle; omega

/-- **Lemma 2.6 (explicit linear bound)**: for `5 ≤ a`, `2 ≤ r ≤ (a - 1) / 2 + 1`, and
`(a + 1) / 2 ≤ s`, there exists `N` such that every `{C_{≥ a}, M_{s+1}}`-extremal graph on
`n ≥ N` vertices with Tutte–Berge separator `X` (`tutteBergeSum G X ≤ s`) contains an
`a₀`-clique `S₀ ⊆ X` (`a₀ = (a - 1) / 2`) and a subset `Y ⊆ ISet G X` of size at least
`n / (2 * (s.choose a₀ + 1))` whose vertices all have exact neighborhood `S₀`. -/
theorem exists_main_clique_and_leaves {a r s : ℕ}
    (ha : 5 ≤ a) (hr2 : 2 ≤ r) (hr : r ≤ (a - 1) / 2 + 1) (hs : (a + 1) / 2 ≤ s) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V),
      N ≤ Fintype.card V → IsExtremalGraph G r a s → tutteBergeSum G X ≤ s →
      ∃ S₀ Y : Finset V,
        S₀ ⊆ X ∧ Y ⊆ ISet G X ∧
        S₀.card = (a - 1) / 2 ∧
        Fintype.card V / (2 * (s.choose ((a - 1) / 2) + 1)) ≤ Y.card ∧
        G.IsClique (S₀ : Set V) ∧
        ∀ y ∈ Y, G.neighborFinset y = S₀ := by
  set a₀ := (a - 1) / 2
  set C := a₀.choose (r - 1)
  set K_big := s.choose (a₀ + 1) * a₀
  set K_const := (3 * s).choose r + K_big * s.choose (r - 1)
  set K_bad := a * C + K_const
  set K_tot := 3 * s + K_big + K_bad
  set D := 2 * (s.choose a₀ + 1)
  refine ⟨max a (max (2 * K_tot + 1) (D * (2 * s + a + 4))), fun {V} _ _ G _ X hn hExt hX ↦ ?_⟩
  set n := Fintype.card V
  have hC_pos : 1 ≤ C := Nat.choose_pos (by omega)
  have hGcyc : G.IsLongCycleFree a := (isCycleMatchingFree_iff.mp (isExtremalGraph_iff.mp hExt).1).1
  have hXcard : X.card ≤ s := by
    classical
    let H := G.induce (X : Set V)ᶜ
    have : Fintype H.ConnectedComponent := Fintype.ofFinite _
    rw [tutteBergeSum_def] at hX; omega
  have hNr_ge : (n - a) * C ≤ (G.cliqueFinset r).card := by
    have hcmf : IsCycleMatchingFree (extremalSplitGraph n a a₀) a s := by
      rw [isCycleMatchingFree_iff]
      refine ⟨SimpleGraph.isLongCycleFree_extremalSplitGraph (by omega) (by omega), ?_⟩
      rw [SimpleGraph.matchingNumber_extremalSplitGraph (by omega) (by omega)]; omega
    have hle := card_cliqueFinset_le_genTuranNum (r := r) (extremalSplitGraph n a a₀) hcmf
    rw [Fintype.card_fin, ← (isExtremalGraph_iff.mp hExt).2,
      SimpleGraph.card_cliqueFinset_extremalSplitGraph (by omega) (by omega) (by omega),
      SimpleGraph.extremalCliqueCount_def] at hle
    have hmul : (n - a) * C ≤ (n - (a - a₀)) * C := Nat.mul_le_mul_right C (by omega)
    dsimp only [C] at hmul ⊢; omega
  set I := ISet G X
  have hI_ge : n - 3 * s ≤ I.card := card_ISet_ge G hX
  have hnonI_le : (Finset.univ \ I).card ≤ 3 * s :=
    le_trans (Finset.card_le_card fun v hv ↦ by
      by_cases hvX : v ∈ X
      · exact Finset.mem_union_left _ hvX
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ v, fun h ↦ (Finset.mem_union.mp h).elim hvX (Finset.mem_sdiff.mp hv).2⟩))
      (le_trans (Finset.card_union_le _ _) (card_X_add_nonIsolated_le G hX))
  have hdecomp := card_cliqueFinset_eq_add_sum_cliqueDeg G (X := X) (I := I) (r := r) (by omega)
    (isIndepSet_ISet G X) (fun y hy u hu ↦ adj_mem_of_mem_ISet hy hu)
  have houtside_le : (G.cliqueFinsetOn (Finset.univ \ I) r).card ≤ (3 * s).choose r :=
    le_trans (SimpleGraph.card_cliqueFinsetOn_le G _ r) (Nat.choose_le_choose r hnonI_le)
  let B_big := I.filter fun y ↦ a₀ + 1 ≤ (G.neighborFinset y).card
  let B_small := I.filter fun y ↦ ¬ (a₀ + 1 ≤ (G.neighborFinset y).card)
  let B_good := B_small.filter fun y ↦ cliqueDeg G X r y = C
  let B_bad := B_small.filter fun y ↦ ¬ (cliqueDeg G X r y = C)
  have hBbig_le : B_big.card ≤ K_big := by
    have hsub : B_big ⊆ (X.powersetCard (a₀ + 1)).biUnion
        (fun T ↦ I.filter fun y ↦ T ⊆ G.neighborFinset y) := fun y hy ↦ by
      obtain ⟨hyI, hdeg⟩ := Finset.mem_filter.mp hy
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdeg
      exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨fun u hu ↦
        adj_mem_of_mem_ISet hyI ((SimpleGraph.mem_neighborFinset G y u).mp (hTsub hu)), hTcard⟩,
        Finset.mem_filter.mpr ⟨hyI, hTsub⟩⟩
    calc B_big.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ T ∈ X.powersetCard (a₀ + 1), (I.filter fun y ↦ T ⊆ G.neighborFinset y).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ X.powersetCard (a₀ + 1), a₀ := Finset.sum_le_sum fun T hT ↦ by
          obtain ⟨hTX, hTcard⟩ := Finset.mem_powersetCard.mp hT
          exact card_common_nbrs_le_of_isLongCycleFree ha hGcyc hTcard
            ((disjoint_ISet G X).mono hTX (Finset.filter_subset _ _))
            (fun y hy ↦ (Finset.mem_filter.mp hy).2)
      _ = X.card.choose (a₀ + 1) * a₀ := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      _ ≤ s.choose (a₀ + 1) * a₀ := Nat.mul_le_mul_right a₀ (Nat.choose_le_choose _ hXcard)
  have hsum_big : ∑ y ∈ B_big, cliqueDeg G X r y ≤ K_big * s.choose (r - 1) :=
    calc ∑ y ∈ B_big, cliqueDeg G X r y
        ≤ ∑ _y ∈ B_big, s.choose (r - 1) := Finset.sum_le_sum fun y _ ↦
          le_trans (cliqueDeg_le_choose G X r y)
            (Nat.choose_le_choose _
              (le_trans (Finset.card_le_card Finset.inter_subset_right) hXcard))
      _ = B_big.card * s.choose (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ K_big * s.choose (r - 1) := Nat.mul_le_mul_right _ hBbig_le
  have hsmall_le : ∀ y ∈ B_small, cliqueDeg G X r y ≤ C := fun y hy ↦ by
    have hdeg : (G.neighborFinset y).card ≤ a₀ := by have := (Finset.mem_filter.mp hy).2; omega
    exact le_trans (cliqueDeg_le_choose G X r y)
      (Nat.choose_le_choose _ (le_trans (Finset.card_le_card Finset.inter_subset_left) hdeg))
  have hsum_good : ∑ y ∈ B_good, cliqueDeg G X r y = B_good.card * C := by
    rw [Finset.sum_congr rfl fun y hy ↦ (Finset.mem_filter.mp hy).2, Finset.sum_const, smul_eq_mul]
  have hsum_bad : ∑ y ∈ B_bad, cliqueDeg G X r y ≤ B_bad.card * (C - 1) :=
    calc ∑ y ∈ B_bad, cliqueDeg G X r y
        ≤ ∑ _y ∈ B_bad, (C - 1) := Finset.sum_le_sum fun y hy ↦ by
          have := hsmall_le y (Finset.mem_filter.mp hy).1
          have := (Finset.mem_filter.mp hy).2; omega
      _ = B_bad.card * (C - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hsum_I : ∑ y ∈ I, cliqueDeg G X r y =
      ∑ y ∈ B_big, cliqueDeg G X r y +
        (∑ y ∈ B_good, cliqueDeg G X r y + ∑ y ∈ B_bad, cliqueDeg G X r y) := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun y ↦ a₀ + 1 ≤ (G.neighborFinset y).card)
      (cliqueDeg G X r)]
    congr 1
    exact (Finset.sum_filter_add_sum_filter_not B_small (fun y ↦ cliqueDeg G X r y = C)
      (cliqueDeg G X r)).symm
  have hI_card_split : B_big.card + (B_good.card + B_bad.card) = I.card := by
    have h1 : B_good.card + B_bad.card = B_small.card := by
      rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
      exact Finset.sum_filter_add_sum_filter_not B_small (fun y ↦ cliqueDeg G X r y = C) _
    have h2 : B_big.card + B_small.card = I.card := by
      rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
      exact Finset.sum_filter_add_sum_filter_not I (fun y ↦ a₀ + 1 ≤ (G.neighborFinset y).card) _
    omega
  have hI_le_n : I.card ≤ n := Finset.card_le_univ I
  have hBbad_le : B_bad.card ≤ K_bad := by
    have hmul_sub : B_bad.card * (C - 1) + B_bad.card = B_bad.card * C := by
      have : C = (C - 1) + 1 := by omega
      conv_rhs => rw [this, mul_add, mul_one]
    have hmul_tot : B_good.card * C + B_bad.card * C ≤ n * C := by
      rw [← add_mul]; exact Nat.mul_le_mul_right C (by omega)
    have hna : (n - a) * C + a * C = n * C := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hBgood_ge : n ≤ 2 * B_good.card := by omega
  have hnbr_in_pow : ∀ y ∈ B_good, G.neighborFinset y ∈ X.powersetCard a₀ := fun y hy ↦ by
    have hyS := (Finset.mem_filter.mp hy).1; have hyI := (Finset.mem_filter.mp hyS).1
    have hdeg_le : (G.neighborFinset y).card ≤ a₀ := by have := (Finset.mem_filter.mp hyS).2; omega
    have hsubX : G.neighborFinset y ⊆ X := fun u hu ↦
      adj_mem_of_mem_ISet hyI ((SimpleGraph.mem_neighborFinset G y u).mp hu)
    have hinter : G.neighborFinset y ∩ X = G.neighborFinset y := Finset.inter_eq_left.mpr hsubX
    have heqC : cliqueDeg G X r y = a₀.choose (r - 1) := (Finset.mem_filter.mp hy).2
    refine Finset.mem_powersetCard.mpr ⟨hsubX, ?_⟩
    by_cases hr3 : 3 ≤ r
    · have hiff := (cliqueDeg_eq_choose_iff G hr3 (by omega) (by rwa [hinter])).mp heqC
      rw [hinter] at hiff; exact hiff.1
    · have hr_eq : r = 2 := by omega
      subst hr_eq; rw [cliqueDeg_two, hinter] at heqC; simpa using heqC
  have hsum_fib : ∑ S ∈ X.powersetCard a₀, (B_good.filter fun y ↦ G.neighborFinset y = S).card =
      B_good.card :=
    (Finset.sum_card_fiberwise_eq_card_filter _ _ _).trans (by
      rw [Finset.filter_eq_self.mpr hnbr_in_pow])
  have hpow_ne : (X.powersetCard a₀).Nonempty := by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < B_good.card by omega)
    exact ⟨G.neighborFinset y, hnbr_in_pow y hy⟩
  obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := Finset.exists_max_image (X.powersetCard a₀)
    (fun S ↦ (B_good.filter fun y ↦ G.neighborFinset y = S).card) hpow_ne
  let Y := B_good.filter fun y ↦ G.neighborFinset y = S₀
  have hBgood_le_mul : B_good.card ≤ (X.powersetCard a₀).card * Y.card :=
    calc B_good.card = _ := hsum_fib.symm
      _ ≤ ∑ _S ∈ X.powersetCard a₀, Y.card := Finset.sum_le_sum fun S hS ↦ hS₀_max S hS
      _ = (X.powersetCard a₀).card * Y.card := by rw [Finset.sum_const, smul_eq_mul]
  have hpow_le : (X.powersetCard a₀).card ≤ s.choose a₀ := by
    rw [Finset.card_powersetCard]; exact Nat.choose_le_choose a₀ hXcard
  have hY_lin : n / D ≤ Y.card := by
    have hmul1 : n ≤ D * Y.card :=
      calc n ≤ 2 * B_good.card := hBgood_ge
        _ ≤ 2 * ((X.powersetCard a₀).card * Y.card) := Nat.mul_le_mul_left 2 hBgood_le_mul
        _ = (2 * (X.powersetCard a₀).card) * Y.card := by ring
        _ ≤ D * Y.card := Nat.mul_le_mul_right Y.card (by dsimp only [D]; omega)
    exact (Nat.div_le_iff_le_mul_add_pred (by dsimp only [D]; omega)).mpr (by omega)
  have hY_big : 2 * s + a + 4 ≤ Y.card := by
    have : 2 * s + a + 4 ≤ n / D :=
      (Nat.le_div_iff_mul_le (by dsimp only [D]; omega)).mpr (by
        have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn); linarith)
    omega
  obtain ⟨hS₀X, hS₀card⟩ := Finset.mem_powersetCard.mp hS₀_mem
  have hYI : Y ⊆ I := fun y hy ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1
  have hYNbr : ∀ y ∈ Y, G.neighborFinset y = S₀ := fun y hy ↦ (Finset.mem_filter.mp hy).2
  have hS₀_clq : G.IsClique (S₀ : Set V) := by
    by_cases hr3 : 3 ≤ r
    · obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
      have hyB := (Finset.mem_filter.mp hy).1
      have hdeg_le : (G.neighborFinset y).card ≤ a₀ := by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hyB).1).2; omega
      have hinter : G.neighborFinset y ∩ X = G.neighborFinset y :=
        Finset.inter_eq_left.mpr ((hYNbr y hy).symm ▸ hS₀X)
      have hclq := ((cliqueDeg_eq_choose_iff G hr3 (by omega) (by rwa [hinter])).mp
        (Finset.mem_filter.mp hyB).2).2
      rw [hinter, hYNbr y hy] at hclq; exact hclq
    · have hr_eq : r = 2 := by omega
      subst hr_eq; exact isClique_of_two_extremal_leaves hExt (by omega) hYNbr
  exact ⟨S₀, Y, hS₀X, hYI, hS₀card, hY_lin, hS₀_clq, hYNbr⟩

/-- **Lemma 2.6 (arbitrary leaf-count threshold)**: for any desired lower bound `M`, sufficiently
large `{C_{≥ a}, M_{s+1}}`-extremal graphs admit `S₀ ⊆ X` and `Y ⊆ ISet G X` with
`M ≤ Y.card`. -/
theorem exists_main_clique_and_leaves_ge {a r s : ℕ}
    (ha : 5 ≤ a) (hr2 : 2 ≤ r) (hr : r ≤ (a - 1) / 2 + 1) (hs : (a + 1) / 2 ≤ s) (M : ℕ) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V),
      N ≤ Fintype.card V → IsExtremalGraph G r a s → tutteBergeSum G X ≤ s →
      ∃ S₀ Y : Finset V,
        S₀ ⊆ X ∧ Y ⊆ ISet G X ∧
        S₀.card = (a - 1) / 2 ∧
        M ≤ Y.card ∧
        G.IsClique (S₀ : Set V) ∧
        ∀ y ∈ Y, G.neighborFinset y = S₀ := by
  obtain ⟨N₀, hN₀⟩ := exists_main_clique_and_leaves ha hr2 hr hs
  set D := 2 * (s.choose ((a - 1) / 2) + 1)
  refine ⟨max N₀ (D * M), fun {V} _ _ G _ X hn hExt hX ↦ ?_⟩
  obtain ⟨S₀, Y, h1, h2, h3, h4, h5, h6⟩ := hN₀ G X (le_trans (le_max_left _ _) hn) hExt hX
  have hM : M ≤ Fintype.card V / D :=
    (Nat.le_div_iff_mul_le (by dsimp only [D]; omega)).mpr (by
      have := le_trans (le_max_right N₀ (D * M)) hn; nlinarith)
  exact ⟨S₀, Y, h1, h2, h3, le_trans hM h4, h5, h6⟩

/-! ### Section 4: Connectedness of Extremal Graphs -/

/-- **Connectedness of extremal graphs (Section 2)**: for `5 ≤ a`, `2 ≤ r ≤ (a - 1) / 2 + 1`, and
`(a + 1) / 2 ≤ s`, every sufficiently large `{C_{≥ a}, M_{s+1}}`-extremal graph is connected. -/
theorem connected_of_isExtremalGraph {a r s : ℕ}
    (ha : 5 ≤ a) (hr2 : 2 ≤ r) (hr : r ≤ (a - 1) / 2 + 1) (hs : (a + 1) / 2 ≤ s) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → IsExtremalGraph G r a s → G.Connected := by
  obtain ⟨N₀, hN₀⟩ := exists_main_clique_and_leaves_ge ha hr2 hr hs (2 * s + a + 4)
  refine ⟨max N₀ 2, fun {V} _ _ G _ hn hExt ↦ ?_⟩
  classical
  have hGcmf := (isExtremalGraph_iff.mp hExt).1
  have hGcyc : G.IsLongCycleFree a := (isCycleMatchingFree_iff.mp hGcmf).1
  have hGmatch : G.matchingNumber ≤ s := (isCycleMatchingFree_iff.mp hGcmf).2
  obtain ⟨X, hX⟩ := (tutte_berge_le_iff G).mp hGmatch
  obtain ⟨S₀, Y, _, _, hS₀card, hYcard, hS₀clq, hYNbr⟩ :=
    hN₀ G X (le_trans (le_max_left _ _) hn) hExt hX
  set a₀ := (a - 1) / 2
  obtain ⟨x₂, hx₂S₀⟩ := Finset.card_pos.mp (show 0 < S₀.card by omega)
  have : Nonempty V := ⟨x₂⟩
  by_contra hnotconn
  have hnotpre : ¬ G.Preconnected := fun hpre ↦ hnotconn ⟨hpre⟩
  rw [SimpleGraph.Preconnected] at hnotpre; push Not at hnotpre
  obtain ⟨x₁, hx₁_nreach⟩ : ∃ x₁ : V, ¬ G.Reachable x₂ x₁ := by
    obtain ⟨u, v, huv⟩ := hnotpre
    exact if hu : G.Reachable x₂ u then ⟨v, fun hv ↦ huv (hu.symm.trans hv)⟩ else ⟨u, hu⟩
  let C₁ : G.ConnectedComponent := G.connectedComponentMk x₁
  have hx₁_mem : x₁ ∈ C₁.supp := rfl
  have hS₀_disj : ∀ u ∈ S₀, u ∉ C₁.supp := fun u hu hmem ↦ hx₁_nreach
    ((if h : u = x₂ then h ▸ SimpleGraph.Reachable.rfl
      else SimpleGraph.Adj.reachable (hS₀clq hx₂S₀ hu (Ne.symm h))).trans
      (SimpleGraph.ConnectedComponent.eq.mp hmem))
  have hY_disj : ∀ y ∈ Y, y ∉ C₁.supp := fun y hy hmem ↦ hx₁_nreach
    (((SimpleGraph.mem_neighborFinset G y x₂).mp
      (by rw [hYNbr y hy]; exact hx₂S₀)).symm.reachable.trans
      (SimpleGraph.ConnectedComponent.eq.mp hmem))
  have hC₁_closed : ∀ u v : V, u ∈ C₁.supp → G.Adj u v → v ∈ C₁.supp := fun u v hu huv ↦
    SimpleGraph.ConnectedComponent.eq.mpr
      (huv.symm.reachable.trans (SimpleGraph.ConnectedComponent.eq.mp hu))
  have hx₂_notC₁ : x₂ ∉ C₁.supp := hS₀_disj x₂ hx₂S₀
  let C₁' : Set V := C₁.supp \ {x₁}
  let G' : SimpleGraph V :=
    { Adj := fun u v ↦
        (u = x₁ ∧ v ∈ S₀) ∨ (v = x₁ ∧ u ∈ S₀) ∨
        (u = x₂ ∧ v ∈ C₁' ∧ G.Adj x₁ v) ∨ (v = x₂ ∧ u ∈ C₁' ∧ G.Adj x₁ u) ∨
        (u ≠ x₁ ∧ v ≠ x₁ ∧ G.Adj u v)
      symm := ⟨fun u v h ↦ by
        rcases h with h1 | h2 | h3 | h4 | ⟨h5, h6, h7⟩
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        · exact Or.inr (Or.inr (Or.inl h4))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h6, h5, h7.symm⟩)))⟩
      loopless := ⟨fun u h ↦ by
        rcases h with ⟨h1, hS⟩ | ⟨h1, hS⟩ | ⟨h1, hC, _⟩ | ⟨h1, hC, _⟩ | ⟨_, _, hG⟩
        · exact hS₀_disj u hS (h1 ▸ hx₁_mem)
        · exact hS₀_disj u hS (h1 ▸ hx₁_mem)
        · exact hx₂_notC₁ (h1 ▸ hC.1)
        · exact hx₂_notC₁ (h1 ▸ hC.1)
        · exact G.loopless.irrefl u hG⟩ }
  have hG'_adj_x₁ : ∀ v, G'.Adj x₁ v ↔ v ∈ S₀ := fun v ↦
    ⟨fun h ↦ by
      rcases h with ⟨_, hS⟩ | ⟨_, hS⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
      · exact hS
      · exact (hS₀_disj x₁ hS hx₁_mem).elim
      · exact (hx₂_notC₁ (h1 ▸ hx₁_mem)).elim
      · exact (h2.2 rfl).elim
      · exact (h1 rfl).elim, fun hv ↦ Or.inl ⟨rfl, hv⟩⟩
  have hG'_adj_C₁' : ∀ u v, u ∈ C₁' →
      (G'.Adj u v ↔ (v = x₂ ∧ G.Adj x₁ u) ∨ (v ∈ C₁' ∧ G.Adj u v)) := fun u v hu ↦
    ⟨fun h ↦ by
      rcases h with ⟨h1, _⟩ | ⟨_, hS⟩ | ⟨h1, _, _⟩ | ⟨h1, _, hG⟩ | ⟨_, hv1, hG⟩
      · exact (hu.2 h1).elim
      · exact (hS₀_disj u hS hu.1).elim
      · exact (hx₂_notC₁ (h1 ▸ hu.1)).elim
      · exact Or.inl ⟨h1, hG⟩
      · exact Or.inr ⟨⟨hC₁_closed u v hu.1 hG, hv1⟩, hG⟩,
      fun h ↦ by
        rcases h with ⟨rfl, hG⟩ | ⟨hv, hG⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hu, hG⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu.2, hv.2, hG⟩)))⟩
  have hG'_adj_B : ∀ u v, u ∉ C₁.supp → v ∉ C₁.supp → (G'.Adj u v ↔ G.Adj u v) := fun u v hu hv ↦
    ⟨fun h ↦ by
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, hG⟩
      · exact (hu (h1 ▸ hx₁_mem)).elim
      · exact (hv (h1 ▸ hx₁_mem)).elim
      · exact (hv h2.1).elim
      · exact (hu h2.1).elim
      · exact hG,
      fun hG ↦ Or.inr (Or.inr (Or.inr (Or.inr
        ⟨fun h ↦ hu (h ▸ hx₁_mem), fun h ↦ hv (h ▸ hx₁_mem), hG⟩)))⟩
  -- Step 1: G'.induce (insert x₂ C₁') ≃g G.induce C₁.supp
  let Aset : Set V := insert x₂ C₁'
  let fA : Aset → C₁.supp := fun u ↦
    if hu : u.1 = x₂ then ⟨x₁, hx₁_mem⟩ else ⟨u.1, (u.2.resolve_left hu).1⟩
  let gA : C₁.supp → Aset := fun v ↦
    if hv : v.1 = x₁ then ⟨x₂, Set.mem_insert _ _⟩ else ⟨v.1, Set.mem_insert_of_mem _ ⟨v.2, hv⟩⟩
  have hIsoA : G'.induce Aset ≃g G.induce C₁.supp :=
    { toFun := fA, invFun := gA
      left_inv := fun u ↦ by
        dsimp only [fA, gA]; by_cases hu : u.1 = x₂
        · simp only [hu, dite_true]; exact Subtype.ext hu.symm
        · have hu1 : u.1 ≠ x₁ := (u.2.resolve_left hu).2
          simp only [hu, dite_false, hu1]
      right_inv := fun v ↦ by
        dsimp only [fA, gA]; by_cases hv : v.1 = x₁
        · simp only [hv, dite_true]; exact Subtype.ext hv.symm
        · have hv2 : v.1 ≠ x₂ := fun h ↦ hx₂_notC₁ (h ▸ v.2)
          simp only [hv, dite_false, hv2]
      map_rel_iff' := fun {u v} ↦ by
        change G.Adj (fA u).1 (fA v).1 ↔ G'.Adj u.1 v.1
        rcases Set.mem_insert_iff.mp u.2 with hu2 | huC <;>
          rcases Set.mem_insert_iff.mp v.2 with hv2 | hvC
        · simp only [fA, hu2, hv2, dite_true, SimpleGraph.irrefl]
        · have hvne : v.1 ≠ x₂ := fun h ↦ hx₂_notC₁ (h ▸ hvC.1)
          simp only [fA, hu2, hvne, dite_true, dite_false]; rw [G'.adj_comm, hG'_adj_C₁' v.1 x₂ hvC]
          exact ⟨fun h ↦ Or.inl ⟨rfl, h⟩, fun h ↦ h.elim (·.2) (fun h2 ↦ (hx₂_notC₁ h2.1.1).elim)⟩
        · have hune : u.1 ≠ x₂ := fun h ↦ hx₂_notC₁ (h ▸ huC.1)
          simp only [fA, hune, hv2, dite_false, dite_true]; rw [hG'_adj_C₁' u.1 x₂ huC]
          exact ⟨fun h ↦ Or.inl ⟨rfl, h.symm⟩,
            fun h ↦ h.elim (·.2.symm) (fun h2 ↦ (hx₂_notC₁ h2.1.1).elim)⟩
        · have hune : u.1 ≠ x₂ := fun h ↦ hx₂_notC₁ (h ▸ huC.1)
          have hvne : v.1 ≠ x₂ := fun h ↦ hx₂_notC₁ (h ▸ hvC.1)
          simp only [fA, hune, hvne, dite_false]; rw [hG'_adj_C₁' u.1 v.1 huC]
          exact ⟨fun h ↦ Or.inr ⟨hvC, h⟩, fun h ↦ h.elim (fun h1 ↦ (hvne h1.1).elim) (·.2)⟩ }
  -- Step 2: Strict increase in r-cliques
  let C₁Fin : Finset V := Finset.univ.filter fun v ↦ v ∈ C₁.supp
  let BFin : Finset V := Finset.univ.filter fun v ↦ v ∉ C₁.supp
  let AFin : Finset V := Finset.univ.filter fun v ↦ v ∈ Aset
  have hG_split : (G.cliqueFinset r).card =
      (G.cliqueFinsetOn C₁Fin r).card + (G.cliqueFinsetOn BFin r).card := by
    have hdisj : Disjoint (G.cliqueFinsetOn C₁Fin r) (G.cliqueFinsetOn BFin r) :=
      Finset.disjoint_left.mpr fun T h1 h2 ↦ by
        rw [SimpleGraph.mem_cliqueFinsetOn_iff] at h1 h2
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [h1.2.2]; omega)
        exact (Finset.mem_filter.mp (h2.1 hw)).2 (Finset.mem_filter.mp (h1.1 hw)).2
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext T
    simp only [SimpleGraph.mem_cliqueFinset_iff, Finset.mem_union,
      SimpleGraph.mem_cliqueFinsetOn_iff]
    refine ⟨fun hT ↦ ?_, fun h ↦ h.elim (·.2) (·.2)⟩
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hT.2]; omega)
    by_cases hwC : w ∈ C₁.supp
    · exact Or.inl ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        if hzw : z = w then hzw ▸ hwC else hC₁_closed w z hwC (hT.1 hw hz (Ne.symm hzw))⟩, hT⟩
    · exact Or.inr ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        if hzw : z = w then hzw ▸ hwC
        else fun hzC ↦ hwC (hC₁_closed z w hzC (hT.1 hz hw hzw))⟩, hT⟩
  have hG'_card : (G'.cliqueFinset r).card =
      (G'.cliqueFinsetOn AFin r).card + (G'.cliqueFinsetOn BFin r).card + a₀.choose (r - 1) := by
    let D1 := G'.cliqueFinsetOn AFin r
    let D2 := G'.cliqueFinsetOn BFin r
    let D3 := (G'.cliqueFinset r).filter fun T ↦ x₁ ∈ T
    have hD3_card : D3.card = a₀.choose (r - 1) := by
      rw [← cliqueDeg_univ_eq_card_cliqueFinset_filter G' (by omega), cliqueDeg_def]
      have hfilt : cliqueNbrs G' Finset.univ r x₁ = S₀.powersetCard (r - 1) := by
        ext U; simp only [mem_cliqueNbrs_iff, Finset.subset_univ, true_and, Finset.mem_powersetCard]
        exact ⟨fun ⟨hc, hadj, _⟩ ↦ ⟨fun u hu ↦ (hG'_adj_x₁ u).mp (hadj u hu), hc⟩,
          fun ⟨hsub, hc⟩ ↦ ⟨hc, fun u hu ↦ (hG'_adj_x₁ u).mpr (hsub hu), fun x hx y hy hxy ↦
            (hG'_adj_B x y (hS₀_disj x (hsub hx)) (hS₀_disj y (hsub hy))).mpr
              (hS₀clq (hsub hx) (hsub hy) hxy)⟩⟩
      rw [hfilt, Finset.card_powersetCard, hS₀card]
    have hdisj12 : Disjoint D1 D2 := Finset.disjoint_left.mpr fun T h1 h2 ↦ by
      rw [SimpleGraph.mem_cliqueFinsetOn_iff] at h1 h2
      have hsub : T ⊆ {x₂} := fun v hv ↦ Finset.mem_singleton.mpr
        ((Finset.mem_filter.mp (h1.1 hv)).2.resolve_right fun hC ↦
          (Finset.mem_filter.mp (h2.1 hv)).2 hC.1)
      have := Finset.card_le_card hsub; rw [h1.2.2, Finset.card_singleton] at this; omega
    have hdisj123 : Disjoint (D1 ∪ D2) D3 := Finset.disjoint_left.mpr fun T h12 h3 ↦ by
      have hx₁T : x₁ ∈ T := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Set.mem_insert_iff.mp
            (Finset.mem_filter.mp (((SimpleGraph.mem_cliqueFinsetOn_iff G').mp h1).1 hx₁T)).2 with
            h12' | hC'
        · exact hx₂_notC₁ (h12' ▸ hx₁_mem)
        · exact hC'.2 rfl
      · exact (Finset.mem_filter.mp
          (((SimpleGraph.mem_cliqueFinsetOn_iff G').mp h2).1 hx₁T)).2 hx₁_mem
    have hpart : G'.cliqueFinset r = (D1 ∪ D2) ∪ D3 := by
      ext T
      simp only [Finset.mem_union, D1, D2, D3, Finset.mem_filter,
        SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.mem_cliqueFinsetOn_iff]
      refine ⟨fun hT ↦ ?_, fun h ↦ by rcases h with (⟨_, hT⟩ | ⟨_, hT⟩) | ⟨hT, _⟩ <;> exact hT⟩
      by_cases hx₁T : x₁ ∈ T
      · exact Or.inr ⟨hT, hx₁T⟩
      · by_cases hexC : ∃ w ∈ T, w ∈ C₁'
        · obtain ⟨w, hwT, hwC'⟩ := hexC
          refine Or.inl (Or.inl ⟨fun z hzT ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩, hT⟩)
          by_cases hzw : z = w
          · exact hzw ▸ Set.mem_insert_of_mem _ hwC'
          · rcases (hG'_adj_C₁' w z hwC').mp (hT.1 hwT hzT (Ne.symm hzw)) with ⟨rfl, _⟩ | ⟨hzC', _⟩
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ hzC'
        · push Not at hexC
          exact Or.inl (Or.inr ⟨fun z hzT ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun hzC ↦
            hexC z hzT ⟨hzC, fun h ↦ hx₁T (h ▸ hzT)⟩⟩, hT⟩)
    rw [hpart, Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12,
      hD3_card]
  have hA_eq_C₁ : (G'.cliqueFinsetOn AFin r).card = (G.cliqueFinsetOn C₁Fin r).card := by
    rw [← SimpleGraph.card_cliqueFinset_induce_eq_card_cliqueFinsetOn,
      ← SimpleGraph.card_cliqueFinset_induce_eq_card_cliqueFinsetOn]
    have hAcoe : (AFin : Set V) = Aset := by ext v; simp [AFin]
    have hCcoe : (C₁Fin : Set V) = C₁.supp := by ext v; simp [C₁Fin]
    let eq1 : G'.induce (AFin : Set V) ≃g G'.induce Aset :=
      { toFun := fun x ↦ ⟨x.1, hAcoe ▸ x.2⟩, invFun := fun x ↦ ⟨x.1, hAcoe.symm ▸ x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    let eq2 : G.induce C₁.supp ≃g G.induce (C₁Fin : Set V) :=
      { toFun := fun x ↦ ⟨x.1, hCcoe.symm ▸ x.2⟩, invFun := fun x ↦ ⟨x.1, hCcoe ▸ x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    convert Iso.card_cliqueFinset_eq ((eq1.trans hIsoA).trans eq2) r
  have hB_eq : (G'.cliqueFinsetOn BFin r).card = (G.cliqueFinsetOn BFin r).card := by
    congr 1; ext T; simp only [SimpleGraph.mem_cliqueFinsetOn_iff, SimpleGraph.isNClique_iff]
    exact ⟨fun ⟨hsub, hclq, hc⟩ ↦ ⟨hsub, fun u hu v hv huv ↦
        (hG'_adj_B u v (Finset.mem_filter.mp (hsub hu)).2 (Finset.mem_filter.mp (hsub hv)).2).mp
          (hclq hu hv huv), hc⟩,
      fun ⟨hsub, hclq, hc⟩ ↦ ⟨hsub, fun u hu v hv huv ↦
        (hG'_adj_B u v (Finset.mem_filter.mp (hsub hu)).2 (Finset.mem_filter.mp (hsub hv)).2).mpr
          (hclq hu hv huv), hc⟩⟩
  have hG'_gt : (G.cliqueFinset r).card < (G'.cliqueFinset r).card := by
    have hpos : 0 < a₀.choose (r - 1) := Nat.choose_pos (by omega); omega
  -- Step 3: G' is C_{≥ a}-free
  have hG'_cyc : G'.IsLongCycleFree a := by
    have hstayC₁' : ∀ {u v : V} (q : G'.Walk u v), u ∈ C₁' → (∀ z ∈ q.support, z ≠ x₂) →
        ∀ z ∈ q.support, z ∈ C₁' := by
      intro u v q; induction q with
      | nil =>
        intro hu _ z hz; rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu
      | @cons x y z hxy q' ih =>
        intro hx hne w hw
        have hy_ne : y ≠ x₂ :=
          hne y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q'))
        have hyC' : y ∈ C₁' := ((hG'_adj_C₁' x y hx).mp hxy).resolve_left (fun h ↦ hy_ne h.1) |>.1
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hx
        · exact ih hyC' (fun t ht ↦ hne t (by simp [ht])) w hw'
    rw [SimpleGraph.isLongCycleFree_def]; intro w c hc
    by_cases hhit : ∃ z ∈ c.support, z ∈ C₁'
    · obtain ⟨z₀, hz₀_supp, hz₀C'⟩ := hhit
      have hallA : ∀ z ∈ c.support, z ∈ Aset := by
        by_cases hx₂_in : x₂ ∈ c.support
        · obtain ⟨u₁, u₂, _, _, q, _, _, hx₂_notq, _, hq_supp⟩ :=
            cycle_split_at_vertex (hc.rotate hx₂_in)
          have hq_ne : ∀ t ∈ q.support, t ≠ x₂ := fun t ht htx ↦ hx₂_notq (htx ▸ ht)
          have hz₀_q : z₀ ∈ q.support :=
            ((hq_supp z₀).mp ((SimpleGraph.Walk.mem_support_rotate_iff c x₂ hx₂_in).mpr
              hz₀_supp)).resolve_left (fun h ↦ hx₂_notC₁ (h ▸ hz₀C'.1))
          have hu₁C' : u₁ ∈ C₁' :=
            hstayC₁' (q.takeUntil z₀ hz₀_q).reverse hz₀C'
              (fun t ht ↦ hq_ne t (SimpleGraph.Walk.support_takeUntil_subset_support q hz₀_q
                (by simpa [SimpleGraph.Walk.support_reverse] using ht)))
              u₁ (by simp [SimpleGraph.Walk.support_reverse])
          intro z hz
          rcases (hq_supp z).mp ((SimpleGraph.Walk.mem_support_rotate_iff c x₂ hx₂_in).mpr hz) with
              rfl | hzq
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (hstayC₁' q hu₁C' hq_ne z hzq)
        · exact fun z hz ↦ Set.mem_insert_of_mem _ (hstayC₁' (c.rotate z₀ hz₀_supp) hz₀C'
            (fun t ht htx ↦ hx₂_in ((SimpleGraph.Walk.mem_support_rotate_iff c z₀ hz₀_supp).mp
              (htx ▸ ht)))
            z ((SimpleGraph.Walk.mem_support_rotate_iff c z₀ hz₀_supp).mpr hz))
      obtain ⟨cA, hlenA, hsuppA, hedgesA⟩ := exists_walk_induce Aset c hallA
      have hcA : cA.IsCycle := by
        refine ⟨⟨⟨List.Nodup.of_map _ (hedgesA.symm ▸ hc.edges_nodup)⟩, fun hnil ↦ by
            have := hc.three_le_length; rw [hnil] at hlenA; simp at hlenA; omega⟩, ?_⟩
        have hnd := hc.support_nodup; rw [← hsuppA, ← List.map_tail] at hnd
        exact List.Nodup.of_map _ hnd
      have hlt := (SimpleGraph.isLongCycleFree_def _ a).mp (hGcyc.induce C₁.supp)
        (cA.map hIsoA.toHom) (hcA.map hIsoA.injective)
      rw [SimpleGraph.Walk.length_map, hlenA] at hlt; exact hlt
    · push Not at hhit
      by_cases hx₁_in : x₁ ∈ c.support
      · have hc₁_len := SimpleGraph.Walk.length_rotate c x₁ hx₁_in
        obtain ⟨u₁, u₂, hadj1, hadj2, q, hq_path, hu12, hx₁_notq, hq_len, hq_supp⟩ :=
          cycle_split_at_vertex (hc.rotate hx₁_in)
        obtain ⟨qG, hqG_len, hqG_supp, _⟩ := liftWalk_of_adj_sub (P := fun z ↦ z ∉ C₁.supp)
          (fun x y hx hy h ↦ (hG'_adj_B x y hx hy).mp h) q fun z hz hzC ↦
            hhit z ((SimpleGraph.Walk.mem_support_rotate_iff c x₁ hx₁_in).mp
              ((hq_supp z).mpr (Or.inr hz))) ⟨hzC, fun h ↦ hx₁_notq (h ▸ hz)⟩
        have hlt := path_length_add_two_lt_of_leaves hGcyc hGmatch (Y := Y) (by omega) hu12
          (fun y hy ↦ (SimpleGraph.mem_neighborFinset G y u₁).mp
            (by rw [hYNbr y hy]; exact (hG'_adj_x₁ u₁).mp hadj1))
          (fun y hy ↦ (SimpleGraph.mem_neighborFinset G y u₂).mp
            (by rw [hYNbr y hy]; exact (hG'_adj_x₁ u₂).mp hadj2))
          (by rw [SimpleGraph.Walk.isPath_def, hqG_supp]; exact hq_path.support_nodup)
        omega
      · obtain ⟨cG, hlenG, hsuppG, hedgesG⟩ := liftWalk_of_adj_sub (P := fun z ↦ z ∉ C₁.supp)
          (fun x y hx hy h ↦ (hG'_adj_B x y hx hy).mp h) c
          (fun z hz hzC ↦ hhit z hz ⟨hzC, fun h ↦ hx₁_in (h ▸ hz)⟩)
        have hcG : cG.IsCycle :=
          ⟨⟨⟨hedgesG ▸ hc.edges_nodup⟩, fun hnil ↦ by
              have := hc.three_le_length; rw [hnil] at hlenG; simp at hlenG; omega⟩,
            by rw [hsuppG]; exact hc.support_nodup⟩
        have hlt := (SimpleGraph.isLongCycleFree_def G a).mp hGcyc cG hcG; omega
  -- Step 4: G'.matchingNumber ≤ s
  have hG'_match : G'.matchingNumber ≤ s := by
    by_contra hgt; push Not at hgt
    obtain ⟨f, g, hf, hg, hfg, hadj⟩ := SimpleGraph.cliqueUnion_two_isContained_iff.mp
      (SimpleGraph.le_matchingNumber_iff.mp (show s + 1 ≤ G'.matchingNumber by omega))
    obtain ⟨y₀, hy₀Y, hy₀_f, hy₀_g⟩ := exists_mem_not_in_matching (Y := Y) (by omega) f g
    have hy₀_notC₁ : y₀ ∉ C₁.supp := hY_disj y₀ hy₀Y
    let σ : V → V := fun v ↦ if v = x₁ then y₀ else v
    have hσ_inj : ∀ u v, u ≠ y₀ → v ≠ y₀ → σ u = σ v → u = v := fun u v hu hv heq ↦ by
      dsimp only [σ] at heq; split_ifs at heq with h1 h2 h2
      · exact h1.trans h2.symm
      · exact (hv heq.symm).elim
      · exact (hu heq).elim
      · exact heq
    let f1 : Fin (s + 1) → V := σ ∘ f; let g1 : Fin (s + 1) → V := σ ∘ g
    have hf1_ne : ∀ i, f1 i ≠ x₁ := fun i ↦ by
      dsimp only [f1, Function.comp, σ]; split_ifs with h
      · exact fun h' ↦ hy₀_notC₁ (h' ▸ hx₁_mem)
      · exact h
    have hg1_ne : ∀ i, g1 i ≠ x₁ := fun i ↦ by
      dsimp only [g1, Function.comp, σ]; split_ifs with h
      · exact fun h' ↦ hy₀_notC₁ (h' ▸ hx₁_mem)
      · exact h
    have hf1_inj : Function.Injective f1 := fun i j h ↦ hf (hσ_inj _ _ (hy₀_f i) (hy₀_f j) h)
    have hg1_inj : Function.Injective g1 := fun i j h ↦ hg (hσ_inj _ _ (hy₀_g i) (hy₀_g j) h)
    have hfg1 : ∀ i j, f1 i ≠ g1 j := fun i j h ↦ hfg i j (hσ_inj _ _ (hy₀_f i) (hy₀_g j) h)
    have hadj1 : ∀ i, G'.Adj (f1 i) (g1 i) := fun i ↦ by
      dsimp only [f1, g1, Function.comp, σ]; split_ifs with hf_eq hg_eq hg_eq
      · exact (hfg i i (hf_eq.trans hg_eq.symm)).elim
      · have hgS : g i ∈ S₀ := (hG'_adj_x₁ (g i)).mp (hf_eq ▸ hadj i)
        exact (hG'_adj_B y₀ (g i) hy₀_notC₁ (hS₀_disj _ hgS)).mpr
          ((SimpleGraph.mem_neighborFinset G y₀ (g i)).mp (by rw [hYNbr y₀ hy₀Y]; exact hgS))
      · have hfS : f i ∈ S₀ := (hG'_adj_x₁ (f i)).mp (hg_eq ▸ (hadj i).symm)
        exact (hG'_adj_B (f i) y₀ (hS₀_disj _ hfS) hy₀_notC₁).mpr
          (((SimpleGraph.mem_neighborFinset G y₀ (f i)).mp (by rw [hYNbr y₀ hy₀Y]; exact hfS)).symm)
      · exact hadj i
    let f2 : Fin (s + 1) → V := fun i ↦ if f1 i = x₂ ∧ g1 i ∈ C₁' then x₁ else f1 i
    let g2 : Fin (s + 1) → V := fun i ↦ if g1 i = x₂ ∧ f1 i ∈ C₁' then x₁ else g1 i
    have hge_G : s + 1 ≤ G.matchingNumber := by
      rw [SimpleGraph.le_matchingNumber_iff, SimpleGraph.cliqueUnion_two_isContained_iff]
      refine ⟨f2, g2, ?_, ?_, ?_, ?_⟩
      · intro i j heq; dsimp only [f2] at heq; split_ifs at heq with hi hj hj
        · exact hf1_inj (hi.1.trans hj.1.symm)
        · exact (hf1_ne j heq.symm).elim
        · exact (hf1_ne i heq).elim
        · exact hf1_inj heq
      · intro i j heq; dsimp only [g2] at heq; split_ifs at heq with hi hj hj
        · exact hg1_inj (hi.1.trans hj.1.symm)
        · exact (hg1_ne j heq.symm).elim
        · exact (hg1_ne i heq).elim
        · exact hg1_inj heq
      · intro i j heq; dsimp only [f2, g2] at heq; split_ifs at heq with hi hj hj
        · exact hfg1 i j (hi.1.trans hj.1.symm)
        · exact hg1_ne j heq.symm
        · exact hf1_ne i heq
        · exact hfg1 i j heq
      · intro i; dsimp only [f2, g2]; split_ifs with h1 h2 h2
        · exact (hx₂_notC₁ (h2.1 ▸ h1.2.1)).elim
        · exact (((hG'_adj_C₁' (g1 i) (f1 i) h1.2).mp (hadj1 i).symm).resolve_right
            (fun h ↦ hx₂_notC₁ (h1.1 ▸ h.1.1))).2
        · exact ((((hG'_adj_C₁' (f1 i) (g1 i) h2.2).mp (hadj1 i)).resolve_right
            (fun h ↦ hx₂_notC₁ (h2.1 ▸ h.1.1))).2).symm
        · rcases hadj1 i with ⟨h, _⟩ | ⟨h, _⟩ | ⟨ha1, ha2, _⟩ | ⟨ha1, ha2, _⟩ | ⟨_, _, hG⟩
          · exact (hf1_ne i h).elim
          · exact (hg1_ne i h).elim
          · exact (h1 ⟨ha1, ha2⟩).elim
          · exact (h2 ⟨ha1, ha2⟩).elim
          · exact hG
    omega
  have hle := card_cliqueFinset_le_genTuranNum (r := r) G'
    (isCycleMatchingFree_iff.mpr ⟨hG'_cyc, hG'_match⟩)
  rw [← (isExtremalGraph_iff.mp hExt).2] at hle; omega


end Papers.arxiv_2412_18853
