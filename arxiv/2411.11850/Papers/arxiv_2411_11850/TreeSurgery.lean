module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waqar Ali, Mohamad Nazri Bin Husin,
   Muhammad Faisal Nadeem, "Extremal Values of the Atom-Bond Connectivity Index for Trees with
   Given Roman Domination Numbers", arXiv:2411.11850 (v1), https://arxiv.org/abs/2411.11850.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.AtomBondConnectivity
public import PaperLib.Combinatorics.Domination.RomanDomination
public import PaperLib.Combinatorics.Caterpillar.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tree-Surgery Lemmas for ABC Index and Roman Domination

This module formalizes the vertex-deletion and Roman-domination tree-surgery lemmas used in
Section 3 of Ali, Husin, and Nadeem (`arXiv:2411.11850v1`) on finite simple graphs
`G : SimpleGraph V`:

1. **Single-leaf deletion (`G' := G.induce ({w}ᶜ)`)**:
   - `degree_induce_compl_singleton`: degree update on `G'`.
   - `isTree_induce_compl_singleton`: tree preservation when `3 ≤ Fintype.card V`.
   - `abcIndex_eq_add_xiFunc_of_isLeaf`: exact $ABC$ decomposition when deleting a leaf `w`
     adjacent to an end-stem vertex `v` of degree `m ≥ 3` whose unique non-leaf neighbor `z` has
     degree `j ≥ 2`.
   - `romanDominationNumber_induce_compl_singleton_bounds`: unconditional single-leaf bounds
     $\gamma_R(G') \le \gamma_R(G) \le \gamma_R(G') + 1$.
   - `romanDominationNumber_induce_compl_singleton_eq`: invariance $\gamma_R(G') = \gamma_R(G)$
     when `v` has at least three distinct leaf neighbors `w, w₂, w₃` (with a concrete two-leaf
     counterexample `exists_tree_two_leaves_romanDominationNumber_ne` on `doubleStar 2 2`).
2. **Pendant-$P_3$ deletion (`G'' := G.induce ({w, v}ᶜ)`) and path domination bounds**:
   - `degree_induce_compl_pair` and `isTree_induce_compl_pair`: degree update and tree
     preservation when deleting a leaf `w` and its degree-`2` support vertex `v` adjacent to `u`.
   - `abcIndex_eq_add_sqrt_two_add_sum_edgeShift`: exact $ABC(G) - ABC(G'')$ decomposition.
   - `romanDominationNumber_induce_compl_pair_bounds`:
     $\gamma_R(G'') + 1 \le \gamma_R(G) \le \gamma_R(G'') + 2$.
   - `romanDominationNumber_le_card_sub_one_of_path3`,
     `romanDominationNumber_le_card_sub_one_of_path4`, and
     `romanDominationNumber_le_card_sub_two_of_disjoint_path3`: Roman domination upper bounds
     from embedded $P_3$, $P_4$, and vertex-disjoint $P_3 \sqcup P_3$ subgraphs.
-/

public section

open scoped Finset

namespace Papers.arxiv_2411_11850

/-! ### 1. Private Walk, Neighborhood, and Edge-Decomposition Helpers -/

section Helpers

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_adj_of_walk_isPath_mem_support {w x y : V} (q : G.Walk x y)
    (hq : q.IsPath) (hwq : w ∈ q.support) (hwy : w ≠ y) : ∃ z ∈ q.support, G.Adj w z := by
  induction q with
  | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hwq; exact absurd hwq hwy
  | @cons a b c hab r ih =>
    by_cases hwa : w = a
    · have hb : b ∈ (SimpleGraph.Walk.cons hab r).support := by
        rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ r.start_mem_support
      exact ⟨b, hb, hwa ▸ hab⟩
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hwq
      obtain ⟨z, hzr, hwz⟩ := ih hq.of_cons (hwq.resolve_left hwa) hwy
      have hz : z ∈ (SimpleGraph.Walk.cons hab r).support := by
        rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hzr
      exact ⟨z, hz, hwz⟩

private lemma notMem_support_of_isLeaf {w a b : V} (hw : G.IsLeaf w) {p : G.Walk a b}
    (hp : p.IsPath) (ha : a ≠ w) (hb : b ≠ w) : w ∉ p.support := by
  induction p with
  | nil => simp [ha.symm]
  | @cons x u y hxu q ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
    refine ⟨ha.symm, fun hwq ↦ ?_⟩
    have hx_not : x ∉ q.support := ((SimpleGraph.Walk.cons_isPath_iff hxu q).mp hp).2
    by_cases hwu : w = u
    · obtain ⟨z, hzq, hwz⟩ := exists_adj_of_walk_isPath_mem_support q hp.of_cons hwq hb.symm
      exact hx_not ((hw.eq_of_adj (hwu ▸ hxu.symm) hwz) ▸ hzq)
    · exact ih hp.of_cons (Ne.symm hwu) hb hwq

private lemma walk_internal_two_neighbors {w a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (hw : w ∈ p.support) (hwa : w ≠ a) (hwb : w ≠ b) :
    ∃ x y : V, x ≠ y ∧ x ∈ p.support ∧ y ∈ p.support ∧ G.Adj w x ∧ G.Adj w y := by
  induction p with
  | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact absurd hw hwa
  | @cons x u y hxu q ih =>
    have hx_not : x ∉ q.support := ((SimpleGraph.Walk.cons_isPath_iff hxu q).mp hp).2
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    by_cases hwu : w = u
    · subst hwu
      cases q with
      | nil => exact absurd rfl hwb
      | @cons _ c _ huc r =>
        have hc : c ∈ (r.cons huc).support := by
          rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ r.start_mem_support
        refine ⟨x, c, fun hxc ↦ hx_not (hxc ▸ hc), ?_, ?_, hxu.symm, huc⟩
        · rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_self
        · rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hc
    · obtain ⟨x', y', hxy, hx'q, hy'q, hwx', hwy'⟩ := ih hp.of_cons (hw.resolve_left hwa) hwu hwb
      refine ⟨x', y', hxy, ?_, ?_, hwx', hwy'⟩
      · rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hx'q
      · rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hy'q

private lemma adj_pair_iff_of_degree_two [Fintype V] [DecidableRel G.Adj]
    {w v u : V} (hwv : G.Adj w v) (hvdeg : G.degree v = 2) (hvu : G.Adj v u) (huw : u ≠ w)
    (y : V) : G.Adj v y ↔ y = w ∨ y = u := by
  classical
  have hsub : ({w, u} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl <;> [exact hwv.symm; exact hvu]
  have heq : G.neighborFinset v = {w, u} := by
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [G.card_neighborFinset_eq_degree, hvdeg, Finset.card_pair huw.symm]
  rw [← SimpleGraph.mem_neighborFinset, heq, Finset.mem_insert, Finset.mem_singleton]

private lemma sum_subtype_ite_eq [DecidableEq V] (s : Set V) [Fintype s]
    {y : V} (hy : y ∈ s) (c : ℕ) : (∑ x : s, if x.1 = y then c else 0) = c := by
  rw [Finset.sum_eq_single_of_mem ⟨y, hy⟩ (Finset.mem_univ _)]
  · simp
  · intro b _ hb; simp [show b.1 ≠ y from fun h ↦ hb (Subtype.ext h)]

private lemma sum_subtype_replace [DecidableEq V] (s : Set V) [Fintype s]
    {y : V} (hy : y ∈ s) (f g : s → ℕ) (a b : ℕ)
    (hpt : ∀ x : s, f x + (if x.1 = y then a else 0) = g x + (if x.1 = y then b else 0)) :
    (∑ x : s, f x) + a = (∑ x : s, g x) + b := by
  have hsum := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ hpt x
  simpa [Finset.sum_add_distrib, sum_subtype_ite_eq s hy] using hsum

private lemma sum_compl_singleton [Fintype V] [DecidableEq V] (w : V) (g : V → ℕ) :
    ∑ x : V, g x = g w + ∑ x : ({w}ᶜ : Set V), g x.1 := by
  have h1 := Fintype.sum_subtype_add_sum_subtype (fun x : V ↦ x ∈ ({w}ᶜ : Set V)) g
  have hsing : ∑ x : {x : V // x ∉ ({w}ᶜ : Set V)}, g x.1 = g w := by
    rw [Fintype.sum_eq_single ⟨w, by simp⟩]
    intro y hy; exfalso; apply hy; ext; simpa using y.2
  linarith

private lemma sum_compl_pair [Fintype V] [DecidableEq V] {w v : V} (hwv : w ≠ v) (g : V → ℕ) :
    ∑ x : V, g x = g w + g v + ∑ x : ({w, v}ᶜ : Set V), g x.1 := by
  have h1 := Fintype.sum_subtype_add_sum_subtype (fun x : V ↦ x ∈ ({w, v}ᶜ : Set V)) g
  have hpair : ∑ x : {x : V // x ∉ ({w, v}ᶜ : Set V)}, g x.1 = g w + g v := by
    let e : Fin 2 ≃ {x : V // x ∉ ({w, v}ᶜ : Set V)} :=
      { toFun := fun i ↦ if i = 0 then ⟨w, by simp⟩ else ⟨v, by simp⟩
        invFun := fun x ↦ if x.1 = w then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> simp [hwv.symm]
        right_inv := fun x ↦ by
          have hx : x.1 = w ∨ x.1 = v := by
            have := x.2
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not]
              at this
            exact this
          rcases hx with h | h <;> ext <;> simp [h, hwv.symm] }
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]; simp [e]
  linarith

private def sym2SubtypeEmb (s : Set V) : Sym2 s ↪ Sym2 V :=
  ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩

private lemma sum_abc_induce_sub_of_single_vertex [Fintype V] [DecidableRel G.Adj]
    (s : Set V) [Fintype s] [DecidableRel (G.induce s).Adj] (v₀ : s)
    (hdeg_eq : ∀ x : s, x ≠ v₀ → (G.induce s).degree x = G.degree x.1) :
    (∑ e' ∈ (G.induce s).edgeFinset,
        Sym2.lift ⟨fun a b ↦ SimpleGraph.abcWeight (G.degree a) (G.degree b),
          fun _ _ ↦ SimpleGraph.abcWeight_comm _ _⟩ (sym2SubtypeEmb s e')) -
      (∑ e' ∈ (G.induce s).edgeFinset,
        Sym2.lift ⟨fun a b ↦ SimpleGraph.abcWeight ((G.induce s).degree a) ((G.induce s).degree b),
          fun _ _ ↦ SimpleGraph.abcWeight_comm _ _⟩ e') =
    ∑ y' ∈ (G.induce s).neighborFinset v₀,
      (SimpleGraph.abcWeight (G.degree v₀.1) (G.degree y'.1) -
        SimpleGraph.abcWeight ((G.induce s).degree v₀) ((G.induce s).degree y')) := by
  classical
  let H := G.induce s
  have hzero :
      ∑ e' ∈ H.edgeFinset with v₀ ∉ e',
        (Sym2.lift ⟨fun a b ↦ SimpleGraph.abcWeight (G.degree a) (G.degree b),
            fun _ _ ↦ SimpleGraph.abcWeight_comm _ _⟩ (sym2SubtypeEmb s e') -
          Sym2.lift ⟨fun a b ↦ SimpleGraph.abcWeight (H.degree a) (H.degree b),
            fun _ _ ↦ SimpleGraph.abcWeight_comm _ _⟩ e') = 0 := by
    refine Finset.sum_eq_zero fun e' he' ↦ ?_
    have hnot : v₀ ∉ e' := (Finset.mem_filter.mp he').2
    induction e' using Sym2.ind with
    | _ a' b' =>
      have ha : H.degree a' = G.degree a'.1 := hdeg_eq a' fun h ↦ hnot (h ▸ Sym2.mem_mk_left a' b')
      have hb : H.degree b' = G.degree b'.1 := hdeg_eq b' fun h ↦ hnot (h ▸ Sym2.mem_mk_right a' b')
      simp [sym2SubtypeEmb, ha, hb]
  rw [← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not H.edgeFinset (fun e' ↦ v₀ ∈ e'), hzero, add_zero]
  refine Finset.sum_bij (fun e' he' ↦ Sym2.Mem.other (Finset.mem_filter.mp he').2)
    (fun e' he' ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun y' hy' ↦ ?_) (fun e' he' ↦ ?_)
  · obtain ⟨he'_edge, hv_mem⟩ := Finset.mem_filter.mp he'
    rw [SimpleGraph.mem_neighborFinset, ← SimpleGraph.mem_edgeSet, Sym2.other_spec hv_mem]
    exact SimpleGraph.mem_edgeFinset.mp he'_edge
  · have hv₁ := (Finset.mem_filter.mp he₁).2
    have hv₂ := (Finset.mem_filter.mp he₂).2
    exact (Sym2.other_spec hv₁).symm.trans ((congrArg (Sym2.mk v₀) heq).trans (Sym2.other_spec hv₂))
  · rw [SimpleGraph.mem_neighborFinset] at hy'
    refine ⟨s(v₀, y'), Finset.mem_filter.mpr
      ⟨SimpleGraph.mem_edgeFinset.mpr hy', Sym2.mem_mk_left _ _⟩, ?_⟩
    rcases Sym2.eq_iff.mp (Sym2.other_spec (Sym2.mem_mk_left v₀ y')) with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 (H.ne_of_adj hy')
  · obtain ⟨y', rfl⟩ : ∃ y', e' = s(v₀, y') :=
      ⟨Sym2.Mem.other (Finset.mem_filter.mp he').2,
        (Sym2.other_spec (Finset.mem_filter.mp he').2).symm⟩
    have hy' : H.Adj v₀ y' := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he').1
    have hother : Sym2.Mem.other (Finset.mem_filter.mp he').2 = y' := by
      rcases Sym2.eq_iff.mp (Sym2.other_spec (Finset.mem_filter.mp he').2) with
        ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 (H.ne_of_adj hy')
    rw [hother]; simp [sym2SubtypeEmb]

private lemma edgeFinset_eq_insert_compl_singleton [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {w v : V} (hw : G.IsLeaf w) (hwv : G.Adj w v) :
    G.edgeFinset =
      insert s(w, v) ((G.induce ({w}ᶜ : Set V)).edgeFinset.map (sym2SubtypeEmb ({w}ᶜ : Set V))) ∧
      s(w, v) ∉ (G.induce ({w}ᶜ : Set V)).edgeFinset.map (sym2SubtypeEmb ({w}ᶜ : Set V)) := by
  refine ⟨?_, ?_⟩
  · ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_map, sym2SubtypeEmb,
        Function.Embedding.coeFn_mk, Sym2.eq_iff]
      refine ⟨fun hab ↦ ?_, ?_⟩
      · by_cases haw : a = w
        · subst haw; exact Or.inl (Or.inl ⟨rfl, hw.eq_of_adj hab hwv⟩)
        · by_cases hbw : b = w
          · subst hbw; exact Or.inl (Or.inr ⟨hw.eq_of_adj hab.symm hwv, rfl⟩)
          · exact Or.inr ⟨s(⟨a, haw⟩, ⟨b, hbw⟩), hab, rfl⟩
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨e', he', heq⟩)
        · exact hwv
        · exact hwv.symm
        · induction e' using Sym2.ind with
          | _ a' b' =>
            change s(a'.1, b'.1) = s(a, b) at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he'
            · exact (he' : G.Adj a'.1 b'.1).symm
  · simp only [Finset.mem_map, sym2SubtypeEmb, Function.Embedding.coeFn_mk]
    rintro ⟨e', _, heq⟩
    induction e' using Sym2.ind with
    | _ a' b' =>
      change s(a'.1, b'.1) = s(w, v) at heq
      rcases Sym2.eq_iff.mp heq with ⟨haw, _⟩ | ⟨_, hbw⟩ <;> [exact a'.2 haw; exact b'.2 hbw]

private lemma edgeFinset_eq_insert_compl_pair [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {w v u : V} (hw : G.IsLeaf w) (hwv : G.Adj w v)
    (hvdeg : G.degree v = 2) (hvu : G.Adj v u) (huw : u ≠ w) :
    let emb := sym2SubtypeEmb ({w, v}ᶜ : Set V)
    let E'' := (G.induce ({w, v}ᶜ : Set V)).edgeFinset.map emb
    G.edgeFinset = insert s(w, v) (insert s(v, u) E'') ∧
      s(w, v) ∉ insert s(v, u) E'' ∧ s(v, u) ∉ E'' := by
  intro emb E''
  have hnot_mem : ∀ e' ∈ (G.induce ({w, v}ᶜ : Set V)).edgeFinset,
      emb e' ≠ s(w, v) ∧ emb e' ≠ s(v, u) := by
    intro e' _
    induction e' using Sym2.ind with
    | _ a' b' =>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · change s(a'.1, b'.1) = s(w, v) at h
        rcases Sym2.eq_iff.mp h with ⟨haw, _⟩ | ⟨_, hbw⟩ <;>
          [exact a'.2 (Or.inl haw); exact b'.2 (Or.inl hbw)]
      · change s(a'.1, b'.1) = s(v, u) at h
        rcases Sym2.eq_iff.mp h with ⟨hav, _⟩ | ⟨_, hbv⟩ <;>
          [exact a'.2 (Or.inr hav); exact b'.2 (Or.inr hbv)]
  have hvu_not : s(v, u) ∉ E'' := by
    simp only [E'', Finset.mem_map]; rintro ⟨e', he', heq⟩; exact (hnot_mem e' he').2 heq
  have hwv_not : s(w, v) ∉ insert s(v, u) E'' := by
    rw [Finset.mem_insert, not_or]
    refine ⟨?_, ?_⟩
    · rw [Sym2.eq_iff, not_or]; exact ⟨fun h ↦ G.ne_of_adj hwv h.1, fun h ↦ huw h.1.symm⟩
    · simp only [E'', Finset.mem_map]; rintro ⟨e', he', heq⟩; exact (hnot_mem e' he').1 heq
  refine ⟨?_, hwv_not, hvu_not⟩
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [E'', emb, sym2SubtypeEmb, SimpleGraph.mem_edgeFinset, Finset.mem_insert,
      Finset.mem_map, Function.Embedding.coeFn_mk, Sym2.eq_iff]
    refine ⟨fun hab ↦ ?_, ?_⟩
    · by_cases haw : a = w
      · subst haw; exact Or.inl (Or.inl ⟨rfl, hw.eq_of_adj hab hwv⟩)
      · by_cases hbw : b = w
        · subst hbw; exact Or.inl (Or.inr ⟨hw.eq_of_adj hab.symm hwv, rfl⟩)
        · by_cases hav : a = v
          · subst hav
            rcases (adj_pair_iff_of_degree_two hwv hvdeg hvu huw b).mp hab with rfl | rfl
            · exact absurd rfl hbw
            · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
          · by_cases hbv : b = v
            · subst hbv
              rcases (adj_pair_iff_of_degree_two hwv hvdeg hvu huw a).mp hab.symm with rfl | rfl
              · exact absurd rfl haw
              · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
            · exact Or.inr (Or.inr ⟨s(⟨a, fun h ↦ h.elim haw hav⟩, ⟨b, fun h ↦ h.elim hbw hbv⟩),
                hab, rfl⟩)
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨e', he', heq⟩)
      · exact hwv
      · exact hwv.symm
      · exact hvu
      · exact hvu.symm
      · induction e' using Sym2.ind with
        | _ a' b' =>
          change s(a'.1, b'.1) = s(a, b) at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he'
          · exact (he' : G.Adj a'.1 b'.1).symm

end Helpers

/-! ### 2. Single-Leaf Deletion (`G' := G.induce ({w}ᶜ)`) -/

section SingleLeafDeletion

/-- Every neighbor `y ≠ z` of the end-stem vertex `v` in an end-stem pair `(v, z)` is a leaf. -/
theorem isLeaf_of_isEndStemPair {V : Type*} {G : SimpleGraph V} {v z : V}
    (hpair : G.IsEndStemPair v z) {y : V} (hvy : G.Adj v y) (hyz : y ≠ z) : G.IsLeaf y := by
  refine ⟨v, hvy.symm, fun u hyu ↦ ?_⟩
  by_contra huv
  exact hyz (hpair.2.2.2 y hvy ⟨u, hyu, v, hvy.symm, huv⟩)

/-- Deleting a leaf from a finite tree of order at least `3` yields a tree. -/
theorem isTree_induce_compl_singleton {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (hcard : 3 ≤ Fintype.card V) {w : V} (hw : G.IsLeaf w) :
    (G.induce ({w}ᶜ : Set V)).IsTree := by
  classical
  have hne : Nonempty ({w}ᶜ : Set V) := by
    obtain ⟨u, huw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) w
    exact ⟨⟨u, huw⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, hG.isAcyclic.induce ({w}ᶜ : Set V)⟩
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath a.1 b.1
  have hmem : ∀ z ∈ p.support, z ∈ ({w}ᶜ : Set V) := fun z hz hzw ↦
    notMem_support_of_isLeaf hw hp a.2 b.2 (hzw ▸ hz)
  exact ⟨(p.induce ({w}ᶜ : Set V) hmem).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩

/-- Deleting a leaf `w` adjacent to `v` reduces the degree of `v` by `1` and leaves every other
remaining vertex's degree unchanged. -/
theorem degree_induce_compl_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w v : V} (hw : G.IsLeaf w) (hwv : G.Adj w v)
    (x : ({w}ᶜ : Set V)) :
    (G.induce ({w}ᶜ : Set V)).degree x = if x.1 = v then G.degree v - 1 else G.degree x.1 := by
  let G' := G.induce ({w}ᶜ : Set V)
  have hmap : (G'.neighborFinset x).map (Function.Embedding.subtype _) =
      (G.neighborFinset x.1).erase w := by
    ext u
    simp only [G', Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
      Finset.mem_erase, Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun ⟨huw, hxu⟩ ↦ ⟨u, huw, hxu, rfl⟩⟩
    rintro ⟨a, haw, hxa, rfl⟩; exact ⟨haw, hxa⟩
  rw [← G'.card_neighborFinset_eq_degree, ← Finset.card_map (Function.Embedding.subtype _), hmap]
  split_ifs with hxv
  · rw [hxv, Finset.card_erase_of_mem ((G.mem_neighborFinset v w).mpr hwv.symm),
      G.card_neighborFinset_eq_degree]
  · have hnot : w ∉ G.neighborFinset x.1 := by
      rw [SimpleGraph.mem_neighborFinset]; intro hxw; exact hxv (hw.eq_of_adj hxw.symm hwv)
    rw [Finset.erase_eq_of_notMem hnot, G.card_neighborFinset_eq_degree]

/-- Exact change in the atom-bond connectivity index when deleting a leaf `w` adjacent to an
end-stem vertex `v` of degree `m ≥ 3` whose unique non-leaf neighbor `z` has degree `j ≥ 2`. -/
theorem abcIndex_eq_add_xiFunc_of_isLeaf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w v z : V} {m j : ℕ}
    (hw : G.IsLeaf w) (hwv : G.Adj w v) (hvdeg : G.degree v = m) (hm : 3 ≤ m)
    (hvz : G.Adj v z) (hzdeg : G.degree z = j) (hj : 2 ≤ j)
    (hleaf : ∀ y : V, G.Adj v y → y ≠ z → G.IsLeaf y) :
    G.abcIndex =
      (G.induce ({w}ᶜ : Set V)).abcIndex +
        ((m - 1 : ℝ) * Real.sqrt ((m - 1 : ℝ) / m) +
          Real.sqrt ((m + j - 2 : ℝ) / (m * j)) -
          (m - 2 : ℝ) * Real.sqrt ((m - 2 : ℝ) / (m - 1)) -
          Real.sqrt ((m + j - 3 : ℝ) / ((m - 1) * j))) := by
  let G' := G.induce ({w}ᶜ : Set V)
  have hvw : v ≠ w := (G.ne_of_adj hwv).symm
  have hzw : z ≠ w := fun h ↦ by
    have h1 : G.degree z = 1 := SimpleGraph.isLeaf_iff_degree_eq_one.mp (h ▸ hw); omega
  have hvz_ne : v ≠ z := G.ne_of_adj hvz
  have hdeg_w : G.degree w = 1 := SimpleGraph.isLeaf_iff_degree_eq_one.mp hw
  have hdeg_v' : G'.degree ⟨v, hvw⟩ = m - 1 := by
    rw [degree_induce_compl_singleton hw hwv, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hvdeg]
  have hdeg_z' : G'.degree ⟨z, hzw⟩ = j := by
    rw [degree_induce_compl_singleton hw hwv, ite_eq_right_iff.mpr (fun h ↦ absurd h hvz_ne.symm),
      hzdeg]
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m)
  have hm2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 2 ≤ m)
  obtain ⟨hedges, hnot⟩ := edgeFinset_eq_insert_compl_singleton hw hwv
  rw [SimpleGraph.abcIndex_eq_sum_edgeFinset, SimpleGraph.abcIndex_eq_sum_edgeFinset, hedges,
    Finset.sum_insert hnot, Finset.sum_map]
  have hdiff_sum := sum_abc_induce_sub_of_single_vertex ({w}ᶜ : Set V) ⟨v, hvw⟩ fun x hxv ↦ by
    rw [degree_induce_compl_singleton hw hwv,
      ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.ext h) hxv)]
  have hz_mem' : ⟨z, hzw⟩ ∈ G'.neighborFinset ⟨v, hvw⟩ := (G'.mem_neighborFinset _ _).mpr hvz
  have hcard_nb' : (G'.neighborFinset ⟨v, hvw⟩).card = m - 1 := by
    rw [G'.card_neighborFinset_eq_degree, hdeg_v']
  have hnb_split :
      ∑ y' ∈ G'.neighborFinset ⟨v, hvw⟩,
        (SimpleGraph.abcWeight (G.degree v) (G.degree y'.1) -
          SimpleGraph.abcWeight (G'.degree ⟨v, hvw⟩) (G'.degree y')) =
      (SimpleGraph.abcWeight m j - SimpleGraph.abcWeight (m - 1 : ℝ) j) +
        ((m - 2 : ℕ) : ℝ) * (SimpleGraph.abcWeight m 1 - SimpleGraph.abcWeight (m - 1 : ℝ) 1) := by
    rw [← Finset.add_sum_erase _ _ hz_mem', hvdeg, hzdeg, hdeg_v', hdeg_z', hm1]
    have hconst : ∀ y' ∈ (G'.neighborFinset ⟨v, hvw⟩).erase ⟨z, hzw⟩,
        SimpleGraph.abcWeight m (G.degree y'.1) -
          SimpleGraph.abcWeight ((m : ℝ) - 1) (G'.degree y') =
        SimpleGraph.abcWeight m 1 - SimpleGraph.abcWeight ((m : ℝ) - 1) 1 := by
      intro y' hy'
      obtain ⟨hyz', hyv'⟩ := Finset.mem_erase.mp hy'
      have hvy : G.Adj v y'.1 := (G'.mem_neighborFinset _ _).mp hyv'
      have hdeg_y : G.degree y'.1 = 1 :=
        SimpleGraph.isLeaf_iff_degree_eq_one.mp (hleaf y'.1 hvy fun h ↦ hyz' (Subtype.ext h))
      have hdeg_y' : G'.degree y' = 1 := by
        rw [degree_induce_compl_singleton hw hwv,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (G.ne_of_adj hvy).symm), hdeg_y]
      rw [hdeg_y, hdeg_y', Nat.cast_one]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hz_mem',
      hcard_nb', Nat.sub_sub, nsmul_eq_mul]
  have hw_edge :
      Sym2.lift ⟨fun a b ↦ SimpleGraph.abcWeight (G.degree a) (G.degree b),
        fun _ _ ↦ SimpleGraph.abcWeight_comm _ _⟩ s(w, v) = SimpleGraph.abcWeight m 1 := by
    simp [hdeg_w, hvdeg, SimpleGraph.abcWeight_comm]
  have hw_m1 : SimpleGraph.abcWeight m 1 = Real.sqrt ((m - 1 : ℝ) / m) := by
    rw [SimpleGraph.abcWeight_def]; congr 1; ring
  have hw_m2 : SimpleGraph.abcWeight (m - 1 : ℝ) 1 = Real.sqrt ((m - 2 : ℝ) / (m - 1)) := by
    rw [SimpleGraph.abcWeight_def]; congr 1; ring
  have hw_mj : SimpleGraph.abcWeight m j = Real.sqrt ((m + j - 2 : ℝ) / (m * j)) := by
    rw [SimpleGraph.abcWeight_def]
  have hw_m1j :
      SimpleGraph.abcWeight (m - 1 : ℝ) j = Real.sqrt ((m + j - 3 : ℝ) / ((m - 1) * j)) := by
    rw [SimpleGraph.abcWeight_def]; congr 1; ring
  dsimp only [G'] at hnb_split
  dsimp only at hdiff_sum
  rw [hm2, hw_mj, hw_m1j, hw_m1, hw_m2] at hnb_split
  rw [hw_m1] at hw_edge
  calc
    Sym2.lift ⟨fun u v ↦ SimpleGraph.abcWeight (G.degree u) (G.degree v),
        fun _ _ ↦ SimpleGraph.abcWeight_comm _ _⟩ s(w, v) +
      ∑ x ∈ G'.edgeFinset,
        Sym2.lift ⟨fun u v ↦ SimpleGraph.abcWeight (G.degree u) (G.degree v),
          fun _ _ ↦ SimpleGraph.abcWeight_comm _ _⟩ (sym2SubtypeEmb ({w}ᶜ : Set V) x)
      = (∑ e ∈ G'.edgeFinset,
          Sym2.lift ⟨fun u v ↦ SimpleGraph.abcWeight (G'.degree u) (G'.degree v),
            fun _ _ ↦ SimpleGraph.abcWeight_comm _ _⟩ e) +
          (Sym2.lift ⟨fun a b ↦ SimpleGraph.abcWeight (G.degree a) (G.degree b),
            fun _ _ ↦ SimpleGraph.abcWeight_comm _ _⟩ s(w, v) +
          ((∑ e' ∈ G'.edgeFinset,
              Sym2.lift ⟨fun a b ↦ SimpleGraph.abcWeight (G.degree a) (G.degree b),
                fun _ _ ↦ SimpleGraph.abcWeight_comm _ _⟩ (sym2SubtypeEmb ({w}ᶜ : Set V) e')) -
            ∑ e' ∈ G'.edgeFinset,
              Sym2.lift ⟨fun a b ↦ SimpleGraph.abcWeight (G'.degree a) (G'.degree b),
                fun _ _ ↦ SimpleGraph.abcWeight_comm _ _⟩ e')) := by ring
    _ = _ := by rw [hw_edge, hdiff_sum, hnb_split]; ring

/-- Deleting any leaf `w` changes the Roman domination number by at most `1`:
`γ_R(G - w) ≤ γ_R(G) ≤ γ_R(G - w) + 1`. -/
theorem romanDominationNumber_induce_compl_singleton_bounds {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {w v : V} (hw : G.IsLeaf w) (hwv : G.Adj w v) :
    (G.induce ({w}ᶜ : Set V)).romanDominationNumber ≤ G.romanDominationNumber ∧
      G.romanDominationNumber ≤ (G.induce ({w}ᶜ : Set V)).romanDominationNumber + 1 := by
  classical
  let G' := G.induce ({w}ᶜ : Set V)
  have hvw : v ≠ w := (G.ne_of_adj hwv).symm
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf, hwt⟩ := G.exists_isRomanDomination_sum_eq_romanDominationNumber
    rw [← hwt]
    let f' : ({w}ᶜ : Set V) → ℕ := fun x ↦ if x.1 = v ∧ f w = 2 then 2 else f x.1
    have hf' : G'.IsRomanDomination f' := by
      refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
      · dsimp only [f']; split_ifs
        · exact le_rfl
        · exact hf.le_two x.1
      · by_cases hxv : x.1 = v
        · have hfw : f w ≠ 2 := fun h2 ↦ by simp [f', hxv, h2] at hx
          obtain ⟨u, hfu, hvu⟩ := hf.exists_adj_eq_two (by simpa [f', hxv, hfw] using hx)
          refine ⟨⟨u, fun h ↦ hfw (h ▸ hfu)⟩, by simp [f', (G.ne_of_adj hvu).symm, hfu], ?_⟩
          change G.Adj x.1 u; rw [hxv]; exact hvu
        · obtain ⟨u, hfu, hxu⟩ := hf.exists_adj_eq_two (by simpa [f', hxv] using hx)
          refine ⟨⟨u, fun h ↦ hxv (hw.eq_of_adj (h ▸ hxu.symm) hwv)⟩, ?_, hxu⟩
          by_cases huv : u = v
          · subst huv; by_cases hfw : f w = 2 <;> simp [f', hfw, hfu]
          · simp [f', huv, hfu]
    refine (G'.romanDominationNumber_le_of_isRomanDomination hf').trans ?_
    rw [sum_compl_singleton w f]
    by_cases hfw : f w = 2
    · have hsum_diff := sum_subtype_replace ({w}ᶜ : Set V) hvw f' (fun x ↦ f x.1) (f v) 2 fun x ↦ by
        by_cases hxv : x.1 = v <;> simp [f', hxv, hfw, Nat.add_comm]
      omega
    · have hpt : ∀ x : ({w}ᶜ : Set V), f' x = f x.1 := fun x ↦ by simp [f', hfw]
      simp only [hpt]; omega
  · obtain ⟨f', hf', hwt⟩ := G'.exists_isRomanDomination_sum_eq_romanDominationNumber
    rw [← hwt]
    let f : V → ℕ := fun x ↦ if h : x ∈ ({w}ᶜ : Set V) then f' ⟨x, h⟩ else 1
    have hf : G.IsRomanDomination f := by
      refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
      · dsimp only [f]; split_ifs with hxw'
        · exact hf'.le_two _
        · exact Nat.le_succ 1
      · by_cases hxw : x = w
        · simp [f, hxw] at hx
        · obtain ⟨u', hfu', hxu'⟩ := hf'.exists_adj_eq_two (by simpa [f, hxw] using hx)
          have hu'w : u'.1 ≠ w := u'.2
          exact ⟨u'.1, by simp [f, hu'w, hfu'], hxu'⟩
    refine (G.romanDominationNumber_le_of_isRomanDomination hf).trans ?_
    rw [sum_compl_singleton w f]
    have hfw1 : f w = 1 := by simp [f]
    have hrest : ∀ x : ({w}ᶜ : Set V), f x.1 = f' x := fun x ↦ by
      have hxw : x.1 ≠ w := x.2; simp [f, hxw]
    simp only [hfw1, hrest]; omega

/-- If `v` has at least three pairwise distinct leaf neighbors `w, w₂, w₃`, deleting `w` preserves
the Roman domination number (`γ_R(G - w) = γ_R(G)`). -/
theorem romanDominationNumber_induce_compl_singleton_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w v w₂ w₃ : V} (hw : G.IsLeaf w) (hwv : G.Adj w v)
    (hw₂_ne : w₂ ≠ w) (hvw₂ : G.Adj v w₂) (hw₂ : G.IsLeaf w₂)
    (hw₃_ne : w₃ ≠ w) (hw₃_ne₂ : w₃ ≠ w₂) (hvw₃ : G.Adj v w₃) (hw₃ : G.IsLeaf w₃) :
    (G.induce ({w}ᶜ : Set V)).romanDominationNumber = G.romanDominationNumber := by
  classical
  let G' := G.induce ({w}ᶜ : Set V)
  refine le_antisymm (romanDominationNumber_induce_compl_singleton_bounds hw hwv).1 ?_
  have hvw : v ≠ w := (G.ne_of_adj hwv).symm
  have hvw₂_ne : v ≠ w₂ := G.ne_of_adj hvw₂
  have hvw₃_ne : v ≠ w₃ := G.ne_of_adj hvw₃
  obtain ⟨f', hf', hwt⟩ := G'.exists_isRomanDomination_sum_eq_romanDominationNumber
  rw [← hwt]
  have hge1_w₂ : 1 ≤ f' ⟨w₂, hw₂_ne⟩ ∨ f' ⟨v, hvw⟩ = 2 := by
    by_cases h0 : f' ⟨w₂, hw₂_ne⟩ = 0
    · obtain ⟨u', hfu', hwu'⟩ := hf'.exists_adj_eq_two (u := ⟨w₂, hw₂_ne⟩) h0
      exact Or.inr ((Subtype.ext (hw₂.eq_of_adj hwu' hvw₂.symm) : u' = ⟨v, hvw⟩) ▸ hfu')
    · left; omega
  have hge1_w₃ : 1 ≤ f' ⟨w₃, hw₃_ne⟩ ∨ f' ⟨v, hvw⟩ = 2 := by
    by_cases h0 : f' ⟨w₃, hw₃_ne⟩ = 0
    · obtain ⟨u', hfu', hwu'⟩ := hf'.exists_adj_eq_two (u := ⟨w₃, hw₃_ne⟩) h0
      exact Or.inr ((Subtype.ext (hw₃.eq_of_adj hwu' hvw₃.symm) : u' = ⟨v, hvw⟩) ▸ hfu')
    · left; omega
  let f : V → ℕ := fun x ↦
    if x = w ∨ x = w₂ ∨ x = w₃ then 0
    else if x = v then 2
    else if h : x ∈ ({w}ᶜ : Set V) then f' ⟨x, h⟩ else 0
  have hf : G.IsRomanDomination f := by
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only [f]
      split_ifs with h1 h2 h3
      · exact Nat.zero_le _
      · exact le_rfl
      · exact hf'.le_two _
      · exact Nat.zero_le _
    · by_cases hspecial : x = w ∨ x = w₂ ∨ x = w₃
      · refine ⟨v, by simp [f, hvw, hvw₂_ne, hvw₃_ne], ?_⟩
        rcases hspecial with rfl | rfl | rfl <;> [exact hwv; exact hvw₂.symm; exact hvw₃.symm]
      · push Not at hspecial
        obtain ⟨hxw, hxw₂, hxw₃⟩ := hspecial
        have hxv : x ≠ v := fun h ↦ by simp [f, h, hvw, hvw₂_ne, hvw₃_ne] at hx
        obtain ⟨u', hfu', hxu'⟩ :=
          hf'.exists_adj_eq_two (by simpa [f, hxw, hxw₂, hxw₃, hxv] using hx)
        have hu'w : u'.1 ≠ w := u'.2
        have huw₂ : u'.1 ≠ w₂ := fun h ↦
          hxv (hw₂.eq_of_adj (h ▸ (hxu' : G.Adj x u'.1).symm) hvw₂.symm)
        have huw₃ : u'.1 ≠ w₃ := fun h ↦
          hxv (hw₃.eq_of_adj (h ▸ (hxu' : G.Adj x u'.1).symm) hvw₃.symm)
        refine ⟨u'.1, ?_, hxu'⟩
        by_cases huv : u'.1 = v
        · simp [f, huv, hvw, hvw₂_ne, hvw₃_ne]
        · simp [f, hu'w, huw₂, huw₃, huv, hfu']
  refine (G.romanDominationNumber_le_of_isRomanDomination hf).trans ?_
  rw [sum_compl_singleton w f]
  have hfw0 : f w = 0 := by simp [f]
  rw [hfw0, zero_add]
  have hpt_le : ∀ x : ({w}ᶜ : Set V),
      f x.1 + (if x.1 = w₂ then f' ⟨w₂, hw₂_ne⟩ else 0) +
        (if x.1 = w₃ then f' ⟨w₃, hw₃_ne⟩ else 0) +
        (if x.1 = v then f' ⟨v, hvw⟩ else 0) ≤
      f' x + (if x.1 = v then 2 else 0) := by
    intro x
    have hxw : x.1 ≠ w := x.2
    by_cases hxw₂ : x.1 = w₂
    · rw [show x = ⟨w₂, hw₂_ne⟩ from Subtype.ext hxw₂]; simp [f, hvw₂_ne.symm, hw₃_ne₂.symm]
    · by_cases hxw₃ : x.1 = w₃
      · rw [show x = ⟨w₃, hw₃_ne⟩ from Subtype.ext hxw₃]; simp [f, hvw₃_ne.symm, hw₃_ne₂]
      · by_cases hxv : x.1 = v
        · rw [show x = ⟨v, hvw⟩ from Subtype.ext hxv]; simp [f, hvw, hvw₂_ne, hvw₃_ne, Nat.add_comm]
        · simp [f, hxw, hxw₂, hxw₃, hxv]
  have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt_le x
  simp only [Finset.sum_add_distrib, sum_subtype_ite_eq ({w}ᶜ : Set V) hw₂_ne,
    sum_subtype_ite_eq ({w}ᶜ : Set V) hw₃_ne, sum_subtype_ite_eq ({w}ᶜ : Set V) hvw] at hsum_le
  rcases hge1_w₂ with h2 | hfv2
  · rcases hge1_w₃ with h3 | hfv2
    · omega
    · omega
  · omega

/-- Concrete two-leaf counterexample showing that deleting one of two leaves at `v` can drop
the Roman domination number by `1`: in `G = doubleStar 2 2` (order `6`), `v = .inl none` has
two leaf neighbors `w = .inl (some 0)` and `w₂ = .inl (some 1)`, yet
`γ_R(G - w) = 3 ≠ 4 = γ_R(G)`. -/
theorem exists_tree_two_leaves_romanDominationNumber_ne :
    let G := SimpleGraph.doubleStar 2 2
    let w : Option (Fin 2) ⊕ Option (Fin 2) := .inl (some 0)
    let v : Option (Fin 2) ⊕ Option (Fin 2) := .inl none
    let w₂ : Option (Fin 2) ⊕ Option (Fin 2) := .inl (some 1)
    G.IsTree ∧ G.IsLeaf w ∧ G.Adj w v ∧ w₂ ≠ w ∧ G.Adj v w₂ ∧ G.IsLeaf w₂ ∧
      (G.induce ({w}ᶜ : Set _)).romanDominationNumber + 1 = G.romanDominationNumber := by
  intro G w v w₂
  refine ⟨SimpleGraph.isTree_doubleStar 2 2, SimpleGraph.isLeaf_doubleStar_inl_some 2 2 0,
    by simp [G, w, v], by simp [w, w₂], by simp [G, v, w₂],
    SimpleGraph.isLeaf_doubleStar_inl_some 2 2 1, ?_⟩
  let G' := G.induce ({w}ᶜ : Set _)
  have hG_eq : G.romanDominationNumber = 4 := by
    refine le_antisymm ?_ ?_
    · let f : Option (Fin 2) ⊕ Option (Fin 2) → ℕ
        | .inl none | .inr none => 2
        | _ => 0
      have hf : G.IsRomanDomination f := by
        refine ⟨?_, ?_⟩
        · rintro ((_ | i) | (_ | j)) <;> simp [f]
        · rintro ((_ | i) | (_ | j)) h0
          · simp [f] at h0
          · exact ⟨.inl none, rfl, by simp [G]⟩
          · simp [f] at h0
          · exact ⟨.inr none, rfl, by simp [G]⟩
      exact (G.romanDominationNumber_le_of_isRomanDomination hf).trans_eq (by decide)
    · obtain ⟨f, hf, hwt⟩ := G.exists_isRomanDomination_sum_eq_romanDominationNumber
      rw [← hwt, Fintype.sum_sum_type,
        Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_two, Fin.sum_univ_two]
      have hside : ∀ b : Bool,
          let c : Option (Fin 2) ⊕ Option (Fin 2) := if b then .inl none else .inr none
          let l0 : Option (Fin 2) ⊕ Option (Fin 2) := if b then .inl (some 0) else .inr (some 0)
          let l1 : Option (Fin 2) ⊕ Option (Fin 2) := if b then .inl (some 1) else .inr (some 1)
          2 ≤ f c + f l0 + f l1 := by
        intro b c l0 l1
        by_cases h2 : f c = 2
        · omega
        · have h0_ne : f l0 ≠ 0 := fun h0 ↦ by
            obtain ⟨u, hu, hadj⟩ := hf.exists_adj_eq_two h0
            cases b <;> rcases u with (_ | i) | (_ | j) <;> simp_all [G, c, l0]
          have h1_ne : f l1 ≠ 0 := fun h1 ↦ by
            obtain ⟨u, hu, hadj⟩ := hf.exists_adj_eq_two h1
            cases b <;> rcases u with (_ | i) | (_ | j) <;> simp_all [G, c, l1]
          omega
      have hL := hside true; have hR := hside false; dsimp at hL hR; omega
  have hG'_le : G'.romanDominationNumber ≤ 3 := by
    let f'_val : Option (Fin 2) ⊕ Option (Fin 2) → ℕ
      | .inl (some 1) => 1
      | .inr none => 2
      | _ => 0
    let f' : ({w}ᶜ : Set _) → ℕ := fun x ↦ f'_val x.1
    have hf' : G'.IsRomanDomination f' := by
      refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
      · rcases x with ⟨(_ | i) | (_ | j), _⟩
        · simp [f', f'_val]
        · fin_cases i <;> simp [f', f'_val]
        · simp [f', f'_val]
        · fin_cases j <;> simp [f', f'_val]
      · rcases x with ⟨(_ | i) | (_ | j), hxw⟩
        · exact ⟨⟨.inr none, by simp [w]⟩, rfl, by simp [G', G]⟩
        · fin_cases i
          · exact absurd rfl hxw
          · simp [f', f'_val] at hx
        · simp [f', f'_val] at hx
        · exact ⟨⟨.inr none, by simp [w]⟩, rfl, by simp [G', G]⟩
    refine (G'.romanDominationNumber_le_of_isRomanDomination hf').trans_eq ?_
    have hsum := sum_compl_singleton w f'_val
    have h0 : f'_val w = 0 := rfl
    have htot : (∑ x : Option (Fin 2) ⊕ Option (Fin 2), f'_val x) = 3 := by decide
    change ∑ x : ({w}ᶜ : Set _), f'_val x.1 = 3
    omega
  have hbounds := romanDominationNumber_induce_compl_singleton_bounds
    (SimpleGraph.isLeaf_doubleStar_inl_some 2 2 0) (by simp [G, w, v] : G.Adj w v)
  change G'.romanDominationNumber + 1 = G.romanDominationNumber
  change G'.romanDominationNumber ≤ G.romanDominationNumber ∧
    G.romanDominationNumber ≤ G'.romanDominationNumber + 1 at hbounds
  omega

end SingleLeafDeletion

/-! ### 3. Pendant-$P_3$ Deletion (`G'' := G.induce ({w, v}ᶜ)`) and Path Bounds -/

section PendantPathDeletion

/-- Membership of `u` in `{w, v}ᶜ` when `w` is adjacent to `v`, `v` is adjacent to `u`, and
`u ≠ w`. -/
lemma mem_compl_pair_of_adj {V : Type*} {G : SimpleGraph V} {w v u : V}
    (_hwv : G.Adj w v) (hvu : G.Adj v u) (huw : u ≠ w) : u ∈ ({w, v}ᶜ : Set V) := by
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨huw, (G.ne_of_adj hvu).symm⟩

/-- Deleting a pendant $P_3$ pair `(w, v)` adjacent to `u` reduces the degree of `u` by `1` and
leaves every other remaining vertex's degree unchanged. -/
theorem degree_induce_compl_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w v u : V} (hw : G.IsLeaf w)
    (hwv : G.Adj w v) (hvdeg : G.degree v = 2) (hvu : G.Adj v u) (huw : u ≠ w)
    (x : ({w, v}ᶜ : Set V)) :
    (G.induce ({w, v}ᶜ : Set V)).degree x =
      if x.1 = u then G.degree u - 1 else G.degree x.1 := by
  let G'' := G.induce ({w, v}ᶜ : Set V)
  have hxw : x.1 ≠ w := fun h ↦ x.2 (Or.inl h)
  have hxv : x.1 ≠ v := fun h ↦ x.2 (Or.inr h)
  have hmap : (G''.neighborFinset x).map (Function.Embedding.subtype _) =
      (G.neighborFinset x.1).erase v := by
    ext y
    simp only [G'', Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
      Finset.mem_erase, Subtype.exists, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    refine ⟨?_, fun ⟨hyv, hxy⟩ ↦ ?_⟩
    · rintro ⟨a, ⟨_, hav⟩, hxa, rfl⟩; exact ⟨hav, hxa⟩
    · exact ⟨y, ⟨fun h ↦ hxv (hw.eq_of_adj (h ▸ hxy.symm) hwv), hyv⟩, hxy, rfl⟩
  rw [← G''.card_neighborFinset_eq_degree, ← Finset.card_map (Function.Embedding.subtype _), hmap]
  split_ifs with hxu
  · rw [hxu, Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr hvu.symm),
      G.card_neighborFinset_eq_degree]
  · have hnot : v ∉ G.neighborFinset x.1 := by
      rw [SimpleGraph.mem_neighborFinset]
      intro hxv_adj
      rcases (adj_pair_iff_of_degree_two hwv hvdeg hvu huw x.1).mp hxv_adj.symm with h | h
      · exact hxw h
      · exact hxu h
    rw [Finset.erase_eq_of_notMem hnot, G.card_neighborFinset_eq_degree]

/-- Deleting a pendant $P_3$ pair `(w, v)` from a finite tree of order at least `4` yields a
tree. -/
theorem isTree_induce_compl_pair {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) (_hcard : 4 ≤ Fintype.card V) {w v u : V}
    (hw : G.IsLeaf w) (hwv : G.Adj w v) (hvdeg : G.degree v = 2) (hvu : G.Adj v u)
    (huw : u ≠ w) :
    (G.induce ({w, v}ᶜ : Set V)).IsTree := by
  classical
  have hne : Nonempty ({w, v}ᶜ : Set V) := ⟨⟨u, mem_compl_pair_of_adj hwv hvu huw⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, hG.isAcyclic.induce ({w, v}ᶜ : Set V)⟩
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath a.1 b.1
  have haw : a.1 ≠ w := fun h ↦ a.2 (Or.inl h)
  have hav : a.1 ≠ v := fun h ↦ a.2 (Or.inr h)
  have hbw : b.1 ≠ w := fun h ↦ b.2 (Or.inl h)
  have hbv : b.1 ≠ v := fun h ↦ b.2 (Or.inr h)
  have hno_w : w ∉ p.support := notMem_support_of_isLeaf hw hp haw hbw
  have hno_v : v ∉ p.support := by
    intro hv_mem
    obtain ⟨x, y, hxy, hxp, hyp, hvx, hvy⟩ :=
      walk_internal_two_neighbors hp hv_mem hav.symm hbv.symm
    rcases (adj_pair_iff_of_degree_two hwv hvdeg hvu huw x).mp hvx with rfl | rfl <;>
      rcases (adj_pair_iff_of_degree_two hwv hvdeg hvu huw y).mp hvy with rfl | rfl
    · exact hxy rfl
    · exact hno_w hxp
    · exact hno_w hyp
    · exact hxy rfl
  have hmem : ∀ z ∈ p.support, z ∈ ({w, v}ᶜ : Set V) := fun z hz h ↦
    h.elim (fun hzw ↦ hno_w (hzw ▸ hz)) fun hzv ↦ hno_v (hzv ▸ hz)
  exact ⟨(p.induce ({w, v}ᶜ : Set V) hmem).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩

/-- Exact $ABC$-index difference `ABC(G) - ABC(G - {w, v})` when deleting a pendant $P_3$ pair
`(w, v)` adjacent to `u`. -/
theorem abcIndex_eq_add_sqrt_two_add_sum_edgeShift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w v u : V} (hw : G.IsLeaf w)
    (hwv : G.Adj w v) (hvdeg : G.degree v = 2) (hvu : G.Adj v u) (huw : u ≠ w) :
    G.abcIndex - (G.induce ({w, v}ᶜ : Set V)).abcIndex =
      Real.sqrt 2 +
        ∑ x ∈ (G.induce ({w, v}ᶜ : Set V)).neighborFinset
          ⟨u, mem_compl_pair_of_adj hwv hvu huw⟩,
          (SimpleGraph.abcWeight (G.degree u) (G.degree x.1) -
            SimpleGraph.abcWeight (G.degree u - 1) (G.degree x.1)) := by
  let G'' := G.induce ({w, v}ᶜ : Set V)
  have hu_mem : u ∈ ({w, v}ᶜ : Set V) := mem_compl_pair_of_adj hwv hvu huw
  have hdeg_w : G.degree w = 1 := SimpleGraph.isLeaf_iff_degree_eq_one.mp hw
  have hdeg_u_pos : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr hvu.symm⟩
  have hdeg_u'' : G''.degree ⟨u, hu_mem⟩ = G.degree u - 1 := by
    rw [degree_induce_compl_pair hw hwv hvdeg hvu huw, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hcast_u : ((G.degree u - 1 : ℕ) : ℝ) = (G.degree u : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hdeg_u_pos
  obtain ⟨hedges, hwv_not, hvu_not⟩ := edgeFinset_eq_insert_compl_pair hw hwv hvdeg hvu huw
  rw [SimpleGraph.abcIndex_eq_sum_edgeFinset, SimpleGraph.abcIndex_eq_sum_edgeFinset, hedges,
    Finset.sum_insert hwv_not, Finset.sum_insert hvu_not, Finset.sum_map]
  have hw_edge1 :
      Sym2.lift ⟨fun a b ↦ SimpleGraph.abcWeight (G.degree a) (G.degree b),
        fun _ _ ↦ SimpleGraph.abcWeight_comm _ _⟩ s(w, v) = 1 / Real.sqrt 2 := by
    simp only [Sym2.lift_mk, hdeg_w, hvdeg, SimpleGraph.abcWeight_def, Nat.cast_one, Nat.cast_ofNat]
    rw [show ((1 : ℝ) + 2 - 2) / (1 * 2) = 1 / 2 by norm_num, Real.sqrt_div zero_le_one,
      Real.sqrt_one]
  have hw_edge2 :
      Sym2.lift ⟨fun a b ↦ SimpleGraph.abcWeight (G.degree a) (G.degree b),
        fun _ _ ↦ SimpleGraph.abcWeight_comm _ _⟩ s(v, u) = 1 / Real.sqrt 2 := by
    simp only [Sym2.lift_mk, hvdeg, SimpleGraph.abcWeight_def, Nat.cast_ofNat]
    have hu_ne : (G.degree u : ℝ) ≠ 0 := by positivity
    have hfrac : (2 + (G.degree u : ℝ) - 2) / (2 * (G.degree u : ℝ)) = 1 / 2 := by
      field_simp [hu_ne]; ring
    rw [hfrac, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsqrt2 : 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = Real.sqrt 2 := by
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2]; norm_num
  have hdiff_sum := sum_abc_induce_sub_of_single_vertex ({w, v}ᶜ : Set V) ⟨u, hu_mem⟩ fun x hxu ↦ by
    rw [degree_induce_compl_pair hw hwv hvdeg hvu huw,
      ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.ext h) hxu)]
  have hrhs :
      ∑ x ∈ G''.neighborFinset ⟨u, hu_mem⟩,
        (SimpleGraph.abcWeight (G.degree u) (G.degree x.1) -
          SimpleGraph.abcWeight (G''.degree ⟨u, hu_mem⟩) (G''.degree x)) =
      ∑ x ∈ G''.neighborFinset ⟨u, hu_mem⟩,
        (SimpleGraph.abcWeight (G.degree u) (G.degree x.1) -
          SimpleGraph.abcWeight (G.degree u - 1) (G.degree x.1)) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxu : x ≠ ⟨u, hu_mem⟩ := (G''.ne_of_adj ((G''.mem_neighborFinset _ _).mp hx)).symm
    have hdeg_x : G''.degree x = G.degree x.1 := by
      rw [degree_induce_compl_pair hw hwv hvdeg hvu huw,
        ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.ext h) hxu)]
    rw [hdeg_u'', hdeg_x, hcast_u]
  linarith

/-- Deleting a pendant $P_3$ pair `(w, v)` satisfies
`γ_R(G - {w, v}) + 1 ≤ γ_R(G) ≤ γ_R(G - {w, v}) + 2`. -/
theorem romanDominationNumber_induce_compl_pair_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w v u : V} (hw : G.IsLeaf w) (hwv : G.Adj w v)
    (hvdeg : G.degree v = 2) (hvu : G.Adj v u) (huw : u ≠ w) :
    (G.induce ({w, v}ᶜ : Set V)).romanDominationNumber + 1 ≤ G.romanDominationNumber ∧
      G.romanDominationNumber ≤ (G.induce ({w, v}ᶜ : Set V)).romanDominationNumber + 2 := by
  classical
  let G'' := G.induce ({w, v}ᶜ : Set V)
  have hu_mem : u ∈ ({w, v}ᶜ : Set V) := mem_compl_pair_of_adj hwv hvu huw
  have hwv_ne : w ≠ v := G.ne_of_adj hwv
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf, hwt⟩ := G.exists_isRomanDomination_sum_eq_romanDominationNumber
    rw [← hwt, sum_compl_pair hwv_ne f]
    have hwv_ge1 : 1 ≤ f w + f v := by
      by_cases hfw0 : f w = 0
      · obtain ⟨y, hfy, hwy⟩ := hf.exists_adj_eq_two hfw0
        have hfv : f v = 2 := (hw.eq_of_adj hwy hwv) ▸ hfy
        omega
      · omega
    let f'' : ({w, v}ᶜ : Set V) → ℕ := fun x ↦
      if x.1 = u ∧ f v = 2 then (if f u = 0 then 1 else 2) else f x.1
    have hf'' : G''.IsRomanDomination f'' := by
      refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
      · dsimp only [f'']; split_ifs
        · exact Nat.le_succ 1
        · exact le_rfl
        · exact hf.le_two x.1
      · have hxu_not_dom : ¬ (x.1 = u ∧ f v = 2) := by
          rintro ⟨hx_eq, hfv2⟩
          by_cases hfu0 : f u = 0 <;> simp [f'', hx_eq, hfv2, hfu0] at hx
        obtain ⟨y, hfy, hxy⟩ := hf.exists_adj_eq_two (by simpa [f'', hxu_not_dom] using hx)
        have hyw : y ≠ w := fun h ↦ x.2 (Or.inr (hw.eq_of_adj (h ▸ hxy.symm) hwv))
        have hyv : y ≠ v := by
          intro h; subst h
          rcases (adj_pair_iff_of_degree_two hwv hvdeg hvu huw x.1).mp hxy.symm with hxw | hxu
          · exact x.2 (Or.inl hxw)
          · exact hxu_not_dom ⟨hxu, hfy⟩
        refine ⟨⟨y, fun h ↦ h.elim hyw hyv⟩, ?_, hxy⟩
        by_cases hyu : y = u
        · subst hyu; by_cases hfv2 : f v = 2 <;> simp [f'', hfv2, hfy]
        · simp [f'', hyu, hfy]
    refine (Nat.add_le_add_right
      (G''.romanDominationNumber_le_of_isRomanDomination hf'') 1).trans ?_
    by_cases hfv2 : f v = 2
    · by_cases hfu0 : f u = 0
      · have hsum_eq := sum_subtype_replace ({w, v}ᶜ : Set V) hu_mem f'' (fun x ↦ f x.1) (f u) 1
          fun x ↦ by by_cases hxu : x.1 = u <;> simp [f'', hxu, hfv2, hfu0]
        omega
      · have hsum_eq := sum_subtype_replace ({w, v}ᶜ : Set V) hu_mem f'' (fun x ↦ f x.1) (f u) 2
          fun x ↦ by by_cases hxu : x.1 = u <;> simp [f'', hxu, hfv2, hfu0, Nat.add_comm]
        omega
    · have hpt : ∀ x : ({w, v}ᶜ : Set V), f'' x = f x.1 := fun x ↦ by simp [f'', hfv2]
      simp only [hpt]; omega
  · obtain ⟨f'', hf'', hwt⟩ := G''.exists_isRomanDomination_sum_eq_romanDominationNumber
    rw [← hwt]
    let f : V → ℕ := fun x ↦
      if x = w then 0 else if x = v then 2 else if h : x ∈ ({w, v}ᶜ : Set V) then f'' ⟨x, h⟩ else 0
    have hf : G.IsRomanDomination f := by
      refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
      · dsimp only [f]; split_ifs
        · exact Nat.zero_le _
        · exact le_rfl
        · exact hf''.le_two _
        · exact Nat.zero_le _
      · by_cases hxw : x = w
        · exact ⟨v, by simp [f, hwv_ne.symm], hxw ▸ hwv⟩
        · by_cases hxv : x = v
          · simp [f, hxv, hwv_ne.symm] at hx
          · have hx_mem : x ∈ ({w, v}ᶜ : Set V) := fun h ↦ h.elim hxw hxv
            obtain ⟨y'', hfy'', hxy''⟩ :=
              hf''.exists_adj_eq_two (by simpa [f, hxw, hxv, hx_mem] using hx)
            have hyw : y''.1 ≠ w := fun h ↦ y''.2 (Or.inl h)
            have hyv : y''.1 ≠ v := fun h ↦ y''.2 (Or.inr h)
            exact ⟨y''.1, by simp [f, hyw, hyv, hfy''], hxy''⟩
    refine (G.romanDominationNumber_le_of_isRomanDomination hf).trans ?_
    rw [sum_compl_pair hwv_ne f]
    have hfw0 : f w = 0 := by simp [f]
    have hfv2 : f v = 2 := by simp [f, hwv_ne.symm]
    have hrest : ∀ x : ({w, v}ᶜ : Set V), f x.1 = f'' x := fun x ↦ by
      have hxw : x.1 ≠ w := fun h ↦ x.2 (Or.inl h)
      have hxv : x.1 ≠ v := fun h ↦ x.2 (Or.inr h)
      simp [f, hxw, hxv]
    simp only [hfw0, hfv2, hrest]; omega

/-- Any graph containing a $P_3$ path `v - u - z` satisfies `γ_R(G) ≤ |V| - 1` (achieved by
assigning `2` to `u`, `0` to `v` and `z`, and `1` elsewhere). -/
theorem romanDominationNumber_le_card_sub_one_of_path3 {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v u z : V} (hvu : G.Adj v u) (huz : G.Adj u z) (hvz : v ≠ z) :
    G.romanDominationNumber ≤ Fintype.card V - 1 := by
  classical
  have huv : u ≠ v := (G.ne_of_adj hvu).symm
  have huz_ne : u ≠ z := G.ne_of_adj huz
  let f : V → ℕ := fun x ↦ if x = u then 2 else if x = v ∨ x = z then 0 else 1
  have hf : G.IsRomanDomination f := by
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only [f]; split_ifs <;> omega
    · have hxu : x ≠ u := fun h ↦ by simp [f, h] at hx
      have hxvz : x = v ∨ x = z := by by_contra h; simp [f, hxu, h] at hx
      rcases hxvz with rfl | rfl <;> [exact ⟨u, by simp [f], hvu⟩; exact ⟨u, by simp [f], huz.symm⟩]
  refine (G.romanDominationNumber_le_of_isRomanDomination hf).trans ?_
  have hsum :
      (∑ x : V, f x) + (∑ x : V, if x = v then 1 else 0) +
        (∑ x : V, if x = z then 1 else 0) =
      (∑ _ : V, 1) + (∑ x : V, if x = u then 1 else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxu : x = u; · simp [f, hxu, huv, huz_ne]
    by_cases hxv : x = v; · simp [f, hxv, huv.symm, hvz]
    by_cases hxz : x = z; · simp [f, hxz, huz_ne.symm, hvz.symm]
    simp [f, hxu, hxv, hxz]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] at hsum
  omega

/-- Any graph containing a $P_4$ path `w - v - u - z` satisfies `γ_R(G) ≤ |V| - 1` (achieved by
assigning `2` to `u`, `0` to `v` and `z`, and `1` elsewhere; note that `pathGraph 4` has
`γ_R(P_4) = 3 = |V| - 1`). -/
theorem romanDominationNumber_le_card_sub_one_of_path4 {V : Type*} [Fintype V]
    {G : SimpleGraph V} {w v u z : V} (_hwv : G.Adj w v) (hvu : G.Adj v u)
    (huz : G.Adj u z) (_hwu : w ≠ u) (_hwz : w ≠ z) (hvz : v ≠ z) :
    G.romanDominationNumber ≤ Fintype.card V - 1 :=
  romanDominationNumber_le_card_sub_one_of_path3 hvu huz hvz

/-- Any graph containing two vertex-disjoint $P_3$ paths `v₁ - u₁ - z₁` and `v₂ - u₂ - z₂`
satisfies `γ_R(G) ≤ |V| - 2` (achieved by assigning `2` to `u₁, u₂`, `0` to `v₁, z₁, v₂, z₂`,
and `1` elsewhere). -/
theorem romanDominationNumber_le_card_sub_two_of_disjoint_path3 {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v₁ u₁ z₁ v₂ u₂ z₂ : V} (hvu₁ : G.Adj v₁ u₁) (huz₁ : G.Adj u₁ z₁)
    (hvz₁ : v₁ ≠ z₁) (hvu₂ : G.Adj v₂ u₂) (huz₂ : G.Adj u₂ z₂) (hvz₂ : v₂ ≠ z₂)
    (hv₁₂ : v₁ ≠ v₂) (hv₁u₂ : v₁ ≠ u₂) (hv₁z₂ : v₁ ≠ z₂)
    (hu₁v₂ : u₁ ≠ v₂) (hu₁₂ : u₁ ≠ u₂) (hu₁z₂ : u₁ ≠ z₂)
    (hz₁v₂ : z₁ ≠ v₂) (hz₁u₂ : z₁ ≠ u₂) (hz₁₂ : z₁ ≠ z₂) :
    G.romanDominationNumber ≤ Fintype.card V - 2 := by
  classical
  have huv₁ : u₁ ≠ v₁ := (G.ne_of_adj hvu₁).symm
  have huz₁_ne : u₁ ≠ z₁ := G.ne_of_adj huz₁
  have huv₂ : u₂ ≠ v₂ := (G.ne_of_adj hvu₂).symm
  have huz₂_ne : u₂ ≠ z₂ := G.ne_of_adj huz₂
  let f : V → ℕ := fun x ↦
    if x = u₁ ∨ x = u₂ then 2
    else if x = v₁ ∨ x = z₁ ∨ x = v₂ ∨ x = z₂ then 0
    else 1
  have hf : G.IsRomanDomination f := by
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only [f]; split_ifs <;> omega
    · have hxu : ¬ (x = u₁ ∨ x = u₂) := fun h ↦ by simp [f, h] at hx
      have hxz : x = v₁ ∨ x = z₁ ∨ x = v₂ ∨ x = z₂ := by by_contra h; simp [f, hxu, h] at hx
      rcases hxz with rfl | rfl | rfl | rfl
      · exact ⟨u₁, by simp [f], hvu₁⟩
      · exact ⟨u₁, by simp [f], huz₁.symm⟩
      · exact ⟨u₂, by simp [f], hvu₂⟩
      · exact ⟨u₂, by simp [f], huz₂.symm⟩
  refine (G.romanDominationNumber_le_of_isRomanDomination hf).trans ?_
  have hsum :
      (∑ x : V, f x) + (∑ x : V, if x = v₁ then 1 else 0) +
        (∑ x : V, if x = z₁ then 1 else 0) + (∑ x : V, if x = v₂ then 1 else 0) +
        (∑ x : V, if x = z₂ then 1 else 0) =
      (∑ _ : V, 1) + (∑ x : V, if x = u₁ then 1 else 0) +
        (∑ x : V, if x = u₂ then 1 else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h1 : x = u₁; · simp [f, h1, huv₁, huz₁_ne, hu₁v₂, hu₁₂, hu₁z₂]
    by_cases h2 : x = u₂; · simp [f, h2, hv₁u₂.symm, hz₁u₂.symm, huv₂, huz₂_ne, hu₁₂.symm]
    by_cases h3 : x = v₁; · simp [f, h3, huv₁.symm, hvz₁, hv₁₂, hv₁u₂, hv₁z₂]
    by_cases h4 : x = z₁; · simp [f, h4, huz₁_ne.symm, hvz₁.symm, hz₁v₂, hz₁u₂, hz₁₂]
    by_cases h5 : x = v₂; · simp [f, h5, hv₁₂.symm, hz₁v₂.symm, huv₂.symm, hvz₂, hu₁v₂.symm]
    by_cases h6 : x = z₂; · simp [f, h6, hv₁z₂.symm, hz₁₂.symm, huz₂_ne.symm, hvz₂.symm, hu₁z₂.symm]
    simp [f, h1, h2, h3, h4, h5, h6]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] at hsum
  omega

end PendantPathDeletion

end Papers.arxiv_2411_11850
