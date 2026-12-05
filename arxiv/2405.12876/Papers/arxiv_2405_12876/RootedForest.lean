module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Böhm, Zachary Friggstad, Tobias
   Mömke, Joachim Spoerhase, "Approximating Traveling Salesman Problems Using a Bridge Lemma",
   arXiv:2405.12876, https://arxiv.org/abs/2405.12876. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12876.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Undirected $T$-Rooted Spanning Forests and Lemma 1 (`lem:mcsf`)

Existence, cycle-property characterization (Lemma 1 / `lem:mcsf`, `main.tex:204-207`), and
optimal $(T \cup S)$-rooted subforest extraction for $T$-rooted spanning forests in finite
undirected graphs.

## Main results

- `exists_isRootedSpanningForest`, `exists_isMinRootedSpanningForest`: existence of a $T$-rooted
  spanning forest and a minimum-cost $T$-rooted spanning forest whenever every vertex is reachable
  from `T`.
- `isMinRootedSpanningForest_iff_cycle_property`: Lemma 1 (`lem:mcsf`), characterizing
  minimum-cost $T$-rooted spanning forests by the path-maximality condition on non-forest edges.
- `exists_minRootedSubforest`: inside any minimum-cost $T$-rooted spanning forest `F`, there
  exists a subforest `F_S ≤ F` that is a minimum-cost $(T \cup S)$-rooted spanning forest of `G`.
- `drop_nonneg`: nonnegativity of $\mathrm{drop}_T(S) = c_T - c_{T \cup S}$.
-/

public section

namespace Papers.arxiv_2405_12876

open scoped BigOperators

section BasicAPI

variable {V : Type*} {G F : SimpleGraph V} {T : Finset V}

/-- The unique terminal in `T` lying in the connected component of `v` in a `T`-rooted spanning
forest `F`. -/
noncomputable def terminalOf (hF : IsRootedSpanningForest G T F) (v : V) : V :=
  (hF.existsUnique_terminal v).choose

theorem terminalOf_mem (hF : IsRootedSpanningForest G T F) (v : V) :
    terminalOf hF v ∈ T :=
  (hF.existsUnique_terminal v).choose_spec.1.1

theorem reachable_terminalOf (hF : IsRootedSpanningForest G T F) (v : V) :
    F.Reachable v (terminalOf hF v) :=
  (hF.existsUnique_terminal v).choose_spec.1.2

theorem terminalOf_eq_of_mem_of_reachable (hF : IsRootedSpanningForest G T F) {v t : V}
    (ht : t ∈ T) (hr : F.Reachable v t) : t = terminalOf hF v :=
  (hF.existsUnique_terminal v).choose_spec.2 t ⟨ht, hr⟩

theorem terminalOf_of_mem (hF : IsRootedSpanningForest G T F) {t : V} (ht : t ∈ T) :
    terminalOf hF t = t :=
  (terminalOf_eq_of_mem_of_reachable hF ht SimpleGraph.Reachable.rfl).symm

theorem terminalOf_eq_iff (hF : IsRootedSpanningForest G T F) {u v : V} :
    terminalOf hF u = terminalOf hF v ↔ F.Reachable u v := by
  constructor
  · intro h
    exact (reachable_terminalOf hF u).trans (h ▸ (reachable_terminalOf hF v).symm)
  · intro huv
    exact terminalOf_eq_of_mem_of_reachable hF (terminalOf_mem hF u)
      (huv.symm.trans (reachable_terminalOf hF u))

theorem eq_of_mem_of_reachable (hF : IsRootedSpanningForest G T F) {t₁ t₂ : V}
    (h₁ : t₁ ∈ T) (h₂ : t₂ ∈ T) (hr : F.Reachable t₁ t₂) : t₁ = t₂ := by
  rw [← terminalOf_of_mem hF h₁, ← terminalOf_of_mem hF h₂]
  exact (terminalOf_eq_iff hF).2 hr

/-- Every `T`-rooted spanning forest on a finite vertex set has exactly `|V| - |T|` edges
(`#F.edgeFinset + #T = Fintype.card V`). -/
theorem card_edgeFinset_add_card_terminals [Fintype V] (hF : IsRootedSpanningForest G T F) :
    by classical exact F.edgeFinset.card + T.card = Fintype.card V := by
  classical
  have h1 := hF.acyclic.ncard_edgeSet_add_card_connectedComponent
  have h_edge : F.edgeSet.ncard = F.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have h_comp : Nat.card F.ConnectedComponent = T.card := by
    have e : F.ConnectedComponent ≃ { t // t ∈ T } :=
      { toFun := fun C ↦ ⟨terminalOf hF C.out, terminalOf_mem hF C.out⟩
        invFun := fun t ↦ F.connectedComponentMk t.1
        left_inv := fun C ↦ by
          have hr : F.Reachable C.out (terminalOf hF C.out) := reachable_terminalOf hF C.out
          exact (SimpleGraph.ConnectedComponent.sound hr.symm).trans C.out_eq
        right_inv := fun t ↦ by
          apply Subtype.ext
          have hr : F.Reachable (F.connectedComponentMk t.1).out t.1 :=
            SimpleGraph.ConnectedComponent.exact (F.connectedComponentMk t.1).out_eq
          exact (terminalOf_eq_of_mem_of_reachable hF t.2 hr).symm }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [h_edge, h_comp, Nat.card_eq_fintype_card] at h1
  exact h1

end BasicAPI

section ReachabilityAndSwaps

variable {V : Type*}

private theorem edge_adj_of_ne {u v : V} (huv : u ≠ v) : (SimpleGraph.edge u v).Adj u v :=
  (SimpleGraph.edge_adj u v u v).2 ⟨Or.inl ⟨rfl, rfl⟩, huv⟩

private theorem reachable_sup_edge_iff {F : SimpleGraph V} {u v x y : V} :
    (F ⊔ SimpleGraph.edge u v).Reachable x y ↔
      F.Reachable x y ∨
        (F.Reachable x u ∧ F.Reachable v y) ∨
        (F.Reachable x v ∧ F.Reachable u y) := by
  constructor
  · intro ⟨w⟩
    induction w with
    | nil => exact Or.inl SimpleGraph.Reachable.rfl
    | @cons a b c hab w ih =>
      have hab' : F.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
        simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab
        rcases hab with h | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
      rcases hab' with hF | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hF.reachable.trans h)
        · exact Or.inr (Or.inl ⟨hF.reachable.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hF.reachable.trans h1, h2⟩)
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.rfl, h⟩)
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.rfl, h2⟩)
        · exact Or.inl h2
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.rfl, h⟩)
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.rfl, h2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono le_sup_left
    · by_cases huv : u = v
      · subst huv; exact (h1.trans h2).mono le_sup_left
      · exact (h1.mono le_sup_left).trans
          ((SimpleGraph.Adj.reachable (Or.inr (edge_adj_of_ne huv))).trans (h2.mono le_sup_left))
    · by_cases huv : u = v
      · subst huv; exact (h1.trans h2).mono le_sup_left
      · exact (h1.mono le_sup_left).trans
          ((SimpleGraph.Adj.reachable (Or.inr (edge_adj_of_ne huv).symm)).trans
            (h2.mono le_sup_left))

/-- Deleting an edge `s(a, b)` of a forest `F` splits the component of `a` and `b` into vertices
still reachable from `a` and vertices still reachable from `b`. -/
private theorem reachable_deleteEdge_or {F : SimpleGraph V} {a b x : V}
    (hreach : F.Reachable x a) :
    (F.deleteEdges {s(a, b)}).Reachable x a ∨ (F.deleteEdges {s(a, b)}).Reachable x b := by
  obtain ⟨w⟩ := hreach
  have haux : ∀ {u v : V} (p : F.Walk u v), v = a →
      (F.deleteEdges {s(a, b)}).Reachable u a ∨ (F.deleteEdges {s(a, b)}).Reachable u b := by
    intro u v p
    induction p with
    | nil => rintro rfl; exact Or.inl SimpleGraph.Reachable.rfl
    | @cons x₁ y₁ z₁ hxy p ih =>
      intro hz
      by_cases he : s(x₁, y₁) = s(a, b)
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl SimpleGraph.Reachable.rfl
        · exact Or.inr SimpleGraph.Reachable.rfl
      · have hadj : (F.deleteEdges {s(a, b)}).Adj x₁ y₁ :=
          SimpleGraph.deleteEdges_adj.2 ⟨hxy, by simp [he]⟩
        rcases ih hz with h | h
        · exact Or.inl (hadj.reachable.trans h)
        · exact Or.inr (hadj.reachable.trans h)
  exact haux w rfl

/-- Deleting an edge lying on the unique path between `u` and `v` in an acyclic graph disconnects
`u` and `v`. -/
private theorem not_reachable_deleteEdge_of_mem_path {H : SimpleGraph V} (hacyc : H.IsAcyclic)
    {u v a b : V} (p : H.Walk u v) (hp : p.IsPath) (he : s(a, b) ∈ p.edges) :
    ¬ (H.deleteEdges {s(a, b)}).Reachable u v := by
  classical
  intro ⟨q⟩
  let hle := SimpleGraph.deleteEdges_le (G := H) {s(a, b)}
  let qH : H.Walk u v := q.mapLe hle
  have hq_not : s(a, b) ∉ qH.edges := by
    intro hm
    have hmap : qH.edges = q.edges := by
      change (q.map (SimpleGraph.Hom.ofLE hle)).edges = q.edges
      rw [SimpleGraph.Walk.edges_map]
      simp
    rw [hmap] at hm
    exact (SimpleGraph.deleteEdges_adj.1 (q.adj_of_mem_edges hm)).2 (Set.mem_singleton _)
  have hp_eq : (⟨p, hp⟩ : H.Path u v) = qH.toPath :=
    (hacyc.subsingleton_path u v).elim _ _
  have hmem_toPath : s(a, b) ∈ qH.toPath.1.edges := by
    have := congrArg (fun x : H.Path u v ↦ x.1.edges) hp_eq
    exact this ▸ he
  exact hq_not (SimpleGraph.Walk.edges_toPath_subset_edges qH hmem_toPath)

/-- Deleting an edge `s(a, b)` of a forest `F` separates `a` from `b`. -/
private theorem not_reachable_deleteEdge_of_isAcyclic {F : SimpleGraph V} (hacyc : F.IsAcyclic)
    {a b : V} (hab : F.Adj a b) : ¬ (F.deleteEdges {s(a, b)}).Reachable a b := by
  have hb : F.IsBridge s(a, b) := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hacyc hab
  exact SimpleGraph.isBridge_iff.1 hb

/-- In a `T`-rooted spanning forest `F`, deleting any edge `e = s(a, b)` of `F` disconnects `a`
and `b`, and exactly one of `a, b` remains connected to a terminal of `T` in `F \ {e}`. -/
private theorem deleteEdge_splits_terminal {G F : SimpleGraph V} {T : Finset V}
    (hF : IsRootedSpanningForest G T F) {a b : V} (hab : F.Adj a b) :
    let F' := F.deleteEdges {s(a, b)}
    ¬ F'.Reachable a b ∧
    ((∃ t ∈ T, F'.Reachable a t) ↔ ¬ (∃ t ∈ T, F'.Reachable b t)) ∧
    ∀ x : V, (∃ t ∈ T, F'.Reachable x t) ∨ F'.Reachable x a ∨ F'.Reachable x b := by
  intro F'
  have hsep : ¬ F'.Reachable a b := not_reachable_deleteEdge_of_isAcyclic hF.acyclic hab
  have hta : F.Reachable a (terminalOf hF a) := reachable_terminalOf hF a
  have hsplit_t : F'.Reachable (terminalOf hF a) a ∨ F'.Reachable (terminalOf hF a) b :=
    reachable_deleteEdge_or hta.symm
  refine ⟨hsep, ?_, ?_⟩
  · constructor
    · rintro ⟨t₁, ht₁, h1⟩ ⟨t₂, ht₂, h2⟩
      have h1F : F.Reachable a t₁ := h1.mono (SimpleGraph.deleteEdges_le _)
      have h2F : F.Reachable b t₂ := h2.mono (SimpleGraph.deleteEdges_le _)
      have heq : t₁ = t₂ :=
        eq_of_mem_of_reachable hF ht₁ ht₂ (h1F.symm.trans (hab.reachable.trans h2F))
      subst heq
      exact hsep (h1.trans h2.symm)
    · intro hnot
      rcases hsplit_t with h | h
      · exact ⟨terminalOf hF a, terminalOf_mem hF a, h.symm⟩
      · exact (hnot ⟨terminalOf hF a, terminalOf_mem hF a, h.symm⟩).elim
  · intro x
    by_cases hxa : F.Reachable x a
    · exact Or.inr (reachable_deleteEdge_or hxa)
    · left
      refine ⟨terminalOf hF x, terminalOf_mem hF x, ?_⟩
      obtain ⟨w⟩ := reachable_terminalOf hF x
      refine (SimpleGraph.reachable_deleteEdges_iff_exists_walk).2 ⟨w, fun hmem ↦ ?_⟩
      have hxa' : F.Reachable x a :=
        w.reachable_of_mem_support (SimpleGraph.Walk.start_mem_support w)
          (SimpleGraph.Walk.fst_mem_support_of_mem_edges w hmem)
      exact hxa hxa'

/-- Replacing an edge `e' = s(a, b)` of a `T`-rooted spanning forest `F` by an edge `s(u, v)` of
`G` that reconnects the separated endpoints yields another `T`-rooted spanning forest. -/
private theorem isRootedSpanningForest_swap {G F : SimpleGraph V} {T : Finset V}
    (hF : IsRootedSpanningForest G T F) {a b u v : V} (hab : F.Adj a b) (huvG : G.Adj u v)
    (hnot_reach : ¬ (F.deleteEdges {s(a, b)}).Reachable u v)
    (hdiff_term : ¬ ((∃ t ∈ T, (F.deleteEdges {s(a, b)}).Reachable u t) ∧
      (∃ t ∈ T, (F.deleteEdges {s(a, b)}).Reachable v t))) :
    IsRootedSpanningForest G T (F.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge u v) := by
  set F' := F.deleteEdges {s(a, b)}
  have hF'le : F' ≤ F := SimpleGraph.deleteEdges_le _
  have hF'acyc : F'.IsAcyclic := hF.acyclic.anti hF'le
  have hnew_acyc : (F' ⊔ SimpleGraph.edge u v).IsAcyclic :=
    hF'acyc.sup_edge_of_not_reachable hnot_reach
  have hnew_le : F' ⊔ SimpleGraph.edge u v ≤ G := by
    refine sup_le (hF'le.trans hF.le) ?_
    intro x y hxy
    rw [SimpleGraph.edge_adj] at hxy
    rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huvG
    · exact huvG.symm
  obtain ⟨_, hiff, hcov⟩ := deleteEdge_splits_terminal hF hab
  have hex_uniq : ∀ x : V, ∃! t, t ∈ T ∧ (F' ⊔ SimpleGraph.edge u v).Reachable x t := by
    have h_no_two : ∀ t₁ ∈ T, ∀ t₂ ∈ T,
        (F' ⊔ SimpleGraph.edge u v).Reachable t₁ t₂ → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ hr
      rcases reachable_sup_edge_iff.1 hr with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact eq_of_mem_of_reachable hF ht₁ ht₂ (h1.mono hF'le)
      · exact (hdiff_term ⟨⟨t₁, ht₁, h1.symm⟩, ⟨t₂, ht₂, h2⟩⟩).elim
      · exact (hdiff_term ⟨⟨t₂, ht₂, h2⟩, ⟨t₁, ht₁, h1.symm⟩⟩).elim
    have h_uv_one_term : (∃ t ∈ T, F'.Reachable u t) ∨ (∃ t ∈ T, F'.Reachable v t) := by
      by_contra hnone
      push Not at hnone
      rcases hnone with ⟨hu_none, hv_none⟩
      have hu_ab : F'.Reachable u a ∨ F'.Reachable u b :=
        (hcov u).resolve_left fun ⟨t, ht, h⟩ ↦ hu_none t ht h
      have hv_ab : F'.Reachable v a ∨ F'.Reachable v b :=
        (hcov v).resolve_left fun ⟨t, ht, h⟩ ↦ hv_none t ht h
      by_cases ha_term : ∃ t ∈ T, F'.Reachable a t
      · obtain ⟨t, ht, hat⟩ := ha_term
        have hub : F'.Reachable u b := hu_ab.resolve_left fun hua ↦ hu_none t ht (hua.trans hat)
        have hvb : F'.Reachable v b := hv_ab.resolve_left fun hva ↦ hv_none t ht (hva.trans hat)
        exact hnot_reach (hub.trans hvb.symm)
      · have hb_term : ∃ t ∈ T, F'.Reachable b t := by
          by_contra hb; exact ha_term (hiff.2 hb)
        obtain ⟨t, ht, hbt⟩ := hb_term
        have hua : F'.Reachable u a := hu_ab.resolve_right fun hub ↦ hu_none t ht (hub.trans hbt)
        have hva : F'.Reachable v a := hv_ab.resolve_right fun hvb ↦ hv_none t ht (hvb.trans hbt)
        exact hnot_reach (hua.trans hva.symm)
    have h_a_reach : ∃ t ∈ T, (F' ⊔ SimpleGraph.edge u v).Reachable a t := by
      by_cases ha : ∃ t ∈ T, F'.Reachable a t
      · obtain ⟨t, ht, h⟩ := ha; exact ⟨t, ht, h.mono le_sup_left⟩
      · have hb : ∃ t ∈ T, F'.Reachable b t := by by_contra h; exact ha (hiff.2 h)
        rcases h_uv_one_term with ⟨tu, htu, hut⟩ | ⟨tv, htv, hvt⟩
        · have hv_no : ¬ ∃ t ∈ T, F'.Reachable v t := fun hv ↦ hdiff_term ⟨⟨tu, htu, hut⟩, hv⟩
          have hva : F'.Reachable v a := by
            rcases (hcov v).resolve_left hv_no with h | h
            · exact h
            · obtain ⟨tb, htb, hbt⟩ := hb; exact (hv_no ⟨tb, htb, h.trans hbt⟩).elim
          exact ⟨tu, htu, reachable_sup_edge_iff.2 (Or.inr (Or.inr ⟨hva.symm, hut⟩))⟩
        · have hu_no : ¬ ∃ t ∈ T, F'.Reachable u t := fun hu ↦ hdiff_term ⟨hu, ⟨tv, htv, hvt⟩⟩
          have hua : F'.Reachable u a := by
            rcases (hcov u).resolve_left hu_no with h | h
            · exact h
            · obtain ⟨tb, htb, hbt⟩ := hb; exact (hu_no ⟨tb, htb, h.trans hbt⟩).elim
          exact ⟨tv, htv, reachable_sup_edge_iff.2 (Or.inr (Or.inl ⟨hua.symm, hvt⟩))⟩
    have h_b_reach : ∃ t ∈ T, (F' ⊔ SimpleGraph.edge u v).Reachable b t := by
      by_cases hb : ∃ t ∈ T, F'.Reachable b t
      · obtain ⟨t, ht, h⟩ := hb; exact ⟨t, ht, h.mono le_sup_left⟩
      · have ha : ∃ t ∈ T, F'.Reachable a t := hiff.2 hb
        rcases h_uv_one_term with ⟨tu, htu, hut⟩ | ⟨tv, htv, hvt⟩
        · have hv_no : ¬ ∃ t ∈ T, F'.Reachable v t := fun hv ↦ hdiff_term ⟨⟨tu, htu, hut⟩, hv⟩
          have hvb : F'.Reachable v b := by
            rcases (hcov v).resolve_left hv_no with h | h
            · obtain ⟨ta, hta, hat⟩ := ha; exact (hv_no ⟨ta, hta, h.trans hat⟩).elim
            · exact h
          exact ⟨tu, htu, reachable_sup_edge_iff.2 (Or.inr (Or.inr ⟨hvb.symm, hut⟩))⟩
        · have hu_no : ¬ ∃ t ∈ T, F'.Reachable u t := fun hu ↦ hdiff_term ⟨hu, ⟨tv, htv, hvt⟩⟩
          have hub : F'.Reachable u b := by
            rcases (hcov u).resolve_left hu_no with h | h
            · obtain ⟨ta, hta, hat⟩ := ha; exact (hu_no ⟨ta, hta, h.trans hat⟩).elim
            · exact h
          exact ⟨tv, htv, reachable_sup_edge_iff.2 (Or.inr (Or.inl ⟨hub.symm, hvt⟩))⟩
    intro x
    have hex : ∃ t ∈ T, (F' ⊔ SimpleGraph.edge u v).Reachable x t := by
      rcases hcov x with ⟨t, ht, h⟩ | h | h
      · exact ⟨t, ht, h.mono le_sup_left⟩
      · obtain ⟨t, ht, hat⟩ := h_a_reach
        exact ⟨t, ht, (h.mono le_sup_left).trans hat⟩
      · obtain ⟨t, ht, hbt⟩ := h_b_reach
        exact ⟨t, ht, (h.mono le_sup_left).trans hbt⟩
    obtain ⟨t, ht, hxt⟩ := hex
    exact ⟨t, ⟨ht, hxt⟩, fun t' ⟨ht', hxt'⟩ ↦ h_no_two t' ht' t ht (hxt'.symm.trans hxt)⟩
  exact ⟨hnew_le, hnew_acyc, hex_uniq⟩

/-- Edge-cost change under swapping out an edge `e' ∈ F` and swapping in an edge `s(u, v) ∉ F`. -/
private theorem forestCost_swap [Fintype V] (c : Sym2 V → ℝ) {F : SimpleGraph V}
    {a b u v : V} (hab : F.Adj a b) (huv_ne : u ≠ v) (huv_not : ¬ F.Adj u v) :
    forestCost c (F.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge u v) =
      forestCost c F - c s(a, b) + c s(u, v) := by
  classical
  rw [forestCost_eq_sum, forestCost_eq_sum]
  have hmem_ab : s(a, b) ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.2 hab
  have hnot_uv : s(u, v) ∉ F.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]; exact huv_not
  have hset : (F.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge u v).edgeFinset =
      insert s(u, v) (F.edgeFinset.erase s(a, b)) := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges,
      SimpleGraph.edgeSet_edge, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (⟨he, hne⟩ | ⟨rfl, _⟩)
      · exact Or.inr ⟨hne, he⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hne, he⟩)
      · exact Or.inr ⟨rfl, by simp [huv_ne]⟩
      · exact Or.inl ⟨he, hne⟩
  rw [hset, Finset.sum_insert (by simp [hnot_uv])]
  have hsum := Finset.add_sum_erase F.edgeFinset c hmem_ab
  linarith

end ReachabilityAndSwaps

section Existence

variable {V : Type*}

/-- Every finite graph `G` in which every vertex is reachable from `T` admits a `T`-rooted
spanning forest. -/
theorem exists_isRootedSpanningForest [Finite V] {G : SimpleGraph V} {T : Finset V}
    (hreach : ∀ v : V, ∃ t ∈ T, G.Reachable v t) :
    ∃ F : SimpleGraph V, IsRootedSpanningForest G T F := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let valid : Finset (SimpleGraph V) := Finset.univ.filter fun F ↦
    F ≤ G ∧ F.IsAcyclic ∧ ∀ t₁ ∈ T, ∀ t₂ ∈ T, F.Reachable t₁ t₂ → t₁ = t₂
  have hbot : (⊥ : SimpleGraph V) ∈ valid := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, bot_le, SimpleGraph.isAcyclic_bot, ?_⟩
    intro t₁ _ t₂ _ hr
    exact SimpleGraph.reachable_bot.1 hr
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_max_image valid (fun H ↦ H.edgeSet.ncard) ⟨⊥, hbot⟩
  have hFprop := (Finset.mem_filter.1 hFmem).2
  refine ⟨F, hFprop.1, hFprop.2.1, fun v ↦ ?_⟩
  have hex : ∃ t ∈ T, F.Reachable v t := by
    by_contra hv_no
    obtain ⟨t₀, ht₀, hvt₀⟩ := hreach v
    obtain ⟨w⟩ := hvt₀
    let S : Set V := { x | ¬ ∃ t ∈ T, F.Reachable x t }
    have hvS : v ∈ S := hv_no
    have ht₀S : t₀ ∉ S := fun h ↦ h ⟨t₀, ht₀, SimpleGraph.Reachable.rfl⟩
    obtain ⟨d, _, hdu, hdv⟩ := w.exists_boundary_dart S hvS ht₀S
    have huvG : G.Adj d.fst d.snd := d.adj
    have hnotF : ¬ F.Reachable d.fst d.snd := by
      intro hr
      have : ∃ t ∈ T, F.Reachable d.snd t := by by_contra h; exact hdv h
      obtain ⟨t, ht, hdt⟩ := this
      exact hdu ⟨t, ht, hr.trans hdt⟩
    let F' := F ⊔ SimpleGraph.edge d.fst d.snd
    have hF'mem : F' ∈ valid := by
      refine Finset.mem_filter.2
        ⟨Finset.mem_univ _, ?_, hFprop.2.1.sup_edge_of_not_reachable hnotF, ?_⟩
      · refine sup_le hFprop.1 ?_
        intro a b hab
        rw [SimpleGraph.edge_adj] at hab
        rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huvG
        · exact huvG.symm
      · intro t₁ ht₁ t₂ ht₂ hr
        rcases reachable_sup_edge_iff.1 hr with h | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hFprop.2.2 t₁ ht₁ t₂ ht₂ h
        · exact (hdu ⟨t₁, ht₁, h1.symm⟩).elim
        · exact (hdu ⟨t₂, ht₂, h2⟩).elim
    have hssub : F.edgeSet ⊂ F'.edgeSet := by
      rw [Set.ssubset_iff_of_subset (SimpleGraph.edgeSet_mono le_sup_left)]
      refine ⟨s(d.fst, d.snd), Or.inr (edge_adj_of_ne huvG.ne), ?_⟩
      exact fun hadj ↦ hnotF hadj.reachable
    have hcard_lt : F.edgeSet.ncard < F'.edgeSet.ncard :=
      Set.ncard_lt_ncard hssub (Set.toFinite _)
    exact not_lt_of_ge (hFmax F' hF'mem) hcard_lt
  obtain ⟨t, ht, hvt⟩ := hex
  exact ⟨t, ⟨ht, hvt⟩, fun t' ⟨ht', hvt'⟩ ↦ hFprop.2.2 t' ht' t ht (hvt'.symm.trans hvt)⟩

/-- Every connected finite graph with a nonempty terminal set `T` admits a `T`-rooted spanning
forest. -/
theorem exists_isRootedSpanningForest_of_connected [Finite V] {G : SimpleGraph V} {T : Finset V}
    (hG : G.Connected) (hT : T.Nonempty) :
    ∃ F : SimpleGraph V, IsRootedSpanningForest G T F := by
  obtain ⟨t, ht⟩ := hT
  exact exists_isRootedSpanningForest fun v ↦ ⟨t, ht, hG v t⟩

/-- Whenever a `T`-rooted spanning forest exists in a finite graph `G`, a minimum-cost `T`-rooted
spanning forest exists. -/
theorem exists_isMinRootedSpanningForest [Fintype V] {G : SimpleGraph V} (c : Sym2 V → ℝ)
    {T : Finset V} (hex : ∃ F, IsRootedSpanningForest G T F) :
    ∃ F : SimpleGraph V, IsMinRootedSpanningForest G c T F := by
  classical
  let forests : Finset (SimpleGraph V) :=
    Finset.univ.filter fun F ↦ IsRootedSpanningForest G T F
  obtain ⟨F₀, hF₀⟩ := hex
  have hne : forests.Nonempty := ⟨F₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hF₀⟩⟩
  obtain ⟨F, hFmem, hFmin⟩ := Finset.exists_min_image forests (forestCost c) hne
  refine ⟨F, (Finset.mem_filter.1 hFmem).2, fun F' hF' ↦ ?_⟩
  exact hFmin F' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hF'⟩)

end Existence

section CycleProperty

variable {V : Type*} [Fintype V]

/-- **Lemma 1 (`lem:mcsf`, `main.tex:204-207`)**: A `T`-rooted spanning forest `F` of `G` has
minimum cost if and only if for every non-forest edge `e = s(u, v) ∈ E(G) \ E(F)`:
1. if `u` and `v` lie in the same component of `F`, then `c(e') ≤ c(e)` for every edge `e'` on the
   unique `u`-`v` path in `F`;
2. otherwise, `c(e') ≤ c(e)` for every edge `e'` on the unique path between `t_u` and `t_v` in
   `F ∪ {e}`, where `t_u, t_v ∈ T` are the terminals of the components of `u` and `v`. -/
theorem isMinRootedSpanningForest_iff_cycle_property {G F : SimpleGraph V} {c : Sym2 V → ℝ}
    {T : Finset V} (hF : IsRootedSpanningForest G T F) :
    IsMinRootedSpanningForest G c T F ↔
      ∀ u v : V, G.Adj u v → ¬ F.Adj u v →
        (F.Reachable u v → ∀ p : F.Walk u v, p.IsPath → ∀ e' ∈ p.edges, c e' ≤ c s(u, v)) ∧
        (¬ F.Reachable u v →
          ∀ p : (F ⊔ SimpleGraph.edge u v).Walk (terminalOf hF u) (terminalOf hF v),
            p.IsPath → ∀ e' ∈ p.edges, c e' ≤ c s(u, v)) := by
  classical
  constructor
  · intro hmin u v huvG huvF
    constructor
    · -- Case 1: `u` and `v` lie in the same component of `F`.
      intro huvR p hp e' he'
      induction e' using Sym2.ind with
      | _ a b =>
        have hab : F.Adj a b := p.adj_of_mem_edges he'
        have hsep_uv : ¬ (F.deleteEdges {s(a, b)}).Reachable u v :=
          not_reachable_deleteEdge_of_mem_path hF.acyclic p hp he'
        have hdiff_term : ¬ ((∃ t ∈ T, (F.deleteEdges {s(a, b)}).Reachable u t) ∧
            (∃ t ∈ T, (F.deleteEdges {s(a, b)}).Reachable v t)) := by
          rintro ⟨⟨t₁, ht₁, h1⟩, ⟨t₂, ht₂, h2⟩⟩
          have heq : t₁ = t₂ := eq_of_mem_of_reachable hF ht₁ ht₂
            ((h1.mono (SimpleGraph.deleteEdges_le _)).symm.trans
              (huvR.trans (h2.mono (SimpleGraph.deleteEdges_le _))))
          subst heq
          exact hsep_uv (h1.trans h2.symm)
        have hswap := isRootedSpanningForest_swap hF hab huvG hsep_uv hdiff_term
        have hle := hmin.min_cost _ hswap
        rw [forestCost_swap c hab huvG.ne huvF] at hle
        linarith
    · -- Case 2: `u` and `v` lie in different components of `F`.
      intro hnr p hp e' he'
      by_cases heq : e' = s(u, v)
      · rw [heq]
      · induction e' using Sym2.ind with
        | _ a b =>
          have hab_sup : (F ⊔ SimpleGraph.edge u v).Adj a b := p.adj_of_mem_edges he'
          have hab : F.Adj a b := by
            simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab_sup
            rcases hab_sup with h | ⟨h, _⟩
            · exact h
            · exact (heq (Sym2.eq_iff.2 h)).elim
          have hsup_acyc : (F ⊔ SimpleGraph.edge u v).IsAcyclic :=
            hF.acyclic.sup_edge_of_not_reachable hnr
          have hsep_tu_tv : ¬ ((F ⊔ SimpleGraph.edge u v).deleteEdges {s(a, b)}).Reachable
              (terminalOf hF u) (terminalOf hF v) :=
            not_reachable_deleteEdge_of_mem_path hsup_acyc p hp he'
          have hnot_uv_F' : ¬ (F.deleteEdges {s(a, b)}).Reachable u v :=
            fun h ↦ hnr (h.mono (SimpleGraph.deleteEdges_le _))
          have hdiff_term : ¬ ((∃ t ∈ T, (F.deleteEdges {s(a, b)}).Reachable u t) ∧
              (∃ t ∈ T, (F.deleteEdges {s(a, b)}).Reachable v t)) := by
            rintro ⟨⟨t₁, ht₁, h1⟩, ⟨t₂, ht₂, h2⟩⟩
            have ht1_eq : t₁ = terminalOf hF u :=
              terminalOf_eq_of_mem_of_reachable hF ht₁ (h1.mono (SimpleGraph.deleteEdges_le _))
            have ht2_eq : t₂ = terminalOf hF v :=
              terminalOf_eq_of_mem_of_reachable hF ht₂ (h2.mono (SimpleGraph.deleteEdges_le _))
            subst ht1_eq; subst ht2_eq
            have hle1 : F.deleteEdges {s(a, b)} ≤
                (F ⊔ SimpleGraph.edge u v).deleteEdges {s(a, b)} :=
              SimpleGraph.deleteEdges_mono le_sup_left
            have huv_del : ((F ⊔ SimpleGraph.edge u v).deleteEdges {s(a, b)}).Adj u v :=
              SimpleGraph.deleteEdges_adj.2
                ⟨Or.inr (edge_adj_of_ne huvG.ne), by simp [Ne.symm heq]⟩
            exact hsep_tu_tv ((h1.symm.mono hle1).trans (huv_del.reachable.trans (h2.mono hle1)))
          have hswap := isRootedSpanningForest_swap hF hab huvG hnot_uv_F' hdiff_term
          have hle := hmin.min_cost _ hswap
          rw [forestCost_swap c hab huvG.ne huvF] at hle
          linarith
  · -- Backward direction: cycle property implies `F` is minimum-cost.
    intro hcyc
    obtain ⟨F₀, hF₀⟩ := exists_isMinRootedSpanningForest c ⟨F, hF⟩
    let optForests : Finset (SimpleGraph V) :=
      Finset.univ.filter fun H ↦ IsMinRootedSpanningForest G c T H
    have hne : optForests.Nonempty := ⟨F₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hF₀⟩⟩
    obtain ⟨Fstar, hFstar_mem, hFstar_max⟩ :=
      Finset.exists_max_image optForests (fun H ↦ (F.edgeSet ∩ H.edgeSet).ncard) hne
    have hFstar : IsMinRootedSpanningForest G c T Fstar := (Finset.mem_filter.1 hFstar_mem).2
    suffices h_eq : F = Fstar by rwa [h_eq]
    by_contra hne_F
    have hcard_eq : F.edgeFinset.card = Fstar.edgeFinset.card := by
      have h1 := card_edgeFinset_add_card_terminals hF
      have h2 := card_edgeFinset_add_card_terminals hFstar.isForest
      omega
    have hex_edge : ∃ e ∈ Fstar.edgeFinset, e ∉ F.edgeFinset := by
      by_contra hall
      push Not at hall
      have hset_eq : Fstar.edgeFinset = F.edgeFinset :=
        Finset.eq_of_subset_of_card_le hall hcard_eq.le
      apply hne_F
      ext x y
      have := congrArg (s(x, y) ∈ ·) hset_eq
      exact iff_of_eq
        (by simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using this.symm)
    obtain ⟨e, heFstar, heF⟩ := hex_edge
    induction e using Sym2.ind with
    | _ u v =>
      have huv_star : Fstar.Adj u v := SimpleGraph.mem_edgeFinset.1 heFstar
      have huv_G : G.Adj u v := hFstar.isForest.le huv_star
      have huv_notF : ¬ F.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using heF
      set D := Fstar.deleteEdges {s(u, v)}
      obtain ⟨_, hiff_uv, _⟩ := deleteEdge_splits_terminal hFstar.isForest huv_star
      let A : Set V := { x | ¬ ∃ t ∈ T, D.Reachable x t }
      have hT_notA : ∀ t ∈ T, t ∉ A := fun t ht hA ↦ hA ⟨t, ht, SimpleGraph.Reachable.rfl⟩
      have huv_oneA : (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A) := by
        by_cases hu : u ∈ A
        · left; refine ⟨hu, fun hv ↦ ?_⟩
          exact hu (hiff_uv.2 hv)
        · right; refine ⟨?_, hu⟩
          intro hv
          have hu' : ∃ t ∈ T, D.Reachable u t := by by_contra h; exact hu h
          exact (hiff_uv.1 hu') hv
      have hex_bridge : ∃ a b : V, F.Adj a b ∧ a ∈ A ∧ b ∉ A ∧ c s(a, b) ≤ c s(u, v) := by
        by_cases huv_F : F.Reachable u v
        · obtain ⟨p, hp⟩ := huv_F.exists_isPath
          rcases huv_oneA with ⟨huA, hvA⟩ | ⟨hvA, huA⟩
          · obtain ⟨d, hd_mem, hda, hdb⟩ := p.exists_boundary_dart A huA hvA
            have he_mem : s(d.fst, d.snd) ∈ p.edges := by
              rw [SimpleGraph.Walk.edges_eq_map_darts]
              exact List.mem_map.2 ⟨d, hd_mem, rfl⟩
            exact ⟨d.fst, d.snd, d.adj, hda, hdb, (hcyc u v huv_G huv_notF).1 huv_F p hp _ he_mem⟩
          · obtain ⟨d, hd_mem, hda, hdb⟩ := p.reverse.exists_boundary_dart A hvA huA
            have he_mem : s(d.fst, d.snd) ∈ p.edges := by
              have h1 : s(d.fst, d.snd) ∈ p.reverse.edges := by
                rw [SimpleGraph.Walk.edges_eq_map_darts]
                exact List.mem_map.2 ⟨d, hd_mem, rfl⟩
              simpa [SimpleGraph.Walk.edges_reverse] using h1
            exact ⟨d.fst, d.snd, d.adj, hda, hdb, (hcyc u v huv_G huv_notF).1 huv_F p hp _ he_mem⟩
        · obtain ⟨pu, hpu⟩ := (reachable_terminalOf hF u).symm.exists_isPath
          obtain ⟨pv, hpv⟩ := (reachable_terminalOf hF v).exists_isPath
          let S := F ⊔ SimpleGraph.edge u v
          have huvS : S.Adj u v := Or.inr (edge_adj_of_ne huv_G.ne)
          let wS : S.Walk (terminalOf hF u) (terminalOf hF v) :=
            (pu.mapLe le_sup_left).append (SimpleGraph.Walk.cons huvS (pv.mapLe le_sup_left))
          have hwS_path : wS.IsPath := by
            have hnodup : wS.support.Nodup := by
              rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
                SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map]
              have hdisj : List.Disjoint pu.support pv.support := by
                intro x hxu hxv
                have h1 : F.Reachable u x :=
                  pu.reachable_of_mem_support (SimpleGraph.Walk.end_mem_support pu) hxu
                have h2 : F.Reachable x v :=
                  pv.reachable_of_mem_support hxv (SimpleGraph.Walk.start_mem_support pv)
                exact huv_F (h1.trans h2)
              have htail : (u :: pv.support).tail = pv.support := rfl
              simpa [htail] using hpu.support_nodup.append hpv.support_nodup hdisj
            exact SimpleGraph.Walk.IsPath.mk' hnodup
          rcases huv_oneA with ⟨huA, _⟩ | ⟨hvA, _⟩
          · obtain ⟨d, hd_mem, hda, hdb⟩ :=
              pu.reverse.exists_boundary_dart A huA (hT_notA _ (terminalOf_mem hF u))
            have he_pu : s(d.fst, d.snd) ∈ pu.edges := by
              have h1 : s(d.fst, d.snd) ∈ pu.reverse.edges := by
                rw [SimpleGraph.Walk.edges_eq_map_darts]
                exact List.mem_map.2 ⟨d, hd_mem, rfl⟩
              simpa [SimpleGraph.Walk.edges_reverse] using h1
            have he_wS : s(d.fst, d.snd) ∈ wS.edges := by
              simp only [wS, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_map,
                List.mem_append]
              left
              exact List.mem_map.2 ⟨s(d.fst, d.snd), he_pu, by simp⟩
            exact ⟨d.fst, d.snd, d.adj, hda, hdb,
              (hcyc u v huv_G huv_notF).2 huv_F wS hwS_path _ he_wS⟩
          · obtain ⟨d, hd_mem, hda, hdb⟩ :=
              pv.exists_boundary_dart A hvA (hT_notA _ (terminalOf_mem hF v))
            have he_pv : s(d.fst, d.snd) ∈ pv.edges := by
              rw [SimpleGraph.Walk.edges_eq_map_darts]
              exact List.mem_map.2 ⟨d, hd_mem, rfl⟩
            have he_wS : s(d.fst, d.snd) ∈ wS.edges := by
              simp only [wS, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
                SimpleGraph.Walk.edges_map, List.mem_append, List.mem_cons]
              right; right
              exact List.mem_map.2 ⟨s(d.fst, d.snd), he_pv, by simp⟩
            exact ⟨d.fst, d.snd, d.adj, hda, hdb,
              (hcyc u v huv_G huv_notF).2 huv_F wS hwS_path _ he_wS⟩
      obtain ⟨a, b, habF, haA, hbA, hc_le⟩ := hex_bridge
      have hnot_ab_D : ¬ D.Reachable a b := by
        intro hr
        have hb' : ∃ t ∈ T, D.Reachable b t := by by_contra h; exact hbA h
        obtain ⟨t, ht, hbt⟩ := hb'
        exact haA ⟨t, ht, hr.trans hbt⟩
      have hdiff_ab : ¬ ((∃ t ∈ T, D.Reachable a t) ∧ (∃ t ∈ T, D.Reachable b t)) :=
        fun ⟨ha', _⟩ ↦ haA ha'
      have hab_notStar : ¬ Fstar.Adj a b := by
        intro hadj
        by_cases heq : s(a, b) = s(u, v)
        · exact huv_notF (by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact habF
            · exact habF.symm)
        · exact hnot_ab_D (SimpleGraph.deleteEdges_adj.2 ⟨hadj, by simp [heq]⟩).reachable
      let F2 := D ⊔ SimpleGraph.edge a b
      have hF2_forest : IsRootedSpanningForest G T F2 :=
        isRootedSpanningForest_swap hFstar.isForest huv_star (hF.le habF) hnot_ab_D hdiff_ab
      have hF2_cost : forestCost c F2 ≤ forestCost c Fstar := by
        rw [forestCost_swap c huv_star habF.ne hab_notStar]
        linarith
      have hF2_min : IsMinRootedSpanningForest G c T F2 :=
        ⟨hF2_forest, fun H hH ↦ hF2_cost.trans (hFstar.min_cost H hH)⟩
      have hF2_mem : F2 ∈ optForests := Finset.mem_filter.2 ⟨Finset.mem_univ _, hF2_min⟩
      have h_inter_ssub : F.edgeSet ∩ Fstar.edgeSet ⊂ F.edgeSet ∩ F2.edgeSet := by
        rw [Set.ssubset_iff_of_subset]
        · refine ⟨s(a, b), ⟨habF, Or.inr (edge_adj_of_ne habF.ne)⟩, ?_⟩
          intro ⟨_, hstar⟩
          exact hab_notStar hstar
        · intro e' ⟨he'F, he'S⟩
          refine ⟨he'F, ?_⟩
          rw [SimpleGraph.edgeSet_sup, Set.mem_union]
          left
          rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          refine ⟨he'S, fun heq ↦ ?_⟩
          subst heq
          exact huv_notF he'F
      have hcard_lt : (F.edgeSet ∩ Fstar.edgeSet).ncard < (F.edgeSet ∩ F2.edgeSet).ncard :=
        Set.ncard_lt_ncard h_inter_ssub (Set.toFinite _)
      exact not_lt_of_ge (hFstar_max F2 hF2_mem) hcard_lt

end CycleProperty

section OptimalSubforest

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Given any minimum-cost `T`-rooted spanning forest `F` of `G` and any subset `S : Finset V`,
there exists a subforest `F_S ≤ F` that is a minimum-cost `(T ∪ S)`-rooted spanning forest of `G`
(used in the proof of Lemma 3 / `lem:support`, `main.tex:267`). -/
theorem exists_minRootedSubforest {G F : SimpleGraph V} {c : Sym2 V → ℝ}
    {T : Finset V} (hF : IsMinRootedSpanningForest G c T F) (S : Finset V) :
    ∃ FS : SimpleGraph V, FS ≤ F ∧ IsMinRootedSpanningForest G c (T ∪ S) FS := by
  classical
  have hreach_F : ∀ v : V, ∃ t ∈ T ∪ S, F.Reachable v t := fun v ↦
    ⟨terminalOf hF.isForest v, Finset.mem_union_left S (terminalOf_mem hF.isForest v),
      reachable_terminalOf hF.isForest v⟩
  obtain ⟨FS, hFS_minF⟩ :=
    exists_isMinRootedSpanningForest c (exists_isRootedSpanningForest hreach_F)
  have hFS_le : FS ≤ F := hFS_minF.isForest.le
  have hFS_G : IsRootedSpanningForest G (T ∪ S) FS :=
    ⟨hFS_le.trans hF.isForest.le, hFS_minF.isForest.acyclic,
      hFS_minF.isForest.existsUnique_terminal⟩
  refine ⟨FS, hFS_le, ?_⟩
  rw [isMinRootedSpanningForest_iff_cycle_property hFS_G]
  have hcyc_F := (isMinRootedSpanningForest_iff_cycle_property hF.isForest).1 hF
  have hcyc_FS := (isMinRootedSpanningForest_iff_cycle_property hFS_minF.isForest).1 hFS_minF
  have hterm_eq : ∀ z, terminalOf hFS_G z = terminalOf hFS_minF.isForest z := fun z ↦
    terminalOf_eq_of_mem_of_reachable hFS_minF.isForest (terminalOf_mem hFS_G z)
      (reachable_terminalOf hFS_G z)
  have h_edge_in_F : ∀ {x y : V}, F.Adj x y →
      (FS.Reachable x y → ∀ q : FS.Walk x y, q.IsPath → ∀ e' ∈ q.edges, c e' ≤ c s(x, y)) ∧
      (¬ FS.Reachable x y →
        ∀ q : (FS ⊔ SimpleGraph.edge x y).Walk (terminalOf hFS_G x) (terminalOf hFS_G y),
          q.IsPath → ∀ e' ∈ q.edges, c e' ≤ c s(x, y)) := by
    intro x y hxyF
    by_cases hxyFS : FS.Adj x y
    · constructor
      · intro _ q hq e' he'
        have hq_eq : (⟨q, hq⟩ : FS.Path x y) = SimpleGraph.Path.singleton hxyFS :=
          (hFS_G.acyclic.subsingleton_path x y).elim _ _
        have hmem : e' ∈ (SimpleGraph.Walk.cons hxyFS SimpleGraph.Walk.nil).edges := by
          have := congrArg (fun p : FS.Path x y ↦ p.1.edges) hq_eq
          exact this ▸ he'
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton]
          at hmem
        rw [hmem]
      · intro hnr; exact (hnr hxyFS.reachable).elim
    · have h0 := hcyc_FS x y hxyF hxyFS
      refine ⟨h0.1, fun hnr q hq e' he' ↦ ?_⟩
      have h1 := h0.2 hnr
      rw [← hterm_eq x, ← hterm_eq y] at h1
      exact h1 q hq e' he'
  let R (M : ℝ) : V → V → Prop := Relation.ReflTransGen fun a b ↦
    (FS.Adj a b ∧ c s(a, b) ≤ M) ∨ (a ∈ T ∪ S ∧ b ∈ T ∪ S)
  have hR_mono : ∀ {M₁ M₂ : ℝ}, M₁ ≤ M₂ → ∀ {a b}, R M₁ a b → R M₂ a b := by
    intro M₁ M₂ hM a b hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact ih.tail (h.imp (fun ⟨ha, hc⟩ ↦ ⟨ha, hc.trans hM⟩) id)
  have hR_of_walk_FS : ∀ {M : ℝ} {a b : V} (w : FS.Walk a b),
      (∀ e ∈ w.edges, c e ≤ M) → R M a b := by
    intro M a b w hw
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | @cons x y z hxy w ih =>
      exact Relation.ReflTransGen.head
        (Or.inl ⟨hxy, hw s(x, y) List.mem_cons_self⟩)
        (ih fun e he ↦ hw e (List.mem_cons_of_mem _ he))
  have hR_of_edge_F : ∀ {x y : V}, F.Adj x y → R (c s(x, y)) x y := by
    intro x y hxyF
    by_cases hxyFS : FS.Reachable x y
    · obtain ⟨q, hq⟩ := hxyFS.exists_isPath
      exact hR_of_walk_FS q ((h_edge_in_F hxyF).1 hxyFS q hq)
    · obtain ⟨px, hpx⟩ := (reachable_terminalOf hFS_G x).symm.exists_isPath
      obtain ⟨py, hpy⟩ := (reachable_terminalOf hFS_G y).exists_isPath
      let Sxy := FS ⊔ SimpleGraph.edge x y
      have hxyS : Sxy.Adj x y := Or.inr (edge_adj_of_ne hxyF.ne)
      let w : Sxy.Walk (terminalOf hFS_G x) (terminalOf hFS_G y) :=
        (px.mapLe le_sup_left).append (SimpleGraph.Walk.cons hxyS (py.mapLe le_sup_left))
      have hw_path : w.IsPath := by
        have hdisj : List.Disjoint px.support py.support := by
          intro z hzx hzy
          exact hxyFS ((px.reachable_of_mem_support (SimpleGraph.Walk.end_mem_support px) hzx).trans
            (py.reachable_of_mem_support hzy (SimpleGraph.Walk.start_mem_support py)))
        have hnd : w.support.Nodup := by
          rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map]
          have htail : (x :: py.support).tail = py.support := rfl
          simpa [htail] using hpx.support_nodup.append hpy.support_nodup hdisj
        exact SimpleGraph.Walk.IsPath.mk' hnd
      have hbound := (h_edge_in_F hxyF).2 hxyFS w hw_path
      have hpx_le : ∀ e ∈ px.edges, c e ≤ c s(x, y) := fun e he ↦
        hbound e (by
          simp only [w, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_map, List.mem_append]
          exact Or.inl (List.mem_map.2 ⟨e, he, by simp⟩))
      have hpy_le : ∀ e ∈ py.edges, c e ≤ c s(x, y) := fun e he ↦
        hbound e (by
          simp only [w, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
            SimpleGraph.Walk.edges_map, List.mem_append, List.mem_cons]
          exact Or.inr (Or.inr (List.mem_map.2 ⟨e, he, by simp⟩)))
      have h1 : R (c s(x, y)) x (terminalOf hFS_G x) :=
        hR_of_walk_FS px.reverse
          (fun e he ↦ hpx_le e (by simpa [SimpleGraph.Walk.edges_reverse] using he))
      have h2 : R (c s(x, y)) (terminalOf hFS_G x) (terminalOf hFS_G y) :=
        Relation.ReflTransGen.single (Or.inr ⟨terminalOf_mem hFS_G x, terminalOf_mem hFS_G y⟩)
      have h3 : R (c s(x, y)) (terminalOf hFS_G y) y :=
        hR_of_walk_FS py.reverse
          (fun e he ↦ hpy_le e (by simpa [SimpleGraph.Walk.edges_reverse] using he))
      exact h1.trans (h2.trans h3)
  have hR_avoids_gt : ∀ {M : ℝ} {a b : V}, FS.Adj a b → M < c s(a, b) →
      ∀ {x y : V}, R M x y →
        let D := FS.deleteEdges {s(a, b)}
        (∃ t ∈ T ∪ S, D.Reachable x t) ∧ (∃ t ∈ T ∪ S, D.Reachable y t) ∨ D.Reachable x y := by
    intro M a b habFS hlt x y hR
    induction hR with
    | refl => exact Or.inr SimpleGraph.Reachable.rfl
    | @tail y z _ hyz ih =>
      intro D
      have hstep : ((∃ t ∈ T ∪ S, D.Reachable y t) ∧ (∃ t ∈ T ∪ S, D.Reachable z t)) ∨
          D.Reachable y z := by
        rcases hyz with ⟨hFS, hle⟩ | ⟨hyT, hzT⟩
        · right
          have hne : s(y, z) ≠ s(a, b) := fun h ↦ not_lt_of_ge (h ▸ hle) hlt
          exact (SimpleGraph.deleteEdges_adj.2 ⟨hFS, by simp [hne]⟩).reachable
        · left
          exact ⟨⟨y, hyT, SimpleGraph.Reachable.rfl⟩, ⟨z, hzT, SimpleGraph.Reachable.rfl⟩⟩
      rcases ih with ⟨hxT, hyT⟩ | hxy
      · rcases hstep with ⟨_, hzT⟩ | hyzD
        · exact Or.inl ⟨hxT, hzT⟩
        · obtain ⟨t, ht, hyt⟩ := hyT
          exact Or.inl ⟨hxT, ⟨t, ht, hyzD.symm.trans hyt⟩⟩
      · rcases hstep with ⟨hyT, hzT⟩ | hyzD
        · obtain ⟨t, ht, hyt⟩ := hyT
          exact Or.inl ⟨⟨t, ht, hxy.trans hyt⟩, hzT⟩
        · exact Or.inr (hxy.trans hyzD)
  have hR_of_edge_G : ∀ {u v : V}, G.Adj u v → R (c s(u, v)) u v := by
    intro u v huvG
    by_cases huvF : F.Adj u v
    · exact hR_of_edge_F huvF
    · by_cases huvFR : F.Reachable u v
      · obtain ⟨p, hp⟩ := huvFR.exists_isPath
        have hple := (hcyc_F u v huvG huvF).1 huvFR p hp
        have hwalk : ∀ {a b : V} (w : F.Walk a b),
            (∀ e ∈ w.edges, c e ≤ c s(u, v)) → R (c s(u, v)) a b := by
          intro a b w hw
          induction w with
          | nil => exact Relation.ReflTransGen.refl
          | @cons x y z hxy w ih =>
            exact (hR_mono (hw s(x, y) List.mem_cons_self) (hR_of_edge_F hxy)).trans
              (ih fun e he ↦ hw e (List.mem_cons_of_mem _ he))
        exact hwalk p hple
      · obtain ⟨pu, hpu⟩ := (reachable_terminalOf hF.isForest u).symm.exists_isPath
        obtain ⟨pv, hpv⟩ := (reachable_terminalOf hF.isForest v).exists_isPath
        let Suv := F ⊔ SimpleGraph.edge u v
        have huvS : Suv.Adj u v := Or.inr (edge_adj_of_ne huvG.ne)
        let w : Suv.Walk (terminalOf hF.isForest u) (terminalOf hF.isForest v) :=
          (pu.mapLe le_sup_left).append (SimpleGraph.Walk.cons huvS (pv.mapLe le_sup_left))
        have hw_path : w.IsPath := by
          have hdisj : List.Disjoint pu.support pv.support := by
            intro z hzu hzv
            exact huvFR
              ((pu.reachable_of_mem_support (SimpleGraph.Walk.end_mem_support pu) hzu).trans
                (pv.reachable_of_mem_support hzv (SimpleGraph.Walk.start_mem_support pv)))
          have hnd : w.support.Nodup := by
            rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
              SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map]
            have htail : (u :: pv.support).tail = pv.support := rfl
            simpa [htail] using hpu.support_nodup.append hpv.support_nodup hdisj
          exact SimpleGraph.Walk.IsPath.mk' hnd
        have hbound := (hcyc_F u v huvG huvF).2 huvFR w hw_path
        have hwalk : ∀ {a b : V} (w₀ : F.Walk a b),
            (∀ e ∈ w₀.edges, c e ≤ c s(u, v)) → R (c s(u, v)) a b := by
          intro a b w₀ hw₀
          induction w₀ with
          | nil => exact Relation.ReflTransGen.refl
          | @cons x y z hxy w₀ ih =>
            exact (hR_mono (hw₀ s(x, y) List.mem_cons_self) (hR_of_edge_F hxy)).trans
              (ih fun e he ↦ hw₀ e (List.mem_cons_of_mem _ he))
        have hpu_le : ∀ e ∈ pu.edges, c e ≤ c s(u, v) := fun e he ↦
          hbound e (by
            simp only [w, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_map,
              List.mem_append]
            exact Or.inl (List.mem_map.2 ⟨e, he, by simp⟩))
        have hpv_le : ∀ e ∈ pv.edges, c e ≤ c s(u, v) := fun e he ↦
          hbound e (by
            simp only [w, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
              SimpleGraph.Walk.edges_map, List.mem_append, List.mem_cons]
            exact Or.inr (Or.inr (List.mem_map.2 ⟨e, he, by simp⟩)))
        have h1 : R (c s(u, v)) u (terminalOf hF.isForest u) :=
          hwalk pu.reverse
            (fun e he ↦ hpu_le e (by simpa [SimpleGraph.Walk.edges_reverse] using he))
        have h2 : R (c s(u, v)) (terminalOf hF.isForest u) (terminalOf hF.isForest v) :=
          Relation.ReflTransGen.single (Or.inr
            ⟨Finset.mem_union_left S (terminalOf_mem hF.isForest u),
              Finset.mem_union_left S (terminalOf_mem hF.isForest v)⟩)
        have h3 : R (c s(u, v)) (terminalOf hF.isForest v) v :=
          hwalk pv.reverse
            (fun e he ↦ hpv_le e (by simpa [SimpleGraph.Walk.edges_reverse] using he))
        exact h1.trans (h2.trans h3)
  intro u v huvG huvFS
  have hRuv := hR_of_edge_G huvG
  constructor
  · intro huvR p hp e' he'
    by_contra hlt
    push Not at hlt
    induction e' using Sym2.ind with
    | _ a b =>
      have hab : FS.Adj a b := p.adj_of_mem_edges he'
      have hsep_uv : ¬ (FS.deleteEdges {s(a, b)}).Reachable u v :=
        not_reachable_deleteEdge_of_mem_path hFS_G.acyclic p hp he'
      rcases hR_avoids_gt hab hlt hRuv with ⟨⟨t₁, ht₁, h1⟩, ⟨t₂, ht₂, h2⟩⟩ | h
      · have heq : t₁ = t₂ := eq_of_mem_of_reachable hFS_G ht₁ ht₂
          ((h1.mono (SimpleGraph.deleteEdges_le _)).symm.trans
            (huvR.trans (h2.mono (SimpleGraph.deleteEdges_le _))))
        subst heq
        exact hsep_uv (h1.trans h2.symm)
      · exact hsep_uv h
  · intro hnr p hp e' he'
    by_cases heq : e' = s(u, v)
    · rw [heq]
    · by_contra hlt
      push Not at hlt
      induction e' using Sym2.ind with
      | _ a b =>
        have hab_sup : (FS ⊔ SimpleGraph.edge u v).Adj a b := p.adj_of_mem_edges he'
        have hab : FS.Adj a b := by
          simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab_sup
          rcases hab_sup with h | ⟨h, _⟩
          · exact h
          · exact (heq (Sym2.eq_iff.2 h)).elim
        have hsup_acyc : (FS ⊔ SimpleGraph.edge u v).IsAcyclic :=
          hFS_G.acyclic.sup_edge_of_not_reachable hnr
        have hsep_tu_tv : ¬ ((FS ⊔ SimpleGraph.edge u v).deleteEdges {s(a, b)}).Reachable
            (terminalOf hFS_G u) (terminalOf hFS_G v) :=
          not_reachable_deleteEdge_of_mem_path hsup_acyc p hp he'
        rcases hR_avoids_gt hab hlt hRuv with ⟨⟨t₁, ht₁, h1⟩, ⟨t₂, ht₂, h2⟩⟩ | h
        · have ht1_eq : t₁ = terminalOf hFS_G u :=
            terminalOf_eq_of_mem_of_reachable hFS_G ht₁ (h1.mono (SimpleGraph.deleteEdges_le _))
          have ht2_eq : t₂ = terminalOf hFS_G v :=
            terminalOf_eq_of_mem_of_reachable hFS_G ht₂ (h2.mono (SimpleGraph.deleteEdges_le _))
          subst ht1_eq; subst ht2_eq
          have hle1 : FS.deleteEdges {s(a, b)} ≤
              (FS ⊔ SimpleGraph.edge u v).deleteEdges {s(a, b)} :=
            SimpleGraph.deleteEdges_mono le_sup_left
          have huv_del : ((FS ⊔ SimpleGraph.edge u v).deleteEdges {s(a, b)}).Adj u v :=
            SimpleGraph.deleteEdges_adj.2
              ⟨Or.inr (edge_adj_of_ne huvG.ne), by simp [Ne.symm heq]⟩
          exact hsep_tu_tv ((h1.symm.mono hle1).trans (huv_del.reachable.trans (h2.mono hle1)))
        · exact hnr (h.mono (SimpleGraph.deleteEdges_le _))

/-- Adding terminals cannot increase the minimum rooted spanning forest cost:
$c_{T \cup S} \le c_T$ (`main.tex:246`, `main.tex:286`). -/
theorem minRootedForestCost_union_le {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) {T : Finset V} (hex : ∃ F, IsRootedSpanningForest G T F) (S : Finset V) :
    minRootedForestCost G c (T ∪ S) ≤ minRootedForestCost G c T := by
  obtain ⟨F, hF⟩ := exists_isMinRootedSpanningForest c hex
  obtain ⟨FS, hFS_le, hFS_min⟩ := exists_minRootedSubforest hF S
  rw [← hF.forestCost_eq, ← hFS_min.forestCost_eq]
  exact forestCost_mono hc hFS_le

/-- Nonnegativity of the drop function: $\mathrm{drop}_T(S) \ge 0$ (`main.tex:246`). -/
theorem drop_nonneg {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) {T : Finset V} (hex : ∃ F, IsRootedSpanningForest G T F) (S : Finset V) :
    0 ≤ drop G c T S := by
  rw [drop_eq]
  linarith [minRootedForestCost_union_le hc hex S]

end OptimalSubforest

end Papers.arxiv_2405_12876
