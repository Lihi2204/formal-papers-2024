module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Calbet, Andrea Freschi, "The
   Asymptotic Behaviour of $sat(n,\mathcal{F})$", arXiv:2401.10847,
   https://arxiv.org/abs/2401.10847, DOI: https://doi.org/10.37236/13055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.GraphSaturation
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Nat.ModEq

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Singleton-Family Blueprint Definitions and Star-Component Constructions

This module introduces the singleton-family tree-extension condition `TreeExtCreatesNewComponent`
and single-graph saturated blueprints `IsGraphSaturatedBlueprint` under standard Lean axioms,
together with their isomorphism invariance APIs and the first two structural cases of the
singleton-family blueprint construction (the clique-plus-copies saturation construction and the
star-component residue-class construction).

## Main declarations

- `Papers.arxiv_2401_10847.TreeExtCreatesNewComponent`,
  `Papers.arxiv_2401_10847.treeExtCreatesNewComponent_def`,
  `Papers.arxiv_2401_10847.treeExtCreatesNewComponent_iff`,
  `Papers.arxiv_2401_10847.TreeExtCreatesNewComponent.congr_left`,
  `Papers.arxiv_2401_10847.TreeExtCreatesNewComponent.congr_right`: predicate asserting that
  adding any missing edge to `T`, or any edge between two disjoint copies of `T`, creates a copy
  of some connected component of `F` not contained in `T`, together with definitional and
  isomorphism-invariance lemmas.
- `Papers.arxiv_2401_10847.IsGraphSaturatedBlueprint`,
  `Papers.arxiv_2401_10847.isGraphSaturatedBlueprint_def`,
  `Papers.arxiv_2401_10847.isGraphSaturatedBlueprint_iff`,
  `Papers.arxiv_2401_10847.IsGraphSaturatedBlueprint.isTree`,
  `Papers.arxiv_2401_10847.IsGraphSaturatedBlueprint.congr_left`,
  `Papers.arxiv_2401_10847.IsGraphSaturatedBlueprint.congr_middle`,
  `Papers.arxiv_2401_10847.IsGraphSaturatedBlueprint.congr_right`: predicate asserting that `T`
  is a tree and `H ⊕g (⊥ □ T)` is `F`-saturated for all sufficiently large numbers of copies `k`
  of `T`, together with definitional and isomorphism-invariance lemmas.
- `Papers.arxiv_2401_10847.isContained_bot_boxProd_sup_edge`: adding any missing edge inside
  `(⊥ : SimpleGraph (Fin k)) □ T` creates a connected component of `F` not contained in `T`.
- `Papers.arxiv_2401_10847.exists_tree_component_of_treeExtCreatesNewComponent`: under
  `TreeExtCreatesNewComponent F T` for a tree `T`, `F` has a tree component not contained in `T`.
- `Papers.arxiv_2401_10847.isGraphSaturated_completeGraph_sub_one_sum_bot_boxProd`: when no
  connected component of a finite graph `F` embeds in a tree `T` satisfying
  `TreeExtCreatesNewComponent F T`, `K_{|F|-1} ⊕g ((⊥ : SimpleGraph (Fin k)) □ T)` is
  `F`-saturated for every `k : ℕ`.
- `Papers.arxiv_2401_10847.exists_blueprint_of_star_component`: when `|T| ≥ 2`, no connected
  component of `F` embeds in `T`, and `F` has a star connected component, every residue class
  modulo `|T|` contains an `F`-saturated blueprint `(H, T)`.

## Source correspondence

- `main.tex` (`arXiv:2401.10847`), Section 4,
  Lemma 4:
  - Extension condition and single-graph blueprint definition (lines 1386–1389):
    `TreeExtCreatesNewComponent`, `IsGraphSaturatedBlueprint`.
  - Existence of a tree connected component of `F` (line 1518):
    `exists_tree_component_of_treeExtCreatesNewComponent`.
  - Claim 1 in the proof of Lemma 4 (lines 1521–1525):
    `isGraphSaturated_completeGraph_sub_one_sum_bot_boxProd`.
  - Claim 2 in the proof of Lemma 4 (lines 1529–1557):
    `exists_blueprint_of_star_component`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10847

open SimpleGraph

/-! ### Core Definitions and Isomorphism Invariance -/

section Definitions

/-- A graph `F` and a graph `T` satisfy `TreeExtCreatesNewComponent F T` if adding any missing
edge to `T`, as well as adding any edge between two disjoint copies of `T`, creates a copy of
some connected component of `F` that is not contained in `T`. -/
def TreeExtCreatesNewComponent {U W : Type*} (F : SimpleGraph U) (T : SimpleGraph W) : Prop :=
  (∀ ⦃u v : W⦄, u ≠ v → ¬ T.Adj u v →
    ∃ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T) ∧
      C.toSimpleGraph ⊑ (T ⊔ SimpleGraph.edge u v)) ∧
  (∀ (u v : W),
    ∃ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T) ∧
      C.toSimpleGraph ⊑ ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inr v)))

/-- Definitional unfolding of `TreeExtCreatesNewComponent`. -/
theorem treeExtCreatesNewComponent_def {U W : Type*} (F : SimpleGraph U) (T : SimpleGraph W) :
    TreeExtCreatesNewComponent F T =
      ((∀ ⦃u v : W⦄, u ≠ v → ¬ T.Adj u v →
        ∃ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T) ∧
          C.toSimpleGraph ⊑ (T ⊔ SimpleGraph.edge u v)) ∧
      (∀ (u v : W),
        ∃ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T) ∧
          C.toSimpleGraph ⊑ ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inr v)))) := rfl

/-- Logical characterization of `TreeExtCreatesNewComponent`. -/
@[simp, grind =]
theorem treeExtCreatesNewComponent_iff {U W : Type*} {F : SimpleGraph U} {T : SimpleGraph W} :
    TreeExtCreatesNewComponent F T ↔
      (∀ ⦃u v : W⦄, u ≠ v → ¬ T.Adj u v →
        ∃ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T) ∧
          C.toSimpleGraph ⊑ (T ⊔ SimpleGraph.edge u v)) ∧
      (∀ (u v : W),
        ∃ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T) ∧
          C.toSimpleGraph ⊑ ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inr v))) := Iff.rfl

/-- A pair `(H, T)` is an `F`-saturated blueprint if `T` is a tree and `H ⊕g (⊥ □ T)`
is `F`-saturated for all sufficiently large `k : ℕ`. -/
def IsGraphSaturatedBlueprint {U V W : Type*} (F : SimpleGraph U) (H : SimpleGraph V)
    (T : SimpleGraph W) : Prop :=
  T.IsTree ∧ ∃ K : ℕ, ∀ k ≥ K,
    IsGraphSaturated F (H ⊕g SimpleGraph.boxProd (⊥ : SimpleGraph (Fin k)) T)

/-- Definitional unfolding of `IsGraphSaturatedBlueprint`. -/
theorem isGraphSaturatedBlueprint_def {U V W : Type*} (F : SimpleGraph U) (H : SimpleGraph V)
    (T : SimpleGraph W) :
    IsGraphSaturatedBlueprint F H T =
      (T.IsTree ∧ ∃ K : ℕ, ∀ k ≥ K,
        IsGraphSaturated F (H ⊕g SimpleGraph.boxProd (⊥ : SimpleGraph (Fin k)) T)) := rfl

/-- Logical characterization of `IsGraphSaturatedBlueprint`. -/
@[simp, grind =]
theorem isGraphSaturatedBlueprint_iff {U V W : Type*} {F : SimpleGraph U} {H : SimpleGraph V}
    {T : SimpleGraph W} :
    IsGraphSaturatedBlueprint F H T ↔
      T.IsTree ∧ ∃ K : ℕ, ∀ k ≥ K,
        IsGraphSaturated F (H ⊕g SimpleGraph.boxProd (⊥ : SimpleGraph (Fin k)) T) := Iff.rfl

/-- The tree factor of an `F`-saturated blueprint is a tree. -/
theorem IsGraphSaturatedBlueprint.isTree {U V W : Type*} {F : SimpleGraph U} {H : SimpleGraph V}
    {T : SimpleGraph W} (h : IsGraphSaturatedBlueprint F H T) : T.IsTree :=
  h.1

private def isoSupEdge {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (u v : V) :
    (G ⊔ SimpleGraph.edge u v) ≃g (G' ⊔ SimpleGraph.edge (e u) (e v)) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b; simp only [sup_adj, edge_adj]
    change G'.Adj (e a) (e b) ∨
        (e a = e u ∧ e b = e v ∨ e a = e v ∧ e b = e u) ∧ e a ≠ e b ↔
      G.Adj a b ∨ (a = u ∧ b = v ∨ a = v ∧ b = u) ∧ a ≠ b
    simp [e.map_rel_iff, e.injective.eq_iff]

private def isoConnectedComponent {U U' : Type*} {F : SimpleGraph U} {F' : SimpleGraph U'}
    (e : F ≃g F') (C : F.ConnectedComponent) :
    C.toSimpleGraph ≃g (e.connectedComponentEquiv C).toSimpleGraph where
  toEquiv := ConnectedComponent.isoEquivSupp e C
  map_rel_iff' := fun {_ _} ↦ e.map_rel_iff

private theorem treeExtCreatesNewComponent_of_iso_left {U U' W : Type*}
    {F : SimpleGraph U} {F' : SimpleGraph U'} {T : SimpleGraph W} (e : F ≃g F')
    (h : TreeExtCreatesNewComponent F T) : TreeExtCreatesNewComponent F' T :=
  ⟨fun _ _ hne hadj ↦ let ⟨C, hn, hs⟩ := h.1 hne hadj; ⟨e.connectedComponentEquiv C,
      fun hle ↦ hn ((isContained_congr_left (isoConnectedComponent e C)).mpr hle),
      (isContained_congr_left (isoConnectedComponent e C)).mp hs⟩,
   fun u v ↦ let ⟨C, hn, hs⟩ := h.2 u v; ⟨e.connectedComponentEquiv C,
      fun hle ↦ hn ((isContained_congr_left (isoConnectedComponent e C)).mpr hle),
      (isContained_congr_left (isoConnectedComponent e C)).mp hs⟩⟩

/-- Replacing the forbidden graph by an isomorphic graph preserves
`TreeExtCreatesNewComponent`. -/
theorem TreeExtCreatesNewComponent.congr_left {U U' W : Type*}
    {F : SimpleGraph U} {F' : SimpleGraph U'} {T : SimpleGraph W} (e : F ≃g F') :
    TreeExtCreatesNewComponent F T ↔ TreeExtCreatesNewComponent F' T :=
  ⟨treeExtCreatesNewComponent_of_iso_left e, treeExtCreatesNewComponent_of_iso_left e.symm⟩

private theorem treeExtCreatesNewComponent_of_iso_right {U W W' : Type*}
    {F : SimpleGraph U} {T : SimpleGraph W} {T' : SimpleGraph W'} (e : T ≃g T')
    (h : TreeExtCreatesNewComponent F T) : TreeExtCreatesNewComponent F T' := by
  refine ⟨fun u' v' hne hadj ↦ ?_, fun u' v' ↦ ?_⟩
  · obtain ⟨C, hnot, hsub⟩ := h.1 (fun heq ↦ hne (e.symm.injective heq))
      (fun ha ↦ hadj (by simpa using e.map_rel_iff.mpr ha))
    have hiso : (T ⊔ SimpleGraph.edge (e.symm u') (e.symm v')) ≃g
        (T' ⊔ SimpleGraph.edge u' v') := by
      simpa [e.apply_symm_apply] using isoSupEdge e (e.symm u') (e.symm v')
    exact ⟨C, fun hle ↦ hnot ((isContained_congr_right e).mpr hle),
      (isContained_congr_right hiso).mp hsub⟩
  · obtain ⟨C, hnot, hsub⟩ := h.2 (e.symm u') (e.symm v')
    have hisoSum :
        ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl (e.symm u')) (Sum.inr (e.symm v'))) ≃g
        ((T' ⊕g T') ⊔ SimpleGraph.edge (Sum.inl u') (Sum.inr v')) := by
      simpa [e.apply_symm_apply] using
        isoSupEdge (Iso.sumCongr e e) (Sum.inl (e.symm u')) (Sum.inr (e.symm v'))
    exact ⟨C, fun hle ↦ hnot ((isContained_congr_right e).mpr hle),
      (isContained_congr_right hisoSum).mp hsub⟩

/-- Replacing the tree by an isomorphic tree preserves `TreeExtCreatesNewComponent`. -/
theorem TreeExtCreatesNewComponent.congr_right {U W W' : Type*}
    {F : SimpleGraph U} {T : SimpleGraph W} {T' : SimpleGraph W'} (e : T ≃g T') :
    TreeExtCreatesNewComponent F T ↔ TreeExtCreatesNewComponent F T' :=
  ⟨treeExtCreatesNewComponent_of_iso_right e, treeExtCreatesNewComponent_of_iso_right e.symm⟩

private def isoBoxProdRight {α W W' : Type*} (G : SimpleGraph α) {H : SimpleGraph W}
    {H' : SimpleGraph W'} (e : H ≃g H') : (G □ H) ≃g (G □ H') where
  toEquiv := Equiv.prodCongr (Equiv.refl α) e.toEquiv
  map_rel_iff' := by intro ⟨_, _⟩ ⟨_, _⟩; simp [boxProd_adj, e.map_rel_iff, e.injective.eq_iff]

/-- Replacing `F` by an isomorphic graph preserves `IsGraphSaturatedBlueprint`. -/
theorem IsGraphSaturatedBlueprint.congr_left {U U' V W : Type*}
    {F : SimpleGraph U} {F' : SimpleGraph U'} {H : SimpleGraph V} {T : SimpleGraph W}
    (e : F ≃g F') : IsGraphSaturatedBlueprint F H T ↔ IsGraphSaturatedBlueprint F' H T := by
  simp only [isGraphSaturatedBlueprint_iff, e.isGraphSaturated_iff_left]

/-- Replacing `H` by an isomorphic graph preserves `IsGraphSaturatedBlueprint`. -/
theorem IsGraphSaturatedBlueprint.congr_middle {U V V' W : Type*}
    {F : SimpleGraph U} {H : SimpleGraph V} {H' : SimpleGraph V'} {T : SimpleGraph W}
    (e : H ≃g H') : IsGraphSaturatedBlueprint F H T ↔ IsGraphSaturatedBlueprint F H' T :=
  and_congr_right fun _ ↦ exists_congr fun _ ↦ forall₂_congr fun _ _ ↦
    (Iso.sumCongr e Iso.refl).isGraphSaturated_iff_right

/-- Replacing `T` by an isomorphic graph preserves `IsGraphSaturatedBlueprint`. -/
theorem IsGraphSaturatedBlueprint.congr_right {U V W W' : Type*}
    {F : SimpleGraph U} {H : SimpleGraph V} {T : SimpleGraph W} {T' : SimpleGraph W'}
    (e : T ≃g T') : IsGraphSaturatedBlueprint F H T ↔ IsGraphSaturatedBlueprint F H T' :=
  and_congr e.isTree_iff (exists_congr fun _ ↦ forall₂_congr fun _ _ ↦
    (Iso.sumCongr Iso.refl (isoBoxProdRight _ e)).isGraphSaturated_iff_right)

end Definitions

/-! ### Component Decomposition, Acyclicity, and Containment Helpers -/

section Helpers

private lemma copy_map_adj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : Copy G H) {u v : V} (h : G.Adj u v) : H.Adj (f u) (f v) := f.toHom.map_rel h

private lemma add_mod_compl_modEq (a c r : ℕ) (hr : 0 < r) :
    a + (c + r - a % r) % r ≡ c [MOD r] := by
  have h1 : (a + (c + r - a % r) % r) % r = (a % r + (c + r - a % r) % r) % r := by
    rw [Nat.add_mod, Nat.mod_mod]
  have h2 : (a % r + (c + r - a % r)) % r = (a % r + (c + r - a % r) % r) % r := by
    rw [Nat.add_mod, Nat.mod_mod]
  have hlt : a % r < r := Nat.mod_lt a hr
  rw [Nat.ModEq, h1, ← h2, show a % r + (c + r - a % r) = c + r by omega, Nat.add_mod_right]

private lemma isContained_sup_edge_of_emb {U V₁ V₂ : Type*} {F : SimpleGraph U}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (emb : V₁ ↪ V₂)
    (hmap : ∀ ⦃a b : V₁⦄, G₁.Adj a b → G₂.Adj (emb a) (emb b))
    {x₀ y₀ : V₁} (hsub : F ⊑ (G₁ ⊔ SimpleGraph.edge x₀ y₀)) :
    F ⊑ (G₂ ⊔ SimpleGraph.edge (emb x₀) (emb y₀)) := by
  obtain ⟨φ⟩ := hsub
  refine ⟨⟨⟨emb ∘ φ, fun {u₁ u₂} hu ↦ ?_⟩, emb.injective.comp φ.injective⟩⟩
  rcases copy_map_adj φ hu with h1 | hedge
  · exact Or.inl (hmap h1)
  · rw [edge_adj] at hedge
    refine Or.inr ((edge_adj _ _ _ _).mpr ⟨?_, emb.injective.ne hedge.2⟩)
    rcases hedge.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg emb h1, congrArg emb h2⟩
    · exact Or.inr ⟨congrArg emb h1, congrArg emb h2⟩

private lemma isContained_sum_inl_sup_edge {U V₁ V₂ : Type*} {F : SimpleGraph U}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x y : V₁}
    (h : F ⊑ (G₁ ⊔ SimpleGraph.edge x y)) :
    F ⊑ ((G₁ ⊕g G₂) ⊔ SimpleGraph.edge (Sum.inl x) (Sum.inl y)) :=
  isContained_sup_edge_of_emb ⟨Sum.inl, Sum.inl_injective⟩ (fun _ _ h ↦ h) h

private lemma mem_of_walk_of_adj_closed {V : Type*} {G : SimpleGraph V} {s : Set V}
    (hs : ∀ ⦃a b : V⦄, a ∈ s → G.Adj a b → b ∈ s) {u v : V} (p : G.Walk u v) (hu : u ∈ s) :
    ∀ x ∈ p.support, x ∈ s := by
  induction p with
  | nil => intro x hx; simp only [Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ hu
  | @cons u w v huw _ ih =>
    intro x hx; simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'; exacts [hu, ih (hs hu huw) x hx']

private lemma copy_connected_subset_of_closed {V W : Type*} {G : SimpleGraph V}
    {K : SimpleGraph W} (hK : K.Connected) (f : Copy K G) {s : Set V}
    (hs : ∀ ⦃a b : V⦄, a ∈ s → G.Adj a b → b ∈ s) {w₀ : W} (hw₀ : f w₀ ∈ s) :
    ∀ w : W, f w ∈ s := fun w ↦
  let ⟨p⟩ := (hK w₀ w).map f.toHom; mem_of_walk_of_adj_closed hs p hw₀ (f w) p.end_mem_support

private lemma isAcyclic_induce_range_sum {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsAcyclic) (ι : V → W) (hι_adj : ∀ {a b : V}, H.Adj (ι a) (ι b) → G.Adj a b)
    (hclosed : ∀ ⦃a b : W⦄, a ∈ Set.range ι → H.Adj a b → b ∈ Set.range ι) :
    ∀ ⦃v : V⦄ (c : H.Walk (ι v) (ι v)), ¬ c.IsCycle := by
  classical
  intro v c hc; have hmem := mem_of_walk_of_adj_closed hclosed c ⟨v, rfl⟩
  let hom : (H.induce (Set.range ι)) →g G := ⟨fun ⟨_, hz⟩ ↦ hz.choose, by
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hadj; change H.Adj z₁ z₂ at hadj
    rw [← hz₁.choose_spec, ← hz₂.choose_spec] at hadj; exact hι_adj hadj⟩
  exact hG.comap hom (fun ⟨_, hz₁⟩ ⟨_, hz₂⟩ heq ↦ Subtype.ext
    (hz₁.choose_spec.symm.trans ((congrArg ι heq).trans hz₂.choose_spec))) _
    (Walk.IsCycle.of_map (p := c.induce _ hmem) (f := (Embedding.induce _).toHom)
      (by simpa using hc))

private lemma isAcyclic_sum {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsAcyclic) (h₂ : G₂.IsAcyclic) : (G₁ ⊕g G₂).IsAcyclic := by
  rintro (x | y) c hc
  · exact isAcyclic_induce_range_sum h₁ Sum.inl (fun h ↦ h) (by
      rintro a b ⟨a₁, rfl⟩ hadj; rcases b with b₁ | b₂
      exacts [⟨b₁, rfl⟩, False.elim (not_adj_sum_inl_inr a₁ b₂ hadj)]) c hc
  · exact isAcyclic_induce_range_sum h₂ Sum.inr (fun h ↦ h) (by
      rintro a b ⟨_, rfl⟩ hadj; rcases b with _ | b₂
      exacts [False.elim (by simp at hadj), ⟨b₂, rfl⟩]) c hc

private lemma isTree_two_sum_sup_edge {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (u v : W) : ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inr v)).IsTree :=
  ⟨hT.connected.sum_sup_edge hT.connected,
   (isAcyclic_sum hT.isAcyclic hT.isAcyclic).sup_edge_of_not_reachable
     (not_reachable_sum_inl_inr u v)⟩

private lemma isContained_of_subsingleton {X W : Type*} [Subsingleton X] [Nonempty W]
    {G : SimpleGraph X} {T : SimpleGraph W} : G ⊑ T :=
  let ⟨w₀⟩ := ‹Nonempty W›
  ⟨⟨⟨fun _ ↦ w₀, fun {a b} hadj ↦ False.elim (hadj.ne (Subsingleton.elim a b))⟩,
    fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩

private lemma isContained_completeGraph_of_card_le {X : Type*} [Fintype X] {q : ℕ}
    {G : SimpleGraph X} (hle : Fintype.card X ≤ q) : G ⊑ (⊤ : SimpleGraph (Fin q)) :=
  let ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hle :
    Fintype.card X ≤ Fintype.card (Fin q))
  ⟨⟨⟨emb, fun {_ _} hadj ↦ emb.injective.ne hadj.ne⟩, emb.injective⟩⟩

private lemma isContained_completeGraph_two_of_isTree_nontrivial {W : Type*}
    {T : SimpleGraph W} (hT : T.IsTree) [Nontrivial W] : (⊤ : SimpleGraph (Fin 2)) ⊑ T := by
  let w₀ : W := hT.connected.nonempty.some
  obtain ⟨w₂, hadj⟩ := hT.connected.preconnected.exists_adj_of_nontrivial w₀
  let f : Fin 2 → W := fun i ↦ if i = 0 then w₀ else w₂
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [f, hadj.ne, hadj.ne.symm] at hab ⊢⟩⟩
  fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | exact hadj | exact hadj.symm

private noncomputable def isoSumInduceCompl {U : Type*} (F : SimpleGraph U) (S : Set U)
    (hS : ∀ ⦃u v : U⦄, u ∈ S → F.Adj u v → v ∈ S) : ((F.induce S) ⊕g (F.induce Sᶜ)) ≃g F := by
  classical
  refine ⟨Equiv.Set.sumCompl S, ?_⟩
  rintro (⟨u, hu⟩ | ⟨u, hu⟩) (⟨v, hv⟩ | ⟨v, hv⟩)
  · simp [sum_adj]
  · exact ⟨fun h ↦ False.elim (hv (hS hu h)), fun h ↦ False.elim (by simp [sum_adj] at h)⟩
  · exact ⟨fun h ↦ False.elim (hu (hS hv h.symm)), fun h ↦ False.elim (by simp [sum_adj] at h)⟩
  · simp [sum_adj]

private lemma isContained_of_component_and_compl {U V : Type*} {F : SimpleGraph U}
    {G : SimpleGraph V} (C : F.ConnectedComponent) (fC : ↥C → V) (hfC_inj : Function.Injective fC)
    (hfC_adj : ∀ {x₁ x₂ : ↥C}, C.toSimpleGraph.Adj x₁ x₂ → G.Adj (fC x₁) (fC x₂))
    (φ_rem : (F.induce (C.supp)ᶜ).Copy G)
    (hdisj : ∀ (x : ↥C) (y : ↥(C.supp)ᶜ), fC x ≠ φ_rem y) : F ⊑ G := by
  have hiso : (C.toSimpleGraph ⊕g F.induce (C.supp)ᶜ) ≃g F :=
    isoSumInduceCompl F C.supp (fun _ _ hu huv ↦ C.mem_supp_of_adj_mem_supp hu huv)
  refine (isContained_congr_left hiso).mp ⟨⟨⟨Sum.elim fC φ_rem, ?_⟩, ?_⟩⟩
  · rintro (x₁ | y₁) (x₂ | y₂) hadj
    exacts [hfC_adj hadj, False.elim (by simp at hadj), False.elim (by simp at hadj),
      copy_map_adj φ_rem hadj]
  · rintro (x₁ | y₁) (x₂ | y₂) hEq
    exacts [congrArg Sum.inl (hfC_inj hEq), False.elim (hdisj x₁ y₂ hEq),
      False.elim (hdisj x₂ y₁ hEq.symm), congrArg Sum.inr (φ_rem.injective hEq)]

private lemma isContained_sum_inr_sup_edge_of_component {U V₁ V₂ : Type*} {F : SimpleGraph U}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (C : F.ConnectedComponent) {p q : V₂}
    (φC : C.toSimpleGraph.Copy (G₂ ⊔ SimpleGraph.edge p q))
    (φ_rem : (F.induce (C.supp)ᶜ).Copy G₁) :
    F ⊑ ((G₁ ⊕g G₂) ⊔ SimpleGraph.edge (Sum.inr p) (Sum.inr q)) :=
  isContained_of_component_and_compl C (fun x ↦ Sum.inr (φC x))
    (Sum.inr_injective.comp φC.injective)
    (fun {x₁ x₂} hadj_x ↦ by
      rcases copy_map_adj φC hadj_x with hbox | hedge
      · exact Or.inl hbox
      · rw [edge_adj] at hedge
        refine Or.inr ((edge_adj _ _ _ _).mpr ⟨?_, fun hEq ↦ hedge.2 (Sum.inr.inj hEq)⟩)
        rcases hedge.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Sum.inr h1, congrArg Sum.inr h2⟩
        · exact Or.inr ⟨congrArg Sum.inr h1, congrArg Sum.inr h2⟩)
    ⟨⟨fun y ↦ Sum.inl (φ_rem y), fun h ↦ Or.inl (copy_map_adj φ_rem h)⟩,
      Sum.inl_injective.comp φ_rem.injective⟩ (fun _ _ h ↦ by cases h)

private lemma isContained_left_of_isContained_sum_bot_boxProd
    {U V W α : Type*} {F : SimpleGraph U} {H : SimpleGraph V} {T : SimpleGraph W}
    (hno : ∀ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T))
    (h : F ⊑ (H ⊕g ((⊥ : SimpleGraph α) □ T))) : F ⊑ H := by
  classical
  obtain ⟨f⟩ := h
  have h_inl : ∀ u : U, ∃ v : V, f u = Sum.inl v := fun u₀ ↦ by
    cases hfu : f u₀ with
    | inl v => exact ⟨v, rfl⟩
    | inr p =>
      rcases p with ⟨i, w₀⟩; let C := F.connectedComponentMk u₀
      let fC := f.comp (Copy.induce F C.supp)
      have hmem := copy_connected_subset_of_closed C.connected_toSimpleGraph fC
        (s := {z | ∃ w : W, z = Sum.inr (i, w)}) (by
          rintro a b ⟨_, rfl⟩ hadj; rcases b with _ | ⟨_, wb⟩
          · exact False.elim (by simp at hadj)
          · exact hadj.elim (fun h ↦ False.elim h.1)
              (fun h ↦ ⟨wb, congrArg (fun k ↦ Sum.inr (k, wb)) h.2.symm⟩))
        (w₀ := ⟨u₀, rfl⟩) ⟨w₀, hfu⟩
      let g : ↥C → W := fun x ↦ (hmem x).choose
      have hg_spec : ∀ x : ↥C, fC x = Sum.inr (i, g x) := fun x ↦ (hmem x).choose_spec
      exact False.elim (hno C ⟨⟨⟨g, fun {x₁ x₂} hadj ↦ by
        have h' := copy_map_adj fC hadj; rw [hg_spec x₁, hg_spec x₂] at h'
        exact h'.elim (fun h ↦ False.elim h.1) (fun h ↦ h.1)⟩,
        fun x₁ x₂ hEq ↦ by
          have hEq' : g x₁ = g x₂ := hEq
          exact fC.injective (show fC x₁ = fC x₂ by rw [hg_spec x₁, hg_spec x₂, hEq'])⟩⟩)
  let φ : U → V := fun u ↦ (h_inl u).choose
  have hφ_spec : ∀ u : U, f u = Sum.inl (φ u) := fun u ↦ (h_inl u).choose_spec
  refine ⟨⟨⟨φ, fun {u₁ u₂} hadj ↦ ?_⟩, fun u₁ u₂ hEq ↦ ?_⟩⟩
  · have h' := copy_map_adj f hadj; rwa [hφ_spec u₁, hφ_spec u₂] at h'
  · have hEq' : φ u₁ = φ u₂ := hEq
    exact f.injective (show f u₁ = f u₂ by rw [hφ_spec u₁, hφ_spec u₂, congrArg Sum.inl hEq'])

/-- Under `TreeExtCreatesNewComponent F T`, adding any missing edge between distinct vertices of
`(⊥ : SimpleGraph (Fin k)) □ T` creates a copy of some connected component of `F` not contained
in `T`. -/
theorem isContained_bot_boxProd_sup_edge {U W : Type*} {F : SimpleGraph U}
    {T : SimpleGraph W} (hExt : TreeExtCreatesNewComponent F T) {k : ℕ}
    {p q : Fin k × W} (hne : p ≠ q) (hadj : ¬ ((⊥ : SimpleGraph (Fin k)) □ T).Adj p q) :
    ∃ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T) ∧
      C.toSimpleGraph ⊑ (((⊥ : SimpleGraph (Fin k)) □ T) ⊔ SimpleGraph.edge p q) := by
  rcases p with ⟨i, w₁⟩; rcases q with ⟨j, w₂⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨C, hnot, hsub⟩ := hExt.1 (fun h ↦ hne (congrArg (Prod.mk i) h))
      (fun h ↦ hadj (Or.inr ⟨h, rfl⟩))
    exact ⟨C, hnot, isContained_sup_edge_of_emb ⟨Prod.mk i, fun _ _ h ↦ (Prod.mk.inj h).2⟩
      (fun _ _ h ↦ Or.inr ⟨h, rfl⟩) hsub⟩
  · obtain ⟨C, hnot, hsub⟩ := hExt.2 w₁ w₂
    let emb : W ⊕ W ↪ Fin k × W := ⟨Sum.elim (Prod.mk i) (Prod.mk j), by
      rintro (a | a) (b | b) hEq
      exacts [congrArg Sum.inl (congrArg Prod.snd hEq), False.elim (hij (congrArg Prod.fst hEq)),
        False.elim (hij (congrArg Prod.fst hEq).symm), congrArg Sum.inr (congrArg Prod.snd hEq)]⟩
    exact ⟨C, hnot, isContained_sup_edge_of_emb emb (by
      rintro (wa | wa) (wb | wb) hTT <;>
        first | exact Or.inr ⟨hTT, rfl⟩ | exact False.elim (by simp at hTT)) hsub⟩

/-- If `T` is a tree and `TreeExtCreatesNewComponent F T` holds, then `F` has a connected
component not contained in `T` whose induced graph is itself a tree. -/
theorem exists_tree_component_of_treeExtCreatesNewComponent {U W : Type*} {F : SimpleGraph U}
    {T : SimpleGraph W} (hT : T.IsTree) (hExt : TreeExtCreatesNewComponent F T) :
    ∃ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T) ∧ C.toSimpleGraph.IsTree :=
  let ⟨w₀⟩ := hT.connected.nonempty; let ⟨C, hnot, ⟨φ⟩⟩ := hExt.2 w₀ w₀
  ⟨C, hnot, C.connected_toSimpleGraph, (isTree_two_sum_sup_edge hT w₀ w₀).isAcyclic.comap
    φ.toHom φ.injective⟩

private lemma nontrivial_component_of_not_isContained {U W : Type*} {F : SimpleGraph U}
    {T : SimpleGraph W} [Nonempty W] {C : F.ConnectedComponent} (hnot : ¬ (C.toSimpleGraph ⊑ T)) :
    Nontrivial ↥C := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  exact hnot isContained_of_subsingleton

private lemma two_le_card_of_noCompInT {U W : Type*} [Finite U] {F : SimpleGraph U}
    {T : SimpleGraph W} (hT : T.IsTree) (hExt : TreeExtCreatesNewComponent F T)
    (hno : ∀ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T)) : 2 ≤ Nat.card U := by
  obtain ⟨C, _, _⟩ := exists_tree_component_of_treeExtCreatesNewComponent hT hExt
  have := hT.connected.nonempty; have := nontrivial_component_of_not_isContained (hno C)
  obtain ⟨⟨u₁, _⟩, ⟨u₂, _⟩, hne⟩ := exists_pair_ne ↥C
  have hntU : Nontrivial U := ⟨⟨u₁, u₂, fun h ↦ hne (Subtype.ext h)⟩⟩
  have hftU : Fintype U := Fintype.ofFinite U
  rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card

private lemma exists_adj_of_noCompInT {U W : Type*} {F : SimpleGraph U} {T : SimpleGraph W}
    (hT : T.IsTree) (hno : ∀ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T)) (u : U) :
    ∃ v : U, F.Adj u v :=
  let C := F.connectedComponentMk u
  have := hT.connected.nonempty; have := nontrivial_component_of_not_isContained (hno C)
  let ⟨⟨v, _⟩, hadj⟩ := C.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial ⟨u, rfl⟩
  ⟨v, hadj⟩

private lemma exists_deg_one_of_noCompInT {U W : Type*} [Finite U] {F : SimpleGraph U}
    {T : SimpleGraph W} (hT : T.IsTree) (hExt : TreeExtCreatesNewComponent F T)
    (hno : ∀ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T)) :
    ∃ u₀ v₀ : U, u₀ ≠ v₀ ∧ ∀ w : U, F.Adj u₀ w ↔ w = v₀ := by
  classical
  have hftU : Fintype U := Fintype.ofFinite U
  obtain ⟨C, _, hCtree⟩ := exists_tree_component_of_treeExtCreatesNewComponent hT hExt
  have := hT.connected.nonempty; have := nontrivial_component_of_not_isContained (hno C)
  obtain ⟨⟨u₀, hu₀⟩, hdeg⟩ := hCtree.exists_vert_degree_one_of_nontrivial
  obtain ⟨⟨v₀, _⟩, hadj₀, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
  refine ⟨u₀, v₀, fun h ↦ hadj₀.ne (Subtype.ext h),
    fun w ↦ ⟨fun hadj ↦ ?_, fun hEq ↦ hEq ▸ hadj₀⟩⟩
  exact congrArg Subtype.val (huniq ⟨w, C.mem_supp_of_adj_mem_supp hu₀ hadj⟩ hadj)

private lemma natCard_sum_component_compl {U : Type*} [Finite U] {F : SimpleGraph U}
    (C : F.ConnectedComponent) : Nat.card ↥(C.supp)ᶜ + Nat.card ↥C = Nat.card U := by
  classical
  change Nat.card ↥(C.supp)ᶜ + Nat.card ↥C.supp = Nat.card U
  rw [add_comm, ← Nat.card_sum, Nat.card_congr (Equiv.Set.sumCompl C.supp)]

private lemma card_compl_component_le {U : Type*} [Finite U] {F : SimpleGraph U}
    (C : F.ConnectedComponent) : Nat.card ↥(C.supp)ᶜ ≤ Nat.card U - 1 := by
  obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
  have hpos : 1 ≤ Nat.card ↥C := Nat.card_pos_iff.mpr ⟨⟨⟨u₀, hu₀⟩⟩, inferInstance⟩
  have := natCard_sum_component_compl C; omega

end Helpers

/-! ### Clique Plus Copies of `T` -/

section Claim1

/-- If `T` is a tree satisfying `TreeExtCreatesNewComponent F T` and no connected component of a
finite graph `F` is contained in `T`, then the disjoint union of the complete graph on
`Nat.card U - 1` vertices with `k` disjoint copies of `T` is `F`-saturated for every `k : ℕ`. -/
theorem isGraphSaturated_completeGraph_sub_one_sum_bot_boxProd
    {U W : Type*} [Finite U] {F : SimpleGraph U} {T : SimpleGraph W}
    (hT : T.IsTree) (hExt : TreeExtCreatesNewComponent F T)
    (hno : ∀ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T)) (k : ℕ) :
    IsGraphSaturated F
      ((⊤ : SimpleGraph (Fin (Nat.card U - 1))) ⊕g ((⊥ : SimpleGraph (Fin k)) □ T)) := by
  classical
  have hftU : Fintype U := Fintype.ofFinite U
  set q := Nat.card U - 1; set K : SimpleGraph (Fin q) := ⊤
  have hq_eq : q = Fintype.card U - 1 := by simp [q, Nat.card_eq_fintype_card]
  have h2U : 2 ≤ Fintype.card U := by
    simpa [Nat.card_eq_fintype_card] using two_le_card_of_noCompInT hT hExt hno
  have hfreeK : F.Free K := fun ⟨f⟩ ↦ by
    have hle := Fintype.card_le_of_embedding f.toEmbedding
    simp only [Fintype.card_fin] at hle; omega
  rw [isGraphSaturated_iff]
  refine ⟨fun hsub ↦ hfreeK (isContained_left_of_isContained_sum_bot_boxProd hno hsub),
    fun x y hne hadj ↦ ?_⟩
  have h_inl_inr : ∀ (a : Fin q) (p : Fin k × W),
      F ⊑ ((K ⊕g ((⊥ : SimpleGraph (Fin k)) □ T)) ⊔ SimpleGraph.edge (Sum.inl a) (Sum.inr p)) := by
    intro a p; obtain ⟨u₀, v₀, hne₀, huniq₀⟩ := exists_deg_one_of_noCompInT hT hExt hno
    let e0 : {x : U // x ≠ u₀} ≃ Fin q := Fintype.equivFinOfCardEq (by simp [hq_eq])
    let e : {x : U // x ≠ u₀} ≃ Fin q := e0.trans (Equiv.swap (e0 ⟨v₀, hne₀.symm⟩) a)
    have he_v₀ : e ⟨v₀, hne₀.symm⟩ = a := by simp [e]
    let g : U → Fin q ⊕ (Fin k × W) := fun u ↦
      if hu : u = u₀ then Sum.inr p else Sum.inl (e ⟨u, hu⟩)
    have hg_inj : Function.Injective g := fun u₁ u₂ hEq ↦ by
      by_cases h1 : u₁ = u₀ <;> by_cases h2 : u₂ = u₀ <;>
        simp only [g, h1, h2, ↓reduceDIte] at hEq
      · exact h1.trans h2.symm
      · cases hEq
      · cases hEq
      · exact congrArg Subtype.val (e.injective (Sum.inl.inj hEq))
    refine ⟨⟨⟨g, fun {u₁ u₂} hu₁₂ ↦ ?_⟩, hg_inj⟩⟩
    by_cases h1 : u₁ = u₀
    · subst h1; obtain rfl := (huniq₀ u₂).mp hu₁₂
      simp only [g, ↓reduceDIte, hne₀.symm, he_v₀]
      exact Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl, rfl⟩, by simp⟩)
    · by_cases h2 : u₂ = u₀
      · subst h2; obtain rfl := (huniq₀ u₁).mp hu₁₂.symm
        simp only [g, h1, ↓reduceDIte, he_v₀]
        exact Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩)
      · refine Or.inl ?_; simp only [g, h1, ↓reduceDIte, h2, sum_adj_inl, K, top_adj]
        exact e.injective.ne fun hsub ↦ hu₁₂.ne (congrArg Subtype.val hsub)
  rcases x with a | p <;> rcases y with b | qpt
  · exact False.elim (hadj (by simp [K, Sum.inl.inj_iff.ne.mp hne]))
  · exact h_inl_inr a qpt
  · rw [edge_comm]; exact h_inl_inr b p
  · obtain ⟨C, _, ⟨φC⟩⟩ :=
      isContained_bot_boxProd_sup_edge hExt (fun h ↦ hne (congrArg Sum.inr h)) hadj
    have hftC : Fintype ↥(C.supp)ᶜ := Fintype.ofFinite _
    obtain ⟨φ_rem⟩ := isContained_completeGraph_of_card_le (q := q) (G := F.induce (C.supp)ᶜ)
      (by rw [← Nat.card_eq_fintype_card]; exact card_compl_component_le C)
    exact isContained_sum_inr_sup_edge_of_component C φC φ_rem

end Claim1

/-! ### Star Component Case -/

section Claim2

private lemma three_le_card_of_not_isContained_of_isTree {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (hW : 2 ≤ Fintype.card W) {G : SimpleGraph V}
    (hnot : ¬ (G ⊑ T)) : 3 ≤ Fintype.card V := by
  by_contra hlt; push Not at hlt
  have hW_nontriv : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hcases : Fintype.card V ≤ 1 ∨ Fintype.card V = 2 := by omega
  rcases hcases with hle1 | heq2
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
    have := hT.connected.nonempty; exact hnot isContained_of_subsingleton
  · obtain ⟨φK2⟩ := isContained_completeGraph_two_of_isTree_nontrivial hT
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (by simp [heq2] :
      Fintype.card V ≤ Fintype.card (Fin 2))
    exact hnot ⟨φK2.comp ⟨⟨emb, fun {a b} hab ↦ emb.injective.ne hab.ne⟩, emb.injective⟩⟩

/-- If `T` is a finite tree with at least two vertices satisfying `TreeExtCreatesNewComponent F T`,
no connected component of `F` is contained in `T`, and `F` has a star connected component, then
every residue class `c` modulo `Fintype.card W` contains a finite graph `H` on `Fin n` such that
`H ⊕g ((⊥ : SimpleGraph (Fin k)) □ T)` is `F`-saturated for every `k : ℕ`. -/
theorem exists_blueprint_of_star_component {U W : Type*} [Finite U] [Fintype W]
    (F : SimpleGraph U) (T : SimpleGraph W) (hT : T.IsTree)
    (hExt : TreeExtCreatesNewComponent F T)
    (hno : ∀ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T)) (hW : 2 ≤ Fintype.card W)
    (hstar : ∃ (C₀ : F.ConnectedComponent) (center : ↥C₀), C₀.toSimpleGraph = starGraph center)
    (c : ℕ) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), n ≡ c [MOD Fintype.card W] ∧
      ∀ k : ℕ, IsGraphSaturated F (H ⊕g SimpleGraph.boxProd (⊥ : SimpleGraph (Fin k)) T) := by
  classical
  have hftU : Fintype U := Fintype.ofFinite U; obtain ⟨C₀, center, hC₀star⟩ := hstar
  have hC₀_three : 3 ≤ Fintype.card ↥C₀ :=
    three_le_card_of_not_isContained_of_isTree hT hW (hno C₀)
  let ℓ := Fintype.card ↥C₀ - 1; have hℓ : 2 ≤ ℓ := by omega
  let q := Nat.card U - 1
  have hq_eq : q = Fintype.card U - 1 := by simp [q, Nat.card_eq_fintype_card]
  have h2U : 2 ≤ Fintype.card U := by
    simpa [Nat.card_eq_fintype_card] using two_le_card_of_noCompInT hT hExt hno
  let r := Fintype.card W; have hr_pos : 0 < r := by omega
  let m := (c + r - q % r) % r
  have hm_mod : q + m ≡ c [MOD r] := add_mod_compl_modEq q c r hr_pos
  let t := (ℓ - 1) * m + 1; let V_H := Fin q ⊕ (Fin m ⊕ (Fin t × W))
  let K : SimpleGraph (Fin q) := ⊤
  let H_star : SimpleGraph V_H :=
    K ⊕g ((⊥ : SimpleGraph (Fin m)) ⊕g ((⊥ : SimpleGraph (Fin t)) □ T))
  have hHstar_free : F.Free H_star := fun hsub ↦ by
    obtain ⟨φ⟩ := isContained_left_of_isContained_sum_bot_boxProd hno
      ((isContained_congr_right Iso.sumAssoc.symm).mp hsub)
    have h_inl : ∀ u : U, ∃ a : Fin q, φ u = Sum.inl a := fun u ↦ by
      obtain ⟨v, huv⟩ := exists_adj_of_noCompInT hT hno u; have hadj := copy_map_adj φ huv
      cases hfu : φ u with
      | inl a => exact ⟨a, rfl⟩
      | inr _ => rw [hfu] at hadj; cases hfv : φ v <;> (rw [hfv] at hadj; simp at hadj)
    let ψ : U → Fin q := fun u ↦ (h_inl u).choose
    have hψ_spec : ∀ u, φ u = Sum.inl (ψ u) := fun u ↦ (h_inl u).choose_spec
    have hle := Fintype.card_le_of_embedding ⟨ψ, fun u₁ u₂ hEq ↦
      φ.injective (show φ u₁ = φ u₂ by rw [hψ_spec u₁, hψ_spec u₂, hEq])⟩
    simp only [Fintype.card_fin] at hle; omega
  obtain ⟨H, hHstar_le, hHsat⟩ := exists_isGraphSaturated_ge hHstar_free
  have hnew_inc : ∀ x y : V_H, H.Adj x y → (∃ b : Fin m, x = Sum.inr (Sum.inl b)) ∨
      (∃ b : Fin m, y = Sum.inr (Sum.inl b)) ∨ H_star.Adj x y := by
    intro x y hadj; by_contra hnot; push Not at hnot; rcases hnot with ⟨hx, hy, hnot_star⟩
    let emb : Fin q ⊕ (Fin t × W) ↪ V_H := ⟨Sum.elim Sum.inl (fun z ↦ Sum.inr (Sum.inr z)), by
      rintro (a₁ | z₁) (a₂ | z₂) hEq
      · exact congrArg Sum.inl (Sum.inl.inj hEq)
      · cases hEq
      · cases hEq
      · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj hEq))⟩
    have hpre : ∀ z : V_H, (∀ b : Fin m, z ≠ Sum.inr (Sum.inl b)) → ∃ z₀, emb z₀ = z := by
      rintro (a | (b | z)) hz
      · exact ⟨Sum.inl a, rfl⟩
      · exact False.elim (hz b rfl)
      · exact ⟨Sum.inr z, rfl⟩
    obtain ⟨x₀, rfl⟩ := hpre x hx; obtain ⟨y₀, rfl⟩ := hpre y hy
    have hmap : ∀ ⦃a b : Fin q ⊕ (Fin t × W)⦄,
        (K ⊕g ((⊥ : SimpleGraph (Fin t)) □ T)).Adj a b → H.Adj (emb a) (emb b) := by
      rintro (a₁ | z₁) (a₂ | z₂) h <;> exact hHstar_le h
    have hadj₀ : ¬ (K ⊕g ((⊥ : SimpleGraph (Fin t)) □ T)).Adj x₀ y₀ := fun h ↦ hnot_star
      (by rcases x₀ with a₁ | z₁ <;> rcases y₀ with a₂ | z₂ <;> exact h)
    obtain ⟨φ⟩ := isContained_sup_edge_of_emb emb hmap
      ((isGraphSaturated_completeGraph_sub_one_sum_bot_boxProd hT hExt hno t).isContained_sup_edge
        (fun h ↦ hadj.ne (congrArg emb h)) hadj₀)
    exact hHsat.free ⟨⟨φ, fun {u₁ u₂} hu ↦ by
      rcases copy_map_adj φ hu with hbase | hedge
      · exact hbase
      · rw [edge_adj] at hedge
        rcases hedge.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2]]
        exacts [hadj, hadj.symm]⟩, φ.injective⟩
  have hnbr_lt : ∀ b : Fin m, (Finset.univ.filter fun z : Fin t × W ↦
      H.Adj (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr z))).card < ℓ := by
    intro b; by_contra hge; push Not at hge
    let N := Finset.univ.filter fun z : Fin t × W ↦
      H.Adj (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr z))
    have hcard_leaves : Fintype.card {x : ↥C₀ // x ≠ center} = ℓ := by
      have h1 := Fintype.card_subtype_compl (fun x : ↥C₀ ↦ x = center)
      simp only [Fintype.card_unique] at h1; exact h1
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (by
      rw [hcard_leaves, Fintype.card_coe]; exact hge :
      Fintype.card {x : ↥C₀ // x ≠ center} ≤ Fintype.card ↥N)
    let fC : ↥C₀ → V_H := fun x ↦
      if hx : x = center then Sum.inr (Sum.inl b) else Sum.inr (Sum.inr (emb ⟨x, hx⟩).1)
    have hfC_inj : Function.Injective fC := fun x₁ x₂ hEq ↦ by
      by_cases h1 : x₁ = center <;> by_cases h2 : x₂ = center <;>
        simp only [fC, h1, h2, ↓reduceDIte] at hEq
      · exact h1.trans h2.symm
      · cases hEq
      · cases hEq
      · exact congrArg Subtype.val (emb.injective (Subtype.ext (Sum.inr.inj (Sum.inr.inj hEq))))
    have hfC_adj : ∀ {x₁ x₂ : ↥C₀}, C₀.toSimpleGraph.Adj x₁ x₂ → H.Adj (fC x₁) (fC x₂) := by
      intro x₁ x₂ hadj; rw [hC₀star, starGraph_adj] at hadj
      rcases hadj with ⟨hne_x, rfl | rfl⟩
      · simp only [fC, ↓reduceDIte, hne_x.symm]
        exact (Finset.mem_filter.mp (emb ⟨x₂, hne_x.symm⟩).2).2
      · simp only [fC, ↓reduceDIte, hne_x]
        exact (Finset.mem_filter.mp (emb ⟨x₁, hne_x⟩).2).2.symm
    have hftC : Fintype ↥(C₀.supp)ᶜ := Fintype.ofFinite _
    obtain ⟨φ_rem⟩ := isContained_completeGraph_of_card_le (q := q) (G := F.induce (C₀.supp)ᶜ)
      (by rw [← Nat.card_eq_fintype_card]; exact card_compl_component_le C₀)
    exact hHsat.free (isContained_of_component_and_compl C₀ fC hfC_inj hfC_adj
      ⟨⟨fun y ↦ Sum.inl (φ_rem y), fun h ↦ hHstar_le (copy_map_adj φ_rem h)⟩,
        Sum.inl_injective.comp φ_rem.injective⟩
      (fun x _ hEq ↦ by dsimp [fC] at hEq; split_ifs at hEq))
  have hj₀_ex : ∃ j₀ : Fin t, ∀ b : Fin m, ∀ w : W,
      ¬ H.Adj (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr (j₀, w))) := by
    let S_bad : Finset (Fin t) := Finset.univ.biUnion fun b : Fin m ↦
      (Finset.univ.filter fun z : Fin t × W ↦
        H.Adj (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr z))).image Prod.fst
    have hcard_bad : S_bad.card < t := calc
      S_bad.card ≤ ∑ b : Fin m, ((Finset.univ.filter fun z : Fin t × W ↦
            H.Adj (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr z))).image Prod.fst).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ b : Fin m, (Finset.univ.filter fun z : Fin t × W ↦
            H.Adj (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr z))).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ _ : Fin m, (ℓ - 1) := Finset.sum_le_sum fun b _ ↦ Nat.le_pred_of_lt (hnbr_lt b)
      _ = (ℓ - 1) * m := by simp [Nat.mul_comm]
      _ < t := Nat.lt_succ_self _
    have hex : ∃ j₀ : Fin t, j₀ ∉ S_bad := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card (s := Finset.univ) (t := S_bad) (fun j _ ↦ hall j)
      simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
    obtain ⟨j₀, hj₀⟩ := hex
    exact ⟨j₀, fun b w hadj ↦ hj₀ (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b,
      Finset.mem_image.mpr ⟨(j₀, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩⟩)⟩
  obtain ⟨j₀, hj₀⟩ := hj₀_ex
  have hj₀_iso : ∀ w : W, ∀ v : V_H, H.Adj (Sum.inr (Sum.inr (j₀, w))) v →
      ∃ w' : W, v = Sum.inr (Sum.inr (j₀, w')) ∧ T.Adj w w' := fun w v hadj ↦ by
    rcases hnew_inc _ _ hadj with ⟨b, hEq⟩ | ⟨b, rfl⟩ | hstar_adj
    · cases hEq
    · exact False.elim (hj₀ b w hadj.symm)
    · rcases v with _ | (_ | ⟨j, w'⟩)
      · exact False.elim (by simp [H_star] at hstar_adj)
      · exact False.elim (by simp [H_star] at hstar_adj)
      · rcases hstar_adj with ⟨hbot, _⟩ | ⟨hTadj, hfst⟩
        · exact False.elim hbot
        · change j₀ = j at hfst; exact ⟨w', by rw [← hfst], hTadj⟩
  let n := Fintype.card V_H
  have hn_mod : n ≡ c [MOD r] := by
    have hn_eq : n = q + m + t * r := by simp [n, V_H, r, Nat.add_assoc]
    rw [hn_eq]; calc q + m + t * r ≡ q + m + 0 [MOD r] :=
        Nat.ModEq.add_left _ (by rw [Nat.ModEq, Nat.mul_mod_left, Nat.zero_mod])
      _ ≡ c [MOD r] := hm_mod
  let eH : V_H ≃ Fin n := Fintype.equivFin V_H
  refine ⟨n, H.map eH.toEmbedding, hn_mod, fun k ↦ ?_⟩
  refine (Iso.sumCongr (Iso.map eH H) Iso.refl).isGraphSaturated_iff_right.mp ?_
  rw [isGraphSaturated_iff]
  refine ⟨fun hsub ↦ hHsat.free (isContained_left_of_isContained_sum_bot_boxProd hno hsub),
    fun x y hne hadj ↦ ?_⟩
  by_cases hI : (∃ b : Fin m, x = Sum.inl (Sum.inr (Sum.inl b))) ∨
      (∃ b : Fin m, y = Sum.inl (Sum.inr (Sum.inl b)))
  · have h_aux : ∀ (b : Fin m) (z : V_H ⊕ (Fin k × W)), Sum.inl (Sum.inr (Sum.inl b)) ≠ z →
        ¬ (H ⊕g ((⊥ : SimpleGraph (Fin k)) □ T)).Adj (Sum.inl (Sum.inr (Sum.inl b))) z →
        F ⊑ ((H ⊕g ((⊥ : SimpleGraph (Fin k)) □ T)) ⊔
          SimpleGraph.edge (Sum.inl (Sum.inr (Sum.inl b))) z) := by
      intro b z hne_bz hadj_bz; rcases z with v | ⟨i, w⟩
      · exact isContained_sum_inl_sup_edge
          (hHsat.isContained_sup_edge (fun h ↦ hne_bz (congrArg Sum.inl h)) hadj_bz)
      · obtain ⟨φ⟩ := hHsat.isContained_sup_edge
          (show (Sum.inr (Sum.inl b) : V_H) ≠ Sum.inr (Sum.inr (j₀, w)) from fun h ↦ by cases h)
          (hj₀ b w)
        let sw : V_H → V_H ⊕ (Fin k × W) := fun v ↦ match v with
          | Sum.inr (Sum.inr (j, w')) => if j = j₀ then Sum.inr (i, w') else Sum.inl v
          | _ => Sum.inl v
        have hsw_inj : Function.Injective sw := by
          rintro (a₁ | (b₁ | ⟨j₁, w₁⟩)) (a₂ | (b₂ | ⟨j₂, w₂⟩)) hEq <;> dsimp [sw] at hEq
          · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj hEq))
          · cases hEq
          · split_ifs at hEq; cases hEq
          · cases hEq
          · exact congrArg Sum.inr (congrArg Sum.inl
              (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hEq))))
          · split_ifs at hEq; cases hEq
          · split_ifs at hEq; cases hEq
          · split_ifs at hEq; cases hEq
          · by_cases h1 : j₁ = j₀ <;> by_cases h2 : j₂ = j₀ <;>
              simp only [h1, h2, ↓reduceIte] at hEq
            · rw [h1, h2, (Prod.mk.inj (Sum.inr.inj hEq)).2]
            · cases hEq
            · cases hEq
            · exact Sum.inl.inj hEq
        have hsw_adj : ∀ {v₁ v₂ : V_H},
            (H ⊔ SimpleGraph.edge (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr (j₀, w)))).Adj v₁ v₂ →
            ((H ⊕g ((⊥ : SimpleGraph (Fin k)) □ T)) ⊔ SimpleGraph.edge
              (Sum.inl (Sum.inr (Sum.inl b))) (Sum.inr (i, w))).Adj (sw v₁) (sw v₂) := by
          intro v₁ v₂ hv; rcases hv with hH_adj | hedge
          · by_cases hv₁ : ∃ w₁, v₁ = Sum.inr (Sum.inr (j₀, w₁))
            · obtain ⟨w₁, rfl⟩ := hv₁; obtain ⟨w₂, rfl, hTadj⟩ := hj₀_iso w₁ v₂ hH_adj
              simp only [sw, ↓reduceIte]; exact Or.inl (Or.inr ⟨hTadj, rfl⟩)
            · by_cases hv₂ : ∃ w₂, v₂ = Sum.inr (Sum.inr (j₀, w₂))
              · obtain ⟨w₂, rfl⟩ := hv₂; obtain ⟨w₁, hEq₁, _⟩ := hj₀_iso w₂ v₁ hH_adj.symm
                exact False.elim (hv₁ ⟨w₁, hEq₁⟩)
              · have hsw_eq : ∀ v : V_H, (∀ w', v ≠ Sum.inr (Sum.inr (j₀, w'))) →
                    sw v = Sum.inl v := by
                  rintro (_ | (_ | ⟨j', w'⟩)) hno_j₀
                  · rfl
                  · rfl
                  · dsimp [sw]
                    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hno_j₀ w' (by rw [h]))
                rw [hsw_eq v₁ (fun w₁ h ↦ hv₁ ⟨w₁, h⟩), hsw_eq v₂ (fun w₂ h ↦ hv₂ ⟨w₂, h⟩)]
                exact Or.inl hH_adj
          · rw [edge_adj] at hedge
            refine Or.inr ((edge_adj _ _ _ _).mpr ⟨?_, Function.Injective.ne hsw_inj hedge.2⟩)
            rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [Or.inl ⟨rfl, by simp [sw]⟩, Or.inr ⟨by simp [sw], rfl⟩]
        exact ⟨⟨⟨sw ∘ φ, fun hadj_u ↦ hsw_adj (copy_map_adj φ hadj_u)⟩,
          hsw_inj.comp φ.injective⟩⟩
    rcases hI with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact h_aux b y hne hadj
    · rw [edge_comm]; exact h_aux b x hne.symm (fun h ↦ hadj h.symm)
  · push Not at hI; rcases hI with ⟨hxI, hyI⟩
    let step : Fin (t + k) × W → V_H ⊕ (Fin k × W) := fun p ↦
      Sum.elim (fun j ↦ Sum.inl (Sum.inr (Sum.inr (j, p.2)))) (fun i ↦ Sum.inr (i, p.2))
        (finSumFinEquiv.symm p.1)
    let emb : Fin q ⊕ (Fin (t + k) × W) ↪ V_H ⊕ (Fin k × W) :=
      ⟨Sum.elim (fun a ↦ Sum.inl (Sum.inl a)) step, by
        rintro (a₁ | ⟨j₁, w₁⟩) (a₂ | ⟨j₂, w₂⟩) hEq
        · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj hEq))
        · rcases h : finSumFinEquiv.symm j₂ with s | s <;> simp [step, h] at hEq
        · rcases h : finSumFinEquiv.symm j₁ with s | s <;> simp [step, h] at hEq
        · rcases h1 : finSumFinEquiv.symm j₁ with s₁ | s₁ <;>
            rcases h2 : finSumFinEquiv.symm j₂ with s₂ | s₂ <;>
            simp only [step, h1, h2, Sum.elim_inr, Sum.elim_inl] at hEq
          · have h12 := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hEq)))
            exact congrArg Sum.inr (Prod.ext (finSumFinEquiv.symm.injective
              (by rw [h1, h2, h12.1])) h12.2)
          · cases hEq
          · cases hEq
          · have h12 := Prod.mk.inj (Sum.inr.inj hEq)
            exact congrArg Sum.inr (Prod.ext (finSumFinEquiv.symm.injective
              (by rw [h1, h2, h12.1])) h12.2)⟩
    have hpre : ∀ z : V_H ⊕ (Fin k × W), (∀ b : Fin m, z ≠ Sum.inl (Sum.inr (Sum.inl b))) →
        ∃ z₀ : Fin q ⊕ (Fin (t + k) × W), emb z₀ = z := by
      rintro ((a | (b | ⟨j, w⟩)) | ⟨i, w⟩) hz
      · exact ⟨Sum.inl a, rfl⟩
      · exact False.elim (hz b rfl)
      · refine ⟨Sum.inr (Fin.castAdd k j, w), ?_⟩; change step (Fin.castAdd k j, w) = _
        have hca := finSumFinEquiv.symm_apply_apply (Sum.inl j (α := Fin t) (β := Fin k))
        dsimp [step]; rw [show Fin.castAdd k j = finSumFinEquiv (Sum.inl j) from rfl, hca]; rfl
      · refine ⟨Sum.inr (Fin.natAdd t i, w), ?_⟩; change step (Fin.natAdd t i, w) = _
        have hna := finSumFinEquiv.symm_apply_apply (Sum.inr i (α := Fin t) (β := Fin k))
        dsimp [step]; rw [show Fin.natAdd t i = finSumFinEquiv (Sum.inr i) from rfl, hna]; rfl
    obtain ⟨x₀, rfl⟩ := hpre x hxI; obtain ⟨y₀, rfl⟩ := hpre y hyI
    have hmap : ∀ ⦃a b : Fin q ⊕ (Fin (t + k) × W)⦄,
        (K ⊕g ((⊥ : SimpleGraph (Fin (t + k))) □ T)).Adj a b →
        (H ⊕g ((⊥ : SimpleGraph (Fin k)) □ T)).Adj (emb a) (emb b) := by
      rintro (a₁ | ⟨j₁, w₁⟩) (a₂ | ⟨j₂, w₂⟩) h
      · exact hHstar_le h
      · exact False.elim (by simp at h)
      · exact False.elim (by simp at h)
      · rcases h with ⟨hbot, _⟩ | ⟨hTadj, hfst⟩
        · exact False.elim hbot
        · change j₁ = j₂ at hfst; subst hfst
          change (H ⊕g ((⊥ : SimpleGraph (Fin k)) □ T)).Adj (step (j₁, w₁)) (step (j₁, w₂))
          dsimp [step]; cases h1 : finSumFinEquiv.symm j₁ with
          | inl s => exact hHstar_le (show H_star.Adj (Sum.inr (Sum.inr (s, w₁)))
              (Sum.inr (Sum.inr (s, w₂))) from Or.inr ⟨hTadj, rfl⟩)
          | inr s => exact Or.inr ⟨hTadj, rfl⟩
    exact isContained_sup_edge_of_emb emb hmap
      ((isGraphSaturated_completeGraph_sub_one_sum_bot_boxProd hT hExt hno
        (t + k)).isContained_sup_edge (fun h ↦ hne (congrArg emb h)) (fun h ↦ hadj (hmap h)))

end Claim2

end Papers.arxiv_2401_10847
