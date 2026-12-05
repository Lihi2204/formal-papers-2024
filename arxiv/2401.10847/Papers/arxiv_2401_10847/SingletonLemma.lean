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

public import Papers.arxiv_2401_10847.SingletonBlueprints
public import Mathlib.Data.ZMod.Defs

import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Data.ZMod.Basic

/-!
# Singleton-Family Saturated Blueprints

This module completes the vertex-cover and split-graph construction for finite graphs without star
connected components and proves the singleton-family saturated blueprint theorem under standard
Lean axioms (`exists_isGraphSaturatedBlueprint_modEq`, `exists_isGraphSaturatedBlueprint_mod`):
whenever a finite graph `F` and a finite tree `T` satisfy `TreeExtCreatesNewComponent F T`, every
residue class modulo `|T|` admits an `F`-saturated blueprint `(H, T)`.

## Main declarations

- `Papers.arxiv_2401_10847.exists_isGraphSaturatedBlueprint_modEq`: existence of an
  `F`-saturated blueprint `(H, T)` in every `Nat.ModEq` residue class modulo `|V(T)|`.
- `Papers.arxiv_2401_10847.exists_isGraphSaturatedBlueprint_mod`: `ZMod r` formulation of the
  singleton-family saturated blueprint theorem for `F : SimpleGraph (Fin m)` and
  `T : SimpleGraph (Fin r)`.

## Source correspondence

- `main.tex` (`arXiv:2401.10847`), Section 4,
  Lemma 4, lines 1386–1389, 1517–1519, and 1559–1728:
  `exists_isGraphSaturatedBlueprint_modEq`, `exists_isGraphSaturatedBlueprint_mod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10847

open SimpleGraph

/-! ### Internal Component, Acyclicity, and Containment Helpers -/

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

private lemma ncard_le_card_fintype {X : Type*} [Fintype X] (S : Set X) :
    S.ncard ≤ Fintype.card X := by
  classical
  rw [Set.ncard_eq_toFinset_card']; exact Finset.card_le_univ S.toFinset

private lemma isContained_sum_inl_sup_edge {U V₁ V₂ : Type*} {F : SimpleGraph U}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x y : V₁}
    (h : F ⊑ (G₁ ⊔ SimpleGraph.edge x y)) :
    F ⊑ ((G₁ ⊕g G₂) ⊔ SimpleGraph.edge (Sum.inl x) (Sum.inl y)) := by
  obtain ⟨φ⟩ := h
  refine ⟨⟨⟨Sum.inl ∘ φ, fun {u₁ u₂} hu ↦ ?_⟩, Sum.inl_injective.comp φ.injective⟩⟩
  rcases copy_map_adj φ hu with h1 | hedge
  · exact Or.inl h1
  · rw [edge_adj] at hedge
    refine Or.inr ((edge_adj _ _ _ _).mpr ⟨?_, Sum.inl_injective.ne hedge.2⟩)
    rcases hedge.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg Sum.inl h1, congrArg Sum.inl h2⟩
    · exact Or.inr ⟨congrArg Sum.inl h1, congrArg Sum.inl h2⟩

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

private lemma reachable_induce_of_closed {U : Type*} {F : SimpleGraph U} {S : Set U}
    (hS : ∀ ⦃u v : U⦄, u ∈ S → F.Adj u v → v ∈ S) {u v : U} (hu : u ∈ S) (hv : v ∈ S) :
    (F.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ↔ F.Reachable u v :=
  ⟨fun h ↦ h.map (Embedding.induce S).toHom,
    fun ⟨p⟩ ↦ ⟨p.induce S (mem_of_walk_of_adj_closed hS p hu)⟩⟩

private lemma iso_connectedComponent_induce {U : Type*} {F : SimpleGraph U} {S : Set U}
    (hS : ∀ ⦃u v : U⦄, u ∈ S → F.Adj u v → v ∈ S) (D : (F.induce S).ConnectedComponent) :
    ∃ C : F.ConnectedComponent, C.supp ⊆ S ∧ Nonempty (D.toSimpleGraph ≃g C.toSimpleGraph) := by
  classical
  obtain ⟨⟨u₀, hu₀⟩, hD₀⟩ := D.nonempty_supp; let C := F.connectedComponentMk u₀
  have hCsub : C.supp ⊆ S := fun v hv ↦ let ⟨p⟩ := C.reachable_of_mem_supp rfl hv
    mem_of_walk_of_adj_closed hS p hu₀ v p.end_mem_support
  exact ⟨C, hCsub, ⟨⟨{
    toFun := fun x ↦ ⟨x.1.1, ConnectedComponent.sound
      ((reachable_induce_of_closed hS x.1.2 hu₀).mp (D.reachable_of_mem_supp x.2 hD₀))⟩
    invFun := fun y ↦ ⟨⟨y.1, hCsub y.2⟩, (D.mem_supp_iff _).mpr ((ConnectedComponent.sound
      ((reachable_induce_of_closed hS (hCsub y.2) hu₀).mpr
        (C.reachable_of_mem_supp y.2 rfl))).trans ((D.mem_supp_iff _).mp hD₀))⟩
    left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
    right_inv := fun ⟨_, _⟩ ↦ rfl }, Iff.rfl⟩⟩⟩

private lemma iso_connectedComponent_induce_of_mem {U : Type*} {F : SimpleGraph U} {S : Set U}
    (hS : ∀ ⦃u v : U⦄, u ∈ S → F.Adj u v → v ∈ S) {u₀ : U} (hu₀ : u₀ ∈ S) :
    ∃ D : (F.induce S).ConnectedComponent,
      Nonempty ((F.connectedComponentMk u₀).toSimpleGraph ≃g D.toSimpleGraph) := by
  classical
  let C := F.connectedComponentMk u₀; let D := (F.induce S).connectedComponentMk ⟨u₀, hu₀⟩
  have hCsub : C.supp ⊆ S := fun v hv ↦ let ⟨p⟩ := C.reachable_of_mem_supp rfl hv
    mem_of_walk_of_adj_closed hS p hu₀ v p.end_mem_support
  exact ⟨D, ⟨⟨{
    toFun := fun y ↦ ⟨⟨y.1, hCsub y.2⟩, ConnectedComponent.sound
      ((reachable_induce_of_closed hS (hCsub y.2) hu₀).mpr (C.reachable_of_mem_supp y.2 rfl))⟩
    invFun := fun x ↦ ⟨x.1.1, ConnectedComponent.sound
      ((reachable_induce_of_closed hS x.1.2 hu₀).mp (D.reachable_of_mem_supp x.2 rfl))⟩
    left_inv := fun ⟨_, _⟩ ↦ rfl
    right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }, Iff.rfl⟩⟩⟩

private lemma isContained_boxProd_of_forall_connectedComponent {J W X : Type*} [Fintype J]
    [Finite X] (G : SimpleGraph X) (T : SimpleGraph W)
    (hcomp : ∀ C : G.ConnectedComponent, C.toSimpleGraph ⊑ T)
    (hcard : Nat.card G.ConnectedComponent ≤ Fintype.card J) : G ⊑ ((⊥ : SimpleGraph J) □ T) := by
  classical
  have hft : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let φ : ∀ C : G.ConnectedComponent, C.toSimpleGraph.Copy T := fun C ↦ (hcomp C).some
  have hinj_cc : ∀ {x₁ x₂ : X}, G.connectedComponentMk x₁ = G.connectedComponentMk x₂ →
      φ (G.connectedComponentMk x₁) ⟨x₁, rfl⟩ = φ (G.connectedComponentMk x₂) ⟨x₂, rfl⟩ →
      x₁ = x₂ := fun {x₁ x₂} hC hW ↦ (show ∀ {C₁ C₂ : G.ConnectedComponent}, C₁ = C₂ →
        ∀ {a₁ : ↥C₁} {a₂ : ↥C₂}, φ C₁ a₁ = φ C₂ a₂ → a₁.1 = a₂.1 from
        by rintro C₁ _ rfl a₁ a₂ heq; exact congrArg Subtype.val ((φ C₁).injective heq)) hC hW
  have hadj_cc : ∀ {x₁ x₂ : X}, G.Adj x₁ x₂ →
      T.Adj (φ (G.connectedComponentMk x₁) ⟨x₁, rfl⟩)
        (φ (G.connectedComponentMk x₂) ⟨x₂, rfl⟩) := fun {x₁ x₂} ha ↦
    (show ∀ {C₁ C₂ : G.ConnectedComponent}, C₁ = C₂ → ∀ {a₁ : ↥C₁} {a₂ : ↥C₂},
        G.Adj a₁.1 a₂.1 → T.Adj (φ C₁ a₁) (φ C₂ a₂) from
      by rintro C₁ _ rfl _ _ hb; exact copy_map_adj (φ C₁) hb)
      (ConnectedComponent.connectedComponentMk_eq_of_adj ha) ha
  refine ⟨⟨⟨fun x ↦ (emb (G.connectedComponentMk x), φ (G.connectedComponentMk x) ⟨x, rfl⟩),
    fun {x₁ x₂} ha ↦ Or.inr ⟨hadj_cc ha,
      congrArg emb (ConnectedComponent.connectedComponentMk_eq_of_adj ha)⟩⟩,
    fun _ _ hEq ↦ hinj_cc (emb.injective (congrArg Prod.fst hEq)) (congrArg Prod.snd hEq)⟩⟩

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

private lemma natCard_sum_component_compl {U : Type*} [Finite U] {F : SimpleGraph U}
    (C : F.ConnectedComponent) : Nat.card ↥(C.supp)ᶜ + Nat.card ↥C = Nat.card U := by
  classical
  change Nat.card ↥(C.supp)ᶜ + Nat.card ↥C.supp = Nat.card U
  rw [add_comm, ← Nat.card_sum, Nat.card_congr (Equiv.Set.sumCompl C.supp)]

end Helpers

/-! ### Vertex Covers and Split Graphs -/

section VertexCoverAndSplit

private lemma eq_starGraph_of_connected_of_vertexCoverNum_le_one {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hvc : G.vertexCoverNum ≤ 1) : ∃ center : V, G = starGraph center := by
  obtain ⟨S, hScard, hS⟩ := vertexCoverNum_exists G
  rcases eq_or_lt_of_le (hScard.trans_le hvc) with heq | hlt
  · obtain ⟨center, rfl⟩ := Set.encard_eq_one.mp heq
    refine ⟨center, le_antisymm
      (fun u v huv ↦ by rw [starGraph_adj]; exact ⟨huv.ne, by simpa using hS huv⟩)
      (fun u v huv ↦ ?_)⟩
    rw [starGraph_adj] at huv; rcases huv with ⟨hne, rfl | rfl⟩
    · obtain ⟨_, hadj⟩ := (hconn v u).nonempty_neighborSet_left hne.symm
      rcases hS hadj with rfl | rfl
      · exact (hne rfl).elim
      · exact hadj.symm
    · obtain ⟨_, hadj⟩ := (hconn u v).nonempty_neighborSet_left hne
      rcases hS hadj with rfl | rfl
      · exact (hne rfl).elim
      · exact hadj
  · have hzero : S.encard = 0 := Order.lt_one_iff.mp hlt
    rw [Set.encard_eq_zero] at hzero; subst hzero; rw [isVertexCover_empty] at hS; subst hS
    obtain ⟨center⟩ := hconn.nonempty; have hsub : Subsingleton V := (connected_bot_iff.mp hconn).1
    exact ⟨center, by ext u v; simp [Subsingleton.elim u v]⟩

private lemma two_le_vertexCoverNum_of_no_star {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hnostar : ∀ center : V, G ≠ starGraph center) :
    2 ≤ G.vertexCoverNum.toNat := by
  have hnot : ¬ G.vertexCoverNum ≤ 1 := fun hle ↦
    let ⟨c, hEq⟩ := eq_starGraph_of_connected_of_vertexCoverNum_le_one hconn hle; hnostar c hEq
  have hgt : 1 < G.vertexCoverNum := lt_of_not_ge hnot
  have hcast : ((G.vertexCoverNum.toNat : ℕ) : ℕ∞) = G.vertexCoverNum :=
    ENat.natCast_toNat vertexCoverNum_ne_top_of_finite
  rw [← hcast] at hgt; have hnat : 1 < G.vertexCoverNum.toNat := Nat.cast_lt.mp hgt; omega

private lemma isVertexCover_sum_image {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {S₁ : Set V₁} {S₂ : Set V₂}
    (h₁ : G₁.IsVertexCover S₁) (h₂ : G₂.IsVertexCover S₂) :
    (G₁ ⊕g G₂).IsVertexCover (Sum.inl '' S₁ ∪ Sum.inr '' S₂) := by
  rintro (u | u) (v | v) hadj
  · exact (h₁ hadj).elim (fun h ↦ Or.inl (Or.inl ⟨u, h, rfl⟩))
      (fun h ↦ Or.inr (Or.inl ⟨v, h, rfl⟩))
  · exact False.elim (by simp at hadj)
  · exact False.elim (by simp at hadj)
  · exact (h₂ hadj).elim (fun h ↦ Or.inl (Or.inr ⟨u, h, rfl⟩))
      (fun h ↦ Or.inr (Or.inr ⟨v, h, rfl⟩))

private lemma disjoint_sum_image {V₁ V₂ : Type*} (S₁ : Set V₁) (S₂ : Set V₂) :
    Disjoint (Sum.inl '' S₁) (Sum.inr '' S₂) :=
  Set.disjoint_left.mpr (by rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h)

private lemma ncard_sum_image {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (S₁ : Set V₁) (S₂ : Set V₂) :
    (Sum.inl '' S₁ ∪ Sum.inr '' S₂ : Set (V₁ ⊕ V₂)).ncard = S₁.ncard + S₂.ncard := by
  rw [Set.ncard_union_eq (disjoint_sum_image S₁ S₂) (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective S₁ Sum.inl_injective,
    Set.ncard_image_of_injective S₂ Sum.inr_injective]

private lemma vertexCoverNum_sum {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁ ⊕g G₂).vertexCoverNum = G₁.vertexCoverNum + G₂.vertexCoverNum := by
  apply le_antisymm
  · obtain ⟨S₁, h1c, h1v⟩ := vertexCoverNum_exists G₁
    obtain ⟨S₂, h2c, h2v⟩ := vertexCoverNum_exists G₂
    have hScard : (Sum.inl '' S₁ ∪ Sum.inr '' S₂).encard =
        G₁.vertexCoverNum + G₂.vertexCoverNum := by
      rw [Set.encard_union_eq (disjoint_sum_image S₁ S₂), Sum.inl_injective.encard_image,
        Sum.inr_injective.encard_image, h1c, h2c]
    exact hScard ▸ (isVertexCover_sum_image h1v h2v).vertexCoverNum_le
  · obtain ⟨S, hSc, hSv⟩ := vertexCoverNum_exists (G₁ ⊕g G₂)
    let S₁ : Set V₁ := Sum.inl ⁻¹' S; let S₂ : Set V₂ := Sum.inr ⁻¹' S
    have h1v : G₁.IsVertexCover S₁ :=
      fun u v h ↦ hSv (show (G₁ ⊕g G₂).Adj (.inl u) (.inl v) from h)
    have h2v : G₂.IsVertexCover S₂ :=
      fun u v h ↦ hSv (show (G₁ ⊕g G₂).Adj (.inr u) (.inr v) from h)
    have hSeq : S = Sum.inl '' S₁ ∪ Sum.inr '' S₂ := by ext (u | v) <;> simp [S₁, S₂]
    have hsum : S.encard = S₁.encard + S₂.encard := by
      rw [hSeq, Set.encard_union_eq (disjoint_sum_image S₁ S₂),
        Sum.inl_injective.encard_image, Sum.inr_injective.encard_image]
    calc G₁.vertexCoverNum + G₂.vertexCoverNum ≤ S₁.encard + S₂.encard :=
        add_le_add h1v.vertexCoverNum_le h2v.vertexCoverNum_le
      _ = (G₁ ⊕g G₂).vertexCoverNum := (hSc ▸ hsum).symm

private lemma vertexCoverNum_toNat_sum {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁ ⊕g G₂).vertexCoverNum.toNat = G₁.vertexCoverNum.toNat + G₂.vertexCoverNum.toNat := by
  rw [vertexCoverNum_sum, ENat.toNat_add vertexCoverNum_ne_top_of_finite
    vertexCoverNum_ne_top_of_finite]

private lemma vertexCoverNum_toNat_exists {V : Type*} (G : SimpleGraph V) :
    ∃ S : Set V, S.ncard = G.vertexCoverNum.toNat ∧ G.IsVertexCover S :=
  let ⟨S, hSc, hSv⟩ := vertexCoverNum_exists G; ⟨S, by rw [Set.ncard_def, hSc], hSv⟩

private def splitGraphOn (A B : Type*) : SimpleGraph (A ⊕ B) where
  Adj x y := x ≠ y ∧ (x.isLeft ∨ y.isLeft)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private abbrev splitGraph (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) := splitGraphOn (Fin a) (Fin b)

private lemma vertexCoverNum_splitGraph_le (a b : ℕ) :
    (splitGraph a b).vertexCoverNum ≤ (a : ℕ∞) := by
  let S : Set (Fin a ⊕ Fin b) := Set.range Sum.inl
  have hcov : (splitGraph a b).IsVertexCover S := fun x y hadj ↦ by
    rcases hadj.2 with hx | hy
    · rcases x with xa | xb
      · exact Or.inl ⟨xa, rfl⟩
      · simp at hx
    · rcases y with ya | yb
      · exact Or.inr ⟨ya, rfl⟩
      · simp at hy
  have hcard : S.encard = a := by
    rw [show S = Sum.inl '' Set.univ by simp [S], Sum.inl_injective.encard_image,
      Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact hcard ▸ hcov.vertexCoverNum_le

private lemma copy_splitGraphOn_of_embeddings {X A B : Type*} {G : SimpleGraph X}
    {S : Set X} (hS : G.IsVertexCover S) (eA : ↥S ↪ A) (eB : ↥(Sᶜ : Set X) ↪ B) :
    ∃ φ : G.Copy (splitGraphOn A B),
      (∀ v (hv : v ∈ S), φ v = Sum.inl (eA ⟨v, hv⟩)) ∧
      (∀ v (hv : v ∉ S), φ v = Sum.inr (eB ⟨v, hv⟩)) := by
  classical
  let f : X → A ⊕ B := fun v ↦
    if hv : v ∈ S then Sum.inl (eA ⟨v, hv⟩) else Sum.inr (eB ⟨v, hv⟩)
  have hinj : Function.Injective f := fun v₁ v₂ hEq ↦ by
    by_cases h1 : v₁ ∈ S <;> by_cases h2 : v₂ ∈ S <;> simp only [f, h1, h2, ↓reduceDIte] at hEq
    · exact congrArg Subtype.val (eA.injective (Sum.inl.inj hEq))
    · cases hEq
    · cases hEq
    · exact congrArg Subtype.val (eB.injective (Sum.inr.inj hEq))
  refine ⟨⟨⟨f, fun {v₁ v₂} hv ↦ ⟨hinj.ne hv.ne, (hS hv).elim
    (fun h ↦ Or.inl (by simp [f, h])) (fun h ↦ Or.inr (by simp [f, h]))⟩⟩, hinj⟩,
    fun v hv ↦ by change f v = _; simp [f, hv], fun v hv ↦ by change f v = _; simp [f, hv]⟩

private lemma embedding_of_ncard_le {X A : Type*} [Finite X] [Fintype A] {S : Set X}
    (hle : S.ncard ≤ Fintype.card A) : Nonempty (↥S ↪ A) := by
  classical
  have hftX : Fintype X := Fintype.ofFinite X; refine Function.Embedding.nonempty_of_card_le ?_
  have h1 : Fintype.card ↥S = S.ncard := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  omega

private lemma copy_splitGraph_of_isVertexCover {X : Type*} [Finite X] (a b : ℕ)
    {G : SimpleGraph X} {S : Set X} (hS : G.IsVertexCover S)
    (ha : S.ncard ≤ a) (hb : (Sᶜ : Set X).ncard ≤ b) : G ⊑ splitGraph a b :=
  let ⟨eA⟩ := embedding_of_ncard_le (A := Fin a) (by simpa using ha)
  let ⟨eB⟩ := embedding_of_ncard_le (A := Fin b) (by simpa using hb)
  ⟨(copy_splitGraphOn_of_embeddings hS eA eB).choose⟩

private lemma copy_splitGraph_pin_left {X : Type*} [Finite X] {a b : ℕ}
    {G : SimpleGraph X} {S : Set X} (hS : G.IsVertexCover S)
    (ha : S.ncard ≤ a) (hb : (Sᶜ : Set X).ncard ≤ b)
    {u₀ : X} (hu₀ : u₀ ∈ S) (a₀ : Fin a) :
    ∃ φ : G.Copy (splitGraph a b), φ u₀ = Sum.inl a₀ := by
  obtain ⟨eA0⟩ := embedding_of_ncard_le (A := Fin a) (by simpa using ha)
  obtain ⟨eB⟩ := embedding_of_ncard_le (A := Fin b) (by simpa using hb)
  let eA : ↥S ↪ Fin a := eA0.trans (Equiv.swap (eA0 ⟨u₀, hu₀⟩) a₀).toEmbedding
  obtain ⟨φ, hφ_in, _⟩ := copy_splitGraphOn_of_embeddings hS eA eB
  exact ⟨φ, by rw [hφ_in u₀ hu₀]; simp [eA]⟩

private lemma copy_splitGraph_pin_right {X : Type*} [Finite X] {a b : ℕ}
    {G : SimpleGraph X} {S : Set X} (hS : G.IsVertexCover S)
    (ha : S.ncard ≤ a) (hb : (Sᶜ : Set X).ncard ≤ b)
    {u₀ : X} (hu₀ : u₀ ∉ S) (b₀ : Fin b) :
    ∃ φ : G.Copy (splitGraph a b), φ u₀ = Sum.inr b₀ := by
  obtain ⟨eA⟩ := embedding_of_ncard_le (A := Fin a) (by simpa using ha)
  obtain ⟨eB0⟩ := embedding_of_ncard_le (A := Fin b) (by simpa using hb)
  let eB : ↥(Sᶜ : Set X) ↪ Fin b := eB0.trans (Equiv.swap (eB0 ⟨u₀, hu₀⟩) b₀).toEmbedding
  obtain ⟨φ, _, hφ_out⟩ := copy_splitGraphOn_of_embeddings hS eA eB
  exact ⟨φ, by rw [hφ_out u₀ hu₀]; simp [eB]⟩

private lemma copy_splitGraph_avoid_left {X : Type*} [Finite X] {a b : ℕ}
    {G : SimpleGraph X} {S : Set X} (hS : G.IsVertexCover S)
    (ha : S.ncard ≤ a - 1) (hb : (Sᶜ : Set X).ncard ≤ b) (a₀ : Fin a) :
    ∃ φ : G.Copy (splitGraph a b), ∀ v : X, φ v ≠ Sum.inl a₀ := by
  classical
  have hcard_sub : Fintype.card {x : Fin a // x ≠ a₀} = a - 1 := by simp
  obtain ⟨eA0⟩ :=
    embedding_of_ncard_le (A := {x : Fin a // x ≠ a₀}) (by simpa [hcard_sub] using ha)
  obtain ⟨eB⟩ := embedding_of_ncard_le (A := Fin b) (by simpa using hb)
  obtain ⟨φ, hφ_in, hφ_out⟩ := copy_splitGraphOn_of_embeddings hS
    (eA0.trans (Function.Embedding.subtype _)) eB
  refine ⟨φ, fun v hEq ↦ ?_⟩
  by_cases hv : v ∈ S
  · rw [hφ_in v hv] at hEq; exact (eA0 ⟨v, hv⟩).2 (Sum.inl.inj hEq)
  · rw [hφ_out v hv] at hEq; cases hEq

end VertexCoverAndSplit

/-! ### General Case (No Star Component) -/

section GeneralCase

private lemma copy_sum_bridge_hit {U W : Type*} {F : SimpleGraph U} {T : SimpleGraph W}
    (C₀ : F.ConnectedComponent) (hnot : ¬ (C₀.toSimpleGraph ⊑ T)) {w₁ w₂ : W}
    (φ₀ : C₀.toSimpleGraph.Copy ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl w₁) (Sum.inr w₂))) :
    ∃ y₁ y₂ : ↥C₀, C₀.toSimpleGraph.Adj y₁ y₂ ∧ φ₀ y₁ = Sum.inl w₁ ∧ φ₀ y₂ = Sum.inr w₂ := by
  by_contra hno_bridge; push Not at hno_bridge
  let φTT : C₀.toSimpleGraph.Copy (T ⊕g T) := ⟨⟨φ₀, fun {x₁ x₂} hadj ↦ by
    rcases copy_map_adj φ₀ hadj with hTT | hedge
    · exact hTT
    · rw [edge_adj] at hedge; rcases hedge.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact False.elim (hno_bridge x₁ x₂ hadj h1 h2)
      · exact False.elim (hno_bridge x₂ x₁ hadj.symm h2 h1)⟩, φ₀.injective⟩
  obtain ⟨x₀⟩ := C₀.connected_toSimpleGraph.nonempty
  have hTT_embed : ∀ (s : Set (W ⊕ W)) (proj : W ⊕ W → W),
      (∀ ⦃a b : W ⊕ W⦄, a ∈ s → (T ⊕g T).Adj a b → b ∈ s) →
      (∀ a b, a ∈ s → b ∈ s → proj a = proj b → a = b) →
      (∀ a b, a ∈ s → b ∈ s → (T ⊕g T).Adj a b → T.Adj (proj a) (proj b)) →
      φTT x₀ ∈ s → False := fun s proj hs hinj_s hadj_s hx₀ ↦ by
    have hmem := copy_connected_subset_of_closed C₀.connected_toSimpleGraph φTT hs hx₀
    exact hnot ⟨⟨⟨fun x ↦ proj (φTT x), fun {x₁ x₂} ha ↦
      hadj_s _ _ (hmem x₁) (hmem x₂) (copy_map_adj φTT ha)⟩,
      fun _ _ hEq ↦ φTT.injective (hinj_s _ _ (hmem _) (hmem _) hEq)⟩⟩
  cases hx₀ : φTT x₀ with
  | inl wa =>
    exact hTT_embed {z | ∃ w, z = Sum.inl w} (Sum.elim id id)
      (by
        rintro _ (wb | wb) ⟨_, rfl⟩ hadj
        · exact ⟨wb, rfl⟩
        · exact False.elim (by simp at hadj))
      (by rintro _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ h; exact congrArg Sum.inl h)
      (by rintro _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ h; exact h) ⟨wa, hx₀⟩
  | inr wb =>
    exact hTT_embed {z | ∃ w, z = Sum.inr w} (Sum.elim id id)
      (by
        rintro _ (wa | wb') ⟨_, rfl⟩ hadj
        · exact False.elim (by simp at hadj)
        · exact ⟨wb', rfl⟩)
      (by rintro _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ h; exact congrArg Sum.inr h)
      (by rintro _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ h; exact h) ⟨wb, hx₀⟩

private lemma bridge_cut_unique {V W : Type*} {G : SimpleGraph V} {T : SimpleGraph W}
    {w₁ w₂ : W} (φ₀ : G.Copy ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl w₁) (Sum.inr w₂)))
    {y₁ y₂ : V} (hy₁ : φ₀ y₁ = Sum.inl w₁) (hy₂ : φ₀ y₂ = Sum.inr w₂)
    {u v : V} (hu : ∃ w, φ₀ u = Sum.inl w) (hv : ∃ w, φ₀ v = Sum.inr w) (hadj : G.Adj u v) :
    u = y₁ ∧ v = y₂ := by
  rcases hu with ⟨wu, hwu⟩; rcases hv with ⟨wv, hwv⟩
  have h := copy_map_adj φ₀ hadj; rw [hwu, hwv] at h
  rcases h with hTT | hedge
  · exact False.elim (by simp at hTT)
  · rw [edge_adj] at hedge; rcases hedge.1 with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨φ₀.injective (hwu.trans (h1.trans hy₁.symm)),
        φ₀.injective (hwv.trans (h2.trans hy₂.symm))⟩
    · cases h1

private lemma copy_induce_side_of_bridge {V W : Type*} {G : SimpleGraph V} {T : SimpleGraph W}
    {w₁ w₂ : W} (φ₀ : G.Copy ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl w₁) (Sum.inr w₂)))
    (side : W → W ⊕ W)
    (hadj_side : ∀ x y, ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl w₁) (Sum.inr w₂)).Adj
      (side x) (side y) → T.Adj x y)
    (S : Set V) (hS : ∀ x ∈ S, ∃ w, φ₀ x = side w) :
    ∃ g : ↥S → W, Function.Injective g ∧ (∀ x : ↥S, φ₀ x.1 = side (g x)) ∧
      (∀ {x₁ x₂ : ↥S}, (G.induce S).Adj x₁ x₂ → T.Adj (g x₁) (g x₂)) := by
  let g : ↥S → W := fun x ↦ (hS x.1 x.2).choose
  have hspec : ∀ x : ↥S, φ₀ x.1 = side (g x) := fun x ↦ (hS x.1 x.2).choose_spec
  refine ⟨g, fun x₁ x₂ hEq ↦ Subtype.ext (φ₀.injective (show φ₀ x₁.1 = φ₀ x₂.1 by
    rw [hspec x₁, hspec x₂, hEq])), hspec, fun {x₁ x₂} hadj ↦ ?_⟩
  have h := copy_map_adj φ₀ hadj
  change ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl w₁) (Sum.inr w₂)).Adj (φ₀ x₁.1) (φ₀ x₂.1) at h
  rw [hspec x₁, hspec x₂] at h; exact hadj_side _ _ h

private lemma side_inl_adj {W : Type*} {T : SimpleGraph W} (w₁ w₂ x y : W)
    (h : ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl w₁) (Sum.inr w₂)).Adj (Sum.inl x) (Sum.inl y)) :
    T.Adj x y := by
  rcases h with hTT | hedge
  · exact hTT
  · rw [edge_adj] at hedge; rcases hedge.1 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h

private lemma side_inr_adj {W : Type*} {T : SimpleGraph W} (w₁ w₂ x y : W)
    (h : ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl w₁) (Sum.inr w₂)).Adj (Sum.inr x) (Sum.inr y)) :
    T.Adj x y := by
  rcases h with hTT | hedge
  · exact hTT
  · rw [edge_adj] at hedge; rcases hedge.1 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h

private lemma exists_cover_compl_component {U : Type*} [Finite U] {F : SimpleGraph U}
    (C₀ : F.ConnectedComponent) :
    ∃ S_rem : Set ↥(C₀.supp)ᶜ, (F.induce (C₀.supp)ᶜ).IsVertexCover S_rem ∧
      S_rem.ncard + C₀.toSimpleGraph.vertexCoverNum.toNat = F.vertexCoverNum.toNat ∧
      Nat.card ↥(C₀.supp)ᶜ + Nat.card ↥C₀ = Nat.card U := by
  have hiso : ((F.induce (C₀.supp)ᶜ) ⊕g C₀.toSimpleGraph) ≃g F := Iso.sumComm.trans
    (isoSumInduceCompl F C₀.supp (fun _ _ hu huv ↦ C₀.mem_supp_of_adj_mem_supp hu huv))
  obtain ⟨S_rem, hcard, hcov⟩ := vertexCoverNum_toNat_exists (F.induce (C₀.supp)ᶜ)
  refine ⟨S_rem, hcov, ?_, natCard_sum_component_compl C₀⟩
  rw [← vertexCoverNum_congr hiso, vertexCoverNum_toNat_sum, hcard]

private lemma sum_cover_bounds {U : Type*} [Finite U] {F : SimpleGraph U}
    (C₀ : F.ConnectedComponent) (P : Set ↥C₀) {S_rem : Set ↥(C₀.supp)ᶜ}
    (hSrem : (F.induce (C₀.supp)ᶜ).IsVertexCover S_rem) (S_sub : Set ↥P)
    (hSsub : (C₀.toSimpleGraph.induce P).IsVertexCover S_sub) (σ m : ℕ)
    (hcard : S_rem.ncard + S_sub.ncard ≤ σ - 1)
    (hm : Nat.card ↥(C₀.supp)ᶜ + Nat.card ↥C₀ ≤ m) :
    ((F.induce (C₀.supp)ᶜ) ⊕g (C₀.toSimpleGraph.induce P)).IsVertexCover
        (Sum.inl '' S_rem ∪ Sum.inr '' S_sub) ∧
      (Sum.inl '' S_rem ∪ Sum.inr '' S_sub).ncard ≤ σ - 1 ∧
      ((Sum.inl '' S_rem ∪ Sum.inr '' S_sub)ᶜ : Set (↥(C₀.supp)ᶜ ⊕ ↥P)).ncard ≤ m := by
  refine ⟨isVertexCover_sum_image hSrem hSsub, by rw [ncard_sum_image]; exact hcard, ?_⟩
  classical
  have hft1 : Fintype ↥(C₀.supp)ᶜ := Fintype.ofFinite _
  have hft2 : Fintype ↥C₀ := Fintype.ofFinite _; have hft3 : Fintype ↥P := Fintype.ofFinite _
  have h1 := ncard_le_card_fintype (Sum.inl '' S_rem ∪ Sum.inr '' S_sub)ᶜ
  rw [Fintype.card_sum] at h1
  have h2 : Fintype.card ↥P ≤ Fintype.card ↥C₀ := Fintype.card_subtype_le (· ∈ P)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hm; omega

private lemma isContained_split_bridge {U W V_H : Type*} {F : SimpleGraph U} {T : SimpleGraph W}
    {H_star H : SimpleGraph V_H} (hHH : H_star ≤ H) (C₀ : F.ConnectedComponent)
    (P : Set ↥C₀) {u₀ v₀ : ↥C₀} (hu₀ : u₀ ∈ P) (hv₀ : v₀ ∉ P)
    (hcut : ∀ ⦃u v : ↥C₀⦄, u ∈ P → v ∉ P → C₀.toSimpleGraph.Adj u v → u = u₀ ∧ v = v₀)
    {k : ℕ} {x_H : V_H} {i : Fin k} {w : W}
    (ψ : ((F.induce (C₀.supp)ᶜ) ⊕g (C₀.toSimpleGraph.induce P)).Copy H_star)
    (hψ_pin : ψ (Sum.inr ⟨u₀, hu₀⟩) = x_H)
    (gT : ↥(Pᶜ : Set ↥C₀) → W) (hgT_inj : Function.Injective gT)
    (hgT_adj : ∀ {x₁ x₂ : ↥(Pᶜ : Set ↥C₀)}, (C₀.toSimpleGraph.induce Pᶜ).Adj x₁ x₂ →
      T.Adj (gT x₁) (gT x₂))
    (hgT_pin : gT ⟨v₀, hv₀⟩ = w) :
    F ⊑ ((H ⊕g ((⊥ : SimpleGraph (Fin k)) □ T)) ⊔
      SimpleGraph.edge (Sum.inl x_H) (Sum.inr (i, w))) := by
  classical
  let F_rem := F.induce (C₀.supp)ᶜ; let G₀ := C₀.toSimpleGraph
  have hisoF : (F_rem ⊕g G₀) ≃g F := Iso.sumComm.trans
    (isoSumInduceCompl F C₀.supp (fun _ _ hu huv ↦ C₀.mem_supp_of_adj_mem_supp hu huv))
  let f : ↥(C₀.supp)ᶜ ⊕ ↥C₀ → V_H ⊕ (Fin k × W) := fun z ↦ match z with
    | Sum.inl v => Sum.inl (ψ (Sum.inl v))
    | Sum.inr x => if hx : x ∈ P then Sum.inl (ψ (Sum.inr ⟨x, hx⟩)) else Sum.inr (i, gT ⟨x, hx⟩)
  have hf_inj : Function.Injective f := by
    rintro (v₁ | x₁) (v₂ | x₂) hEq
    · exact congrArg Sum.inl (Sum.inl.inj (ψ.injective (Sum.inl.inj hEq)))
    · by_cases h2 : x₂ ∈ P <;> simp only [f, h2, ↓reduceDIte] at hEq
      · cases ψ.injective (Sum.inl.inj hEq)
      · cases hEq
    · by_cases h1 : x₁ ∈ P <;> simp only [f, h1, ↓reduceDIte] at hEq
      · cases ψ.injective (Sum.inl.inj hEq)
      · cases hEq
    · by_cases h1 : x₁ ∈ P <;> by_cases h2 : x₂ ∈ P <;>
        simp only [f, h1, h2, ↓reduceDIte] at hEq
      · exact congrArg Sum.inr (congrArg Subtype.val
          (Sum.inr.inj (ψ.injective (Sum.inl.inj hEq))))
      · cases hEq
      · cases hEq
      · exact congrArg Sum.inr (congrArg Subtype.val (hgT_inj (Prod.mk.inj (Sum.inr.inj hEq)).2))
  refine (isContained_congr_left hisoF).mp ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  rintro (v₁ | x₁) (v₂ | x₂) hadj_f
  · exact Or.inl (hHH (copy_map_adj ψ hadj_f))
  · exact False.elim (by simp at hadj_f)
  · exact False.elim (by simp at hadj_f)
  · by_cases h1 : x₁ ∈ P <;> by_cases h2 : x₂ ∈ P <;> simp only [f, h1, h2, ↓reduceDIte]
    · exact Or.inl (hHH (copy_map_adj ψ (show (F_rem ⊕g (G₀.induce P)).Adj
        (Sum.inr ⟨x₁, h1⟩) (Sum.inr ⟨x₂, h2⟩) from hadj_f)))
    · obtain ⟨hx1, hx2⟩ := hcut h1 h2 hadj_f; subst hx1; subst hx2; rw [hψ_pin, hgT_pin]
      exact Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩)
    · obtain ⟨hx1, hx2⟩ := hcut h2 h1 hadj_f.symm; subst hx1; subst hx2; rw [hψ_pin, hgT_pin]
      exact Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl, rfl⟩, by simp⟩)
    · exact Or.inl (Or.inr ⟨hgT_adj (x₁ := ⟨x₁, h1⟩) (x₂ := ⟨x₂, h2⟩) hadj_f, rfl⟩)

private lemma exists_blueprint_general_case3 {U W : Type*} [Fintype U]
    {F : SimpleGraph U} {T : SimpleGraph W} (hExt : TreeExtCreatesNewComponent F T)
    (hnostar : ∀ (C : F.ConnectedComponent) (center : ↥C), C.toSimpleGraph ≠ starGraph center)
    {σ m k : ℕ} (hσ : σ = F.vertexCoverNum.toNat) (hm : Fintype.card U ≤ m)
    {H : SimpleGraph (Fin (σ - 1) ⊕ Fin m)} (hHH : splitGraph (σ - 1) m ≤ H)
    (a : Fin (σ - 1)) (i : Fin k) (w : W) :
    F ⊑ ((H ⊕g ((⊥ : SimpleGraph (Fin k)) □ T)) ⊔
      SimpleGraph.edge (Sum.inl (Sum.inl a)) (Sum.inr (i, w))) := by
  classical
  obtain ⟨C₀, hnotC₀, ⟨φ₀_raw⟩⟩ := (treeExtCreatesNewComponent_iff.mp hExt).2 w w
  obtain ⟨y₁_raw, y₂_raw, hy_adj_raw, hy₁_raw, hy₂_raw⟩ := copy_sum_bridge_hit C₀ hnotC₀ φ₀_raw
  let G₀ := C₀.toSimpleGraph
  obtain ⟨S_raw, hS_card_raw, hS_cov_raw⟩ := vertexCoverNum_toNat_exists G₀
  have h_wlog : ∃ (φ₀ : G₀.Copy ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl w) (Sum.inr w)))
      (y₁ y₂ : ↥C₀) (S : Set ↥C₀), G₀.Adj y₁ y₂ ∧ φ₀ y₁ = Sum.inl w ∧ φ₀ y₂ = Sum.inr w ∧
      S.ncard = C₀.toSimpleGraph.vertexCoverNum.toNat ∧ G₀.IsVertexCover S ∧ y₁ ∈ S := by
    by_cases hy1 : y₁_raw ∈ S_raw
    · exact ⟨φ₀_raw, y₁_raw, y₂_raw, S_raw, hy_adj_raw, hy₁_raw, hy₂_raw, hS_card_raw,
        hS_cov_raw, hy1⟩
    · let swT : ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl w) (Sum.inr w)) ≃g
          ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl w) (Sum.inr w)) :=
        ⟨Equiv.sumComm W W, by
          rintro (u₁ | u₁) (u₂ | u₂) <;> simp [sup_adj, edge_adj, and_comm, or_comm]⟩
      exact ⟨swT.toCopy.comp φ₀_raw, y₂_raw, y₁_raw, S_raw, hy_adj_raw.symm,
        by simp [swT, hy₂_raw], by simp [swT, hy₁_raw], hS_card_raw, hS_cov_raw,
        (hS_cov_raw hy_adj_raw).resolve_left hy1⟩
  obtain ⟨φ₀, y₁, y₂, S, _, hy₁, hy₂, hScard, hScov, hy₁S⟩ := h_wlog
  let C₁_set : Set ↥C₀ := {z | ∃ w', φ₀ z = Sum.inl w'}; let C₂_set : Set ↥C₀ := C₁_setᶜ
  have hC₂_iff : ∀ z : ↥C₀, z ∈ C₂_set ↔ ∃ w', φ₀ z = Sum.inr w' := fun z ↦ by
    simp only [C₂_set, Set.mem_compl_iff, C₁_set, Set.mem_ofPred_eq]; cases φ₀ z <;> simp
  have hy₁_mem : y₁ ∈ C₁_set := ⟨w, hy₁⟩; have hy₂_mem : y₂ ∈ C₂_set := (hC₂_iff y₂).mpr ⟨w, hy₂⟩
  have hcut : ∀ ⦃u v : ↥C₀⦄, u ∈ C₁_set → v ∈ C₂_set → G₀.Adj u v → u = y₁ ∧ v = y₂ :=
    fun u v hu hv hadj ↦ bridge_cut_unique φ₀ hy₁ hy₂ hu ((hC₂_iff v).mp hv) hadj
  obtain ⟨S_rem, hSrem_cov, hσ_eq, hcard_sum⟩ := exists_cover_compl_component C₀
  rw [← hσ] at hσ_eq; rw [← Nat.card_eq_fintype_card] at hm
  by_cases hC₂_nt : Nontrivial ↥C₂_set
  · obtain ⟨⟨z, hz⟩, hzne⟩ := exists_ne (⟨y₂, hy₂_mem⟩ : ↥C₂_set)
    have hne_z : z ≠ y₂ := fun h ↦ hzne (Subtype.ext h)
    obtain ⟨p, _⟩ := C₀.connected_toSimpleGraph.exists_isPath z y₂
    have hz'_adj : G₀.Adj z p.snd := p.adj_snd (Walk.not_nil_of_ne hne_z)
    have hz'_mem : p.snd ∈ C₂_set := by
      by_contra hz'1; exact hne_z (hcut (by simpa [C₂_set] using hz'1) hz hz'_adj.symm).2
    have hSC₂_pos : 1 ≤ (S ∩ C₂_set).ncard := (Set.ncard_pos (Set.toFinite _)).mpr
      ((hScov hz'_adj).elim (fun h ↦ ⟨z, h, hz⟩) (fun h ↦ ⟨p.snd, h, hz'_mem⟩))
    have hS_split : (S ∩ C₁_set).ncard + (S ∩ C₂_set).ncard = S.ncard := by
      have hdisj : Disjoint (S ∩ C₁_set) (S ∩ C₂_set) :=
        Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h2 h1
      have hun : S ∩ C₁_set ∪ S ∩ C₂_set = S := by ext x; simp [C₂_set]
      rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hun]
    let S₁ : Set ↥C₁_set := (↑) ⁻¹' S
    have hS₁_card : S₁.ncard = (S ∩ C₁_set).ncard := by
      have him : ((↑) '' S₁ : Set ↥C₀) = S ∩ C₁_set := by
        ext x
        exact ⟨fun ⟨a, hm, hEq⟩ ↦ hEq ▸ ⟨hm, a.2⟩, fun ⟨hxS, hxC⟩ ↦ ⟨⟨x, hxC⟩, hxS, rfl⟩⟩
      rw [← him, Set.ncard_image_of_injective _ Subtype.val_injective]
    obtain ⟨hSu_cov, hSu_card, hSu_compl⟩ := sum_cover_bounds C₀ C₁_set hSrem_cov S₁
      (fun _ _ h ↦ hScov h) σ m (by omega) (by omega)
    obtain ⟨ψ₁, hψ₁_pin⟩ := copy_splitGraph_pin_left hSu_cov hSu_card hSu_compl
      (u₀ := Sum.inr ⟨y₁, hy₁_mem⟩) (Or.inr ⟨⟨y₁, hy₁_mem⟩, hy₁S, rfl⟩) a
    obtain ⟨g₂, hg₂_inj, hg₂_spec, hg₂_adj⟩ := copy_induce_side_of_bridge φ₀ Sum.inr
      (side_inr_adj w w) C₂_set (fun z hz ↦ (hC₂_iff z).mp hz)
    exact isContained_split_bridge hHH C₀ C₁_set hy₁_mem hy₂_mem hcut ψ₁ hψ₁_pin g₂ hg₂_inj
      hg₂_adj (Sum.inr.inj ((hg₂_spec ⟨y₂, hy₂_mem⟩).symm.trans hy₂))
  · rw [not_nontrivial_iff_subsingleton] at hC₂_nt
    have hG₀_vc : 2 ≤ C₀.toSimpleGraph.vertexCoverNum.toNat :=
      two_le_vertexCoverNum_of_no_star C₀.connected_toSimpleGraph (hnostar C₀)
    have hft_rem : Fintype ↥(C₀.supp)ᶜ := Fintype.ofFinite _
    have hcompl_le : (S_remᶜ : Set ↥(C₀.supp)ᶜ).ncard ≤ m :=
      (ncard_le_card_fintype _).trans (by rw [← Nat.card_eq_fintype_card]; omega)
    obtain ⟨ψ_rem, hψ_avoid⟩ := copy_splitGraph_avoid_left hSrem_cov (by omega) hcompl_le a
    obtain ⟨g₁, hg₁_inj, hg₁_spec, hg₁_adj⟩ := copy_induce_side_of_bridge φ₀ Sum.inl
      (side_inl_adj w w) C₁_set (fun _ h ↦ h)
    have hg₁_y₁ : g₁ ⟨y₁, hy₁_mem⟩ = w := Sum.inl.inj ((hg₁_spec ⟨y₁, hy₁_mem⟩).symm.trans hy₁)
    have hisoF : ((F.induce (C₀.supp)ᶜ) ⊕g G₀) ≃g F := Iso.sumComm.trans
      (isoSumInduceCompl F C₀.supp (fun _ _ hu huv ↦ C₀.mem_supp_of_adj_mem_supp hu huv))
    let f : ↥(C₀.supp)ᶜ ⊕ ↥C₀ → (Fin (σ - 1) ⊕ Fin m) ⊕ (Fin k × W) := fun z ↦ match z with
      | Sum.inl v => Sum.inl (ψ_rem v)
      | Sum.inr x => if hx : x ∈ C₁_set then Sum.inr (i, g₁ ⟨x, hx⟩) else Sum.inl (Sum.inl a)
    have hf_inj : Function.Injective f := by
      rintro (v₁ | x₁) (v₂ | x₂) hEq
      · exact congrArg Sum.inl (ψ_rem.injective (Sum.inl.inj hEq))
      · by_cases h2 : x₂ ∈ C₁_set <;> simp only [f, h2, ↓reduceDIte] at hEq
        · cases hEq
        · exact False.elim (hψ_avoid v₁ (Sum.inl.inj hEq))
      · by_cases h1 : x₁ ∈ C₁_set <;> simp only [f, h1, ↓reduceDIte] at hEq
        · cases hEq
        · exact False.elim (hψ_avoid v₂ (Sum.inl.inj hEq).symm)
      · by_cases h1 : x₁ ∈ C₁_set <;> by_cases h2 : x₂ ∈ C₁_set <;>
          simp only [f, h1, h2, ↓reduceDIte] at hEq
        · exact congrArg Sum.inr (congrArg Subtype.val
            (hg₁_inj (Prod.mk.inj (Sum.inr.inj hEq)).2))
        · cases hEq
        · cases hEq
        · exact congrArg Sum.inr (congrArg Subtype.val
            (Subsingleton.elim (⟨x₁, h1⟩ : ↥C₂_set) ⟨x₂, h2⟩))
    refine (isContained_congr_left hisoF).mp ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
    rintro (v₁ | x₁) (v₂ | x₂) hadj_f
    · exact Or.inl (hHH (copy_map_adj ψ_rem hadj_f))
    · exact False.elim (by simp at hadj_f)
    · exact False.elim (by simp at hadj_f)
    · by_cases h1 : x₁ ∈ C₁_set <;> by_cases h2 : x₂ ∈ C₁_set <;>
        simp only [f, h1, h2, ↓reduceDIte]
      · exact Or.inl (Or.inr ⟨hg₁_adj (x₁ := ⟨x₁, h1⟩) (x₂ := ⟨x₂, h2⟩) hadj_f, rfl⟩)
      · obtain ⟨hx1, hx2⟩ := hcut h1 h2 hadj_f; subst hx1; subst hx2; rw [hg₁_y₁]
        exact Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl, rfl⟩, by simp⟩)
      · obtain ⟨hx1, hx2⟩ := hcut h2 h1 hadj_f.symm; subst hx1; subst hx2; rw [hg₁_y₁]
        exact Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩)
      · exact False.elim (hadj_f.ne (congrArg Sum.inr (congrArg Subtype.val
          (Subsingleton.elim (⟨x₁, h1⟩ : ↥C₂_set) ⟨x₂, h2⟩))))

private lemma exists_blueprint_general_case4 {U W : Type*} [Fintype U] [Fintype W]
    {F : SimpleGraph U} {T : SimpleGraph W}
    (hT : T.IsTree) (hExt : TreeExtCreatesNewComponent F T) (hW : 2 ≤ Fintype.card W)
    {σ m k : ℕ} (hσ : σ = F.vertexCoverNum.toNat) (hm : Fintype.card U ≤ m)
    {H : SimpleGraph (Fin (σ - 1) ⊕ Fin m)} (hHH : splitGraph (σ - 1) m ≤ H)
    (b : Fin m) (i : Fin k) (w : W) :
    F ⊑ ((H ⊕g ((⊥ : SimpleGraph (Fin k)) □ T)) ⊔
      SimpleGraph.edge (Sum.inl (Sum.inr b)) (Sum.inr (i, w))) := by
  classical
  have hW_nt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨ℓ, hℓ_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨ℓ', hℓ_adj, hℓ_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hℓ_deg
  obtain ⟨w', hw_adj⟩ := hT.connected.preconnected.exists_adj_of_nontrivial w
  obtain ⟨C₀, hnotC₀, ⟨φ₀⟩⟩ := (treeExtCreatesNewComponent_iff.mp hExt).2 w ℓ
  obtain ⟨y₁, y_ℓ, hy_adj, hy₁, hy_ℓ⟩ := copy_sum_bridge_hit C₀ hnotC₀ φ₀
  let G₀ := C₀.toSimpleGraph; let C₁_set : Set ↥C₀ := {z | ∃ w₀, φ₀ z = Sum.inl w₀}
  let C₂_set : Set ↥C₀ := C₁_setᶜ
  have hC₂_iff : ∀ z : ↥C₀, z ∈ C₂_set ↔ ∃ w₀, φ₀ z = Sum.inr w₀ := fun z ↦ by
    simp only [C₂_set, Set.mem_compl_iff, C₁_set, Set.mem_ofPred_eq]; cases φ₀ z <;> simp
  have hy₁_mem : y₁ ∈ C₁_set := ⟨w, hy₁⟩
  have hy_ℓ_mem : y_ℓ ∈ C₂_set := (hC₂_iff y_ℓ).mpr ⟨ℓ, hy_ℓ⟩
  have hy_ne : y_ℓ ≠ y₁ := fun h ↦ (show y_ℓ ∉ C₁_set from hy_ℓ_mem) (h ▸ hy₁_mem)
  have hcut : ∀ ⦃u v : ↥C₀⦄, u ∈ C₁_set → v ∈ C₂_set → G₀.Adj u v → u = y₁ ∧ v = y_ℓ :=
    fun u v hu hv hadj ↦ bridge_cut_unique φ₀ hy₁ hy_ℓ hu ((hC₂_iff v).mp hv) hadj
  have h_adj_yℓ : ∀ z : ↥C₀, φ₀ z = Sum.inr ℓ' → G₀.Adj y_ℓ z := fun z hz ↦ by
    obtain ⟨p, hp⟩ := C₀.connected_toSimpleGraph.exists_isPath y_ℓ z
    let T₂ := (T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl w) (Sum.inr ℓ)
    have hT₂ := isTree_two_sum_sup_edge hT w ℓ
    let p_one : T₂.Walk (Sum.inr ℓ) (Sum.inr ℓ') :=
      Walk.cons (Or.inl (show (T ⊕g T).Adj (.inr ℓ) (.inr ℓ') from hℓ_adj)) Walk.nil
    have hp_one : p_one.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hℓ_adj.ne])
    have hp_eq := Subtype.mk.inj ((hT₂.isAcyclic.subsingleton_path (φ₀ y_ℓ) (φ₀ z)).elim
      ⟨p.map φ₀.toHom, hp.map φ₀.injective⟩ ⟨p_one.copy hy_ℓ.symm hz.symm, by simpa⟩)
    exact Walk.adj_of_length_eq_one (by simpa [p_one] using congrArg Walk.length hp_eq)
  obtain ⟨S, hScard, hScov⟩ := vertexCoverNum_toNat_exists G₀
  change S.ncard = C₀.toSimpleGraph.vertexCoverNum.toNat at hScard
  let S' : Set ↥C₀ := {z ∈ C₂_set | z ≠ y_ℓ ∧ (z ∈ S ∨ φ₀ z = Sum.inr ℓ')}
  have hy_ℓ_not_S' : y_ℓ ∉ S' := fun ⟨_, hne, _⟩ ↦ hne rfl
  let S'₂ : Set ↥C₂_set := (↑) ⁻¹' S'
  have hS'₂_cov : (G₀.induce C₂_set).IsVertexCover S'₂ := fun u v hadj ↦ by
    have h_nbr : ∀ x y : ↥C₂_set, G₀.Adj x.1 y.1 → x.1 = y_ℓ → φ₀ y.1 = Sum.inr ℓ' := by
      intro x y hxy hx; obtain ⟨wy, hwy⟩ := (hC₂_iff y.1).mp y.2
      have hadj_im := copy_map_adj φ₀ hxy; rw [hx, hy_ℓ, hwy] at hadj_im
      rcases hadj_im with hTT | hedge
      · exact hwy.trans (congrArg Sum.inr (hℓ_uniq wy hTT))
      · rw [edge_adj] at hedge; rcases hedge.1 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
    by_cases hu : u.1 = y_ℓ
    · exact Or.inr ⟨v.2, fun hEq ↦ hadj.ne (Subtype.ext (hu.trans hEq.symm)),
        Or.inr (h_nbr u v hadj hu)⟩
    · by_cases hv : v.1 = y_ℓ
      · exact Or.inl ⟨u.2, hu, Or.inr (h_nbr v u hadj.symm hv)⟩
      · exact (hScov hadj).elim (fun h ↦ Or.inl ⟨u.2, hu, Or.inl h⟩)
          (fun h ↦ Or.inr ⟨v.2, hv, Or.inl h⟩)
  have hS'_eq_ncard : S'₂.ncard = S'.ncard := by
    have him : ((↑) '' S'₂ : Set ↥C₀) = S' := by
      ext z; exact ⟨fun ⟨_, ha, hEq⟩ ↦ hEq ▸ ha, fun hz ↦ ⟨⟨z, hz.1⟩, hz, rfl⟩⟩
    rw [← him, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hS'_le_inter : S'.ncard ≤ (S ∩ C₂_set).ncard := by
    by_cases h_ex : ∃ y_ℓ' : ↥C₀, φ₀ y_ℓ' = Sum.inr ℓ' ∧ y_ℓ' ∉ S
    · obtain ⟨y_ℓ', hy_ℓ'_eq, hy_ℓ'_nS⟩ := h_ex
      have hy_ℓ_S : y_ℓ ∈ S := (hScov (h_adj_yℓ y_ℓ' hy_ℓ'_eq)).resolve_right hy_ℓ'_nS
      have hsub : S' ⊆ insert y_ℓ' ((S ∩ C₂_set) \ {y_ℓ}) := by
        rintro z ⟨hzC₂, hzne, hzS | hzeq⟩
        · exact Set.mem_insert_of_mem _ ⟨⟨hzS, hzC₂⟩, hzne⟩
        · exact Set.mem_insert_iff.mpr (Or.inl (φ₀.injective (hzeq.trans hy_ℓ'_eq.symm)))
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h2 := Set.ncard_insert_le y_ℓ' ((S ∩ C₂_set) \ {y_ℓ})
      have hmem : y_ℓ ∈ S ∩ C₂_set := ⟨hy_ℓ_S, hy_ℓ_mem⟩
      have h3 := Set.ncard_sdiff_singleton_of_mem hmem
      have hpos : 1 ≤ (S ∩ C₂_set).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y_ℓ, hmem⟩
      omega
    · push Not at h_ex; refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro z ⟨hzC₂, _, hzS | hzeq⟩
      · exact ⟨hzS, hzC₂⟩
      · exact ⟨h_ex z hzeq, hzC₂⟩
  have hSC₂_le : (S ∩ C₂_set).ncard ≤ S.ncard := Set.ncard_le_ncard Set.inter_subset_left
  obtain ⟨S_rem, hSrem_cov, hσ_eq, hcard_sum⟩ := exists_cover_compl_component C₀
  rw [← hσ] at hσ_eq; rw [← Nat.card_eq_fintype_card] at hm
  by_cases hlt : S'.ncard < S.ncard
  · obtain ⟨hSu_cov, hSu_card, hSu_compl⟩ := sum_cover_bounds C₀ C₂_set hSrem_cov S'₂
      (fun _ _ h ↦ hS'₂_cov h) σ m (by omega) (by omega)
    have hyℓ_notin :
        Sum.inr (⟨y_ℓ, hy_ℓ_mem⟩ : ↥C₂_set) ∉ (Sum.inl '' S_rem ∪ Sum.inr '' S'₂) := by
      rintro (⟨_, _, h⟩ | ⟨_, hz, h⟩)
      · cases h
      · have hEq := congrArg Subtype.val (Sum.inr.inj h); dsimp at hEq
        rw [← hEq] at hy_ℓ_not_S'; exact hy_ℓ_not_S' hz
    obtain ⟨ψ₂, hψ₂_pin⟩ := copy_splitGraph_pin_right hSu_cov hSu_card hSu_compl hyℓ_notin b
    obtain ⟨g₁, hg₁_inj, hg₁_spec, hg₁_adj⟩ := copy_induce_side_of_bridge φ₀ Sum.inl
      (side_inl_adj w ℓ) C₁_set (fun _ h ↦ h)
    have hcut_rev : ∀ ⦃u v : ↥C₀⦄, u ∈ C₂_set → v ∉ C₂_set → G₀.Adj u v → u = y_ℓ ∧ v = y₁ :=
      fun u v hu hv hadj ↦ let h := hcut (by simpa [C₂_set] using hv) hu hadj.symm; ⟨h.2, h.1⟩
    refine isContained_split_bridge hHH C₀ C₂_set hy_ℓ_mem (fun h ↦ h hy₁_mem) hcut_rev ψ₂ hψ₂_pin
      (fun x ↦ g₁ ⟨x.1, by simpa [C₂_set] using x.2⟩)
      (fun x₁ x₂ hEq ↦ Subtype.ext (congrArg (Subtype.val : ↥C₁_set → ↥C₀) (hg₁_inj hEq)))
      (fun hadj ↦ hg₁_adj hadj) (Sum.inl.inj ((hg₁_spec ⟨y₁, hy₁_mem⟩).symm.trans hy₁))
  · have hEq_card : S'.ncard = S.ncard := Nat.le_antisymm (hS'_le_inter.trans hSC₂_le) (by omega)
    have hSC₂_eq : (S ∩ C₂_set).ncard = S.ncard := by omega
    have hS_sub_C₂ : S ⊆ C₂_set := fun z hzS ↦ by
      by_contra hzC₂
      have hsub : insert z (S ∩ C₂_set) ⊆ S :=
        Set.insert_subset_iff.mpr ⟨hzS, Set.inter_subset_left⟩
      have hle : (insert z (S ∩ C₂_set)).ncard ≤ S.ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite S)
      have hinc : (insert z (S ∩ C₂_set)).ncard = (S ∩ C₂_set).ncard + 1 :=
        Set.ncard_insert_of_notMem (fun h ↦ hzC₂ h.2) (Set.toFinite _)
      omega
    have hy₁_nS : y₁ ∉ S := fun h ↦ hS_sub_C₂ h hy₁_mem
    have hy_ℓ_S : y_ℓ ∈ S := (hScov hy_adj).resolve_left hy₁_nS
    have hS_pos : 1 ≤ S.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y_ℓ, hy_ℓ_S⟩
    have h_exists_yℓ' : ∃ y_ℓ' : ↥C₀, φ₀ y_ℓ' = Sum.inr ℓ' ∧ y_ℓ' ∉ S := by
      by_contra hnone; push Not at hnone
      have hsub : S' ⊆ (S ∩ C₂_set) \ {y_ℓ} := by
        rintro z ⟨hzC₂, hzne, hzS | hzeq⟩
        · exact ⟨⟨hzS, hzC₂⟩, hzne⟩
        · exact ⟨⟨hnone z hzeq, hzC₂⟩, hzne⟩
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_sdiff_singleton_of_mem
        (by exact ⟨hy_ℓ_S, hy_ℓ_mem⟩ : y_ℓ ∈ S ∩ C₂_set)] at hle
      have hpos : 1 ≤ (S ∩ C₂_set).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨y_ℓ, hy_ℓ_S, hy_ℓ_mem⟩
      omega
    obtain ⟨y_ℓ', hy_ℓ'_eq, hy_ℓ'_nS⟩ := h_exists_yℓ'
    have hC₁_singleton : ∀ z ∈ C₁_set, z = y₁ := fun z hz ↦ by
      by_contra hne_z; obtain ⟨p, _⟩ := C₀.connected_toSimpleGraph.exists_isPath z y_ℓ
      have hz'_adj : G₀.Adj z p.snd := p.adj_snd
        (Walk.not_nil_of_ne (fun h ↦ (show y_ℓ ∉ C₁_set from hy_ℓ_mem) (h ▸ hz)))
      have hz'_mem : p.snd ∈ C₁_set := by
        by_contra hz'2; exact hne_z (hcut hz (by simpa [C₂_set] using hz'2) hz'_adj).1
      exact (hScov hz'_adj).elim (fun h ↦ hS_sub_C₂ h hz) (fun h ↦ hS_sub_C₂ h hz'_mem)
    let C_rest : Set ↥C₀ := {z | z ≠ y₁ ∧ z ≠ y_ℓ}
    let G_rest := G₀.induce C_rest; let S_rest : Set ↥C_rest := (↑) ⁻¹' S
    have hS_rest_card : S_rest.ncard = S.ncard - 1 := by
      have him : ((↑) '' S_rest : Set ↥C₀) = S \ {y_ℓ} := by
        ext z; constructor
        · rintro ⟨⟨a, _, ha2⟩, haS, rfl⟩; exact ⟨haS, ha2⟩
        · rintro ⟨hzS, hz2⟩; exact ⟨⟨z, fun h ↦ hy₁_nS (h ▸ hzS), hz2⟩, hzS, rfl⟩
      rw [← Set.ncard_image_of_injective S_rest Subtype.val_injective, him,
        Set.ncard_sdiff_singleton_of_mem hy_ℓ_S]
    obtain ⟨hSu_cov, hSu_card, hSu_compl⟩ := sum_cover_bounds C₀ C_rest hSrem_cov S_rest
      (fun _ _ h ↦ hScov h) σ m (by omega) (by omega)
    have hyℓ'_mem_rest : y_ℓ' ∈ C_rest :=
      ⟨(by intro h; have h' := hy_ℓ'_eq; rw [h, hy₁] at h'; cases h'),
       (by intro h; exact hℓ_adj.ne (Sum.inr.inj (hy_ℓ.symm.trans (h ▸ hy_ℓ'_eq))))⟩
    have hyℓ'_notin :
        Sum.inr (⟨y_ℓ', hyℓ'_mem_rest⟩ : ↥C_rest) ∉ (Sum.inl '' S_rem ∪ Sum.inr '' S_rest) := by
      rintro (⟨_, _, h⟩ | ⟨_, hz, h⟩)
      · cases h
      · have hEq := congrArg Subtype.val (Sum.inr.inj h); dsimp at hEq
        rw [← hEq] at hy_ℓ'_nS; exact hy_ℓ'_nS hz
    obtain ⟨ψ, hψ_pin⟩ := copy_splitGraph_pin_right hSu_cov hSu_card hSu_compl hyℓ'_notin b
    have hisoF : ((F.induce (C₀.supp)ᶜ) ⊕g G₀) ≃g F := Iso.sumComm.trans
      (isoSumInduceCompl F C₀.supp (fun _ _ hu huv ↦ C₀.mem_supp_of_adj_mem_supp hu huv))
    let f : ↥(C₀.supp)ᶜ ⊕ ↥C₀ → (Fin (σ - 1) ⊕ Fin m) ⊕ (Fin k × W) := fun z ↦ match z with
      | Sum.inl v => Sum.inl (ψ (Sum.inl v))
      | Sum.inr x =>
        if hx1 : x = y₁ then Sum.inr (i, w')
        else if hx2 : x = y_ℓ then Sum.inr (i, w) else Sum.inl (ψ (Sum.inr ⟨x, hx1, hx2⟩))
    have hf_inj : Function.Injective f := by
      rintro (v₁ | x₁) (v₂ | x₂) hEq
      · exact congrArg Sum.inl (Sum.inl.inj (ψ.injective (Sum.inl.inj hEq)))
      · by_cases h21 : x₂ = y₁ <;> by_cases h22 : x₂ = y_ℓ <;>
          simp only [f, h21, h22, hy_ne, ↓reduceDIte] at hEq
        all_goals first | cases hEq | cases ψ.injective (Sum.inl.inj hEq)
      · by_cases h11 : x₁ = y₁ <;> by_cases h12 : x₁ = y_ℓ <;>
          simp only [f, h11, h12, hy_ne, ↓reduceDIte] at hEq
        all_goals first | cases hEq | cases ψ.injective (Sum.inl.inj hEq)
      · by_cases h11 : x₁ = y₁ <;> by_cases h12 : x₁ = y_ℓ <;>
          by_cases h21 : x₂ = y₁ <;> by_cases h22 : x₂ = y_ℓ <;>
          simp only [f, h11, h12, h21, h22, hy_ne, ↓reduceDIte] at hEq
        all_goals first
          | exact congrArg Sum.inr (h11.trans h21.symm)
          | exact congrArg Sum.inr (h12.trans h22.symm)
          | exact False.elim (hw_adj.ne.symm (Prod.mk.inj (Sum.inr.inj hEq)).2)
          | exact False.elim (hw_adj.ne (Prod.mk.inj (Sum.inr.inj hEq)).2)
          | cases hEq
          | exact congrArg Sum.inr (congrArg Subtype.val
              (Sum.inr.inj (ψ.injective (Sum.inl.inj hEq))))
    refine (isContained_congr_left hisoF).mp ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
    rintro (v₁ | x₁) (v₂ | x₂) hadj_f
    · exact Or.inl (hHH (copy_map_adj ψ hadj_f))
    · exact False.elim (by simp at hadj_f)
    · exact False.elim (by simp at hadj_f)
    · have hrest_C₂ : ∀ x : ↥C₀, x ≠ y₁ → x ≠ y_ℓ → x ∈ C₂_set := fun x h1 _ ↦ by
        by_contra hx1'; exact h1 (hC₁_singleton x (by simpa [C₂_set] using hx1'))
      have h_yℓ_nbr : ∀ x : ↥C₀, x ≠ y₁ → x ≠ y_ℓ → G₀.Adj y_ℓ x → x = y_ℓ' := by
        intro x hx1 hx2 hadj_x; obtain ⟨wx, hwx⟩ := (hC₂_iff x).mp (hrest_C₂ x hx1 hx2)
        have hadj_im := copy_map_adj φ₀ hadj_x; rw [hy_ℓ, hwx] at hadj_im
        rcases hadj_im with hTT | hedge
        · exact φ₀.injective ((hwx.trans (congrArg Sum.inr (hℓ_uniq wx hTT))).trans hy_ℓ'_eq.symm)
        · rw [edge_adj] at hedge; rcases hedge.1 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
      by_cases h11 : x₁ = y₁ <;> by_cases h21 : x₂ = y₁
      · exact False.elim (hadj_f.ne (congrArg Sum.inr (h11.trans h21.symm)))
      · by_cases h22 : x₂ = y_ℓ
        · simp only [f, h11, ↓reduceDIte, h22, hy_ne]; exact Or.inl (Or.inr ⟨hw_adj.symm, rfl⟩)
        · exact False.elim (h22 (hcut (h11 ▸ hy₁_mem) (hrest_C₂ x₂ h21 h22) hadj_f).2)
      · by_cases h12 : x₁ = y_ℓ
        · simp only [f, h12, h21, hy_ne, ↓reduceDIte]; exact Or.inl (Or.inr ⟨hw_adj, rfl⟩)
        · exact False.elim (h12 (hcut (h21 ▸ hy₁_mem) (hrest_C₂ x₁ h11 h12) hadj_f.symm).2)
      · by_cases h12 : x₁ = y_ℓ <;> by_cases h22 : x₂ = y_ℓ
        · exact False.elim (hadj_f.ne (congrArg Sum.inr (h12.trans h22.symm)))
        · obtain rfl := h_yℓ_nbr x₂ h21 h22 (h12 ▸ hadj_f)
          simp only [f, h12, h21, h22, hy_ne, ↓reduceDIte]
          rw [hψ_pin]; exact Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl, rfl⟩, by simp⟩)
        · obtain rfl := h_yℓ_nbr x₁ h11 h12 (h22 ▸ hadj_f.symm)
          simp only [f, h11, h12, h22, hy_ne, ↓reduceDIte]
          rw [hψ_pin]; exact Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩)
        · simp only [f, h11, ↓reduceDIte, h12, h21, h22]
          exact Or.inl (hHH (copy_map_adj ψ (show ((F.induce (C₀.supp)ᶜ) ⊕g G_rest).Adj
            (Sum.inr ⟨x₁, h11, h12⟩) (Sum.inr ⟨x₂, h21, h22⟩) from hadj_f)))

private lemma exists_blueprint_of_no_star {U W : Type*} [Finite U] [Fintype W]
    (F : SimpleGraph U) (T : SimpleGraph W) (hT : T.IsTree)
    (hExt : TreeExtCreatesNewComponent F T)
    (hno : ∀ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T)) (hW : 2 ≤ Fintype.card W)
    (hnostar : ∀ (C : F.ConnectedComponent) (center : ↥C), C.toSimpleGraph ≠ starGraph center)
    (c : ℕ) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), n ≡ c [MOD Fintype.card W] ∧
      ∀ k : ℕ, IsGraphSaturated F (H ⊕g SimpleGraph.boxProd (⊥ : SimpleGraph (Fin k)) T) := by
  classical
  have hftU : Fintype U := Fintype.ofFinite U
  obtain ⟨C_ex, _, _⟩ := exists_tree_component_of_treeExtCreatesNewComponent hT hExt
  have hCex_vc : 2 ≤ C_ex.toSimpleGraph.vertexCoverNum.toNat :=
    two_le_vertexCoverNum_of_no_star C_ex.connected_toSimpleGraph (hnostar C_ex)
  have hle_vc : C_ex.toSimpleGraph.vertexCoverNum ≤ F.vertexCoverNum :=
    IsContained.vertexCoverNum_le_vertexCoverNum ⟨Copy.induce F C_ex.supp⟩
  let σ := F.vertexCoverNum.toNat
  have hσ_ge : 2 ≤ σ := by
    have h1 : (2 : ℕ∞) ≤ C_ex.toSimpleGraph.vertexCoverNum := by
      rw [← ENat.natCast_toNat (vertexCoverNum_ne_top_of_finite (G := C_ex.toSimpleGraph))]
      exact Nat.cast_le.mpr hCex_vc
    have h2 : (2 : ℕ∞) ≤ ((σ : ℕ) : ℕ∞) := by
      rw [ENat.natCast_toNat (vertexCoverNum_ne_top_of_finite (G := F))]; exact h1.trans hle_vc
    exact Nat.cast_le.mp h2
  let r := Fintype.card W; have hr_pos : 0 < r := by omega
  let base := (c + r - (σ - 1) % r) % r; let m := base + Fintype.card U * r
  have hm_ge : Fintype.card U ≤ m := by
    have : Fintype.card U ≤ Fintype.card U * r := Nat.le_mul_of_pos_right _ hr_pos; omega
  have hm_mod : (σ - 1) + m ≡ c [MOD r] := calc
    (σ - 1) + (base + Fintype.card U * r) = (σ - 1) + base + Fintype.card U * r := by omega
    _ ≡ (σ - 1) + base + 0 [MOD r] :=
      Nat.ModEq.add_left _ (by rw [Nat.ModEq, Nat.mul_mod_left, Nat.zero_mod])
    _ ≡ c [MOD r] := add_mod_compl_modEq (σ - 1) c r hr_pos
  let H_star := splitGraph (σ - 1) m
  have hHstar_free : F.Free H_star := fun hsub ↦ by
    have hle3 : ((σ : ℕ) : ℕ∞) ≤ ((σ - 1 : ℕ) : ℕ∞) := by
      rw [ENat.natCast_toNat (vertexCoverNum_ne_top_of_finite (G := F))]
      exact hsub.vertexCoverNum_le_vertexCoverNum.trans (vertexCoverNum_splitGraph_le _ _)
    have hnat := Nat.cast_le.mp hle3; omega
  obtain ⟨H, hHstar_le, hHsat⟩ := exists_isGraphSaturated_ge hHstar_free
  let V_H := Fin (σ - 1) ⊕ Fin m; let n := Fintype.card V_H
  have hn_mod : n ≡ c [MOD r] := by simpa [n, V_H] using hm_mod
  let eH : V_H ≃ Fin n := Fintype.equivFin V_H
  refine ⟨n, H.map eH.toEmbedding, hn_mod, fun k ↦ ?_⟩
  refine (Iso.sumCongr (Iso.map eH H) Iso.refl).isGraphSaturated_iff_right.mp ?_
  rw [isGraphSaturated_iff]
  refine ⟨fun hsub ↦ hHsat.free (isContained_left_of_isContained_sum_bot_boxProd hno hsub),
    fun x y hne hadj ↦ ?_⟩
  rcases x with x_H | p <;> rcases y with y_H | q
  · exact isContained_sum_inl_sup_edge
      (hHsat.isContained_sup_edge (fun h ↦ hne (congrArg Sum.inl h)) hadj)
  · rcases q with ⟨i, w⟩; rcases x_H with a | b
    · exact exists_blueprint_general_case3 hExt hnostar rfl hm_ge hHstar_le a i w
    · exact exists_blueprint_general_case4 hT hExt hW rfl hm_ge hHstar_le b i w
  · rw [edge_comm]; rcases p with ⟨i, w⟩; rcases y_H with a | b
    · exact exists_blueprint_general_case3 hExt hnostar rfl hm_ge hHstar_le a i w
    · exact exists_blueprint_general_case4 hT hExt hW rfl hm_ge hHstar_le b i w
  · obtain ⟨C₀, _, ⟨φC⟩⟩ :=
      isContained_bot_boxProd_sup_edge hExt (fun h ↦ hne (congrArg Sum.inr h)) hadj
    obtain ⟨S_rem, hSrem_cov, hσ_eq, hcard_sum⟩ := exists_cover_compl_component C₀
    change S_rem.ncard + C₀.toSimpleGraph.vertexCoverNum.toNat = σ at hσ_eq
    have hC₀_vc : 2 ≤ C₀.toSimpleGraph.vertexCoverNum.toNat :=
      two_le_vertexCoverNum_of_no_star C₀.connected_toSimpleGraph (hnostar C₀)
    have hft_rem : Fintype ↥(C₀.supp)ᶜ := Fintype.ofFinite _
    have hm_nat : Nat.card U ≤ m := by rw [Nat.card_eq_fintype_card]; exact hm_ge
    have hcompl_le : (S_remᶜ : Set ↥(C₀.supp)ᶜ).ncard ≤ m :=
      (ncard_le_card_fintype _).trans (by rw [← Nat.card_eq_fintype_card]; omega)
    obtain ⟨φ_rem⟩ := copy_splitGraph_of_isVertexCover (σ - 1) m hSrem_cov (by omega) hcompl_le
    exact isContained_sum_inr_sup_edge_of_component C₀ φC
      ⟨⟨φ_rem, fun h ↦ hHstar_le (copy_map_adj φ_rem h)⟩, φ_rem.injective⟩

end GeneralCase

/-! ### Reduction to `F*` and Main Theorem -/

section MainTheorem

private lemma exists_blueprint_of_noCompInT {U W : Type*} [Finite U] [Fintype W]
    (F : SimpleGraph U) (T : SimpleGraph W) (hT : T.IsTree)
    (hExt : TreeExtCreatesNewComponent F T)
    (hno : ∀ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T)) (c : ℕ) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), n ≡ c [MOD Fintype.card W] ∧
      ∀ k : ℕ, IsGraphSaturated F (H ⊕g SimpleGraph.boxProd (⊥ : SimpleGraph (Fin k)) T) := by
  have hW_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hT.connected.nonempty
  rcases eq_or_lt_of_le hW_pos with hW1 | hW2
  · refine ⟨Nat.card U - 1, ⊤, ?_, fun k ↦
      isGraphSaturated_completeGraph_sub_one_sum_bot_boxProd hT hExt hno k⟩
    rw [← hW1]; exact Nat.modEq_one
  · by_cases hstar :
        ∃ (C₀ : F.ConnectedComponent) (center : ↥C₀), C₀.toSimpleGraph = starGraph center
    · exact exists_blueprint_of_star_component F T hT hExt hno hW2 hstar c
    · push Not at hstar; exact exists_blueprint_of_no_star F T hT hExt hno hW2 hstar c

/-- If a finite graph `F` and a finite tree `T` satisfy `TreeExtCreatesNewComponent F T`, then for
every `c : ℕ` there exist `n : ℕ` and `H : SimpleGraph (Fin n)` such that
`n ≡ c [MOD Fintype.card W]` and `IsGraphSaturatedBlueprint F H T`. -/
theorem exists_isGraphSaturatedBlueprint_modEq {U W : Type*} [Finite U] [Fintype W]
    (F : SimpleGraph U) (T : SimpleGraph W) (hT : T.IsTree)
    (hExt : TreeExtCreatesNewComponent F T) (c : ℕ) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      n ≡ c [MOD Fintype.card W] ∧ IsGraphSaturatedBlueprint F H T := by
  classical
  let S_star : Set U := {u : U | ¬ ((F.connectedComponentMk u).toSimpleGraph ⊑ T)}
  let F_star := F.induce S_star; let F_T := F.induce S_starᶜ
  have hclosed_star : ∀ ⦃u v : U⦄, u ∈ S_star → F.Adj u v → v ∈ S_star := fun u v hu hadj ↦ by
    change ¬ ((F.connectedComponentMk v).toSimpleGraph ⊑ T)
    rw [← ConnectedComponent.connectedComponentMk_eq_of_adj hadj]; exact hu
  have hclosed_compl : ∀ ⦃u v : U⦄, u ∈ S_starᶜ → F.Adj u v → v ∈ S_starᶜ :=
    fun _ _ hu hadj hv ↦ hu (hclosed_star hv hadj.symm)
  have hisoF : (F_star ⊕g F_T) ≃g F := isoSumInduceCompl F S_star hclosed_star
  have hno_star : ∀ D : F_star.ConnectedComponent, ¬ (D.toSimpleGraph ⊑ T) := fun D hDT ↦ by
    obtain ⟨C, hCsub, ⟨e⟩⟩ := iso_connectedComponent_induce hclosed_star D
    obtain ⟨u₀, hu₀⟩ := C.nonempty_supp; rw [← (C.mem_supp_iff u₀).mp hu₀] at e
    exact (hCsub hu₀) ((isContained_congr_left e).mp hDT)
  have h_lift : ∀ {K} {G : SimpleGraph K},
      (∃ C : F.ConnectedComponent, ¬ (C.toSimpleGraph ⊑ T) ∧ C.toSimpleGraph ⊑ G) →
      ∃ D : F_star.ConnectedComponent, ¬ (D.toSimpleGraph ⊑ T) ∧ D.toSimpleGraph ⊑ G := by
    rintro K G ⟨C, _, hsub⟩; obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
    have hC_eq := (C.mem_supp_iff u₀).mp hu₀
    have hu₀_star : u₀ ∈ S_star := by
      change ¬ ((F.connectedComponentMk u₀).toSimpleGraph ⊑ T); rwa [hC_eq]
    obtain ⟨D, ⟨e⟩⟩ := iso_connectedComponent_induce_of_mem hclosed_star hu₀_star
    rw [hC_eq] at e; exact ⟨D, hno_star D, (isContained_congr_left e).mp hsub⟩
  have hExt_star : TreeExtCreatesNewComponent F_star T :=
    treeExtCreatesNewComponent_iff.mpr
      ⟨fun _ _ hne hadj ↦ h_lift ((treeExtCreatesNewComponent_iff.mp hExt).1 hne hadj),
       fun u v ↦ h_lift ((treeExtCreatesNewComponent_iff.mp hExt).2 u v)⟩
  obtain ⟨n, H, hn_mod, hHsat⟩ := exists_blueprint_of_noCompInT F_star T hT hExt_star hno_star c
  have hft_FT : Fintype F_T.ConnectedComponent := Fintype.ofFinite _
  let k₀ := Fintype.card F_T.ConnectedComponent
  refine ⟨n, H, hn_mod, isGraphSaturatedBlueprint_iff.mpr ⟨hT, k₀ + 2, fun k hk ↦ ?_⟩⟩
  rw [isGraphSaturated_iff]
  refine ⟨fun hsub ↦ (hHsat k).free (IsContained.trans ⟨Copy.induce F S_star⟩ hsub),
    fun x y hne hadj ↦ ?_⟩
  let bad : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦
    (∃ w : W, x = Sum.inr (i, w)) ∨ (∃ w : W, y = Sum.inr (i, w))
  have hbad_le : bad.card ≤ 2 := by
    let bx := Finset.univ.filter fun i : Fin k ↦ ∃ w : W, x = Sum.inr (i, w)
    let by_ := Finset.univ.filter fun i : Fin k ↦ ∃ w : W, y = Sum.inr (i, w)
    have hcard1 : ∀ (z : Fin n ⊕ (Fin k × W)),
        (Finset.univ.filter fun i : Fin k ↦ ∃ w : W, z = Sum.inr (i, w)).card ≤ 1 := fun z ↦
      Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ by
        obtain ⟨_, h1⟩ := (Finset.mem_filter.mp hi₁).2
        obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hi₂).2
        exact (Prod.mk.inj (Sum.inr.inj (h1.symm.trans h2))).1
    have hsub : bad ⊆ bx ∪ by_ := fun i hi ↦ by
      simp only [bad, bx, by_, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi ⊢; exact hi
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le bx by_).trans
      (Nat.add_le_add (hcard1 x) (hcard1 y)))
  have hcompl_ge : k₀ ≤ badᶜ.card := by
    have hsum := Finset.card_add_card_compl bad; simp only [Fintype.card_fin] at hsum; omega
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hcompl_ge
  let I := Jᶜ; let k₁ := k - k₀
  have hIcard : Fintype.card ↥I = k₁ := by
    rw [Fintype.card_coe]; simp only [I, Finset.card_compl, hJcard, Fintype.card_fin, k₁]
  let eI : Fin k₁ ≃ ↥I := (Fintype.equivFinOfCardEq hIcard).symm
  have hcomp_FT : ∀ D : F_T.ConnectedComponent, D.toSimpleGraph ⊑ T := fun D ↦ by
    obtain ⟨C, hCsub, ⟨e⟩⟩ := iso_connectedComponent_induce hclosed_compl D
    obtain ⟨u₀, hu₀⟩ := C.nonempty_supp; rw [← (C.mem_supp_iff u₀).mp hu₀] at e
    exact (isContained_congr_left e).mpr (by simpa [S_star] using hCsub hu₀)
  obtain ⟨φ_FT⟩ := isContained_boxProd_of_forall_connectedComponent F_T T hcomp_FT
    (J := ↥J) (by simpa [k₀, Nat.card_eq_fintype_card] using hJcard.symm.le)
  let embL : Fin n ⊕ (Fin k₁ × W) ↪ Fin n ⊕ (Fin k × W) :=
    ⟨Sum.elim Sum.inl (fun x ↦ Sum.inr ((eI x.1).1, x.2)), by
      rintro (v₁ | ⟨p₁, w₁⟩) (v₂ | ⟨p₂, w₂⟩) hEq
      · exact congrArg Sum.inl (Sum.inl.inj hEq)
      · cases hEq
      · cases hEq
      · have h12 := Prod.mk.inj (Sum.inr.inj hEq)
        exact congrArg Sum.inr (Prod.ext (eI.injective (Subtype.ext h12.1)) h12.2)⟩
  have hmemI : ∀ z : Fin n ⊕ (Fin k × W),
      (∀ i ∈ J, ∀ w, z ≠ Sum.inr (i, w)) → ∃ z₀, embL z₀ = z := by
    rintro (v | ⟨i, w⟩) hz
    · exact ⟨Sum.inl v, rfl⟩
    · have hiI : i ∈ I := Finset.mem_compl.mpr fun hiJ ↦ hz i hiJ w rfl
      refine ⟨Sum.inr (eI.symm ⟨i, hiI⟩, w), ?_⟩
      change Sum.inr ((eI (eI.symm ⟨i, hiI⟩)).1, w) = Sum.inr (i, w); simp
  obtain ⟨x₀, rfl⟩ := hmemI x fun i hiJ w hxEq ↦ (Finset.mem_compl.mp (hJsub hiJ))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨w, hxEq⟩⟩)
  obtain ⟨y₀, rfl⟩ := hmemI y fun i hiJ w hyEq ↦ (Finset.mem_compl.mp (hJsub hiJ))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨w, hyEq⟩⟩)
  have hmapL : ∀ ⦃a b : Fin n ⊕ (Fin k₁ × W)⦄,
      (H ⊕g ((⊥ : SimpleGraph (Fin k₁)) □ T)).Adj a b →
      (H ⊕g ((⊥ : SimpleGraph (Fin k)) □ T)).Adj (embL a) (embL b) := by
    rintro (v₁ | ⟨p₁, w₁⟩) (v₂ | ⟨p₂, w₂⟩) h
    · exact h
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · rcases h with ⟨hbot, _⟩ | ⟨hTadj, hfst⟩
      · exact False.elim hbot
      · exact Or.inr ⟨hTadj, congrArg (fun p ↦ (eI p).1) hfst⟩
  obtain ⟨φ_star⟩ := (hHsat k₁).isContained_sup_edge (fun h ↦ hne (congrArg embL h))
    (fun h ↦ hadj (hmapL h))
  let f : ↥S_star ⊕ ↥S_starᶜ → Fin n ⊕ (Fin k × W) :=
    Sum.elim (fun u ↦ embL (φ_star u)) (fun v ↦ Sum.inr ((φ_FT v).1.1, (φ_FT v).2))
  have hf_inj : Function.Injective f := by
    rintro (u₁ | v₁) (u₂ | v₂) hEq
    · exact congrArg Sum.inl (φ_star.injective (embL.injective hEq))
    · dsimp [f] at hEq; cases hφ : φ_star u₁ with
      | inl _ => rw [hφ] at hEq; cases hEq
      | inr pw => rw [hφ] at hEq; exact False.elim ((Finset.mem_compl.mp
          ((Prod.mk.inj (Sum.inr.inj hEq)).1 ▸ (eI pw.1).2)) (φ_FT v₂).1.2)
    · dsimp [f] at hEq; cases hφ : φ_star u₂ with
      | inl _ => rw [hφ] at hEq; cases hEq
      | inr pw => rw [hφ] at hEq; exact False.elim ((Finset.mem_compl.mp
          ((Prod.mk.inj (Sum.inr.inj hEq)).1.symm ▸ (eI pw.1).2)) (φ_FT v₁).1.2)
    · have h12 := Prod.mk.inj (Sum.inr.inj hEq)
      exact congrArg Sum.inr (φ_FT.injective (Prod.ext (Subtype.ext h12.1) h12.2))
  refine (isContained_congr_left hisoF).mp ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  rintro (u₁ | v₁) (u₂ | v₂) hadj_f
  · rcases copy_map_adj φ_star hadj_f with hbase | hedge
    · exact Or.inl (hmapL hbase)
    · rw [edge_adj] at hedge
      refine Or.inr ((edge_adj _ _ _ _).mpr ⟨?_, embL.injective.ne hedge.2⟩)
      rcases hedge.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg embL h1, congrArg embL h2⟩
      · exact Or.inr ⟨congrArg embL h1, congrArg embL h2⟩
  · exact False.elim (by simp at hadj_f)
  · exact False.elim (by simp at hadj_f)
  · refine Or.inl ?_
    rcases copy_map_adj φ_FT hadj_f with ⟨hbot, _⟩ | ⟨hTadj, hfst⟩
    · exact False.elim hbot
    · exact Or.inr ⟨hTadj, congrArg Subtype.val hfst⟩

/-- If `F : SimpleGraph (Fin m)` and a tree `T : SimpleGraph (Fin r)` satisfy
`TreeExtCreatesNewComponent F T`, then for every residue class `c : ZMod r` there exist `n : ℕ`
and `H : SimpleGraph (Fin n)` such that `(n : ZMod r) = c` and `IsGraphSaturatedBlueprint F H T`. -/
theorem exists_isGraphSaturatedBlueprint_mod {m r : ℕ} (F : SimpleGraph (Fin m))
    (T : SimpleGraph (Fin r)) (hT : T.IsTree)
    (hExt : TreeExtCreatesNewComponent F T) (c : ZMod r) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      (n : ZMod r) = c ∧ IsGraphSaturatedBlueprint F H T := by
  have hr_pos : 0 < r :=
    Fintype.card_pos_iff.mpr hT.connected.nonempty |> fun h ↦ by simpa using h
  have hr_ne : NeZero r := ⟨by omega⟩
  obtain ⟨n, H, hn_mod, hbp⟩ := exists_isGraphSaturatedBlueprint_modEq F T hT hExt c.val
  refine ⟨n, H, ?_, hbp⟩; rw [← ZMod.natCast_zmod_val c]
  exact (ZMod.natCast_eq_natCast_iff n c.val r).mpr (by simpa using hn_mod)

end MainTheorem

end Papers.arxiv_2401_10847
