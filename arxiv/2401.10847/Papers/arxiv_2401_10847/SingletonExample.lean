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

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Singleton-Family Clique-Union Counterexample and Minimal-Tree Uniqueness

This module constructs the 51-vertex graph `counterexampleF` and the 8-vertex star `starEight`
under standard Lean axioms and proves:

1. `counterexampleF` and `starEight` satisfy `TreeExtCreatesNewComponent counterexampleF starEight`
   (`counterexampleF_satisfies_sinfam_hyp`), yet every `counterexampleF`-saturated blueprint
   `(H, starEight)` in which `H` is a disjoint union of cliques (`IsDisjointUnionOfCliques H`)
   satisfies `48 ≤ |V(H)| ≤ 54` and hence `|V(H)| % 8 ≠ 7`
   (`card_mod_eight_ne_seven_of_isDisjointUnionOfCliques_saturated`).
2. The graph `truszczynskiTuzaGraph a b` from earlier literature is `counterexampleF`-free
   (`free_counterexampleF_truszczynskiTuzaGraph`) but not `counterexampleF`-saturated
   (`not_isGraphSaturated_truszczynskiTuzaGraph`).
3. Every finite tree `T'` on `Fin r` satisfying `TreeExtCreatesNewComponent counterexampleF T'`
   has `8 ≤ r` (`eight_le_card_of_treeExtCreatesNewComponent_counterexampleF`), and if `r = 8`
   then `T'` is isomorphic to `starEight`
   (`iso_starEight_of_card_eight_treeExtCreatesNewComponent_counterexampleF`).

## Main declarations

- `Papers.arxiv_2401_10847.starEight`: the 8-vertex star graph `starGraph 0` on `Fin 8`.
- `Papers.arxiv_2401_10847.counterexampleTri`: the triangle graph `⊤` on `Fin 3`.
- `Papers.arxiv_2401_10847.counterexampleCC`,
  `Papers.arxiv_2401_10847.counterexampleCL`,
  `Papers.arxiv_2401_10847.counterexampleLL`: the three 16-vertex components formed from two
  disjoint copies of `starEight` by adding a center-center, center-leaf, or leaf-leaf edge.
- `Papers.arxiv_2401_10847.counterexampleF`: the 51-vertex disjoint union
  `counterexampleTri ⊕g counterexampleCC ⊕g counterexampleCL ⊕g counterexampleLL`.
- `Papers.arxiv_2401_10847.isTree_starEight`: `starEight` is a tree.
- `Papers.arxiv_2401_10847.IsDisjointUnionOfCliques`,
  `Papers.arxiv_2401_10847.isDisjointUnionOfCliques_def`,
  `Papers.arxiv_2401_10847.isDisjointUnionOfCliques_iff`,
  `Papers.arxiv_2401_10847.isDisjointUnionOfCliques_iff_forall_connectedComponent_eq_top`:
  predicate and characterization of graphs whose connected components are all cliques.
- `Papers.arxiv_2401_10847.counterexampleF_satisfies_sinfam_hyp`:
  `TreeExtCreatesNewComponent counterexampleF starEight`.
- `Papers.arxiv_2401_10847.card_mod_eight_ne_seven_of_isDisjointUnionOfCliques_saturated`:
  cardinality bounds `48 ≤ |V| ≤ 54` and non-congruence `|V| % 8 ≠ 7` for any disjoint union of
  cliques forming a `counterexampleF`-saturated blueprint with `starEight`.
- `Papers.arxiv_2401_10847.truszczynskiTuzaGraph`,
  `Papers.arxiv_2401_10847.free_counterexampleF_truszczynskiTuzaGraph`,
  `Papers.arxiv_2401_10847.not_isGraphSaturated_truszczynskiTuzaGraph`: freeness and
  non-saturation of $a K_{15} \cup b K_{14} \cup 4(K_{15} \cup T) \cup K_{47}$.
- `Papers.arxiv_2401_10847.eight_le_card_of_treeExtCreatesNewComponent_counterexampleF`,
  `iso_starEight_of_card_eight_treeExtCreatesNewComponent_counterexampleF`:
  `starEight` is the unique smallest tree satisfying `TreeExtCreatesNewComponent counterexampleF`.

## Source correspondence

- `main.tex` (`arXiv:2401.10847`), Section 4:
  - Example 1 (`\label{counterexample}`, lines 1423–1505):
    `starEight`, `counterexampleTri`, `counterexampleCC`, `counterexampleCL`, `counterexampleLL`,
    `counterexampleF`, `isTree_starEight`, `IsDisjointUnionOfCliques`,
    `counterexampleF_satisfies_sinfam_hyp`,
    `card_mod_eight_ne_seven_of_isDisjointUnionOfCliques_saturated`.
  - Remark (`\label{rmk:counterexample}`, lines 1507–1509):
    `truszczynskiTuzaGraph`, `free_counterexampleF_truszczynskiTuzaGraph`,
    `not_isGraphSaturated_truszczynskiTuzaGraph`.
  - Remark on unique minimality of `starEight` (lines 1511–1513):
    `eight_le_card_of_treeExtCreatesNewComponent_counterexampleF`,
    `iso_starEight_of_card_eight_treeExtCreatesNewComponent_counterexampleF`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10847

open SimpleGraph

/-! ### Concrete Counterexample Graphs -/

/-- The 8-vertex star graph centered at `0 : Fin 8`. -/
def starEight : SimpleGraph (Fin 8) := SimpleGraph.starGraph (0 : Fin 8)

/-- The triangle graph $K_3$ on `Fin 3`. -/
def counterexampleTri : SimpleGraph (Fin 3) := ⊤

/-- Two disjoint copies of `starEight` joined by an edge between their centers. -/
def counterexampleCC : SimpleGraph (Fin 8 ⊕ Fin 8) :=
  (starEight ⊕g starEight) ⊔ SimpleGraph.edge (Sum.inl 0) (Sum.inr 0)

/-- Two disjoint copies of `starEight` joined by an edge between a center and a leaf. -/
def counterexampleCL : SimpleGraph (Fin 8 ⊕ Fin 8) :=
  (starEight ⊕g starEight) ⊔ SimpleGraph.edge (Sum.inl 0) (Sum.inr 1)

/-- Two disjoint copies of `starEight` joined by an edge between two leaves. -/
def counterexampleLL : SimpleGraph (Fin 8 ⊕ Fin 8) :=
  (starEight ⊕g starEight) ⊔ SimpleGraph.edge (Sum.inl 1) (Sum.inr 1)

/-- The 51-vertex disjoint union
$F_\triangle \cup F_{CC} \cup F_{CL} \cup F_{LL}$. -/
def counterexampleF :
    SimpleGraph (Fin 3 ⊕ (Fin 8 ⊕ Fin 8) ⊕ (Fin 8 ⊕ Fin 8) ⊕ (Fin 8 ⊕ Fin 8)) :=
  counterexampleTri ⊕g (counterexampleCC ⊕g (counterexampleCL ⊕g counterexampleLL))

/-- `starEight` is a tree. -/
theorem isTree_starEight : starEight.IsTree :=
  SimpleGraph.isTree_starGraph (0 : Fin 8)

/-! ### Disjoint Unions of Cliques -/

/-- A simple graph `H` is a disjoint union of cliques if adjacency is transitive on distinct
vertices, so that every connected component of `H` induces a complete graph. -/
def IsDisjointUnionOfCliques {V : Type*} (H : SimpleGraph V) : Prop :=
  ∀ ⦃u v w : V⦄, H.Adj u v → H.Adj v w → u ≠ w → H.Adj u w

/-- Definitional unfolding of `IsDisjointUnionOfCliques`. -/
theorem isDisjointUnionOfCliques_def {V : Type*} (H : SimpleGraph V) :
    IsDisjointUnionOfCliques H =
      ∀ ⦃u v w : V⦄, H.Adj u v → H.Adj v w → u ≠ w → H.Adj u w :=
  rfl

/-- Logical characterization of `IsDisjointUnionOfCliques`. -/
@[simp, grind =]
theorem isDisjointUnionOfCliques_iff {V : Type*} {H : SimpleGraph V} :
    IsDisjointUnionOfCliques H ↔
      ∀ ⦃u v w : V⦄, H.Adj u v → H.Adj v w → u ≠ w → H.Adj u w :=
  Iff.rfl

private lemma eq_or_adj_of_walk {V : Type*} {H : SimpleGraph V}
    (hH : IsDisjointUnionOfCliques H) {u v : V} (p : H.Walk u v) :
    u = v ∨ H.Adj u v := by
  induction p with
  | nil => exact Or.inl rfl
  | @cons u x v hux _ ih =>
    rcases ih with rfl | hxv
    · exact Or.inr hux
    · by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr (hH hux hxv huv)

/-- A simple graph is a disjoint union of cliques if and only if each of its connected components
induces a complete graph. -/
theorem isDisjointUnionOfCliques_iff_forall_connectedComponent_eq_top
    {V : Type*} (H : SimpleGraph V) :
    IsDisjointUnionOfCliques H ↔ ∀ C : H.ConnectedComponent, C.toSimpleGraph = ⊤ := by
  constructor
  · intro hH C
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [ConnectedComponent.toSimpleGraph_adj, top_adj, ne_eq, Subtype.mk.injEq]
    refine ⟨fun hadj ↦ hadj.ne, fun hne ↦ ?_⟩
    obtain ⟨p⟩ := C.reachable_of_mem_supp hu hv
    rcases eq_or_adj_of_walk hH p with rfl | hadj
    · exact (hne rfl).elim
    · exact hadj
  · intro hcomp u v w huv hvw hne
    let C := H.connectedComponentMk u
    have hu : u ∈ C.supp := rfl
    have hv : v ∈ C.supp := C.mem_supp_of_adj_mem_supp hu huv
    have hw : w ∈ C.supp := C.mem_supp_of_adj_mem_supp hv hvw
    have htop : (⊤ : SimpleGraph C).Adj ⟨u, hu⟩ ⟨w, hw⟩ :=
      fun heq ↦ hne (congrArg Subtype.val heq)
    rw [← hcomp C] at htop
    exact htop

/-! ### Internal Connectivity, Acyclicity, and Component Helpers -/

private lemma connected_counterexampleTri : counterexampleTri.Connected :=
  SimpleGraph.connected_top

private lemma connected_starEight : starEight.Connected := SimpleGraph.connected_starGraph 0

private lemma connected_counterexampleCC : counterexampleCC.Connected :=
  connected_starEight.sum_sup_edge connected_starEight

private lemma connected_counterexampleCL : counterexampleCL.Connected :=
  connected_starEight.sum_sup_edge connected_starEight

private lemma connected_counterexampleLL : counterexampleLL.Connected :=
  connected_starEight.sum_sup_edge connected_starEight

private lemma mem_of_walk_of_adj_closed {V : Type*} {G : SimpleGraph V} {s : Set V}
    (hs : ∀ ⦃a b : V⦄, a ∈ s → G.Adj a b → b ∈ s) {u v : V} (p : G.Walk u v) (hu : u ∈ s) :
    ∀ x ∈ p.support, x ∈ s := by
  induction p with
  | nil => intro x hx; simp only [Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ hu
  | @cons u w v huw _ ih =>
    intro x hx; simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'; exacts [hu, ih (hs hu huw) x hx']

private lemma mem_of_reachable_of_adj_closed {V : Type*} {G : SimpleGraph V} {s : Set V}
    (hs : ∀ ⦃a b : V⦄, a ∈ s → G.Adj a b → b ∈ s) {u v : V}
    (hreach : G.Reachable u v) (hu : u ∈ s) : v ∈ s :=
  hreach.elim fun p ↦ mem_of_walk_of_adj_closed hs p hu v p.end_mem_support

private lemma copy_connected_subset_of_closed {V W : Type*} {G : SimpleGraph V}
    {K : SimpleGraph W} (hK : K.Connected) (f : Copy K G) {s : Set V}
    (hs : ∀ ⦃a b : V⦄, a ∈ s → G.Adj a b → b ∈ s) {w₀ : W} (hw₀ : f w₀ ∈ s) :
    ∀ w : W, f w ∈ s :=
  fun w ↦ mem_of_reachable_of_adj_closed hs ((hK w₀ w).map f.toHom) hw₀

private lemma not_mem_of_copy_connected_of_card_lt {V W T : Type*}
    [Fintype W] [Fintype T] {G : SimpleGraph V} {K : SimpleGraph W}
    (hK : K.Connected) (f : Copy K G) {s : Set V}
    (hs : ∀ ⦃a b : V⦄, a ∈ s → G.Adj a b → b ∈ s)
    (e : ↥s ↪ T) (hlt : Fintype.card T < Fintype.card W) (w₀ : W) :
    f w₀ ∉ s := by
  intro hw₀
  have hall := copy_connected_subset_of_closed hK f hs hw₀
  let emb : W ↪ T := ⟨fun w ↦ e ⟨f w, hall w⟩, fun w₁ w₂ h ↦ f.injective (by
    have hsub : (⟨f w₁, hall w₁⟩ : ↥s) = ⟨f w₂, hall w₂⟩ := e.injective h
    exact congrArg Subtype.val hsub)⟩
  have hle := Fintype.card_le_of_embedding emb
  omega

private noncomputable def sumInduceInrHom {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) : ((G₁ ⊕g G₂).induce (Set.range Sum.inr)) →g G₂ where
  toFun := fun ⟨_, hz⟩ ↦ hz.choose
  map_rel' := by
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hadj
    change (G₁ ⊕g G₂).Adj z₁ z₂ at hadj
    rw [← hz₁.choose_spec, ← hz₂.choose_spec] at hadj; exact hadj

private lemma isAcyclic_sum {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsAcyclic) (h₂ : G₂.IsAcyclic) : (G₁ ⊕g G₂).IsAcyclic := by
  classical
  intro u c hc
  cases u with
  | inl x =>
    have hmem := mem_of_walk_of_adj_closed (s := Set.range Sum.inl) (by
      rintro a (b₁ | b₂) ⟨a₁, rfl⟩ hadj
      · exact ⟨b₁, rfl⟩
      · exact False.elim (not_adj_sum_inl_inr a₁ b₂ hadj)) c ⟨x, rfl⟩
    let hom : ((G₁ ⊕g G₂).induce (Set.range Sum.inl)) →g G₁ :=
      ⟨fun ⟨_, hz⟩ ↦ hz.choose, by
        rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hadj
        change (G₁ ⊕g G₂).Adj z₁ z₂ at hadj
        rw [← hz₁.choose_spec, ← hz₂.choose_spec] at hadj; exact hadj⟩
    exact h₁.comap hom (fun ⟨_, hz₁⟩ ⟨_, hz₂⟩ heq ↦
      Subtype.ext (hz₁.choose_spec.symm.trans ((congrArg Sum.inl heq).trans hz₂.choose_spec)))
      _ (Walk.IsCycle.of_map (p := c.induce _ hmem) (f := (Embedding.induce _).toHom)
        (by simpa using hc))
  | inr y =>
    have hmem := mem_of_walk_of_adj_closed (s := Set.range Sum.inr) (by
      rintro a (b₁ | b₂) ⟨a₂, rfl⟩ hadj
      · exact False.elim (by simp at hadj)
      · exact ⟨b₂, rfl⟩) c ⟨y, rfl⟩
    exact h₂.comap (sumInduceInrHom G₁ G₂) (fun ⟨_, hz₁⟩ ⟨_, hz₂⟩ heq ↦
      Subtype.ext (hz₁.choose_spec.symm.trans ((congrArg Sum.inr heq).trans hz₂.choose_spec)))
      _ (Walk.IsCycle.of_map (p := c.induce _ hmem) (f := (Embedding.induce _).toHom)
        (by simpa using hc))

private lemma isTree_two_sum_sup_edge {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (u v : W) : ((T ⊕g T) ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inr v)).IsTree :=
  ⟨hT.connected.sum_sup_edge hT.connected,
   (isAcyclic_sum hT.isAcyclic hT.isAcyclic).sup_edge_of_not_reachable
     (not_reachable_sum_inl_inr u v)⟩

private lemma isAcyclic_bot_boxProd {α W : Type*} {H : SimpleGraph W}
    (hH : H.IsAcyclic) : ((⊥ : SimpleGraph α) □ H).IsAcyclic := by
  intro p c hc
  let s : Set (α × W) := {q | q.1 = p.1}
  have hclosed : ∀ ⦃a b : α × W⦄, a ∈ s → ((⊥ : SimpleGraph α) □ H).Adj a b → b ∈ s := by
    rintro a b ha (⟨hbot, _⟩ | ⟨_, hfst⟩)
    · exact False.elim hbot
    · exact hfst.symm.trans ha
  have hmem := mem_of_walk_of_adj_closed hclosed c rfl
  have hcInd : (c.induce s hmem).IsCycle :=
    Walk.IsCycle.of_map (f := (Embedding.induce _).toHom) (by simpa using hc)
  let hom : (((⊥ : SimpleGraph α) □ H).induce s) →g H :=
    { toFun := fun ⟨q, _⟩ ↦ q.2
      map_rel' := by
        rintro ⟨q₁, _⟩ ⟨q₂, _⟩ (⟨hbot, _⟩ | ⟨hadj, _⟩)
        · exact False.elim hbot
        · exact hadj }
  exact hH.comap hom (fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq ↦
    Subtype.ext (Prod.ext (hq₁.trans hq₂.symm) heq)) _ hcInd

private def starEightPermIso (σ : Equiv.Perm (Fin 8)) (h0 : σ 0 = 0) :
    starEight ≃g starEight where
  toEquiv := σ
  map_rel_iff' := by
    intro a b
    simp only [starEight, starGraph_adj, ne_eq, σ.injective.eq_iff]
    constructor
    · rintro ⟨hne, ha | hb⟩
      · exact ⟨hne, Or.inl (σ.injective (ha.trans h0.symm))⟩
      · exact ⟨hne, Or.inr (σ.injective (hb.trans h0.symm))⟩
    · rintro ⟨hne, rfl | rfl⟩
      · exact ⟨hne, Or.inl h0⟩
      · exact ⟨hne, Or.inr h0⟩

private lemma iso_connectedComponent_self {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    ∃ C : G.ConnectedComponent, Nonempty (G ≃g C.toSimpleGraph) := by
  obtain ⟨v₀⟩ := hG.nonempty
  let C : G.ConnectedComponent := G.connectedComponentMk v₀
  let e : V ≃ ↥C :=
    { toFun := fun v ↦ ⟨v, ConnectedComponent.sound (hG v v₀)⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨C, ⟨⟨e, Iff.rfl⟩⟩⟩

private lemma iso_connectedComponent_sum_inl {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h₁ : G₁.Connected) :
    ∃ C : (G₁ ⊕g G₂).ConnectedComponent, Nonempty (G₁ ≃g C.toSimpleGraph) := by
  classical
  obtain ⟨v₀⟩ := h₁.nonempty
  let C : (G₁ ⊕g G₂).ConnectedComponent := (G₁ ⊕g G₂).connectedComponentMk (Sum.inl v₀)
  have hinl : ∀ v : V₁, Sum.inl v ∈ C.supp := fun v ↦
    ConnectedComponent.sound ((h₁ v v₀).map Embedding.sumInl.toHom)
  have hmem : ∀ z : V₁ ⊕ V₂, z ∈ C.supp → ∃ v : V₁, z = Sum.inl v := by
    rintro (v | w) hz
    · exact ⟨v, rfl⟩
    · exact False.elim (not_reachable_sum_inl_inr v₀ w (ConnectedComponent.exact hz.symm))
  let e : V₁ ≃ ↥C :=
    { toFun := fun v ↦ ⟨Sum.inl v, hinl v⟩
      invFun := fun ⟨z, hz⟩ ↦ (hmem z hz).choose
      left_inv := fun v ↦ Sum.inl.inj (hmem (Sum.inl v) (hinl v)).choose_spec.symm
      right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (hmem z hz).choose_spec.symm }
  exact ⟨C, ⟨⟨e, Iff.rfl⟩⟩⟩

private lemma reachable_inr_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {w₁ w₂ : V₂} : (G₁ ⊕g G₂).Reachable (Sum.inr w₁) (Sum.inr w₂) ↔ G₂.Reachable w₁ w₂ := by
  classical
  constructor
  · rintro ⟨p⟩
    have hmem := mem_of_walk_of_adj_closed (s := Set.range Sum.inr) (by
      rintro a (b₁ | b₂) ⟨a₂, rfl⟩ hadj
      · exact False.elim (by simp at hadj)
      · exact ⟨b₂, rfl⟩) p ⟨w₁, rfl⟩
    let hom := sumInduceInrHom G₁ G₂
    have hreach := ((p.induce (Set.range Sum.inr) hmem).map hom).reachable
    have h1 : hom ⟨Sum.inr w₁, hmem (Sum.inr w₁) p.start_mem_support⟩ = w₁ :=
      Sum.inr.inj (hmem (Sum.inr w₁) p.start_mem_support).choose_spec
    have h2 : hom ⟨Sum.inr w₂, hmem (Sum.inr w₂) p.end_mem_support⟩ = w₂ :=
      Sum.inr.inj (hmem (Sum.inr w₂) p.end_mem_support).choose_spec
    rwa [h1, h2] at hreach
  · exact fun h ↦ h.map Embedding.sumInr.toHom

private lemma iso_connectedComponent_sum_inr {V₁ V₂ W : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H : SimpleGraph W}
    (h : ∃ C : G₂.ConnectedComponent, Nonempty (H ≃g C.toSimpleGraph)) :
    ∃ C : (G₁ ⊕g G₂).ConnectedComponent, Nonempty (H ≃g C.toSimpleGraph) := by
  classical
  obtain ⟨C₂, ⟨eH⟩⟩ := h
  obtain ⟨w₀, hw₀⟩ := C₂.nonempty_supp
  let C : (G₁ ⊕g G₂).ConnectedComponent := (G₁ ⊕g G₂).connectedComponentMk (Sum.inr w₀)
  have hmem : ∀ z : V₁ ⊕ V₂, z ∈ C.supp → ∃ w ∈ C₂.supp, z = Sum.inr w := by
    rintro (v | w) hz
    · exact False.elim (not_reachable_sum_inl_inr v w₀ (ConnectedComponent.exact hz))
    · have hreach : G₂.Reachable w₀ w := reachable_inr_iff.mp (ConnectedComponent.exact hz.symm)
      have hw : w ∈ C₂.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hw₀ ⊢
        exact (ConnectedComponent.sound hreach.symm).trans hw₀
      exact ⟨w, hw, rfl⟩
  have hinr : ∀ w ∈ C₂.supp, Sum.inr w ∈ C.supp := fun w hw ↦
    ConnectedComponent.sound (reachable_inr_iff.mpr (C₂.reachable_of_mem_supp hw hw₀))
  let eC : ↥C₂ ≃ ↥C :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨Sum.inr w, hinr w hw⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨(hmem z hz).choose, (hmem z hz).choose_spec.1⟩
      left_inv := fun ⟨w, hw⟩ ↦
        Subtype.ext (Sum.inr.inj (hmem (Sum.inr w) (hinr w hw)).choose_spec.2.symm)
      right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (hmem z hz).choose_spec.2.symm }
  let isoC : C₂.toSimpleGraph ≃g C.toSimpleGraph := ⟨eC, Iff.rfl⟩
  exact ⟨C, ⟨isoC.comp eH⟩⟩

private lemma connectedComponent_iso_of_connected {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (C : G.ConnectedComponent) : Nonempty (C.toSimpleGraph ≃g G) := by
  obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
  have hall : ∀ v : V, v ∈ C.supp := fun v ↦
    (C.mem_supp_iff v).mpr ((ConnectedComponent.sound (hG v v₀)).trans
      ((C.mem_supp_iff v₀).mp hv₀))
  let e : ↥C ≃ V :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, hall v⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨⟨e, Iff.rfl⟩⟩

private lemma connectedComponent_sum_iso {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h₁ : G₁.Connected)
    (C : (G₁ ⊕g G₂).ConnectedComponent) :
    Nonempty (C.toSimpleGraph ≃g G₁) ∨
      ∃ C₂ : G₂.ConnectedComponent, Nonempty (C.toSimpleGraph ≃g C₂.toSimpleGraph) := by
  classical
  obtain ⟨z₀, hz₀⟩ := C.nonempty_supp
  rcases z₀ with v₀ | w₀
  · have hinl : ∀ v : V₁, Sum.inl v ∈ C.supp := fun v ↦
      (C.mem_supp_iff _).mpr ((ConnectedComponent.sound
        ((h₁ v v₀).map Embedding.sumInl.toHom)).trans ((C.mem_supp_iff _).mp hz₀))
    have hmem : ∀ z : V₁ ⊕ V₂, z ∈ C.supp → ∃ v : V₁, z = Sum.inl v := by
      rintro (v | w) hz
      · exact ⟨v, rfl⟩
      · exact False.elim (not_reachable_sum_inl_inr v₀ w (C.reachable_of_mem_supp hz₀ hz))
    let e : V₁ ≃ ↥C :=
      { toFun := fun v ↦ ⟨Sum.inl v, hinl v⟩
        invFun := fun ⟨z, hz⟩ ↦ (hmem z hz).choose
        left_inv := fun v ↦ Sum.inl.inj (hmem (Sum.inl v) (hinl v)).choose_spec.symm
        right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (hmem z hz).choose_spec.symm }
    exact Or.inl ⟨(⟨e, Iff.rfl⟩ : G₁ ≃g C.toSimpleGraph).symm⟩
  · let C₂ : G₂.ConnectedComponent := G₂.connectedComponentMk w₀
    have hinr : ∀ w ∈ C₂.supp, Sum.inr w ∈ C.supp := fun w hw ↦
      (C.mem_supp_iff _).mpr ((ConnectedComponent.sound
        (reachable_inr_iff.mpr (C₂.reachable_of_mem_supp hw rfl))).trans
        ((C.mem_supp_iff _).mp hz₀))
    have hmem : ∀ z : V₁ ⊕ V₂, z ∈ C.supp → ∃ w ∈ C₂.supp, z = Sum.inr w := by
      rintro (v | w) hz
      · exact False.elim (not_reachable_sum_inl_inr v w₀ (C.reachable_of_mem_supp hz hz₀))
      · have hreach : G₂.Reachable w₀ w :=
          reachable_inr_iff.mp (C.reachable_of_mem_supp hz₀ hz)
        exact ⟨w, ConnectedComponent.sound hreach.symm, rfl⟩
    let e : ↥C₂ ≃ ↥C :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨Sum.inr w, hinr w hw⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨(hmem z hz).choose, (hmem z hz).choose_spec.1⟩
        left_inv := fun ⟨w, hw⟩ ↦
          Subtype.ext (Sum.inr.inj (hmem (Sum.inr w) (hinr w hw)).choose_spec.2.symm)
        right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (hmem z hz).choose_spec.2.symm }
    exact Or.inr ⟨C₂, ⟨(⟨e, Iff.rfl⟩ : C₂.toSimpleGraph ≃g C.toSimpleGraph).symm⟩⟩

private lemma connectedComponent_counterexampleF_iso (C : counterexampleF.ConnectedComponent) :
    Nonempty (C.toSimpleGraph ≃g counterexampleTri) ∨
      Nonempty (C.toSimpleGraph ≃g counterexampleCC) ∨
      Nonempty (C.toSimpleGraph ≃g counterexampleCL) ∨
      Nonempty (C.toSimpleGraph ≃g counterexampleLL) := by
  rcases connectedComponent_sum_iso connected_counterexampleTri C with h1 | ⟨C₂, ⟨e₂⟩⟩
  · exact Or.inl h1
  · rcases connectedComponent_sum_iso connected_counterexampleCC C₂ with hCC | ⟨C₃, ⟨e₃⟩⟩
    · obtain ⟨eCC⟩ := hCC
      exact Or.inr (Or.inl ⟨e₂.trans eCC⟩)
    · rcases connectedComponent_sum_iso connected_counterexampleCL C₃ with hCL | ⟨C₄, ⟨e₄⟩⟩
      · obtain ⟨eCL⟩ := hCL
        exact Or.inr (Or.inr (Or.inl ⟨e₂.trans (e₃.trans eCL)⟩))
      · obtain ⟨eLL⟩ := connectedComponent_iso_of_connected connected_counterexampleLL C₄
        exact Or.inr (Or.inr (Or.inr ⟨e₂.trans (e₃.trans (e₄.trans eLL))⟩))

private lemma isContained_sup_edge_of_iso {V : Type*} {G : SimpleGraph V}
    (e : G ≃g G) {a₀ b₀ a₁ b₁ : V} (h : (e a₀ = a₁ ∧ e b₀ = b₁) ∨ (e a₀ = b₁ ∧ e b₀ = a₁)) :
    (G ⊔ SimpleGraph.edge a₀ b₀) ⊑ (G ⊔ SimpleGraph.edge a₁ b₁) := by
  refine ⟨⟨⟨e, fun {a b} hadj ↦ ?_⟩, e.injective⟩⟩
  rcases hadj with hadj | hadj
  · exact Or.inl (e.map_rel_iff.mpr hadj)
  · refine Or.inr ?_
    rw [edge_adj] at hadj ⊢
    refine ⟨?_, fun heq ↦ hadj.2 (e.injective heq)⟩
    rcases hadj.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)

/-! ### Tree-Extension Property for `counterexampleF` and `starEight` -/

/-- `counterexampleF` and `starEight` satisfy `TreeExtCreatesNewComponent counterexampleF
starEight`: adding any missing edge to `starEight` creates a copy of `counterexampleTri`, and
adding any edge between two disjoint copies of `starEight` creates a copy of `counterexampleCC`,
`counterexampleCL`, or `counterexampleLL`. -/
theorem counterexampleF_satisfies_sinfam_hyp :
    TreeExtCreatesNewComponent counterexampleF starEight := by
  have hstarSat : IsGraphSaturated counterexampleTri starEight :=
    SimpleGraph.isGraphSaturated_completeGraph_three_starGraph (n := 8) (by decide)
  have hnoSixteen : ∀ K : SimpleGraph (Fin 8 ⊕ Fin 8), ¬ (K ⊑ starEight) := by
    intro K ⟨f⟩
    have hle := Fintype.card_le_of_embedding f.toEmbedding
    simp at hle
  obtain ⟨CTri, ⟨eTri⟩⟩ := iso_connectedComponent_sum_inl
    (G₂ := counterexampleCC ⊕g (counterexampleCL ⊕g counterexampleLL)) connected_counterexampleTri
  obtain ⟨CCC, ⟨eCC⟩⟩ := iso_connectedComponent_sum_inr (G₁ := counterexampleTri)
    (iso_connectedComponent_sum_inl
      (G₂ := counterexampleCL ⊕g counterexampleLL) connected_counterexampleCC)
  obtain ⟨CCL, ⟨eCL⟩⟩ := iso_connectedComponent_sum_inr (G₁ := counterexampleTri)
    (iso_connectedComponent_sum_inr (G₁ := counterexampleCC)
      (iso_connectedComponent_sum_inl (G₂ := counterexampleLL) connected_counterexampleCL))
  obtain ⟨CLL, ⟨eLL⟩⟩ := iso_connectedComponent_sum_inr (G₁ := counterexampleTri)
    (iso_connectedComponent_sum_inr (G₁ := counterexampleCC)
      (iso_connectedComponent_sum_inr (G₁ := counterexampleCL)
        (iso_connectedComponent_self connected_counterexampleLL)))
  rw [treeExtCreatesNewComponent_iff]
  refine ⟨fun u v hne hadj ↦ ⟨CTri, fun hle ↦ hstarSat.free ((isContained_congr_left eTri).mpr hle),
    (isContained_congr_left eTri).mp (hstarSat.isContained_sup_edge hne hadj)⟩, fun u v ↦ ?_⟩
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · subst hu hv
    exact ⟨CCC, fun hle ↦ hnoSixteen counterexampleCC ((isContained_congr_left eCC).mpr hle),
      (isContained_congr_left eCC).mp (IsContained.refl _)⟩
  · subst hu
    let eR := starEightPermIso (Equiv.swap 1 v)
      (Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hv))
    have h1v : eR 1 = v := Equiv.swap_apply_left 1 v
    exact ⟨CCL, fun hle ↦ hnoSixteen counterexampleCL ((isContained_congr_left eCL).mpr hle),
      (isContained_congr_left eCL).mp (isContained_sup_edge_of_iso (Iso.sumCongr Iso.refl eR)
        (Or.inl ⟨rfl, congrArg Sum.inr h1v⟩))⟩
  · subst hv
    let eL := starEightPermIso (Equiv.swap 1 u)
      (Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hu))
    have h1u : eL 1 = u := Equiv.swap_apply_left 1 u
    exact ⟨CCL, fun hle ↦ hnoSixteen counterexampleCL ((isContained_congr_left eCL).mpr hle),
      (isContained_congr_left eCL).mp
        (isContained_sup_edge_of_iso ((Iso.sumCongr Iso.refl eL).trans Iso.sumComm)
          (Or.inr ⟨rfl, congrArg Sum.inl h1u⟩))⟩
  · let eL := starEightPermIso (Equiv.swap 1 u)
      (Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hu))
    let eR := starEightPermIso (Equiv.swap 1 v)
      (Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hv))
    have h1u : eL 1 = u := Equiv.swap_apply_left 1 u
    have h1v : eR 1 = v := Equiv.swap_apply_left 1 v
    exact ⟨CLL, fun hle ↦ hnoSixteen counterexampleLL ((isContained_congr_left eLL).mpr hle),
      (isContained_congr_left eLL).mp (isContained_sup_edge_of_iso (Iso.sumCongr eL eR)
        (Or.inl ⟨congrArg Sum.inl h1u, congrArg Sum.inr h1v⟩))⟩

/-! ### Obstruction to Clique-Union Blueprints -/

private lemma not_copy_inr_block {V : Type*} {k : ℕ} {G' : SimpleGraph (V ⊕ Fin k × Fin 8)}
    {i : Fin k} (hs_closed : ∀ ⦃a b : V ⊕ Fin k × Fin 8⦄,
      a ∈ ({z | ∃ y : Fin 8, z = Sum.inr (i, y)} : Set _) →
      G'.Adj a b → b ∈ ({z | ∃ y : Fin 8, z = Sum.inr (i, y)} : Set _))
    {K : SimpleGraph (Fin 8 ⊕ Fin 8)} (hK : K.Connected) (g : Copy K G')
    (w : Fin 8 ⊕ Fin 8) (y : Fin 8) : g w ≠ Sum.inr (i, y) := by
  classical
  intro hgw
  let emb : ↥({z : V ⊕ Fin k × Fin 8 | ∃ y : Fin 8, z = Sum.inr (i, y)} : Set _) ↪ Fin 8 :=
    ⟨fun ⟨_, hz⟩ ↦ hz.choose, fun ⟨_, hz₁⟩ ⟨_, hz₂⟩ heq ↦
      Subtype.ext (hz₁.choose_spec.trans
        ((congrArg (fun y' ↦ Sum.inr (i, y')) heq).trans hz₂.choose_spec.symm))⟩
  exact not_mem_of_copy_connected_of_card_lt hK g hs_closed emb (by decide) w ⟨y, hgw⟩

private lemma copy_rest_of_saturated {V : Type*} {H : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hsat : IsGraphSaturated counterexampleF (H ⊕g ((⊥ : SimpleGraph (Fin k)) □ starEight))) :
    (counterexampleCC ⊕g (counterexampleCL ⊕g counterexampleLL)) ⊑ H := by
  classical
  let T8 := (⊥ : SimpleGraph (Fin k)) □ starEight
  let G := H ⊕g T8
  let i₀ : Fin k := ⟨0, hk⟩
  let u₀ : V ⊕ Fin k × Fin 8 := Sum.inr (i₀, 1)
  let v₀ : V ⊕ Fin k × Fin 8 := Sum.inr (i₀, 2)
  have hne : u₀ ≠ v₀ := fun h ↦
    (by decide : (1 : Fin 8) ≠ 2) (congrArg Prod.snd (Sum.inr.inj h))
  have hadj : ¬ G.Adj u₀ v₀ := by
    rintro (⟨hbot, _⟩ | ⟨hadj, _⟩)
    · exact hbot
    · have hnot : ¬ starEight.Adj 1 2 := by dsimp [starEight]; decide
      exact hnot hadj
  obtain ⟨f⟩ := hsat.isContained_sup_edge hne hadj
  let G' := G ⊔ SimpleGraph.edge u₀ v₀
  have h_not_inr : ∀ {K : SimpleGraph (Fin 8 ⊕ Fin 8)} (hK : K.Connected) (g : Copy K G'),
      ∀ w : Fin 8 ⊕ Fin 8, ∃ x : V, g w = Sum.inl x := by
    intro K hK g w
    cases hgw : g w with
    | inl x => exact ⟨x, rfl⟩
    | inr p =>
      exfalso
      refine not_copy_inr_block (i := p.1) (G' := G') (fun a b ⟨_, ha⟩ hab ↦ ?_) hK g w p.2 hgw
      subst ha
      rcases hab with hab | hab
      · cases b with
        | inl _ => exact False.elim (by simp [G] at hab)
        | inr q =>
          rcases hab with ⟨hbot, _⟩ | ⟨_, hfst⟩
          · exact False.elim hbot
          · exact ⟨q.2, congrArg (fun idx ↦ Sum.inr (idx, q.2)) hfst.symm⟩
      · rw [edge_adj] at hab
        rcases hab.1 with ⟨ha', rfl⟩ | ⟨ha', rfl⟩
        · exact ⟨2, congrArg (fun idx ↦ Sum.inr (idx, 2))
            (congrArg Prod.fst (Sum.inr.inj ha')).symm⟩
        · exact ⟨1, congrArg (fun idx ↦ Sum.inr (idx, 1))
            (congrArg Prod.fst (Sum.inr.inj ha')).symm⟩
  let fRest : Copy (counterexampleCC ⊕g (counterexampleCL ⊕g counterexampleLL)) G' :=
    f.comp Embedding.sumInr.toCopy
  have hinl : ∀ w : (Fin 8 ⊕ Fin 8) ⊕ (Fin 8 ⊕ Fin 8) ⊕ (Fin 8 ⊕ Fin 8),
      ∃ x : V, fRest w = Sum.inl x := by
    rintro (w | w | w)
    · exact h_not_inr connected_counterexampleCC (fRest.comp Embedding.sumInl.toCopy) w
    · exact h_not_inr connected_counterexampleCL
        ((fRest.comp Embedding.sumInr.toCopy).comp Embedding.sumInl.toCopy) w
    · exact h_not_inr connected_counterexampleLL
        ((fRest.comp Embedding.sumInr.toCopy).comp Embedding.sumInr.toCopy) w
  refine ⟨⟨⟨fun w ↦ (hinl w).choose, fun {a b} hab ↦ ?_⟩, fun a b heq ↦ ?_⟩⟩
  · have hadj' : G'.Adj (fRest a) (fRest b) := fRest.toHom.map_rel hab
    rw [(hinl a).choose_spec, (hinl b).choose_spec] at hadj'
    rcases hadj' with hadjG | hadjEdge
    · exact hadjG
    · rw [edge_adj] at hadjEdge
      rcases hadjEdge.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact False.elim (Sum.inl_ne_inr h1)
  · exact fRest.injective
      ((hinl a).choose_spec.trans ((congrArg Sum.inl heq).trans (hinl b).choose_spec.symm))

private lemma card_connectedComponent_ge_three {V : Type*} [Finite V] {H : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k)
    (hsat : IsGraphSaturated counterexampleF (H ⊕g ((⊥ : SimpleGraph (Fin k)) □ starEight)))
    (C : H.ConnectedComponent) :
    3 ≤ Nat.card C := by
  classical
  by_contra hlt
  push Not at hlt
  have hle2 : Nat.card C ≤ 2 := by omega
  let T8 := (⊥ : SimpleGraph (Fin k)) □ starEight
  let G := H ⊕g T8
  obtain ⟨u, hu⟩ := C.nonempty_supp
  let i₀ : Fin k := ⟨0, hk⟩
  let v : Fin k × Fin 8 := (i₀, 0)
  let u' : V ⊕ Fin k × Fin 8 := Sum.inl u
  let v' : V ⊕ Fin k × Fin 8 := Sum.inr v
  obtain ⟨f⟩ := hsat.isContained_sup_edge Sum.inl_ne_inr (not_adj_sum_inl_inr u v)
  let G'' := G ⊔ SimpleGraph.edge u' v'
  let B : Set (V ⊕ Fin k × Fin 8) :=
    {z | match z with | Sum.inl x => x ∈ C.supp | Sum.inr _ => True}
  have hB_closed : ∀ ⦃a b : V ⊕ Fin k × Fin 8⦄, a ∈ B → G''.Adj a b → b ∈ B := by
    intro a b ha hab
    rcases hab with hab | hab
    · cases a <;> cases b
      · exact C.mem_supp_of_adj_mem_supp ha hab
      · exact False.elim (not_adj_sum_inl_inr _ _ hab)
      · exact False.elim (not_adj_sum_inl_inr _ _ hab.symm)
      · trivial
    · rw [edge_adj] at hab
      rcases hab.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · trivial
      · exact hu
  let eB : (↥C ⊕ (Fin k × Fin 8)) ≃ ↥B :=
    { toFun := fun | Sum.inl x => ⟨Sum.inl x.1, x.2⟩ | Sum.inr p => ⟨Sum.inr p, trivial⟩
      invFun := fun | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩ | ⟨Sum.inr p, _⟩ => Sum.inr p
      left_inv := by rintro (⟨x, hx⟩ | p) <;> rfl
      right_inv := by rintro ⟨x | p, hx⟩ <;> rfl }
  let isoB : ((C.toSimpleGraph ⊕g T8) ⊔ SimpleGraph.edge (Sum.inl ⟨u, hu⟩) (Sum.inr v)) ≃g
      G''.induce B :=
    { toEquiv := eB
      map_rel_iff' := by
        rintro (⟨x, hx⟩ | p) (⟨y, hy⟩ | q) <;>
          simp [eB, G'', G, edge_adj, u', v', eq_comm, ConnectedComponent.toSimpleGraph_adj] }
  have hAcycB : (G''.induce B).IsAcyclic := isoB.isAcyclic_iff.mp
    ((isAcyclic_sum (IsAcyclic.of_card_le_two (by simpa [ENat.card_eq_coe_natCard] using hle2))
      (isAcyclic_bot_boxProd isTree_starEight.isAcyclic)).sup_edge_of_not_reachable
      (not_reachable_sum_inl_inr (⟨u, hu⟩ : ↥C) v))
  have hTriFreeB : counterexampleTri.Free (G''.induce B) :=
    hAcycB.cliqueFree_three.free_top_fin
  let M : Set (V ⊕ Fin k × Fin 8) :=
    {z | match z with | Sum.inl x => x ∈ C.supp | Sum.inr p => p.1 = i₀}
  have hM_closed : ∀ ⦃a b : V ⊕ Fin k × Fin 8⦄, a ∈ M → G''.Adj a b → b ∈ M := by
    intro a b ha hab
    rcases hab with hab | hab
    · cases a <;> cases b
      · exact C.mem_supp_of_adj_mem_supp ha hab
      · exact False.elim (not_adj_sum_inl_inr _ _ hab)
      · exact False.elim (not_adj_sum_inl_inr _ _ hab.symm)
      · rcases hab with ⟨hbot, _⟩ | ⟨_, hfst⟩
        · exact False.elim hbot
        · exact hfst.symm.trans ha
    · rw [edge_adj] at hab
      rcases hab.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rfl
      · exact hu
  have : Fintype C := Fintype.ofFinite C
  let embM : ↥M ↪ ↥C ⊕ Fin 8 :=
    ⟨fun | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩ | ⟨Sum.inr p, _⟩ => Sum.inr p.2,
     fun ⟨a, ha⟩ ⟨b, hb⟩ heq ↦ Subtype.ext (by
       cases a <;> cases b <;>
         first
         | exact False.elim (Sum.inl_ne_inr heq)
         | exact False.elim (Sum.inl_ne_inr heq.symm)
         | exact congrArg Sum.inl (congrArg Subtype.val (Sum.inl.inj heq))
         | exact congrArg Sum.inr (Prod.ext (ha.trans hb.symm) (Sum.inr.inj heq)))⟩
  have hcardM : Fintype.card (↥C ⊕ Fin 8) < Fintype.card (Fin 8 ⊕ Fin 8) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin]
    have hCcard : Fintype.card C ≤ 2 := by simpa [Nat.card_eq_fintype_card] using hle2
    omega
  have h_not_in_B : ∀ {K : SimpleGraph (Fin 8 ⊕ Fin 8)} (hK : K.Connected) (g : Copy K G''),
      ∀ w : Fin 8 ⊕ Fin 8, g w ∉ B := by
    intro K hK g w hmem
    cases hgw : g w with
    | inl x =>
      rw [hgw] at hmem
      exact not_mem_of_copy_connected_of_card_lt hK g hM_closed embM hcardM w (hgw ▸ hmem)
    | inr p =>
      by_cases hp : p.1 = i₀
      · exact not_mem_of_copy_connected_of_card_lt hK g hM_closed embM hcardM w (hgw ▸ hp)
      · refine not_copy_inr_block (i := p.1) (G' := G'') (fun a b ⟨_, ha⟩ hab ↦ ?_) hK g w p.2 hgw
        subst ha
        rcases hab with hab | hab
        · cases b with
          | inl _ => exact False.elim (by simp [G] at hab)
          | inr q =>
            rcases hab with ⟨hbot, _⟩ | ⟨_, hfst⟩
            · exact False.elim hbot
            · exact ⟨q.2, congrArg (fun idx ↦ Sum.inr (idx, q.2)) hfst.symm⟩
        · rw [edge_adj] at hab
          rcases hab.1 with ⟨ha', _⟩ | ⟨ha', _⟩
          · exact False.elim (Sum.inl_ne_inr ha'.symm)
          · exact False.elim (hp (congrArg Prod.fst (Sum.inr.inj ha')))
  have hf_not_B : ∀ x, f x ∉ B := by
    rintro (i | w | w | w)
    · intro hi
      have hall := copy_connected_subset_of_closed connected_counterexampleTri
        (f.comp Embedding.sumInl.toCopy) hB_closed hi
      exact hTriFreeB ⟨⟨⟨fun j ↦ ⟨f (Sum.inl j), hall j⟩, fun hadj ↦ f.toHom.map_rel hadj⟩,
        fun j₁ j₂ heq ↦ Sum.inl.inj (f.injective (congrArg Subtype.val heq))⟩⟩
    · exact h_not_in_B connected_counterexampleCC
        ((f.comp Embedding.sumInr.toCopy).comp Embedding.sumInl.toCopy) w
    · exact h_not_in_B connected_counterexampleCL
        (((f.comp Embedding.sumInr.toCopy).comp Embedding.sumInr.toCopy).comp
          Embedding.sumInl.toCopy) w
    · exact h_not_in_B connected_counterexampleLL
        (((f.comp Embedding.sumInr.toCopy).comp Embedding.sumInr.toCopy).comp
          Embedding.sumInr.toCopy) w
  refine hsat.free ⟨⟨⟨⇑f, fun {a b} hadj ↦ ?_⟩, f.injective⟩⟩
  rcases f.toHom.map_rel hadj with hadjG | hadjEdge
  · exact hadjG
  · exfalso
    rw [edge_adj] at hadjEdge
    rcases hadjEdge.1 with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact hf_not_B a (ha.symm ▸ hu)
    · exact hf_not_B b (hb.symm ▸ hu)

private lemma adj_of_mem_supp_of_ne {V : Type*} {H : SimpleGraph V}
    (hcomp : ∀ C : H.ConnectedComponent, C.toSimpleGraph = ⊤)
    {C : H.ConnectedComponent} {u v : V} (hu : u ∈ C.supp) (hv : v ∈ C.supp) (hne : u ≠ v) :
    H.Adj u v := by
  have htop : (⊤ : SimpleGraph C).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
    fun heq ↦ hne (congrArg Subtype.val heq)
  rw [← hcomp C] at htop
  exact htop

private lemma card_finset_le_two_of_disjoint_range {V : Type*} {H : SimpleGraph V} {k : ℕ}
    (hsat : IsGraphSaturated counterexampleF (H ⊕g ((⊥ : SimpleGraph (Fin k)) □ starEight)))
    (hcomp : ∀ C : H.ConnectedComponent, C.toSimpleGraph = ⊤)
    (g : Copy (counterexampleCC ⊕g (counterexampleCL ⊕g counterexampleLL)) H)
    {C : H.ConnectedComponent} (s : Finset V) (hs_sub : ∀ v ∈ s, v ∈ C.supp)
    (hs_disj : ∀ v ∈ s, v ∉ Set.range g) :
    s.card ≤ 2 := by
  classical
  by_contra hlt
  push Not at hlt
  have hcard : Fintype.card (Fin 3) ≤ Fintype.card s := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hlt
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f : Copy counterexampleF (H ⊕g ((⊥ : SimpleGraph (Fin k)) □ starEight)) :=
    { toHom :=
        { toFun := Sum.elim (fun i ↦ Sum.inl (e i).1) (fun w ↦ Sum.inl (g w))
          map_rel' := by
            rintro (i | w₁) (j | w₂) hadj
            · simp only [Sum.elim_inl, sum_adj_inl]
              have hne : (e i).1 ≠ (e j).1 := fun heq ↦ hadj (e.injective (Subtype.ext heq))
              exact adj_of_mem_supp_of_ne hcomp (hs_sub _ (e i).2) (hs_sub _ (e j).2) hne
            · exact False.elim (not_adj_sum_inl_inr i w₂ hadj)
            · exact False.elim (not_adj_sum_inl_inr j w₁ hadj.symm)
            · simp only [Sum.elim_inr, sum_adj_inl]
              exact g.toHom.map_rel hadj }
      injective' := by
        rintro (i | w₁) (j | w₂) heq
        · exact congrArg Sum.inl (e.injective (Subtype.ext (Sum.inl.inj heq)))
        · exact False.elim (hs_disj _ (e i).2 ⟨w₂, (Sum.inl.inj heq).symm⟩)
        · exact False.elim (hs_disj _ (e j).2 ⟨w₁, Sum.inl.inj heq⟩)
        · exact congrArg Sum.inr (g.injective (Sum.inl.inj heq)) }
  exact hsat.free ⟨f⟩

/-- If `H` is a disjoint union of cliques on a finite vertex type `V` and `(H, starEight)` is a
`counterexampleF`-saturated blueprint, then `48 ≤ Fintype.card V ≤ 54`, and in particular
`Fintype.card V % 8 ≠ 7`. -/
theorem card_mod_eight_ne_seven_of_isDisjointUnionOfCliques_saturated
    {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hH : IsDisjointUnionOfCliques H)
    (hbp : IsGraphSaturatedBlueprint counterexampleF H starEight) :
    48 ≤ Fintype.card V ∧ Fintype.card V ≤ 54 ∧ Fintype.card V % 8 ≠ 7 := by
  classical
  obtain ⟨_, K, hK⟩ := isGraphSaturatedBlueprint_iff.mp hbp
  let k : ℕ := max K 1
  have hk : 1 ≤ k := le_max_right K 1
  have hsatk : IsGraphSaturated counterexampleF (H ⊕g ((⊥ : SimpleGraph (Fin k)) □ starEight)) :=
    hK k (le_max_left K 1)
  have hcomp : ∀ C : H.ConnectedComponent, C.toSimpleGraph = ⊤ :=
    (isDisjointUnionOfCliques_iff_forall_connectedComponent_eq_top H).mp hH
  obtain ⟨g⟩ := copy_rest_of_saturated hk hsatk
  have h48 : 48 ≤ Fintype.card V := by
    have hle := Fintype.card_le_of_embedding g.toEmbedding
    simpa [Fintype.card_sum, Fintype.card_fin] using hle
  let C₁ : H.ConnectedComponent := H.connectedComponentMk (g (Sum.inl (Sum.inl 0)))
  let C₂ : H.ConnectedComponent := H.connectedComponentMk (g (Sum.inr (Sum.inl (Sum.inl 0))))
  let C₃ : H.ConnectedComponent := H.connectedComponentMk (g (Sum.inr (Sum.inr (Sum.inl 0))))
  have hrange_sub : ∀ w, g w ∈ C₁.supp ∪ C₂.supp ∪ C₃.supp := by
    rintro (w | w | w)
    · exact Or.inl (Or.inl (ConnectedComponent.sound
        ((connected_counterexampleCC w (Sum.inl 0)).map (g.comp Embedding.sumInl.toCopy).toHom)))
    · exact Or.inl (Or.inr (ConnectedComponent.sound
        ((connected_counterexampleCL w (Sum.inl 0)).map
          ((g.comp Embedding.sumInr.toCopy).comp Embedding.sumInl.toCopy).toHom)))
    · exact Or.inr (ConnectedComponent.sound
        ((connected_counterexampleLL w (Sum.inl 0)).map
          ((g.comp Embedding.sumInr.toCopy).comp Embedding.sumInr.toCopy).toHom))
  have : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  have hall_comp : ∀ C : H.ConnectedComponent,
      C ∈ ({C₁, C₂, C₃} : Finset H.ConnectedComponent) := by
    intro C
    by_contra hnot
    have hdisj : ∀ v ∈ Finset.univ.filter (· ∈ C.supp), v ∉ Set.range g := by
      rintro v hv ⟨w, rfl⟩
      rw [Finset.mem_filter] at hv
      have hne1 : C ≠ C₁ := fun h ↦ hnot (by simp [h])
      have hne2 : C ≠ C₂ := fun h ↦ hnot (by simp [h])
      have hne3 : C ≠ C₃ := fun h ↦ hnot (by simp [h])
      rcases hrange_sub w with (h1 | h2) | h3
      · exact hne1 (ConnectedComponent.eq_of_common_vertex hv.2 h1)
      · exact hne2 (ConnectedComponent.eq_of_common_vertex hv.2 h2)
      · exact hne3 (ConnectedComponent.eq_of_common_vertex hv.2 h3)
    have hle2 := card_finset_le_two_of_disjoint_range hsatk hcomp g
      (Finset.univ.filter (· ∈ C.supp)) (fun v hv ↦ (Finset.mem_filter.mp hv).2) hdisj
    have hge3 := card_connectedComponent_ge_three hk hsatk C
    have hcard_eq : (Finset.univ.filter (· ∈ C.supp)).card = Nat.card C := by
      have : Fintype C := Fintype.ofFinite C
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    omega
  have hcomp_card : Fintype.card H.ConnectedComponent ≤ 3 :=
    (Finset.card_le_card fun C _ ↦ hall_comp C).trans Finset.card_le_three
  let R : Finset V := Finset.univ.image g
  have hR_card : R.card = 48 := by
    have hinj : Function.Injective (⇑g) := fun a b h ↦ g.injective h
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ]
    simp [Fintype.card_sum, Fintype.card_fin]
  have hRc_sub : Rᶜ ⊆ (Finset.univ : Finset H.ConnectedComponent).biUnion
      (fun C ↦ Finset.univ.filter (fun v ↦ v ∈ C.supp ∧ v ∉ Set.range g)) := by
    intro v hv
    rw [Finset.mem_compl, Finset.mem_image] at hv
    refine Finset.mem_biUnion.mpr ⟨H.connectedComponentMk v, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, rfl, fun ⟨w, hw⟩ ↦ hv ⟨w, Finset.mem_univ _, hw⟩⟩
  have hRc_card : Rᶜ.card ≤ 6 :=
    calc
      Rᶜ.card ≤ ((Finset.univ : Finset H.ConnectedComponent).biUnion
          (fun C ↦ Finset.univ.filter (fun v ↦ v ∈ C.supp ∧ v ∉ Set.range g))).card :=
        Finset.card_le_card hRc_sub
      _ ≤ ∑ C : H.ConnectedComponent,
          (Finset.univ.filter (fun v ↦ v ∈ C.supp ∧ v ∉ Set.range g)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _ : H.ConnectedComponent, 2 := Finset.sum_le_sum fun C _ ↦
        card_finset_le_two_of_disjoint_range hsatk hcomp g _
          (fun v hv ↦ (Finset.mem_filter.mp hv).2.1) (fun v hv ↦ (Finset.mem_filter.mp hv).2.2)
      _ = Fintype.card H.ConnectedComponent * 2 := by simp
      _ ≤ 3 * 2 := Nat.mul_le_mul_right 2 hcomp_card
  have hsum_card : R.card + Rᶜ.card = Fintype.card V := Finset.card_add_card_compl R
  have h54 : Fintype.card V ≤ 54 := by omega
  refine ⟨h48, h54, by omega⟩

/-! ### Non-Saturation of the Truszczyński–Tuza Graph -/

/-- The graph $a K_{15} \cup b K_{14} \cup 4(K_{15} \cup T) \cup K_{47}$, where $T$ is
`starEight`. -/
def truszczynskiTuzaGraph (a b : ℕ) :
    SimpleGraph (((Fin a × Fin 15) ⊕ (Fin b × Fin 14)) ⊕
      (Fin 4 × (Fin 15 ⊕ Fin 8)) ⊕ Fin 47) :=
  (((⊥ : SimpleGraph (Fin a)) □ (⊤ : SimpleGraph (Fin 15))) ⊕g
    ((⊥ : SimpleGraph (Fin b)) □ (⊤ : SimpleGraph (Fin 14)))) ⊕g
  (((⊥ : SimpleGraph (Fin 4)) □ ((⊤ : SimpleGraph (Fin 15)) ⊕g starEight)) ⊕g
    (⊤ : SimpleGraph (Fin 47)))

private def ttBlock {a b : ℕ} :
    (((Fin a × Fin 15) ⊕ (Fin b × Fin 14)) ⊕ (Fin 4 × (Fin 15 ⊕ Fin 8)) ⊕ Fin 47) →
      (Fin a ⊕ Fin b) ⊕ (Fin 4 ⊕ Fin 4) ⊕ Unit
  | Sum.inl (Sum.inl (i, _)) => Sum.inl (Sum.inl i)
  | Sum.inl (Sum.inr (j, _)) => Sum.inl (Sum.inr j)
  | Sum.inr (Sum.inl (k, Sum.inl _)) => Sum.inr (Sum.inl (Sum.inl k))
  | Sum.inr (Sum.inl (k, Sum.inr _)) => Sum.inr (Sum.inl (Sum.inr k))
  | Sum.inr (Sum.inr _) => Sum.inr (Sum.inr ())

private def ttExtract {a b : ℕ} :
    (((Fin a × Fin 15) ⊕ (Fin b × Fin 14)) ⊕ (Fin 4 × (Fin 15 ⊕ Fin 8)) ⊕ Fin 47) → Fin 15
  | Sum.inl (Sum.inl (_, u)) => u
  | Sum.inl (Sum.inr (_, u)) => Fin.castLE (by decide) u
  | Sum.inr (Sum.inl (_, Sum.inl u)) => u
  | Sum.inr (Sum.inl (_, Sum.inr u)) => Fin.castLE (by decide) u
  | Sum.inr (Sum.inr _) => 0

private lemma ttExtract_inj_on_block {a b : ℕ}
    {x₁ x₂ : ((Fin a × Fin 15) ⊕ (Fin b × Fin 14)) ⊕ (Fin 4 × (Fin 15 ⊕ Fin 8)) ⊕ Fin 47}
    (hb : ttBlock x₁ = ttBlock x₂) (hne : ttBlock x₁ ≠ Sum.inr (Sum.inr ()))
    (heq : ttExtract x₁ = ttExtract x₂) : x₁ = x₂ := by
  rcases x₁ with ((⟨i₁, u₁⟩ | ⟨j₁, u₁⟩) | (⟨k₁, u₁ | u₁⟩ | z₁)) <;>
    rcases x₂ with ((⟨i₂, u₂⟩ | ⟨j₂, u₂⟩) | (⟨k₂, u₂ | u₂⟩ | z₂)) <;>
    simp only [ttBlock, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hb
  · have hu : u₁ = u₂ := heq; subst hb hu; rfl
  · have hu : u₁ = u₂ := Fin.ext (by simpa [ttExtract, Fin.ext_iff] using heq); subst hb hu; rfl
  · have hu : u₁ = u₂ := heq; subst hb hu; rfl
  · have hu : u₁ = u₂ := Fin.ext (by simpa [ttExtract, Fin.ext_iff] using heq); subst hb hu; rfl
  · exact False.elim (hne rfl)

private lemma ttBlock_eq_of_adj_truszczynskiTuzaGraph {a b : ℕ} :
    ∀ ⦃x y : ((Fin a × Fin 15) ⊕ (Fin b × Fin 14)) ⊕ (Fin 4 × (Fin 15 ⊕ Fin 8)) ⊕ Fin 47⦄,
      (truszczynskiTuzaGraph a b).Adj x y → ttBlock x = ttBlock y := by
  intro x y h
  rcases x with ((⟨i₁, x₁⟩ | ⟨j₁, x₁⟩) | (⟨k₁, x₁ | x₁⟩ | z₁)) <;>
    rcases y with ((⟨i₂, y₂⟩ | ⟨j₂, y₂⟩) | (⟨k₂, y₂ | y₂⟩ | z₂)) <;>
    simp only [truszczynskiTuzaGraph, sum_adj, boxProd_adj, bot_adj, false_and, false_or] at h
  · rcases h with ⟨_, hi⟩; simp [ttBlock, hi]
  · rcases h with ⟨_, hj⟩; simp [ttBlock, hj]
  · rcases h with ⟨_, hk⟩; simp [ttBlock, hk]
  · rcases h with ⟨_, hk⟩; simp [ttBlock, hk]
  · rfl

private lemma free_counterexampleF_of_ttBlock {a b : ℕ}
    {G : SimpleGraph (((Fin a × Fin 15) ⊕ (Fin b × Fin 14)) ⊕
      (Fin 4 × (Fin 15 ⊕ Fin 8)) ⊕ Fin 47)}
    (hblock : ∀ ⦃x y⦄, G.Adj x y → ttBlock x = ttBlock y) :
    counterexampleF.Free G := by
  rintro ⟨f⟩
  have h_in_k47 : ∀ {K : SimpleGraph (Fin 8 ⊕ Fin 8)} (hK : K.Connected) (g : Copy K G),
      ∀ w : Fin 8 ⊕ Fin 8, ∃ z : Fin 47, g w = Sum.inr (Sum.inr z) := by
    intro K hK g w
    have hnot_tag : ttBlock (g w) ≠ Sum.inr (Sum.inr ()) → False := by
      intro htag
      let s : Set _ := {z | ttBlock z = ttBlock (g w)}
      have hs_closed : ∀ ⦃x y⦄, x ∈ s → G.Adj x y → y ∈ s :=
        fun x y hx hxy ↦ (hblock hxy).symm.trans hx
      let emb : ↥s ↪ Fin 15 :=
        ⟨fun ⟨z, _⟩ ↦ ttExtract z, fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq ↦
          Subtype.ext (ttExtract_inj_on_block (hz₁.trans hz₂.symm) (hz₁ ▸ htag) heq)⟩
      exact not_mem_of_copy_connected_of_card_lt hK g hs_closed emb (by decide) w rfl
    cases hgw : g w with
    | inr x =>
      cases x with
      | inr z => exact ⟨z, rfl⟩
      | inl kp =>
        exfalso; apply hnot_tag; rw [hgw]
        rcases kp with ⟨k, p | p⟩ <;> simp [ttBlock]
    | inl x =>
      exfalso; apply hnot_tag; rcases x with ⟨i, u⟩ | ⟨j, u⟩ <;> simp [hgw, ttBlock]
  let fRest : Copy (counterexampleCC ⊕g (counterexampleCL ⊕g counterexampleLL)) G :=
    f.comp Embedding.sumInr.toCopy
  have hk47 : ∀ w : (Fin 8 ⊕ Fin 8) ⊕ (Fin 8 ⊕ Fin 8) ⊕ (Fin 8 ⊕ Fin 8),
      ∃ z : Fin 47, fRest w = Sum.inr (Sum.inr z) := by
    rintro (w | w | w)
    · exact h_in_k47 connected_counterexampleCC (fRest.comp Embedding.sumInl.toCopy) w
    · exact h_in_k47 connected_counterexampleCL
        ((fRest.comp Embedding.sumInr.toCopy).comp Embedding.sumInl.toCopy) w
    · exact h_in_k47 connected_counterexampleLL
        ((fRest.comp Embedding.sumInr.toCopy).comp Embedding.sumInr.toCopy) w
  let emb : ((Fin 8 ⊕ Fin 8) ⊕ (Fin 8 ⊕ Fin 8) ⊕ (Fin 8 ⊕ Fin 8)) ↪ Fin 47 :=
    ⟨fun w ↦ (hk47 w).choose, fun w₁ w₂ heq ↦ fRest.injective
      ((hk47 w₁).choose_spec.trans
        ((congrArg (fun z ↦ Sum.inr (Sum.inr z)) heq).trans (hk47 w₂).choose_spec.symm))⟩
  have hle := Fintype.card_le_of_embedding emb
  simp [Fintype.card_sum, Fintype.card_fin] at hle

/-- For all `a, b : ℕ`, `truszczynskiTuzaGraph a b` is `counterexampleF`-free. -/
theorem free_counterexampleF_truszczynskiTuzaGraph (a b : ℕ) :
    counterexampleF.Free (truszczynskiTuzaGraph a b) :=
  free_counterexampleF_of_ttBlock ttBlock_eq_of_adj_truszczynskiTuzaGraph

/-- For all `a, b : ℕ`, `truszczynskiTuzaGraph a b` is not `counterexampleF`-saturated. -/
theorem not_isGraphSaturated_truszczynskiTuzaGraph (a b : ℕ) :
    ¬ IsGraphSaturated counterexampleF (truszczynskiTuzaGraph a b) := by
  intro hsat
  let u : ((Fin a × Fin 15) ⊕ (Fin b × Fin 14)) ⊕ (Fin 4 × (Fin 15 ⊕ Fin 8)) ⊕ Fin 47 :=
    Sum.inr (Sum.inl (0, Sum.inr 1))
  let v : ((Fin a × Fin 15) ⊕ (Fin b × Fin 14)) ⊕ (Fin 4 × (Fin 15 ⊕ Fin 8)) ⊕ Fin 47 :=
    Sum.inr (Sum.inl (0, Sum.inr 2))
  have hne : u ≠ v := fun h ↦ by simp [u, v] at h
  have hadj : ¬ (truszczynskiTuzaGraph a b).Adj u v := by
    intro h
    simp only [truszczynskiTuzaGraph, u, v, sum_adj, boxProd_adj, bot_adj, false_and, false_or,
      and_true] at h
    exact (by dsimp [starEight]; decide : ¬ starEight.Adj 1 2) h
  refine (free_counterexampleF_of_ttBlock fun x y hxy ↦ ?_) (hsat.isContained_sup_edge hne hadj)
  rcases hxy with hxy | hxy
  · exact ttBlock_eq_of_adj_truszczynskiTuzaGraph hxy
  · rw [edge_adj] at hxy
    rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-! ### Unique Minimality of `starEight` Among Trees Satisfying `TreeExtCreatesNewComponent` -/

private lemma exists_sixteen_component_contained_two_sum_sup_edge {W : Type*}
    {T' : SimpleGraph W} (hT' : T'.IsTree)
    (hExt : TreeExtCreatesNewComponent counterexampleF T') (u v : W) :
    ∃ K : SimpleGraph (Fin 8 ⊕ Fin 8),
      (K = counterexampleCC ∨ K = counterexampleCL ∨ K = counterexampleLL) ∧
      K ⊑ ((T' ⊕g T') ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inr v)) := by
  obtain ⟨C, _, hsub⟩ := (treeExtCreatesNewComponent_iff.mp hExt).2 u v
  have hT₂ : ((T' ⊕g T') ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inr v)).IsTree :=
    isTree_two_sum_sup_edge hT' u v
  have hTriFree : counterexampleTri.Free
      ((T' ⊕g T') ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inr v)) :=
    hT₂.isAcyclic.cliqueFree_three.free_top_fin
  rcases connectedComponent_counterexampleF_iso C with hTri | hCC | hCL | hLL
  · obtain ⟨eTri⟩ := hTri
    exact False.elim (hTriFree ((isContained_congr_left eTri).mp hsub))
  · obtain ⟨eCC⟩ := hCC
    exact ⟨counterexampleCC, Or.inl rfl, (isContained_congr_left eCC).mp hsub⟩
  · obtain ⟨eCL⟩ := hCL
    exact ⟨counterexampleCL, Or.inr (Or.inl rfl), (isContained_congr_left eCL).mp hsub⟩
  · obtain ⟨eLL⟩ := hLL
    exact ⟨counterexampleLL, Or.inr (Or.inr rfl), (isContained_congr_left eLL).mp hsub⟩

/-- Every finite tree `T'` on `Fin r` satisfying `TreeExtCreatesNewComponent counterexampleF T'`
has at least `8` vertices. -/
theorem eight_le_card_of_treeExtCreatesNewComponent_counterexampleF {r : ℕ}
    {T' : SimpleGraph (Fin r)} (hT' : T'.IsTree)
    (hExt : TreeExtCreatesNewComponent counterexampleF T') :
    8 ≤ r := by
  obtain ⟨u⟩ := hT'.connected.nonempty
  obtain ⟨K, _, ⟨φ⟩⟩ := exists_sixteen_component_contained_two_sum_sup_edge hT' hExt u u
  have hle := Fintype.card_le_of_embedding φ.toEmbedding
  simp only [Fintype.card_sum, Fintype.card_fin] at hle
  omega

private lemma eq_starGraph_of_isTree_of_seven_le_degree {T' : SimpleGraph (Fin 8)}
    [DecidableRel T'.Adj] (hT' : T'.IsTree) {c : Fin 8} (hc : 7 ≤ T'.degree c) :
    T' = starGraph c := by
  have hsub : T'.neighborFinset c ⊆ Finset.univ.erase c := fun x hx ↦
    Finset.mem_erase.mpr ⟨((T'.mem_neighborFinset c x).mp hx).ne.symm, Finset.mem_univ x⟩
  have herase_card : (Finset.univ.erase c).card = 7 := by simp
  have hnbr_eq : T'.neighborFinset c = Finset.univ.erase c :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [herase_card, T'.card_neighborFinset_eq_degree]; exact hc)
  have hstar_le : starGraph c ≤ T' := by
    intro x y hxy
    rw [starGraph_adj] at hxy
    rcases hxy with ⟨hne, hxc | hyc⟩
    · rw [hxc]
      exact (T'.mem_neighborFinset c y).mp
        (hnbr_eq ▸ Finset.mem_erase.mpr ⟨(hxc ▸ hne).symm, Finset.mem_univ y⟩)
    · rw [hyc]
      exact ((T'.mem_neighborFinset c x).mp
        (hnbr_eq ▸ Finset.mem_erase.mpr ⟨hyc ▸ hne, Finset.mem_univ x⟩)).symm
  have hT'_edges : T'.edgeSet.ncard = 7 := by
    have h := hT'.ncard_edgeSet_add_one; rw [Nat.card_fin] at h; omega
  have hS_edges : (starGraph c).edgeSet.ncard = 7 := by
    have h := (SimpleGraph.isTree_starGraph c).ncard_edgeSet_add_one
    rw [Nat.card_fin] at h; omega
  have hedge_eq : (starGraph c).edgeSet = T'.edgeSet :=
    Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hstar_le)
      (by rw [hT'_edges, hS_edges]) (Set.toFinite _)
  exact (SimpleGraph.edgeSet_inj.mp hedge_eq).symm

private def starGraphIsoStarEight (c : Fin 8) : starGraph c ≃g starEight where
  toEquiv := Equiv.swap c 0
  map_rel_iff' := by
    intro x y
    simp only [starEight, starGraph_adj, ne_eq, (Equiv.swap c 0).injective.eq_iff]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro (hx | hy)
      · exact Or.inl ((Equiv.swap c 0).injective (hx.trans (Equiv.swap_apply_left c 0).symm))
      · exact Or.inr ((Equiv.swap c 0).injective (hy.trans (Equiv.swap_apply_left c 0).symm))
    · rintro (hxc | hyc)
      · rw [hxc]; exact Or.inl (Equiv.swap_apply_left c 0)
      · rw [hyc]; exact Or.inr (Equiv.swap_apply_left c 0)

/-- Every 8-vertex tree `T'` on `Fin r` (`r = 8`) satisfying
`TreeExtCreatesNewComponent counterexampleF T'` is isomorphic to `starEight`. -/
theorem iso_starEight_of_card_eight_treeExtCreatesNewComponent_counterexampleF {r : ℕ}
    {T' : SimpleGraph (Fin r)} (hr : r = 8) (hT' : T'.IsTree)
    (hExt : TreeExtCreatesNewComponent counterexampleF T') :
    Nonempty (T' ≃g starEight) := by
  subst hr
  classical
  obtain ⟨u, hu_deg⟩ := hT'.exists_vert_degree_one_of_nontrivial
  obtain ⟨u', _, hu_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hu_deg
  let T₂ := (T' ⊕g T') ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inr u)
  obtain ⟨K, hK, ⟨φ⟩⟩ := exists_sixteen_component_contained_two_sum_sup_edge hT' hExt u u
  have hK_adj : ∀ j : Fin 8, j ≠ 0 → K.Adj (Sum.inl 0) (Sum.inl j) := by
    intro j hj
    have hstar : (starEight ⊕g starEight).Adj (Sum.inl 0) (Sum.inl j) := by
      simp [starEight, starGraph_adj, hj.symm]
    rcases hK with hEq | hEq | hEq <;> (rw [hEq]; exact Or.inl hstar)
  let z : Fin 8 ⊕ Fin 8 := φ (Sum.inl 0)
  let S : Finset (Fin 8 ⊕ Fin 8) :=
    (Finset.univ.erase (0 : Fin 8)).image fun j : Fin 8 ↦ φ (Sum.inl j)
  have hS_card : S.card = 7 := by
    have hinj : Function.Injective (fun j : Fin 8 ↦ φ (Sum.inl j)) :=
      fun j₁ j₂ h ↦ Sum.inl.inj (φ.injective h)
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hS_adj : ∀ y ∈ S, T₂.Adj z y := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact φ.toHom.map_rel (hK_adj j (Finset.mem_erase.mp hj).1)
  have hz_ne_inl_u : z ≠ Sum.inl u := by
    intro hzu
    have hsub : S ⊆ {Sum.inl u', Sum.inr u} := by
      intro y hy
      have hadj := hS_adj y hy
      rw [hzu] at hadj
      rcases hadj with hTT | hedge
      · rcases y with w | w
        · rw [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl (congrArg Sum.inl (hu_uniq w hTT))
        · exact False.elim (by simp at hTT)
      · rw [edge_adj] at hedge
        rcases hedge.1 with ⟨_, rfl⟩ | ⟨h, _⟩
        · simp
        · cases h
    have hle : S.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  have hz_ne_inr_u : z ≠ Sum.inr u := by
    intro hzu
    have hsub : S ⊆ {Sum.inr u', Sum.inl u} := by
      intro y hy
      have hadj := hS_adj y hy
      rw [hzu] at hadj
      rcases hadj with hTT | hedge
      · rcases y with w | w
        · exact False.elim (by simp at hTT)
        · rw [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl (congrArg Sum.inr (hu_uniq w hTT))
      · rw [edge_adj] at hedge
        rcases hedge.1 with ⟨h, _⟩ | ⟨_, rfl⟩
        · cases h
        · simp
    have hle : S.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  obtain ⟨c, hc_deg⟩ : ∃ c : Fin 8, 7 ≤ T'.degree c := by
    rcases hzc : z with c | c
    · have hcu : c ≠ u := fun h ↦ hz_ne_inl_u (hzc.trans (congrArg Sum.inl h))
      have hsub : S ⊆ (T'.neighborFinset c).image Sum.inl := by
        intro y hy
        have hadj := hS_adj y hy
        rw [hzc] at hadj
        rcases hadj with hTT | hedge
        · rcases y with w | w
          · exact Finset.mem_image.mpr ⟨w, (T'.mem_neighborFinset c w).mpr hTT, rfl⟩
          · exact False.elim (by simp at hTT)
        · rw [edge_adj] at hedge
          rcases hedge.1 with ⟨h, _⟩ | ⟨h, _⟩
          · exact False.elim (hcu (Sum.inl.inj h))
          · cases h
      refine ⟨c, ?_⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [hS_card, T'.card_neighborFinset_eq_degree] at hle
      exact hle
    · have hcu : c ≠ u := fun h ↦ hz_ne_inr_u (hzc.trans (congrArg Sum.inr h))
      have hsub : S ⊆ (T'.neighborFinset c).image Sum.inr := by
        intro y hy
        have hadj := hS_adj y hy
        rw [hzc] at hadj
        rcases hadj with hTT | hedge
        · rcases y with w | w
          · exact False.elim (by simp at hTT)
          · exact Finset.mem_image.mpr ⟨w, (T'.mem_neighborFinset c w).mpr hTT, rfl⟩
        · rw [edge_adj] at hedge
          rcases hedge.1 with ⟨h, _⟩ | ⟨h, _⟩
          · cases h
          · exact False.elim (hcu (Sum.inr.inj h))
      refine ⟨c, ?_⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [hS_card, T'.card_neighborFinset_eq_degree] at hle
      exact hle
  have hT'_eq : T' = starGraph c := eq_starGraph_of_isTree_of_seven_le_degree hT' hc_deg
  rw [hT'_eq]
  exact ⟨starGraphIsoStarEight c⟩

end Papers.arxiv_2401_10847
