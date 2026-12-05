module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Jakob Zimmermann, "Induced
   Tur\'an problem in bipartite graphs", arXiv:2401.11296, https://arxiv.org/abs/2401.11296v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Papers.arxiv_2401_11296.ExtremalDefs

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound

/-!
# Bipartite Graphs, Hedgehogs, Powerset Incidence Graphs, and VC-Dimension

Core bipartite definitions, hedgehog constructions, powerset incidence graphs, bipartite
VC-dimension, and concrete sanity witnesses for *"Induced Turán problem in bipartite graphs"* by
Maria Axenovich and Jakob Zimmermann (`arXiv:2401.11296`, Sections 1--2).

## Main declarations

* **Bipartite neighborhoods, subgraphs, and side-respecting embeddings**:
  `bipartiteRightNeighbors`, `bipartiteLeftNeighbors`,
  `sum_card_bipartiteLeftNeighbors_powersetCard`, `bipartiteSubgraph`, `bipartiteSubgraphEmbedding`,
  `HasBipartiteCopy`, `HasSideRespectingInducedCopy`, `HasInducedCopyWithBodyInLeft`,
  `hasInducedCopyWithBodyInLeft_iff_hasSideRespectingInducedCopy`.
* **Hedgehogs and augmented hedgehogs**: `hedgehogGraph`, `augmentedHedgehogGraph`,
  `augmentedHedgehogGraphZeroIso`, `card_verts_hedgehogGraph`, `card_edgeFinset_hedgehogGraph`,
  `card_verts_augmentedHedgehogGraph`, `card_edgeFinset_augmentedHedgehogGraph`,
  `deletionGamma_augmentedHedgehogGraph`.
* **Powerset incidence graphs and bipartite VC-dimension**: `powersetIncidenceGraph`,
  `bipartiteVCDimLeft`, `bipartiteVCDimRight`, `bipartiteVCDimRight_eq_bipartiteVCDimLeft_swap`,
  `bipartiteVCDimLeft_le_iff_not_hasSideRespectingInducedCopy`.
* **Nontrivial sanity witnesses**: `card_edgeFinset_augmentedHedgehogGraph_four_three_one`,
  `bipartiteVCDimLeft_powersetIncidenceGraph`, `bipartiteVCDimLeft_powersetIncidenceGraph_two`,
  `isRatioAlmostRegular_hedgehogGraph_three_two_two`,
  `not_isRatioAlmostRegular_hedgehogGraph_three_two_two_one`.

## Source correspondence

Corresponds to `arXiv:2401.11296`, Section 1 and Section 2:
* Hedgehog $H(k, d, j)$ and augmented hedgehog $W(k, d, r)$ (line 105):
  `hedgehogGraph`, `augmentedHedgehogGraph`, `HasInducedCopyWithBodyInLeft`.
* Powerset incidence graph and bipartite VC-dimension (lines 161--170):
  `HasBipartiteCopy`, `HasSideRespectingInducedCopy`, `powersetIncidenceGraph`,
  `bipartiteVCDimLeft`, `bipartiteVCDimRight`,
  `bipartiteVCDimLeft_le_iff_not_hasSideRespectingInducedCopy`.
* Crossing bipartite subgraph $G[A', B']$ and common neighborhood $N_G(X)$ (lines 172--173, 380):
  `bipartiteSubgraph`, `bipartiteRightNeighbors`, `bipartiteLeftNeighbors`,
  `sum_card_bipartiteLeftNeighbors_powersetCard`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2401_11296

/-! ### 1. Bipartite neighborhoods, `G[A', B']`, and side-respecting embeddings -/

section BipartiteNeighborhoods
variable {A B : Type*}

/-- Common right neighborhood `N_G(X) ⊆ B` of `X : Finset A` in `G : SimpleGraph (A ⊕ B)`. -/
def bipartiteRightNeighbors [Fintype B] (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (X : Finset A) : Finset B :=
  Finset.univ.filter fun b ↦ ∀ a ∈ X, G.Adj (Sum.inl a) (Sum.inr b)

theorem bipartiteRightNeighbors_def [Fintype B] (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (X : Finset A) : bipartiteRightNeighbors G X =
      Finset.univ.filter fun b ↦ ∀ a ∈ X, G.Adj (Sum.inl a) (Sum.inr b) := rfl

@[simp, grind =]
theorem mem_bipartiteRightNeighbors [Fintype B] {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj]
    {X : Finset A} {b : B} :
    b ∈ bipartiteRightNeighbors G X ↔ ∀ a ∈ X, G.Adj (Sum.inl a) (Sum.inr b) := by
  simp [bipartiteRightNeighbors]

@[simp, grind =]
theorem bipartiteRightNeighbors_empty [Fintype B] (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] :
    bipartiteRightNeighbors G ∅ = Finset.univ := by ext b; simp

theorem bipartiteRightNeighbors_singleton [Fintype B] (G : SimpleGraph (A ⊕ B))
    [DecidableRel G.Adj] (a : A) :
    bipartiteRightNeighbors G {a} = Finset.univ.filter fun b ↦ G.Adj (Sum.inl a) (Sum.inr b) := by
  ext b; simp

theorem bipartiteRightNeighbors_union [DecidableEq A] [Fintype B] [DecidableEq B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] (X₁ X₂ : Finset A) :
    bipartiteRightNeighbors G (X₁ ∪ X₂) =
      bipartiteRightNeighbors G X₁ ∩ bipartiteRightNeighbors G X₂ := by
  ext b; simp [or_imp, forall_and]

/-- Common right neighborhoods reverse inclusion. -/
theorem bipartiteRightNeighbors_anti [Fintype B] (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] :
    Antitone (bipartiteRightNeighbors G) := fun _ _ h _ hb ↦
  mem_bipartiteRightNeighbors.mpr fun a ha ↦ mem_bipartiteRightNeighbors.mp hb a (h ha)

/-- In `G ≤ completeBipartiteGraph A B`, `#(bipartiteRightNeighbors G {a})` equals
`G.degree (Sum.inl a)`. -/
theorem card_bipartiteRightNeighbors_singleton_eq_degree [Fintype A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph A B) (a : A) :
    #(bipartiteRightNeighbors G {a}) = G.degree (Sum.inl a) := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun b _ ↦ Sum.inr b) (fun b hb ↦ by
      rw [mem_neighborFinset]
      exact (mem_bipartiteRightNeighbors.mp hb) a (Finset.mem_singleton_self a))
    (fun _ _ _ _ h ↦ Sum.inr.inj h) (fun x hx ↦ ?_)
  rw [mem_neighborFinset] at hx; rcases x with a' | b
  · exact False.elim (by simpa using hG hx)
  · exact ⟨b, mem_bipartiteRightNeighbors.mpr fun a' ha' ↦ by
      rwa [Finset.mem_singleton.mp ha'], rfl⟩

/-- Common left neighborhood `N_G(Y) ⊆ A` of `Y : Finset B` in `G : SimpleGraph (A ⊕ B)`. -/
def bipartiteLeftNeighbors [Fintype A] (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (Y : Finset B) : Finset A :=
  Finset.univ.filter fun a ↦ ∀ b ∈ Y, G.Adj (Sum.inl a) (Sum.inr b)

theorem bipartiteLeftNeighbors_def [Fintype A] (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (Y : Finset B) : bipartiteLeftNeighbors G Y =
      Finset.univ.filter fun a ↦ ∀ b ∈ Y, G.Adj (Sum.inl a) (Sum.inr b) := rfl

@[simp, grind =]
theorem mem_bipartiteLeftNeighbors [Fintype A] {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj]
    {Y : Finset B} {a : A} :
    a ∈ bipartiteLeftNeighbors G Y ↔ ∀ b ∈ Y, G.Adj (Sum.inl a) (Sum.inr b) := by
  simp [bipartiteLeftNeighbors]

@[simp, grind =]
theorem bipartiteLeftNeighbors_empty [Fintype A] (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] :
    bipartiteLeftNeighbors G ∅ = Finset.univ := by ext a; simp

theorem bipartiteLeftNeighbors_singleton [Fintype A] (G : SimpleGraph (A ⊕ B))
    [DecidableRel G.Adj] (b : B) :
    bipartiteLeftNeighbors G {b} = Finset.univ.filter fun a ↦ G.Adj (Sum.inl a) (Sum.inr b) := by
  ext a; simp

theorem bipartiteLeftNeighbors_union [Fintype A] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] (Y₁ Y₂ : Finset B) :
    bipartiteLeftNeighbors G (Y₁ ∪ Y₂) =
      bipartiteLeftNeighbors G Y₁ ∩ bipartiteLeftNeighbors G Y₂ := by
  ext a; simp [or_imp, forall_and]

/-- Common left neighborhoods reverse inclusion. -/
theorem bipartiteLeftNeighbors_anti [Fintype A] (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] :
    Antitone (bipartiteLeftNeighbors G) := fun _ _ h _ ha ↦
  mem_bipartiteLeftNeighbors.mpr fun b hb ↦ mem_bipartiteLeftNeighbors.mp ha b (h hb)

/-- In `G ≤ completeBipartiteGraph A B`, `#(bipartiteLeftNeighbors G {b})` equals
`G.degree (Sum.inr b)`. -/
theorem card_bipartiteLeftNeighbors_singleton_eq_degree [Fintype A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph A B) (b : B) :
    #(bipartiteLeftNeighbors G {b}) = G.degree (Sum.inr b) := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun a _ ↦ Sum.inl a) (fun a ha ↦ by
      rw [mem_neighborFinset]
      exact ((mem_bipartiteLeftNeighbors.mp ha) b (Finset.mem_singleton_self b)).symm)
    (fun _ _ _ _ h ↦ Sum.inl.inj h) (fun x hx ↦ ?_)
  rw [mem_neighborFinset] at hx; rcases x with a | b'
  · exact ⟨a, mem_bipartiteLeftNeighbors.mpr fun b' hb' ↦ by
      rw [Finset.mem_singleton.mp hb']; exact hx.symm, rfl⟩
  · exact False.elim (by simpa using hG hx)

/-- Bipartite star-counting identity: summing `#(bipartiteLeftNeighbors G S)` over `s`-subsets `S`
of `B` equals `∑ a : A, (G.degree (Sum.inl a)).choose s`. -/
theorem sum_card_bipartiteLeftNeighbors_powersetCard [Fintype A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph A B) (s : ℕ) :
    ∑ S ∈ (Finset.univ : Finset B).powersetCard s, #(bipartiteLeftNeighbors G S) =
      ∑ a : A, (G.degree (Sum.inl a)).choose s := by
  simp_rw [bipartiteLeftNeighbors_def, Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.card_filter]
  have hfilter : ((Finset.univ : Finset B).powersetCard s).filter
      (fun S ↦ ∀ b ∈ S, G.Adj (Sum.inl a) (Sum.inr b)) =
      (bipartiteRightNeighbors G {a}).powersetCard s := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_univ,
      implies_true, true_and, mem_bipartiteRightNeighbors, Finset.mem_singleton, forall_eq]
    exact and_comm
  rw [hfilter, Finset.card_powersetCard, card_bipartiteRightNeighbors_singleton_eq_degree hG a]

end BipartiteNeighborhoods

section BipartiteSubgraphAndCopies

variable {A B V₁ V₂ W₁ W₂ : Type*}

/-- The crossing bipartite subgraph `G[A', B']` on `A' ⊕ B'`. -/
def bipartiteSubgraph (G : SimpleGraph (A ⊕ B)) (A' : Finset A) (B' : Finset B) :
    SimpleGraph (A' ⊕ B') where
  Adj x y := match x, y with
    | .inl a, .inr b | .inr b, .inl a => G.Adj (.inl a.1) (.inr b.1)
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm x y := by cases x <;> cases y <;> simp
  loopless.irrefl x := by cases x <;> simp

theorem bipartiteSubgraph_def (G : SimpleGraph (A ⊕ B)) (A' : Finset A) (B' : Finset B)
    (x y : A' ⊕ B') : (bipartiteSubgraph G A' B').Adj x y = match x, y with
      | .inl a, .inr b | .inr b, .inl a => G.Adj (.inl a.1) (.inr b.1)
      | .inl _, .inl _ | .inr _, .inr _ => False := rfl

/-- Decidable adjacency on `bipartiteSubgraph G A' B'` inherited from `G`. -/
instance instDecidableRelBipartiteSubgraphAdj (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (A' : Finset A) (B' : Finset B) :
    DecidableRel (bipartiteSubgraph G A' B').Adj := fun x y ↦ match x, y with
  | .inl a, .inr b | .inr b, .inl a => inferInstanceAs (Decidable (G.Adj (.inl a.1) (.inr b.1)))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse not_false

@[simp, grind =]
theorem bipartiteSubgraph_adj_inl_inr (G : SimpleGraph (A ⊕ B)) (A' : Finset A) (B' : Finset B)
    (a : A') (b : B') :
    (bipartiteSubgraph G A' B').Adj (Sum.inl a) (Sum.inr b) ↔ G.Adj (Sum.inl a.1) (Sum.inr b.1) :=
  Iff.rfl

@[simp, grind =]
theorem bipartiteSubgraph_adj_inr_inl (G : SimpleGraph (A ⊕ B)) (A' : Finset A) (B' : Finset B)
    (b : B') (a : A') :
    (bipartiteSubgraph G A' B').Adj (Sum.inr b) (Sum.inl a) ↔ G.Adj (Sum.inl a.1) (Sum.inr b.1) :=
  Iff.rfl

@[simp]
theorem bipartiteSubgraph_adj_inl_inl (G : SimpleGraph (A ⊕ B)) (A' : Finset A) (B' : Finset B)
    (a₁ a₂ : A') : ¬ (bipartiteSubgraph G A' B').Adj (Sum.inl a₁) (Sum.inl a₂) := not_false

@[simp]
theorem bipartiteSubgraph_adj_inr_inr (G : SimpleGraph (A ⊕ B)) (A' : Finset A) (B' : Finset B)
    (b₁ b₂ : B') : ¬ (bipartiteSubgraph G A' B').Adj (Sum.inr b₁) (Sum.inr b₂) := not_false

/-- Every `bipartiteSubgraph G A' B'` is a subgraph of `completeBipartiteGraph A' B'`. -/
theorem bipartiteSubgraph_le_completeBipartiteGraph (G : SimpleGraph (A ⊕ B))
    (A' : Finset A) (B' : Finset B) :
    bipartiteSubgraph G A' B' ≤ completeBipartiteGraph A' B' := by
  intro x y h; cases x <;> cases y <;> simp_all

/-- Edge cardinality of `bipartiteSubgraph G A' B'`. -/
theorem card_edgeFinset_bipartiteSubgraph (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (A' : Finset A) (B' : Finset B) :
    #(bipartiteSubgraph G A' B').edgeFinset =
      #((A' ×ˢ B').filter fun p ↦ G.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
  symm
  refine Finset.card_bij
    (fun p hp ↦ s(Sum.inl ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
      Sum.inr ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩))
    (fun p hp ↦ mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2)
    (fun _ _ _ _ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (congrArg Subtype.val (Sum.inl.inj h1))
          (congrArg Subtype.val (Sum.inr.inj h2))
      · exact False.elim (Sum.inl_ne_inr h1))
    (fun e he ↦ ?_)
  rcases e with ⟨x, y⟩; rw [mem_edgeFinset, mem_edgeSet] at he
  rcases x with a | b <;> rcases y with a' | b'
  · exact False.elim he
  · exact ⟨(a.1, b'.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a.2, b'.2⟩, he⟩, rfl⟩
  · exact ⟨(a'.1, b.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a'.2, b.2⟩, he⟩,
      Sym2.eq_swap⟩
  · exact False.elim he

/-- When `G ≤ completeBipartiteGraph A B`, `Sum.map Subtype.val Subtype.val` embeds
`bipartiteSubgraph G A' B'` as an induced subgraph of `G`. -/
def bipartiteSubgraphEmbedding {G : SimpleGraph (A ⊕ B)} {A' : Finset A} {B' : Finset B}
    (hG : G ≤ completeBipartiteGraph A B) : bipartiteSubgraph G A' B' ↪g G where
  toFun := Sum.map Subtype.val Subtype.val
  inj' := Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  map_rel_iff' := by
    intro x y; rcases x with a | b <;> rcases y with a' | b'
    · exact ⟨fun hadj ↦ False.elim (by simpa using hG hadj), False.elim⟩
    · exact Iff.rfl
    · exact G.adj_comm _ _
    · exact ⟨fun hadj ↦ False.elim (by simpa using hG hadj), False.elim⟩

@[simp, grind =]
theorem bipartiteSubgraphEmbedding_apply {G : SimpleGraph (A ⊕ B)} {A' : Finset A} {B' : Finset B}
    (hG : G ≤ completeBipartiteGraph A B) (x : A' ⊕ B') :
    bipartiteSubgraphEmbedding hG x = Sum.map Subtype.val Subtype.val x := rfl

/-- `HasBipartiteCopy G H` means there exist side-respecting embeddings `f₁ : V₁ ↪ A` and
`f₂ : V₂ ↪ B` preserving all cross-edges of `H`. -/
def HasBipartiteCopy (G : SimpleGraph (A ⊕ B)) (H : SimpleGraph (V₁ ⊕ V₂)) : Prop :=
  ∃ (f₁ : V₁ ↪ A) (f₂ : V₂ ↪ B),
    ∀ v u, H.Adj (Sum.inl v) (Sum.inr u) → G.Adj (Sum.inl (f₁ v)) (Sum.inr (f₂ u))

theorem hasBipartiteCopy_def (G : SimpleGraph (A ⊕ B)) (H : SimpleGraph (V₁ ⊕ V₂)) :
    HasBipartiteCopy G H = ∃ (f₁ : V₁ ↪ A) (f₂ : V₂ ↪ B),
      ∀ v u, H.Adj (Sum.inl v) (Sum.inr u) → G.Adj (Sum.inl (f₁ v)) (Sum.inr (f₂ u)) := rfl

@[simp, grind =]
theorem hasBipartiteCopy_iff {G : SimpleGraph (A ⊕ B)} {H : SimpleGraph (V₁ ⊕ V₂)} :
    HasBipartiteCopy G H ↔ ∃ (f₁ : V₁ ↪ A) (f₂ : V₂ ↪ B),
      ∀ v u, H.Adj (Sum.inl v) (Sum.inr u) → G.Adj (Sum.inl (f₁ v)) (Sum.inr (f₂ u)) := Iff.rfl

/-- A side-respecting copy of `H ≤ completeBipartiteGraph V₁ V₂` in `G` witnesses `H ⊑ G`. -/
theorem HasBipartiteCopy.isContained {G : SimpleGraph (A ⊕ B)} {H : SimpleGraph (V₁ ⊕ V₂)}
    (h : HasBipartiteCopy G H) (hH : H ≤ completeBipartiteGraph V₁ V₂) : H ⊑ G := by
  obtain ⟨f₁, f₂, hadj⟩ := h
  refine isContained_iff_exists_le_comap.mpr ⟨f₁.sumMap f₂, fun x y hxy ↦ ?_⟩
  have hbip := hH hxy
  rcases x with v | u <;> rcases y with v' | u'
  · simp at hbip
  · exact hadj v u' hxy
  · exact (hadj v' u hxy.symm).symm
  · simp at hbip

/-- `HasSideRespectingInducedCopy G H` means there exist side-respecting embeddings `f₁ : V₁ ↪ A`
and `f₂ : V₂ ↪ B` preserving and reflecting cross-edges. -/
def HasSideRespectingInducedCopy (G : SimpleGraph (A ⊕ B)) (H : SimpleGraph (V₁ ⊕ V₂)) : Prop :=
  ∃ (f₁ : V₁ ↪ A) (f₂ : V₂ ↪ B),
    ∀ v u, H.Adj (Sum.inl v) (Sum.inr u) ↔ G.Adj (Sum.inl (f₁ v)) (Sum.inr (f₂ u))

theorem hasSideRespectingInducedCopy_def (G : SimpleGraph (A ⊕ B)) (H : SimpleGraph (V₁ ⊕ V₂)) :
    HasSideRespectingInducedCopy G H = ∃ (f₁ : V₁ ↪ A) (f₂ : V₂ ↪ B),
      ∀ v u, H.Adj (Sum.inl v) (Sum.inr u) ↔ G.Adj (Sum.inl (f₁ v)) (Sum.inr (f₂ u)) := rfl

@[simp, grind =]
theorem hasSideRespectingInducedCopy_iff {G : SimpleGraph (A ⊕ B)} {H : SimpleGraph (V₁ ⊕ V₂)} :
    HasSideRespectingInducedCopy G H ↔ ∃ (f₁ : V₁ ↪ A) (f₂ : V₂ ↪ B),
      ∀ v u, H.Adj (Sum.inl v) (Sum.inr u) ↔ G.Adj (Sum.inl (f₁ v)) (Sum.inr (f₂ u)) := Iff.rfl

/-- Reflexivity of `HasSideRespectingInducedCopy`. -/
@[refl]
theorem HasSideRespectingInducedCopy.refl (G : SimpleGraph (A ⊕ B)) :
    HasSideRespectingInducedCopy G G :=
  ⟨Function.Embedding.refl A, Function.Embedding.refl B, fun _ _ ↦ Iff.rfl⟩

/-- Transitivity of `HasSideRespectingInducedCopy`. -/
theorem HasSideRespectingInducedCopy.trans {G : SimpleGraph (A ⊕ B)} {H : SimpleGraph (V₁ ⊕ V₂)}
    {K : SimpleGraph (W₁ ⊕ W₂)}
    (hGH : HasSideRespectingInducedCopy G H) (hHK : HasSideRespectingInducedCopy H K) :
    HasSideRespectingInducedCopy G K :=
  let ⟨f₁, f₂, hf⟩ := hGH
  let ⟨g₁, g₂, hg⟩ := hHK
  ⟨g₁.trans f₁, g₂.trans f₂, fun w u ↦ (hg w u).trans (hf (g₁ w) (g₂ u))⟩

/-- Every side-respecting induced copy is a side-respecting copy. -/
theorem HasSideRespectingInducedCopy.hasBipartiteCopy {G : SimpleGraph (A ⊕ B)}
    {H : SimpleGraph (V₁ ⊕ V₂)} (h : HasSideRespectingInducedCopy G H) : HasBipartiteCopy G H :=
  let ⟨f₁, f₂, hf⟩ := h; ⟨f₁, f₂, fun v u ↦ (hf v u).mp⟩

/-- `HasInducedCopyWithBodyInLeft G H` means `G` contains an induced copy `f : H ↪g G` mapping the
left part `V₁` ("body") of `H` into `Set.range Sum.inl`. -/
def HasInducedCopyWithBodyInLeft (G : SimpleGraph (A ⊕ B)) (H : SimpleGraph (V₁ ⊕ V₂)) : Prop :=
  ∃ f : H ↪g G, ∀ v : V₁, f (Sum.inl v) ∈ Set.range Sum.inl

theorem hasInducedCopyWithBodyInLeft_def (G : SimpleGraph (A ⊕ B)) (H : SimpleGraph (V₁ ⊕ V₂)) :
    HasInducedCopyWithBodyInLeft G H = ∃ f : H ↪g G, ∀ v : V₁, f (Sum.inl v) ∈ Set.range Sum.inl :=
  rfl

@[simp, grind =]
theorem hasInducedCopyWithBodyInLeft_iff {G : SimpleGraph (A ⊕ B)} {H : SimpleGraph (V₁ ⊕ V₂)} :
    HasInducedCopyWithBodyInLeft G H ↔ ∃ f : H ↪g G, ∀ v : V₁, f (Sum.inl v) ∈ Set.range Sum.inl :=
  Iff.rfl

/-- Reflexivity of `HasInducedCopyWithBodyInLeft`. -/
@[refl]
theorem HasInducedCopyWithBodyInLeft.refl (G : SimpleGraph (A ⊕ B)) :
    HasInducedCopyWithBodyInLeft G G := ⟨Embedding.refl, fun v ↦ ⟨v, rfl⟩⟩

/-- Transitivity of `HasInducedCopyWithBodyInLeft`. -/
theorem HasInducedCopyWithBodyInLeft.trans {G : SimpleGraph (A ⊕ B)} {H : SimpleGraph (V₁ ⊕ V₂)}
    {K : SimpleGraph (W₁ ⊕ W₂)}
    (hGH : HasInducedCopyWithBodyInLeft G H) (hHK : HasInducedCopyWithBodyInLeft H K) :
    HasInducedCopyWithBodyInLeft G K := by
  obtain ⟨g, hg⟩ := hGH; obtain ⟨f, hf⟩ := hHK
  refine ⟨g.comp f, fun w ↦ ?_⟩
  obtain ⟨v, hv⟩ := hf w
  change g (f (Sum.inl w)) ∈ Set.range Sum.inl
  rw [← hv]; exact hg v

/-- An induced copy of `H` in `G` with body in the left part witnesses `H ⊴ G`. -/
theorem HasInducedCopyWithBodyInLeft.isIndContained {G : SimpleGraph (A ⊕ B)}
    {H : SimpleGraph (V₁ ⊕ V₂)} (h : HasInducedCopyWithBodyInLeft G H) : H ⊴ G :=
  let ⟨f, _⟩ := h; ⟨f⟩

/-- Between `G ≤ completeBipartiteGraph A B` and `H ≤ completeBipartiteGraph V₁ V₂`, a
side-respecting induced copy yields an induced copy with body in the left part. -/
theorem HasSideRespectingInducedCopy.hasInducedCopyWithBodyInLeft
    {G : SimpleGraph (A ⊕ B)} {H : SimpleGraph (V₁ ⊕ V₂)} (h : HasSideRespectingInducedCopy G H)
    (hG : G ≤ completeBipartiteGraph A B) (hH : H ≤ completeBipartiteGraph V₁ V₂) :
    HasInducedCopyWithBodyInLeft G H := by
  obtain ⟨f₁, f₂, hadj⟩ := h
  refine ⟨{
    toFun := Sum.map f₁ f₂
    inj' := Sum.map_injective.mpr ⟨f₁.injective, f₂.injective⟩
    map_rel_iff' := fun {x y} ↦ by
      rcases x with v | u <;> rcases y with v' | u'
      · exact ⟨fun hg ↦ False.elim (by simpa using hG hg),
               fun hh ↦ False.elim (by simpa using hH hh)⟩
      · exact (hadj v u').symm
      · change G.Adj (Sum.inr (f₂ u)) (Sum.inl (f₁ v')) ↔ H.Adj (Sum.inr u) (Sum.inl v')
        rw [G.adj_comm, H.adj_comm]; exact (hadj v' u).symm
      · exact ⟨fun hg ↦ False.elim (by simpa using hG hg),
               fun hh ↦ False.elim (by simpa using hH hh)⟩ }, fun v ↦ ⟨f₁ v, rfl⟩⟩

/-- Lifting `HasInducedCopyWithBodyInLeft` from `bipartiteSubgraph G A' B'` to `G` along
`bipartiteSubgraphEmbedding`. -/
theorem HasInducedCopyWithBodyInLeft.of_bipartiteSubgraph
    {G : SimpleGraph (A ⊕ B)} {A' : Finset A} {B' : Finset B} {H : SimpleGraph (V₁ ⊕ V₂)}
    (hG : G ≤ completeBipartiteGraph A B)
    (h : HasInducedCopyWithBodyInLeft (bipartiteSubgraph G A' B') H) :
    HasInducedCopyWithBodyInLeft G H := by
  obtain ⟨f, hf⟩ := h
  refine ⟨(bipartiteSubgraphEmbedding hG).comp f, fun v ↦ ?_⟩
  obtain ⟨a', ha'⟩ := hf v
  change bipartiteSubgraphEmbedding hG (f (Sum.inl v)) ∈ Set.range Sum.inl
  rw [← ha', bipartiteSubgraphEmbedding_apply, Sum.map_inl]; exact ⟨a'.1, rfl⟩

/-- When `G ≤ completeBipartiteGraph A B`, `H ≤ completeBipartiteGraph V₁ V₂`, and every vertex in
`V₂` has a neighbor in `V₁`, `HasInducedCopyWithBodyInLeft G H` is equivalent to
`HasSideRespectingInducedCopy G H`. -/
theorem hasInducedCopyWithBodyInLeft_iff_hasSideRespectingInducedCopy
    {G : SimpleGraph (A ⊕ B)} {H : SimpleGraph (V₁ ⊕ V₂)}
    (hG : G ≤ completeBipartiteGraph A B) (hH : H ≤ completeBipartiteGraph V₁ V₂)
    (hV₂ : ∀ u : V₂, ∃ v : V₁, H.Adj (Sum.inl v) (Sum.inr u)) :
    HasInducedCopyWithBodyInLeft G H ↔ HasSideRespectingInducedCopy G H := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun h ↦ h.hasInducedCopyWithBodyInLeft hG hH⟩
  have h_inr : ∀ u : V₂, f (Sum.inr u) ∈ Set.range Sum.inr := fun u ↦ by
    obtain ⟨v, hv⟩ := hV₂ u; obtain ⟨a, ha⟩ := hf v
    have hbip := hG (ha ▸ f.map_rel_iff.mpr hv)
    rcases hx : f (Sum.inr u) with a' | b
    · rw [hx] at hbip; simp at hbip
    · exact ⟨b, rfl⟩
  let f₁ : V₁ ↪ A := ⟨fun v ↦ (hf v).choose, fun v₁ v₂ heq ↦ by
    have h1 := congrArg (Sum.inl : A → A ⊕ B) heq
    rw [(hf v₁).choose_spec, (hf v₂).choose_spec] at h1
    exact Sum.inl.inj (f.injective h1)⟩
  let f₂ : V₂ ↪ B := ⟨fun u ↦ (h_inr u).choose, fun u₁ u₂ heq ↦ by
    have h1 := congrArg (Sum.inr : B → A ⊕ B) heq
    rw [(h_inr u₁).choose_spec, (h_inr u₂).choose_spec] at h1
    exact Sum.inr.inj (f.injective h1)⟩
  refine ⟨f₁, f₂, fun v u ↦ ?_⟩
  have hv_eq : (Sum.inl (f₁ v) : A ⊕ B) = f (Sum.inl v) := (hf v).choose_spec
  have hu_eq : (Sum.inr (f₂ u) : A ⊕ B) = f (Sum.inr u) := (h_inr u).choose_spec
  rw [hv_eq, hu_eq, f.map_rel_iff]

end BipartiteSubgraphAndCopies

/-! ### 2. Hedgehog `H(k, d, j)` and augmented hedgehog `W(k, d, r)` -/

section Hedgehogs

private lemma ne_bot_of_card_edgeFinset_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : 0 < #G.edgeFinset) : G ≠ ⊥ := by
  intro hbot
  obtain ⟨⟨u, w⟩, he⟩ := Finset.card_pos.mp h
  have hadj : G.Adj u w := mem_edgeFinset.mp he
  rw [hbot] at hadj
  exact (bot_adj u w).mp hadj

private lemma card_subtype_finset_card_eq (k d : ℕ) :
    Fintype.card {E : Finset (Fin k) // #E = d} = k.choose d := by
  rw [Fintype.card_subtype]
  have hfilter : (Finset.univ.filter fun E : Finset (Fin k) ↦ #E = d) =
      (Finset.univ : Finset (Fin k)).powersetCard d := by ext E; simp [Finset.mem_powersetCard]
  rw [hfilter, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_subtype_finset_mem_eq {k d : ℕ} (hd1 : 1 ≤ d) (v : Fin k) :
    #(Finset.univ.filter fun E : {E : Finset (Fin k) // #E = d} ↦ v ∈ E.1) =
      (k - 1).choose (d - 1) := by
  refine Finset.card_bij (fun E _ ↦ E.1.erase v)
    (fun E hE ↦ Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v (Finset.subset_univ E.1),
      by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hE).2, E.2]⟩)
    (fun E₁ hE₁ E₂ hE₂ heq ↦ Subtype.ext <| by
      rw [← Finset.insert_erase (Finset.mem_filter.mp hE₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hE₂).2, heq])
    (fun F hF ↦ ?_) |>.trans ?_
  · rw [Finset.mem_powersetCard] at hF
    have hvF : v ∉ F := fun h ↦ (Finset.mem_erase.mp (hF.1 h)).1 rfl
    refine ⟨⟨insert v F, by rw [Finset.card_insert_of_notMem hvF, hF.2, Nat.sub_add_cancel hd1]⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self v F⟩,
      Finset.erase_insert hvF⟩
  · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]

/-- The `(k, d, j)`-hedgehog `H(k, d, j)` on `Fin k ⊕ ({E : Finset (Fin k) // #E = d} × Fin j)`. -/
def hedgehogGraph (k d j : ℕ) :
    SimpleGraph (Fin k ⊕ ({E : Finset (Fin k) // #E = d} × Fin j)) where
  Adj x y := match x, y with
    | .inl v, .inr p | .inr p, .inl v => v ∈ p.1.1
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm x y := by cases x <;> cases y <;> simp
  loopless.irrefl x := by cases x <;> simp

theorem hedgehogGraph_def (k d j : ℕ)
    (x y : Fin k ⊕ ({E : Finset (Fin k) // #E = d} × Fin j)) :
    (hedgehogGraph k d j).Adj x y = match x, y with
      | .inl v, .inr p | .inr p, .inl v => v ∈ p.1.1
      | .inl _, .inl _ | .inr _, .inr _ => False := rfl

/-- Decidable adjacency for `hedgehogGraph k d j`. -/
instance instDecidableRelHedgehogGraphAdj (k d j : ℕ) :
    DecidableRel (hedgehogGraph k d j).Adj := fun x y ↦ match x, y with
  | .inl v, .inr p | .inr p, .inl v => inferInstanceAs (Decidable (v ∈ p.1.1))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse not_false

@[simp, grind =]
theorem hedgehogGraph_adj_inl_inr (k d j : ℕ) (v : Fin k)
    (p : {E : Finset (Fin k) // #E = d} × Fin j) :
    (hedgehogGraph k d j).Adj (Sum.inl v) (Sum.inr p) ↔ v ∈ p.1.1 := Iff.rfl

@[simp, grind =]
theorem hedgehogGraph_adj_inr_inl (k d j : ℕ)
    (p : {E : Finset (Fin k) // #E = d} × Fin j) (v : Fin k) :
    (hedgehogGraph k d j).Adj (Sum.inr p) (Sum.inl v) ↔ v ∈ p.1.1 := Iff.rfl

@[simp]
theorem hedgehogGraph_adj_inl_inl (k d j : ℕ) (v₁ v₂ : Fin k) :
    ¬ (hedgehogGraph k d j).Adj (Sum.inl v₁) (Sum.inl v₂) := not_false

@[simp]
theorem hedgehogGraph_adj_inr_inr (k d j : ℕ) (p₁ p₂ : {E : Finset (Fin k) // #E = d} × Fin j) :
    ¬ (hedgehogGraph k d j).Adj (Sum.inr p₁) (Sum.inr p₂) := not_false

/-- Every `H(k, d, j)` is a subgraph of the complete bipartite graph on its parts. -/
theorem hedgehogGraph_le_completeBipartiteGraph (k d j : ℕ) :
    hedgehogGraph k d j ≤
      completeBipartiteGraph (Fin k) ({E : Finset (Fin k) // #E = d} × Fin j) := by
  intro x y h; cases x <;> cases y <;> simp_all

/-- Total number of vertices of `H(k, d, j)`: `k + k.choose d * j`. -/
theorem card_verts_hedgehogGraph (k d j : ℕ) :
    Fintype.card (Fin k ⊕ ({E : Finset (Fin k) // #E = d} × Fin j)) = k + k.choose d * j := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    card_subtype_finset_card_eq]

/-- Total number of edges of `H(k, d, j)` when `d ≤ k`: `j * d * k.choose d`. -/
theorem card_edgeFinset_hedgehogGraph {k d j : ℕ} (hd : d ≤ k) :
    #(hedgehogGraph k d j).edgeFinset = j * d * k.choose d := by
  rw [← sum_degree_inl_eq_card_edgeFinset (hedgehogGraph_le_completeBipartiteGraph k d j)]
  by_cases hd0 : d = 0
  · subst hd0
    have hdeg : ∀ v : Fin k, (hedgehogGraph k 0 j).degree (Sum.inl v) = 0 := fun v ↦ by
      rw [← card_bipartiteRightNeighbors_singleton_eq_degree
        (hedgehogGraph_le_completeBipartiteGraph k 0 j), Finset.card_eq_zero]
      ext ⟨⟨E, hE⟩, _⟩; rw [Finset.card_eq_zero] at hE; simp [hE]
    simp [hdeg]
  · have hd1 : 1 ≤ d := by omega
    have hk1 : 1 ≤ k := le_trans hd1 hd
    have hdeg : ∀ v : Fin k,
        (hedgehogGraph k d j).degree (Sum.inl v) = (k - 1).choose (d - 1) * j := fun v ↦ by
      rw [← card_bipartiteRightNeighbors_singleton_eq_degree
        (hedgehogGraph_le_completeBipartiteGraph k d j), bipartiteRightNeighbors_singleton]
      have hprod : (Finset.univ.filter fun p : {E : Finset (Fin k) // #E = d} × Fin j ↦
          (hedgehogGraph k d j).Adj (Sum.inl v) (Sum.inr p)) =
          (Finset.univ.filter fun E : {E : Finset (Fin k) // #E = d} ↦ v ∈ E.1) ×ˢ
            (Finset.univ : Finset (Fin j)) := by ext ⟨E, i⟩; simp
      rw [hprod, Finset.card_product, card_subtype_finset_mem_eq hd1 v,
        Finset.card_univ, Fintype.card_fin]
    simp_rw [hdeg]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hbinom : k * (k - 1).choose (d - 1) = k.choose d * d := by
      have h := Nat.add_one_mul_choose_eq (k - 1) (d - 1)
      rwa [Nat.sub_add_cancel hk1, Nat.sub_add_cancel hd1] at h
    calc k * ((k - 1).choose (d - 1) * j) = j * (k * (k - 1).choose (d - 1)) := by ring
      _ = j * (k.choose d * d) := by rw [hbinom]
      _ = j * d * k.choose d := by ring

/-- When `1 ≤ d ≤ k` and `1 ≤ j`, `hedgehogGraph k d j ≠ ⊥`. -/
theorem hedgehogGraph_ne_bot {k d j : ℕ} (hd1 : 1 ≤ d) (hdk : d ≤ k) (hj : 1 ≤ j) :
    hedgehogGraph k d j ≠ ⊥ := by
  refine ne_bot_of_card_edgeFinset_pos ?_
  rw [card_edgeFinset_hedgehogGraph hdk]
  exact Nat.mul_pos (Nat.mul_pos hj hd1) (Nat.choose_pos hdk)

/-- When `1 ≤ d`, every right vertex of `H(k, d, j)` is adjacent to some left vertex. -/
theorem exists_adj_inl_hedgehogGraph {k d j : ℕ} (hd1 : 1 ≤ d)
    (p : {E : Finset (Fin k) // #E = d} × Fin j) :
    ∃ v : Fin k, (hedgehogGraph k d j).Adj (Sum.inl v) (Sum.inr p) :=
  let ⟨v, hv⟩ := Finset.card_pos.mp (by rw [p.1.2]; omega : 0 < #p.1.1)
  ⟨v, hv⟩

/-- The augmented hedgehog `W(k, d, r)`: the union of `H(k, d, d - r - 1)` on body `Fin k` and a
complete bipartite graph between `Fin k` and `Fin r`. -/
def augmentedHedgehogGraph (k d r : ℕ) :
    SimpleGraph (Fin k ⊕ (({E : Finset (Fin k) // #E = d} × Fin (d - r - 1)) ⊕ Fin r)) where
  Adj x y := match x, y with
    | .inl v, .inr u | .inr u, .inl v =>
      match u with
      | .inl p => v ∈ p.1.1
      | .inr _ => True
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm x y := by rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> simp
  loopless.irrefl x := by rcases x with _ | (_ | _) <;> simp

theorem augmentedHedgehogGraph_def (k d r : ℕ)
    (x y : Fin k ⊕ (({E : Finset (Fin k) // #E = d} × Fin (d - r - 1)) ⊕ Fin r)) :
    (augmentedHedgehogGraph k d r).Adj x y = match x, y with
      | .inl v, .inr u | .inr u, .inl v =>
        match u with
        | .inl p => v ∈ p.1.1
        | .inr _ => True
      | .inl _, .inl _ | .inr _, .inr _ => False := rfl

/-- Decidable adjacency for `augmentedHedgehogGraph k d r`. -/
instance instDecidableRelAugmentedHedgehogGraphAdj (k d r : ℕ) :
    DecidableRel (augmentedHedgehogGraph k d r).Adj := fun x y ↦ match x, y with
  | .inl v, .inr u | .inr u, .inl v =>
    match u with
    | .inl p => inferInstanceAs (Decidable (v ∈ p.1.1))
    | .inr _ => isTrue trivial
  | .inl _, .inl _ | .inr _, .inr _ => isFalse not_false

@[simp, grind =]
theorem augmentedHedgehogGraph_adj_inl_inr_inl (k d r : ℕ) (v : Fin k)
    (p : {E : Finset (Fin k) // #E = d} × Fin (d - r - 1)) :
    (augmentedHedgehogGraph k d r).Adj (Sum.inl v) (Sum.inr (Sum.inl p)) ↔ v ∈ p.1.1 := Iff.rfl

@[simp]
theorem augmentedHedgehogGraph_adj_inl_inr_inr (k d r : ℕ) (v : Fin k) (y : Fin r) :
    (augmentedHedgehogGraph k d r).Adj (Sum.inl v) (Sum.inr (Sum.inr y)) := trivial

@[simp, grind =]
theorem augmentedHedgehogGraph_adj_inr_inl_inl (k d r : ℕ)
    (p : {E : Finset (Fin k) // #E = d} × Fin (d - r - 1)) (v : Fin k) :
    (augmentedHedgehogGraph k d r).Adj (Sum.inr (Sum.inl p)) (Sum.inl v) ↔ v ∈ p.1.1 := Iff.rfl

@[simp]
theorem augmentedHedgehogGraph_adj_inr_inr_inl (k d r : ℕ) (y : Fin r) (v : Fin k) :
    (augmentedHedgehogGraph k d r).Adj (Sum.inr (Sum.inr y)) (Sum.inl v) := trivial

@[simp]
theorem augmentedHedgehogGraph_adj_inl_inl (k d r : ℕ) (v₁ v₂ : Fin k) :
    ¬ (augmentedHedgehogGraph k d r).Adj (Sum.inl v₁) (Sum.inl v₂) := not_false

@[simp]
theorem augmentedHedgehogGraph_adj_inr_inr (k d r : ℕ)
    (u₁ u₂ : ({E : Finset (Fin k) // #E = d} × Fin (d - r - 1)) ⊕ Fin r) :
    ¬ (augmentedHedgehogGraph k d r).Adj (Sum.inr u₁) (Sum.inr u₂) := not_false

/-- Every `W(k, d, r)` is a subgraph of the complete bipartite graph on its parts. -/
theorem augmentedHedgehogGraph_le_completeBipartiteGraph (k d r : ℕ) :
    augmentedHedgehogGraph k d r ≤
      completeBipartiteGraph (Fin k)
        (({E : Finset (Fin k) // #E = d} × Fin (d - r - 1)) ⊕ Fin r) := by
  intro x y h; rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> simp_all

/-- `W(k, d, r)` contains `H(k, d, d - r - 1)` as a side-respecting induced subgraph. -/
theorem hasSideRespectingInducedCopy_hedgehogGraph_augmentedHedgehogGraph (k d r : ℕ) :
    HasSideRespectingInducedCopy (augmentedHedgehogGraph k d r)
      (hedgehogGraph k d (d - r - 1)) :=
  ⟨Function.Embedding.refl (Fin k), Function.Embedding.inl, fun _ _ ↦ Iff.rfl⟩

/-- Canonical graph isomorphism `W(k, d, 0) ≃g H(k, d, d - 1)`. -/
def augmentedHedgehogGraphZeroIso (k d : ℕ) :
    augmentedHedgehogGraph k d 0 ≃g hedgehogGraph k d (d - 1) where
  toEquiv := Equiv.sumCongr (Equiv.refl (Fin k))
    (Equiv.sumEmpty ({E : Finset (Fin k) // #E = d} × Fin (d - 1)) (Fin 0))
  map_rel_iff' := fun {x y} ↦ by
    rcases x with v | (p | y0)
    · rcases y with v' | (p' | y0') <;> [rfl; rfl; exact Fin.elim0 y0']
    · rcases y with v' | (p' | y0') <;> [rfl; rfl; exact Fin.elim0 y0']
    · exact Fin.elim0 y0

@[grind =]
theorem augmentedHedgehogGraphZeroIso_apply_inl (k d : ℕ) (v : Fin k) :
    augmentedHedgehogGraphZeroIso k d (Sum.inl v) = Sum.inl v := rfl

@[grind =]
theorem augmentedHedgehogGraphZeroIso_apply_inr_inl (k d : ℕ)
    (p : {E : Finset (Fin k) // #E = d} × Fin (d - 1)) :
    augmentedHedgehogGraphZeroIso k d (Sum.inr (Sum.inl p)) = Sum.inr p := rfl

@[grind =]
theorem augmentedHedgehogGraphZeroIso_symm_apply_inl (k d : ℕ) (v : Fin k) :
    (augmentedHedgehogGraphZeroIso k d).symm (Sum.inl v) = Sum.inl v := rfl

@[grind =]
theorem augmentedHedgehogGraphZeroIso_symm_apply_inr (k d : ℕ)
    (p : {E : Finset (Fin k) // #E = d} × Fin (d - 1)) :
    (augmentedHedgehogGraphZeroIso k d).symm (Sum.inr p) = Sum.inr (Sum.inl p) := rfl

/-- Total number of vertices of `W(k, d, r)`: `k + (k.choose d * (d - r - 1) + r)`. -/
theorem card_verts_augmentedHedgehogGraph (k d r : ℕ) :
    Fintype.card (Fin k ⊕ (({E : Finset (Fin k) // #E = d} × Fin (d - r - 1)) ⊕ Fin r)) =
      k + (k.choose d * (d - r - 1) + r) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, card_subtype_finset_card_eq]

/-- Total number of edges of `W(k, d, r)` when `r + 2 ≤ d` and `d ≤ k`. -/
theorem card_edgeFinset_augmentedHedgehogGraph {k d r : ℕ} (hrd : r + 2 ≤ d) (hdk : d ≤ k) :
    #(augmentedHedgehogGraph k d r).edgeFinset = r * k + (d - r - 1) * d * k.choose d := by
  have hd1 : 1 ≤ d := by omega
  have hk1 : 1 ≤ k := by omega
  rw [← sum_degree_inl_eq_card_edgeFinset
    (augmentedHedgehogGraph_le_completeBipartiteGraph k d r)]
  have hdeg : ∀ v : Fin k, (augmentedHedgehogGraph k d r).degree (Sum.inl v) =
      (k - 1).choose (d - 1) * (d - r - 1) + r := fun v ↦ by
    rw [← card_bipartiteRightNeighbors_singleton_eq_degree
      (augmentedHedgehogGraph_le_completeBipartiteGraph k d r), bipartiteRightNeighbors_singleton]
    let L : Finset ({E : Finset (Fin k) // #E = d} × Fin (d - r - 1)) :=
      (Finset.univ.filter fun E : {E : Finset (Fin k) // #E = d} ↦ v ∈ E.1) ×ˢ Finset.univ
    have hsplit : (Finset.univ.filter fun u :
        ({E : Finset (Fin k) // #E = d} × Fin (d - r - 1)) ⊕ Fin r ↦
        (augmentedHedgehogGraph k d r).Adj (Sum.inl v) (Sum.inr u)) =
        L.disjSum (Finset.univ : Finset (Fin r)) := by ext u; rcases u with ⟨E, i⟩ | y <;> simp [L]
    rw [hsplit, Finset.card_disjSum, Finset.card_product, card_subtype_finset_mem_eq hd1 v,
      Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
  simp_rw [hdeg]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hbinom : k * (k - 1).choose (d - 1) = k.choose d * d := by
    have h := Nat.add_one_mul_choose_eq (k - 1) (d - 1)
    rwa [Nat.sub_add_cancel hk1, Nat.sub_add_cancel hd1] at h
  calc k * ((k - 1).choose (d - 1) * (d - r - 1) + r)
      = r * k + (d - r - 1) * (k * (k - 1).choose (d - 1)) := by ring
    _ = r * k + (d - r - 1) * (k.choose d * d) := by rw [hbinom]
    _ = r * k + (d - r - 1) * d * k.choose d := by ring

/-- When `r + 2 ≤ d` and `d ≤ k`, `W(k, d, r)` has at least `2` edges. -/
theorem two_le_card_edgeFinset_augmentedHedgehogGraph {k d r : ℕ}
    (hrd : r + 2 ≤ d) (hdk : d ≤ k) : 2 ≤ #(augmentedHedgehogGraph k d r).edgeFinset := by
  rw [card_edgeFinset_augmentedHedgehogGraph hrd hdk]
  have hmul : 2 ≤ (d - r - 1) * d * k.choose d :=
    calc 2 = 1 * 2 * 1 := by omega
      _ ≤ (d - r - 1) * d * k.choose d :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.choose_pos hdk)
  omega

/-- When `r + 2 ≤ d` and `d ≤ k`, `augmentedHedgehogGraph k d r ≠ ⊥`. -/
theorem augmentedHedgehogGraph_ne_bot {k d r : ℕ} (hrd : r + 2 ≤ d) (hdk : d ≤ k) :
    augmentedHedgehogGraph k d r ≠ ⊥ :=
  have h2 := two_le_card_edgeFinset_augmentedHedgehogGraph hrd hdk
  ne_bot_of_card_edgeFinset_pos (by omega)

/-- When `1 ≤ d ≤ k`, every right vertex of `W(k, d, r)` is adjacent to some left vertex. -/
theorem exists_adj_inl_augmentedHedgehogGraph {k d r : ℕ} (hd1 : 1 ≤ d) (hdk : d ≤ k)
    (u : ({E : Finset (Fin k) // #E = d} × Fin (d - r - 1)) ⊕ Fin r) :
    ∃ v : Fin k, (augmentedHedgehogGraph k d r).Adj (Sum.inl v) (Sum.inr u) :=
  match u with
  | .inl p => exists_adj_inl_hedgehogGraph hd1 p
  | .inr _ => ⟨⟨0, by omega⟩, trivial⟩

/-- Exact formula for `deletionGamma` on `augmentedHedgehogGraph k d r` when `r + 2 ≤ d ≤ k`. -/
theorem deletionGamma_augmentedHedgehogGraph {k d r : ℕ} (hrd : r + 2 ≤ d) (hdk : d ≤ k) :
    deletionGamma (augmentedHedgehogGraph k d r) =
      (((k + (k.choose d * (d - r - 1) + r) : ℕ) : ℝ) - 2) /
        (((r * k + (d - r - 1) * d * k.choose d : ℕ) : ℝ) - 1) := by
  rw [deletionGamma_def, card_verts_augmentedHedgehogGraph,
    card_edgeFinset_augmentedHedgehogGraph hrd hdk]

end Hedgehogs

/-! ### 3. Powerset incidence graph and bipartite VC-dimension -/

section BipartiteVCDim

/-- The powerset incidence graph on `Fin m ⊕ Finset (Fin m)` for `2^{[m]}` on `[m]`. -/
def powersetIncidenceGraph (m : ℕ) : SimpleGraph (Fin m ⊕ Finset (Fin m)) where
  Adj x y := match x, y with
    | .inl v, .inr S | .inr S, .inl v => v ∈ S
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm x y := by cases x <;> cases y <;> simp
  loopless.irrefl x := by cases x <;> simp

theorem powersetIncidenceGraph_def (m : ℕ) (x y : Fin m ⊕ Finset (Fin m)) :
    (powersetIncidenceGraph m).Adj x y = match x, y with
      | .inl v, .inr S | .inr S, .inl v => v ∈ S
      | .inl _, .inl _ | .inr _, .inr _ => False := rfl

/-- Decidable adjacency for `powersetIncidenceGraph m`. -/
instance instDecidableRelPowersetIncidenceGraphAdj (m : ℕ) :
    DecidableRel (powersetIncidenceGraph m).Adj := fun x y ↦ match x, y with
  | .inl v, .inr S | .inr S, .inl v => inferInstanceAs (Decidable (v ∈ S))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse not_false

@[simp, grind =]
theorem powersetIncidenceGraph_adj_inl_inr (m : ℕ) (v : Fin m) (S : Finset (Fin m)) :
    (powersetIncidenceGraph m).Adj (Sum.inl v) (Sum.inr S) ↔ v ∈ S := Iff.rfl

@[simp, grind =]
theorem powersetIncidenceGraph_adj_inr_inl (m : ℕ) (S : Finset (Fin m)) (v : Fin m) :
    (powersetIncidenceGraph m).Adj (Sum.inr S) (Sum.inl v) ↔ v ∈ S := Iff.rfl

@[simp]
theorem powersetIncidenceGraph_adj_inl_inl (m : ℕ) (v₁ v₂ : Fin m) :
    ¬ (powersetIncidenceGraph m).Adj (Sum.inl v₁) (Sum.inl v₂) := not_false

@[simp]
theorem powersetIncidenceGraph_adj_inr_inr (m : ℕ) (S₁ S₂ : Finset (Fin m)) :
    ¬ (powersetIncidenceGraph m).Adj (Sum.inr S₁) (Sum.inr S₂) := not_false

/-- `powersetIncidenceGraph m` is a subgraph of the complete bipartite graph on its parts. -/
theorem powersetIncidenceGraph_le_completeBipartiteGraph (m : ℕ) :
    powersetIncidenceGraph m ≤ completeBipartiteGraph (Fin m) (Finset (Fin m)) := by
  intro x y h; cases x <;> cases y <;> simp_all

/-- Bipartite VC-dimension of `G : SimpleGraph (A ⊕ B)` with respect to the left part `A`. -/
def bipartiteVCDimLeft {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.image fun b : B ↦ bipartiteLeftNeighbors G {b}).vcDim

theorem bipartiteVCDimLeft_def {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] :
    bipartiteVCDimLeft G = (Finset.univ.image fun b : B ↦ bipartiteLeftNeighbors G {b}).vcDim := rfl

/-- Bipartite VC-dimension of `G : SimpleGraph (A ⊕ B)` with respect to the right part `B`. -/
def bipartiteVCDimRight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.image fun a : A ↦ bipartiteRightNeighbors G {a}).vcDim

theorem bipartiteVCDimRight_def {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] :
    bipartiteVCDimRight G = (Finset.univ.image fun a : A ↦ bipartiteRightNeighbors G {a}).vcDim :=
  rfl

/-- Swapping the two parts along `Equiv.sumComm` turns `bipartiteVCDimRight` into
`bipartiteVCDimLeft`. -/
theorem bipartiteVCDimRight_eq_bipartiteVCDimLeft_swap {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] :
    bipartiteVCDimRight G = bipartiteVCDimLeft (G.comap (Equiv.sumComm A B).symm) := by
  rw [bipartiteVCDimRight_def, bipartiteVCDimLeft_def]
  exact congrArg Finset.vcDim (Finset.image_congr fun a _ ↦ by ext b; simp [G.adj_comm])

/-- A graph `G` on `A ⊕ B` has left bipartite VC-dimension at most `d` iff it contains no
side-respecting induced copy of `powersetIncidenceGraph (d + 1)`. -/
theorem bipartiteVCDimLeft_le_iff_not_hasSideRespectingInducedCopy {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (d : ℕ) : bipartiteVCDimLeft G ≤ d ↔
      ¬ HasSideRespectingInducedCopy G (powersetIncidenceGraph (d + 1)) := by
  let 𝒜 : Finset (Finset A) := Finset.univ.image fun b : B ↦ bipartiteLeftNeighbors G {b}
  change 𝒜.vcDim ≤ d ↔ _
  refine ⟨fun hvc ⟨f₁, f₂, hadj⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · let S : Finset A := Finset.univ.map f₁
    have hScard : #S = d + 1 := by simp [S]
    have hshat : 𝒜.Shatters S := fun U hUS ↦ by
      let T : Finset (Fin (d + 1)) := Finset.univ.filter fun i ↦ f₁ i ∈ U
      refine ⟨bipartiteLeftNeighbors G {f₂ T},
        Finset.mem_image_of_mem _ (Finset.mem_univ (f₂ T)), ?_⟩
      ext a; simp only [Finset.mem_inter, mem_bipartiteLeftNeighbors, Finset.mem_singleton,
        forall_eq]
      refine ⟨fun ⟨haS, hadjG⟩ ↦ ?_, fun haU ↦ ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp haS
        exact (Finset.mem_filter.mp ((hadj i T).mpr hadjG)).2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hUS haU)
        exact ⟨hUS haU, (hadj i T).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ i, haU⟩)⟩
    have hle : d + 1 ≤ 𝒜.vcDim := hScard ▸ hshat.card_le_vcDim; omega
  · rw [Finset.vcDim, Finset.sup_le_iff]; intro S₀ hS₀; rw [Finset.mem_shatterer] at hS₀
    by_contra hgt
    obtain ⟨S, hSS₀, hScard⟩ := Finset.exists_subset_card_eq (by omega : d + 1 ≤ #S₀)
    have hshat : 𝒜.Shatters S := hS₀.mono_right hSS₀
    let eS : Fin (d + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    let f₁ : Fin (d + 1) ↪ A := eS.toEmbedding.trans (Function.Embedding.subtype _)
    have hf₁_mem : ∀ i : Fin (d + 1), f₁ i ∈ S := fun i ↦ (eS i).2
    have hchoose : ∀ T : Finset (Fin (d + 1)),
        ∃ b : B, S ∩ bipartiteLeftNeighbors G {b} = T.map f₁ := fun T ↦ by
      obtain ⟨u, hu, hSu⟩ := hshat (fun a ha ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha; exact hf₁_mem i)
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hu; exact ⟨b, hSu⟩
    let g₂ : Finset (Fin (d + 1)) → B := fun T ↦ (hchoose T).choose
    have hg₂_adj : ∀ (i : Fin (d + 1)) (T : Finset (Fin (d + 1))),
        i ∈ T ↔ G.Adj (Sum.inl (f₁ i)) (Sum.inr (g₂ T)) := fun i T ↦ by
      have hmem : f₁ i ∈ S ∩ bipartiteLeftNeighbors G {g₂ T} ↔ f₁ i ∈ T.map f₁ := by
        rw [(hchoose T).choose_spec]
      simpa [hf₁_mem i] using hmem.symm
    exact hnot ⟨f₁, ⟨g₂, fun T₁ T₂ heq ↦ by ext i; rw [hg₂_adj i T₁, hg₂_adj i T₂, heq]⟩, hg₂_adj⟩

end BipartiteVCDim

/-! ### 4. Nontrivial sanity witnesses -/

section SanityWitnesses

/-- Concrete benchmark: `W(4, 3, 1)` has `1 * 4 + 1 * 3 * (4.choose 3) = 16` edges. -/
theorem card_edgeFinset_augmentedHedgehogGraph_four_three_one :
    #(augmentedHedgehogGraph 4 3 1).edgeFinset = 16 := by
  rw [card_edgeFinset_augmentedHedgehogGraph (by omega) (by omega)]; decide

/-- The left bipartite VC-dimension of `powersetIncidenceGraph m` is `m` for every `m : ℕ`. -/
@[simp, grind =]
theorem bipartiteVCDimLeft_powersetIncidenceGraph (m : ℕ) :
    bipartiteVCDimLeft (powersetIncidenceGraph m) = m := by
  refine le_antisymm ?_ ?_
  · rw [bipartiteVCDimLeft_le_iff_not_hasSideRespectingInducedCopy]
    rintro ⟨f₁, _, _⟩
    have hcard := Fintype.card_le_of_embedding f₁; simp only [Fintype.card_fin] at hcard; omega
  · rcases m with _ | d
    · exact Nat.zero_le _
    · by_contra hlt
      have hle : bipartiteVCDimLeft (powersetIncidenceGraph (d + 1)) ≤ d := by omega
      exact (bipartiteVCDimLeft_le_iff_not_hasSideRespectingInducedCopy _ d).mp hle (.refl _)

/-- Concrete benchmark: `bipartiteVCDimLeft (powersetIncidenceGraph 2) = 2`. -/
theorem bipartiteVCDimLeft_powersetIncidenceGraph_two :
    bipartiteVCDimLeft (powersetIncidenceGraph 2) = 2 :=
  bipartiteVCDimLeft_powersetIncidenceGraph 2

private lemma degree_hedgehogGraph_three_two_two_inl (v : Fin 3) :
    (hedgehogGraph 3 2 2).degree (Sum.inl v) = 4 := by
  rw [← card_bipartiteRightNeighbors_singleton_eq_degree
    (hedgehogGraph_le_completeBipartiteGraph 3 2 2), bipartiteRightNeighbors_singleton]
  have hprod : (Finset.univ.filter fun p : {E : Finset (Fin 3) // #E = 2} × Fin 2 ↦
      (hedgehogGraph 3 2 2).Adj (Sum.inl v) (Sum.inr p)) =
      (Finset.univ.filter fun E : {E : Finset (Fin 3) // #E = 2} ↦ v ∈ E.1) ×ˢ
        (Finset.univ : Finset (Fin 2)) := by ext ⟨E, i⟩; simp
  rw [hprod, Finset.card_product, card_subtype_finset_mem_eq (by omega) v,
    Finset.card_univ, Fintype.card_fin]
  decide

private lemma degree_hedgehogGraph_three_two_two_inr
    (p : {E : Finset (Fin 3) // #E = 2} × Fin 2) :
    (hedgehogGraph 3 2 2).degree (Sum.inr p) = 2 := by
  rw [← card_bipartiteLeftNeighbors_singleton_eq_degree
    (hedgehogGraph_le_completeBipartiteGraph 3 2 2)]
  have heq : bipartiteLeftNeighbors (hedgehogGraph 3 2 2) {p} = p.1.1 := by ext v; simp
  rw [heq, p.1.2]

/-- Positive nontrivial witness: `H(3, 2, 2)` is `2`-almost regular (`minDegree = 2`,
`maxDegree = 4`). -/
theorem isRatioAlmostRegular_hedgehogGraph_three_two_two :
    IsRatioAlmostRegular (hedgehogGraph 3 2 2) 2 := by
  let G := hedgehogGraph 3 2 2
  have hmin : 2 ≤ G.minDegree := G.le_minDegree_of_forall_le_degree 2 fun x ↦ by
    rcases x with v | p
    · rw [degree_hedgehogGraph_three_two_two_inl]; omega
    · rw [degree_hedgehogGraph_three_two_two_inr]
  have hmax : G.maxDegree ≤ 4 := G.maxDegree_le_of_forall_degree_le 4 fun x ↦ by
    rcases x with v | p
    · rw [degree_hedgehogGraph_three_two_two_inl]
    · rw [degree_hedgehogGraph_three_two_two_inr]; omega
  have hminR : (2 : ℝ) ≤ (G.minDegree : ℝ) := by exact_mod_cast hmin
  have hmaxR : (G.maxDegree : ℝ) ≤ 4 := by exact_mod_cast hmax
  exact ⟨lt_of_lt_of_le (by omega) hmin, by linarith⟩

/-- Negative nontrivial witness: `H(3, 2, 2)` is not `1`-almost regular (`maxDegree = 4 > 2`). -/
theorem not_isRatioAlmostRegular_hedgehogGraph_three_two_two_one :
    ¬ IsRatioAlmostRegular (hedgehogGraph 3 2 2) 1 := fun h ↦ by
  let G := hedgehogGraph 3 2 2
  let p₀ : {E : Finset (Fin 3) // #E = 2} × Fin 2 := (⟨{0, 1}, by decide⟩, 0)
  have hmin : G.minDegree ≤ 2 := by
    simpa [G, degree_hedgehogGraph_three_two_two_inr] using G.minDegree_le_degree (Sum.inr p₀)
  have hmax : 4 ≤ G.maxDegree := by
    simpa [G, degree_hedgehogGraph_three_two_two_inl] using
      G.degree_le_maxDegree (Sum.inl (0 : Fin 3))
  have hminR : (G.minDegree : ℝ) ≤ 2 := by exact_mod_cast hmin
  have hmaxR : (4 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hmax
  linarith [h.2]

end SanityWitnesses

end Papers.arxiv_2401_11296
