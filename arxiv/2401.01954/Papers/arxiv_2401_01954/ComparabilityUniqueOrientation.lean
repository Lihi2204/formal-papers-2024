module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary, K. V. Krishna,
   "Word-Representability of Graphs with respect to Split Recomposition", arXiv:2401.01954 (v1),
   https://arxiv.org/abs/2401.01954. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01954.PermutationRepresentation

/-!
# Autonomous Sets (Modules) of Simple Graphs

This module defines autonomous sets (modules) of simple graphs and basic invariance properties
under complementation and uniform adjacency.

## Main declarations

- `Papers.arxiv_2401_01954.IsModule`: autonomous sets (modules) of a simple graph.
- `Papers.arxiv_2401_01954.isModule_compl_iff`: a subset is a module of $G$ if and only if it is
  a module of $G^c$.

## Source correspondence

- Supporting order-theoretic ingredient for Section 2 (`paper.tex`,
  line 94) and Section 4.2 (`paper.tex`, line 341): $\mathcal{R}^p(G) = k \iff \dim(P_G) = k$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section GraphModules

/-- A subset `M : Set V` is a **module** (autonomous set) of `G` if every vertex outside `M` is
either adjacent to all vertices in `M` or adjacent to none of them. -/
def IsModule {V : Type*} (G : SimpleGraph V) (M : Set V) : Prop :=
  ∀ z ∉ M, (∀ x ∈ M, G.Adj z x) ∨ (∀ x ∈ M, ¬ G.Adj z x)

lemma isModule_univ {V : Type*} (G : SimpleGraph V) : IsModule G Set.univ :=
  fun _ hz ↦ absurd (Set.mem_univ _) hz

lemma isModule_empty {V : Type*} (G : SimpleGraph V) : IsModule G ∅ :=
  fun _ _ ↦ Or.inl fun _ hx ↦ False.elim hx

lemma isModule_singleton {V : Type*} (G : SimpleGraph V) (v : V) : IsModule G {v} := by
  intro z hz
  by_cases hzv : G.Adj z v
  · left; rintro x rfl; exact hzv
  · right; rintro x rfl; exact hzv

lemma isModule_compl_iff {V : Type*} (G : SimpleGraph V) (M : Set V) :
    IsModule Gᶜ M ↔ IsModule G M := by
  constructor
  · intro h z hz
    rcases h z hz with hall | hnone
    · right; intro x hx hzx; exact (hall x hx).2 hzx
    · left; intro x hx
      by_contra hnzx
      exact hnone x hx ⟨fun h ↦ hz (h ▸ hx), hnzx⟩
  · intro h z hz
    rcases h z hz with hall | hnone
    · right; intro x hx hzx; exact hzx.2 (hall x hx)
    · left; intro x hx; exact ⟨fun h ↦ hz (h ▸ hx), hnone x hx⟩

end GraphModules

end Papers.arxiv_2401_01954
