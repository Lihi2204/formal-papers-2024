module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Cebra, Alexander Strang, "The
   Almost Sure Evolution of Hierarchy Among Similar Competitors", arXiv:2402.06005 (v1),
   https://arxiv.org/abs/2402.06005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06005.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Graph Reduction & Product Measure Projections (`arXiv:2402.06005v1`)

Formalization of Supplementary Lemmas 1 and 2 (`main.tex:255-266, 951-990`):

- Subgraph monotonicity (`isTransitiveNetwork_of_le`, `isTransitiveNetwork_of_top`, and strict
  variants), small-cardinality base cases, and complete-graph triangle reduction
  (`isTransitiveNetwork_top_iff_triangles`, `isStrictTransitiveNetwork_top_iff_triangles`).
- Measurability of transitivity events (`measurableSet_isTransitiveNetwork`,
  `measurableSet_isStrictTransitiveNetwork`) and i.i.d. coordinate projections.
- **Supplementary Lemma 1** (`supp_lemma1_prob_transitive_ge_complete`, strict variant).
- **Supplementary Lemma 2** (sharp reverse bound `supp_lemma2_prob_complete_le_triangle` and
  repaired triangle union bounds `supp_lemma2_union_bound_repair`, strict variants).
-/

public section

namespace Papers.arxiv_2402_06005

open Filter MeasureTheory SimpleGraph Topology
open scoped BigOperators ENNReal

section GraphReductionCombinatorics

private theorem isAcyclic_of_strictMono {V : Type*} {D : Digraph V} (r : V → ℝ)
    (hr : ∀ ⦃u v : V⦄, D.Adj u v → r u < r v) : D.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  have htr : ∀ ⦃u v : V⦄, Relation.TransGen D.Adj u v → r u < r v := fun u v h ↦ by
    induction h with
    | single hadj => exact hr hadj
    | tail _ hadj ih => exact ih.trans (hr hadj)
  exact fun v hvv ↦ lt_irrefl _ (htr hvv)

/-- Subgraph monotonicity for transitivity (`main.tex:960-966`). -/
theorem isTransitiveNetwork_of_le {V Ω : Type*} {G H : SimpleGraph V} {X : V → Ω}
    {f : Ω → Ω → ℝ} (hle : G ≤ H) (hH : IsTransitiveNetwork H X f) :
    IsTransitiveNetwork G X f := by
  rw [isTransitiveNetwork_iff] at hH ⊢
  exact hH.anti fun u v huv ↦ by
    rw [competitiveDigraph_adj] at huv ⊢; exact ⟨hle huv.1, huv.2⟩

/-- Subgraph monotonicity for strict transitivity. -/
theorem isStrictTransitiveNetwork_of_le {V Ω : Type*} {G H : SimpleGraph V} {X : V → Ω}
    {f : Ω → Ω → ℝ} (hle : G ≤ H) (hH : IsStrictTransitiveNetwork H X f) :
    IsStrictTransitiveNetwork G X f := by
  rw [isStrictTransitiveNetwork_iff] at hH ⊢
  exact hH.anti fun u v huv ↦ by
    rw [competitiveStrictDigraph_adj] at huv ⊢; exact ⟨hle huv.1, huv.2⟩

/-- If `(⊤, X, f)` is transitive, then every subgraph `(G, X, f)` is transitive. -/
theorem isTransitiveNetwork_of_top {V Ω : Type*} (G : SimpleGraph V) {X : V → Ω}
    {f : Ω → Ω → ℝ} (h : IsTransitiveNetwork (⊤ : SimpleGraph V) X f) :
    IsTransitiveNetwork G X f := isTransitiveNetwork_of_le le_top h

/-- If `(⊤, X, f)` is strictly transitive, every subgraph `(G, X, f)` is strictly transitive. -/
theorem isStrictTransitiveNetwork_of_top {V Ω : Type*} (G : SimpleGraph V) {X : V → Ω}
    {f : Ω → Ω → ℝ} (h : IsStrictTransitiveNetwork (⊤ : SimpleGraph V) X f) :
    IsStrictTransitiveNetwork G X f := isStrictTransitiveNetwork_of_le le_top h

/-- Restricting a transitive complete network along `ι : W ↪ V` preserves transitivity. -/
theorem isTransitiveNetwork_top_comp_embedding {W V Ω : Type*} (ι : W ↪ V) {X : V → Ω}
    {f : Ω → Ω → ℝ} (h : IsTransitiveNetwork (⊤ : SimpleGraph V) X f) :
    IsTransitiveNetwork (⊤ : SimpleGraph W) (X ∘ ι) f := by
  rw [isTransitiveNetwork_iff] at h ⊢
  refine Digraph.Hom.isAcyclic_of_codomain ⟨ι, fun huv ↦ ?_⟩ h
  rw [competitiveDigraph_adj, top_adj] at huv ⊢; exact ⟨ι.injective.ne huv.1, huv.2⟩

/-- Restricting a strictly transitive complete network along `ι : W ↪ V` preserves strict
transitivity. -/
theorem isStrictTransitiveNetwork_top_comp_embedding {W V Ω : Type*} (ι : W ↪ V) {X : V → Ω}
    {f : Ω → Ω → ℝ} (h : IsStrictTransitiveNetwork (⊤ : SimpleGraph V) X f) :
    IsStrictTransitiveNetwork (⊤ : SimpleGraph W) (X ∘ ι) f := by
  rw [isStrictTransitiveNetwork_iff] at h ⊢
  refine Digraph.Hom.isAcyclic_of_codomain ⟨ι, fun huv ↦ ?_⟩ h
  rw [competitiveStrictDigraph_adj, top_adj] at huv ⊢; exact ⟨ι.injective.ne huv.1, huv.2⟩

/-- Every competitive network on at most one vertex is transitive. -/
theorem isTransitiveNetwork_of_card_le_one {V Ω : Type*} [Fintype V]
    (hcard : Fintype.card V ≤ 1) (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) :
    IsTransitiveNetwork G X f := by
  rw [isTransitiveNetwork_iff]
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
  have hbot : competitiveDigraph G X f = ⊥ := by
    ext u v; simp only [competitiveDigraph_adj, Digraph.bot_adj, iff_false, not_and]
    exact fun huv ↦ absurd (Subsingleton.elim u v) huv.ne
  exact hbot ▸ Digraph.isAcyclic_bot

/-- Every competitive network on at most one vertex is strictly transitive. -/
theorem isStrictTransitiveNetwork_of_card_le_one {V Ω : Type*} [Fintype V]
    (hcard : Fintype.card V ≤ 1) (G : SimpleGraph V) (X : V → Ω) (f : Ω → Ω → ℝ) :
    IsStrictTransitiveNetwork G X f :=
  (isTransitiveNetwork_of_card_le_one hcard G X f).isStrictTransitiveNetwork

/-- Under skew-symmetric `f`, every network on at most two vertices is strictly transitive. -/
theorem isStrictTransitiveNetwork_of_card_le_two {V Ω : Type*} [Fintype V]
    (hcard : Fintype.card V ≤ 2) (G : SimpleGraph V) (X : V → Ω) {f : Ω → Ω → ℝ}
    (hf : IsSkewSymmetric f) : IsStrictTransitiveNetwork G X f := by
  classical
  rw [isStrictTransitiveNetwork_iff, Digraph.isAcyclic_iff]
  intro v hvv
  rcases Relation.TransGen.head'_iff.mp hvv with ⟨w, hvw, hwv⟩
  rw [competitiveStrictDigraph_adj] at hvw
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hwv with rfl | hwv_tr
  · exact hvw.1.ne rfl
  rcases Relation.TransGen.head'_iff.mp hwv_tr with ⟨u, hwu, _⟩
  rw [competitiveStrictDigraph_adj] at hwu
  have huv_eq : u = v := by
    by_contra huv_ne
    have hsub : ({v, w, u} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hwu.1.ne]
      simp [hvw.1.ne, Ne.symm huv_ne]
    have hle := Finset.card_le_univ ({v, w, u} : Finset V); omega
  subst huv_eq; linarith [hvw.2, hwu.2, hf.neg_swap (X w) (X u)]

/-- On a two-vertex complete network with skew-symmetric `f`, transitivity holds iff the two
vertices are not tied. -/
theorem isTransitiveNetwork_top_iff_ne_of_card_eq_two {V Ω : Type*} {X : V → Ω}
    {f : Ω → Ω → ℝ} (hf : IsSkewSymmetric f) (e : Fin 2 ≃ V) :
    IsTransitiveNetwork (⊤ : SimpleGraph V) X f ↔ f (X (e 0)) (X (e 1)) ≠ 0 := by
  constructor
  · intro h hz; rw [isTransitiveNetwork_iff] at h
    have h01 : (competitiveDigraph (⊤ : SimpleGraph V) X f).Adj (e 0) (e 1) := by
      rw [competitiveDigraph_adj, top_adj]
      exact ⟨e.injective.ne (by decide), by rw [hf.neg_swap (X (e 0)) (X (e 1)), hz, neg_zero]⟩
    have h10 : (competitiveDigraph (⊤ : SimpleGraph V) X f).Adj (e 1) (e 0) := by
      rw [competitiveDigraph_adj, top_adj]; exact ⟨e.injective.ne (by decide), by rw [hz]⟩
    exact h.not_transGen_symm (Relation.TransGen.single h01) (Relation.TransGen.single h10)
  · intro hne; rw [isTransitiveNetwork_iff]
    let r : V → ℝ := fun v ↦
      if 0 < f (X (e 0)) (X (e 1)) then (if e.symm v = 0 then 1 else 0)
      else (if e.symm v = 0 then 0 else 1)
    refine isAcyclic_of_strictMono r fun u v huv ↦ ?_
    rw [competitiveDigraph_adj, top_adj] at huv
    rcases e.surjective u with ⟨iu, rfl⟩; rcases e.surjective v with ⟨iv, rfl⟩
    fin_cases iu <;> fin_cases iv
    · exact absurd rfl huv.1
    · dsimp [r] at huv ⊢; simp only [Equiv.symm_apply_apply, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0)]
      split_ifs with hp
      · linarith [huv.2, hf.neg_swap (X (e 0)) (X (e 1))]
      · norm_num
    · dsimp [r] at huv ⊢; simp only [Equiv.symm_apply_apply, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0)]
      split_ifs with hp
      · norm_num
      · exact absurd (le_antisymm (not_lt.mp hp) huv.2) hne
    · exact absurd rfl huv.1

private noncomputable def threeTripleEmb {V : Type*} (u v w : V)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) : Fin 3 ↪ V where
  toFun := ![u, v, w]
  inj' i j hij := by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]

/-- On a finite vertex type of cardinality `≥ 3` with skew-symmetric `f`, `(⊤, X, f)` is
non-strictly transitive iff every triangle `(⊤, X ∘ ι, f)` is transitive (`main.tex:970`). -/
theorem isTransitiveNetwork_top_iff_triangles {V Ω : Type*} [Fintype V]
    (hcard : 3 ≤ Fintype.card V) {X : V → Ω} {f : Ω → Ω → ℝ} (hf : IsSkewSymmetric f) :
    IsTransitiveNetwork (⊤ : SimpleGraph V) X f ↔
      ∀ ι : Fin 3 ↪ V, IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) (X ∘ ι) f := by
  classical
  refine ⟨fun h ι ↦ isTransitiveNetwork_top_comp_embedding ι h, fun htri ↦ ?_⟩
  rw [isTransitiveNetwork_iff]
  let D := competitiveDigraph (⊤ : SimpleGraph V) X f
  have hsemi : ∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u := fun u v huv ↦ by
    rcases le_or_gt 0 (f (X v) (X u)) with hge | hlt
    · exact .inl ((competitiveDigraph_adj _ _ _ _ _).mpr ⟨huv, hge⟩)
    · exact .inr ((competitiveDigraph_adj _ _ _ _ _).mpr
        ⟨huv.symm, by linarith [hf.neg_swap (X v) (X u)]⟩)
  have hori : D.IsOriented := fun u v huv hvu ↦ by
    rw [competitiveDigraph_adj, top_adj] at huv hvu
    have hthird : ∃ w : V, w ≠ u ∧ w ≠ v := by
      by_contra hnone; push Not at hnone
      have hsub : (Finset.univ : Finset V) ⊆ {u, v} := fun x _ ↦ by
        by_cases hxu : x = u
        · simp [hxu]
        · simp [hnone x hxu]
      have hle := Finset.card_le_card hsub; have h2 := Finset.card_le_two (a := u) (b := v)
      rw [Finset.card_univ] at hle; omega
    obtain ⟨w, hwu, hwv⟩ := hthird
    let ι := threeTripleEmb u v w huv.1 hwv.symm hwu
    have htr := (isTransitiveNetwork_iff _ _ _).mp (htri ι)
    have h01 : (competitiveDigraph (⊤ : SimpleGraph (Fin 3)) (X ∘ ι) f).Adj 0 1 := by
      rw [competitiveDigraph_adj, top_adj]; exact ⟨by decide, huv.2⟩
    have h10 : (competitiveDigraph (⊤ : SimpleGraph (Fin 3)) (X ∘ ι) f).Adj 1 0 := by
      rw [competitiveDigraph_adj, top_adj]; exact ⟨by decide, hvu.2⟩
    exact htr.not_transGen_symm (Relation.TransGen.single h01) (Relation.TransGen.single h10)
  have hno3 : ∀ a b c : V, D.Adj a b → D.Adj b c → ¬ D.Adj c a := fun a b c hab hbc hca ↦ by
    let ι := threeTripleEmb a b c (hori.isLoopless.ne_of_adj hab)
      (hori.isLoopless.ne_of_adj hbc) (hori.isLoopless.ne_of_adj hca)
    have htr := (isTransitiveNetwork_iff _ _ _).mp (htri ι)
    rw [competitiveDigraph_adj, top_adj] at hab hbc hca
    have h01 : (competitiveDigraph (⊤ : SimpleGraph (Fin 3)) (X ∘ ι) f).Adj 0 1 := by
      rw [competitiveDigraph_adj, top_adj]; exact ⟨by decide, hab.2⟩
    have h12 : (competitiveDigraph (⊤ : SimpleGraph (Fin 3)) (X ∘ ι) f).Adj 1 2 := by
      rw [competitiveDigraph_adj, top_adj]; exact ⟨by decide, hbc.2⟩
    have h20 : (competitiveDigraph (⊤ : SimpleGraph (Fin 3)) (X ∘ ι) f).Adj 2 0 := by
      rw [competitiveDigraph_adj, top_adj]; exact ⟨by decide, hca.2⟩
    exact htr 0 (((Relation.TransGen.single h01).tail h12).tail h20)
  have htrans : ∀ a b c : V, D.Adj a b → D.Adj b c → D.Adj a c := fun a b c hab hbc ↦ by
    by_cases hac : a = c
    · subst hac; exact absurd hbc (hori hab)
    · exact (hsemi a c hac).elim id fun h ↦ absurd h (hno3 a b c hab hbc)
  rw [Digraph.isAcyclic_iff]
  have htr : ∀ a b : V, Relation.TransGen D.Adj a b → D.Adj a b := fun a b h ↦ by
    induction h with
    | single hadj => exact hadj
    | tail _ hadj ih => exact htrans _ _ _ ih hadj
  exact fun v hvv ↦ hori.isLoopless v (htr v v hvv)

/-- When distinct pairs have nonzero advantage, strict and non-strict transitivity coincide. -/
theorem isStrictTransitiveNetwork_iff_isTransitiveNetwork_of_ne {V Ω : Type*}
    (G : SimpleGraph V) {X : V → Ω} {f : Ω → Ω → ℝ}
    (hne : ∀ u v : V, u ≠ v → f (X u) (X v) ≠ 0) :
    IsStrictTransitiveNetwork G X f ↔ IsTransitiveNetwork G X f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isStrictTransitiveNetwork⟩
  rw [isStrictTransitiveNetwork_iff] at h; rw [isTransitiveNetwork_iff]
  refine h.anti fun u v huv ↦ ?_
  rw [competitiveDigraph_adj] at huv; rw [competitiveStrictDigraph_adj]
  exact ⟨huv.1, lt_of_le_of_ne huv.2 (Ne.symm (hne v u huv.1.ne.symm))⟩

/-- Under a no-ties condition on distinct vertices, `(⊤, X, f)` is strictly transitive iff every
triangle `(⊤, X ∘ ι, f)` is strictly transitive. -/
theorem isStrictTransitiveNetwork_top_iff_triangles {V Ω : Type*} {X : V → Ω} {f : Ω → Ω → ℝ}
    (hf : IsSkewSymmetric f) (hne : ∀ u v : V, u ≠ v → f (X u) (X v) ≠ 0) :
    IsStrictTransitiveNetwork (⊤ : SimpleGraph V) X f ↔
      ∀ ι : Fin 3 ↪ V, IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) (X ∘ ι) f := by
  refine ⟨fun h ι ↦ isStrictTransitiveNetwork_top_comp_embedding ι h, fun htri ↦ ?_⟩
  rw [isStrictTransitiveNetwork_iff, Digraph.isAcyclic_iff]
  let D := competitiveStrictDigraph (⊤ : SimpleGraph V) X f
  have hori : D.IsOriented := fun u v huv hvu ↦ by
    rw [competitiveStrictDigraph_adj] at huv hvu; linarith [huv.2, hvu.2, hf.neg_swap (X u) (X v)]
  have hsemi : ∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u := fun u v huv ↦ by
    rcases lt_or_gt_of_ne (hne v u huv.symm) with hlt | hgt
    · exact .inr ((competitiveStrictDigraph_adj _ _ _ _ _).mpr
        ⟨huv.symm, by linarith [hf.neg_swap (X v) (X u)]⟩)
    · exact .inl ((competitiveStrictDigraph_adj _ _ _ _ _).mpr ⟨huv, hgt⟩)
  have hno3 : ∀ a b c : V, D.Adj a b → D.Adj b c → ¬ D.Adj c a := fun a b c hab hbc hca ↦ by
    let ι := threeTripleEmb a b c (hori.isLoopless.ne_of_adj hab)
      (hori.isLoopless.ne_of_adj hbc) (hori.isLoopless.ne_of_adj hca)
    have htr := (isStrictTransitiveNetwork_iff _ _ _).mp (htri ι)
    rw [competitiveStrictDigraph_adj, top_adj] at hab hbc hca
    have h01 : (competitiveStrictDigraph (⊤ : SimpleGraph (Fin 3)) (X ∘ ι) f).Adj 0 1 := by
      rw [competitiveStrictDigraph_adj, top_adj]; exact ⟨by decide, hab.2⟩
    have h12 : (competitiveStrictDigraph (⊤ : SimpleGraph (Fin 3)) (X ∘ ι) f).Adj 1 2 := by
      rw [competitiveStrictDigraph_adj, top_adj]; exact ⟨by decide, hbc.2⟩
    have h20 : (competitiveStrictDigraph (⊤ : SimpleGraph (Fin 3)) (X ∘ ι) f).Adj 2 0 := by
      rw [competitiveStrictDigraph_adj, top_adj]; exact ⟨by decide, hca.2⟩
    exact htr 0 (((Relation.TransGen.single h01).tail h12).tail h20)
  have htrans : ∀ a b c : V, D.Adj a b → D.Adj b c → D.Adj a c := fun a b c hab hbc ↦ by
    by_cases hac : a = c
    · subst hac; exact absurd hbc (hori hab)
    · exact (hsemi a c hac).elim id fun h ↦ absurd h (hno3 a b c hab hbc)
  have htr : ∀ a b : V, Relation.TransGen D.Adj a b → D.Adj a b := fun a b h ↦ by
    induction h with
    | single hadj => exact hadj
    | tail _ hadj ih => exact htrans _ _ _ ih hadj
  exact fun v hvv ↦ hori.isLoopless v (htr v v hvv)

/-- On a 3-vertex type, strict transitivity of `⊤` reduces to `Fin 3 ↪ V` without no-ties. -/
theorem isStrictTransitiveNetwork_top_iff_triangles_of_card_eq_three {V Ω : Type*} [Fintype V]
    (hcard : Fintype.card V = 3) {X : V → Ω} {f : Ω → Ω → ℝ} :
    IsStrictTransitiveNetwork (⊤ : SimpleGraph V) X f ↔
      ∀ ι : Fin 3 ↪ V, IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) (X ∘ ι) f := by
  refine ⟨fun h ι ↦ isStrictTransitiveNetwork_top_comp_embedding ι h, fun htri ↦ ?_⟩
  let e : Fin 3 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  have h3 := (isStrictTransitiveNetwork_iff _ _ _).mp (htri e.toEmbedding)
  rw [isStrictTransitiveNetwork_iff]
  refine Digraph.Hom.isAcyclic_of_codomain ⟨e.symm, fun huv ↦ ?_⟩ h3
  rw [competitiveStrictDigraph_adj, top_adj] at huv ⊢
  exact ⟨e.symm.injective.ne huv.1, by simpa [Function.comp_apply] using huv.2⟩

end GraphReductionCombinatorics

section MeasurabilityAndProductProjections

private theorem measurable_comp_pair {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {f : Ω → Ω → ℝ} (hf : Measurable (Function.uncurry f)) {g₁ g₂ : α → Ω}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) : Measurable fun a ↦ f (g₁ a) (g₂ a) :=
  hf.comp (hg₁.prodMk hg₂)

private theorem measurableSet_digraph_isAcyclic {V Ω : Type*} [Finite V] [MeasurableSpace Ω]
    (G : SimpleGraph V) {f : Ω → Ω → ℝ} (hf : Measurable (Function.uncurry f))
    {p : ℝ → Prop} (hp : MeasurableSet {r : ℝ | p r}) :
    MeasurableSet {X : V → Ω |
      (⟨fun u v ↦ G.Adj u v ∧ p (f (X v) (X u))⟩ : Digraph V).IsAcyclic} := by
  classical
  have := Fintype.ofFinite V
  have hfinite : Finite (V ≃ Fin (Fintype.card V)) :=
    Finite.of_injective _ DFunLike.coe_injective
  have heq : {X : V → Ω |
        (⟨fun u v ↦ G.Adj u v ∧ p (f (X v) (X u))⟩ : Digraph V).IsAcyclic} =
      ⋃ σ : V ≃ Fin (Fintype.card V), ⋂ u : V, ⋂ v : V,
        if G.Adj u v ∧ ¬ σ u < σ v then {X : V → Ω | ¬ p (f (X v) (X u))} else Set.univ := by
    ext X
    simp only [Set.mem_ofPred_eq, Digraph.isAcyclic_iff_exists_equiv_fin,
      Set.mem_iUnion, Set.mem_iInter]
    refine exists_congr fun σ ↦ forall₂_congr fun u v ↦ ?_
    split_ifs with h
    · simp only [Set.mem_ofPred_eq]
      exact ⟨fun hle hpX ↦ h.2 (hle ⟨h.1, hpX⟩), fun hnp ⟨_, hpX⟩ ↦ absurd hpX hnp⟩
    · simp only [Set.mem_univ, iff_true]
      exact fun ⟨huv, _⟩ ↦ by by_contra hlt; exact h ⟨huv, hlt⟩
  rw [heq]
  refine MeasurableSet.iUnion fun σ ↦ MeasurableSet.iInter fun u ↦
    MeasurableSet.iInter fun v ↦ ?_
  split_ifs
  · exact hp.compl.preimage
      (measurable_comp_pair hf (measurable_pi_apply v) (measurable_pi_apply u))
  · exact MeasurableSet.univ

/-- Measurability of `{X | IsTransitiveNetwork G X f}` on any finite `V`. -/
theorem measurableSet_isTransitiveNetwork {V Ω : Type*} [Finite V] [MeasurableSpace Ω]
    (G : SimpleGraph V) {f : Ω → Ω → ℝ} (hf : Measurable (Function.uncurry f)) :
    MeasurableSet {X : V → Ω | IsTransitiveNetwork G X f} := by
  have heq : {X : V → Ω | IsTransitiveNetwork G X f} =
      {X : V → Ω | (⟨fun u v ↦ G.Adj u v ∧ 0 ≤ f (X v) (X u)⟩ : Digraph V).IsAcyclic} := by
    ext X; simp only [Set.mem_ofPred_eq, isTransitiveNetwork_iff, competitiveDigraph_def]
  exact heq ▸ measurableSet_digraph_isAcyclic G hf measurableSet_Ici

/-- Measurability of `{X | IsStrictTransitiveNetwork G X f}` on any finite `V`. -/
theorem measurableSet_isStrictTransitiveNetwork {V Ω : Type*} [Finite V] [MeasurableSpace Ω]
    (G : SimpleGraph V) {f : Ω → Ω → ℝ} (hf : Measurable (Function.uncurry f)) :
    MeasurableSet {X : V → Ω | IsStrictTransitiveNetwork G X f} := by
  have heq : {X : V → Ω | IsStrictTransitiveNetwork G X f} =
      {X : V → Ω | (⟨fun u v ↦ G.Adj u v ∧ 0 < f (X v) (X u)⟩ : Digraph V).IsAcyclic} := by
    ext X
    simp only [Set.mem_ofPred_eq, isStrictTransitiveNetwork_iff, competitiveStrictDigraph_def]
  exact heq ▸ measurableSet_digraph_isAcyclic G hf measurableSet_Ioi

/-- Restricting i.i.d. draws from `V → Ω` to `W → Ω` along `ι : W ↪ V` is measure-preserving. -/
theorem measurePreserving_pi_comp_embedding {W V Ω : Type*} [Fintype W] [Fintype V]
    [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π] (ι : W ↪ V) :
    MeasurePreserving (fun (X : V → Ω) (w : W) ↦ X (ι w))
      (Measure.pi fun _ : V ↦ π) (Measure.pi fun _ : W ↦ π) := by
  classical
  have hm : Measurable (fun (X : V → Ω) (w : W) ↦ X (ι w)) :=
    measurable_pi_iff.mpr fun w ↦ measurable_pi_apply (ι w)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (.univ_pi hs)]
  let t : V → Set Ω := fun v ↦ ⋂ (w : W) (_ : ι w = v), s w
  have hpre : (fun (X : V → Ω) (w : W) ↦ X (ι w)) ⁻¹' (Set.univ.pi s) = Set.univ.pi t := by
    ext X; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_iInter, t]
    exact ⟨fun h _ w hw ↦ hw ▸ h w, fun h w ↦ h (ι w) w rfl⟩
  rw [hpre, Measure.pi_pi, ← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image ι)),
    Finset.prod_image (fun a _ b _ hab ↦ ι.injective hab)]
  have hcompl : ∏ v ∈ Finset.univ \ Finset.univ.image ι, π (t v) = 1 :=
    Finset.prod_eq_one fun v hv ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists] at hv
      have htv : t v = Set.univ := by
        ext x; simp only [t, Set.mem_iInter, Set.mem_univ, iff_true]
        exact fun w hw ↦ absurd hw (hv w)
      rw [htv, measure_univ]
  rw [hcompl, one_mul]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have htw : t (ι w) = s w := by
    ext x; simp only [t, Set.mem_iInter]
    exact ⟨fun h ↦ h w rfl, fun hx w' hw' ↦ (ι.injective hw').symm ▸ hx⟩
  rw [htw]

/-- Equivalence between `Measure.pi (fun _ : Fin 2 ↦ π)` and `π.prod π` on `{f(Z₀, Z₁) = 0}`. -/
theorem measure_pair_eq_zero_pi_finTwo {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    [IsProbabilityMeasure π] (f : Ω → Ω → ℝ) :
    (Measure.pi fun _ : Fin 2 ↦ π) {Z : Fin 2 → Ω | f (Z 0) (Z 1) = 0} =
      (π.prod π) {p : Ω × Ω | f p.1 p.2 = 0} :=
  (measurePreserving_finTwoArrow π).measure_preimage_equiv {p : Ω × Ω | f p.1 p.2 = 0}

private noncomputable def finCardEmb {V : Type*} {k : ℕ}
    (s : Finset V) (hs : s.card = k) : Fin k ↪ V :=
  ((Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm.toEmbedding).trans
    (Function.Embedding.subtype _)

private theorem perm_finThree_digraph_isAcyclic {V Ω : Type*} [DecidableEq V]
    {X : V → Ω} (P : Ω → Ω → Prop) {s : Finset V} (hs : s.card = 3) (ι : Fin 3 ↪ V)
    (himg : Finset.univ.image ι = s)
    (htr : (⟨fun i j ↦ (⊤ : SimpleGraph (Fin 3)).Adj i j ∧
        P (X (finCardEmb s hs j)) (X (finCardEmb s hs i))⟩ : Digraph (Fin 3)).IsAcyclic) :
    (⟨fun i j ↦ (⊤ : SimpleGraph (Fin 3)).Adj i j ∧
        P (X (ι j)) (X (ι i))⟩ : Digraph (Fin 3)).IsAcyclic := by
  let g : Fin 3 → Fin 3 := fun i ↦
    Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)
      ⟨ι i, himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hg : ∀ i, finCardEmb s hs (g i) = ι i := fun i ↦ by simp [finCardEmb, g]
  have hg_inj : Function.Injective g := fun i j hij ↦
    ι.injective ((hg i).symm.trans ((congrArg (finCardEmb s hs) hij).trans (hg j)))
  refine Digraph.Hom.isAcyclic_of_codomain ⟨g, fun huv ↦ ?_⟩ htr
  dsimp only at *; exact ⟨hg_inj.ne huv.1, by simpa [hg] using huv.2⟩

/-- On a 2-vertex graph, intransitivity probability is bounded by triangle intransitivity. -/
theorem measure_pi_not_isTransitive_card_eq_two {V Ω : Type*} [Fintype V]
    [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π] (hcard : Fintype.card V = 2)
    (G : SimpleGraph V) {f : Ω → Ω → ℝ} (hf : IsSkewSymmetric f)
    (hf_meas : Measurable (Function.uncurry f)) :
    (Measure.pi fun _ : V ↦ π) {X : V → Ω | ¬ IsTransitiveNetwork G X f} ≤
      (Measure.pi fun _ : Fin 3 ↦ π) {Y : Fin 3 → Ω | ¬ IsTransitiveNetwork ⊤ Y f} := by
  let e : Fin 2 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  have hle1 : (Measure.pi fun _ : V ↦ π) {X : V → Ω | ¬ IsTransitiveNetwork G X f} ≤
      (Measure.pi fun _ : Fin 2 ↦ π) {Z : Fin 2 → Ω | f (Z 0) (Z 1) = 0} := by
    refine (measure_mono fun X hnot ↦ ?_).trans
      ((measurePreserving_pi_comp_embedding π e.toEmbedding).measure_preimage_le _)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hnot ⊢
    by_contra hne; exact hnot (isTransitiveNetwork_of_top G
      ((isTransitiveNetwork_top_iff_ne_of_card_eq_two hf e).mpr hne))
  have hsub2 : {Y : Fin 3 → Ω | f (Y 0) (Y 1) = 0} ⊆
      {Y : Fin 3 → Ω | ¬ IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f} := by
    intro Y hz htr; rw [isTransitiveNetwork_iff] at htr
    have h01 : (competitiveDigraph (⊤ : SimpleGraph (Fin 3)) Y f).Adj 0 1 := by
      rw [competitiveDigraph_adj, top_adj]
      exact ⟨by decide, by rw [hf.neg_swap (Y 0) (Y 1), hz, neg_zero]⟩
    have h10 : (competitiveDigraph (⊤ : SimpleGraph (Fin 3)) Y f).Adj 1 0 := by
      rw [competitiveDigraph_adj, top_adj]; exact ⟨by decide, by rw [hz]⟩
    exact htr.not_transGen_symm (Relation.TransGen.single h01) (Relation.TransGen.single h10)
  have hmeas2 : MeasurableSet {Z : Fin 2 → Ω | f (Z 0) (Z 1) = 0} :=
    (measurableSet_singleton 0).preimage
      (measurable_comp_pair hf_meas (measurable_pi_apply 0) (measurable_pi_apply 1))
  have heq2 : (Measure.pi fun _ : Fin 3 ↦ π) {Y : Fin 3 → Ω | f (Y 0) (Y 1) = 0} =
      (Measure.pi fun _ : Fin 2 ↦ π) {Z : Fin 2 → Ω | f (Z 0) (Z 1) = 0} :=
    (measurePreserving_pi_comp_embedding π (Fin.castAddEmb 1)).measure_preimage
      hmeas2.nullMeasurableSet
  exact hle1.trans (heq2.symm.trans_le (measure_mono hsub2))

end MeasurabilityAndProductProjections

section SuppLemma1AndLemma2

private theorem measure_pi_powersetCard_le {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π] (k : ℕ) (S : Set (Fin k → Ω)) :
    (Measure.pi fun _ : V ↦ π)
        (⋃ s ∈ Finset.univ.powersetCard k, {X : V → Ω | ∃ hs : s.card = k,
          (fun i ↦ X (finCardEmb s hs i)) ∈ S}) ≤
      (Nat.choose (Fintype.card V) k : ℝ≥0∞) * (Measure.pi fun _ : Fin k ↦ π) S := by
  classical
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hterm : ∀ s ∈ Finset.univ.powersetCard k,
      (Measure.pi fun _ : V ↦ π) {X : V → Ω | ∃ hs : s.card = k,
        (fun i ↦ X (finCardEmb s hs i)) ∈ S} ≤
        (Measure.pi fun _ : Fin k ↦ π) S := fun s hs_mem ↦ by
    have hs : s.card = k := (Finset.mem_powersetCard.mp hs_mem).2
    have hset : {X : V → Ω | ∃ h' : s.card = k, (fun i ↦ X (finCardEmb s h' i)) ∈ S} =
        (fun (X : V → Ω) (i : Fin k) ↦ X (finCardEmb s hs i)) ⁻¹' S := by
      ext X; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hs, h⟩⟩
    rw [hset]
    exact (measurePreserving_pi_comp_embedding π (finCardEmb s hs)).measure_preimage_le S
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]

/-- **Supplementary Lemma 1** (`main.tex:957-966`): `Pr{G transitive} ≥ Pr{K transitive}`. -/
theorem supp_lemma1_prob_transitive_ge_complete {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    (π : Measure Ω) (G : SimpleGraph V) (f : Ω → Ω → ℝ) :
    (Measure.pi fun _ : V ↦ π) {X | IsTransitiveNetwork (⊤ : SimpleGraph V) X f} ≤
      (Measure.pi fun _ : V ↦ π) {X | IsTransitiveNetwork G X f} :=
  measure_mono fun _ h ↦ isTransitiveNetwork_of_top G h

/-- **Supplementary Lemma 1 (strict variant)**: `Pr{G strictly transitive} ≥
Pr{K strictly transitive}`. -/
theorem supp_lemma1_prob_strictTransitive_ge_complete {V Ω : Type*} [Fintype V]
    [MeasurableSpace Ω] (π : Measure Ω) (G : SimpleGraph V) (f : Ω → Ω → ℝ) :
    (Measure.pi fun _ : V ↦ π) {X | IsStrictTransitiveNetwork (⊤ : SimpleGraph V) X f} ≤
      (Measure.pi fun _ : V ↦ π) {X | IsStrictTransitiveNetwork G X f} :=
  measure_mono fun _ h ↦ isStrictTransitiveNetwork_of_top G h

/-- **Sharp reverse bound for Supplementary Lemma 2** (`main.tex:973-986`):
`Pr{K_V transitive} ≤ Pr{△ transitive}`. -/
theorem supp_lemma2_prob_complete_le_triangle {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π] (ι : Fin 3 ↪ V) (f : Ω → Ω → ℝ) :
    (Measure.pi fun _ : V ↦ π) {X | IsTransitiveNetwork (⊤ : SimpleGraph V) X f} ≤
      (Measure.pi fun _ : Fin 3 ↦ π) {Y | IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f} :=
  (measure_mono fun _ hX ↦ isTransitiveNetwork_top_comp_embedding ι hX).trans
    ((measurePreserving_pi_comp_embedding π ι).measure_preimage_le _)

/-- **Sharp reverse bound for Supplementary Lemma 2 (strict variant)**. -/
theorem supp_lemma2_prob_complete_le_triangle_strict {V Ω : Type*} [Fintype V]
    [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π] (ι : Fin 3 ↪ V)
    (f : Ω → Ω → ℝ) :
    (Measure.pi fun _ : V ↦ π) {X | IsStrictTransitiveNetwork (⊤ : SimpleGraph V) X f} ≤
      (Measure.pi fun _ : Fin 3 ↦ π)
        {Y | IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f} :=
  (measure_mono fun _ hX ↦ isStrictTransitiveNetwork_top_comp_embedding ι hX).trans
    ((measurePreserving_pi_comp_embedding π ι).measure_preimage_le _)

/-- **Repaired union bound for Supplementary Lemma 2**: for `|V| ≥ 3` and skew-symmetric `f`,
`Pr{¬ K_V transitive} ≤ choose |V| 3 * Pr{¬ △ transitive}`. -/
theorem supp_lemma2_union_bound_repair {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π] (hcard : 3 ≤ Fintype.card V) {f : Ω → Ω → ℝ}
    (hf : IsSkewSymmetric f) :
    (Measure.pi fun _ : V ↦ π) {X | ¬ IsTransitiveNetwork (⊤ : SimpleGraph V) X f} ≤
      (Nat.choose (Fintype.card V) 3 : ℝ≥0∞) *
        (Measure.pi fun _ : Fin 3 ↦ π)
          {Y | ¬ IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f} := by
  classical
  have hsub : {X : V → Ω | ¬ IsTransitiveNetwork (⊤ : SimpleGraph V) X f} ⊆
      ⋃ s ∈ Finset.univ.powersetCard 3, {X : V → Ω | ∃ hs : s.card = 3,
        (fun i ↦ X (finCardEmb s hs i)) ∈
          {Y | ¬ IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f}} := by
    intro X hnot
    have hex : ∃ ι : Fin 3 ↪ V, ¬ IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) (X ∘ ι) f := by
      by_contra hall; push Not at hall
      exact hnot ((isTransitiveNetwork_top_iff_triangles hcard hf).mpr hall)
    rcases hex with ⟨ι, hι⟩; let s := Finset.univ.image ι
    have hs : s.card = 3 := by
      rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]
    refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩, hs, fun hns ↦ hι ?_⟩⟩
    rw [isTransitiveNetwork_iff, competitiveDigraph_def] at hns ⊢
    exact perm_finThree_digraph_isAcyclic (fun x y ↦ 0 ≤ f x y) hs ι rfl hns
  exact (measure_mono hsub).trans (measure_pi_powersetCard_le π 3 _)

/-- **Repaired union bound for Supplementary Lemma 2 (strict variant)** with explicit pair-tie
contribution `choose |V| 2 * Pr{f(X₀, X₁) = 0}`. -/
theorem supp_lemma2_union_bound_repair_strict {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π] {f : Ω → Ω → ℝ} (hf : IsSkewSymmetric f) :
    (Measure.pi fun _ : V ↦ π) {X | ¬ IsStrictTransitiveNetwork (⊤ : SimpleGraph V) X f} ≤
      (Nat.choose (Fintype.card V) 3 : ℝ≥0∞) *
        (Measure.pi fun _ : Fin 3 ↦ π)
          {Y | ¬ IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f} +
      (Nat.choose (Fintype.card V) 2 : ℝ≥0∞) * (π.prod π) {p : Ω × Ω | f p.1 p.2 = 0} := by
  classical
  let S3 : Set (Fin 3 → Ω) := {Y | ¬ IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f}
  let S2 : Set (Fin 2 → Ω) := {Z | f (Z 0) (Z 1) = 0}
  let A := ⋃ s ∈ Finset.univ.powersetCard 3,
    {X : V → Ω | ∃ hs : s.card = 3, (fun i ↦ X (finCardEmb s hs i)) ∈ S3}
  let B := ⋃ p ∈ Finset.univ.powersetCard 2,
    {X : V → Ω | ∃ hp : p.card = 2, (fun i ↦ X (finCardEmb p hp i)) ∈ S2}
  have hsub : {X : V → Ω | ¬ IsStrictTransitiveNetwork (⊤ : SimpleGraph V) X f} ⊆ A ∪ B := by
    intro X hnot
    by_cases htie : ∃ u v : V, u ≠ v ∧ f (X u) (X v) = 0
    · right; rcases htie with ⟨u, v, huv, hz⟩
      let p : Finset V := {u, v}; have hp : p.card = 2 := Finset.card_pair huv
      refine Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hp⟩, hp, ?_⟩⟩
      let e := Fintype.equivFinOfCardEq ((Fintype.card_coe p).trans hp)
      obtain ⟨i0, hi0⟩ : ∃ i, e ⟨u, by simp [p]⟩ = i := ⟨_, rfl⟩
      obtain ⟨i1, hi1⟩ : ∃ i, e ⟨v, by simp [p]⟩ = i := ⟨_, rfl⟩
      have hi_ne : i0 ≠ i1 := fun heq ↦
        huv (congrArg Subtype.val (e.injective (hi0.trans (heq.trans hi1.symm))))
      have h01 : finCardEmb p hp i0 = u := by simp [finCardEmb, ← hi0, e]
      have h10 : finCardEmb p hp i1 = v := by simp [finCardEmb, ← hi1, e]
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i0 with rfl | rfl <;>
        rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i1 with rfl | rfl
      · exact absurd rfl hi_ne
      · simp only [S2, Set.mem_ofPred_eq]; rwa [h01, h10]
      · simp only [S2, Set.mem_ofPred_eq]
        rw [h10, h01, hf.neg_swap (X u) (X v), hz, neg_zero]
      · exact absurd rfl hi_ne
    · left; push Not at htie
      have hex : ∃ ι : Fin 3 ↪ V,
          ¬ IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) (X ∘ ι) f := by
        by_contra hall; push Not at hall
        exact hnot ((isStrictTransitiveNetwork_top_iff_triangles hf htie).mpr hall)
      rcases hex with ⟨ι, hι⟩; let s := Finset.univ.image ι
      have hs : s.card = 3 := by
        rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]
      refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩, hs, fun hns ↦ hι ?_⟩⟩
      rw [isStrictTransitiveNetwork_iff, competitiveStrictDigraph_def] at hns ⊢
      exact perm_finThree_digraph_isAcyclic (fun x y ↦ 0 < f x y) hs ι rfl hns
  have hB : (Measure.pi fun _ : V ↦ π) B ≤
      (Nat.choose (Fintype.card V) 2 : ℝ≥0∞) * (π.prod π) {p : Ω × Ω | f p.1 p.2 = 0} := by
    refine (measure_pi_powersetCard_le π 2 S2).trans_eq ?_
    rw [measure_pair_eq_zero_pi_finTwo π f]
  exact (measure_mono hsub).trans ((measure_union_le A B).trans
    (add_le_add (measure_pi_powersetCard_le π 3 S3) hB))

/-- **Repaired union bound for Supplementary Lemma 2 (strict, a.e. no-ties)**. -/
theorem supp_lemma2_union_bound_repair_strict_of_ae_ne_zero {V Ω : Type*} [Fintype V]
    [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π]
    {f : Ω → Ω → ℝ} (hf : IsSkewSymmetric f)
    (hno_tie : (π.prod π) {p : Ω × Ω | f p.1 p.2 = 0} = 0) :
    (Measure.pi fun _ : V ↦ π) {X | ¬ IsStrictTransitiveNetwork (⊤ : SimpleGraph V) X f} ≤
      (Nat.choose (Fintype.card V) 3 : ℝ≥0∞) *
        (Measure.pi fun _ : Fin 3 ↦ π)
          {Y | ¬ IsStrictTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) Y f} := by
  have h := supp_lemma2_union_bound_repair_strict (V := V) π hf
  rwa [hno_tie, mul_zero, add_zero] at h

end SuppLemma1AndLemma2

end Papers.arxiv_2402_06005
