module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diane Castonguay, Elisângela S. Dias,
   Fernanda N. Mesquita, Julliano R. Nascimento, "Computing a 3-role assignment is
   polynomial-time solvable on complementary prisms", arXiv:2402.06068 (v1),
   https://arxiv.org/abs/2402.06068v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06068.Bipartite
public import Papers.arxiv_2402_06068.NonBipartite
public import Papers.arxiv_2402_06068.Complexity

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Structural Characterization and Polynomial-Time Complexity for Complementary Prisms

Completes the characterization of finite simple graphs whose complementary prisms admit a
`3`-role assignment and proves that the `3`-role assignment decision problem on complementary
prisms belongs to `Computability.InP` under standard Lean axioms.

## Main declarations

* `IsForbiddenPrismStructure`: structural graph predicate capturing Conditions 1–5 of the
  complementary-prism obstruction theorem directly via complete graphs, bipartite graphs with
  isolated vertices and complete-bipartite nontrivial components, matchings `copiesK2 t` (`t ≥ 4`),
  multi-component star forests, and `IsTwoStarsGeTwo`.
* `hasKRoleAssignment_three_complementaryPrism_iff`,
  `hasKRoleAssignment_three_complementaryPrism_iff_all`: full structural characterization of when
  `complementaryPrism G` admits a `3`-role assignment.
* `disconnected_isBipartite_of_not_hasKRoleAssignment_three`: every complementary prism on at
  least `4` vertices (`2 ≤ Fintype.card V`) without a `3`-role assignment arises from a
  disconnected bipartite graph `G` or `Gᶜ`.
* `isForbiddenPrismStructure_iff_isForbiddenPrismGraph`: exact equivalence between the structural
  characterization `IsForbiddenPrismStructure` and the first-order degree/neighborhood predicate
  `isForbiddenPrismGraph`.
* `threeRoleComplementaryPrismFinGraphLanguage`,
  `inP_threeRoleComplementaryPrismFinGraphLanguage`: polynomial-time decidability in
  `Computability.InP` of `3`-role assignability on complementary prisms over
  `SimpleGraph.encodeFinGraph`.

## Source correspondence

Corresponds to `prisma_polinimial-dmtcs.tex` (`arXiv:2402.06068v1`,
Section 7: Theorem 7.1 and Theorem 7.2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_06068

open SimpleGraph Computability

/-! ### 1. Structural Forbidden-Graph Predicate and Characterization Theorem -/

section StructuralCharacterization

/-- Structural forbidden-graph predicate capturing Conditions 1–5 characterizing when the
complementary prism `complementaryPrism G` fails to admit a `3`-role assignment (up to taking
complements):
1. `K_n` with `n ≥ 2` (`2 ≤ Fintype.card V ∧ G = ⊤`);
2. finite bipartite graphs on at least `2` vertices with isolated vertices whose nontrivial
   connected components are complete bipartite `K_{n,m}` (`n, m ≥ 1`), excluding `K₁ ⊕g K_{1,m}`
   (`m ≥ 1`);
3. `K_2^t` (`copiesK2 t`) with `t ≥ 4`;
4. star forests with no isolated vertices, at least one vertex of degree at least `2`, and at
   least `3` connected components;
5. `K_{1,m₁} ⊕g K_{1,m₂}` with `m₁, m₂ ≥ 2` (`IsTwoStarsGeTwo G`). -/
@[expose] def IsForbiddenPrismStructure {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  (2 ≤ Fintype.card V ∧ G = ⊤) ∨
  (2 ≤ Fintype.card V ∧ G.IsBipartite ∧ (∃ a : V, G.IsIsolated a) ∧
    EveryNontrivialComponentCompleteBipartite G ∧ ¬ IsIsolatedPlusStar G) ∨
  (∃ t : ℕ, 4 ≤ t ∧ Nonempty (G ≃g copiesK2 t)) ∨
  ((∀ v : V, ¬ G.IsIsolated v) ∧ EveryComponentStar G ∧
    (∃ u : V, 2 ≤ (G.neighborSet u).ncard) ∧
    (∃ C₁ C₂ C₃ : G.ConnectedComponent, C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃)) ∨
  IsTwoStarsGeTwo G

theorem isForbiddenPrismStructure_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsForbiddenPrismStructure G =
      ((2 ≤ Fintype.card V ∧ G = ⊤) ∨
      (2 ≤ Fintype.card V ∧ G.IsBipartite ∧ (∃ a : V, G.IsIsolated a) ∧
        EveryNontrivialComponentCompleteBipartite G ∧ ¬ IsIsolatedPlusStar G) ∨
      (∃ t : ℕ, 4 ≤ t ∧ Nonempty (G ≃g copiesK2 t)) ∨
      ((∀ v : V, ¬ G.IsIsolated v) ∧ EveryComponentStar G ∧
        (∃ u : V, 2 ≤ (G.neighborSet u).ncard) ∧
        (∃ C₁ C₂ C₃ : G.ConnectedComponent, C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃)) ∨
      IsTwoStarsGeTwo G) := rfl

@[simp, grind =]
theorem isForbiddenPrismStructure_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsForbiddenPrismStructure G ↔
      (2 ≤ Fintype.card V ∧ G = ⊤) ∨
      (2 ≤ Fintype.card V ∧ G.IsBipartite ∧ (∃ a : V, G.IsIsolated a) ∧
        EveryNontrivialComponentCompleteBipartite G ∧ ¬ IsIsolatedPlusStar G) ∨
      (∃ t : ℕ, 4 ≤ t ∧ Nonempty (G ≃g copiesK2 t)) ∨
      ((∀ v : V, ¬ G.IsIsolated v) ∧ EveryComponentStar G ∧
        (∃ u : V, 2 ≤ (G.neighborSet u).ncard) ∧
        (∃ C₁ C₂ C₃ : G.ConnectedComponent, C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃)) ∨
      IsTwoStarsGeTwo G := Iff.rfl

/-- Under `2 ≤ Fintype.card V`, `IsForbiddenPrismStructure G` simplifies directly to the five
clauses without repeating the cardinality lower bound in clause 2. -/
theorem isForbiddenPrismStructure_iff_of_two_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : 2 ≤ Fintype.card V) :
    IsForbiddenPrismStructure G ↔
      G = ⊤ ∨
      (G.IsBipartite ∧ (∃ a : V, G.IsIsolated a) ∧
        EveryNontrivialComponentCompleteBipartite G ∧ ¬ IsIsolatedPlusStar G) ∨
      (∃ t : ℕ, 4 ≤ t ∧ Nonempty (G ≃g copiesK2 t)) ∨
      ((∀ v : V, ¬ G.IsIsolated v) ∧ EveryComponentStar G ∧
        (∃ u : V, 2 ≤ (G.neighborSet u).ncard) ∧
        (∃ C₁ C₂ C₃ : G.ConnectedComponent, C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃)) ∨
      IsTwoStarsGeTwo G := by
  rw [isForbiddenPrismStructure_iff, and_iff_right hcard, and_iff_right hcard]

/-- Every graph satisfying `IsForbiddenPrismStructure` has at least `2` vertices. -/
theorem two_le_card_of_isForbiddenPrismStructure {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : IsForbiddenPrismStructure G) : 2 ≤ Fintype.card V := by
  classical
  rcases h with ⟨hcard, _⟩ | ⟨hcard, _⟩ | ⟨t, ht, ⟨e⟩⟩ | ⟨_, _, ⟨u, hu⟩, _⟩ |
    ⟨m₁, m₂, hm₁, hm₂, ⟨e⟩⟩
  · exact hcard
  · exact hcard
  · have hc : Fintype.card V = t * 2 := by
      simpa [Fintype.card_prod] using Fintype.card_congr e.toEquiv
    omega
  · rw [ncard_neighborSet_eq_degree] at hu
    have hlt : G.degree u < Fintype.card V := G.degree_lt_card_verts u
    omega
  · have hc : Fintype.card V = 1 + m₁ + (1 + m₂) := by
      simpa [Fintype.card_sum] using Fintype.card_congr e.toEquiv
    omega

private lemma neighborSet_eq_of_adj_adj {V : Type*} {G : SimpleGraph V}
    (hcomp : EveryNontrivialComponentCompleteBipartite G)
    {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) :
    G.neighborSet y = G.neighborSet z := by
  have hsub : ∀ {a b : V}, G.Adj x a → G.Adj x b → G.neighborSet a ⊆ G.neighborSet b := by
    intro a b hxa hxb t hat
    let C := G.connectedComponentMk x
    have hx : x ∈ C := ConnectedComponent.connectedComponentMk_mem
    have ha : a ∈ C := C.mem_supp_of_adj_mem_supp hx hxa
    have hb : b ∈ C := C.mem_supp_of_adj_mem_supp hx hxb
    have ht : t ∈ C := C.mem_supp_of_adj_mem_supp ha hat
    have hnt : Nontrivial C :=
      ⟨⟨x, hx⟩, ⟨a, ha⟩, fun h ↦ G.ne_of_adj hxa (congrArg Subtype.val h)⟩
    obtain ⟨n, m, _, _, ⟨e⟩⟩ := everyNontrivialComponentCompleteBipartite_iff.mp hcomp C hnt
    have h1 := e.map_adj_iff.mpr (show C.toSimpleGraph.Adj ⟨x, hx⟩ ⟨a, ha⟩ from hxa)
    have h2 := e.map_adj_iff.mpr (show C.toSimpleGraph.Adj ⟨x, hx⟩ ⟨b, hb⟩ from hxb)
    have h3 := e.map_adj_iff.mpr (show C.toSimpleGraph.Adj ⟨a, ha⟩ ⟨t, ht⟩ from hat)
    have h4 : (completeBipartiteGraph (Fin n) (Fin m)).Adj (e ⟨b, hb⟩) (e ⟨t, ht⟩) := by
      rcases ex : e ⟨x, hx⟩ with ix | ix <;> rcases ea : e ⟨a, ha⟩ with ia | ia <;>
        rcases eb : e ⟨b, hb⟩ with ib | ib <;> rcases et : e ⟨t, ht⟩ with it | it <;>
        simp_all [completeBipartiteGraph_adj]
    exact e.map_adj_iff.mp h4
  exact Set.Subset.antisymm (hsub hxy hxz) (hsub hxz hxy)

private lemma isBipartite_of_everyNontrivialComponentCompleteBipartite {V : Type*}
    {G : SimpleGraph V} (hcomp : EveryNontrivialComponentCompleteBipartite G) :
    G.IsBipartite :=
  isBipartite_of_adj_four_iff G fun _ _ _ y huv hxv ↦ by
    have hN := neighborSet_eq_of_adj_adj hcomp hxv.symm huv.symm
    exact Set.ext_iff.mp hN y

private lemma isBipartite_copiesK2 (t : ℕ) : (copiesK2 t).IsBipartite :=
  ⟨⟨Prod.snd, fun huv ↦ huv.2⟩⟩

private lemma isBipartite_of_everyComponentStar {V : Type*} {G : SimpleGraph V}
    (hstars : EveryComponentStar G) : G.IsBipartite :=
  isBipartite_of_everyNontrivialComponentCompleteBipartite <|
    everyNontrivialComponentCompleteBipartite_iff.mpr fun C _ ↦
      (everyComponentStar_iff.mp hstars C).isCompleteBipartiteGraph

private lemma isBipartite_of_isTwoStarsGeTwo {V : Type*} {G : SimpleGraph V}
    (h : IsTwoStarsGeTwo G) : G.IsBipartite := by
  obtain ⟨m₁, m₂, _, _, ⟨e⟩⟩ := isTwoStarsGeTwo_iff.mp h
  let col : (Fin 1 ⊕ Fin m₁) ⊕ (Fin 1 ⊕ Fin m₂) → Fin 2 :=
    Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))
  refine ⟨⟨col ∘ e, fun {u v} huv ↦ ?_⟩⟩
  have hadj := e.map_adj_iff.mpr huv
  rcases eu : e u with (i | j) | (i | j) <;> rcases ev : e v with (i' | j') | (i' | j') <;>
    simp_all [col]

/-- No graph satisfying `IsForbiddenPrismStructure` admits a `3`-role assignment on its
complementary prism. -/
theorem not_hasKRoleAssignment_three_of_isForbiddenPrismStructure {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : IsForbiddenPrismStructure G) :
    ¬ HasKRoleAssignment (complementaryPrism G) 3 := by
  have hcard := two_le_card_of_isForbiddenPrismStructure h
  rcases h with ⟨_, rfl⟩ | ⟨_, hbip, hiso, hcomp, hnis⟩ | ⟨t, ht, ⟨e⟩⟩ |
    ⟨hnoiso, hstars, hu, h3⟩ | htwo
  · exact not_hasKRoleAssignment_three_complete hcard
  · exact fun h3r ↦ (hasKRoleAssignment_three_bipartite_iff G hbip hcard).mp h3r
      (isForbiddenBipartitePrismGraph_iff.mpr (Or.inr (Or.inl ⟨hiso, hcomp, hnis⟩)))
  · have hbip : G.IsBipartite :=
      let ⟨c⟩ := isBipartite_copiesK2 t; ⟨c.comp ⟨e, fun h ↦ e.map_adj_iff.mpr h⟩⟩
    exact fun h3r ↦ (hasKRoleAssignment_three_bipartite_iff G hbip hcard).mp h3r
      (isForbiddenBipartitePrismGraph_iff.mpr (Or.inr (Or.inr (Or.inl ⟨t, ht, ⟨e⟩⟩))))
  · exact fun h3r ↦
      (hasKRoleAssignment_three_bipartite_iff G (isBipartite_of_everyComponentStar hstars)
        hcard).mp h3r
      (isForbiddenBipartitePrismGraph_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨hnoiso, hstars, hu, h3⟩)))))
  · exact fun h3r ↦
      (hasKRoleAssignment_three_bipartite_iff G (isBipartite_of_isTwoStarsGeTwo htwo)
        hcard).mp h3r
      (isForbiddenBipartitePrismGraph_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr htwo)))))

private lemma hasKRoleAssignment_three_of_bipartite_not_forbidden {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) (hcard : 2 ≤ Fintype.card V)
    (hnG : ¬ IsForbiddenPrismStructure G) (hnGc : ¬ IsForbiddenPrismStructure Gᶜ) :
    HasKRoleAssignment (complementaryPrism G) 3 := by
  refine (hasKRoleAssignment_three_bipartite_iff G hbip hcard).mpr fun hforb ↦ ?_
  rcases isForbiddenBipartitePrismGraph_iff.mp hforb with
    (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨hiso, hcomp, hnis⟩ | h3 | h4 | h5
  · exact hnG (Or.inl ⟨hcard, rfl⟩)
  · exact hnGc (Or.inl ⟨hcard, compl_bot⟩)
  · exact hnG (Or.inr (Or.inl ⟨hcard, hbip, hiso, hcomp, hnis⟩))
  · exact hnG (Or.inr (Or.inr (Or.inl h3)))
  · exact hnG (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · exact hnG (Or.inr (Or.inr (Or.inr (Or.inr h5))))

/-- For any finite simple graph `G` on at least `2` vertices, its complementary prism
`complementaryPrism G` admits a `3`-role assignment if and only if neither `G` nor `Gᶜ` satisfies
`IsForbiddenPrismStructure`. -/
theorem hasKRoleAssignment_three_complementaryPrism_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V) :
    HasKRoleAssignment (complementaryPrism G) 3 ↔
      ¬ IsForbiddenPrismStructure G ∧ ¬ IsForbiddenPrismStructure Gᶜ := by
  constructor
  · intro h3
    exact ⟨fun hG ↦ not_hasKRoleAssignment_three_of_isForbiddenPrismStructure hG h3,
      fun hGc ↦ not_hasKRoleAssignment_three_of_isForbiddenPrismStructure hGc
        ((hasKRoleAssignment_compl_prism_iff G 3).mpr h3)⟩
  · rintro ⟨hnG, hnGc⟩
    by_cases hbip : G.IsBipartite
    · exact hasKRoleAssignment_three_of_bipartite_not_forbidden hbip hcard hnG hnGc
    · by_cases hcbip : Gᶜ.IsBipartite
      · exact (hasKRoleAssignment_compl_prism_iff G 3).mp
          (hasKRoleAssignment_three_of_bipartite_not_forbidden hcbip hcard hnGc
            (by simpa only [compl_compl] using hnG))
      · exact hasKRoleAssignment_three_of_not_isBipartite_and_not_compl_isBipartite G hbip hcbip

/-- Unrestricted-cardinality characterization of `3`-role assignability for complementary prisms of
arbitrary finite simple graphs. -/
theorem hasKRoleAssignment_three_complementaryPrism_iff_all {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    HasKRoleAssignment (complementaryPrism G) 3 ↔
      2 ≤ Fintype.card V ∧ ¬ IsForbiddenPrismStructure G ∧ ¬ IsForbiddenPrismStructure Gᶜ := by
  by_cases hcard : 2 ≤ Fintype.card V
  · rw [hasKRoleAssignment_three_complementaryPrism_iff G hcard]
    exact ⟨fun h ↦ ⟨hcard, h⟩, And.right⟩
  · exact ⟨fun h3 ↦ absurd h3 (not_hasKRoleAssignment_three_of_card_le_one G (by omega)),
      fun ⟨hc, _⟩ ↦ absurd hc hcard⟩

private lemma disconnected_bipartite_or_compl_of_forbidden {V : Type*} [Fintype V]
    {H : SimpleGraph V} (h : IsForbiddenPrismStructure H) :
    (H.IsBipartite ∧ ¬ H.Connected) ∨ (Hᶜ.IsBipartite ∧ ¬ Hᶜ.Connected) := by
  have hcard := two_le_card_of_isForbiddenPrismStructure h
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases h with ⟨_, rfl⟩ | ⟨_, hbip, ⟨a, ha⟩, _⟩ | ⟨t, ht, ⟨e⟩⟩ |
    ⟨_, hstars, _, C₁, C₂, _, h12, _⟩ | htwo
  · right
    rw [compl_top]
    refine ⟨⟨⟨fun _ ↦ 0, fun h ↦ False.elim h⟩⟩, fun hconn ↦ ?_⟩
    obtain ⟨x, y, hxy⟩ := hnt
    exact hxy (SimpleGraph.reachable_bot.mp (hconn.preconnected x y))
  · exact Or.inl ⟨hbip, fun hconn ↦ hconn.preconnected.not_isIsolated a ha⟩
  · refine Or.inl ⟨let ⟨c⟩ := isBipartite_copiesK2 t
      ⟨c.comp ⟨e, fun h ↦ e.map_adj_iff.mpr h⟩⟩, fun hconn ↦ ?_⟩
    let u₀ : Fin t × Fin 2 := (⟨0, by omega⟩, 0)
    let u₁ : Fin t × Fin 2 := (⟨1, by omega⟩, 0)
    obtain ⟨w⟩ := hconn.preconnected (e.symm u₀) (e.symm u₁)
    have hwalk : ∀ {a b : Fin t × Fin 2}, (copiesK2 t).Walk a b → a.1 = b.1 := by
      intro a b q; induction q with
      | nil => rfl
      | @cons x y z hxy _ ih => exact hxy.1.trans ih
    have heq := hwalk (w.map e.toHom)
    simp [u₀, u₁] at heq
  · refine Or.inl ⟨isBipartite_of_everyComponentStar hstars, fun hconn ↦ h12 ?_⟩
    obtain ⟨x, rfl⟩ := C₁.exists_rep
    obtain ⟨y, rfl⟩ := C₂.exists_rep
    exact ConnectedComponent.eq.mpr (hconn.preconnected x y)
  · refine Or.inl ⟨isBipartite_of_isTwoStarsGeTwo htwo, fun hconn ↦ ?_⟩
    obtain ⟨m₁, m₂, _, _, ⟨e⟩⟩ := isTwoStarsGeTwo_iff.mp htwo
    let x₀ : (Fin 1 ⊕ Fin m₁) ⊕ (Fin 1 ⊕ Fin m₂) := .inl (.inl 0)
    let y₀ : (Fin 1 ⊕ Fin m₁) ⊕ (Fin 1 ⊕ Fin m₂) := .inr (.inl 0)
    obtain ⟨w⟩ := hconn.preconnected (e.symm x₀) (e.symm y₀)
    have hleft : ∀ {a b : (Fin 1 ⊕ Fin m₁) ⊕ (Fin 1 ⊕ Fin m₂)},
        (completeBipartiteGraph (Fin 1) (Fin m₁) ⊕g
          completeBipartiteGraph (Fin 1) (Fin m₂)).Walk a b →
        (∃ z, a = .inl z) → ∃ z, b = .inl z := by
      intro a b q; induction q with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        rintro ⟨lx, rfl⟩
        rcases y with ly | ry
        · exact ih ⟨ly, rfl⟩
        · exact absurd hxy (not_adj_sum_inl_inr lx ry)
    obtain ⟨_, hbad⟩ := hleft (w.map e.toHom) ⟨.inl 0, by simp [x₀]⟩
    simp [y₀] at hbad

/-- Every complementary prism on at least `4` vertices (`2 ≤ Fintype.card V`) that fails to admit
a `3`-role assignment arises from a disconnected bipartite graph `G` or `Gᶜ`. -/
theorem disconnected_isBipartite_of_not_hasKRoleAssignment_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V)
    (hnot : ¬ HasKRoleAssignment (complementaryPrism G) 3) :
    (G.IsBipartite ∧ ¬ G.Connected) ∨ (Gᶜ.IsBipartite ∧ ¬ Gᶜ.Connected) := by
  rw [hasKRoleAssignment_three_complementaryPrism_iff G hcard, not_and_or, not_not, not_not]
    at hnot
  rcases hnot with hG | hGc
  · exact disconnected_bipartite_or_compl_of_forbidden hG
  · rcases disconnected_bipartite_or_compl_of_forbidden hGc with h1 | h2
    · exact Or.inr h1
    · rw [compl_compl] at h2; exact Or.inl h2

end StructuralCharacterization

/-! ### 2. Equivalence of `IsForbiddenPrismStructure` and `isForbiddenPrismGraph` -/

section PredicateEquivalence

private lemma eq_top_iff_forall_ne_adj {V : Type*} (G : SimpleGraph V) :
    G = ⊤ ↔ ∀ u v : V, u ≠ v → G.Adj u v :=
  ⟨fun h u v huv ↦ h ▸ huv, fun h ↦ by ext u v; exact ⟨fun hadj ↦ G.ne_of_adj hadj, h u v⟩⟩

private lemma isIsolated_iff_degree_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : G.IsIsolated u ↔ G.degree u = 0 := by
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact forall_congr' fun v ↦ by simp [mem_neighborFinset]

private lemma fin2_eq_of_ne {a b c : Fin 2} (hab : a ≠ c) (hbc : b ≠ c) : a = b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma everyNontrivialComponentCompleteBipartite_iff_twin {V : Type*} [Finite V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) :
    EveryNontrivialComponentCompleteBipartite G ↔
      ∀ u v x y : V, G.Adj u v → G.Adj x v → (G.Adj x y ↔ G.Adj u y) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  constructor
  · intro hcomp u v x y huv hxv
    exact Set.ext_iff.mp (neighborSet_eq_of_adj_adj hcomp hxv.symm huv.symm) y
  · intro htwin
    obtain ⟨col⟩ := hbip
    rw [everyNontrivialComponentCompleteBipartite_iff]
    intro C hnt
    obtain ⟨a₀, b₀, hab₀⟩ := hnt
    have hne₀ : a₀.1 ≠ b₀.1 := fun h ↦ hab₀ (Subtype.ext h)
    obtain ⟨w₀⟩ := C.reachable_of_mem_supp a₀.2 b₀.2
    have hfirst : ∀ {x y : V}, G.Walk x y → x ≠ y → ∃ v₀ : V, G.Adj x v₀ := by
      intro x y q hne
      cases q with
      | nil => exact absurd rfl hne
      | @cons _ v _ hxv _ => exact ⟨v, hxv⟩
    obtain ⟨v₀, huv₀⟩ := hfirst w₀ hne₀
    let u₀ : V := a₀.1
    have hu₀ : u₀ ∈ C := a₀.2
    have hv₀ : v₀ ∈ C := C.mem_supp_of_adj_mem_supp hu₀ huv₀
    let c₀ : Fin 2 := col u₀
    have hwalk : ∀ {z w : V}, G.Walk z w → w = u₀ →
        (col z = c₀ → ∀ y : V, G.Adj z y ↔ G.Adj u₀ y) ∧
        (col z ≠ c₀ → ∀ y : V, G.Adj z y ↔ G.Adj v₀ y) := by
      intro z w q; induction q with
      | nil =>
        rintro rfl
        exact ⟨fun _ _ ↦ Iff.rfl, fun h ↦ absurd rfl h⟩
      | @cons z x w hzx _ ih =>
        intro hw
        obtain ⟨ih1, ih2⟩ := ih hw
        refine ⟨fun hz y ↦ ?_, fun hz y ↦ ?_⟩
        · have hx : col x ≠ c₀ := hz ▸ (col.valid hzx).symm
          have hxv₀ : G.Adj z v₀ := ((ih2 hx z).mp hzx.symm).symm
          exact htwin u₀ v₀ z y huv₀ hxv₀
        · have hx : col x = c₀ := fin2_eq_of_ne (col.valid hzx).symm hz.symm
          have hxu₀ : G.Adj z u₀ := ((ih1 hx z).mp hzx.symm).symm
          exact htwin v₀ u₀ z y huv₀.symm hxu₀
    let A := {x : C // col x.1 = c₀}
    let B := {x : C // col x.1 ≠ c₀}
    let n := Fintype.card A
    let m := Fintype.card B
    have hn : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨⟨⟨u₀, hu₀⟩, rfl⟩⟩
    have hm : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨⟨⟨v₀, hv₀⟩, col.valid huv₀.symm⟩⟩
    let eqv : Fin n ⊕ Fin m ≃ C :=
      ((Fintype.equivFin A).symm.sumCongr (Fintype.equivFin B).symm).trans
        (Equiv.sumCompl (fun x : C ↦ col x.1 = c₀))
    have hiso : completeBipartiteGraph (Fin n) (Fin m) ≃g C.toSimpleGraph :=
      { toEquiv := eqv
        map_rel_iff' := fun {p q} ↦ by
          rcases p with i | j <;> rcases q with i' | j'
          · let ai := (Fintype.equivFin A).symm i
            let ai' := (Fintype.equivFin A).symm i'
            change G.Adj ai.1.1 ai'.1.1 ↔ (completeBipartiteGraph (Fin n) (Fin m)).Adj
              (.inl i) (.inl i')
            exact ⟨fun hadj ↦ False.elim (col.valid hadj (ai.2.trans ai'.2.symm)),
              fun h ↦ by simp at h⟩
          · let ai := (Fintype.equivFin A).symm i
            let bj := (Fintype.equivFin B).symm j'
            change G.Adj ai.1.1 bj.1.1 ↔ (completeBipartiteGraph (Fin n) (Fin m)).Adj
              (.inl i) (.inr j')
            refine ⟨fun _ ↦ by simp, fun _ ↦ ?_⟩
            obtain ⟨qa⟩ := C.reachable_of_mem_supp ai.1.2 hu₀
            obtain ⟨qb⟩ := C.reachable_of_mem_supp bj.1.2 hu₀
            have ha := (hwalk qa rfl).1 ai.2 bj.1.1
            have hb := (hwalk qb rfl).2 bj.2 u₀
            exact ha.mpr (hb.mpr huv₀.symm).symm
          · let bj := (Fintype.equivFin B).symm j
            let ai := (Fintype.equivFin A).symm i'
            change G.Adj bj.1.1 ai.1.1 ↔ (completeBipartiteGraph (Fin n) (Fin m)).Adj
              (.inr j) (.inl i')
            refine ⟨fun _ ↦ by simp, fun _ ↦ ?_⟩
            obtain ⟨qa⟩ := C.reachable_of_mem_supp ai.1.2 hu₀
            obtain ⟨qb⟩ := C.reachable_of_mem_supp bj.1.2 hu₀
            have ha := (hwalk qa rfl).1 ai.2 bj.1.1
            have hb := (hwalk qb rfl).2 bj.2 u₀
            exact (ha.mpr (hb.mpr huv₀.symm).symm).symm
          · let bj := (Fintype.equivFin B).symm j
            let bj' := (Fintype.equivFin B).symm j'
            change G.Adj bj.1.1 bj'.1.1 ↔ (completeBipartiteGraph (Fin n) (Fin m)).Adj
              (.inr j) (.inr j')
            exact ⟨fun hadj ↦ False.elim (col.valid hadj (fin2_eq_of_ne bj.2 bj'.2)),
              fun h ↦ by simp at h⟩ }
    exact isCompleteBipartiteGraph_iff.mpr ⟨n, m, hn, hm, ⟨hiso.symm⟩⟩

private lemma isIsolatedPlusStar_iff_degree_sum {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (hiso : ∃ a : V, G.IsIsolated a) :
    IsIsolatedPlusStar G ↔
      3 ≤ Fintype.card V ∧ ∃ u : V, 1 ≤ G.degree u ∧ G.degree u + 2 = Fintype.card V := by
  classical
  constructor
  · intro h
    obtain ⟨m, hm, ⟨e⟩⟩ := isIsolatedPlusStar_iff.mp h
    have hcard : Fintype.card V = m + 2 := by
      have hc := Fintype.card_congr e.toEquiv
      simp only [Fintype.card_sum, Fintype.card_fin] at hc
      omega
    let u : V := e.symm (.inr (.inl 0))
    have hdeg : G.degree u = m := by
      rw [← card_neighborFinset_eq_degree]
      have hbij : (G.neighborFinset u).card = (Finset.univ : Finset (Fin m)).card :=
        (Finset.card_bij (fun j _ ↦ e.symm (.inr (.inr j)))
          (fun j _ ↦ (mem_neighborFinset G u _).mpr
            (e.symm.map_adj_iff.mpr (sum_adj_inr.mpr (by simp))))
          (fun _ _ _ _ h ↦ Sum.inr_injective (Sum.inr_injective (e.symm.injective h)))
          (fun v hv ↦ by
            have hadj : (completeGraph (Fin 1) ⊕g completeBipartiteGraph (Fin 1) (Fin m)).Adj
                (e u) (e v) := e.map_adj_iff.mpr ((mem_neighborFinset G u v).mp hv)
            have heu : e u = .inr (.inl 0) := e.apply_symm_apply _
            rw [heu] at hadj
            rcases hev : e v with x | (y | j)
            · rw [hev] at hadj; exact absurd hadj.symm (not_adj_sum_inl_inr _ _)
            · rw [hev, sum_adj_inr] at hadj; simp at hadj
            · exact ⟨j, Finset.mem_univ j, by rw [← hev, e.symm_apply_apply]⟩)).symm
      simpa using hbij
    exact ⟨by omega, u, by omega, by omega⟩
  · rintro ⟨_, u, hu1, hu2⟩
    obtain ⟨a, ha⟩ := hiso
    obtain ⟨col⟩ := hbip
    let m := G.degree u
    have hau : a ≠ u := fun h ↦ by
      have h0 : G.degree a = 0 := (isIsolated_iff_degree_eq_zero G a).mp ha
      rw [h] at h0; omega
    let eN : Fin m ≃ {x : V // x ∈ G.neighborFinset u} :=
      (Fintype.equivFinOfCardEq
        ((Fintype.card_coe (G.neighborFinset u)).trans
          (card_neighborFinset_eq_degree G u))).symm
    let f : Fin 1 ⊕ (Fin 1 ⊕ Fin m) → V
      | .inl _ => a
      | .inr (.inl _) => u
      | .inr (.inr j) => (eN j).1
    have hinj : Function.Injective f := by
      rintro (i₁ | (i₁ | j₁)) (i₂ | (i₂ | j₂)) h <;> dsimp only [f] at h
      · exact congrArg Sum.inl (Subsingleton.elim i₁ i₂)
      · exact absurd h hau
      · have hadj := (mem_neighborFinset G u _).mp (eN j₂).2
        rw [← h] at hadj
        exact absurd hadj.symm (ha u)
      · exact absurd h.symm hau
      · exact congrArg (Sum.inr ∘ Sum.inl) (Subsingleton.elim i₁ i₂)
      · have hmem := (eN j₂).2
        rw [← h] at hmem
        exact absurd hmem (G.notMem_neighborFinset_self u)
      · have hadj := (mem_neighborFinset G u _).mp (eN j₁).2
        rw [h] at hadj
        exact absurd hadj.symm (ha u)
      · have hmem := (eN j₁).2
        rw [h] at hmem
        exact absurd hmem (G.notMem_neighborFinset_self u)
      · exact congrArg (Sum.inr ∘ Sum.inr) (eN.injective (Subtype.ext h))
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
    let isoInv : completeGraph (Fin 1) ⊕g completeBipartiteGraph (Fin 1) (Fin m) ≃g G :=
      { toEquiv := Equiv.ofBijective f hbij
        map_rel_iff' := fun {p q} ↦ by
          change G.Adj (f p) (f q) ↔ _
          rcases p with i₁ | (i₁ | j₁) <;> rcases q with i₂ | (i₂ | j₂)
          · have : i₁ = i₂ := Subsingleton.elim i₁ i₂; subst this; simp [f]
          · exact ⟨fun h ↦ absurd h (ha u), fun h ↦ absurd h (not_adj_sum_inl_inr _ _)⟩
          · exact ⟨fun h ↦ absurd h (ha (eN j₂).1),
              fun h ↦ absurd h (not_adj_sum_inl_inr _ _)⟩
          · exact ⟨fun h ↦ absurd h.symm (ha u),
              fun h ↦ absurd h.symm (not_adj_sum_inl_inr _ _)⟩
          · have : i₁ = i₂ := Subsingleton.elim i₁ i₂; subst this; simp [f]
          · refine ⟨fun _ ↦ sum_adj_inr.mpr (by simp),
              fun _ ↦ (mem_neighborFinset G u _).mp (eN j₂).2⟩
          · exact ⟨fun h ↦ absurd h.symm (ha (eN j₁).1),
              fun h ↦ absurd h.symm (not_adj_sum_inl_inr _ _)⟩
          · refine ⟨fun _ ↦ sum_adj_inr.mpr (by simp),
              fun _ ↦ ((mem_neighborFinset G u _).mp (eN j₁).2).symm⟩
          · refine ⟨fun hadj ↦ ?_, fun h ↦ by rw [sum_adj_inr] at h; simp at h⟩
            have h1 := (mem_neighborFinset G u _).mp (eN j₁).2
            have h2 := (mem_neighborFinset G u _).mp (eN j₂).2
            exact False.elim
              (col.valid hadj (fin2_eq_of_ne (col.valid h1).symm (col.valid h2).symm)) }
    exact isIsolatedPlusStar_iff.mpr ⟨m, hu1, ⟨isoInv.symm⟩⟩

private lemma degree_toSimpleGraph_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.ConnectedComponent) [Fintype C]
    [DecidableRel C.toSimpleGraph.Adj] (x : C) :
    C.toSimpleGraph.degree x = G.degree x.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ ↦ y.1)
    (fun y hy ↦ (mem_neighborFinset G x.1 y.1).mpr
      ((mem_neighborFinset C.toSimpleGraph x y).mp hy))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ?_)
  have hadj := (mem_neighborFinset G x.1 v).mp hv
  exact ⟨⟨v, C.mem_supp_of_adj_mem_supp x.2 hadj⟩,
    (mem_neighborFinset C.toSimpleGraph x _).mpr hadj, rfl⟩

private lemma degree_starGraph_center {α : Type*} [Fintype α] (r : α)
    [DecidableRel (starGraph r).Adj] :
    (starGraph r).degree r = Fintype.card α - 1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have heq : (starGraph r).neighborFinset r = Finset.univ.erase r := by
    ext x; simp [mem_neighborFinset, starGraph_adj, eq_comm]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

private lemma degree_starGraph_leaf {α : Type*} [Fintype α] {r x : α}
    (hxr : x ≠ r) [DecidableRel (starGraph r).Adj] :
    (starGraph r).degree x = 1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have heq : (starGraph r).neighborFinset x = {r} := by
    ext y
    simp only [mem_neighborFinset, starGraph_adj, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h.resolve_left hxr, fun hy ↦ ⟨by rintro rfl; exact hxr hy, Or.inr hy⟩⟩
  rw [heq, Finset.card_singleton]

private lemma everyComponentStar_iff_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    EveryComponentStar G ↔
      (∀ u : V, 1 ≤ G.degree u) ∧
      (∀ u v : V, G.Adj u v → G.degree u = 1 ∨ G.degree v = 1) := by
  classical
  constructor
  · intro hstars
    have hcomp_deg : ∀ (C : G.ConnectedComponent),
        ∃ r : C, 2 ≤ Fintype.card C ∧ C.toSimpleGraph = starGraph r := fun C ↦ by
      obtain ⟨hnt, r, hr⟩ :=
        isStarGraph_iff_exists_eq_starGraph.mp (everyComponentStar_iff.mp hstars C)
      exact ⟨r, Fintype.one_lt_card_iff_nontrivial.mpr hnt, hr⟩
    refine ⟨fun u ↦ ?_, fun u v huv ↦ ?_⟩
    · let C := G.connectedComponentMk u
      let uC : C := ⟨u, ConnectedComponent.connectedComponentMk_mem⟩
      obtain ⟨r, hcardC, hr⟩ := hcomp_deg C
      have hd := degree_toSimpleGraph_eq G C uC
      rw [← hd]
      have hds : C.toSimpleGraph.degree uC = (starGraph r).degree uC := by
        simp only [← card_neighborFinset_eq_degree]; congr 1; ext z; simp [hr]
      rw [hds]
      by_cases hur : uC = r
      · subst hur; rw [degree_starGraph_center]; omega
      · rw [degree_starGraph_leaf hur]
    · let C := G.connectedComponentMk u
      have hu : u ∈ C := ConnectedComponent.connectedComponentMk_mem
      have hv : v ∈ C := C.mem_supp_of_adj_mem_supp hu huv
      let uC : C := ⟨u, hu⟩
      let vC : C := ⟨v, hv⟩
      obtain ⟨r, _, hr⟩ := hcomp_deg C
      have hadj_star : (starGraph r).Adj uC vC := hr ▸ huv
      have hdeg_eq : ∀ z : C, G.degree z.1 = (starGraph r).degree z := fun z ↦ by
        rw [← degree_toSimpleGraph_eq G C z]
        simp only [← card_neighborFinset_eq_degree]; congr 1; ext w; simp [hr]
      rcases starGraph_adj.mp hadj_star with ⟨hne, hur | hvr⟩
      · right; rw [hdeg_eq vC, degree_starGraph_leaf (hur ▸ hne.symm)]
      · left; rw [hdeg_eq uC, degree_starGraph_leaf (hvr ▸ hne)]
  · rintro ⟨hdeg1, hedg⟩
    rw [everyComponentStar_iff]
    intro C
    rw [isStarGraph_iff_exists_eq_starGraph]
    obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
    have hpos : 0 < (G.neighborFinset x₀).card := by
      rw [card_neighborFinset_eq_degree]; exact hdeg1 x₀
    obtain ⟨y₀, hy₀_mem⟩ := Finset.card_pos.mp hpos
    have hxy₀ : G.Adj x₀ y₀ := (mem_neighborFinset G x₀ y₀).mp hy₀_mem
    have hy₀ : y₀ ∈ C := C.mem_supp_of_adj_mem_supp hx₀ hxy₀
    have hnt : Nontrivial C :=
      ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, fun h ↦ G.ne_of_adj hxy₀ (congrArg Subtype.val h)⟩
    have huniq_of_deg1 : ∀ {a b c : V}, G.degree a = 1 → G.Adj a b → G.Adj a c → b = c := by
      intro a b c hda hab hac
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_one] at hda
      obtain ⟨w, hw⟩ := hda
      have hb : b = w := Finset.mem_singleton.mp (hw ▸ (mem_neighborFinset G a b).mpr hab)
      have hc : c = w := Finset.mem_singleton.mp (hw ▸ (mem_neighborFinset G a c).mpr hac)
      exact hb.trans hc.symm
    refine ⟨hnt, ?_⟩
    by_cases hex2 : ∃ r : C, 2 ≤ G.degree r.1
    · obtain ⟨r, hr2⟩ := hex2
      have hwalk : ∀ {z w : V}, G.Walk z w → w = r.1 → z = r.1 ∨ G.Adj r.1 z := by
        intro z w q; induction q with
        | nil => intro hw; exact Or.inl hw
        | @cons z a w hza _ ih =>
          intro hw
          rcases ih hw with rfl | hra
          · exact Or.inr hza.symm
          · have hda : G.degree a = 1 :=
              (hedg r.1 a hra).resolve_left (by omega)
            exact Or.inl (huniq_of_deg1 hda hza.symm hra.symm)
      refine ⟨r, ?_⟩
      ext x y
      change G.Adj x.1 y.1 ↔ (starGraph r).Adj x y
      rw [starGraph_adj]
      constructor
      · intro hxy
        refine ⟨fun h ↦ G.ne_of_adj hxy (congrArg Subtype.val h), ?_⟩
        by_contra hnr; push Not at hnr
        obtain ⟨qx⟩ := C.reachable_of_mem_supp x.2 r.2
        have hrx : G.Adj r.1 x.1 :=
          (hwalk qx rfl).resolve_left (fun h ↦ hnr.1 (Subtype.ext h))
        have hdx : G.degree x.1 = 1 := (hedg r.1 x.1 hrx).resolve_left (by omega)
        exact hnr.2 (Subtype.ext (huniq_of_deg1 hdx hxy hrx.symm))
      · rintro ⟨hne, hxr | hyr⟩
        · subst hxr
          obtain ⟨qy⟩ := C.reachable_of_mem_supp y.2 x.2
          exact (hwalk qy rfl).resolve_left (fun h ↦ hne.symm (Subtype.ext h))
        · subst hyr
          obtain ⟨qx⟩ := C.reachable_of_mem_supp x.2 y.2
          exact ((hwalk qx rfl).resolve_left (fun h ↦ hne (Subtype.ext h))).symm
    · have hall1 : ∀ z : C, G.degree z.1 = 1 := fun z ↦ by
        have hlt : ¬ 2 ≤ G.degree z.1 := fun h ↦ hex2 ⟨z, h⟩
        have hge := hdeg1 z.1
        omega
      let r : C := ⟨x₀, hx₀⟩
      have hwalk : ∀ {z w : V}, G.Walk z w → w = x₀ → z = x₀ ∨ z = y₀ := by
        intro z w q; induction q with
        | nil => intro hw; exact Or.inl hw
        | @cons z a w hza _ ih =>
          intro hw
          rcases ih hw with rfl | ha_eq
          · exact Or.inr (huniq_of_deg1 (hall1 r) hza.symm hxy₀)
          · rw [ha_eq] at hza
            exact Or.inl (huniq_of_deg1 (hall1 ⟨y₀, hy₀⟩) hza.symm hxy₀.symm)
      refine ⟨r, ?_⟩
      ext x y
      change G.Adj x.1 y.1 ↔ (starGraph r).Adj x y
      rw [starGraph_adj]
      obtain ⟨qx⟩ := C.reachable_of_mem_supp x.2 hx₀
      obtain ⟨qy⟩ := C.reachable_of_mem_supp y.2 hx₀
      rcases hwalk qx rfl with hxx | hxy_eq <;> rcases hwalk qy rfl with hyx | hyy_eq
      · have : x = y := Subtype.ext (hxx.trans hyx.symm); subst this; simp
      · have hx_r : x = r := Subtype.ext hxx
        have hy_ne : x ≠ y := fun h ↦ G.ne_of_adj hxy₀
          (hxx.symm.trans ((congrArg Subtype.val h).trans hyy_eq))
        exact ⟨fun _ ↦ ⟨hy_ne, Or.inl hx_r⟩, fun _ ↦ by rw [hxx, hyy_eq]; exact hxy₀⟩
      · have hy_r : y = r := Subtype.ext hyx
        have hx_ne : x ≠ y := fun h ↦ G.ne_of_adj hxy₀.symm
          (hxy_eq.symm.trans ((congrArg Subtype.val h).trans hyx))
        exact ⟨fun _ ↦ ⟨hx_ne, Or.inr hy_r⟩, fun _ ↦ by rw [hxy_eq, hyx]; exact hxy₀.symm⟩
      · have : x = y := Subtype.ext (hxy_eq.trans hyy_eq.symm); subst this; simp

private lemma sigma_connectedComponent_ext {V : Type*} {G : SimpleGraph V}
    {p q : Σ C : G.ConnectedComponent, C} (h : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨C₁, x₁, hx₁⟩
  rcases q with ⟨C₂, x₂, hx₂⟩
  dsimp only at h
  subst h
  have hC : C₁ = C₂ := ConnectedComponent.eq_of_common_vertex hx₁ hx₂
  subst hC
  rfl

private lemma card_filter_eq_sum_connectedComponent {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : V → Prop) [DecidablePred P]
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C] :
    (Finset.univ.filter P).card =
      ∑ C : G.ConnectedComponent, (Finset.univ.filter (fun x : C ↦ P x.1)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun u _ ↦ ⟨G.connectedComponentMk u, ⟨u, ConnectedComponent.connectedComponentMk_mem⟩⟩)
    (fun u hu ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩⟩)
    (fun u₁ _ u₂ _ h ↦ by
      have hval : ∀ p q : Σ C : G.ConnectedComponent, C, p = q → p.2.1 = q.2.1 :=
        fun _ _ hpq ↦ by cases hpq; rfl
      exact hval _ _ h)
    (fun ⟨C, x⟩ hx ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2⟩,
      sigma_connectedComponent_ext rfl⟩)

private lemma star_component_counts {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hstars : EveryComponentStar G) (C : G.ConnectedComponent) [Fintype C] :
    let _ := Classical.decRel G.Adj
    2 ≤ Fintype.card C ∧
      ((Fintype.card C = 2 ∧
          (Finset.univ.filter (fun x : C ↦ 2 ≤ G.degree x.1)).card = 0 ∧
          (Finset.univ.filter (fun x : C ↦
            G.degree x.1 = 1 ∧ ∃ v : V, G.Adj x.1 v ∧ G.degree v = 1)).card = 2) ∨
        (3 ≤ Fintype.card C ∧
          (Finset.univ.filter (fun x : C ↦ 2 ≤ G.degree x.1)).card = 1 ∧
          (Finset.univ.filter (fun x : C ↦
            G.degree x.1 = 1 ∧ ∃ v : V, G.Adj x.1 v ∧ G.degree v = 1)).card = 0)) := by
  classical
  obtain ⟨hnt, r, hr⟩ :=
    isStarGraph_iff_exists_eq_starGraph.mp (everyComponentStar_iff.mp hstars C)
  have hcard2 : 2 ≤ Fintype.card C := Fintype.one_lt_card_iff_nontrivial.mpr hnt
  have hdeg_eq : ∀ z : C, G.degree z.1 = (starGraph r).degree z := fun z ↦ by
    rw [← degree_toSimpleGraph_eq G C z]
    simp only [← card_neighborFinset_eq_degree]; congr 1; ext w; simp [hr]
  refine ⟨hcard2, ?_⟩
  by_cases hc2 : Fintype.card C = 2
  · left
    have hall1 : ∀ z : C, G.degree z.1 = 1 := fun z ↦ by
      rw [hdeg_eq z]
      by_cases hzr : z = r
      · subst hzr; rw [degree_starGraph_center, hc2]
      · exact degree_starGraph_leaf hzr
    have hc0 : (Finset.univ.filter (fun x : C ↦ 2 ≤ G.degree x.1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _; rw [hall1 x]; omega
    have hk2 : (Finset.univ.filter (fun x : C ↦
        G.degree x.1 = 1 ∧ ∃ v : V, G.Adj x.1 v ∧ G.degree v = 1)).card = 2 := by
      have hallk : Finset.univ.filter (fun x : C ↦
          G.degree x.1 = 1 ∧ ∃ v : V, G.Adj x.1 v ∧ G.degree v = 1) = Finset.univ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨hall1 x, ?_⟩
        have hpos : 0 < (G.neighborFinset x.1).card := by
          rw [card_neighborFinset_eq_degree, hall1 x]; omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        have hadj := (mem_neighborFinset G x.1 v).mp hv
        exact ⟨v, hadj, hall1 ⟨v, C.mem_supp_of_adj_mem_supp x.2 hadj⟩⟩
      rw [hallk, Finset.card_univ, hc2]
    exact ⟨hc2, hc0, hk2⟩
  · right
    have hc3 : 3 ≤ Fintype.card C := by omega
    have hdr : G.degree r.1 = Fintype.card C - 1 := by
      rw [hdeg_eq r, degree_starGraph_center]
    have hdl : ∀ z : C, z ≠ r → G.degree z.1 = 1 := fun z hzr ↦ by
      rw [hdeg_eq z, degree_starGraph_leaf hzr]
    have hc1 : (Finset.univ.filter (fun x : C ↦ 2 ≤ G.degree x.1)).card = 1 := by
      have heq : Finset.univ.filter (fun x : C ↦ 2 ≤ G.degree x.1) = {r} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hxr : x = r
        · subst hxr; simp [hdr]; omega
        · simp [hxr, hdl x hxr]
      rw [heq, Finset.card_singleton]
    have hk0 : (Finset.univ.filter (fun x : C ↦
        G.degree x.1 = 1 ∧ ∃ v : V, G.Adj x.1 v ∧ G.degree v = 1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro x _ ⟨hdx1, v, hadj, hdv1⟩
      have hxr : x ≠ r := fun h ↦ by subst h; omega
      have hvC : v ∈ C := C.mem_supp_of_adj_mem_supp x.2 hadj
      have hadj_star : (starGraph r).Adj x ⟨v, hvC⟩ := hr ▸ hadj
      rcases starGraph_adj.mp hadj_star with ⟨_, h1 | h2⟩
      · exact hxr h1
      · have hvr : v = r.1 := congrArg Subtype.val h2
        rw [hvr] at hdv1; omega
    exact ⟨hc3, hc1, hk0⟩

private lemma two_mul_centersGe2_add_k2Verts_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hstars : EveryComponentStar G) [Fintype G.ConnectedComponent] :
    2 * centersGe2 G + k2Verts G = 2 * Fintype.card G.ConnectedComponent := by
  classical
  rw [centersGe2_def, k2Verts_def]; dsimp only
  rw [card_filter_eq_sum_connectedComponent G, card_filter_eq_sum_connectedComponent G,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ C : G.ConnectedComponent,
      2 * (Finset.univ.filter (fun x : C ↦ 2 ≤ G.degree x.1)).card +
        (Finset.univ.filter (fun x : C ↦
          G.degree x.1 = 1 ∧ ∃ v : V, G.Adj x.1 v ∧ G.degree v = 1)).card = 2 := fun C ↦ by
    rcases (star_component_counts hstars C).2 with ⟨_, hc0, hk2⟩ | ⟨_, hc1, hk0⟩ <;> omega
  simp [hterm, mul_comm]

private noncomputable def isoCopiesK2OfStarCentersZero {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hstars : EveryComponentStar G) (hc0 : centersGe2 G = 0)
    [Fintype G.ConnectedComponent] :
    G ≃g copiesK2 (Fintype.card G.ConnectedComponent) := by
  classical
  have hdeg_le1 : ∀ v : V, G.degree v ≤ 1 := fun v ↦ by
    by_contra hgt
    have hv : v ∈ Finset.univ.filter (fun u : V ↦ 2 ≤ G.degree u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
    have hpos : 0 < centersGe2 G := by
      rw [centersGe2_def]; exact Finset.card_pos.mpr ⟨v, hv⟩
    omega
  let t := Fintype.card G.ConnectedComponent
  let eC : G.ConnectedComponent ≃ Fin t := Fintype.equivFin G.ConnectedComponent
  have hC_two : ∀ C : G.ConnectedComponent,
      Nonempty (C.toSimpleGraph ≃g completeGraph (Fin 2)) := fun C ↦ by
    obtain ⟨m, hm, ⟨e⟩⟩ := everyComponentStar_iff.mp hstars C
    have hm1 : m = 1 := by
      by_contra hne1
      let u := (e.symm (.inl 0)).1
      let v₁ := (e.symm (.inr ⟨0, by omega⟩)).1
      let v₂ := (e.symm (.inr ⟨1, by omega⟩)).1
      have huv₁ : G.Adj u v₁ := e.symm.map_adj_iff.mpr (by simp)
      have huv₂ : G.Adj u v₂ := e.symm.map_adj_iff.mpr (by simp)
      have hv12 : v₁ ≠ v₂ := fun h ↦ by
        have := e.symm.injective (Subtype.ext h); simp at this
      have hsub : ({v₁, v₂} : Finset V) ⊆ G.neighborFinset u := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption
      have hle : 2 ≤ G.degree u := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pair hv12 ▸ Finset.card_le_card hsub
      have := hdeg_le1 u; omega
    subst hm1
    exact ⟨e.trans ((completeBipartiteFinOneIsoStar 1).trans
      ⟨Equiv.refl (Fin 2), fun {a b} ↦ by revert a b; decide⟩)⟩
  let eSub : ∀ C : G.ConnectedComponent, C.toSimpleGraph ≃g completeGraph (Fin 2) :=
    fun C ↦ (hC_two C).some
  let eqv : V ≃ Fin t × Fin 2 :=
    G.verticesEquivSigmaConnectedComponent.trans
      ((Equiv.sigmaCongrRight fun C ↦ (eSub C).toEquiv).trans
        (Equiv.sigmaEquivProd G.ConnectedComponent (Fin 2) |>.trans
          (Equiv.prodCongr eC (Equiv.refl (Fin 2)))))
  have hrel : ∀ (C₁ C₂ : G.ConnectedComponent) (a : C₁) (b : C₂),
      (C₁ = C₂ ∧ eSub C₁ a ≠ eSub C₂ b) ↔ G.Adj a.1 b.1 := by
    intro C₁ C₂ a b
    constructor
    · rintro ⟨rfl, hne2⟩
      have hab_ne : a ≠ b := fun h ↦ hne2 (congrArg (eSub C₁) h)
      exact (eSub C₁).map_adj_iff.mp ((eSub C₁).injective.ne hab_ne)
    · intro hab
      have hC_eq : C₁ = C₂ := ConnectedComponent.eq_of_common_vertex
        (C₁.mem_supp_of_adj_mem_supp a.2 hab) b.2
      subst hC_eq
      exact ⟨rfl, (eSub C₁).injective.ne fun h ↦ G.ne_of_adj hab (congrArg Subtype.val h)⟩
  refine ⟨eqv, fun {x y} ↦ ?_⟩
  have heqv : ∀ z : V, eqv z =
      (eC (G.connectedComponentMk z), eSub (G.connectedComponentMk z)
        ⟨z, ConnectedComponent.connectedComponentMk_mem⟩) := fun _ ↦ rfl
  rw [heqv x, heqv y, copiesK2_adj, eC.injective.eq_iff]
  exact hrel _ _ _ _

private lemma degree_copiesK2 (t : ℕ) (x : Fin t × Fin 2)
    [DecidableRel (copiesK2 t).Adj] : (copiesK2 t).degree x = 1 := by
  rw [← card_neighborFinset_eq_degree]
  have heq : (copiesK2 t).neighborFinset x = {(x.1, Equiv.swap 0 1 x.2)} := by
    ext ⟨j, c⟩
    rcases x with ⟨i, b⟩
    simp only [mem_neighborFinset, copiesK2_adj, Finset.mem_singleton, Prod.mk.injEq]
    have hbc : b ≠ c ↔ c = Equiv.swap 0 1 b := by revert b c; decide
    exact ⟨fun ⟨hij, hne⟩ ↦ ⟨hij.symm, hbc.mp hne⟩,
      fun ⟨hji, hce⟩ ↦ ⟨hji.symm, hbc.mpr hce⟩⟩
  rw [heq, Finset.card_singleton]

private lemma cond3_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∃ t : ℕ, 4 ≤ t ∧ Nonempty (G ≃g copiesK2 t)) ↔
      EveryComponentStar G ∧ 8 ≤ Fintype.card V ∧ centersGe2 G = 0 := by
  classical
  constructor
  · rintro ⟨t, ht, ⟨e⟩⟩
    have hstars_k2 : EveryComponentStar (copiesK2 t) :=
      (everyComponentStar_iff_degree (copiesK2 t)).mpr
        ⟨fun x ↦ by rw [degree_copiesK2], fun x _ _ ↦ Or.inl (degree_copiesK2 t x)⟩
    have hcard : Fintype.card V = t * 2 := by
      simpa [Fintype.card_prod] using Fintype.card_congr e.toEquiv
    have hc0 : centersGe2 (copiesK2 t) = 0 := by
      rw [centersGe2_def]; dsimp only
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _; rw [degree_copiesK2]; omega
    exact ⟨(everyComponentStar_iff_of_iso e).mpr hstars_k2, by omega,
      (centersGe2_of_iso e).symm.trans hc0⟩
  · rintro ⟨hstars, hcard8, hc0⟩
    let e := isoCopiesK2OfStarCentersZero hstars hc0
    have hcard_eq : Fintype.card V = Fintype.card G.ConnectedComponent * 2 := by
      simpa [Fintype.card_prod] using Fintype.card_congr e.toEquiv
    exact ⟨Fintype.card G.ConnectedComponent, by omega, ⟨e⟩⟩

private lemma cond4_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ((∀ v : V, ¬ G.IsIsolated v) ∧ EveryComponentStar G ∧
      (∃ u : V, 2 ≤ (G.neighborSet u).ncard) ∧
      (∃ C₁ C₂ C₃ : G.ConnectedComponent, C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃)) ↔
      EveryComponentStar G ∧ 6 ≤ 2 * centersGe2 G + k2Verts G ∧ 1 ≤ centersGe2 G := by
  classical
  constructor
  · rintro ⟨_, hstars, ⟨u, hu⟩, C₁, C₂, C₃, h12, h13, h23⟩
    rw [ncard_neighborSet_eq_degree] at hu
    have hc1 : 1 ≤ centersGe2 G := by
      rw [centersGe2_def]; dsimp only
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    have ht3 : 3 ≤ Fintype.card G.ConnectedComponent := by
      let S : Finset G.ConnectedComponent := {C₁, C₂, C₃}
      have hcardS : S.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_pair h23]
      exact hcardS ▸ Finset.card_le_univ S
    have heq := two_mul_centersGe2_add_k2Verts_eq hstars
    exact ⟨hstars, by omega, hc1⟩
  · rintro ⟨hstars, hsum6, hc1⟩
    have hdeg1 := ((everyComponentStar_iff_degree G).mp hstars).1
    have hnoiso : ∀ v : V, ¬ G.IsIsolated v := fun v hv ↦ by
      have h0 := (isIsolated_iff_degree_eq_zero G v).mp hv
      have := hdeg1 v; omega
    have hex_u : ∃ u : V, 2 ≤ (G.neighborSet u).ncard := by
      rw [centersGe2_def] at hc1; dsimp only at hc1
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hc1
      exact ⟨u, (ncard_neighborSet_eq_degree G u).symm ▸ (Finset.mem_filter.mp hu).2⟩
    have heq := two_mul_centersGe2_add_k2Verts_eq hstars
    have ht3 : 3 ≤ Fintype.card G.ConnectedComponent := by omega
    let eqC := (Fintype.equivFin G.ConnectedComponent).symm
    refine ⟨hnoiso, hstars, hex_u, eqC ⟨0, by omega⟩, eqC ⟨1, by omega⟩, eqC ⟨2, by omega⟩,
      eqC.injective.ne (by simp), eqC.injective.ne (by simp), eqC.injective.ne (by simp)⟩

private abbrev twoStarsGraph (m₁ m₂ : ℕ) :
    SimpleGraph ((Fin 1 ⊕ Fin m₁) ⊕ (Fin 1 ⊕ Fin m₂)) :=
  completeBipartiteGraph (Fin 1) (Fin m₁) ⊕g completeBipartiteGraph (Fin 1) (Fin m₂)

private lemma degree_eq_ncard_neighborSet {α : Type*} [Finite α] (H : SimpleGraph α)
    (v : α) [Fintype (H.neighborSet v)] :
    H.degree v = (H.neighborSet v).ncard := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  convert (ncard_neighborSet_eq_degree H v).symm

private lemma ncard_twoStars_inl_center (m₁ m₂ : ℕ) (i : Fin 1) :
    ((twoStarsGraph m₁ m₂).neighborSet (.inl (.inl i))).ncard = m₁ := by
  have heq : (twoStarsGraph m₁ m₂).neighborSet (.inl (.inl i)) =
      (fun j : Fin m₁ ↦ (.inl (.inr j) : (Fin 1 ⊕ Fin m₁) ⊕ (Fin 1 ⊕ Fin m₂))) '' Set.univ := by
    ext z; simp only [mem_neighborSet, Set.mem_image, Set.mem_univ, true_and]
    rcases z with (a | j) | r
    · exact ⟨fun h ↦ by rw [sum_adj_inl] at h; simp at h,
        fun ⟨_, h⟩ ↦ by cases h⟩
    · exact ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ sum_adj_inl.mpr (by simp)⟩
    · exact ⟨fun h ↦ absurd h (not_adj_sum_inl_inr _ _),
        fun ⟨_, h⟩ ↦ by cases h⟩
  rw [heq, Set.ncard_image_of_injective _ (fun _ _ h ↦ Sum.inr_injective (Sum.inl_injective h)),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma ncard_twoStars_inl_leaf (m₁ m₂ : ℕ) (j : Fin m₁) :
    ((twoStarsGraph m₁ m₂).neighborSet (.inl (.inr j))).ncard = 1 := by
  have heq : (twoStarsGraph m₁ m₂).neighborSet (.inl (.inr j)) = {.inl (.inl 0)} := by
    ext z; simp only [mem_neighborSet, Set.mem_singleton_iff]
    rcases z with (a | j') | r
    · rw [Subsingleton.elim a 0]
      exact ⟨fun _ ↦ rfl, fun _ ↦ sum_adj_inl.mpr (by simp)⟩
    · exact ⟨fun h ↦ by rw [sum_adj_inl] at h; simp at h, fun h ↦ by cases h⟩
    · exact ⟨fun h ↦ absurd h (not_adj_sum_inl_inr _ _), fun h ↦ by cases h⟩
  rw [heq, Set.ncard_singleton]

private lemma ncard_twoStars_inr_center (m₁ m₂ : ℕ) (i : Fin 1) :
    ((twoStarsGraph m₁ m₂).neighborSet (.inr (.inl i))).ncard = m₂ := by
  have heq : (twoStarsGraph m₁ m₂).neighborSet (.inr (.inl i)) =
      (fun j : Fin m₂ ↦ (.inr (.inr j) : (Fin 1 ⊕ Fin m₁) ⊕ (Fin 1 ⊕ Fin m₂))) '' Set.univ := by
    ext z; simp only [mem_neighborSet, Set.mem_image, Set.mem_univ, true_and]
    rcases z with l | (a | j)
    · exact ⟨fun h ↦ absurd h.symm (not_adj_sum_inl_inr _ _),
        fun ⟨_, h⟩ ↦ by cases h⟩
    · exact ⟨fun h ↦ by rw [sum_adj_inr] at h; simp at h,
        fun ⟨_, h⟩ ↦ by cases h⟩
    · exact ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ sum_adj_inr.mpr (by simp)⟩
  rw [heq, Set.ncard_image_of_injective _ (fun _ _ h ↦ Sum.inr_injective (Sum.inr_injective h)),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma ncard_twoStars_inr_leaf (m₁ m₂ : ℕ) (j : Fin m₂) :
    ((twoStarsGraph m₁ m₂).neighborSet (.inr (.inr j))).ncard = 1 := by
  have heq : (twoStarsGraph m₁ m₂).neighborSet (.inr (.inr j)) = {.inr (.inl 0)} := by
    ext z; simp only [mem_neighborSet, Set.mem_singleton_iff]
    rcases z with l | (a | j')
    · exact ⟨fun h ↦ absurd h.symm (not_adj_sum_inl_inr _ _), fun h ↦ by cases h⟩
    · rw [Subsingleton.elim a 0]
      exact ⟨fun _ ↦ rfl, fun _ ↦ sum_adj_inr.mpr (by simp)⟩
    · exact ⟨fun h ↦ by rw [sum_adj_inr] at h; simp at h, fun h ↦ by cases h⟩
  rw [heq, Set.ncard_singleton]

private lemma cond5_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsTwoStarsGeTwo G ↔ EveryComponentStar G ∧ centersGe2 G = 2 ∧ k2Verts G = 0 := by
  let _ := Classical.decRel G.Adj
  classical
  constructor
  · intro htwo
    obtain ⟨m₁, m₂, hm₁, hm₂, ⟨e⟩⟩ := isTwoStarsGeTwo_iff.mp htwo
    have hstarsH : EveryComponentStar (twoStarsGraph m₁ m₂) := by
      rw [everyComponentStar_iff_degree]
      simp only [degree_eq_ncard_neighborSet]
      refine ⟨?_, ?_⟩
      · rintro ((i | j) | (i | j))
        · rw [ncard_twoStars_inl_center]; omega
        · rw [ncard_twoStars_inl_leaf]
        · rw [ncard_twoStars_inr_center]; omega
        · rw [ncard_twoStars_inr_leaf]
      · rintro ((i | j) | (i | j)) ((i' | j') | (i' | j')) hxy
        · rw [sum_adj_inl] at hxy; simp at hxy
        · exact Or.inr (ncard_twoStars_inl_leaf m₁ m₂ j')
        · exact absurd hxy (not_adj_sum_inl_inr _ _)
        · exact absurd hxy (not_adj_sum_inl_inr _ _)
        · exact Or.inl (ncard_twoStars_inl_leaf m₁ m₂ j)
        · exact Or.inl (ncard_twoStars_inl_leaf m₁ m₂ j)
        · exact absurd hxy (not_adj_sum_inl_inr _ _)
        · exact absurd hxy (not_adj_sum_inl_inr _ _)
        · exact absurd hxy.symm (not_adj_sum_inl_inr _ _)
        · exact absurd hxy.symm (not_adj_sum_inl_inr _ _)
        · rw [sum_adj_inr] at hxy; simp at hxy
        · exact Or.inr (ncard_twoStars_inr_leaf m₁ m₂ j')
        · exact absurd hxy.symm (not_adj_sum_inl_inr _ _)
        · exact absurd hxy.symm (not_adj_sum_inl_inr _ _)
        · exact Or.inl (ncard_twoStars_inr_leaf m₁ m₂ j)
        · exact Or.inl (ncard_twoStars_inr_leaf m₁ m₂ j)
    have hcH : centersGe2 (twoStarsGraph m₁ m₂) = 2 := by
      rw [centersGe2_def]; dsimp only
      have hne_c : (.inl (.inl 0) : (Fin 1 ⊕ Fin m₁) ⊕ (Fin 1 ⊕ Fin m₂)) ≠ .inr (.inl 0) :=
        fun h ↦ by cases h
      refine (congrArg Finset.card
        (a₂ := {(.inl (.inl 0) : (Fin 1 ⊕ Fin m₁) ⊕ (Fin 1 ⊕ Fin m₂)), .inr (.inl 0)})
        ?_).trans (Finset.card_pair hne_c)
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, degree_eq_ncard_neighborSet]
      rcases z with (i | j) | (i | j)
      · rw [Subsingleton.elim i 0, ncard_twoStars_inl_center]
        exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hm₁⟩
      · rw [ncard_twoStars_inl_leaf]
        exact ⟨fun h ↦ by omega, fun h ↦ by rcases h with h | h <;> cases h⟩
      · rw [Subsingleton.elim i 0, ncard_twoStars_inr_center]
        exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hm₂⟩
      · rw [ncard_twoStars_inr_leaf]
        exact ⟨fun h ↦ by omega, fun h ↦ by rcases h with h | h <;> cases h⟩
    have hkH : k2Verts (twoStarsGraph m₁ m₂) = 0 := by
      rw [k2Verts_def]; dsimp only
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro z _ ⟨hdz1, w, hzw, hdw1⟩
      rw [degree_eq_ncard_neighborSet] at hdz1 hdw1
      rcases z with (i | j) | (i | j)
      · rw [ncard_twoStars_inl_center] at hdz1; omega
      · rcases w with (i' | j') | r
        · rw [ncard_twoStars_inl_center] at hdw1; omega
        · rw [sum_adj_inl] at hzw; simp at hzw
        · exact absurd hzw (not_adj_sum_inl_inr _ _)
      · rw [ncard_twoStars_inr_center] at hdz1; omega
      · rcases w with l | (i' | j')
        · exact absurd hzw.symm (not_adj_sum_inl_inr _ _)
        · rw [ncard_twoStars_inr_center] at hdw1; omega
        · rw [sum_adj_inr] at hzw; simp at hzw
    exact ⟨(everyComponentStar_iff_of_iso e).mpr hstarsH,
      (centersGe2_of_iso e).symm.trans hcH, (k2Verts_of_iso e).symm.trans hkH⟩
  · rintro ⟨hstars, hc2, hk0⟩
    have heq := two_mul_centersGe2_add_k2Verts_eq hstars
    have ht2 : Fintype.card G.ConnectedComponent = 2 := by omega
    have hcardC3 : ∀ C : G.ConnectedComponent, 3 ≤ Fintype.card C := fun C ↦ by
      rcases (star_component_counts hstars C).2 with ⟨_, _, hkC⟩ | ⟨hc3, _, _⟩
      · exfalso
        have hk_eq := k2Verts_def G
        dsimp only at hk_eq
        rw [card_filter_eq_sum_connectedComponent G] at hk_eq
        have hle := Finset.single_le_sum
          (f := fun D : G.ConnectedComponent ↦
            (Finset.univ.filter (fun x : D ↦
              G.degree x.1 = 1 ∧ ∃ v : V, G.Adj x.1 v ∧ G.degree v = 1)).card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ C)
        have hkC' : (Finset.univ.filter (fun x : C ↦
            G.degree x.1 = 1 ∧ ∃ v : V, G.Adj x.1 v ∧ G.degree v = 1)).card = 2 := by
          convert hkC
        omega
      · exact hc3
    let eqC : Fin 2 ≃ G.ConnectedComponent := (Fintype.equivFinOfCardEq ht2).symm
    let C₁ := eqC 0
    let C₂ := eqC 1
    have h12 : C₁ ≠ C₂ := eqC.injective.ne (by decide)
    have hall : ∀ C : G.ConnectedComponent, C = C₁ ∨ C = C₂ := fun C ↦ by
      have hcases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases hcases (eqC.symm C) with h0 | h1
      · exact Or.inl (by simpa [C₁] using congrArg eqC h0)
      · exact Or.inr (by simpa [C₂] using congrArg eqC h1)
    obtain ⟨m₁, _, ⟨e₁⟩⟩ := everyComponentStar_iff.mp hstars C₁
    obtain ⟨m₂, _, ⟨e₂⟩⟩ := everyComponentStar_iff.mp hstars C₂
    have hm₁2 : 2 ≤ m₁ := by
      have hc := Fintype.card_congr e₁.toEquiv
      simp only [Fintype.card_sum, Fintype.card_fin] at hc
      have := hcardC3 C₁; omega
    have hm₂2 : 2 ≤ m₂ := by
      have hc := Fintype.card_congr e₂.toEquiv
      simp only [Fintype.card_sum, Fintype.card_fin] at hc
      have := hcardC3 C₂; omega
    exact isTwoStarsGeTwo_iff.mpr
      ⟨m₁, m₂, hm₁2, hm₂2, ⟨(isoSumOfTwoComponents h12 hall).trans (Iso.sumCongr e₁ e₂)⟩⟩

/-- Exact equivalence between the structural characterization `IsForbiddenPrismStructure G` and the
first-order degree/neighborhood predicate `isForbiddenPrismGraph G`. -/
theorem isForbiddenPrismStructure_iff_isForbiddenPrismGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    IsForbiddenPrismStructure G ↔ isForbiddenPrismGraph G := by
  let _ := Classical.decRel G.Adj
  rw [isForbiddenPrismStructure_iff, isForbiddenPrismGraph_iff]
  dsimp only
  constructor
  · intro h
    have hcard := two_le_card_of_isForbiddenPrismStructure (isForbiddenPrismStructure_iff.mpr h)
    refine ⟨hcard, ?_⟩
    rcases h with ⟨_, htop⟩ | ⟨_, hbip, ⟨a, ha⟩, hcomp, hnis⟩ | h3 | h4 | h5
    · exact Or.inl ((eq_top_iff_forall_ne_adj G).mp htop)
    · refine Or.inr (Or.inl ⟨hbip,
        (everyNontrivialComponentCompleteBipartite_iff_twin hbip).mp hcomp,
        ⟨a, (isIsolated_iff_degree_eq_zero G a).mp ha⟩,
        fun hex ↦ hnis ((isIsolatedPlusStar_iff_degree_sum hbip ⟨a, ha⟩).mpr hex)⟩)
    · obtain ⟨hstars, hcard8, hc0⟩ := (cond3_iff G).mp h3
      obtain ⟨hd1, hedg⟩ := (everyComponentStar_iff_degree G).mp hstars
      exact Or.inr (Or.inr ⟨hd1, hedg, Or.inl ⟨hcard8, hc0⟩⟩)
    · obtain ⟨hstars, hsum6, hc1⟩ := (cond4_iff G).mp h4
      obtain ⟨hd1, hedg⟩ := (everyComponentStar_iff_degree G).mp hstars
      exact Or.inr (Or.inr ⟨hd1, hedg, Or.inr (Or.inl ⟨hsum6, hc1⟩)⟩)
    · obtain ⟨hstars, hc2, hk0⟩ := (cond5_iff G).mp h5
      obtain ⟨hd1, hedg⟩ := (everyComponentStar_iff_degree G).mp hstars
      exact Or.inr (Or.inr ⟨hd1, hedg, Or.inr (Or.inr ⟨hc2, hk0⟩)⟩)
  · rintro ⟨hcard, h1 | ⟨hbip, htwin, ⟨u, hu0⟩, hnex⟩ | ⟨hd1, hedg, q3 | q4 | q5⟩⟩
    · exact Or.inl ⟨hcard, (eq_top_iff_forall_ne_adj G).mpr h1⟩
    · have hiso : ∃ a : V, G.IsIsolated a := ⟨u, (isIsolated_iff_degree_eq_zero G u).mpr hu0⟩
      exact Or.inr (Or.inl ⟨hcard, hbip, hiso,
        (everyNontrivialComponentCompleteBipartite_iff_twin hbip).mpr htwin,
        fun his ↦ hnex ((isIsolatedPlusStar_iff_degree_sum hbip hiso).mp his)⟩)
    · have hstars := (everyComponentStar_iff_degree G).mpr ⟨hd1, hedg⟩
      exact Or.inr (Or.inr (Or.inl ((cond3_iff G).mpr ⟨hstars, q3.1, q3.2⟩)))
    · have hstars := (everyComponentStar_iff_degree G).mpr ⟨hd1, hedg⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ((cond4_iff G).mpr ⟨hstars, q4.1, q4.2⟩))))
    · have hstars := (everyComponentStar_iff_degree G).mpr ⟨hd1, hedg⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ((cond5_iff G).mpr ⟨hstars, q5.1, q5.2⟩))))

/-- Graph isomorphism invariance of `IsForbiddenPrismStructure`. -/
theorem isForbiddenPrismStructure_iff_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsForbiddenPrismStructure G ↔ IsForbiddenPrismStructure H := by
  rw [isForbiddenPrismStructure_iff_isForbiddenPrismGraph,
    isForbiddenPrismStructure_iff_isForbiddenPrismGraph]
  exact isForbiddenPrismGraph_iff_of_iso e

end PredicateEquivalence

/-! ### 3. Polynomial-Time Decision Complexity of 3-Role Assignment on Complementary Prisms -/

section ComplexityTheorem

/-- Decision language of all finite simple graphs `I : SimpleGraph.FinGraph` whose complementary
prism `complementaryPrism I.2` admits a `3`-role assignment. -/
@[expose] def threeRoleComplementaryPrismFinGraphLanguage : Set SimpleGraph.FinGraph :=
  {I : SimpleGraph.FinGraph | HasKRoleAssignment (complementaryPrism I.2) 3}

theorem threeRoleComplementaryPrismFinGraphLanguage_def :
    threeRoleComplementaryPrismFinGraphLanguage =
      {I : SimpleGraph.FinGraph | HasKRoleAssignment (complementaryPrism I.2) 3} := rfl

@[simp, grind =]
theorem mem_threeRoleComplementaryPrismFinGraphLanguage_iff {I : SimpleGraph.FinGraph} :
    I ∈ threeRoleComplementaryPrismFinGraphLanguage ↔
      HasKRoleAssignment (complementaryPrism I.2) 3 := Iff.rfl

/-- Exact identification of `threeRoleComplementaryPrismFinGraphLanguage` with the first-order
forbidden-graph decision language `{I | 2 ≤ I.1 ∧ ¬ isForbiddenPrismGraph I.2 ∧
¬ isForbiddenPrismGraph I.2ᶜ}`. -/
theorem threeRoleComplementaryPrismFinGraphLanguage_eq :
    threeRoleComplementaryPrismFinGraphLanguage =
      {I : SimpleGraph.FinGraph |
        2 ≤ I.1 ∧ ¬ isForbiddenPrismGraph I.2 ∧ ¬ isForbiddenPrismGraph I.2ᶜ} := by
  ext I
  rw [mem_threeRoleComplementaryPrismFinGraphLanguage_iff,
    hasKRoleAssignment_three_complementaryPrism_iff_all, Fintype.card_fin,
    isForbiddenPrismStructure_iff_isForbiddenPrismGraph,
    isForbiddenPrismStructure_iff_isForbiddenPrismGraph]
  rfl

/-- On instances with `2 ≤ I.1`, membership in `threeRoleComplementaryPrismFinGraphLanguage` holds
if and only if neither `I.2` nor `I.2ᶜ` satisfies `isForbiddenPrismGraph`. -/
theorem mem_threeRoleComplementaryPrismFinGraphLanguage_of_two_le_iff
    {I : SimpleGraph.FinGraph} (h : 2 ≤ I.1) :
    I ∈ threeRoleComplementaryPrismFinGraphLanguage ↔
      ¬ isForbiddenPrismGraph I.2 ∧ ¬ isForbiddenPrismGraph I.2ᶜ := by
  rw [threeRoleComplementaryPrismFinGraphLanguage_eq]
  simp [h]

/-- Deciding whether the complementary prism of an input finite simple graph admits a `3`-role
assignment lies in `Computability.InP` over `SimpleGraph.encodeFinGraph`. -/
theorem inP_threeRoleComplementaryPrismFinGraphLanguage :
    Computability.InP SimpleGraph.encodeFinGraph threeRoleComplementaryPrismFinGraphLanguage := by
  rw [threeRoleComplementaryPrismFinGraphLanguage_eq]
  exact inP_cardGeTwo_threeRolePrismClassFinGraphLanguage

/-- Restricted decision language of complementary-prism `3`-role assignability on graphs with at
least `2` vertices, coinciding with `threeRoleComplementaryPrismFinGraphLanguage`. -/
theorem inP_cardGeTwo_threeRoleComplementaryPrismFinGraphLanguage :
    Computability.InP SimpleGraph.encodeFinGraph
      {I : SimpleGraph.FinGraph |
        2 ≤ I.1 ∧ HasKRoleAssignment (complementaryPrism I.2) 3} := by
  have heq : {I : SimpleGraph.FinGraph |
      2 ≤ I.1 ∧ HasKRoleAssignment (complementaryPrism I.2) 3} =
      threeRoleComplementaryPrismFinGraphLanguage := by
    ext I
    simp only [Set.mem_ofPred_eq, mem_threeRoleComplementaryPrismFinGraphLanguage_iff]
    exact ⟨And.right, fun h ↦
      ⟨by simpa using (hasKRoleAssignment_three_complementaryPrism_iff_all I.2).mp h |>.1, h⟩⟩
  rw [heq]
  exact inP_threeRoleComplementaryPrismFinGraphLanguage

/-- Positive non-vacuity witness: `c5FinGraph` belongs to
`threeRoleComplementaryPrismFinGraphLanguage`. -/
theorem c5FinGraph_mem_threeRoleComplementaryPrismFinGraphLanguage :
    c5FinGraph ∈ threeRoleComplementaryPrismFinGraphLanguage :=
  hasKRoleAssignment_three_prism_c5FinGraph

/-- Negative non-vacuity witness: `k2FinGraph` does not belong to
`threeRoleComplementaryPrismFinGraphLanguage`. -/
theorem k2FinGraph_not_mem_threeRoleComplementaryPrismFinGraphLanguage :
    k2FinGraph ∉ threeRoleComplementaryPrismFinGraphLanguage :=
  not_hasKRoleAssignment_three_prism_k2FinGraph

/-- Joint non-vacuity of `threeRoleComplementaryPrismFinGraphLanguage` and its complement, together
with `IsForbiddenPrismStructure` ground truth on `k2FinGraph` and `c5FinGraph`. -/
theorem exists_mem_and_not_mem_threeRoleComplementaryPrismFinGraphLanguage :
    c5FinGraph ∈ threeRoleComplementaryPrismFinGraphLanguage ∧
      k2FinGraph ∉ threeRoleComplementaryPrismFinGraphLanguage ∧
      IsForbiddenPrismStructure k2FinGraph.2 ∧
      ¬ IsForbiddenPrismStructure c5FinGraph.2 ∧
      ¬ IsForbiddenPrismStructure c5FinGraph.2ᶜ :=
  ⟨c5FinGraph_mem_threeRoleComplementaryPrismFinGraphLanguage,
    k2FinGraph_not_mem_threeRoleComplementaryPrismFinGraphLanguage,
    (isForbiddenPrismStructure_iff_isForbiddenPrismGraph k2FinGraph.2).mpr
      isForbiddenPrismGraph_k2FinGraph,
    fun h ↦ not_isForbiddenPrismGraph_c5FinGraph
      ((isForbiddenPrismStructure_iff_isForbiddenPrismGraph c5FinGraph.2).mp h),
    fun h ↦ not_isForbiddenPrismGraph_compl_c5FinGraph
      ((isForbiddenPrismStructure_iff_isForbiddenPrismGraph c5FinGraph.2ᶜ).mp h)⟩

end ComplexityTheorem

end Papers.arxiv_2402_06068
