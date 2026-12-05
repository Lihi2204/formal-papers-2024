module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, "Obligatory hypergraphs",
   arXiv:2403.11223, https://arxiv.org/abs/2403.11223v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.BergePath
public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.Kneser
public import PaperLib.Combinatorics.Hypergraph.TreeLike
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Core Definitions, Zykov Submultiplicativity, and Hypergraph Expansions

This module establishes the foundational definitions and basic lemmas for Christian Reiher's
*"Obligatory hypergraphs"* (`arXiv:2403.11223v1`), stated on canonical `Mathlib` and
`PaperLib` carriers:

1. **Cardinal chromatic number** (`CardinalColorable`, `cardinalChromaticNumber`): the least
   cardinal `κ` admitting a proper vertex coloring of a hypergraph `H` into a type of cardinality
   at most `κ`, with monotonicity, subhypergraph/isomorphism invariance, countable-colorability
   characterization, and exact agreement with `SimpleGraph.toHypergraph`.
2. **Zykov submultiplicativity** (`zykov_product`, `zykov_diff_uncountable`): if
   $E(H) = \bigcup_{i \in I} E_i$, then $\chi(H) \le \prod_{i \in I} \chi(V(H), E_i)$, so
   removing a countably chromatic edge subfamily from an uncountably chromatic hypergraph leaves
   an uncountably chromatic remainder.
3. **Obligatory hypergraphs** (`IsObligatory`): a finite `k`-uniform hypergraph `F` is
   `k`-obligatory if every `k`-uniform hypergraph `H` with `ℵ₁ ≤ χ(H)` contains a subhypergraph
   isomorphic to `F`.
4. **Graph expansions** (`graphExpansion`, `completeBipartiteExpansion`, `cycleExpansion`): the
   `k`-uniform expansion $F^{(k)}$ obtained by adjoining $k - 2$ private vertices to each edge of a
   simple graph $F$, together with the defining edge bijection $\varphi : E(F) \simeq E(F^{(k)})$,
   isomorphism with `F.toHypergraph` at `k = 2`, and subgraph transfer.

## Main declarations

- `Papers.arxiv_2403_11223.CardinalColorable`,
  `Papers.arxiv_2403_11223.cardinalChromaticNumber`,
  `Papers.arxiv_2403_11223.HasTwoLeEdges.aleph_one_le_cardinalChromaticNumber_iff`
- `Papers.arxiv_2403_11223.zykov_product`, `Papers.arxiv_2403_11223.zykov_diff_uncountable`
- `Papers.arxiv_2403_11223.IsObligatory`
- `Papers.arxiv_2403_11223.graphExpansion`,
  `Papers.arxiv_2403_11223.completeBipartiteExpansion`,
  `Papers.arxiv_2403_11223.cycleExpansion`

## Source correspondence

- `main.tex` L335–343: `CardinalColorable`,
  `cardinalChromaticNumber`, `IsObligatory`.
- `main.tex` L368–373, L448–450, L457–458: `graphExpansion`,
  `graphExpansion_isUniform`, `graphExpansionEdgeEquiv`, `completeBipartiteExpansion`,
  `cycleExpansion`.
- `main.tex` L469–476 (`Fact f:zykov`): `zykov_product`.
- `main.tex` L480–484 (`Corollary cor:zykov`):
  `zykov_diff_uncountable`.

## Formalization Notes

None.
-/

public section

open Cardinal Set
open scoped Hypergraph

namespace Papers.arxiv_2403_11223

section CardinalChromatic

universe u
variable {V W : Type u}

/-- A hypergraph `H` has *edges of size at least `2`* if every hyperedge `e ∈ E(H)` contains at
least two distinct vertices (the exact condition under which proper vertex colorings exist). -/
@[expose] def HasTwoLeEdges (H : Hypergraph V) : Prop :=
  ∀ e ∈ E(H), ∃ u ∈ e, ∃ v ∈ e, u ≠ v

/-- Definitional unfolding of `HasTwoLeEdges`. -/
theorem hasTwoLeEdges_def (H : Hypergraph V) :
    HasTwoLeEdges H = ∀ e ∈ E(H), ∃ u ∈ e, ∃ v ∈ e, u ≠ v := rfl

/-- Every `k`-uniform hypergraph with `2 ≤ k` has hyperedges of size at least `2`. -/
theorem hasTwoLeEdges_of_isUniform {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k)
    (hk : 2 ≤ k) : HasTwoLeEdges H := by
  intro e he
  have h1 : 1 < e.ncard := by rw [hu.ncard_eq he]; omega
  exact (Set.one_lt_ncard (hu.finite_of_mem he)).mp h1

/-- Every simple graph `G` yields a `2`-uniform hypergraph with edges of size at least `2`. -/
theorem hasTwoLeEdges_simpleGraph_toHypergraph (G : SimpleGraph V) :
    HasTwoLeEdges G.toHypergraph :=
  hasTwoLeEdges_of_isUniform G.toHypergraph_isUniform le_rfl

/-- `HasTwoLeEdges` is inherited by subhypergraphs. -/
theorem HasTwoLeEdges.of_isSubhypergraph {H₁ H₂ : Hypergraph V}
    (hsub : H₁.IsSubhypergraph H₂) (h2 : HasTwoLeEdges H₂) : HasTwoLeEdges H₁ :=
  fun e he ↦ h2 e (hsub.2 he)

/-- A hypergraph `H` on `V : Type u` is `κ`-colorable (`κ : Cardinal.{u}`) if there exist a color
type `α : Type u` with `#α ≤ κ` and a vertex coloring `f : V(H) → α` under which no hyperedge of
`H` is monochromatic. -/
@[expose] def CardinalColorable (H : Hypergraph V) (κ : Cardinal.{u}) : Prop :=
  ∃ (α : Type u) (f : V(H) → α), #α ≤ κ ∧
    ∀ e ∈ E(H), ∃ u : V(H), (u : V) ∈ e ∧ ∃ v : V(H), (v : V) ∈ e ∧ f u ≠ f v

/-- Definitional unfolding of `CardinalColorable`. -/
theorem cardinalColorable_def (H : Hypergraph V) (κ : Cardinal.{u}) :
    CardinalColorable H κ =
      ∃ (α : Type u) (f : V(H) → α), #α ≤ κ ∧
        ∀ e ∈ E(H), ∃ u : V(H), (u : V) ∈ e ∧ ∃ v : V(H), (v : V) ∈ e ∧ f u ≠ f v := rfl

/-- Logical equivalence unfolding `CardinalColorable`. -/
@[simp, grind =]
theorem cardinalColorable_iff {H : Hypergraph V} {κ : Cardinal.{u}} :
    CardinalColorable H κ ↔
      ∃ (α : Type u) (f : V(H) → α), #α ≤ κ ∧
        ∀ e ∈ E(H), ∃ u : V(H), (u : V) ∈ e ∧ ∃ v : V(H), (v : V) ∈ e ∧ f u ≠ f v := Iff.rfl

/-- `CardinalColorable` is monotone in the cardinal bound `κ`. -/
theorem CardinalColorable.mono {H : Hypergraph V} {κ μ : Cardinal.{u}}
    (h : CardinalColorable H κ) (hle : κ ≤ μ) : CardinalColorable H μ :=
  let ⟨α, f, hα, hf⟩ := h; ⟨α, f, hα.trans hle, hf⟩

/-- Any `κ`-colorable hypergraph has hyperedges of size at least `2`. -/
theorem CardinalColorable.hasTwoLeEdges {H : Hypergraph V} {κ : Cardinal.{u}}
    (h : CardinalColorable H κ) : HasTwoLeEdges H := by
  obtain ⟨_, f, _, hf⟩ := h
  intro e he
  obtain ⟨u, hue, v, hve, hne⟩ := hf e he
  exact ⟨u.1, hue, v.1, hve, fun huv ↦ hne (congrArg f (Subtype.ext huv))⟩

/-- Every hypergraph with hyperedges of size at least `2` is `#V(H)`-colorable via `id`. -/
theorem HasTwoLeEdges.cardinalColorable_mk {H : Hypergraph V}
    (h2 : HasTwoLeEdges H) : CardinalColorable H #V(H) := by
  refine ⟨V(H), id, le_rfl, fun e he ↦ ?_⟩
  obtain ⟨u, hue, v, hve, huv⟩ := h2 e he
  exact ⟨⟨u, H.mem_vertexSet_of_mem_edgeSet he hue⟩, hue,
    ⟨v, H.mem_vertexSet_of_mem_edgeSet he hve⟩, hve, fun hEq ↦ huv (congrArg Subtype.val hEq)⟩

/-- Subhypergraph monotonicity of `CardinalColorable`. -/
theorem cardinalColorable_of_isSubhypergraph {H₁ H₂ : Hypergraph V} {κ : Cardinal.{u}}
    (hsub : H₁.IsSubhypergraph H₂) (hc : CardinalColorable H₂ κ) : CardinalColorable H₁ κ := by
  obtain ⟨α, f, hα, hf⟩ := hc
  refine ⟨α, fun u ↦ f ⟨u.1, hsub.1 u.2⟩, hα, fun e he ↦ ?_⟩
  obtain ⟨u, hue, v, hve, hne⟩ := hf e (hsub.2 he)
  exact ⟨⟨u.1, H₁.mem_vertexSet_of_mem_edgeSet he hue⟩, hue,
    ⟨v.1, H₁.mem_vertexSet_of_mem_edgeSet he hve⟩, hve, hne⟩

/-- Hypergraph isomorphisms preserve `CardinalColorable`. -/
theorem cardinalColorable_congr {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) {κ : Cardinal.{u}} :
    CardinalColorable H₁ κ ↔ CardinalColorable H₂ κ := by
  refine ⟨fun ⟨α, f, hα, hf⟩ ↦ ⟨α, f ∘ φ.toEquiv.symm, hα, fun e' he' ↦ ?_⟩,
    fun ⟨α, f, hα, hf⟩ ↦ ⟨α, f ∘ φ.toEquiv, hα, fun e he ↦ ?_⟩⟩
  · rw [← φ.map_edgeSet] at he'
    obtain ⟨e, he, rfl⟩ := he'
    obtain ⟨u, hue, v, hve, hne⟩ := hf e he
    refine ⟨φ.toEquiv u, (Hypergraph.val_mem_mapSet_iff φ.toEquiv u).mpr hue,
      φ.toEquiv v, (Hypergraph.val_mem_mapSet_iff φ.toEquiv v).mpr hve, ?_⟩
    simpa [Function.comp] using hne
  · obtain ⟨u, hue, v, hve, hne⟩ := hf (Hypergraph.mapSet φ.toEquiv e)
      (φ.map_edgeSet ▸ Set.mem_image_of_mem _ he)
    rw [Hypergraph.mem_mapSet_iff] at hue hve
    obtain ⟨u', hu', huf⟩ := hue
    obtain ⟨v', hv', hvf⟩ := hve
    refine ⟨u', hu', v', hv', fun hEq ↦ hne ?_⟩
    have hu_eq : φ.toEquiv u' = u := Subtype.ext huf
    have hv_eq : φ.toEquiv v' = v := Subtype.ext hvf
    change f (φ.toEquiv u') = f (φ.toEquiv v') at hEq
    exact hu_eq ▸ hv_eq ▸ hEq

/-- Countable cardinal colorability `CardinalColorable H ℵ₀` is equivalent to the existence of a
proper `ℕ`-coloring on `V(H)`. -/
theorem cardinalColorable_aleph0_iff {H : Hypergraph V} :
    CardinalColorable H (ℵ₀ : Cardinal.{u}) ↔
      ∃ f : V(H) → ℕ,
        ∀ e ∈ E(H), ∃ u : V(H), (u : V) ∈ e ∧ ∃ v : V(H), (v : V) ∈ e ∧ f u ≠ f v := by
  constructor
  · rintro ⟨α, f, hα, hf⟩
    have hcnt : Countable α := Cardinal.mk_le_aleph0_iff.mp hα
    obtain ⟨g, hg⟩ := Countable.exists_injective_nat α
    refine ⟨g ∘ f, fun e he ↦ ?_⟩
    obtain ⟨u, hue, v, hve, hne⟩ := hf e he
    exact ⟨u, hue, v, hve, fun hEq ↦ hne (hg hEq)⟩
  · rintro ⟨f, hf⟩
    exact ⟨ULift.{u} ℕ, ULift.up ∘ f, by simp, fun e he ↦ by
      obtain ⟨u, hue, v, hve, hne⟩ := hf e he
      exact ⟨u, hue, v, hve, fun hEq ↦ hne (ULift.up.inj hEq)⟩⟩

/-- Countable cardinal colorability `CardinalColorable H ℵ₀` is equivalent to the existence of a
global proper `ℕ`-coloring `f : V → ℕ`. -/
theorem cardinalColorable_aleph0_iff_isProperColoring {H : Hypergraph V} :
    CardinalColorable H (ℵ₀ : Cardinal.{u}) ↔ ∃ f : V → ℕ, H.IsProperColoring f := by
  rw [cardinalColorable_aleph0_iff]
  constructor
  · rintro ⟨f, hf⟩
    classical
    refine ⟨fun x ↦ if hx : x ∈ V(H) then f ⟨x, hx⟩ else 0, fun e he ↦ ?_⟩
    obtain ⟨u, hue, v, hve, hne⟩ := hf e he
    exact ⟨u.1, hue, v.1, hve, by simpa [u.2, v.2] using hne⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun u ↦ f u.1, fun e he ↦ ?_⟩
    obtain ⟨u, hue, v, hve, hne⟩ := hf e he
    exact ⟨⟨u, H.mem_vertexSet_of_mem_edgeSet he hue⟩, hue,
      ⟨v, H.mem_vertexSet_of_mem_edgeSet he hve⟩, hve, hne⟩

/-- The *cardinal chromatic number* $\chi(H)$ of a hypergraph `H` on `V : Type u`, defined as the
least cardinal `κ : Cardinal.{u}` for which `H` admits a proper `κ`-coloring. -/
@[expose] noncomputable def cardinalChromaticNumber (H : Hypergraph V) : Cardinal.{u} :=
  sInf (Set.ofPred (CardinalColorable H))

/-- Definitional unfolding of `cardinalChromaticNumber`. -/
theorem cardinalChromaticNumber_def (H : Hypergraph V) :
    cardinalChromaticNumber H = sInf (Set.ofPred (CardinalColorable H)) := rfl

/-- When `H` has hyperedges of size at least `2`, `H` is `(cardinalChromaticNumber H)`-colorable. -/
theorem HasTwoLeEdges.cardinalChromaticNumber_mem {H : Hypergraph V}
    (h2 : HasTwoLeEdges H) : CardinalColorable H (cardinalChromaticNumber H) := by
  change cardinalChromaticNumber H ∈ Set.ofPred (CardinalColorable H)
  exact csInf_mem ⟨#V(H), h2.cardinalColorable_mk⟩

/-- Upper-bound threshold characterization of `cardinalChromaticNumber H`. -/
theorem HasTwoLeEdges.cardinalChromaticNumber_le_iff {H : Hypergraph V}
    (h2 : HasTwoLeEdges H) {κ : Cardinal.{u}} :
    cardinalChromaticNumber H ≤ κ ↔ CardinalColorable H κ :=
  ⟨fun hle ↦ h2.cardinalChromaticNumber_mem.mono hle,
    fun hcol ↦ csInf_le (OrderBot.bddBelow _) hcol⟩

/-- Strict lower-bound characterization of `cardinalChromaticNumber H`. -/
theorem HasTwoLeEdges.lt_cardinalChromaticNumber_iff {H : Hypergraph V}
    (h2 : HasTwoLeEdges H) {κ : Cardinal.{u}} :
    κ < cardinalChromaticNumber H ↔ ¬ CardinalColorable H κ := by
  rw [← not_le, h2.cardinalChromaticNumber_le_iff]

/-- For a hypergraph `H` with edges of size at least `2`, `cardinalChromaticNumber H ≤ #V(H)`. -/
theorem HasTwoLeEdges.cardinalChromaticNumber_le_mk {H : Hypergraph V}
    (h2 : HasTwoLeEdges H) : cardinalChromaticNumber H ≤ #V(H) :=
  h2.cardinalChromaticNumber_le_iff.mpr h2.cardinalColorable_mk

/-- Uncountability threshold `ℵ₁ ≤ cardinalChromaticNumber H` characterized via absence of a
proper `ℕ`-coloring on `V`. -/
theorem HasTwoLeEdges.aleph_one_le_cardinalChromaticNumber_iff {H : Hypergraph V}
    (h2 : HasTwoLeEdges H) :
    Cardinal.aleph 1 ≤ cardinalChromaticNumber H ↔ ¬ ∃ f : V → ℕ, H.IsProperColoring f := by
  rw [Cardinal.aleph_one_le_iff, h2.lt_cardinalChromaticNumber_iff,
    cardinalColorable_aleph0_iff_isProperColoring]

/-- Subhypergraph monotonicity of `cardinalChromaticNumber`. -/
theorem cardinalChromaticNumber_le_of_isSubhypergraph {H₁ H₂ : Hypergraph V}
    (hsub : H₁.IsSubhypergraph H₂) (h2 : HasTwoLeEdges H₂) :
    cardinalChromaticNumber H₁ ≤ cardinalChromaticNumber H₂ :=
  (h2.of_isSubhypergraph hsub).cardinalChromaticNumber_le_iff.mpr
    (cardinalColorable_of_isSubhypergraph hsub h2.cardinalChromaticNumber_mem)

/-- Hypergraph isomorphisms preserve `cardinalChromaticNumber`. -/
theorem cardinalChromaticNumber_congr {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : H₁.Iso H₂) : cardinalChromaticNumber H₁ = cardinalChromaticNumber H₂ := by
  rw [cardinalChromaticNumber_def, cardinalChromaticNumber_def]
  congr 1; ext κ; simp only [Set.mem_ofPred_eq]; exact cardinalColorable_congr φ

/-- For a simple graph `G`, `cardinalChromaticNumber G.toHypergraph ≤ ℵ₀` iff `G` admits a proper
`ℕ`-coloring. -/
theorem simpleGraph_cardinalChromaticNumber_le_aleph0_iff {G : SimpleGraph V} :
    cardinalChromaticNumber G.toHypergraph ≤ (ℵ₀ : Cardinal.{u}) ↔
      Nonempty (G.Coloring ℕ) := by
  rw [(hasTwoLeEdges_simpleGraph_toHypergraph G).cardinalChromaticNumber_le_iff,
    cardinalColorable_aleph0_iff_isProperColoring]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨SimpleGraph.Coloring.mk f fun {u v} hadj ↦ ?_⟩
    obtain ⟨x, hx, y, hy, hne⟩ := hf {u, v} (SimpleGraph.mem_toHypergraph_edgeSet_iff.mpr
      ⟨u, v, hadj, rfl⟩)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact hne
    · exact hne.symm
    · exact (hne rfl).elim
  · rintro ⟨c⟩
    refine ⟨c, fun e he ↦ ?_⟩
    obtain ⟨u, v, hadj, rfl⟩ := SimpleGraph.mem_toHypergraph_edgeSet_iff.mp he
    exact ⟨u, by simp, v, by simp, c.valid hadj⟩

end CardinalChromatic

section Zykov

universe u
variable {V : Type u}

/-- **Zykov submultiplicativity** (`Fact f:zykov`, `main.tex:469-476`): if `H` is a hypergraph on
`V : Type u` whose hyperedges are covered by `E(H) = ⋃ i : ι, E_i` (`ι : Type u`), then
`cardinalChromaticNumber H ≤ ∏ i : ι, cardinalChromaticNumber (H.spanningSub (E_i))`. -/
theorem zykov_product {H : Hypergraph V} (h2 : HasTwoLeEdges H) {ι : Type u}
    (E : ι → Set (Set V)) (hcov : E(H) = ⋃ i : ι, E i) :
    cardinalChromaticNumber H ≤
      Cardinal.prod fun i : ι ↦ cardinalChromaticNumber (H.spanningSub (E i)) := by
  have h2i : ∀ i : ι, HasTwoLeEdges (H.spanningSub (E i)) := fun i ↦
    h2.of_isSubhypergraph (Hypergraph.isSubhypergraph_spanningSub H (E i))
  have hcol : ∀ i : ι,
      ∃ (α : Type u) (f : V(H) → α), #α = cardinalChromaticNumber (H.spanningSub (E i)) ∧
        ∀ e ∈ E(H.spanningSub (E i)),
          ∃ u : V(H), (u : V) ∈ e ∧ ∃ v : V(H), (v : V) ∈ e ∧ f u ≠ f v := by
    intro i
    obtain ⟨α₀, f₀, hα₀, hf₀⟩ := (h2i i).cardinalChromaticNumber_mem
    let κᵢ := cardinalChromaticNumber (H.spanningSub (E i))
    have hα₀_le : #α₀ ≤ #κᵢ.ord.ToType := by simpa using hα₀
    obtain ⟨s, hs⟩ := Cardinal.le_mk_iff_exists_set.mp hα₀_le
    obtain ⟨e⟩ := Cardinal.eq.mp hs.symm
    let g : α₀ ↪ κᵢ.ord.ToType := e.toEmbedding.trans (Function.Embedding.subtype _)
    refine ⟨κᵢ.ord.ToType, fun u ↦ g (f₀ u), by simp [κᵢ], fun e' he' ↦ ?_⟩
    obtain ⟨u, hue, v, hve, hne⟩ := hf₀ e' he'
    exact ⟨u, hue, v, hve, fun hEq ↦ hne (g.injective hEq)⟩
  choose α f hα hf using hcol
  refine h2.cardinalChromaticNumber_le_iff.mpr ⟨∀ i : ι, α i, fun u i ↦ f i u, ?_, fun e he ↦ ?_⟩
  · rw [Cardinal.mk_pi]
    exact le_of_eq (by congr 1; funext i; exact hα i)
  · rw [hcov, Set.mem_iUnion] at he
    obtain ⟨i, hei⟩ := he
    have he_sub : e ∈ E(H.spanningSub (E i)) := ⟨hei, hcov ▸ Set.mem_iUnion.mpr ⟨i, hei⟩⟩
    obtain ⟨u, hue, v, hve, hne⟩ := hf i e he_sub
    exact ⟨u, hue, v, hve, fun hEq ↦ hne (congrFun hEq i)⟩

/-- **Zykov countable-edge removal** (`Corollary cor:zykov`, `main.tex:480-484`): if
`ℵ₁ ≤ cardinalChromaticNumber H` and `E' ⊆ E(H)` satisfies
`cardinalChromaticNumber (H.spanningSub E') ≤ ℵ₀`, then
`ℵ₁ ≤ cardinalChromaticNumber (H.spanningSub (E(H) \ E'))`. -/
theorem zykov_diff_uncountable {H : Hypergraph V} (h2 : HasTwoLeEdges H)
    (hH : Cardinal.aleph 1 ≤ cardinalChromaticNumber H) {E' : Set (Set V)}
    (hsub : E' ⊆ E(H)) (hE' : cardinalChromaticNumber (H.spanningSub E') ≤ (ℵ₀ : Cardinal.{u})) :
    Cardinal.aleph 1 ≤ cardinalChromaticNumber (H.spanningSub (E(H) \ E')) := by
  by_contra hlt
  push Not at hlt
  have hE'' : cardinalChromaticNumber (H.spanningSub (E(H) \ E')) ≤ (ℵ₀ : Cardinal.{u}) :=
    Cardinal.lt_aleph_one_iff.mp hlt
  let F : ULift.{u} Bool → Set (Set V) := fun b ↦ if b.down then E' else E(H) \ E'
  have hcov : E(H) = ⋃ b : ULift.{u} Bool, F b := by
    ext e
    simp only [F, Set.mem_iUnion]
    refine ⟨fun he ↦ ?_, ?_⟩
    · by_cases he' : e ∈ E'
      · exact ⟨ULift.up true, by simp [he']⟩
      · exact ⟨ULift.up false, by simp [he, he']⟩
    · rintro ⟨⟨b⟩, hb⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_sdiff] at hb
        exact hb.1
      · simp only [↓reduceIte] at hb
        exact hsub hb
  have hprod := zykov_product h2 F hcov
  have hprod_le :
      (Cardinal.prod fun b : ULift.{u} Bool ↦ cardinalChromaticNumber (H.spanningSub (F b))) ≤
        (ℵ₀ : Cardinal.{u}) * ℵ₀ := by
    rw [Cardinal.prod_eq_of_fintype]
    let g : Bool → Cardinal.{u} := fun b ↦
      cardinalChromaticNumber (H.spanningSub (F (ULift.up b)))
    have hcomp :
        (∏ b : ULift.{u} Bool, cardinalChromaticNumber (H.spanningSub (F b))) =
          ∏ b : Bool, g b :=
      (Equiv.ulift : ULift.{u} Bool ≃ Bool).prod_comp g
    rw [hcomp, Fintype.prod_bool]
    simp only [g, F, ↓reduceIte, Bool.false_eq_true]
    rw [← Cardinal.lift_aleph0.{u, u}, ← Cardinal.lift_mul]
    exact Cardinal.lift_le.mpr (mul_le_mul' hE' hE'')
  have hle0 : cardinalChromaticNumber H ≤ (ℵ₀ : Cardinal.{u}) :=
    hprod.trans (hprod_le.trans (by simp))
  exact not_lt_of_ge hle0 (Cardinal.aleph_one_le_iff.mp hH)

end Zykov

section Obligatory

universe u
variable {W W' : Type*}

/-- A finite `k`-uniform hypergraph `F` is *obligatory* (at uniformity `k`, `main.tex:341-343`) if
every `k`-uniform hypergraph `H` with `ℵ₁ ≤ cardinalChromaticNumber H` contains a subhypergraph
isomorphic to `F`. -/
@[expose] def IsObligatory (k : ℕ) (F : Hypergraph W) : Prop :=
  ∀ (V : Type u) (H : Hypergraph V), H.IsUniform k →
    Cardinal.aleph 1 ≤ cardinalChromaticNumber H →
      ∃ H' : Hypergraph V, H'.IsSubhypergraph H ∧ Nonempty (F.Iso H')

/-- Definitional unfolding of `IsObligatory`. -/
theorem isObligatory_def (k : ℕ) (F : Hypergraph W) :
    IsObligatory.{u} k F =
      ∀ (V : Type u) (H : Hypergraph V), H.IsUniform k →
        Cardinal.aleph 1 ≤ cardinalChromaticNumber H →
          ∃ H' : Hypergraph V, H'.IsSubhypergraph H ∧ Nonempty (F.Iso H') := rfl

/-- Isomorphic hypergraphs have the same `IsObligatory` status. -/
theorem isObligatory_congr {k : ℕ} {F₁ : Hypergraph W} {F₂ : Hypergraph W'}
    (φ : F₁.Iso F₂) : IsObligatory.{u} k F₁ ↔ IsObligatory.{u} k F₂ := by
  refine ⟨fun h V H hu hχ ↦ ?_, fun h V H hu hχ ↦ ?_⟩
  · obtain ⟨H', hsub, ⟨ψ⟩⟩ := h V H hu hχ
    exact ⟨H', hsub, ⟨φ.symm.trans ψ⟩⟩
  · obtain ⟨H', hsub, ⟨ψ⟩⟩ := h V H hu hχ
    exact ⟨H', hsub, ⟨φ.trans ψ⟩⟩

/-- Push a subhypergraph `F₁ ≤ F₂` forward along an isomorphism `ψ : F₂.Iso H₂'` into a
subhypergraph of `H₂'` isomorphic to `F₁`. -/
private theorem exists_iso_subhypergraph_of_isSubhypergraph {W₀ V₀ : Type*}
    {F₁ F₂ : Hypergraph W₀} {H₂' : Hypergraph V₀} (hsub : F₁.IsSubhypergraph F₂)
    (ψ : F₂.Iso H₂') :
    ∃ H₁' : Hypergraph V₀, H₁'.IsSubhypergraph H₂' ∧ Nonempty (F₁.Iso H₁') := by
  obtain ⟨hVsub, hEsub⟩ := Hypergraph.isSubhypergraph_iff.mp hsub
  let V₁ : Set V₀ := Subtype.val '' (ψ.toEquiv '' (Subtype.val ⁻¹' V(F₁)))
  let E₁ : Set (Set V₀) := Hypergraph.mapSet ψ.toEquiv '' E(F₁)
  let H₁' : Hypergraph V₀ :=
    { vertexSet := V₁
      edgeSet := E₁
      subset_vertexSet_of_mem_edgeSet' := by
        rintro _ ⟨e, he, rfl⟩ x hx
        rw [Hypergraph.mem_mapSet_iff] at hx
        obtain ⟨u, hue, rfl⟩ := hx
        exact ⟨ψ.toEquiv u, ⟨u, F₁.mem_vertexSet_of_mem_edgeSet he hue, rfl⟩, rfl⟩ }
  have hV₁_sub : V₁ ⊆ V(H₂') := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hsub₁ : H₁'.IsSubhypergraph H₂' :=
    Hypergraph.isSubhypergraph_iff.mpr
      ⟨hV₁_sub, fun e' he' ↦ by
        rcases he' with ⟨e, he, rfl⟩
        rw [← ψ.map_edgeSet]
        exact Set.mem_image_of_mem _ (hEsub he)⟩
  let toFun : V(F₁) → V(H₁') := fun u ↦
    ⟨(ψ.toEquiv ⟨u.1, hVsub u.2⟩).1,
      ⟨ψ.toEquiv ⟨u.1, hVsub u.2⟩, ⟨⟨u.1, hVsub u.2⟩, u.2, rfl⟩, rfl⟩⟩
  let invFun : V(H₁') → V(F₁) := fun y ↦
    ⟨(ψ.toEquiv.symm ⟨y.1, hV₁_sub y.2⟩).1, by
      rcases y.2 with ⟨z, ⟨w, hw, hzw⟩, hzy⟩
      have hz_eq : (⟨y.1, hV₁_sub y.2⟩ : V(H₂')) = z := Subtype.ext hzy.symm
      have hw_eq : ψ.toEquiv.symm z = w := ψ.toEquiv.symm_apply_eq.mpr hzw.symm
      rw [hz_eq, hw_eq]
      exact hw⟩
  let toEquiv : V(F₁) ≃ V(H₁') :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun u ↦ Subtype.ext (by
        dsimp [toFun, invFun]
        have h1 : (⟨(ψ.toEquiv ⟨u.1, hVsub u.2⟩).1,
            hV₁_sub ⟨ψ.toEquiv ⟨u.1, hVsub u.2⟩, ⟨⟨u.1, hVsub u.2⟩, u.2, rfl⟩, rfl⟩⟩ :
              V(H₂')) = ψ.toEquiv ⟨u.1, hVsub u.2⟩ := Subtype.ext rfl
        rw [h1, Equiv.symm_apply_apply])
      right_inv := fun y ↦ Subtype.ext (by
        dsimp [toFun, invFun]
        rcases y.2 with ⟨z, ⟨w, hw, hzw⟩, hzy⟩
        have hz_eq : (⟨y.1, hV₁_sub y.2⟩ : V(H₂')) = z := Subtype.ext hzy.symm
        have hw_eq : ψ.toEquiv.symm z = w := ψ.toEquiv.symm_apply_eq.mpr hzw.symm
        have hw'_eq : (⟨(ψ.toEquiv.symm ⟨y.1, hV₁_sub y.2⟩).1, hVsub (by
            rw [hz_eq, hw_eq]; exact hw)⟩ : V(F₂)) = w :=
          Subtype.ext (congrArg Subtype.val (hz_eq ▸ hw_eq))
        rw [hw'_eq, hzw, hzy]) }
  have hmap : ∀ e ⊆ V(F₁), Hypergraph.mapSet toEquiv e = Hypergraph.mapSet ψ.toEquiv e := by
    intro e he
    ext x
    simp only [Hypergraph.mem_mapSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hue, rfl⟩
      exact ⟨⟨u.1, hVsub u.2⟩, hue, rfl⟩
    · rintro ⟨u, hue, rfl⟩
      exact ⟨⟨u.1, he hue⟩, hue, rfl⟩
  refine ⟨H₁', hsub₁, ⟨⟨toEquiv, ?_⟩⟩⟩
  ext e'
  simp only [E₁, H₁', Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, he, (hmap e (F₁.subset_vertexSet_of_mem_edgeSet he)).symm⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, he, hmap e (F₁.subset_vertexSet_of_mem_edgeSet he)⟩

/-- Every subhypergraph of an obligatory hypergraph is obligatory. -/
theorem IsObligatory.of_isSubhypergraph {k : ℕ} {F₁ F₂ : Hypergraph W}
    (h₂ : IsObligatory.{u} k F₂) (hsub : F₁.IsSubhypergraph F₂) : IsObligatory.{u} k F₁ := by
  intro V H hu hχ
  obtain ⟨H₂', hH₂'sub, ⟨ψ⟩⟩ := h₂ V H hu hχ
  obtain ⟨H₁', hH₁'sub, ⟨φ⟩⟩ := exists_iso_subhypergraph_of_isSubhypergraph hsub ψ
  exact ⟨H₁', hH₁'sub.trans hH₂'sub, ⟨φ⟩⟩

end Obligatory

section Expansions

universe u
variable {W W' : Type*}

/-- The single expanded hyperedge of `F^{(k)}` corresponding to an edge `e : F.edgeSet`, formed by
embedding the two endpoints of `e` in `W` (`Sum.inl`) together with `k - 2` private vertices
`Sum.inr (e, i)` (`i : Fin (k - 2)`). -/
@[expose] def graphExpansionEdge (F : SimpleGraph W) (k : ℕ) (e : F.edgeSet) :
    Set (W ⊕ F.edgeSet × Fin (k - 2)) :=
  (Sum.inl '' (e.1 : Set W)) ∪ Set.range fun i : Fin (k - 2) ↦ Sum.inr (e, i)

/-- Definitional unfolding of `graphExpansionEdge`. -/
theorem graphExpansionEdge_def (F : SimpleGraph W) (k : ℕ) (e : F.edgeSet) :
    graphExpansionEdge F k e =
      (Sum.inl '' (e.1 : Set W)) ∪ Set.range fun i : Fin (k - 2) ↦ Sum.inr (e, i) := rfl

@[simp]
theorem inl_mem_graphExpansionEdge_iff {F : SimpleGraph W} {k : ℕ} {e : F.edgeSet} {w : W} :
    Sum.inl w ∈ graphExpansionEdge F k e ↔ w ∈ e.1 := by
  simp [graphExpansionEdge_def]

@[simp]
theorem inr_mem_graphExpansionEdge_iff {F : SimpleGraph W} {k : ℕ} {e e' : F.edgeSet}
    {i : Fin (k - 2)} :
    Sum.inr (e', i) ∈ graphExpansionEdge F k e ↔ e' = e := by
  simp [graphExpansionEdge_def, eq_comm]

/-- Distinct edges of `F` produce distinct expanded hyperedges in `F^{(k)}`. -/
theorem graphExpansionEdge_injective (F : SimpleGraph W) (k : ℕ) :
    Function.Injective (graphExpansionEdge F k) := by
  intro e₁ e₂ hEq
  apply Subtype.ext
  ext w
  have hiff : (Sum.inl w : W ⊕ F.edgeSet × Fin (k - 2)) ∈ graphExpansionEdge F k e₁ ↔
      Sum.inl w ∈ graphExpansionEdge F k e₂ := by rw [hEq]
  simpa using hiff

/-- Every expanded hyperedge of `F^{(k)}` (`2 ≤ k`) is finite of cardinality `k`. -/
theorem graphExpansionEdge_finite_and_ncard {F : SimpleGraph W} {k : ℕ} (hk : 2 ≤ k)
    (e : F.edgeSet) :
    (graphExpansionEdge F k e).Finite ∧ (graphExpansionEdge F k e).ncard = k := by
  rcases e with ⟨e, he⟩
  refine Sym2.ind (fun u v huv ↦ ?_) e he
  have huv_ne : u ≠ v := (F.mem_edgeSet.mp huv).ne
  have he_set : (s(u, v) : Set W) = {u, v} := by ext w; simp
  have hleft_fin : (Sum.inl '' (s(u, v) : Set W) :
      Set (W ⊕ F.edgeSet × Fin (k - 2))).Finite := by
    rw [he_set]
    exact (Set.toFinite {u, v}).image Sum.inl
  have hright_fin : (Set.range fun i : Fin (k - 2) ↦
      (Sum.inr (⟨s(u, v), huv⟩, i) : W ⊕ F.edgeSet × Fin (k - 2))).Finite :=
    Set.finite_range _
  have hdisj : Disjoint (Sum.inl '' (s(u, v) : Set W))
      (Set.range fun i : Fin (k - 2) ↦
        (Sum.inr (⟨s(u, v), huv⟩, i) : W ⊕ F.edgeSet × Fin (k - 2))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, hEq⟩
    exact Sum.inr_ne_inl hEq
  have hleft_card : (Sum.inl '' (s(u, v) : Set W) :
      Set (W ⊕ F.edgeSet × Fin (k - 2))).ncard = 2 := by
    rw [Set.ncard_image_of_injective _ Sum.inl_injective, he_set, Set.ncard_pair huv_ne]
  have hright_card : (Set.range fun i : Fin (k - 2) ↦
      (Sum.inr (⟨s(u, v), huv⟩, i) : W ⊕ F.edgeSet × Fin (k - 2))).ncard = k - 2 := by
    rw [Set.ncard_range_of_injective (fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨hleft_fin.union hright_fin, ?_⟩
  rw [graphExpansionEdge_def, Set.ncard_union_eq hdisj hleft_fin hright_fin, hleft_card,
    hright_card]
  omega

/-- The **`k`-uniform expansion** $F^{(k)}$ of a simple graph `F` (`main.tex:368-373`), obtained by
adjoining `k - 2` private vertices to every edge of `F`. -/
@[expose] def graphExpansion (F : SimpleGraph W) (k : ℕ) :
    Hypergraph (W ⊕ F.edgeSet × Fin (k - 2)) where
  vertexSet := Set.univ
  edgeSet := Set.range (graphExpansionEdge F k)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `graphExpansion`. -/
theorem graphExpansion_def (F : SimpleGraph W) (k : ℕ) :
    graphExpansion F k =
      { vertexSet := Set.univ
        edgeSet := Set.range (graphExpansionEdge F k)
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp]
theorem graphExpansion_vertexSet (F : SimpleGraph W) (k : ℕ) :
    V(graphExpansion F k) = Set.univ := rfl

@[simp, grind =]
theorem mem_graphExpansion_edgeSet_iff {F : SimpleGraph W} {k : ℕ}
    {s : Set (W ⊕ F.edgeSet × Fin (k - 2))} :
    s ∈ E(graphExpansion F k) ↔ ∃ e : F.edgeSet, graphExpansionEdge F k e = s := Iff.rfl

/-- For every `2 ≤ k`, `graphExpansion F k` is `k`-uniform. -/
theorem graphExpansion_isUniform (F : SimpleGraph W) {k : ℕ} (hk : 2 ≤ k) :
    (graphExpansion F k).IsUniform k := by
  rw [Hypergraph.isUniform_def]
  intro s hs
  obtain ⟨e, rfl⟩ := mem_graphExpansion_edgeSet_iff.mp hs
  exact graphExpansionEdge_finite_and_ncard hk e

/-- Canonical bijection $\varphi : E(F) \simeq E(F^{(k)})$ (`main.tex:371-373`). -/
@[expose] noncomputable def graphExpansionEdgeEquiv (F : SimpleGraph W) (k : ℕ) :
    F.edgeSet ≃ E(graphExpansion F k) :=
  Equiv.ofBijective
    (fun e ↦ ⟨graphExpansionEdge F k e, mem_graphExpansion_edgeSet_iff.mpr ⟨e, rfl⟩⟩)
    ⟨fun _ _ hEq ↦ graphExpansionEdge_injective F k (Subtype.mk.inj hEq),
     fun ⟨_, hs⟩ ↦ by
       obtain ⟨e, rfl⟩ := mem_graphExpansion_edgeSet_iff.mp hs
       exact ⟨e, rfl⟩⟩

@[simp]
theorem graphExpansionEdgeEquiv_apply_coe (F : SimpleGraph W) (k : ℕ) (e : F.edgeSet) :
    ((graphExpansionEdgeEquiv F k e : E(graphExpansion F k)) :
      Set (W ⊕ F.edgeSet × Fin (k - 2))) = graphExpansionEdge F k e := rfl

/-- Every edge of `F` embeds into its image under `graphExpansionEdgeEquiv` (`e ⊆ φ(e)`). -/
theorem graphExpansion_edge_subset (F : SimpleGraph W) (k : ℕ) (e : F.edgeSet) :
    (Sum.inl '' (e.1 : Set W)) ⊆
      ((graphExpansionEdgeEquiv F k e : E(graphExpansion F k)) :
        Set (W ⊕ F.edgeSet × Fin (k - 2))) := by
  rw [graphExpansionEdgeEquiv_apply_coe, graphExpansionEdge_def]
  exact Set.subset_union_left

/-- Distinct edges of `F` intersect in the exact same core vertices as their expanded hyperedges
in `F^{(k)}` (`φ(e) ∩ φ(e') = Sum.inl '' (e ∩ e')`). -/
theorem graphExpansion_edge_inter {F : SimpleGraph W} {k : ℕ} {e e' : F.edgeSet} (hne : e ≠ e') :
    (((graphExpansionEdgeEquiv F k e : E(graphExpansion F k)) :
        Set (W ⊕ F.edgeSet × Fin (k - 2))) ∩
      ((graphExpansionEdgeEquiv F k e' : E(graphExpansion F k)) :
        Set (W ⊕ F.edgeSet × Fin (k - 2)))) =
      Sum.inl '' ((e.1 : Set W) ∩ (e'.1 : Set W)) := by
  rw [graphExpansionEdgeEquiv_apply_coe, graphExpansionEdgeEquiv_apply_coe]
  ext x
  cases x with
  | inl w => simp [Set.mem_image]
  | inr p =>
    rcases p with ⟨e₀, i⟩
    simp only [Set.mem_inter_iff, inr_mem_graphExpansionEdge_iff, Set.mem_image,
      reduceCtorEq, and_false, exists_false, iff_false, not_and]
    rintro rfl rfl
    exact hne rfl

/-- At `k = 2`, `graphExpansion F 2` is canonically isomorphic to `F.toHypergraph`. -/
def graphExpansionTwoIso (F : SimpleGraph W) :
    (graphExpansion F 2).Iso F.toHypergraph where
  toEquiv :=
    { toFun := fun v ↦ ⟨v.1.elim id (fun p ↦ p.2.elim0), Set.mem_univ _⟩
      invFun := fun w ↦ ⟨Sum.inl w.1, Set.mem_univ _⟩
      left_inv := fun ⟨v, _⟩ ↦ by cases v with | inl w => rfl | inr p => exact p.2.elim0
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_edgeSet' := by
    ext s
    simp only [Hypergraph.mapSet_def, Set.mem_image, mem_graphExpansion_edgeSet_iff,
      SimpleGraph.mem_toHypergraph_edgeSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨e, he⟩, rfl⟩, rfl⟩
      refine Sym2.ind (fun u v huv ↦ ⟨u, v, F.mem_edgeSet.mp huv, ?_⟩) e he
      ext w
      simp only [Set.mem_image, Set.mem_preimage,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ⟨⟨b | p, hx⟩, hxv, hxa⟩, rfl⟩
        · have hba : b = a.1 := congrArg Subtype.val hxa
          have hb_mem : b ∈ s(u, v) := inl_mem_graphExpansionEdge_iff.mp hxv
          simpa [hba] using Sym2.mem_iff.mp hb_mem
        · exact p.2.elim0
      · rintro (hwu | hwv)
        · exact ⟨⟨u, Set.mem_univ _⟩,
            ⟨⟨Sum.inl u, Set.mem_univ _⟩,
              inl_mem_graphExpansionEdge_iff.mpr (Sym2.mem_mk_left u v), rfl⟩, hwu.symm⟩
        · exact ⟨⟨v, Set.mem_univ _⟩,
            ⟨⟨Sum.inl v, Set.mem_univ _⟩,
              inl_mem_graphExpansionEdge_iff.mpr (Sym2.mem_mk_right u v), rfl⟩, hwv.symm⟩
    · rintro ⟨u, v, hadj, rfl⟩
      refine ⟨graphExpansionEdge F 2 ⟨s(u, v), F.mem_edgeSet.mpr hadj⟩,
        ⟨⟨s(u, v), F.mem_edgeSet.mpr hadj⟩, rfl⟩, ?_⟩
      ext w
      simp only [Set.mem_image, Set.mem_preimage,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ⟨⟨b | p, hx⟩, hxv, hxa⟩, rfl⟩
        · have hba : b = a.1 := congrArg Subtype.val hxa
          have hb_mem : b ∈ s(u, v) := inl_mem_graphExpansionEdge_iff.mp hxv
          simpa [hba] using Sym2.mem_iff.mp hb_mem
        · exact p.2.elim0
      · rintro (hwu | hwv)
        · exact ⟨⟨u, Set.mem_univ _⟩,
            ⟨⟨Sum.inl u, Set.mem_univ _⟩,
              inl_mem_graphExpansionEdge_iff.mpr (Sym2.mem_mk_left u v), rfl⟩, hwu.symm⟩
        · exact ⟨⟨v, Set.mem_univ _⟩,
            ⟨⟨Sum.inl v, Set.mem_univ _⟩,
              inl_mem_graphExpansionEdge_iff.mpr (Sym2.mem_mk_right u v), rfl⟩, hwv.symm⟩

/-- A graph embedding `c : SimpleGraph.Copy F₁ F₂` induces a subhypergraph of `F₂^{(k)}`
isomorphic to `F₁^{(k)}`. -/
theorem exists_isSubhypergraph_graphExpansion_of_copy {F₁ : SimpleGraph W}
    {F₂ : SimpleGraph W'} (c : SimpleGraph.Copy F₁ F₂) (k : ℕ) :
    ∃ H' : Hypergraph (W' ⊕ F₂.edgeSet × Fin (k - 2)),
      H'.IsSubhypergraph (graphExpansion F₂ k) ∧ Nonempty ((graphExpansion F₁ k).Iso H') := by
  let emb : (W ⊕ F₁.edgeSet × Fin (k - 2)) → (W' ⊕ F₂.edgeSet × Fin (k - 2)) :=
    Sum.elim (fun w ↦ Sum.inl (c w)) (fun p ↦ Sum.inr (c.mapEdgeSet p.1, p.2))
  have hemb_inj : Function.Injective emb := by
    rintro (w₁ | ⟨e₁, i₁⟩) (w₂ | ⟨e₂, i₂⟩) hEq
    · exact congrArg Sum.inl (c.injective (Sum.inl.inj hEq))
    · exact (Sum.inl_ne_inr hEq).elim
    · exact (Sum.inr_ne_inl hEq).elim
    · obtain ⟨he_eq, hi_eq⟩ := Prod.ext_iff.mp (Sum.inr.inj hEq)
      exact congrArg Sum.inr (Prod.ext (c.mapEdgeSet.injective he_eq) hi_eq)
  let emb' : (W ⊕ F₁.edgeSet × Fin (k - 2)) ↪ (W' ⊕ F₂.edgeSet × Fin (k - 2)) := ⟨emb, hemb_inj⟩
  have himg_edge : ∀ e : F₁.edgeSet,
      (emb' '' graphExpansionEdge F₁ k e) = graphExpansionEdge F₂ k (c.mapEdgeSet e) := by
    intro e
    ext x
    cases x with
    | inl w' =>
      simp only [emb', emb, Function.Embedding.coeFn_mk, Set.mem_image,
        inl_mem_graphExpansionEdge_iff, Sum.exists, Sum.elim_inl, Sum.elim_inr,
        reduceCtorEq, and_false, exists_false, or_false, Sum.inl.injEq]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact Sym2.mem_map.mpr ⟨w, hw, rfl⟩
      · intro hw'
        obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.mp hw'
        exact ⟨w, hw, rfl⟩
    | inr p =>
      rcases p with ⟨e₂, i⟩
      simp only [emb', emb, Function.Embedding.coeFn_mk, Set.mem_image,
        inr_mem_graphExpansionEdge_iff, Sum.exists, Sum.elim_inl, Sum.elim_inr,
        reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨e₁, j⟩, he₁, he_eq, _⟩
        rw [inr_mem_graphExpansionEdge_iff] at he₁
        rw [← he_eq, he₁]
      · rintro rfl
        exact ⟨⟨e, i⟩, inr_mem_graphExpansionEdge_iff.mpr rfl, rfl, rfl⟩
  let H' : Hypergraph (W' ⊕ F₂.edgeSet × Fin (k - 2)) :=
    { vertexSet := Set.range emb'
      edgeSet := (fun e : F₁.edgeSet ↦ graphExpansionEdge F₂ k (c.mapEdgeSet e)) '' Set.univ
      subset_vertexSet_of_mem_edgeSet' := by
        rintro _ ⟨e, -, rfl⟩ x hx
        have hx' : x ∈ emb' '' graphExpansionEdge F₁ k e := (himg_edge e).symm ▸ hx
        obtain ⟨y, -, rfl⟩ := hx'
        exact Set.mem_range_self y }
  have hsub : H'.IsSubhypergraph (graphExpansion F₂ k) :=
    Hypergraph.isSubhypergraph_iff.mpr
      ⟨Set.subset_univ _, fun s hs ↦ by
        rcases hs with ⟨e, -, rfl⟩
        exact ⟨c.mapEdgeSet e, rfl⟩⟩
  let toEquiv : V(graphExpansion F₁ k) ≃ V(H') :=
    (Equiv.Set.univ _).trans (Equiv.ofInjective emb' emb'.injective)
  refine ⟨H', hsub, ⟨⟨toEquiv, ?_⟩⟩⟩
  ext s
  simp only [Hypergraph.mapSet_def, Set.mem_image, mem_graphExpansion_edgeSet_iff, H',
    Set.mem_univ, true_and]
  have hmap : ∀ e : F₁.edgeSet,
      (Subtype.val '' (toEquiv '' (Subtype.val ⁻¹' graphExpansionEdge F₁ k e :
        Set V(graphExpansion F₁ k)))) = emb' '' graphExpansionEdge F₁ k e := by
    intro e
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u.1, hu, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨toEquiv ⟨a, Set.mem_univ a⟩, ⟨⟨a, Set.mem_univ a⟩, ha, rfl⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨e, rfl⟩, rfl⟩
    exact ⟨e, ((hmap e).trans (himg_edge e)).symm⟩
  · rintro ⟨e, rfl⟩
    exact ⟨graphExpansionEdge F₁ k e, ⟨e, rfl⟩, (hmap e).trans (himg_edge e)⟩

/-- If `F₁ ⊑ F₂` and `F₂^{(k)}` is obligatory, then `F₁^{(k)}` is obligatory. -/
theorem IsObligatory.of_simpleGraph_copy {F₁ : SimpleGraph W} {F₂ : SimpleGraph W'}
    (c : SimpleGraph.Copy F₁ F₂) (k : ℕ)
    (h₂ : IsObligatory.{u} k (graphExpansion F₂ k)) :
    IsObligatory.{u} k (graphExpansion F₁ k) := by
  intro V H hu hχ
  obtain ⟨H₂', hH₂'sub, ⟨ψ⟩⟩ := h₂ V H hu hχ
  obtain ⟨H₁', hH₁'sub, ⟨φ⟩⟩ := exists_isSubhypergraph_graphExpansion_of_copy c k
  obtain ⟨H'', hH''sub, ⟨eIso⟩⟩ := exists_iso_subhypergraph_of_isSubhypergraph hH₁'sub ψ
  exact ⟨H'', hH''sub.trans hH₂'sub, ⟨φ.trans eIso⟩⟩

/-- The `k`-uniform expansion $K^{(k)}_{n,n}$ (`main.tex:448-450`). -/
abbrev completeBipartiteExpansion (n k : ℕ) :=
  graphExpansion (completeBipartiteGraph (Fin n) (Fin n)) k

/-- The `k`-uniform expansion $C^{(k)}_\ell$ of the $\ell$-cycle (`main.tex:457-458`). -/
abbrev cycleExpansion (ℓ k : ℕ) :=
  graphExpansion (SimpleGraph.cycleGraph ℓ) k

end Expansions

end Papers.arxiv_2403_11223
