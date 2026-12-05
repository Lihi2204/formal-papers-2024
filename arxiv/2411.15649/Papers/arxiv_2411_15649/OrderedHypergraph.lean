module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Suk, Ji Zeng, "3-uniform monotone
   paths and multicolor Ramsey numbers", arXiv:2411.15649, https://arxiv.org/abs/2411.15649.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.TightPath
public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey

import Mathlib.Data.Finset.Sort

/-!
# Ordered Hypergraphs, Ordered Ramsey Numbers, and Monotone Paths with Jumps

This module develops the ordered uniform hypergraph framework needed to relate multicolor
triangle Ramsey numbers to ordered 3-uniform Ramsey numbers of monotone paths and monotone paths
with jumps:

1. **Two-color uniform hyperedge colorings**: `colorHypergraph c col` extracts the monochromatic
   `r`-uniform hypergraph of color `col : Fin 2` from a coloring `c`, with membership and
   `Finset.IsUniformMono` bridge lemmas.
2. **Ordered uniform hypergraph copies and containment**: `OrderedHypergraphCopy H G` models a
   strictly order-preserving injective hypergraph homomorphism between `r`-uniform hypergraphs on
   preordered vertex types, together with `IsOrderedContained H G` and closure properties.
3. **Ordered two-color hypergraph Ramsey numbers**: `IsOrderedHypergraphRamsey`,
   `orderedHypergraphRamsey`, `IsOrderedRamseyFamily`, and `orderedRamseyFamily`, together with
   finiteness on finite linear orders, threshold characterizations, and pair-to-family bounds.
4. **Monotone paths, power paths, and monotone paths with jumps**: `monotonePath`, `powerPath`,
   and `IsMonotonePathWithJumps`, showing `powerPath 3 n = monotonePath n`, characterizing edges
   of `powerPath t n` for `t ≤ n`, proving `powerPath 4 (3 * n)` has `n` jumps for `2 ≤ n`, and
   giving separation witnesses at `n = 1` and for `monotonePath 5`.

## Main declarations

- `Papers.arxiv_2411_15649.colorHypergraph`,
  `Papers.arxiv_2411_15649.mem_colorHypergraph_edges_of_isUniformMono`
- `Papers.arxiv_2411_15649.OrderedHypergraphCopy`,
  `Papers.arxiv_2411_15649.IsOrderedContained`
- `Papers.arxiv_2411_15649.IsOrderedHypergraphRamsey`,
  `Papers.arxiv_2411_15649.orderedHypergraphRamsey`,
  `Papers.arxiv_2411_15649.exists_isOrderedHypergraphRamsey`,
  `Papers.arxiv_2411_15649.orderedHypergraphRamsey_le_iff`
- `Papers.arxiv_2411_15649.IsOrderedRamseyFamily`,
  `Papers.arxiv_2411_15649.orderedRamseyFamily`,
  `Papers.arxiv_2411_15649.exists_isOrderedRamseyFamily`,
  `Papers.arxiv_2411_15649.orderedRamseyFamily_le_iff`,
  `Papers.arxiv_2411_15649.orderedRamseyFamily_le_orderedHypergraphRamsey`
- `Papers.arxiv_2411_15649.monotonePath`, `Papers.arxiv_2411_15649.powerPath`,
  `Papers.arxiv_2411_15649.IsMonotonePathWithJumps`,
  `Papers.arxiv_2411_15649.powerPath_three_eq_monotonePath`,
  `Papers.arxiv_2411_15649.powerPath_four_mem_jumps`,
  `Papers.arxiv_2411_15649.not_isMonotonePathWithJumps_two_monotonePath_five`
-/

@[expose] public section

namespace Papers.arxiv_2411_15649

/-! ### 1. Two-color uniform hyperedge colorings -/

section ColorHypergraph

/-- The `r`-uniform hypergraph on `V` consisting of all `r`-element subsets assigned color `col`
under a two-coloring `c : {e : Finset V // e.card = r} → Fin 2`. -/
def colorHypergraph {r : ℕ} {V : Type*} [Fintype V]
    (c : {e : Finset V // e.card = r} → Fin 2) (col : Fin 2) :
    TauCeti.UniformHypergraph r V where
  edges := (Finset.univ.powersetCard r).filter
    (fun e ↦ if h : e.card = r then c ⟨e, h⟩ = col else False)
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- Definitional unfolding of `colorHypergraph`. -/
lemma colorHypergraph_def {r : ℕ} {V : Type*} [Fintype V]
    (c : {e : Finset V // e.card = r} → Fin 2) (col : Fin 2) :
    colorHypergraph c col =
      ⟨(Finset.univ.powersetCard r).filter
        (fun e ↦ if h : e.card = r then c ⟨e, h⟩ = col else False),
        fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for edges of `colorHypergraph c col`. -/
@[simp, grind =]
lemma mem_colorHypergraph_edges_iff {r : ℕ} {V : Type*} [Fintype V]
    {c : {e : Finset V // e.card = r} → Fin 2} {col : Fin 2} {e : Finset V} :
    e ∈ (colorHypergraph c col).edges ↔ ∃ h : e.card = r, c ⟨e, h⟩ = col := by
  simp only [colorHypergraph, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]
  constructor
  · rintro ⟨he, hc⟩
    exact ⟨he, by simpa [he] using hc⟩
  · rintro ⟨he, hc⟩
    exact ⟨he, by simpa [he] using hc⟩

/-- Edge membership characterization for `colorHypergraph c col` given `e.card = r`. -/
lemma mem_colorHypergraph_edges_iff_of_card {r : ℕ} {V : Type*} [Fintype V]
    {c : {e : Finset V // e.card = r} → Fin 2} {col : Fin 2} {e : Finset V} (he : e.card = r) :
    e ∈ (colorHypergraph c col).edges ↔ c ⟨e, he⟩ = col := by
  rw [mem_colorHypergraph_edges_iff]
  exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨he, hc⟩⟩

/-- Every `r`-element subset of a monochromatic vertex set `S` satisfying
`Finset.IsUniformMono r c col S` is a hyperedge of `colorHypergraph c col`. -/
theorem mem_colorHypergraph_edges_of_isUniformMono {r : ℕ} {V : Type*} [Fintype V]
    {c : {e : Finset V // e.card = r} → Fin 2} {col : Fin 2} {S : Finset V}
    (hS : Finset.IsUniformMono r c col S) {e : Finset V} (he : e.card = r) (heS : e ⊆ S) :
    e ∈ (colorHypergraph c col).edges :=
  mem_colorHypergraph_edges_iff.mpr ⟨he, Finset.isUniformMono_iff.mp hS e he heS⟩

end ColorHypergraph

/-! ### 2. Ordered uniform hypergraph copies and containment -/

section OrderedCopy

/-- An ordered copy of an `r`-uniform hypergraph `H` on `W` inside an `r`-uniform hypergraph
`G` on `V`: an injective, strictly order-preserving vertex map sending hyperedges of `H` to
hyperedges of `G`. -/
@[ext]
structure OrderedHypergraphCopy {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    (H : TauCeti.UniformHypergraph r W) (G : TauCeti.UniformHypergraph r V) where
  /-- Underlying vertex map. -/
  toFun : W → V
  /-- Strict monotonicity of the vertex map. -/
  strictMono' : StrictMono toFun
  /-- Injectivity of the vertex map. -/
  injective' : Function.Injective toFun
  /-- Every hyperedge of `H` maps to a hyperedge of `G`. -/
  map_mem' : ∀ ⦃e : Finset W⦄, e ∈ H.edges → e.map ⟨toFun, injective'⟩ ∈ G.edges

/-- Ordered hypergraph copies coerce to vertex functions `W → V`. -/
instance instFunLikeOrderedHypergraphCopy {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    (H : TauCeti.UniformHypergraph r W) (G : TauCeti.UniformHypergraph r V) :
    FunLike (OrderedHypergraphCopy H G) W V where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    cases h
    rfl

namespace OrderedHypergraphCopy

/-- Coercion of `f.toFun` agrees with coercion of `f : OrderedHypergraphCopy H G`. -/
@[simp]
lemma coe_toFun {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    {H : TauCeti.UniformHypergraph r W} {G : TauCeti.UniformHypergraph r V}
    (f : OrderedHypergraphCopy H G) : (f.toFun : W → V) = f := rfl

/-- An ordered hypergraph copy is strictly monotone on vertices. -/
lemma strictMono {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    {H : TauCeti.UniformHypergraph r W} {G : TauCeti.UniformHypergraph r V}
    (f : OrderedHypergraphCopy H G) : StrictMono f := f.strictMono'

/-- An ordered hypergraph copy is injective on vertices. -/
lemma injective {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    {H : TauCeti.UniformHypergraph r W} {G : TauCeti.UniformHypergraph r V}
    (f : OrderedHypergraphCopy H G) : Function.Injective f := f.injective'

/-- Underlying `Function.Embedding` of an ordered hypergraph copy. -/
def toEmbedding {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    {H : TauCeti.UniformHypergraph r W} {G : TauCeti.UniformHypergraph r V}
    (f : OrderedHypergraphCopy H G) : W ↪ V :=
  ⟨f, f.injective'⟩

/-- Evaluation of `OrderedHypergraphCopy.toEmbedding`. -/
@[simp, grind =]
lemma toEmbedding_apply {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    {H : TauCeti.UniformHypergraph r W} {G : TauCeti.UniformHypergraph r V}
    (f : OrderedHypergraphCopy H G) (w : W) : f.toEmbedding w = f w := rfl

/-- An ordered hypergraph copy strictly preserves vertex inequalities. -/
lemma map_lt {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    {H : TauCeti.UniformHypergraph r W} {G : TauCeti.UniformHypergraph r V}
    (f : OrderedHypergraphCopy H G) {a b : W} (hab : a < b) : f a < f b :=
  f.strictMono' hab

/-- An ordered hypergraph copy sends every hyperedge of `H` to a hyperedge of `G`. -/
lemma map_mem {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    {H : TauCeti.UniformHypergraph r W} {G : TauCeti.UniformHypergraph r V}
    (f : OrderedHypergraphCopy H G) {e : Finset W} (he : e ∈ H.edges) :
    e.map ⟨f, f.injective'⟩ ∈ G.edges :=
  f.map_mem' he

/-- Image formulation of `OrderedHypergraphCopy.map_mem` under `[DecidableEq V]`. -/
lemma image_mem {r : ℕ} {W V : Type*} [DecidableEq V] [Preorder W] [Preorder V]
    {H : TauCeti.UniformHypergraph r W} {G : TauCeti.UniformHypergraph r V}
    (f : OrderedHypergraphCopy H G) {e : Finset W} (he : e ∈ H.edges) :
    e.image f ∈ G.edges := by
  have himg : e.image f = e.map ⟨f, f.injective'⟩ :=
    (Finset.map_eq_image ⟨f, f.injective'⟩ e).symm
  rw [himg]
  exact f.map_mem he

/-- Construct an `OrderedHypergraphCopy` from a `StrictMono` map on a linearly ordered source
vertex type `W`, deriving injectivity automatically via `StrictMono.injective`. -/
def ofStrictMono {r : ℕ} {W V : Type*} [LinearOrder W] [Preorder V]
    {H : TauCeti.UniformHypergraph r W} {G : TauCeti.UniformHypergraph r V}
    (f : W → V) (hf : StrictMono f)
    (hmem : ∀ ⦃e : Finset W⦄, e ∈ H.edges → e.map ⟨f, hf.injective⟩ ∈ G.edges) :
    OrderedHypergraphCopy H G where
  toFun := f
  strictMono' := hf
  injective' := hf.injective
  map_mem' := hmem

/-- Evaluation of `OrderedHypergraphCopy.ofStrictMono`. -/
@[simp, grind =]
lemma ofStrictMono_apply {r : ℕ} {W V : Type*} [LinearOrder W] [Preorder V]
    {H : TauCeti.UniformHypergraph r W} {G : TauCeti.UniformHypergraph r V}
    (f : W → V) (hf : StrictMono f)
    (hmem : ∀ ⦃e : Finset W⦄, e ∈ H.edges → e.map ⟨f, hf.injective⟩ ∈ G.edges) (w : W) :
    ofStrictMono f hf hmem w = f w := rfl

/-- The identity ordered hypergraph copy on `H`. -/
def id {r : ℕ} {V : Type*} [Preorder V] (H : TauCeti.UniformHypergraph r V) :
    OrderedHypergraphCopy H H where
  toFun := _root_.id
  strictMono' := strictMono_id
  injective' := Function.injective_id
  map_mem' e he := by
    have hmap : e.map ⟨_root_.id, Function.injective_id⟩ = e := by
      ext x
      simp
    rwa [hmap]

/-- Evaluation of `OrderedHypergraphCopy.id`. -/
@[simp, grind =]
lemma id_apply {r : ℕ} {V : Type*} [Preorder V] (H : TauCeti.UniformHypergraph r V) (v : V) :
    OrderedHypergraphCopy.id H v = v := rfl

/-- Composition of ordered hypergraph copies. -/
def comp {r : ℕ} {U W V : Type*} [Preorder U] [Preorder W] [Preorder V]
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r W}
    {G : TauCeti.UniformHypergraph r V}
    (g : OrderedHypergraphCopy H G) (f : OrderedHypergraphCopy F H) :
    OrderedHypergraphCopy F G where
  toFun := g ∘ f
  strictMono' := g.strictMono'.comp f.strictMono'
  injective' := g.injective'.comp f.injective'
  map_mem' e he := by
    have hmap : e.map ⟨g ∘ f, g.injective'.comp f.injective'⟩ =
        (e.map ⟨f, f.injective'⟩).map ⟨g, g.injective'⟩ := by
      ext x
      simp
    rw [hmap]
    exact g.map_mem' (f.map_mem' he)

/-- Evaluation of `OrderedHypergraphCopy.comp`. -/
@[simp, grind =]
lemma comp_apply {r : ℕ} {U W V : Type*} [Preorder U] [Preorder W] [Preorder V]
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r W}
    {G : TauCeti.UniformHypergraph r V}
    (g : OrderedHypergraphCopy H G) (f : OrderedHypergraphCopy F H) (u : U) :
    (g.comp f) u = g (f u) := rfl

/-- Weakening the target hypergraph of an ordered hypergraph copy along `G₁.edges ⊆ G₂.edges`. -/
def ofSubset {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    {H : TauCeti.UniformHypergraph r W} {G₁ G₂ : TauCeti.UniformHypergraph r V}
    (hsub : G₁.edges ⊆ G₂.edges) (f : OrderedHypergraphCopy H G₁) :
    OrderedHypergraphCopy H G₂ where
  toFun := f
  strictMono' := f.strictMono'
  injective' := f.injective'
  map_mem' _ he := hsub (f.map_mem' he)

/-- Evaluation of `OrderedHypergraphCopy.ofSubset`. -/
@[simp, grind =]
lemma ofSubset_apply {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    {H : TauCeti.UniformHypergraph r W} {G₁ G₂ : TauCeti.UniformHypergraph r V}
    (hsub : G₁.edges ⊆ G₂.edges) (f : OrderedHypergraphCopy H G₁) (w : W) :
    (f.ofSubset hsub) w = f w := rfl

/-- Restricting the source hypergraph of an ordered hypergraph copy along `H₁.edges ⊆ H₂.edges`. -/
def ofSubsetLeft {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    {H₁ H₂ : TauCeti.UniformHypergraph r W} {G : TauCeti.UniformHypergraph r V}
    (hsub : H₁.edges ⊆ H₂.edges) (f : OrderedHypergraphCopy H₂ G) :
    OrderedHypergraphCopy H₁ G where
  toFun := f
  strictMono' := f.strictMono'
  injective' := f.injective'
  map_mem' _ he := f.map_mem' (hsub he)

/-- Evaluation of `OrderedHypergraphCopy.ofSubsetLeft`. -/
@[simp, grind =]
lemma ofSubsetLeft_apply {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    {H₁ H₂ : TauCeti.UniformHypergraph r W} {G : TauCeti.UniformHypergraph r V}
    (hsub : H₁.edges ⊆ H₂.edges) (f : OrderedHypergraphCopy H₂ G) (w : W) :
    (f.ofSubsetLeft hsub) w = f w := rfl

end OrderedHypergraphCopy

/-- Ordered containment of `H` inside `G`: existence of an `OrderedHypergraphCopy H G`. -/
def IsOrderedContained {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    (H : TauCeti.UniformHypergraph r W) (G : TauCeti.UniformHypergraph r V) : Prop :=
  Nonempty (OrderedHypergraphCopy H G)

/-- Definitional unfolding of `IsOrderedContained`. -/
lemma isOrderedContained_def {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    (H : TauCeti.UniformHypergraph r W) (G : TauCeti.UniformHypergraph r V) :
    IsOrderedContained H G = Nonempty (OrderedHypergraphCopy H G) := by rfl

/-- Characterization of `IsOrderedContained` as nonemptiness of `OrderedHypergraphCopy H G`. -/
@[simp, grind =]
lemma isOrderedContained_iff {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    {H : TauCeti.UniformHypergraph r W} {G : TauCeti.UniformHypergraph r V} :
    IsOrderedContained H G ↔ Nonempty (OrderedHypergraphCopy H G) := Iff.rfl

/-- Reflexivity of ordered hypergraph containment. -/
lemma IsOrderedContained.refl {r : ℕ} {V : Type*} [Preorder V]
    (H : TauCeti.UniformHypergraph r V) : IsOrderedContained H H :=
  ⟨OrderedHypergraphCopy.id H⟩

/-- Transitivity of ordered hypergraph containment. -/
lemma IsOrderedContained.trans {r : ℕ} {U W V : Type*} [Preorder U] [Preorder W] [Preorder V]
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r W}
    {G : TauCeti.UniformHypergraph r V}
    (h₁ : IsOrderedContained F H) (h₂ : IsOrderedContained H G) :
    IsOrderedContained F G :=
  let ⟨f⟩ := h₁
  let ⟨g⟩ := h₂
  ⟨g.comp f⟩

/-- Antitonicity of `IsOrderedContained` in the source hyperedge set. -/
lemma IsOrderedContained.mono_left {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    {H₁ H₂ : TauCeti.UniformHypergraph r W} {G : TauCeti.UniformHypergraph r V}
    (h : IsOrderedContained H₂ G) (hsub : H₁.edges ⊆ H₂.edges) :
    IsOrderedContained H₁ G :=
  let ⟨f⟩ := h
  ⟨f.ofSubsetLeft hsub⟩

/-- Monotonicity of `IsOrderedContained` in the target hyperedge set. -/
lemma IsOrderedContained.mono_right {r : ℕ} {W V : Type*} [Preorder W] [Preorder V]
    {H : TauCeti.UniformHypergraph r W} {G₁ G₂ : TauCeti.UniformHypergraph r V}
    (h : IsOrderedContained H G₁) (hsub : G₁.edges ⊆ G₂.edges) :
    IsOrderedContained H G₂ :=
  let ⟨f⟩ := h
  ⟨f.ofSubset hsub⟩

end OrderedCopy

/-! ### 3. Ordered two-color hypergraph Ramsey numbers -/

section OrderedRamsey

/-- Two-color ordered hypergraph Ramsey arrowing predicate: every `Fin 2`-coloring of the
`r`-element subsets of `Fin N` contains an ordered copy of `H₀` in color `0` or an ordered copy
of `H₁` in color `1`. -/
def IsOrderedHypergraphRamsey (r N : ℕ) {W₀ W₁ : Type*} [Preorder W₀] [Preorder W₁]
    (H₀ : TauCeti.UniformHypergraph r W₀) (H₁ : TauCeti.UniformHypergraph r W₁) : Prop :=
  ∀ c : {e : Finset (Fin N) // e.card = r} → Fin 2,
    IsOrderedContained H₀ (colorHypergraph c 0) ∨
      IsOrderedContained H₁ (colorHypergraph c 1)

/-- Definitional unfolding of `IsOrderedHypergraphRamsey`. -/
lemma isOrderedHypergraphRamsey_def (r N : ℕ) {W₀ W₁ : Type*} [Preorder W₀] [Preorder W₁]
    (H₀ : TauCeti.UniformHypergraph r W₀) (H₁ : TauCeti.UniformHypergraph r W₁) :
    IsOrderedHypergraphRamsey r N H₀ H₁ =
      (∀ c : {e : Finset (Fin N) // e.card = r} → Fin 2,
        IsOrderedContained H₀ (colorHypergraph c 0) ∨
          IsOrderedContained H₁ (colorHypergraph c 1)) := by rfl

/-- Characterization of `IsOrderedHypergraphRamsey`. -/
@[simp, grind =]
lemma isOrderedHypergraphRamsey_iff {r N : ℕ} {W₀ W₁ : Type*} [Preorder W₀] [Preorder W₁]
    {H₀ : TauCeti.UniformHypergraph r W₀} {H₁ : TauCeti.UniformHypergraph r W₁} :
    IsOrderedHypergraphRamsey r N H₀ H₁ ↔
      ∀ c : {e : Finset (Fin N) // e.card = r} → Fin 2,
        IsOrderedContained H₀ (colorHypergraph c 0) ∨
          IsOrderedContained H₁ (colorHypergraph c 1) := Iff.rfl

/-- The ordered two-color `r`-uniform hypergraph Ramsey number `R(H₀, H₁)`, defined as the least
`N : ℕ` satisfying `IsOrderedHypergraphRamsey r N H₀ H₁`. -/
noncomputable def orderedHypergraphRamsey (r : ℕ) {W₀ W₁ : Type*} [Preorder W₀] [Preorder W₁]
    (H₀ : TauCeti.UniformHypergraph r W₀) (H₁ : TauCeti.UniformHypergraph r W₁) : ℕ :=
  sInf {N : ℕ | IsOrderedHypergraphRamsey r N H₀ H₁}

/-- Definitional unfolding of `orderedHypergraphRamsey`. -/
lemma orderedHypergraphRamsey_def (r : ℕ) {W₀ W₁ : Type*} [Preorder W₀] [Preorder W₁]
    (H₀ : TauCeti.UniformHypergraph r W₀) (H₁ : TauCeti.UniformHypergraph r W₁) :
    orderedHypergraphRamsey r H₀ H₁ =
      sInf {N : ℕ | IsOrderedHypergraphRamsey r N H₀ H₁} := by rfl

private def colorHypergraph_castLE_copy {r M N : ℕ} (hMN : M ≤ N)
    (c : {e : Finset (Fin N) // e.card = r} → Fin 2) (col : Fin 2) :
    OrderedHypergraphCopy
      (colorHypergraph (fun e : {e : Finset (Fin M) // e.card = r} ↦
        c ⟨e.1.map (Fin.castLEEmb hMN), (Finset.card_map _).trans e.2⟩) col)
      (colorHypergraph c col) := by
  refine OrderedHypergraphCopy.ofStrictMono (Fin.castLE hMN) (fun _ _ hab ↦ hab) (fun e he ↦ ?_)
  rcases mem_colorHypergraph_edges_iff.mp he with ⟨hcard, hc⟩
  exact mem_colorHypergraph_edges_iff.mpr ⟨(Finset.card_map _).trans hcard, hc⟩

private lemma orderedCopy_of_isUniformMono {r N : ℕ} {W : Type*} [Fintype W] [LinearOrder W]
    {H : TauCeti.UniformHypergraph r W}
    {c : {e : Finset (Fin N) // e.card = r} → Fin 2} {col : Fin 2} {S : Finset (Fin N)}
    (hScard : S.card = Fintype.card W) (hSmono : Finset.IsUniformMono r c col S) :
    IsOrderedContained H (colorHypergraph c col) := by
  let eW : W ≃o Fin (Fintype.card W) := (Fintype.orderIsoFinOfCardEq W rfl).symm
  let φ : W ↪o Fin N := eW.toOrderEmbedding.trans (S.orderEmbOfFin hScard)
  refine ⟨OrderedHypergraphCopy.ofStrictMono φ φ.strictMono fun e he ↦ ?_⟩
  have hsub : e.map ⟨φ, φ.strictMono.injective⟩ ⊆ S := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨w, -, rfl⟩
    exact Finset.orderEmbOfFin_mem S hScard (eW w)
  have hcard : (e.map ⟨φ, φ.strictMono.injective⟩).card = r :=
    (Finset.card_map _).trans (H.edge_card e he)
  exact mem_colorHypergraph_edges_of_isUniformMono hSmono hcard hsub

/-- Existence of the ordered two-color hypergraph Ramsey threshold for finite linearly ordered
hypergraphs `H₀` and `H₁`. -/
theorem exists_isOrderedHypergraphRamsey (r : ℕ) {W₀ W₁ : Type*}
    [Finite W₀] [LinearOrder W₀] [Finite W₁] [LinearOrder W₁]
    (H₀ : TauCeti.UniformHypergraph r W₀) (H₁ : TauCeti.UniformHypergraph r W₁) :
    ∃ N : ℕ, IsOrderedHypergraphRamsey r N H₀ H₁ := by
  classical
  cases nonempty_fintype W₀
  cases nonempty_fintype W₁
  obtain ⟨N, hN⟩ := Finset.exists_isHypergraphRamsey₂ r (Fintype.card W₀) (Fintype.card W₁)
  refine ⟨N, fun c ↦ ?_⟩
  rcases Finset.isHypergraphRamsey₂_iff.mp hN c with
    ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
  · exact Or.inl (orderedCopy_of_isUniformMono hScard hSmono)
  · exact Or.inr (orderedCopy_of_isUniformMono hTcard hTmono)

/-- Attainment of `IsOrderedHypergraphRamsey` at `orderedHypergraphRamsey r H₀ H₁`. -/
theorem isOrderedHypergraphRamsey_orderedHypergraphRamsey (r : ℕ) {W₀ W₁ : Type*}
    [Finite W₀] [LinearOrder W₀] [Finite W₁] [LinearOrder W₁]
    (H₀ : TauCeti.UniformHypergraph r W₀) (H₁ : TauCeti.UniformHypergraph r W₁) :
    IsOrderedHypergraphRamsey r (orderedHypergraphRamsey r H₀ H₁) H₀ H₁ := by
  rw [orderedHypergraphRamsey_def]
  exact Nat.sInf_mem (s := {N : ℕ | IsOrderedHypergraphRamsey r N H₀ H₁})
    (exists_isOrderedHypergraphRamsey r H₀ H₁)

/-- Threshold characterization of `orderedHypergraphRamsey`. -/
@[simp, grind =]
theorem orderedHypergraphRamsey_le_iff {r N : ℕ} {W₀ W₁ : Type*}
    [Finite W₀] [LinearOrder W₀] [Finite W₁] [LinearOrder W₁]
    {H₀ : TauCeti.UniformHypergraph r W₀} {H₁ : TauCeti.UniformHypergraph r W₁} :
    orderedHypergraphRamsey r H₀ H₁ ≤ N ↔ IsOrderedHypergraphRamsey r N H₀ H₁ := by
  refine ⟨fun hle c ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  let c' : {e : Finset (Fin (orderedHypergraphRamsey r H₀ H₁)) // e.card = r} → Fin 2 :=
    fun e ↦ c ⟨e.1.map (Fin.castLEEmb hle), (Finset.card_map _).trans e.2⟩
  rcases (isOrderedHypergraphRamsey_orderedHypergraphRamsey r H₀ H₁) c' with h0 | h1
  · exact Or.inl (h0.trans ⟨colorHypergraph_castLE_copy hle c 0⟩)
  · exact Or.inr (h1.trans ⟨colorHypergraph_castLE_copy hle c 1⟩)

/-- Strict lower-bound characterization for `orderedHypergraphRamsey`. -/
theorem lt_orderedHypergraphRamsey_iff {r N : ℕ} {W₀ W₁ : Type*}
    [Finite W₀] [LinearOrder W₀] [Finite W₁] [LinearOrder W₁]
    {H₀ : TauCeti.UniformHypergraph r W₀} {H₁ : TauCeti.UniformHypergraph r W₁} :
    N < orderedHypergraphRamsey r H₀ H₁ ↔ ¬ IsOrderedHypergraphRamsey r N H₀ H₁ :=
  not_le.symm.trans orderedHypergraphRamsey_le_iff.not

/-- Two-color ordered hypergraph Ramsey arrowing predicate against a family `P` of ordered
hypergraphs on finite index vertex sets `Fin k`. -/
def IsOrderedRamseyFamily (r N : ℕ) {W₀ : Type*} [Preorder W₀]
    (H₀ : TauCeti.UniformHypergraph r W₀)
    (P : ∀ {k : ℕ}, TauCeti.UniformHypergraph r (Fin k) → Prop) : Prop :=
  ∀ c : {e : Finset (Fin N) // e.card = r} → Fin 2,
    IsOrderedContained H₀ (colorHypergraph c 0) ∨
      ∃ (k : ℕ) (H₁ : TauCeti.UniformHypergraph r (Fin k)),
        P H₁ ∧ IsOrderedContained H₁ (colorHypergraph c 1)

/-- Definitional unfolding of `IsOrderedRamseyFamily`. -/
lemma isOrderedRamseyFamily_def (r N : ℕ) {W₀ : Type*} [Preorder W₀]
    (H₀ : TauCeti.UniformHypergraph r W₀)
    (P : ∀ {k : ℕ}, TauCeti.UniformHypergraph r (Fin k) → Prop) :
    IsOrderedRamseyFamily r N H₀ P =
      (∀ c : {e : Finset (Fin N) // e.card = r} → Fin 2,
        IsOrderedContained H₀ (colorHypergraph c 0) ∨
          ∃ (k : ℕ) (H₁ : TauCeti.UniformHypergraph r (Fin k)),
            P H₁ ∧ IsOrderedContained H₁ (colorHypergraph c 1)) := by rfl

/-- Characterization of `IsOrderedRamseyFamily`. -/
@[simp, grind =]
lemma isOrderedRamseyFamily_iff {r N : ℕ} {W₀ : Type*} [Preorder W₀]
    {H₀ : TauCeti.UniformHypergraph r W₀}
    {P : ∀ {k : ℕ}, TauCeti.UniformHypergraph r (Fin k) → Prop} :
    IsOrderedRamseyFamily r N H₀ P ↔
      ∀ c : {e : Finset (Fin N) // e.card = r} → Fin 2,
        IsOrderedContained H₀ (colorHypergraph c 0) ∨
          ∃ (k : ℕ) (H₁ : TauCeti.UniformHypergraph r (Fin k)),
            P H₁ ∧ IsOrderedContained H₁ (colorHypergraph c 1) := Iff.rfl

/-- The ordered two-color `r`-uniform hypergraph Ramsey number `R(H₀, P)` against a family `P`,
defined as the least `N : ℕ` satisfying `IsOrderedRamseyFamily r N H₀ P`. -/
noncomputable def orderedRamseyFamily (r : ℕ) {W₀ : Type*} [Preorder W₀]
    (H₀ : TauCeti.UniformHypergraph r W₀)
    (P : ∀ {k : ℕ}, TauCeti.UniformHypergraph r (Fin k) → Prop) : ℕ :=
  sInf {N : ℕ | IsOrderedRamseyFamily r N H₀ P}

/-- Definitional unfolding of `orderedRamseyFamily`. -/
lemma orderedRamseyFamily_def (r : ℕ) {W₀ : Type*} [Preorder W₀]
    (H₀ : TauCeti.UniformHypergraph r W₀)
    (P : ∀ {k : ℕ}, TauCeti.UniformHypergraph r (Fin k) → Prop) :
    orderedRamseyFamily r H₀ P = sInf {N : ℕ | IsOrderedRamseyFamily r N H₀ P} := by rfl

/-- Pair arrowing implies family arrowing whenever the second hypergraph belongs to `P`. -/
theorem isOrderedRamseyFamily_of_isOrderedHypergraphRamsey {r N k : ℕ} {W₀ : Type*}
    [Preorder W₀] {H₀ : TauCeti.UniformHypergraph r W₀}
    {P : ∀ {k : ℕ}, TauCeti.UniformHypergraph r (Fin k) → Prop}
    {H₁ : TauCeti.UniformHypergraph r (Fin k)}
    (hP : P H₁) (hR : IsOrderedHypergraphRamsey r N H₀ H₁) :
    IsOrderedRamseyFamily r N H₀ P := by
  intro c
  rcases hR c with h0 | h1
  · exact Or.inl h0
  · exact Or.inr ⟨k, H₁, hP, h1⟩

/-- Existence of the ordered family Ramsey threshold when `H₀` is finite linearly ordered and `P`
is nonempty. -/
theorem exists_isOrderedRamseyFamily (r : ℕ) {W₀ : Type*} [Finite W₀] [LinearOrder W₀]
    (H₀ : TauCeti.UniformHypergraph r W₀)
    (P : ∀ {k : ℕ}, TauCeti.UniformHypergraph r (Fin k) → Prop)
    (hex : ∃ (k : ℕ) (H₁ : TauCeti.UniformHypergraph r (Fin k)), P H₁) :
    ∃ N : ℕ, IsOrderedRamseyFamily r N H₀ P := by
  rcases hex with ⟨k, H₁, hP⟩
  obtain ⟨N, hN⟩ := exists_isOrderedHypergraphRamsey r H₀ H₁
  exact ⟨N, isOrderedRamseyFamily_of_isOrderedHypergraphRamsey hP hN⟩

/-- Attainment of `IsOrderedRamseyFamily` at `orderedRamseyFamily r H₀ P`. -/
theorem isOrderedRamseyFamily_orderedRamseyFamily (r : ℕ) {W₀ : Type*}
    [Finite W₀] [LinearOrder W₀] (H₀ : TauCeti.UniformHypergraph r W₀)
    (P : ∀ {k : ℕ}, TauCeti.UniformHypergraph r (Fin k) → Prop)
    (hex : ∃ (k : ℕ) (H₁ : TauCeti.UniformHypergraph r (Fin k)), P H₁) :
    IsOrderedRamseyFamily r (orderedRamseyFamily r H₀ P) H₀ P := by
  rw [orderedRamseyFamily_def]
  exact Nat.sInf_mem (s := {N : ℕ | IsOrderedRamseyFamily r N H₀ P})
    (exists_isOrderedRamseyFamily r H₀ P hex)

/-- Threshold characterization of `orderedRamseyFamily`. -/
@[simp, grind =]
theorem orderedRamseyFamily_le_iff {r N : ℕ} {W₀ : Type*} [Finite W₀] [LinearOrder W₀]
    {H₀ : TauCeti.UniformHypergraph r W₀}
    {P : ∀ {k : ℕ}, TauCeti.UniformHypergraph r (Fin k) → Prop}
    (hex : ∃ (k : ℕ) (H₁ : TauCeti.UniformHypergraph r (Fin k)), P H₁) :
    orderedRamseyFamily r H₀ P ≤ N ↔ IsOrderedRamseyFamily r N H₀ P := by
  refine ⟨fun hle c ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  let c' : {e : Finset (Fin (orderedRamseyFamily r H₀ P)) // e.card = r} → Fin 2 :=
    fun e ↦ c ⟨e.1.map (Fin.castLEEmb hle), (Finset.card_map _).trans e.2⟩
  rcases (isOrderedRamseyFamily_orderedRamseyFamily r H₀ P hex) c' with
    h0 | ⟨k, H₁, hP, h1⟩
  · exact Or.inl (h0.trans ⟨colorHypergraph_castLE_copy hle c 0⟩)
  · exact Or.inr ⟨k, H₁, hP, h1.trans ⟨colorHypergraph_castLE_copy hle c 1⟩⟩

/-- Strict lower-bound characterization for `orderedRamseyFamily`. -/
theorem lt_orderedRamseyFamily_iff {r N : ℕ} {W₀ : Type*} [Finite W₀] [LinearOrder W₀]
    {H₀ : TauCeti.UniformHypergraph r W₀}
    {P : ∀ {k : ℕ}, TauCeti.UniformHypergraph r (Fin k) → Prop}
    (hex : ∃ (k : ℕ) (H₁ : TauCeti.UniformHypergraph r (Fin k)), P H₁) :
    N < orderedRamseyFamily r H₀ P ↔ ¬ IsOrderedRamseyFamily r N H₀ P :=
  not_le.symm.trans (orderedRamseyFamily_le_iff hex).not

/-- Monotonicity from a family to any member: `R(H₀, P) ≤ R(H₀, H₁)` whenever `P H₁`. -/
theorem orderedRamseyFamily_le_orderedHypergraphRamsey {r k : ℕ} {W₀ : Type*}
    [Finite W₀] [LinearOrder W₀] {H₀ : TauCeti.UniformHypergraph r W₀}
    {P : ∀ {k : ℕ}, TauCeti.UniformHypergraph r (Fin k) → Prop}
    {H₁ : TauCeti.UniformHypergraph r (Fin k)} (hP : P H₁) :
    orderedRamseyFamily r H₀ P ≤ orderedHypergraphRamsey r H₀ H₁ := by
  rw [orderedRamseyFamily_le_iff ⟨k, H₁, hP⟩]
  exact isOrderedRamseyFamily_of_isOrderedHypergraphRamsey hP
    (isOrderedHypergraphRamsey_orderedHypergraphRamsey r H₀ H₁)

end OrderedRamsey

/-! ### 4. Monotone paths, power paths, and monotone paths with jumps -/

section MonotonePaths

/-- The ordered `3`-uniform monotone path `P_n` on `Fin n`, whose edges are all triples of
consecutive vertices. -/
def monotonePath (n : ℕ) : TauCeti.UniformHypergraph 3 (Fin n) :=
  TauCeti.UniformHypergraph.tightPath 3 n

/-- Definitional unfolding of `monotonePath`. -/
lemma monotonePath_def (n : ℕ) :
    monotonePath n = TauCeti.UniformHypergraph.tightPath 3 n := by rfl

/-- Membership characterization for edges of `monotonePath n`. -/
@[simp, grind =]
lemma mem_monotonePath_edges_iff {n : ℕ} {e : Finset (Fin n)} :
    e ∈ (monotonePath n).edges ↔
      ∃ i : ℕ, i + 3 ≤ n ∧ e = TauCeti.UniformHypergraph.tightPathEdge 3 n i :=
  TauCeti.UniformHypergraph.mem_tightPath_edges_iff

/-- The `t`-th power path `P_n^t` on `Fin n`: the ordered `3`-uniform hypergraph whose edges are
all triples contained in some contiguous window of `t` vertices inside `Fin n`. -/
def powerPath (t n : ℕ) : TauCeti.UniformHypergraph 3 (Fin n) where
  edges := (Finset.univ.powersetCard 3).filter
    (fun e ↦ ∃ i : Fin (n + 1),
      i.1 + t ≤ n ∧ e ⊆ TauCeti.UniformHypergraph.tightPathEdge t n i.1)
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- Unconditional membership characterization for edges of `powerPath t n`. -/
lemma mem_powerPath_edges_iff_exists {t n : ℕ} {e : Finset (Fin n)} :
    e ∈ (powerPath t n).edges ↔
      e.card = 3 ∧
        ∃ i : ℕ, i + t ≤ n ∧ e ⊆ TauCeti.UniformHypergraph.tightPathEdge t n i := by
  simp only [powerPath, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]
  constructor
  · rintro ⟨hcard, i, hit, hsub⟩
    exact ⟨hcard, i.1, hit, hsub⟩
  · rintro ⟨hcard, i, hit, hsub⟩
    exact ⟨hcard, ⟨i, by omega⟩, hit, hsub⟩

/-- The `3`-rd power path `P_n^3` equals the monotone path `P_n`. -/
theorem powerPath_three_eq_monotonePath (n : ℕ) : powerPath 3 n = monotonePath n := by
  ext e
  rw [mem_powerPath_edges_iff_exists, mem_monotonePath_edges_iff]
  constructor
  · rintro ⟨hcard, i, hi, hsub⟩
    refine ⟨i, hi, Finset.eq_of_subset_of_card_le hsub ?_⟩
    rw [TauCeti.UniformHypergraph.card_tightPathEdge hi, hcard]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨TauCeti.UniformHypergraph.card_tightPathEdge hi, i, hi, Finset.Subset.rfl⟩

/-- When `t ≤ n`, any ordered triple `a < b < c` in `Fin n` with span `c.1 - a.1 < t` is an edge
of `powerPath t n`. -/
theorem mem_powerPath_edges_of_sub_lt {t n : ℕ} (htn : t ≤ n) {a b c : Fin n}
    (hab : a < b) (hbc : b < c) (hsub : c.1 - a.1 < t) :
    ({a, b, c} : Finset (Fin n)) ∈ (powerPath t n).edges := by
  rw [mem_powerPath_edges_iff_exists]
  have hac : a ≠ c := (hab.trans hbc).ne
  have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
    simp [hab.ne, hac]
  refine ⟨hcard, min a.1 (n - t), by omega, ?_⟩
  intro x hx
  rw [TauCeti.UniformHypergraph.mem_tightPathEdge_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  have ha : a.1 ≤ x.1 ∧ x.1 ≤ c.1 := by
    rcases hx with rfl | rfl | rfl
    · exact ⟨le_rfl, (hab.trans hbc).le⟩
    · exact ⟨hab.le, hbc.le⟩
    · exact ⟨(hab.trans hbc).le, le_rfl⟩
  omega

/-- Membership characterization for edges of `powerPath t n` when `t ≤ n`. -/
theorem mem_powerPath_edges_iff {t n : ℕ} (htn : t ≤ n) {e : Finset (Fin n)} :
    e ∈ (powerPath t n).edges ↔
      ∃ a b c : Fin n, a < b ∧ b < c ∧ c.1 - a.1 < t ∧ e = {a, b, c} := by
  constructor
  · intro he
    rcases mem_powerPath_edges_iff_exists.mp he with ⟨hcard, i, hit, hsub⟩
    let g : Fin 3 ↪o Fin n := e.orderEmbOfFin hcard
    let a : Fin n := g 0
    let b : Fin n := g 1
    let c : Fin n := g 2
    have hab : a < b := g.strictMono (by decide)
    have hbc : b < c := g.strictMono (by decide)
    have hae : a ∈ e := Finset.orderEmbOfFin_mem e hcard 0
    have hbe : b ∈ e := Finset.orderEmbOfFin_mem e hcard 1
    have hce : c ∈ e := Finset.orderEmbOfFin_mem e hcard 2
    have hai := TauCeti.UniformHypergraph.mem_tightPathEdge_iff.mp (hsub hae)
    have hci := TauCeti.UniformHypergraph.mem_tightPathEdge_iff.mp (hsub hce)
    have hcard_abc : ({a, b, c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
      simp [hab.ne, (hab.trans hbc).ne]
    have heq : e = {a, b, c} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by omega)).symm
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    exact ⟨a, b, c, hab, hbc, by omega, heq⟩
  · rintro ⟨a, b, c, hab, hbc, hlt, rfl⟩
    exact mem_powerPath_edges_of_sub_lt htn hab hbc hlt

/-- Alternative characterization of edges of `powerPath t n` for `t ≤ n` by pairwise index
differences. -/
theorem mem_powerPath_edges_iff_forall_sub_lt {t n : ℕ} (htn : t ≤ n) {e : Finset (Fin n)} :
    e ∈ (powerPath t n).edges ↔ e.card = 3 ∧ ∀ a ∈ e, ∀ b ∈ e, b.1 - a.1 < t := by
  rw [mem_powerPath_edges_iff htn]
  constructor
  · rintro ⟨a, b, c, hab, hbc, hlt, rfl⟩
    have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
      simp [hab.ne, (hab.trans hbc).ne]
    refine ⟨hcard, fun x hx y hy ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact (by omega : _ < t)
      | (have := Fin.lt_def.mp hab; have := Fin.lt_def.mp hbc; omega)
  · rintro ⟨hcard, hdiff⟩
    let g : Fin 3 ↪o Fin n := e.orderEmbOfFin hcard
    have hab : g 0 < g 1 := g.strictMono (by decide)
    have hbc : g 1 < g 2 := g.strictMono (by decide)
    have h0e : g 0 ∈ e := Finset.orderEmbOfFin_mem e hcard 0
    have h1e : g 1 ∈ e := Finset.orderEmbOfFin_mem e hcard 1
    have h2e : g 2 ∈ e := Finset.orderEmbOfFin_mem e hcard 2
    have hcard_g : ({g 0, g 1, g 2} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
      simp [hab.ne, (hab.trans hbc).ne]
    refine ⟨g 0, g 1, g 2, hab, hbc, hdiff (g 0) h0e (g 2) h2e, ?_⟩
    refine (Finset.eq_of_subset_of_card_le ?_ (by omega)).symm
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption

/-- The family `IsMonotonePathWithJumps n H` of ordered `3`-uniform hypergraphs `H` on `Fin k`
that form a monotone path with `n` jumps: `H` contains all consecutive triples and has a subset
`J` of `n` non-endpoint, pairwise non-consecutive jump vertices satisfying the skip-triple closure
conditions. -/
def IsMonotonePathWithJumps (n : ℕ) {k : ℕ}
    (H : TauCeti.UniformHypergraph 3 (Fin k)) : Prop :=
  ∃ J : Finset (Fin k),
    J.card = n ∧
    (TauCeti.UniformHypergraph.tightPath 3 k).edges ⊆ H.edges ∧
    (∀ v ∈ J, 0 < v.1 ∧ v.1 + 1 < k) ∧
    (∀ u ∈ J, ∀ v ∈ J, u.1 + 1 ≠ v.1) ∧
    (∀ v ∈ J, ∀ h2 : 2 ≤ v.1, ∀ hv1 : v.1 + 1 < k,
      ({⟨v.1 - 2, by omega⟩, ⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, hv1⟩} : Finset (Fin k)) ∈ H.edges) ∧
    (∀ v ∈ J, ∀ hv1 : 1 ≤ v.1, ∀ h2 : v.1 + 2 < k,
      ({⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩, ⟨v.1 + 2, h2⟩} : Finset (Fin k)) ∈ H.edges) ∧
    (∀ v : Fin k, ∀ h1 : 2 ≤ v.1, ∀ h2 : v.1 + 2 < k,
      ⟨v.1 - 1, by omega⟩ ∈ J → ⟨v.1 + 1, by omega⟩ ∈ J →
        ({⟨v.1 - 2, by omega⟩, v, ⟨v.1 + 2, h2⟩} : Finset (Fin k)) ∈ H.edges)

/-- Definitional unfolding of `IsMonotonePathWithJumps`. -/
lemma isMonotonePathWithJumps_def (n : ℕ) {k : ℕ}
    (H : TauCeti.UniformHypergraph 3 (Fin k)) :
    IsMonotonePathWithJumps n H =
      (∃ J : Finset (Fin k),
        J.card = n ∧
        (TauCeti.UniformHypergraph.tightPath 3 k).edges ⊆ H.edges ∧
        (∀ v ∈ J, 0 < v.1 ∧ v.1 + 1 < k) ∧
        (∀ u ∈ J, ∀ v ∈ J, u.1 + 1 ≠ v.1) ∧
        (∀ v ∈ J, ∀ h2 : 2 ≤ v.1, ∀ hv1 : v.1 + 1 < k,
          ({⟨v.1 - 2, by omega⟩, ⟨v.1 - 1, by omega⟩,
            ⟨v.1 + 1, hv1⟩} : Finset (Fin k)) ∈ H.edges) ∧
        (∀ v ∈ J, ∀ hv1 : 1 ≤ v.1, ∀ h2 : v.1 + 2 < k,
          ({⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩,
            ⟨v.1 + 2, h2⟩} : Finset (Fin k)) ∈ H.edges) ∧
        (∀ v : Fin k, ∀ h1 : 2 ≤ v.1, ∀ h2 : v.1 + 2 < k,
          ⟨v.1 - 1, by omega⟩ ∈ J → ⟨v.1 + 1, by omega⟩ ∈ J →
            ({⟨v.1 - 2, by omega⟩, v, ⟨v.1 + 2, h2⟩} : Finset (Fin k)) ∈ H.edges)) := by rfl

/-- Characterization of `IsMonotonePathWithJumps`. -/
lemma isMonotonePathWithJumps_iff {n k : ℕ}
    {H : TauCeti.UniformHypergraph 3 (Fin k)} :
    IsMonotonePathWithJumps n H ↔
      ∃ J : Finset (Fin k),
        J.card = n ∧
        (TauCeti.UniformHypergraph.tightPath 3 k).edges ⊆ H.edges ∧
        (∀ v ∈ J, 0 < v.1 ∧ v.1 + 1 < k) ∧
        (∀ u ∈ J, ∀ v ∈ J, u.1 + 1 ≠ v.1) ∧
        (∀ v ∈ J, ∀ h2 : 2 ≤ v.1, ∀ hv1 : v.1 + 1 < k,
          ({⟨v.1 - 2, by omega⟩, ⟨v.1 - 1, by omega⟩,
            ⟨v.1 + 1, hv1⟩} : Finset (Fin k)) ∈ H.edges) ∧
        (∀ v ∈ J, ∀ hv1 : 1 ≤ v.1, ∀ h2 : v.1 + 2 < k,
          ({⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩,
            ⟨v.1 + 2, h2⟩} : Finset (Fin k)) ∈ H.edges) ∧
        (∀ v : Fin k, ∀ h1 : 2 ≤ v.1, ∀ h2 : v.1 + 2 < k,
          ⟨v.1 - 1, by omega⟩ ∈ J → ⟨v.1 + 1, by omega⟩ ∈ J →
            ({⟨v.1 - 2, by omega⟩, v, ⟨v.1 + 2, h2⟩} : Finset (Fin k)) ∈ H.edges) := Iff.rfl

/-- For every `n ≥ 2`, the `4`-th power path `powerPath 4 (3 * n)` is a monotone path with `n`
jumps, witnessed by `J = {3i + 1 | i < n}`. -/
theorem powerPath_four_mem_jumps (n : ℕ) (hn : 2 ≤ n) :
    IsMonotonePathWithJumps n (powerPath 4 (3 * n)) := by
  have h4 : 4 ≤ 3 * n := by omega
  let f : Fin n → Fin (3 * n) := fun i ↦ ⟨3 * i.1 + 1, by omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext (by have := congrArg Fin.val hij; dsimp [f] at this; omega)
  let J : Finset (Fin (3 * n)) := Finset.univ.image f
  refine ⟨J, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  · intro e he
    rcases TauCeti.UniformHypergraph.mem_tightPath_edges_iff.mp he with ⟨i, hi, rfl⟩
    have heq : TauCeti.UniformHypergraph.tightPathEdge 3 (3 * n) i =
        ({⟨i, by omega⟩, ⟨i + 1, by omega⟩, ⟨i + 2, by omega⟩} : Finset (Fin (3 * n))) := by
      ext x
      simp only [TauCeti.UniformHypergraph.mem_tightPathEdge_iff, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [heq]
    exact mem_powerPath_edges_of_sub_lt h4 (Fin.mk_lt_mk.mpr (by omega))
      (Fin.mk_lt_mk.mpr (by omega)) (by dsimp; omega)
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
    dsimp [f]
    omega
  · intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩
    dsimp [f]
    omega
  · intro v _ hv2 hv1
    exact mem_powerPath_edges_of_sub_lt h4 (Fin.mk_lt_mk.mpr (by omega))
      (Fin.mk_lt_mk.mpr (by omega)) (by dsimp; omega)
  · intro v _ hv1 hv2
    exact mem_powerPath_edges_of_sub_lt h4 (Fin.mk_lt_mk.mpr (by omega))
      (Fin.mk_lt_mk.mpr (by omega)) (by dsimp; omega)
  · intro v _ _ hm hp
    rcases Finset.mem_image.mp hm with ⟨i, -, him⟩
    rcases Finset.mem_image.mp hp with ⟨j, -, hjp⟩
    have hm1 := congrArg Fin.val him
    have hp1 := congrArg Fin.val hjp
    dsimp [f] at hm1 hp1
    omega

/-- At `n = 1`, `powerPath 4 3` has no edges and therefore does not belong to
`IsMonotonePathWithJumps 1`. -/
theorem not_isMonotonePathWithJumps_one_powerPath_four_three :
    ¬ IsMonotonePathWithJumps 1 (powerPath 4 3) := by
  rintro ⟨_, _, hsub, _⟩
  have hmem : TauCeti.UniformHypergraph.tightPathEdge 3 3 0 ∈
      (TauCeti.UniformHypergraph.tightPath 3 3).edges :=
    TauCeti.UniformHypergraph.mem_tightPath_edges_iff.mpr ⟨0, by decide, rfl⟩
  rcases mem_powerPath_edges_iff_exists.mp (hsub hmem) with ⟨_, i, hi, _⟩
  omega

/-- Negative witness: `monotonePath 5` does not satisfy `IsMonotonePathWithJumps 2`, since any
non-endpoint, non-consecutive `2`-element jump set in `Fin 5` must be `{1, 3}`, which would
require `{0, 2, 4}` to be an edge. -/
theorem not_isMonotonePathWithJumps_two_monotonePath_five :
    ¬ IsMonotonePathWithJumps 2 (monotonePath 5) := by
  rintro ⟨J, hcard, -, hbounds, hnonadj, -, -, hmid⟩
  have hsub : J ⊆ ({1, 3} : Finset (Fin 5)) := by
    intro v hv
    have hv1 : 0 < v.1 ∧ v.1 + 1 < 5 := hbounds v hv
    by_cases hv2 : v.1 = 2
    · exfalso
      have hne : J ⊆ ({v} : Finset (Fin 5)) := by
        intro u hu
        have hu1 : 0 < u.1 ∧ u.1 + 1 < 5 := hbounds u hu
        have h1 : u.1 + 1 ≠ v.1 := hnonadj u hu v hv
        have h2 : v.1 + 1 ≠ u.1 := hnonadj v hv u hu
        have huv : u = v := Fin.ext (by omega)
        simp [huv]
      have hle : J.card ≤ ({v} : Finset (Fin 5)).card := Finset.card_le_card hne
      rw [Finset.card_singleton] at hle
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
  have hJ : J = {1, 3} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (by decide), hcard])
  have hmem1 : (⟨2 - 1, by decide⟩ : Fin 5) ∈ J := by rw [hJ]; decide
  have hmem3 : (⟨2 + 1, by decide⟩ : Fin 5) ∈ J := by rw [hJ]; decide
  have hedge := hmid 2 (by decide) (by decide) hmem1 hmem3
  rcases mem_monotonePath_edges_iff.mp hedge with ⟨i, hi, heq⟩
  have h0 : (0 : Fin 5) ∈ TauCeti.UniformHypergraph.tightPathEdge 3 5 i := by
    rw [← heq]
    decide
  have h4 : (4 : Fin 5) ∈ TauCeti.UniformHypergraph.tightPathEdge 3 5 i := by
    rw [← heq]
    decide
  rw [TauCeti.UniformHypergraph.mem_tightPathEdge_iff] at h0 h4
  omega

end MonotonePaths

end Papers.arxiv_2411_15649
