module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, "Forbidden paths and
   cycles in the undirected underlying graph of a 2-quasi best match graph", arXiv:2408.09997v1,
   https://arxiv.org/abs/2408.09997v1, DOI: https://doi.org/10.13140/RG.2.2.17623.69282. Original
   paper copyright (c) 2022 Annachiara Korchmaros (arXiv posting 2024), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Tactic.FinCases

/-!
# Two-Color Quasi-Best Match Graphs and Subclasses

Foundational directed-graph axioms `(N1)`, `(N2)`, `(N3)`, two-color quasi-best match graphs
(`2-qBMG`), best match graphs (`2-BMG`), reciprocal `2-BMG`s, and degenerate vs. disjoint-edge
examples from Sections 1 and 2 of Annachiara Korchmaros, *Forbidden paths and cycles in the
undirected underlying graph of a 2-quasi best match graph* (`arXiv:2408.09997v1`):

1. **Underlying undirected graph and Boolean 2-colorings**: `toSimpleGraphInclusive_adj_iff`,
   `toSimpleGraphInclusive_induce`, `toSimpleGraphInclusiveEmbedding`,
   `toSimpleGraphInclusiveIso`, and `isLoopless_and_isBipartite_iff_exists_bool_coloring`.
2. **Axioms `(N1)`, `(N2)`, `(N3)` and `2-qBMG`s**: `SatisfiesN1`, `IsBitransitive`,
   `SatisfiesN3`, and `IsTwoQBMG`, together with hereditary pullback under `Digraph.induce` and
   `Digraph.Embedding`, isomorphism invariance, decidability on finite digraphs, and the
   simplified `(N1)` law `satisfiesN1_iff_of_isLoopless_of_isBipartite`.
3. **Degenerate, trivial disjoint-edge, sink-free (`2-BMG`), and reciprocal subclasses**:
   `IsDegenerate`, `isTwoQBMG_of_neighborSet_subsingleton`, `twoDisjointArcsDigraph`, `IsTwoBMG`
   (including the non-hereditariness witness `exists_isTwoBMG_not_isTwoBMG_induce`), and
   `IsReciprocalTwoBMG`.

## Main declarations

- `Papers.arxiv_2408_09997.toSimpleGraphInclusive_adj_iff`,
  `Papers.arxiv_2408_09997.toSimpleGraphInclusive_induce`,
  `Papers.arxiv_2408_09997.toSimpleGraphInclusiveEmbedding`,
  `Papers.arxiv_2408_09997.toSimpleGraphInclusiveIso`,
  `Papers.arxiv_2408_09997.isLoopless_and_isBipartite_iff_exists_bool_coloring`
- `Papers.arxiv_2408_09997.SatisfiesN1`,
  `Papers.arxiv_2408_09997.satisfiesN1_iff_of_isLoopless_of_isBipartite`,
  `Papers.arxiv_2408_09997.IsBitransitive`, `Papers.arxiv_2408_09997.SatisfiesN3`,
  `Papers.arxiv_2408_09997.IsTwoQBMG`, `Papers.arxiv_2408_09997.IsTwoQBMG.induce`,
  `Papers.arxiv_2408_09997.IsTwoQBMG.of_embedding`,
  `Papers.arxiv_2408_09997.isTwoQBMG_iff_of_iso`,
  `Papers.arxiv_2408_09997.isTwoQBMG_of_bool_coloring`
- `Papers.arxiv_2408_09997.IsDegenerate`,
  `Papers.arxiv_2408_09997.isBipartite_of_neighborSet_subsingleton`,
  `Papers.arxiv_2408_09997.isTwoQBMG_of_neighborSet_subsingleton`,
  `Papers.arxiv_2408_09997.twoDisjointArcsDigraph`,
  `Papers.arxiv_2408_09997.isTwoQBMG_twoDisjointArcsDigraph`,
  `Papers.arxiv_2408_09997.not_isDegenerate_twoDisjointArcsDigraph`
- `Papers.arxiv_2408_09997.IsTwoBMG`,
  `Papers.arxiv_2408_09997.exists_isTwoBMG_not_isTwoBMG_induce`,
  `Papers.arxiv_2408_09997.IsReciprocalTwoBMG`,
  `Papers.arxiv_2408_09997.IsReciprocalTwoBMG.induce`,
  `Papers.arxiv_2408_09997.IsReciprocalTwoBMG.isTwoBMG_iff_not_isDegenerate`

## Source correspondence

- `manuscript.tex` (`arXiv:2408.09997v1`):
  - Section 1 (lines 92–100): `(N1)`, `(N2)`, `(N3)`, `2-qBMG`, `2-BMG`, `reciprocal 2-BMG`,
    hereditary closure of `2-qBMG`s, and non-hereditariness of `2-BMG`s.
  - Section 2 (, lines 144, 146, 152): `(N1)`-configurations, degenerate `2-qBMG`s,
    non-degenerate disjoint-edge `2-qBMG`s, and digraph isomorphisms.

## Formalization Notes

None in the foundational `2-qBMG` definitions and background of Sections 1–2.
-/

public section

namespace Papers.arxiv_2408_09997

open Finset Function

private lemma bool_eq_of_ne_of_ne {a b c : Bool} (h₁ : a ≠ b) (h₂ : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_ne_of_ne_of_ne_of_ne {a b c d : Bool}
    (h₁ : a ≠ b) (h₂ : b ≠ c) (h₃ : d ≠ c) : a ≠ d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-! ### 1. Underlying Simple-Graph Bridges and Boolean Bipartition Colorings -/

section UnderlyingAndBipartite

variable {U V : Type*}

private lemma toSimpleGraphInclusive_adj_iff_raw {D : Digraph V} {u v : V} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  change (SimpleGraph.fromRel D.Adj).Adj u v ↔ _; exact SimpleGraph.fromRel_adj _ _ _

private def induceEmbedding (D : Digraph V) (S : Set V) : (D.induce S).Embedding D :=
  ⟨⟨Subtype.val, Subtype.val_injective⟩, fun {_ _} ↦ Digraph.induce_adj.symm⟩

/-- In a loopless digraph `D`, adjacency in `D.toSimpleGraphInclusive` is having an arc in either
direction. -/
theorem toSimpleGraphInclusive_adj_iff {D : Digraph V} (h : D.IsLoopless) {u v : V} :
    D.toSimpleGraphInclusive.Adj u v ↔ D.Adj u v ∨ D.Adj v u := by
  rw [toSimpleGraphInclusive_adj_iff_raw]
  exact ⟨fun hadj ↦ hadj.2,
    fun hor ↦ ⟨hor.elim h.ne_of_adj fun hvu ↦ (h.ne_of_adj hvu).symm, hor⟩⟩

/-- Inducing a subdigraph commutes with taking the inclusive underlying simple graph. -/
theorem toSimpleGraphInclusive_induce (D : Digraph V) (S : Set V) :
    (D.induce S).toSimpleGraphInclusive = D.toSimpleGraphInclusive.induce S := by
  ext u v
  simp only [toSimpleGraphInclusive_adj_iff_raw, SimpleGraph.induce_adj, Digraph.induce_adj,
    ne_eq, Subtype.ext_iff]

/-- Every digraph embedding induces a simple-graph embedding on inclusive underlying graphs. -/
@[expose] def toSimpleGraphInclusiveEmbedding {D : Digraph U} {E : Digraph V}
    (e : D.Embedding E) : D.toSimpleGraphInclusive ↪g E.toSimpleGraphInclusive where
  toEmbedding := e.toEmbedding
  map_rel_iff' := by
    intro u v; rw [toSimpleGraphInclusive_adj_iff_raw, toSimpleGraphInclusive_adj_iff_raw]
    exact ⟨fun ⟨hne, hor⟩ ↦ ⟨e.injective.ne_iff.mp hne, hor.imp e.map_rel_iff.mp e.map_rel_iff.mp⟩,
      fun ⟨hne, hor⟩ ↦ ⟨e.injective.ne_iff.mpr hne, hor.imp e.map_rel_iff.mpr e.map_rel_iff.mpr⟩⟩

@[simp]
theorem toSimpleGraphInclusiveEmbedding_apply {D : Digraph U} {E : Digraph V}
    (e : D.Embedding E) (u : U) : toSimpleGraphInclusiveEmbedding e u = e u := rfl

/-- Every digraph isomorphism induces a simple-graph isomorphism on inclusive underlying graphs. -/
@[expose] def toSimpleGraphInclusiveIso {D : Digraph U} {E : Digraph V} (φ : D.Iso E) :
    D.toSimpleGraphInclusive ≃g E.toSimpleGraphInclusive where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v; rw [toSimpleGraphInclusive_adj_iff_raw, toSimpleGraphInclusive_adj_iff_raw]
    exact ⟨fun ⟨hne, hor⟩ ↦ ⟨φ.injective.ne_iff.mp hne, hor.imp φ.map_rel_iff.mp φ.map_rel_iff.mp⟩,
      fun ⟨hne, hor⟩ ↦ ⟨φ.injective.ne_iff.mpr hne, hor.imp φ.map_rel_iff.mpr φ.map_rel_iff.mpr⟩⟩

@[simp]
theorem toSimpleGraphInclusiveIso_apply {D : Digraph U} {E : Digraph V}
    (φ : D.Iso E) (u : U) : toSimpleGraphInclusiveIso φ u = φ u := rfl

/-- Pullback of bipartiteness of the inclusive underlying simple graph along a digraph embedding. -/
theorem isBipartite_toSimpleGraphInclusive_of_embedding {D : Digraph U} {E : Digraph V}
    (e : D.Embedding E) (hE : E.toSimpleGraphInclusive.IsBipartite) :
    D.toSimpleGraphInclusive.IsBipartite := by
  obtain ⟨c⟩ := hE; exact ⟨c.comp (toSimpleGraphInclusiveEmbedding e).toHom⟩

/-- Invariance of bipartiteness of the inclusive underlying simple graph under isomorphism. -/
theorem isBipartite_toSimpleGraphInclusive_iff_of_iso {D : Digraph U} {E : Digraph V}
    (φ : D.Iso E) :
    D.toSimpleGraphInclusive.IsBipartite ↔ E.toSimpleGraphInclusive.IsBipartite :=
  ⟨isBipartite_toSimpleGraphInclusive_of_embedding φ.symm.toRelEmbedding,
    isBipartite_toSimpleGraphInclusive_of_embedding φ.toRelEmbedding⟩

/-- A digraph `D` is loopless with bipartite inclusive underlying simple graph if and only if it
admits a Boolean 2-coloring `c : V → Bool` reversing values across every directed arc. -/
theorem isLoopless_and_isBipartite_iff_exists_bool_coloring {D : Digraph V} :
    D.IsLoopless ∧ D.toSimpleGraphInclusive.IsBipartite ↔
      ∃ c : V → Bool, ∀ ⦃u v : V⦄, D.Adj u v → c u ≠ c v := by
  constructor
  · rintro ⟨hloop, ⟨col⟩⟩
    refine ⟨fun v ↦ decide (col v = 1), fun u v huv hce ↦ ?_⟩
    have hne : col u ≠ col v := col.valid ((toSimpleGraphInclusive_adj_iff hloop).mpr (.inl huv))
    dsimp only at hce
    generalize col u = a at hne hce; generalize col v = b at hne hce
    revert hne hce; fin_cases a <;> fin_cases b <;> decide
  · rintro ⟨c, hc⟩
    have hloop : D.IsLoopless := Digraph.isLoopless_iff.mpr fun v hv ↦ hc hv rfl
    refine ⟨hloop, ⟨SimpleGraph.Coloring.mk (fun v ↦ if c v then (1 : Fin 2) else 0) ?_⟩⟩
    intro u v hadj
    have hne : c u ≠ c v :=
      ((toSimpleGraphInclusive_adj_iff hloop).mp hadj).elim (hc ·) fun hvu ↦ (hc hvu).symm
    cases hcu : c u <;> cases hcv : c v <;> simp_all

end UnderlyingAndBipartite

/-! ### 2. Properties `(N1)`, `(N2)`, `(N3)` and Two-Color Quasi-Best Match Graphs -/

section AxiomsAndTwoQBMG

variable {U V : Type*}

/-- Property `(N1)`: if `u` and `v` are two independent vertices (`u ≠ v ∧ ¬ D.Adj u v ∧
¬ D.Adj v u`), then there exist no vertices `w, t` such that `D.Adj u t`, `D.Adj v w`, and
`D.Adj t w`. -/
@[expose] def SatisfiesN1 (D : Digraph V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u →
    ¬ ∃ w t : V, D.Adj u t ∧ D.Adj v w ∧ D.Adj t w

lemma satisfiesN1_def (D : Digraph V) :
    SatisfiesN1 D = (∀ ⦃u v : V⦄, u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u →
      ¬ ∃ w t : V, D.Adj u t ∧ D.Adj v w ∧ D.Adj t w) := rfl

@[grind =]
theorem satisfiesN1_iff {D : Digraph V} :
    SatisfiesN1 D ↔ ∀ ⦃u v : V⦄, u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u →
      ¬ ∃ w t : V, D.Adj u t ∧ D.Adj v w ∧ D.Adj t w := .rfl

/-- The empty digraph `⊥` satisfies `(N1)`. -/
@[simp]
theorem satisfiesN1_bot : SatisfiesN1 (⊥ : Digraph V) := by
  rintro _ _ - ⟨_, _, hut, -, -⟩; exact hut

/-- Pulling back along a digraph embedding preserves `(N1)`. -/
theorem SatisfiesN1.of_embedding {D : Digraph U} {E : Digraph V} (e : D.Embedding E)
    (hE : SatisfiesN1 E) : SatisfiesN1 D := by
  rintro u v ⟨hne, huv, hvu⟩ ⟨w, t, hut, hvw, htw⟩
  exact hE ⟨e.injective.ne hne, mt e.map_rel_iff.mp huv, mt e.map_rel_iff.mp hvu⟩
    ⟨e w, e t, e.map_rel_iff.mpr hut, e.map_rel_iff.mpr hvw, e.map_rel_iff.mpr htw⟩

/-- Property `(N1)` is hereditary on induced subdigraphs. -/
theorem SatisfiesN1.induce {D : Digraph V} (h : SatisfiesN1 D) (S : Set V) :
    SatisfiesN1 (D.induce S) := SatisfiesN1.of_embedding (induceEmbedding D S) h

/-- Digraph isomorphisms preserve and reflect `(N1)`. -/
theorem satisfiesN1_iff_of_iso {D : Digraph U} {E : Digraph V} (φ : D.Iso E) :
    SatisfiesN1 D ↔ SatisfiesN1 E :=
  ⟨SatisfiesN1.of_embedding φ.symm.toRelEmbedding, SatisfiesN1.of_embedding φ.toRelEmbedding⟩

/-- Decidability of `SatisfiesN1` on finite decidable digraphs. -/
instance instDecidableSatisfiesN1 [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : Decidable (SatisfiesN1 D) :=
  decidable_of_iff _ satisfiesN1_iff.symm

/-- On any loopless bipartite digraph `D`, property `(N1)` is equivalent to
`D.Adj u t → D.Adj t w → D.Adj v w → D.Adj u v ∨ D.Adj v u`, since bipartiteness forces `u` and
`v` into opposite color classes. -/
theorem satisfiesN1_iff_of_isLoopless_of_isBipartite {D : Digraph V}
    (hloop : D.IsLoopless) (hbip : D.toSimpleGraphInclusive.IsBipartite) :
    SatisfiesN1 D ↔
      ∀ ⦃u t w v : V⦄, D.Adj u t → D.Adj t w → D.Adj v w → D.Adj u v ∨ D.Adj v u := by
  obtain ⟨c, hc⟩ := isLoopless_and_isBipartite_iff_exists_bool_coloring.mp ⟨hloop, hbip⟩
  refine ⟨fun hn1 u t w v hut htw hvw ↦ ?_, fun h _ _ ⟨_, huv, hvu⟩ ⟨_, _, hut, hvw, htw⟩ ↦
    (h hut htw hvw).elim huv hvu⟩
  have hne : u ≠ v := fun heq ↦
    bool_ne_of_ne_of_ne_of_ne (hc hut) (hc htw) (hc hvw) (heq ▸ rfl)
  by_contra hnot; push Not at hnot
  exact hn1 ⟨hne, hnot.1, hnot.2⟩ ⟨w, t, hut, hvw, htw⟩

/-- Property `(N2)` (bi-transitivity): whenever `D.Adj u v`, `D.Adj v w`, and `D.Adj w t`, the
shortcut `D.Adj u t` is also an arc of `D`. -/
@[expose] def IsBitransitive (D : Digraph V) : Prop :=
  ∀ ⦃u v w t : V⦄, D.Adj u v → D.Adj v w → D.Adj w t → D.Adj u t

lemma isBitransitive_def (D : Digraph V) :
    IsBitransitive D = ∀ ⦃u v w t : V⦄, D.Adj u v → D.Adj v w → D.Adj w t → D.Adj u t := rfl

@[grind =]
theorem isBitransitive_iff {D : Digraph V} :
    IsBitransitive D ↔ ∀ ⦃u v w t : V⦄, D.Adj u v → D.Adj v w → D.Adj w t → D.Adj u t := .rfl

/-- The empty digraph `⊥` is bi-transitive. -/
@[simp]
theorem isBitransitive_bot : IsBitransitive (⊥ : Digraph V) := fun _ _ _ _ h _ _ ↦ h

/-- Arc reversal preserves bi-transitivity. -/
theorem IsBitransitive.reverse {D : Digraph V} (h : IsBitransitive D) :
    IsBitransitive D.reverse := fun _ _ _ _ huv hvw hwt ↦ h hwt hvw huv

/-- Arc reversal preserves and reflects bi-transitivity. -/
@[simp]
theorem isBitransitive_reverse_iff {D : Digraph V} :
    IsBitransitive D.reverse ↔ IsBitransitive D :=
  ⟨fun h ↦ h.reverse, IsBitransitive.reverse⟩

/-- Pulling back along a digraph embedding preserves bi-transitivity. -/
theorem IsBitransitive.of_embedding {D : Digraph U} {E : Digraph V} (e : D.Embedding E)
    (hE : IsBitransitive E) : IsBitransitive D :=
  fun _ _ _ _ huv hvw hwt ↦
    e.map_rel_iff.mp (hE (e.map_rel_iff.mpr huv) (e.map_rel_iff.mpr hvw) (e.map_rel_iff.mpr hwt))

/-- Bi-transitivity is hereditary on induced subdigraphs. -/
theorem IsBitransitive.induce {D : Digraph V} (h : IsBitransitive D) (S : Set V) :
    IsBitransitive (D.induce S) := IsBitransitive.of_embedding (induceEmbedding D S) h

/-- Digraph isomorphisms preserve and reflect bi-transitivity. -/
theorem isBitransitive_iff_of_iso {D : Digraph U} {E : Digraph V} (φ : D.Iso E) :
    IsBitransitive D ↔ IsBitransitive E :=
  ⟨IsBitransitive.of_embedding φ.symm.toRelEmbedding, IsBitransitive.of_embedding φ.toRelEmbedding⟩

/-- Decidability of `IsBitransitive` on finite decidable digraphs. -/
instance instDecidableIsBitransitive [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    Decidable (IsBitransitive D) :=
  decidable_of_iff _ isBitransitive_iff.symm

/-- Property `(N3)` (nested out-neighborhoods): whenever `u` and `v` share a common out-neighbor,
either `D.outNeighborSet u ⊆ D.outNeighborSet v` or `D.outNeighborSet v ⊆ D.outNeighborSet u`. -/
@[expose] def SatisfiesN3 (D : Digraph V) : Prop :=
  ∀ ⦃u v : V⦄, (D.outNeighborSet u ∩ D.outNeighborSet v).Nonempty →
    D.outNeighborSet u ⊆ D.outNeighborSet v ∨ D.outNeighborSet v ⊆ D.outNeighborSet u

lemma satisfiesN3_def (D : Digraph V) :
    SatisfiesN3 D = (∀ ⦃u v : V⦄, (D.outNeighborSet u ∩ D.outNeighborSet v).Nonempty →
      D.outNeighborSet u ⊆ D.outNeighborSet v ∨ D.outNeighborSet v ⊆ D.outNeighborSet u) := rfl

@[grind =]
theorem satisfiesN3_iff {D : Digraph V} :
    SatisfiesN3 D ↔ ∀ ⦃u v : V⦄, (D.outNeighborSet u ∩ D.outNeighborSet v).Nonempty →
      D.outNeighborSet u ⊆ D.outNeighborSet v ∨ D.outNeighborSet v ⊆ D.outNeighborSet u := .rfl

/-- Pointwise arc formulation of `SatisfiesN3`. -/
theorem satisfiesN3_iff_forall {D : Digraph V} :
    SatisfiesN3 D ↔ ∀ ⦃u v w : V⦄, D.Adj u w → D.Adj v w →
      (∀ y : V, D.Adj u y → D.Adj v y) ∨ (∀ y : V, D.Adj v y → D.Adj u y) := by
  rw [satisfiesN3_iff]
  exact ⟨fun h _ _ w huw hvw ↦ h ⟨w, huw, hvw⟩, fun h _ _ ⟨_, huw, hvw⟩ ↦ h huw hvw⟩

/-- Under `(N3)`, if `u` and `v` share a common out-neighbor `w` and `D.Adj u y₁` with
`¬ D.Adj v y₁`, then every out-neighbor `y₂` of `v` is also an out-neighbor of `u`. -/
theorem SatisfiesN3.adj_of_adj_of_not_adj {D : Digraph V} (h : SatisfiesN3 D)
    {u v w y₁ y₂ : V} (huw : D.Adj u w) (hvw : D.Adj v w)
    (huy₁ : D.Adj u y₁) (hvny₁ : ¬ D.Adj v y₁) (hvy₂ : D.Adj v y₂) : D.Adj u y₂ :=
  (satisfiesN3_iff_forall.mp h huw hvw).elim
    (fun huv ↦ (hvny₁ (huv y₁ huy₁)).elim) (fun hvu ↦ hvu y₂ hvy₂)

/-- The empty digraph `⊥` satisfies `(N3)`. -/
@[simp]
theorem satisfiesN3_bot : SatisfiesN3 (⊥ : Digraph V) := by
  rintro _ _ ⟨_, hw, -⟩; exact hw.elim

/-- Pulling back along a digraph embedding preserves `(N3)`. -/
theorem SatisfiesN3.of_embedding {D : Digraph U} {E : Digraph V} (e : D.Embedding E)
    (hE : SatisfiesN3 E) : SatisfiesN3 D := by
  rw [satisfiesN3_iff_forall]; intro u v w huw hvw
  rcases satisfiesN3_iff_forall.mp hE (e.map_rel_iff.mpr huw) (e.map_rel_iff.mpr hvw) with h | h
  · exact .inl fun y huy ↦ e.map_rel_iff.mp (h (e y) (e.map_rel_iff.mpr huy))
  · exact .inr fun y hvy ↦ e.map_rel_iff.mp (h (e y) (e.map_rel_iff.mpr hvy))

/-- Property `(N3)` is hereditary on induced subdigraphs. -/
theorem SatisfiesN3.induce {D : Digraph V} (h : SatisfiesN3 D) (S : Set V) :
    SatisfiesN3 (D.induce S) := SatisfiesN3.of_embedding (induceEmbedding D S) h

/-- Digraph isomorphisms preserve and reflect `(N3)`. -/
theorem satisfiesN3_iff_of_iso {D : Digraph U} {E : Digraph V} (φ : D.Iso E) :
    SatisfiesN3 D ↔ SatisfiesN3 E :=
  ⟨SatisfiesN3.of_embedding φ.symm.toRelEmbedding, SatisfiesN3.of_embedding φ.toRelEmbedding⟩

/-- Decidability of `SatisfiesN3` on finite decidable digraphs. -/
instance instDecidableSatisfiesN3 [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    Decidable (SatisfiesN3 D) :=
  decidable_of_iff _ satisfiesN3_iff_forall.symm

/-- A two-color quasi-best match graph (`2-qBMG`) is a loopless digraph whose inclusive underlying
simple graph is bipartite and which satisfies `(N1)`, `(N2)` (`IsBitransitive`), and `(N3)`. -/
@[expose] def IsTwoQBMG (D : Digraph V) : Prop :=
  D.IsLoopless ∧ D.toSimpleGraphInclusive.IsBipartite ∧
    SatisfiesN1 D ∧ IsBitransitive D ∧ SatisfiesN3 D

lemma isTwoQBMG_def (D : Digraph V) :
    IsTwoQBMG D = (D.IsLoopless ∧ D.toSimpleGraphInclusive.IsBipartite ∧
      SatisfiesN1 D ∧ IsBitransitive D ∧ SatisfiesN3 D) := rfl

@[grind =]
theorem isTwoQBMG_iff {D : Digraph V} :
    IsTwoQBMG D ↔ D.IsLoopless ∧ D.toSimpleGraphInclusive.IsBipartite ∧
      SatisfiesN1 D ∧ IsBitransitive D ∧ SatisfiesN3 D := .rfl

/-- Every `2-qBMG` is loopless. -/
theorem IsTwoQBMG.isLoopless {D : Digraph V} (h : IsTwoQBMG D) : D.IsLoopless := h.1

/-- The inclusive underlying simple graph of every `2-qBMG` is bipartite. -/
theorem IsTwoQBMG.isBipartite {D : Digraph V} (h : IsTwoQBMG D) :
    D.toSimpleGraphInclusive.IsBipartite := h.2.1

/-- Every `2-qBMG` satisfies property `(N1)`. -/
theorem IsTwoQBMG.satisfiesN1 {D : Digraph V} (h : IsTwoQBMG D) : SatisfiesN1 D := h.2.2.1

/-- Every `2-qBMG` is bi-transitive (`(N2)`). -/
theorem IsTwoQBMG.isBitransitive {D : Digraph V} (h : IsTwoQBMG D) : IsBitransitive D := h.2.2.2.1

/-- Every `2-qBMG` satisfies property `(N3)`. -/
theorem IsTwoQBMG.satisfiesN3 {D : Digraph V} (h : IsTwoQBMG D) : SatisfiesN3 D := h.2.2.2.2

/-- Every `2-qBMG` admits a proper Boolean 2-coloring reversing values across every arc. -/
theorem IsTwoQBMG.exists_bool_coloring {D : Digraph V} (h : IsTwoQBMG D) :
    ∃ c : V → Bool, ∀ ⦃u v : V⦄, D.Adj u v → c u ≠ c v :=
  isLoopless_and_isBipartite_iff_exists_bool_coloring.mp ⟨h.isLoopless, h.isBipartite⟩

/-- In any `2-qBMG`, if `D.Adj u t`, `D.Adj t w`, and `D.Adj v w`, then `D.Adj u v ∨ D.Adj v u`. -/
theorem IsTwoQBMG.adj_or_adj_of_n1 {D : Digraph V} (h : IsTwoQBMG D) {u t w v : V}
    (hut : D.Adj u t) (htw : D.Adj t w) (hvw : D.Adj v w) : D.Adj u v ∨ D.Adj v u :=
  (satisfiesN1_iff_of_isLoopless_of_isBipartite h.isLoopless h.isBipartite).mp
    h.satisfiesN1 hut htw hvw

/-- In any `2-qBMG`, if `u` and `v` share a common out-neighbor `w` and `D.Adj u y₁` with
`¬ D.Adj v y₁`, then every out-neighbor `y₂` of `v` is also an out-neighbor of `u`. -/
theorem IsTwoQBMG.adj_of_n3 {D : Digraph V} (h : IsTwoQBMG D) {u v w y₁ y₂ : V}
    (huw : D.Adj u w) (hvw : D.Adj v w) (huy₁ : D.Adj u y₁) (hvny₁ : ¬ D.Adj v y₁)
    (hvy₂ : D.Adj v y₂) : D.Adj u y₂ :=
  h.satisfiesN3.adj_of_adj_of_not_adj huw hvw huy₁ hvny₁ hvy₂

/-- Constructing `IsTwoQBMG D` from an explicit Boolean 2-coloring and axioms `(N1)`–`(N3)`. -/
theorem isTwoQBMG_of_bool_coloring {D : Digraph V} (c : V → Bool)
    (hc : ∀ u v : V, D.Adj u v → c u ≠ c v)
    (hn1 : ∀ u t w v : V, D.Adj u t → D.Adj t w → D.Adj v w → D.Adj u v ∨ D.Adj v u)
    (hn2 : ∀ u v w t : V, D.Adj u v → D.Adj v w → D.Adj w t → D.Adj u t)
    (hn3 : ∀ u v w : V, D.Adj u w → D.Adj v w →
      (∀ y : V, D.Adj u y → D.Adj v y) ∨ (∀ y : V, D.Adj v y → D.Adj u y)) :
    IsTwoQBMG D := by
  have ⟨hloop, hbip⟩ := isLoopless_and_isBipartite_iff_exists_bool_coloring.mpr ⟨c, hc⟩
  exact ⟨hloop, hbip, (satisfiesN1_iff_of_isLoopless_of_isBipartite hloop hbip).mpr hn1,
    fun _ _ _ _ huv hvw hwt ↦ hn2 _ _ _ _ huv hvw hwt,
    satisfiesN3_iff_forall.mpr fun _ _ _ huw hvw ↦ hn3 _ _ _ huw hvw⟩

/-- The empty digraph `⊥` is a `2-qBMG`. -/
@[simp]
theorem isTwoQBMG_bot : IsTwoQBMG (⊥ : Digraph V) := by
  refine ⟨Digraph.isLoopless_bot, ?_, satisfiesN1_bot, isBitransitive_bot, satisfiesN3_bot⟩
  rw [Digraph.toSimpleGraphInclusive_bot]; exact SimpleGraph.IsBipartite.bot V

/-- Every loopless digraph on a subsingleton vertex type is a `2-qBMG`. -/
theorem isTwoQBMG_of_subsingleton [Subsingleton V] {D : Digraph V} (h : D.IsLoopless) :
    IsTwoQBMG D := by
  have hbot : D = ⊥ := by ext u v; simpa [Subsingleton.elim u v] using h.not_adj_self v
  subst hbot; exact isTwoQBMG_bot

/-- Pulling back along a digraph embedding preserves being a `2-qBMG`. -/
theorem IsTwoQBMG.of_embedding {D : Digraph U} {E : Digraph V} (e : D.Embedding E)
    (hE : IsTwoQBMG E) : IsTwoQBMG D :=
  ⟨Digraph.isLoopless_iff.mpr fun u hu ↦ hE.isLoopless.not_adj_self (e u) (e.map_rel_iff.mpr hu),
    isBipartite_toSimpleGraphInclusive_of_embedding e hE.isBipartite,
    SatisfiesN1.of_embedding e hE.satisfiesN1,
    IsBitransitive.of_embedding e hE.isBitransitive,
    SatisfiesN3.of_embedding e hE.satisfiesN3⟩

/-- Two-color quasi-best match graphs form a hereditary class under induced subdigraphs. -/
theorem IsTwoQBMG.induce {D : Digraph V} (h : IsTwoQBMG D) (S : Set V) :
    IsTwoQBMG (D.induce S) := IsTwoQBMG.of_embedding (induceEmbedding D S) h

/-- Digraph isomorphisms preserve and reflect being a `2-qBMG`. -/
theorem isTwoQBMG_iff_of_iso {D : Digraph U} {E : Digraph V} (φ : D.Iso E) :
    IsTwoQBMG D ↔ IsTwoQBMG E :=
  ⟨IsTwoQBMG.of_embedding φ.symm.toRelEmbedding, IsTwoQBMG.of_embedding φ.toRelEmbedding⟩

/-- Decidability of `IsTwoQBMG` on finite decidable digraphs. -/
instance instDecidableIsTwoQBMG [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : Decidable (IsTwoQBMG D) := by
  have hiff : IsTwoQBMG D ↔ (∃ c : V → Bool, ∀ u v : V, D.Adj u v → c u ≠ c v) ∧
      SatisfiesN1 D ∧ IsBitransitive D ∧ SatisfiesN3 D := by
    rw [isTwoQBMG_iff, ← and_assoc, isLoopless_and_isBipartite_iff_exists_bool_coloring]
  exact decidable_of_iff _ hiff.symm

end AxiomsAndTwoQBMG

/-! ### 3. Degeneracy, Disjoint-Edge 2-qBMGs, 2-BMGs, and Reciprocal 2-BMGs -/

section TrivialAndSubclasses

variable {U V : Type*}

/-- A digraph `D` is degenerate if it has at least one isolated vertex. -/
@[expose] def IsDegenerate (D : Digraph V) : Prop := ∃ v : V, D.IsIsolatedVertex v

lemma isDegenerate_def (D : Digraph V) : IsDegenerate D = ∃ v : V, D.IsIsolatedVertex v := rfl

@[grind =]
theorem isDegenerate_iff {D : Digraph V} :
    IsDegenerate D ↔ ∃ v : V, D.IsIsolatedVertex v := .rfl

/-- Digraph isomorphisms preserve and reflect degeneracy. -/
theorem isDegenerate_iff_of_iso {D : Digraph U} {E : Digraph V} (φ : D.Iso E) :
    IsDegenerate D ↔ IsDegenerate E := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨φ u, Digraph.isIsolatedVertex_iff.mpr fun w ↦ ?_⟩,
    fun ⟨v, hv⟩ ↦ ⟨φ.symm v, Digraph.isIsolatedVertex_iff.mpr fun z ↦ ?_⟩⟩
  · obtain ⟨z, rfl⟩ := φ.surjective w; have huz := Digraph.isIsolatedVertex_iff.mp hu z
    exact ⟨mt φ.map_rel_iff.mp huz.1, mt φ.map_rel_iff.mp huz.2⟩
  · have hvz := Digraph.isIsolatedVertex_iff.mp hv (φ z)
    exact ⟨fun h ↦ hvz.1 (by simpa using φ.map_rel_iff.mpr h),
      fun h ↦ hvz.2 (by simpa using φ.map_rel_iff.mpr h)⟩

/-- Every simple graph in which every vertex has at most one neighbor is bipartite. -/
theorem isBipartite_of_neighborSet_subsingleton {G : SimpleGraph V}
    (h : ∀ v : V, (G.neighborSet v).Subsingleton) : G.IsBipartite := by
  classical
  refine ⟨SimpleGraph.Coloring.mk
    (fun v ↦ if ∃ w : V, G.Adj v w ∧ WellOrderingRel v w then (0 : Fin 2) else 1) ?_⟩
  intro u v hadj
  rcases trichotomous_of WellOrderingRel u v with huv | rfl | hvu
  · have hu : ∃ w : V, G.Adj u w ∧ WellOrderingRel u w := ⟨v, hadj, huv⟩
    have hv : ¬ ∃ w : V, G.Adj v w ∧ WellOrderingRel v w := fun ⟨w, hvw, hrel⟩ ↦
      asymm huv ((h v hvw hadj.symm) ▸ hrel)
    simp [hu, hv]
  · exact (G.loopless.irrefl _ hadj).elim
  · have hv : ∃ w : V, G.Adj v w ∧ WellOrderingRel v w := ⟨u, hadj.symm, hvu⟩
    have hu : ¬ ∃ w : V, G.Adj u w ∧ WellOrderingRel u w := fun ⟨w, huw, hrel⟩ ↦
      asymm hvu ((h u huw hadj) ▸ hrel)
    simp [hu, hv]

/-- Any loopless digraph whose inclusive underlying simple graph has subsingleton neighborhoods
(a disjoint union of isolated vertices and single, possibly symmetric, edges) is a `2-qBMG`,
satisfying `(N1)`, `(N2)`, and `(N3)` trivially. -/
theorem isTwoQBMG_of_neighborSet_subsingleton {D : Digraph V} (hloop : D.IsLoopless)
    (hsub : ∀ v : V, (D.toSimpleGraphInclusive.neighborSet v).Subsingleton) : IsTwoQBMG D := by
  have hadj_inc : ∀ {x y : V}, D.Adj x y → D.toSimpleGraphInclusive.Adj x y :=
    fun hxy ↦ (toSimpleGraphInclusive_adj_iff hloop).mpr (.inl hxy)
  refine ⟨hloop, isBipartite_of_neighborSet_subsingleton hsub, ?_, ?_, ?_⟩
  · rintro u v ⟨-, huv, -⟩ ⟨w, t, hut, hvw, htw⟩
    have htv : t = v := hsub w (hadj_inc htw).symm (hadj_inc hvw).symm
    rw [htv] at hut; exact huv hut
  · intro u v w t huv hvw hwt
    have hvt : v = t := hsub w (hadj_inc hvw).symm (hadj_inc hwt)
    rwa [← hvt]
  · rw [satisfiesN3_iff_forall]; intro u v w huw hvw
    have huv : u = v := hsub w (hadj_inc huw).symm (hadj_inc hvw).symm
    subst huv; exact .inl fun _ hy ↦ hy

/-- Explicit 4-vertex digraph consisting of two vertex-disjoint arcs `0 → 1` and `2 → 3`. -/
@[expose] def twoDisjointArcsDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3)

lemma twoDisjointArcsDigraph_def :
    twoDisjointArcsDigraph = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3)⟩ := rfl

@[simp, grind =]
theorem twoDisjointArcsDigraph_adj (u v : Fin 4) :
    twoDisjointArcsDigraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) := .rfl

/-- `twoDisjointArcsDigraph` is a `2-qBMG`. -/
theorem isTwoQBMG_twoDisjointArcsDigraph : IsTwoQBMG twoDisjointArcsDigraph := by
  have hloop : twoDisjointArcsDigraph.IsLoopless := by
    rw [Digraph.isLoopless_iff]; intro v hv; fin_cases v <;> simp at hv
  refine isTwoQBMG_of_neighborSet_subsingleton hloop fun v x hx y hy ↦ ?_
  simp only [SimpleGraph.mem_neighborSet, toSimpleGraphInclusive_adj_iff hloop] at hx hy
  fin_cases v <;> fin_cases x <;> fin_cases y <;> simp_all

/-- `twoDisjointArcsDigraph` is non-degenerate (no vertex is isolated). -/
theorem not_isDegenerate_twoDisjointArcsDigraph : ¬ IsDegenerate twoDisjointArcsDigraph := by
  rintro ⟨v, hv⟩; rw [Digraph.isIsolatedVertex_iff] at hv
  fin_cases v
  · exact (hv 1).1 (by simp)
  · exact (hv 0).2 (by simp)
  · exact (hv 3).1 (by simp)
  · exact (hv 2).2 (by simp)

/-- A two-colored best match graph (`2-BMG`) is a sink-free `2-qBMG`. -/
@[expose] def IsTwoBMG (D : Digraph V) : Prop := IsTwoQBMG D ∧ ∀ v : V, ¬ D.IsSink v

lemma isTwoBMG_def (D : Digraph V) : IsTwoBMG D = (IsTwoQBMG D ∧ ∀ v : V, ¬ D.IsSink v) := rfl

@[grind =]
theorem isTwoBMG_iff {D : Digraph V} :
    IsTwoBMG D ↔ IsTwoQBMG D ∧ ∀ v : V, ¬ D.IsSink v := .rfl

/-- Every `2-BMG` is a `2-qBMG`. -/
theorem IsTwoBMG.isTwoQBMG {D : Digraph V} (h : IsTwoBMG D) : IsTwoQBMG D := h.1

/-- No vertex of a `2-BMG` is a sink. -/
theorem IsTwoBMG.not_isSink {D : Digraph V} (h : IsTwoBMG D) (v : V) : ¬ D.IsSink v := h.2 v

/-- Every vertex of a `2-BMG` has at least one outgoing arc. -/
theorem IsTwoBMG.exists_adj {D : Digraph V} (h : IsTwoBMG D) (v : V) : ∃ w : V, D.Adj v w := by
  have hns : ¬ D.IsSink v := h.not_isSink v; rw [Digraph.isSink_iff] at hns; push Not at hns
  exact hns

/-- Every `2-BMG` is non-degenerate (it has no isolated vertices). -/
theorem IsTwoBMG.not_isDegenerate {D : Digraph V} (h : IsTwoBMG D) : ¬ IsDegenerate D := by
  rintro ⟨v, hv⟩; obtain ⟨w, hvw⟩ := h.exists_adj v
  exact (Digraph.isIsolatedVertex_iff.mp hv w).1 hvw

/-- Digraph isomorphisms preserve and reflect being a `2-BMG`. -/
theorem isTwoBMG_iff_of_iso {D : Digraph U} {E : Digraph V} (φ : D.Iso E) :
    IsTwoBMG D ↔ IsTwoBMG E := by
  rw [isTwoBMG_iff, isTwoBMG_iff, isTwoQBMG_iff_of_iso φ]
  refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective w
    exact h u (Digraph.isSink_iff.mpr fun z huz ↦
      Digraph.isSink_iff.mp hw (φ z) (φ.map_rel_iff.mpr huz))
  · refine h (φ u) (Digraph.isSink_iff.mpr fun w huw ↦ ?_)
    obtain ⟨z, rfl⟩ := φ.surjective w
    exact Digraph.isSink_iff.mp hu z (φ.map_rel_iff.mp huw)

/-- Decidability of `IsTwoBMG` on finite decidable digraphs. -/
instance instDecidableIsTwoBMG [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : Decidable (IsTwoBMG D) := by
  have hiff : IsTwoBMG D ↔ IsTwoQBMG D ∧ ∀ v : V, ¬ ∀ w : V, ¬ D.Adj v w := by
    simp only [isTwoBMG_iff, Digraph.isSink_iff]
  exact decidable_of_iff _ hiff.symm

/-- Unlike `2-qBMG`s, the class of `2-BMG`s is not hereditary: there exists a connected 3-vertex
`2-BMG` (`0 ↔ 1`, `2 → 1`) whose induced subdigraph on `{1, 2}` has a sink at `1`. -/
theorem exists_isTwoBMG_not_isTwoBMG_induce :
    ∃ (D : Digraph (Fin 3)) (S : Set (Fin 3)), IsTwoBMG D ∧ ¬ IsTwoBMG (D.induce S) := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1)⟩
  refine ⟨D, ({1, 2} : Set (Fin 3)), ?_, ?_⟩
  · refine ⟨isTwoQBMG_of_bool_coloring (fun i ↦ decide (i = 1)) ?_ ?_ ?_ ?_, fun v hv ↦ ?_⟩
    · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
    · intro u t w v hut htw hvw
      fin_cases u <;> fin_cases t <;> fin_cases w <;> fin_cases v <;> simp_all [D]
    · intro u v w t huv hvw hwt
      fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases t <;> simp_all [D]
    · intro u v w huw hvw
      fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [D]
    · rw [Digraph.isSink_iff] at hv; fin_cases v
      · exact hv 1 (.inl ⟨rfl, rfl⟩)
      · exact hv 0 (.inr (.inl ⟨rfl, rfl⟩))
      · exact hv 1 (.inr (.inr ⟨rfl, rfl⟩))
  · intro hS
    refine hS.not_isSink ⟨1, by simp⟩ (Digraph.isSink_iff.mpr fun ⟨w, hwS⟩ hw ↦ ?_)
    rcases Digraph.induce_adj.mp hw with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · simp at hwS
    · exact absurd h (by decide)

/-- A reciprocal two-best match graph (`reciprocal 2-BMG`) is a symmetric `2-qBMG`. -/
@[expose] def IsReciprocalTwoBMG (D : Digraph V) : Prop := IsTwoQBMG D ∧ D.IsSymmetric

lemma isReciprocalTwoBMG_def (D : Digraph V) :
    IsReciprocalTwoBMG D = (IsTwoQBMG D ∧ D.IsSymmetric) := rfl

@[grind =]
theorem isReciprocalTwoBMG_iff {D : Digraph V} :
    IsReciprocalTwoBMG D ↔ IsTwoQBMG D ∧ D.IsSymmetric := .rfl

/-- Every reciprocal `2-BMG` is a `2-qBMG`. -/
theorem IsReciprocalTwoBMG.isTwoQBMG {D : Digraph V} (h : IsReciprocalTwoBMG D) : IsTwoQBMG D :=
  h.1

/-- Every reciprocal `2-BMG` is symmetric. -/
theorem IsReciprocalTwoBMG.isSymmetric {D : Digraph V} (h : IsReciprocalTwoBMG D) :
    D.IsSymmetric := h.2

/-- Pulling back along a digraph embedding preserves being a reciprocal `2-BMG`. -/
theorem IsReciprocalTwoBMG.of_embedding {D : Digraph U} {E : Digraph V} (e : D.Embedding E)
    (hE : IsReciprocalTwoBMG E) : IsReciprocalTwoBMG D :=
  ⟨hE.isTwoQBMG.of_embedding e,
    Digraph.isSymmetric_iff.mpr fun _ _ huv ↦
      e.map_rel_iff.mp (hE.isSymmetric (e.map_rel_iff.mpr huv))⟩

/-- Reciprocal `2-BMG`s form a hereditary class under induced subdigraphs. -/
theorem IsReciprocalTwoBMG.induce {D : Digraph V} (h : IsReciprocalTwoBMG D) (S : Set V) :
    IsReciprocalTwoBMG (D.induce S) := ⟨h.isTwoQBMG.induce S, h.isSymmetric.induce S⟩

/-- Digraph isomorphisms preserve and reflect being a reciprocal `2-BMG`. -/
theorem isReciprocalTwoBMG_iff_of_iso {D : Digraph U} {E : Digraph V} (φ : D.Iso E) :
    IsReciprocalTwoBMG D ↔ IsReciprocalTwoBMG E :=
  ⟨IsReciprocalTwoBMG.of_embedding φ.symm.toRelEmbedding,
    IsReciprocalTwoBMG.of_embedding φ.toRelEmbedding⟩

/-- A reciprocal `2-BMG` is sink-free (`IsTwoBMG`) if and only if it is non-degenerate. -/
theorem IsReciprocalTwoBMG.isTwoBMG_iff_not_isDegenerate {D : Digraph V}
    (h : IsReciprocalTwoBMG D) : IsTwoBMG D ↔ ¬ IsDegenerate D := by
  refine ⟨IsTwoBMG.not_isDegenerate, fun hnd ↦ ⟨h.isTwoQBMG, fun v hv ↦ hnd ⟨v, ?_⟩⟩⟩
  rw [Digraph.isIsolatedVertex_iff]; have hsink := Digraph.isSink_iff.mp hv
  exact fun w ↦ ⟨hsink w, fun hwv ↦ hsink w (h.isSymmetric hwv)⟩

/-- Decidability of `IsReciprocalTwoBMG` on finite decidable digraphs. -/
instance instDecidableIsReciprocalTwoBMG [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : Decidable (IsReciprocalTwoBMG D) := by
  have hiff : IsReciprocalTwoBMG D ↔ IsTwoQBMG D ∧ ∀ u v : V, D.Adj u v → D.Adj v u := by
    rw [isReciprocalTwoBMG_iff, Digraph.isSymmetric_iff]
  exact decidable_of_iff _ hiff.symm

end TrivialAndSubclasses

end Papers.arxiv_2408_09997
