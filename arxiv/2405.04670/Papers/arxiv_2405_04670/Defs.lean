module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Lenoir, "Isomorphisms between random
   $d$-hypergraphs", arXiv:2405.04670 (v1), https://arxiv.org/abs/2405.04670v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tuple-Induced Subhypergraphs, Uniform Random $d$-Hypergraphs, and Cylinder Laws

This module develops the foundational hypergraph, probability, and asymptotic parameter
definitions and API for Théo Lenoir, *Isomorphisms between random $d$-hypergraphs*,
`arXiv:2405.04670v1`, under standard Lean axioms:

1. **Measurable and finite configuration spaces for `TauCeti.UniformHypergraph d V`**:
   discrete $\sigma$-algebra instances, finiteness of the $d$-subset subtype
   `{e : Finset V // #e = d}` of cardinality `(|V|).choose d` without `[DecidableEq V]`,
   and the Boolean hyperedge-indicator equivalence `edgeBoolEquiv` / `edgeBoolMeasurableEquiv`
   identifying `TauCeti.UniformHypergraph d V` with `{e : Finset V // #e = d} → Bool`.
2. **Tuple-induced subhypergraphs `induceTuple`**:
   given $G = (V, E)$ and an injective $k$-tuple $I \in \mathcal{A}_{V, k}$ (`Fin k ↪ V`), the
   induced $d$-hypergraph $G_I$ on `Fin k`, functoriality under composition and relabelling,
   and equivalence with `TauCeti.UniformHypergraph.IsInducedEmbed`.
3. **Common induced subhypergraphs and `largestCommonInducedSize`**:
   existence predicate `HasCommonInducedSubgraph G₁ G₂ k`, downward monotonicity, cardinality
   bounds, order characterizations of `largestCommonInducedSize`, and exact-size characterization
   of induced embeddability of $G_2$ into $G_1$.
4. **Uniform random $d$-hypergraph law, cylinder constraints, product measure, and $W$**:
   homogeneous $p = 1/2$ Bernoulli pushforward `uniformHypergraphMeasure`, finite singleton and
   cylinder probability formulas (`uniformHypergraphMeasure_real_edge_constraints`,
   `uniformHypergraphMeasure_real_inter_outside_constraints`), relabelling and tuple-restriction
   invariance, product law `pairMeasure` and `HasLaw` / `IndepFun` bridge, and the common-tuple
   counting random variable `commonTupleCount` ($W$).
5. **Asymptotic scale parameters**:
   geometric mean size `geomMeanSize` ($N = \sqrt{N_1 N_2}$), scaling constant `scaleConst`
   ($a = \frac{2}{\log 2} d!$), and concentration centers `targetX` ($x_{N_1}$) and
   `targetY` ($y_{N_1}$).

## Main declarations

- `Papers.arxiv_2405_04670.edgeBoolEquiv`, `edgeBoolMeasurableEquiv`, `card_uniformHypergraph`
- `Papers.arxiv_2405_04670.induceTuple`, `mem_induceTuple_edges_iff`, `induceTuple_trans`,
  `exists_induceTuple_eq_iff_exists_isInducedEmbed`
- `Papers.arxiv_2405_04670.HasCommonInducedSubgraph`, `largestCommonInducedSize`,
  `le_largestCommonInducedSize_iff`, `largestCommonInducedSize_lt_iff`,
  `largestCommonInducedSize_eq_right_iff_isInducedEmbed`
- `Papers.arxiv_2405_04670.uniformHypergraphMeasure`,
  `uniformHypergraphMeasure_real_edge_constraints`,
  `uniformHypergraphMeasure_real_inter_outside_constraints`,
  `map_mapEquiv_uniformHypergraphMeasure`, `map_induceTuple_uniformHypergraphMeasure`,
  `pairMeasure`, `hasLaw_pair_of_indepFun`, `commonTupleCount`
- `Papers.arxiv_2405_04670.geomMeanSize`, `scaleConst`, `targetX`, `targetY`

## Source correspondence

- `main.tex`, Section 1.1–1.2 (lines 126–195):
  - Lines 131–141 (Eqs. `(1)`–`(3)`): `largestCommonInducedSize`, `targetX`, `targetY`,
    `largestCommonInducedSize_eq_right_iff_isInducedEmbed`, `hasLaw_pair_of_indepFun`,
    `measureReal_pair_eq_of_indepFun`.
  - Lines 162–164 (Definition 1.2): `induceTuple`, `induceTuple_def`,
    `mem_induceTuple_edges_iff`, `induceTuple_eq_iff`, `induceTuple_trans`, `induceTuple_refl`,
    `induceTuple_mapEquiv`, `isInducedEmbed_induceTuple`, `induceTuple_eq_of_isInducedEmbed`,
    `exists_induceTuple_eq_iff_exists_isInducedEmbed`.
  - Lines 172–175: `geomMeanSize`, `scaleConst`, `scaleConst_mul_log_geomMeanSize`,
    `rpow_scaleConst_mul_log_add_eq_targetX`, `edgeBoolEquiv`, `edgeBoolMeasurableEquiv`,
    `uniformHypergraphMeasure`, `pairMeasure`,
    `uniformHypergraphMeasure_real_edge_constraints`,
    `uniformHypergraphMeasure_real_inter_outside_constraints`,
    `map_mapEquiv_uniformHypergraphMeasure`, `map_induceTuple_uniformHypergraphMeasure`.
  - Lines 180–181 ($|\mathcal{A}_{M, k}| = (M)_k$): `card_embedding_fin`.
  - Lines 183–187 ($W$ and $\{W > 0\}$ equivalence): `commonTupleCount`,
    `commonTupleCount_eq_sum_ite`, `commonTupleCount_sq_eq_sum_ite`, `commonTupleCount_pos_iff`,
    `HasCommonInducedSubgraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_04670

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Measurable and finite space setup for `TauCeti.UniformHypergraph` -/

/-- Discrete (power-set) $\sigma$-algebra on $d$-uniform hypergraphs over $V$. -/
scoped instance instMeasurableSpaceUniformHypergraph (d : ℕ) (V : Type*) :
    MeasurableSpace (TauCeti.UniformHypergraph d V) := ⊤

/-- Every subset of `TauCeti.UniformHypergraph d V` is measurable in the discrete
$\sigma$-algebra. -/
scoped instance instDiscreteMeasurableSpaceUniformHypergraph (d : ℕ) (V : Type*) :
    DiscreteMeasurableSpace (TauCeti.UniformHypergraph d V) := ⟨fun _ ↦ trivial⟩

/-- Computable decidable equality on `TauCeti.UniformHypergraph d V` whenever `[DecidableEq V]`
holds, decided via hyperedge-finset equality. -/
scoped instance instDecidableEqUniformHypergraph (d : ℕ) (V : Type*) [DecidableEq V] :
    DecidableEq (TauCeti.UniformHypergraph d V) :=
  fun G H ↦ decidable_of_iff (G.edges = H.edges) TauCeti.UniformHypergraph.ext_iff.symm

/-- Canonical `Fintype` structure on the subtype `{e : Finset V // #e = d}` of $d$-element subsets
of a finite vertex type $V$, requiring no `[DecidableEq V]` assumption. -/
scoped instance instFintypeSubCardEq (d : ℕ) (V : Type*) [Fintype V] :
    Fintype {e : Finset V // #e = d} :=
  Fintype.ofEquiv ((Finset.univ : Finset V).powersetCard d)
    (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powersetCard_univ)

/-- The number of $d$-element subsets of a finite vertex type $V$ equals `(|V|).choose d`. -/
@[simp]
theorem card_subCardEq (d : ℕ) (V : Type*) [Fintype V] :
    Fintype.card {e : Finset V // #e = d} = (Fintype.card V).choose d := by
  rw [← Fintype.card_congr
    (Equiv.subtypeEquivRight fun e : Finset V ↦ Finset.mem_powersetCard_univ (k := d) (s := e)),
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Bijection identifying Boolean configurations `{e : Finset V // #e = d} → Bool` with $d$-uniform
hypergraphs on a finite vertex type $V$. -/
noncomputable def edgeBoolEquiv (d : ℕ) (V : Type*) [Fintype V] :
    ({e : Finset V // #e = d} → Bool) ≃ TauCeti.UniformHypergraph d V where
  toFun ω :=
    { edges := ((Finset.univ : Finset {e : Finset V // #e = d}).filter
        (fun e ↦ ω e = true)).map (Function.Embedding.subtype _)
      edge_card := by
        intro e he
        rcases Finset.mem_map.mp he with ⟨f, _, rfl⟩
        exact f.2 }
  invFun G e := @decide (e.1 ∈ G.edges) (Classical.propDecidable _)
  left_inv ω := by
    ext ⟨e, he⟩
    rw [Bool.eq_iff_iff]
    change @decide (e ∈ (((Finset.univ : Finset {e : Finset V // #e = d}).filter
      (fun x ↦ ω x = true)).map (Function.Embedding.subtype _))) (Classical.propDecidable _) =
      true ↔ ω ⟨e, he⟩ = true
    rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
    simp [he]
  right_inv G := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists]
    refine ⟨?_, fun he ↦ ⟨e, G.edge_card e he, ?_, rfl⟩⟩
    · rintro ⟨a, _, hdec, rfl⟩
      exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hdec
    · exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr he

/-- Definitional characterization of the hyperedge finset of `edgeBoolEquiv d V ω`. -/
theorem edgeBoolEquiv_def (d : ℕ) (V : Type*) [Fintype V]
    (ω : {e : Finset V // #e = d} → Bool) :
    (edgeBoolEquiv d V ω).edges =
      ((Finset.univ : Finset {e : Finset V // #e = d}).filter
        (fun e ↦ ω e = true)).map (Function.Embedding.subtype _) := rfl

/-- Membership of a vertex subset $e \subseteq V$ in `(edgeBoolEquiv d V ω).edges`. -/
@[simp, grind =]
theorem mem_edges_edgeBoolEquiv_iff {d : ℕ} {V : Type*} [Fintype V]
    {ω : {e : Finset V // #e = d} → Bool} {e : Finset V} :
    e ∈ (edgeBoolEquiv d V ω).edges ↔ ∃ h : #e = d, ω ⟨e, h⟩ = true := by
  simp [edgeBoolEquiv_def]

/-- For a $d$-element subset $e \subseteq V$, membership in `(edgeBoolEquiv d V ω).edges` holds
iff `ω ⟨e, he⟩ = true`. -/
theorem mem_edges_edgeBoolEquiv_of_card_eq {d : ℕ} {V : Type*} [Fintype V]
    {ω : {e : Finset V // #e = d} → Bool} {e : Finset V} (he : #e = d) :
    e ∈ (edgeBoolEquiv d V ω).edges ↔ ω ⟨e, he⟩ = true := by
  simp [he]

/-- Coordinate evaluation of `(edgeBoolEquiv d V).symm G` at a $d$-subset $e$. -/
@[simp, grind =]
theorem edgeBoolEquiv_symm_apply_eq_true {d : ℕ} {V : Type*} [Fintype V]
    (G : TauCeti.UniformHypergraph d V) (e : {e : Finset V // #e = d}) :
    (edgeBoolEquiv d V).symm G e = true ↔ (e : Finset V) ∈ G.edges := by
  change @decide (e.1 ∈ G.edges) (Classical.propDecidable _) = true ↔ e.1 ∈ G.edges
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Measurable isomorphism between Boolean hyperedge configurations `{e : Finset V // #e = d} →
Bool` and `TauCeti.UniformHypergraph d V`. -/
noncomputable def edgeBoolMeasurableEquiv (d : ℕ) (V : Type*) [Fintype V] :
    ({e : Finset V // #e = d} → Bool) ≃ᵐ TauCeti.UniformHypergraph d V where
  toEquiv := edgeBoolEquiv d V
  measurable_toFun := by
    intro s _
    rw [ProbabilityTheory.measurableSpace_pi_bool_eq_top]
    trivial
  measurable_invFun := Measurable.of_discrete

/-- Definitional underlying equivalence of `edgeBoolMeasurableEquiv`. -/
theorem edgeBoolMeasurableEquiv_def (d : ℕ) (V : Type*) [Fintype V] :
    (edgeBoolMeasurableEquiv d V).toEquiv = edgeBoolEquiv d V := rfl

/-- Evaluation of `edgeBoolMeasurableEquiv` agrees with `edgeBoolEquiv`. -/
@[simp, grind =]
theorem edgeBoolMeasurableEquiv_apply (d : ℕ) (V : Type*) [Fintype V]
    (ω : {e : Finset V // #e = d} → Bool) :
    edgeBoolMeasurableEquiv d V ω = edgeBoolEquiv d V ω := rfl

/-- Evaluation of `(edgeBoolMeasurableEquiv d V).symm` agrees with `(edgeBoolEquiv d V).symm`. -/
@[simp, grind =]
theorem edgeBoolMeasurableEquiv_symm_apply (d : ℕ) (V : Type*) [Fintype V]
    (G : TauCeti.UniformHypergraph d V) :
    (edgeBoolMeasurableEquiv d V).symm G = (edgeBoolEquiv d V).symm G := rfl

/-- Canonical `Fintype` structure on $d$-uniform hypergraphs over a finite vertex type $V$. -/
noncomputable scoped instance instFintypeUniformHypergraph (d : ℕ) (V : Type*) [Fintype V] :
    Fintype (TauCeti.UniformHypergraph d V) := by
  classical
  exact Fintype.ofEquiv ({e : Finset V // #e = d} → Bool) (edgeBoolEquiv d V)

/-- There are $2^{\binom{|V|}{d}}$ distinct $d$-uniform hypergraphs on a finite vertex type $V$. -/
@[simp, grind =]
theorem card_uniformHypergraph (d : ℕ) (V : Type*) [Fintype V] :
    Fintype.card (TauCeti.UniformHypergraph d V) = 2 ^ (Fintype.card V).choose d := by
  classical
  rw [Fintype.card_congr (edgeBoolEquiv d V).symm, Fintype.card_fun, Fintype.card_bool,
    card_subCardEq]

/-! ### 2. Tuple-induced subhypergraph `induceTuple` -/

/-- The number of injective $k$-tuples of distinct vertices in `Fin M` equals the falling
factorial $M(M - 1)\cdots(M - k + 1) = (M)_k$. -/
theorem card_embedding_fin (M k : ℕ) :
    Fintype.card (Fin k ↪ Fin M) = M.descFactorial k := by
  simp

/-- The $d$-uniform subhypergraph $G_I$ on `Fin k` induced by a $d$-uniform hypergraph $G$ on $V$
along an injective $k$-tuple $I : \mathrm{Fin}\,k \hookrightarrow V$: a $d$-subset $J \subseteq
\mathrm{Fin}\,k$ is an edge of $G_I$ iff $\{I(j) \mid j \in J\}$ is an edge of $G$. -/
noncomputable def induceTuple {d k : ℕ} {V : Type*} (G : TauCeti.UniformHypergraph d V)
    (I : Fin k ↪ V) : TauCeti.UniformHypergraph d (Fin k) where
  edges := @Finset.filter (Finset (Fin k)) (fun J ↦ J.map I ∈ G.edges)
    (Classical.decPred _) ((Finset.univ : Finset (Fin k)).powersetCard d)
  edge_card := by
    intro J hJ
    exact (Finset.mem_powersetCard.mp
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hJ).1).2

/-- Definitional unfolding of the hyperedge finset of `induceTuple G I`. -/
theorem induceTuple_def {d k : ℕ} {V : Type*} (G : TauCeti.UniformHypergraph d V)
    (I : Fin k ↪ V) :
    (induceTuple G I).edges =
      @Finset.filter (Finset (Fin k)) (fun J ↦ J.map I ∈ G.edges)
        (Classical.decPred _) ((Finset.univ : Finset (Fin k)).powersetCard d) := rfl

/-- A subset $J \subseteq \mathrm{Fin}\,k$ is an edge of `induceTuple G I` iff `J.map I ∈
G.edges`. -/
@[simp, grind =]
theorem mem_induceTuple_edges_iff {d k : ℕ} {V : Type*} {G : TauCeti.UniformHypergraph d V}
    {I : Fin k ↪ V} {J : Finset (Fin k)} :
    J ∈ (induceTuple G I).edges ↔ J.map I ∈ G.edges := by
  rw [induceTuple_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powersetCard_univ]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hcard := G.edge_card (J.map I) h
  rwa [Finset.card_map] at hcard

/-- Two tuple-induced $d$-hypergraphs `induceTuple G₁ I` and `induceTuple G₂ J` coincide iff they
agree on every $d$-element index subset $K \subseteq \mathrm{Fin}\,k$. -/
theorem induceTuple_eq_iff {d k : ℕ} {V₁ V₂ : Type*}
    {G₁ : TauCeti.UniformHypergraph d V₁} {G₂ : TauCeti.UniformHypergraph d V₂}
    {I : Fin k ↪ V₁} {J : Fin k ↪ V₂} :
    induceTuple G₁ I = induceTuple G₂ J ↔
      ∀ K : Finset (Fin k), #K = d → (K.map I ∈ G₁.edges ↔ K.map J ∈ G₂.edges) := by
  rw [TauCeti.UniformHypergraph.ext_iff, Finset.ext_iff]
  refine ⟨fun h K _ ↦ by simpa using h K, fun h K ↦ ?_⟩
  rw [mem_induceTuple_edges_iff, mem_induceTuple_edges_iff]
  by_cases hK : #K = d
  · exact h K hK
  · refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
    · have hc := G₁.edge_card (K.map I) h₁
      rw [Finset.card_map] at hc
      exact absurd hc hK
    · have hc := G₂.edge_card (K.map J) h₂
      rw [Finset.card_map] at hc
      exact absurd hc hK

/-- Iterated tuple induction corresponds to composition of vertex embeddings. -/
@[simp, grind =]
theorem induceTuple_trans {d k m : ℕ} {V : Type*} (G : TauCeti.UniformHypergraph d V)
    (I : Fin k ↪ V) (J : Fin m ↪ Fin k) :
    induceTuple (induceTuple G I) J = induceTuple G (J.trans I) := by
  ext K
  simp [Finset.map_map]

/-- Inducing along the identity embedding on `Fin k` recovers $G$. -/
@[simp, grind =]
theorem induceTuple_refl {d k : ℕ} (G : TauCeti.UniformHypergraph d (Fin k)) :
    induceTuple G (Function.Embedding.refl (Fin k)) = G := by
  ext K
  simp

/-- Tuple induction commutes with pushing forward along a vertex bijection `φ : U ≃ V`. -/
@[simp, grind =]
theorem induceTuple_mapEquiv {d k : ℕ} {U V : Type*} (φ : U ≃ V)
    (G : TauCeti.UniformHypergraph d U) (I : Fin k ↪ U) :
    induceTuple (G.mapEquiv φ) (I.trans φ.toEmbedding) = induceTuple G I := by
  ext K
  rw [mem_induceTuple_edges_iff, mem_induceTuple_edges_iff, ← Finset.map_map,
    TauCeti.UniformHypergraph.map_mem_mapEquiv_edges_iff]

/-- Inducing `G.mapEquiv φ` along `J : Fin k ↪ V` pulls back to `J.trans φ.symm.toEmbedding`. -/
theorem induceTuple_mapEquiv_apply {d k : ℕ} {U V : Type*} (φ : U ≃ V)
    (G : TauCeti.UniformHypergraph d U) (J : Fin k ↪ V) :
    induceTuple (G.mapEquiv φ) J = induceTuple G (J.trans φ.symm.toEmbedding) := by
  have hJ : J = (J.trans φ.symm.toEmbedding).trans φ.toEmbedding := by
    ext x
    simp
  conv_lhs => rw [hJ]
  exact induceTuple_mapEquiv φ G (J.trans φ.symm.toEmbedding)

/-- Inducing the empty $d$-hypergraph along any tuple yields the empty $d$-hypergraph. -/
@[simp, grind =]
theorem induceTuple_empty {d k : ℕ} {V : Type*} (I : Fin k ↪ V) :
    induceTuple (TauCeti.UniformHypergraph.empty d V) I =
      TauCeti.UniformHypergraph.empty d (Fin k) := by
  ext K
  simp

/-- When $k < d$, every tuple-induced $d$-hypergraph on `Fin k` is empty. -/
theorem induceTuple_eq_empty_of_lt {d k : ℕ} {V : Type*} (G : TauCeti.UniformHypergraph d V)
    (I : Fin k ↪ V) (hk : k < d) :
    induceTuple G I = TauCeti.UniformHypergraph.empty d (Fin k) := by
  ext K
  simp only [TauCeti.UniformHypergraph.edges_empty, Finset.notMem_empty, iff_false]
  intro hK
  have hcard : #K = d := (induceTuple G I).edge_card K hK
  have hle : #K ≤ k := by simpa using K.card_le_univ
  omega

/-- For any injective $k$-tuple $I$, $I$ is an induced embedding of `induceTuple G I` into $G$. -/
theorem isInducedEmbed_induceTuple {d k : ℕ} {V : Type*} [DecidableEq V]
    (G : TauCeti.UniformHypergraph d V) (I : Fin k ↪ V) :
    (induceTuple G I).IsInducedEmbed G I := by
  refine TauCeti.UniformHypergraph.isInducedEmbed_iff.mpr ⟨I.injective, fun e _ ↦ ?_⟩
  rw [mem_induceTuple_edges_iff, Finset.map_eq_image]

/-- Any induced embedding $f : \mathrm{Fin}\,k \to V$ of $H$ into $G$ identifies $H$ with
`induceTuple G` along `f`. -/
theorem induceTuple_eq_of_isInducedEmbed {d k : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph d (Fin k)} {G : TauCeti.UniformHypergraph d V}
    {f : Fin k → V} (hf : H.IsInducedEmbed G f) :
    induceTuple G ⟨f, (TauCeti.UniformHypergraph.isInducedEmbed_iff.mp hf).1⟩ = H := by
  rcases TauCeti.UniformHypergraph.isInducedEmbed_iff.mp hf with ⟨hfinj, hiff⟩
  ext e
  by_cases he : #e = d
  · rw [mem_induceTuple_edges_iff, hiff he, Finset.map_eq_image]
    rfl
  · refine ⟨fun h₁ ↦ absurd ((induceTuple G ⟨f, hfinj⟩).edge_card e h₁) he,
      fun h₂ ↦ absurd (H.edge_card e h₂) he⟩

/-- On finite vertex sets `Fin N₁` and `Fin N₂`, $G_2$ arises as `induceTuple G₁ I` for some
$I : \mathrm{Fin}\,N_2 \hookrightarrow \mathrm{Fin}\,N_1$ iff $G_2$ admits an induced embedding
into $G_1$. -/
theorem exists_induceTuple_eq_iff_exists_isInducedEmbed {d N₁ N₂ : ℕ}
    {G₁ : TauCeti.UniformHypergraph d (Fin N₁)}
    {G₂ : TauCeti.UniformHypergraph d (Fin N₂)} :
    (∃ I : Fin N₂ ↪ Fin N₁, induceTuple G₁ I = G₂) ↔
      ∃ f : Fin N₂ → Fin N₁, G₂.IsInducedEmbed G₁ f :=
  ⟨fun ⟨I, hI⟩ ↦ ⟨I, hI ▸ isInducedEmbed_induceTuple G₁ I⟩,
    fun ⟨f, hf⟩ ↦
      ⟨⟨f, (TauCeti.UniformHypergraph.isInducedEmbed_iff.mp hf).1⟩,
        induceTuple_eq_of_isInducedEmbed hf⟩⟩

/-! ### 3. Common induced subhypergraphs and `largestCommonInducedSize` -/

/-- Two $d$-uniform hypergraphs $G_1$ and $G_2$ have a common induced subhypergraph of order $k$ if
there exist injective $k$-tuples $I$ in $V_1$ and $J$ in $V_2$ with $G_{1, I} = G_{2, J}$. -/
def HasCommonInducedSubgraph {d : ℕ} {V₁ V₂ : Type*}
    (G₁ : TauCeti.UniformHypergraph d V₁) (G₂ : TauCeti.UniformHypergraph d V₂) (k : ℕ) : Prop :=
  ∃ (I : Fin k ↪ V₁) (J : Fin k ↪ V₂), induceTuple G₁ I = induceTuple G₂ J

/-- Definitional unfolding of `HasCommonInducedSubgraph`. -/
theorem hasCommonInducedSubgraph_def {d : ℕ} {V₁ V₂ : Type*}
    (G₁ : TauCeti.UniformHypergraph d V₁) (G₂ : TauCeti.UniformHypergraph d V₂) (k : ℕ) :
    HasCommonInducedSubgraph G₁ G₂ k =
      ∃ (I : Fin k ↪ V₁) (J : Fin k ↪ V₂), induceTuple G₁ I = induceTuple G₂ J := rfl

/-- Characterization of `HasCommonInducedSubgraph G₁ G₂ k` via existence of matching injective
$k$-tuples. -/
@[simp, grind =]
theorem hasCommonInducedSubgraph_iff {d : ℕ} {V₁ V₂ : Type*}
    {G₁ : TauCeti.UniformHypergraph d V₁} {G₂ : TauCeti.UniformHypergraph d V₂} {k : ℕ} :
    HasCommonInducedSubgraph G₁ G₂ k ↔
      ∃ (I : Fin k ↪ V₁) (J : Fin k ↪ V₂), induceTuple G₁ I = induceTuple G₂ J := Iff.rfl

/-- Equivalence between `HasCommonInducedSubgraph G₁ G₂ k` and existence of a $k$-vertex
$d$-hypergraph admitting induced embeddings into both $G_1$ and $G_2$. -/
theorem hasCommonInducedSubgraph_iff_exists_isInducedEmbed {d : ℕ} {V₁ V₂ : Type*}
    [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : TauCeti.UniformHypergraph d V₁} {G₂ : TauCeti.UniformHypergraph d V₂} {k : ℕ} :
    HasCommonInducedSubgraph G₁ G₂ k ↔
      ∃ H : TauCeti.UniformHypergraph d (Fin k),
        (∃ f₁ : Fin k → V₁, H.IsInducedEmbed G₁ f₁) ∧
        (∃ f₂ : Fin k → V₂, H.IsInducedEmbed G₂ f₂) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨I, J, hIJ⟩
    exact ⟨induceTuple G₁ I, ⟨I, isInducedEmbed_induceTuple G₁ I⟩,
      ⟨J, hIJ ▸ isInducedEmbed_induceTuple G₂ J⟩⟩
  · rintro ⟨H, ⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩
    exact ⟨⟨f₁, (TauCeti.UniformHypergraph.isInducedEmbed_iff.mp hf₁).1⟩,
      ⟨f₂, (TauCeti.UniformHypergraph.isInducedEmbed_iff.mp hf₂).1⟩,
      (induceTuple_eq_of_isInducedEmbed hf₁).trans (induceTuple_eq_of_isInducedEmbed hf₂).symm⟩

/-- Symmetry of `HasCommonInducedSubgraph` in the two hypergraphs. -/
theorem hasCommonInducedSubgraph_symm {d : ℕ} {V₁ V₂ : Type*}
    {G₁ : TauCeti.UniformHypergraph d V₁} {G₂ : TauCeti.UniformHypergraph d V₂} {k : ℕ} :
    HasCommonInducedSubgraph G₁ G₂ k ↔ HasCommonInducedSubgraph G₂ G₁ k :=
  ⟨fun ⟨I, J, h⟩ ↦ ⟨J, I, h.symm⟩, fun ⟨J, I, h⟩ ↦ ⟨I, J, h.symm⟩⟩

/-- Implication form of symmetry for `HasCommonInducedSubgraph`. -/
theorem HasCommonInducedSubgraph.symm {d : ℕ} {V₁ V₂ : Type*}
    {G₁ : TauCeti.UniformHypergraph d V₁} {G₂ : TauCeti.UniformHypergraph d V₂} {k : ℕ}
    (h : HasCommonInducedSubgraph G₁ G₂ k) : HasCommonInducedSubgraph G₂ G₁ k :=
  hasCommonInducedSubgraph_symm.mp h

/-- For $d \ge 1$, every pair of $d$-uniform hypergraphs shares the $0$-vertex empty induced
subhypergraph. -/
theorem hasCommonInducedSubgraph_zero {d : ℕ} {V₁ V₂ : Type*}
    (G₁ : TauCeti.UniformHypergraph d V₁) (G₂ : TauCeti.UniformHypergraph d V₂) (hd : 1 ≤ d) :
    HasCommonInducedSubgraph G₁ G₂ 0 := by
  refine ⟨Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty, ?_⟩
  rw [induceTuple_eq_empty_of_lt _ _ hd, induceTuple_eq_empty_of_lt _ _ hd]

/-- Downward monotonicity of `HasCommonInducedSubgraph`: a common induced subhypergraph of size $k$
restricts to one of any size $k' \le k$. -/
theorem HasCommonInducedSubgraph.anti {d : ℕ} {V₁ V₂ : Type*}
    {G₁ : TauCeti.UniformHypergraph d V₁} {G₂ : TauCeti.UniformHypergraph d V₂}
    {k' k : ℕ} (hle : k' ≤ k) (h : HasCommonInducedSubgraph G₁ G₂ k) :
    HasCommonInducedSubgraph G₁ G₂ k' := by
  rcases h with ⟨I, J, hIJ⟩
  let ι : Fin k' ↪ Fin k := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  refine ⟨ι.trans I, ι.trans J, ?_⟩
  rw [← induceTuple_trans, ← induceTuple_trans, hIJ]

/-- No common induced subhypergraph can exceed the vertex count of the first hypergraph. -/
theorem not_hasCommonInducedSubgraph_of_card_lt_left {d : ℕ} {V₁ V₂ : Type*} [Fintype V₁]
    {G₁ : TauCeti.UniformHypergraph d V₁} {G₂ : TauCeti.UniformHypergraph d V₂} {k : ℕ}
    (hk : Fintype.card V₁ < k) :
    ¬ HasCommonInducedSubgraph G₁ G₂ k := by
  rintro ⟨I, _, _⟩
  have hle := Fintype.card_le_of_embedding I
  rw [Fintype.card_fin] at hle
  omega

/-- No common induced subhypergraph can exceed the vertex count of the second hypergraph. -/
theorem not_hasCommonInducedSubgraph_of_card_lt_right {d : ℕ} {V₁ V₂ : Type*} [Fintype V₂]
    {G₁ : TauCeti.UniformHypergraph d V₁} {G₂ : TauCeti.UniformHypergraph d V₂} {k : ℕ}
    (hk : Fintype.card V₂ < k) :
    ¬ HasCommonInducedSubgraph G₁ G₂ k :=
  fun h ↦ not_hasCommonInducedSubgraph_of_card_lt_left hk h.symm

/-- When $V_1$ is finite, the set of common induced subhypergraph orders is bounded above. -/
theorem bddAbove_hasCommonInducedSubgraph {d : ℕ} {V₁ V₂ : Type*} [Finite V₁]
    (G₁ : TauCeti.UniformHypergraph d V₁) (G₂ : TauCeti.UniformHypergraph d V₂) :
    BddAbove {k : ℕ | HasCommonInducedSubgraph G₁ G₂ k} := by
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  refine ⟨Fintype.card V₁, fun k hk ↦ ?_⟩
  by_contra! hlt
  exact not_hasCommonInducedSubgraph_of_card_lt_left hlt hk

/-- Maximum vertex size of a common induced subhypergraph of two $d$-uniform hypergraphs $G_1$
and $G_2$ (attained whenever either vertex set is finite and $d \ge 1$). -/
noncomputable def largestCommonInducedSize {d : ℕ} {V₁ V₂ : Type*}
    (G₁ : TauCeti.UniformHypergraph d V₁) (G₂ : TauCeti.UniformHypergraph d V₂) : ℕ :=
  sSup {k : ℕ | HasCommonInducedSubgraph G₁ G₂ k}

/-- Definitional unfolding of `largestCommonInducedSize`. -/
theorem largestCommonInducedSize_def {d : ℕ} {V₁ V₂ : Type*}
    (G₁ : TauCeti.UniformHypergraph d V₁) (G₂ : TauCeti.UniformHypergraph d V₂) :
    largestCommonInducedSize G₁ G₂ = sSup {k : ℕ | HasCommonInducedSubgraph G₁ G₂ k} := rfl

/-- Symmetry of `largestCommonInducedSize` in its two arguments. -/
theorem largestCommonInducedSize_symm {d : ℕ} {V₁ V₂ : Type*}
    (G₁ : TauCeti.UniformHypergraph d V₁) (G₂ : TauCeti.UniformHypergraph d V₂) :
    largestCommonInducedSize G₁ G₂ = largestCommonInducedSize G₂ G₁ := by
  rw [largestCommonInducedSize_def, largestCommonInducedSize_def]
  congr 1
  ext k
  exact hasCommonInducedSubgraph_symm

/-- When $V_1$ is finite and $d \ge 1$, the supremum `largestCommonInducedSize G₁ G₂` is attained
by a genuine common induced subhypergraph. -/
theorem hasCommonInducedSubgraph_largestCommonInducedSize {d : ℕ} {V₁ V₂ : Type*} [Finite V₁]
    (G₁ : TauCeti.UniformHypergraph d V₁) (G₂ : TauCeti.UniformHypergraph d V₂) (hd : 1 ≤ d) :
    HasCommonInducedSubgraph G₁ G₂ (largestCommonInducedSize G₁ G₂) :=
  Nat.sSup_mem ⟨0, hasCommonInducedSubgraph_zero G₁ G₂ hd⟩
    (bddAbove_hasCommonInducedSubgraph G₁ G₂)

/-- For finite $V_1$ and $d \ge 1$, `k ≤ largestCommonInducedSize G₁ G₂` iff $G_1$ and $G_2$ have
a common induced subhypergraph of size $k$. -/
@[simp]
theorem le_largestCommonInducedSize_iff {d : ℕ} {V₁ V₂ : Type*} [Finite V₁]
    {G₁ : TauCeti.UniformHypergraph d V₁} {G₂ : TauCeti.UniformHypergraph d V₂}
    (hd : 1 ≤ d) {k : ℕ} :
    k ≤ largestCommonInducedSize G₁ G₂ ↔ HasCommonInducedSubgraph G₁ G₂ k := by
  refine ⟨fun hle ↦ (hasCommonInducedSubgraph_largestCommonInducedSize G₁ G₂ hd).anti hle,
    fun hk ↦ le_csSup (bddAbove_hasCommonInducedSubgraph G₁ G₂) hk⟩

/-- For finite $V_1$ and $d \ge 1$, `largestCommonInducedSize G₁ G₂ < k` iff $G_1$ and $G_2$ have
no common induced subhypergraph of size $k$. -/
@[simp]
theorem largestCommonInducedSize_lt_iff {d : ℕ} {V₁ V₂ : Type*} [Finite V₁]
    {G₁ : TauCeti.UniformHypergraph d V₁} {G₂ : TauCeti.UniformHypergraph d V₂}
    (hd : 1 ≤ d) {k : ℕ} :
    largestCommonInducedSize G₁ G₂ < k ↔ ¬ HasCommonInducedSubgraph G₁ G₂ k := by
  rw [← not_le, le_largestCommonInducedSize_iff hd]

/-- The largest common induced subhypergraph of $G_1$ and $G_2$ has at most `|V₁|` vertices. -/
theorem largestCommonInducedSize_le_left {d : ℕ} {V₁ V₂ : Type*} [Fintype V₁]
    {G₁ : TauCeti.UniformHypergraph d V₁} {G₂ : TauCeti.UniformHypergraph d V₂} (hd : 1 ≤ d) :
    largestCommonInducedSize G₁ G₂ ≤ Fintype.card V₁ := by
  by_contra! hlt
  exact not_hasCommonInducedSubgraph_of_card_lt_left hlt
    (hasCommonInducedSubgraph_largestCommonInducedSize G₁ G₂ hd)

/-- The largest common induced subhypergraph of $G_1$ and $G_2$ has at most `|V₂|` vertices. -/
theorem largestCommonInducedSize_le_right {d : ℕ} {V₁ V₂ : Type*} [Fintype V₂]
    {G₁ : TauCeti.UniformHypergraph d V₁} {G₂ : TauCeti.UniformHypergraph d V₂} (hd : 1 ≤ d) :
    largestCommonInducedSize G₁ G₂ ≤ Fintype.card V₂ := by
  rw [largestCommonInducedSize_symm]
  exact largestCommonInducedSize_le_left hd

/-- On `Fin N₁` and `Fin N₂`, having a common induced subhypergraph of full order $N_2$ is
equivalent to $G_2 = G_{1, I}$ for some injective $I : \mathrm{Fin}\,N_2 \hookrightarrow
\mathrm{Fin}\,N_1$. -/
theorem hasCommonInducedSubgraph_self_right_iff {d N₁ N₂ : ℕ}
    {G₁ : TauCeti.UniformHypergraph d (Fin N₁)} {G₂ : TauCeti.UniformHypergraph d (Fin N₂)} :
    HasCommonInducedSubgraph G₁ G₂ N₂ ↔ ∃ I : Fin N₂ ↪ Fin N₁, induceTuple G₁ I = G₂ := by
  refine ⟨?_, fun ⟨I, hI⟩ ↦ ⟨I, Function.Embedding.refl (Fin N₂), by simpa using hI⟩⟩
  rintro ⟨I, J, hIJ⟩
  let φ : Fin N₂ ≃ Fin N₂ := Equiv.ofBijective J (Finite.injective_iff_bijective.mp J.injective)
  have htrans : φ.symm.toEmbedding.trans J = Function.Embedding.refl (Fin N₂) := by
    apply DFunLike.ext
    intro x
    exact φ.apply_symm_apply x
  refine ⟨φ.symm.toEmbedding.trans I, ?_⟩
  rw [← induceTuple_trans, hIJ, induceTuple_trans, htrans, induceTuple_refl]

/-- For $d \ge 1$, the largest common induced subhypergraph of $G_1$ (on `Fin N₁`) and $G_2$ (on
`Fin N₂`) has size $N_2$ iff $G_2$ embeds as an induced subhypergraph into $G_1$. -/
theorem largestCommonInducedSize_eq_right_iff_isInducedEmbed {d N₁ N₂ : ℕ} (hd : 1 ≤ d)
    {G₁ : TauCeti.UniformHypergraph d (Fin N₁)} {G₂ : TauCeti.UniformHypergraph d (Fin N₂)} :
    largestCommonInducedSize G₁ G₂ = N₂ ↔ ∃ f : Fin N₂ → Fin N₁, G₂.IsInducedEmbed G₁ f := by
  have hle : largestCommonInducedSize G₁ G₂ ≤ N₂ := by
    simpa using largestCommonInducedSize_le_right (G₁ := G₁) (G₂ := G₂) hd
  rw [← exists_induceTuple_eq_iff_exists_isInducedEmbed, ← hasCommonInducedSubgraph_self_right_iff,
    ← le_largestCommonInducedSize_iff hd]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm hle h⟩

/-! ### 4. Uniform random $d$-hypergraph measure, cylinder laws, product measure, and $W$ -/

/-- The uniform random $d$-hypergraph probability measure on a finite vertex type $V$, in which
each $d$-element vertex subset is present independently with probability $1/2$. -/
noncomputable def uniformHypergraphMeasure (d : ℕ) (V : Type*) [Fintype V] :
    Measure (TauCeti.UniformHypergraph d V) :=
  (bernoulliHomMeasure {e : Finset V // #e = d} ⟨1 / 2, by norm_num⟩).map
    (edgeBoolMeasurableEquiv d V)

/-- Definitional unfolding of `uniformHypergraphMeasure`. -/
theorem uniformHypergraphMeasure_def (d : ℕ) (V : Type*) [Fintype V] :
    uniformHypergraphMeasure d V =
      (bernoulliHomMeasure {e : Finset V // #e = d} ⟨1 / 2, by norm_num⟩).map
        (edgeBoolMeasurableEquiv d V) := rfl

/-- `uniformHypergraphMeasure d V` is a probability measure. -/
scoped instance instIsProbabilityMeasureUniformHypergraphMeasure (d : ℕ) (V : Type*) [Fintype V] :
    IsProbabilityMeasure (uniformHypergraphMeasure d V) := by
  rw [uniformHypergraphMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (edgeBoolMeasurableEquiv d V).measurable.aemeasurable).mpr inferInstance

/-- Every fixed $d$-uniform hypergraph $G$ on a finite vertex type $V$ has probability
$2^{-\binom{|V|}{d}}$ under `uniformHypergraphMeasure d V`. -/
@[simp]
theorem uniformHypergraphMeasure_real_singleton (d : ℕ) (V : Type*) [Fintype V]
    (G : TauCeti.UniformHypergraph d V) :
    (uniformHypergraphMeasure d V).real {G} = ((2 : ℝ) ^ (Fintype.card V).choose d)⁻¹ := by
  rw [uniformHypergraphMeasure_def,
    map_measureReal_apply (edgeBoolMeasurableEquiv d V).measurable (measurableSet_singleton G)]
  have hpre : edgeBoolMeasurableEquiv d V ⁻¹' ({G} : Set (TauCeti.UniformHypergraph d V)) =
      {(edgeBoolMeasurableEquiv d V).symm G} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, edgeBoolMeasurableEquiv_apply,
      edgeBoolMeasurableEquiv_symm_apply]
    exact (edgeBoolEquiv d V).eq_symm_apply.symm
  rw [hpre, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
  have hterm : ∀ i : {e : Finset V // #e = d},
      (if (edgeBoolMeasurableEquiv d V).symm G i = true then ((1 / 2 : ℝ)) else 1 - (1 / 2 : ℝ)) =
        (2 : ℝ)⁻¹ := fun i ↦ by
    cases (edgeBoolMeasurableEquiv d V).symm G i <;> norm_num
  simp_rw [hterm]
  rw [Finset.prod_const, Finset.card_univ, card_subCardEq, inv_pow]

/-- Real probability of an arbitrary event $A \subseteq \mathrm{UniformHypergraph}\,d\,V$ as
$|A| / 2^{\binom{|V|}{d}}$. -/
theorem uniformHypergraphMeasure_real_apply {d : ℕ} {V : Type*} [Fintype V]
    (A : Set (TauCeti.UniformHypergraph d V)) :
    (uniformHypergraphMeasure d V).real A =
      (Nat.card A : ℝ) / (2 : ℝ) ^ (Fintype.card V).choose d := by
  classical
  have hU : A = ⋃ G ∈ A.toFinset, ({G} : Set (TauCeti.UniformHypergraph d V)) := by
    ext G
    simp
  have hcard : Nat.card A = #A.toFinset := by
    rw [Nat.card_eq_fintype_card, Set.toFinset_card]
  nth_rw 1 [hU]
  rw [measureReal_biUnion_finset (fun G _ G' _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun G _ ↦ measurableSet_singleton G)]
  simp_rw [uniformHypergraphMeasure_real_singleton]
  rw [Finset.sum_const, nsmul_eq_mul, ← hcard, div_eq_mul_inv]

/-- Finite-sum expectation formula for `uniformHypergraphMeasure d V`. -/
theorem integral_uniformHypergraphMeasure {d : ℕ} {V : Type*} [Fintype V]
    (f : TauCeti.UniformHypergraph d V → ℝ) :
    ∫ G, f G ∂(uniformHypergraphMeasure d V) =
      ((2 : ℝ) ^ (Fintype.card V).choose d)⁻¹ * ∑ G : TauCeti.UniformHypergraph d V, f G := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, uniformHypergraphMeasure_real_singleton]
  rw [← Finset.mul_sum]

private noncomputable def spliceHypergraph {d : ℕ} {V : Type*} [Fintype V]
    (S₁ : Finset (Finset V)) (G : TauCeti.UniformHypergraph d V) (τ : S₁ → Bool) :
    TauCeti.UniformHypergraph d V :=
  edgeBoolEquiv d V fun i ↦
    @dite Bool (i.1 ∈ S₁) (Classical.propDecidable _)
      (fun hi ↦ τ ⟨i.1, hi⟩) (fun _ ↦ (edgeBoolEquiv d V).symm G i)

private theorem mem_edges_spliceHypergraph_of_mem {d : ℕ} {V : Type*} [Fintype V]
    {S₁ : Finset (Finset V)} (G : TauCeti.UniformHypergraph d V) (τ : S₁ → Bool)
    {e : Finset V} (hed : #e = d) (he : e ∈ S₁) :
    e ∈ (spliceHypergraph S₁ G τ).edges ↔ τ ⟨e, he⟩ = true := by
  rw [spliceHypergraph, mem_edges_edgeBoolEquiv_of_card_eq hed]
  classical
  simp [he]

private theorem mem_edges_spliceHypergraph_of_notMem {d : ℕ} {V : Type*} [Fintype V]
    {S₁ : Finset (Finset V)} (G : TauCeti.UniformHypergraph d V) (τ : S₁ → Bool)
    {e : Finset V} (hed : #e = d) (he : e ∉ S₁) :
    e ∈ (spliceHypergraph S₁ G τ).edges ↔ e ∈ G.edges := by
  rw [spliceHypergraph, mem_edges_edgeBoolEquiv_of_card_eq hed]
  classical
  simp [he]

/-- **Disjoint-outside cylinder factorization**: if an event $A$ and hyperedge-target family $Q$
depend only on hyperedges in $S_0$, and $S_1$ is a finite set of $d$-subsets disjoint from $S_0$,
then intersecting $A$ with $\{G \mid \forall e \in S_1, (e \in G.\mathrm{edges} \leftrightarrow
Q(G, e))\}$ multiplies the probability of $A$ by $2^{-|S_1|}$. -/
theorem uniformHypergraphMeasure_real_inter_outside_constraints {d : ℕ} {V : Type*} [Fintype V]
    {A : Set (TauCeti.UniformHypergraph d V)} {S₀ S₁ : Finset (Finset V)}
    (hS₀ : ∀ e ∈ S₀, #e = d) (hS₁ : ∀ e ∈ S₁, #e = d) (hdisj : Disjoint S₀ S₁)
    (hA : ∀ G₁ G₂ : TauCeti.UniformHypergraph d V,
      (∀ e ∈ S₀, (e ∈ G₁.edges ↔ e ∈ G₂.edges)) → (G₁ ∈ A ↔ G₂ ∈ A))
    {Q : TauCeti.UniformHypergraph d V → Finset V → Prop}
    (hQ : ∀ G₁ G₂ : TauCeti.UniformHypergraph d V,
      (∀ e ∈ S₀, (e ∈ G₁.edges ↔ e ∈ G₂.edges)) → ∀ e ∈ S₁, (Q G₁ e ↔ Q G₂ e)) :
    (uniformHypergraphMeasure d V).real
      {G | G ∈ A ∧ ∀ e ∈ S₁, (e ∈ G.edges ↔ Q G e)} =
      ((2 : ℝ) ^ #S₁)⁻¹ * (uniformHypergraphMeasure d V).real A := by
  classical
  let B : Set (TauCeti.UniformHypergraph d V) :=
    {G | G ∈ A ∧ ∀ e ∈ S₁, (e ∈ G.edges ↔ Q G e)}
  have hagree : ∀ (G : TauCeti.UniformHypergraph d V) (τ : S₁ → Bool) (e : Finset V),
      e ∈ S₀ → (e ∈ (spliceHypergraph S₁ G τ).edges ↔ e ∈ G.edges) := fun G τ e he₀ ↦
    mem_edges_spliceHypergraph_of_notMem G τ (hS₀ e he₀) (Finset.disjoint_left.mp hdisj he₀)
  let canon : TauCeti.UniformHypergraph d V → TauCeti.UniformHypergraph d V :=
    fun G' ↦ spliceHypergraph S₁ G' (fun e ↦ decide (Q G' e.1))
  have hcanon_mem : ∀ G' ∈ A, canon G' ∈ B := by
    intro G' hG'
    have hag : ∀ e ∈ S₀, (e ∈ (canon G').edges ↔ e ∈ G'.edges) := hagree G' _
    refine ⟨(hA (canon G') G' hag).mpr hG', fun e he₁ ↦ ?_⟩
    rw [mem_edges_spliceHypergraph_of_mem G' _ (hS₁ e he₁) he₁, decide_eq_true_eq]
    exact hQ G' (canon G') (fun f hf ↦ (hag f hf).symm) e he₁
  let Φ : B × (S₁ → Bool) ≃ A :=
    { toFun := fun ⟨⟨G, hG⟩, τ⟩ ↦
        ⟨spliceHypergraph S₁ G τ, (hA (spliceHypergraph S₁ G τ) G (hagree G τ)).mpr hG.1⟩
      invFun := fun ⟨G', hG'⟩ ↦
        (⟨canon G', hcanon_mem G' hG'⟩, fun e ↦ decide (e.1 ∈ G'.edges))
      left_inv := by
        rintro ⟨⟨G, hGA, hGQ⟩, τ⟩
        let G' := spliceHypergraph S₁ G τ
        have hag : ∀ e ∈ S₀, (e ∈ G'.edges ↔ e ∈ G.edges) := hagree G τ
        ext1
        · apply Subtype.ext
          ext e
          by_cases hed : #e = d
          · by_cases he₁ : e ∈ S₁
            · rw [mem_edges_spliceHypergraph_of_mem G' _ hed he₁, decide_eq_true_eq,
                hQ G' G hag e he₁, hGQ e he₁]
            · exact mem_edges_spliceHypergraph_of_notMem G' _ hed he₁
                |>.trans (mem_edges_spliceHypergraph_of_notMem G τ hed he₁)
          · exact ⟨fun h ↦ absurd ((canon G').edge_card e h) hed,
              fun h ↦ absurd (G.edge_card e h) hed⟩
        · ext ⟨e, he₁⟩
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          exact mem_edges_spliceHypergraph_of_mem G τ (hS₁ e he₁) he₁
      right_inv := by
        rintro ⟨G', hG'⟩
        apply Subtype.ext
        ext e
        by_cases hed : #e = d
        · by_cases he₁ : e ∈ S₁
          · rw [mem_edges_spliceHypergraph_of_mem (canon G') _ hed he₁, decide_eq_true_eq]
          · exact mem_edges_spliceHypergraph_of_notMem (canon G') _ hed he₁
              |>.trans (mem_edges_spliceHypergraph_of_notMem G' _ hed he₁)
        · exact ⟨fun h ↦ absurd ((spliceHypergraph S₁ (canon G') _).edge_card e h) hed,
            fun h ↦ absurd (G'.edge_card e h) hed⟩ }
  have hcard : Nat.card A = Nat.card B * 2 ^ #S₁ := by
    rw [← Nat.card_congr Φ, Nat.card_prod, Nat.card_eq_fintype_card (α := S₁ → Bool),
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [uniformHypergraphMeasure_real_apply B, uniformHypergraphMeasure_real_apply A, hcard]
  push_cast
  have hpow : (2 : ℝ) ^ #S₁ ≠ 0 := pow_ne_zero #S₁ two_ne_zero
  field_simp [hpow]

/-- **Cylinder probability formula**: fixing the membership of any finite set $S$ of $d$-element
subsets according to a predicate $P$ has exact probability $2^{-|S|}$ under
`uniformHypergraphMeasure d V`. -/
theorem uniformHypergraphMeasure_real_edge_constraints {d : ℕ} {V : Type*} [Fintype V]
    {S : Finset (Finset V)} (hS : ∀ e ∈ S, #e = d) (P : Finset V → Prop) :
    (uniformHypergraphMeasure d V).real {G | ∀ e ∈ S, (e ∈ G.edges ↔ P e)} =
      ((2 : ℝ) ^ #S)⁻¹ := by
  have h := uniformHypergraphMeasure_real_inter_outside_constraints
    (A := Set.univ) (S₀ := ∅) (S₁ := S) (Q := fun _ e ↦ P e)
    (by simp) hS (Finset.disjoint_empty_left S) (by simp) (by simp)
  simpa using h

/-- Pushing `uniformHypergraphMeasure d U` forward along any vertex bijection `φ : U ≃ V` yields
`uniformHypergraphMeasure d V`. -/
theorem map_mapEquiv_uniformHypergraphMeasure {d : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    (φ : U ≃ V) :
    (uniformHypergraphMeasure d U).map (TauCeti.UniformHypergraph.mapEquiv φ) =
      uniformHypergraphMeasure d V := by
  let E : TauCeti.UniformHypergraph d U ≃ TauCeti.UniformHypergraph d V :=
    { toFun := TauCeti.UniformHypergraph.mapEquiv φ
      invFun := TauCeti.UniformHypergraph.mapEquiv φ.symm
      left_inv := fun G ↦ by simp [TauCeti.UniformHypergraph.mapEquiv_trans]
      right_inv := fun G ↦ by simp [TauCeti.UniformHypergraph.mapEquiv_trans] }
  ext s _
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (measure_ne_top _ _),
    map_measureReal_apply Measurable.of_discrete (DiscreteMeasurableSpace.forall_measurableSet s),
    uniformHypergraphMeasure_real_apply, uniformHypergraphMeasure_real_apply,
    Fintype.card_congr φ]
  congr 2
  let eSet : (E ⁻¹' s) ≃ s :=
    { toFun := fun x ↦ ⟨E x.1, x.2⟩
      invFun := fun y ↦ ⟨E.symm y.1, by simp [E, y.2]⟩
      left_inv := fun x ↦ Subtype.ext (E.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (E.apply_symm_apply y.1) }
  exact_mod_cast Nat.card_congr eSet

/-- Relabelling invariance of event probabilities under `uniformHypergraphMeasure`. -/
theorem uniformHypergraphMeasure_real_mapEquiv_preimage {d : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] (φ : U ≃ V) (A : Set (TauCeti.UniformHypergraph d V)) :
    (uniformHypergraphMeasure d U).real (TauCeti.UniformHypergraph.mapEquiv φ ⁻¹' A) =
      (uniformHypergraphMeasure d V).real A := by
  rw [← map_measureReal_apply Measurable.of_discrete
    (DiscreteMeasurableSpace.forall_measurableSet A), map_mapEquiv_uniformHypergraphMeasure φ]

/-- For any injective $k$-tuple $I : \mathrm{Fin}\,k \hookrightarrow V$ and fixed target
$d$-hypergraph $H$ on `Fin k`, the event $\{G \mid G_I = H\}$ has probability $2^{-\binom{k}{d}}$.
-/
theorem uniformHypergraphMeasure_real_induceTuple_eq {d k : ℕ} {V : Type*} [Fintype V]
    (I : Fin k ↪ V) (H : TauCeti.UniformHypergraph d (Fin k)) :
    (uniformHypergraphMeasure d V).real {G | induceTuple G I = H} =
      ((2 : ℝ) ^ k.choose d)⁻¹ := by
  let S : Finset (Finset V) :=
    ((Finset.univ : Finset (Fin k)).powersetCard d).map (Finset.mapEmbedding I).toEmbedding
  have hS_card : #S = k.choose d := by
    rw [Finset.card_map, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hS_d : ∀ e ∈ S, #e = d := by
    intro e he
    rcases Finset.mem_map.mp he with ⟨K, hK, rfl⟩
    simpa using (Finset.mem_powersetCard.mp hK).2
  let P : Finset V → Prop := fun e ↦ ∃ K ∈ H.edges, K.map I = e
  have hev : {G : TauCeti.UniformHypergraph d V | induceTuple G I = H} =
      {G | ∀ e ∈ S, (e ∈ G.edges ↔ P e)} := by
    ext G
    simp only [Set.mem_ofPred_eq, TauCeti.UniformHypergraph.ext_iff, Finset.ext_iff,
      mem_induceTuple_edges_iff]
    refine ⟨fun h e heS ↦ ?_, fun h K ↦ ?_⟩
    · rcases Finset.mem_map.mp heS with ⟨K, _, rfl⟩
      change K.map I ∈ G.edges ↔ ∃ K' ∈ H.edges, K'.map I = K.map I
      rw [h K]
      exact ⟨fun hKH ↦ ⟨K, hKH, rfl⟩,
        fun ⟨K', hK'H, hEq⟩ ↦ (Finset.mapEmbedding I).injective hEq ▸ hK'H⟩
    · by_cases hKd : #K = d
      · have hKS : K.map I ∈ S :=
          Finset.mem_map.mpr ⟨K, Finset.mem_powersetCard_univ.mpr hKd, rfl⟩
        rw [h (K.map I) hKS]
        exact ⟨fun ⟨K', hK'H, hEq⟩ ↦ (Finset.mapEmbedding I).injective hEq ▸ hK'H,
          fun hKH ↦ ⟨K, hKH, rfl⟩⟩
      · refine ⟨fun hG ↦ ?_, fun hH ↦ absurd (H.edge_card K hH) hKd⟩
        have hc := G.edge_card (K.map I) hG
        rw [Finset.card_map] at hc
        exact absurd hc hKd
  rw [hev, uniformHypergraphMeasure_real_edge_constraints hS_d P, hS_card]

/-- Restricting a uniform random $d$-hypergraph on $V$ along any injective $k$-tuple
$I : \mathrm{Fin}\,k \hookrightarrow V$ yields the uniform random $d$-hypergraph measure on
`Fin k`. -/
theorem map_induceTuple_uniformHypergraphMeasure {d k : ℕ} {V : Type*} [Fintype V]
    (I : Fin k ↪ V) :
    (uniformHypergraphMeasure d V).map (fun G ↦ induceTuple G I) =
      uniformHypergraphMeasure d (Fin k) := by
  classical
  ext s _
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (measure_ne_top _ _)]
  congr 1
  have hU : s = ⋃ H ∈ s.toFinset, ({H} : Set (TauCeti.UniformHypergraph d (Fin k))) := by
    ext H
    simp
  rw [hU, measureReal_biUnion_finset (fun H _ H' _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun H _ ↦ measurableSet_singleton H),
    measureReal_biUnion_finset (fun H _ H' _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun H _ ↦ measurableSet_singleton H)]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton H),
    uniformHypergraphMeasure_real_singleton, Fintype.card_fin]
  exact uniformHypergraphMeasure_real_induceTuple_eq I H

/-- Joint product law on pairs $(\Gamma_1, \Gamma_2)$ of independent uniform random $d$-hypergraphs
on `Fin N₁` and `Fin N₂`. -/
noncomputable def pairMeasure (d N₁ N₂ : ℕ) :
    Measure (TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin N₂)) :=
  (uniformHypergraphMeasure d (Fin N₁)).prod (uniformHypergraphMeasure d (Fin N₂))

/-- Definitional unfolding of `pairMeasure`. -/
theorem pairMeasure_def (d N₁ N₂ : ℕ) :
    pairMeasure d N₁ N₂ =
      (uniformHypergraphMeasure d (Fin N₁)).prod (uniformHypergraphMeasure d (Fin N₂)) := rfl

/-- `pairMeasure d N₁ N₂` is a probability measure. -/
scoped instance instIsProbabilityMeasurePairMeasure (d N₁ N₂ : ℕ) :
    IsProbabilityMeasure (pairMeasure d N₁ N₂) := by
  rw [pairMeasure_def]
  infer_instance

/-- Fubini disintegration of `(pairMeasure d N₁ N₂).real E` by conditioning on the second
hypergraph $G_2$. -/
theorem pairMeasure_real_eq_integral_snd {d N₁ N₂ : ℕ}
    (E : Set (TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin N₂))) :
    (pairMeasure d N₁ N₂).real E =
      ∫ G₂, (uniformHypergraphMeasure d (Fin N₁)).real {G₁ | (G₁, G₂) ∈ E}
        ∂(uniformHypergraphMeasure d (Fin N₂)) := by
  rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet E), pairMeasure_def,
    integral_prod_symm _ Integrable.of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun G₂ ↦ ?_)
  dsimp only
  have hind : (fun G₁ ↦ E.indicator
        (1 : TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin N₂) → ℝ)
        (G₁, G₂)) =
      {G₁ | (G₁, G₂) ∈ E}.indicator (1 : TauCeti.UniformHypergraph d (Fin N₁) → ℝ) := by
    ext G₁
    by_cases h : (G₁, G₂) ∈ E <;> simp [h]
  rw [hind, integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _)]

/-- Fubini disintegration of `(pairMeasure d N₁ N₂).real E` by conditioning on the first
hypergraph $G_1$. -/
theorem pairMeasure_real_eq_integral_fst {d N₁ N₂ : ℕ}
    (E : Set (TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin N₂))) :
    (pairMeasure d N₁ N₂).real E =
      ∫ G₁, (uniformHypergraphMeasure d (Fin N₂)).real {G₂ | (G₁, G₂) ∈ E}
        ∂(uniformHypergraphMeasure d (Fin N₁)) := by
  rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet E), pairMeasure_def,
    integral_prod _ Integrable.of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun G₁ ↦ ?_)
  dsimp only
  have hind : (fun G₂ ↦ E.indicator
        (1 : TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin N₂) → ℝ)
        (G₁, G₂)) =
      {G₂ | (G₁, G₂) ∈ E}.indicator (1 : TauCeti.UniformHypergraph d (Fin N₂) → ℝ) := by
    ext G₂
    by_cases h : (G₁, G₂) ∈ E <;> simp [h]
  rw [hind, integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _)]

/-- Finite double-sum expectation formula for `pairMeasure d N₁ N₂`. -/
theorem integral_pairMeasure {d N₁ N₂ : ℕ}
    (f : TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin N₂) → ℝ) :
    ∫ p, f p ∂(pairMeasure d N₁ N₂) =
      ((2 : ℝ) ^ N₁.choose d)⁻¹ * ((2 : ℝ) ^ N₂.choose d)⁻¹ *
        ∑ G₁ : TauCeti.UniformHypergraph d (Fin N₁),
          ∑ G₂ : TauCeti.UniformHypergraph d (Fin N₂), f (G₁, G₂) := by
  rw [pairMeasure_def, integral_prod _ Integrable.of_finite, integral_uniformHypergraphMeasure]
  simp_rw [integral_uniformHypergraphMeasure, Fintype.card_fin]
  rw [← Finset.mul_sum, mul_assoc]

/-- Under `pairMeasure d N₁ N₂`, any fixed pair of injective $\ell$-tuples $(I, J)$ induces equal
subhypergraphs $G_{1, I} = G_{2, J}$ with exact probability $2^{-\binom{\ell}{d}}$. -/
theorem pairMeasure_real_induceTuple_eq {d N₁ N₂ ℓ : ℕ}
    (I : Fin ℓ ↪ Fin N₁) (J : Fin ℓ ↪ Fin N₂) :
    (pairMeasure d N₁ N₂).real {p | induceTuple p.1 I = induceTuple p.2 J} =
      ((2 : ℝ) ^ ℓ.choose d)⁻¹ := by
  rw [pairMeasure_real_eq_integral_snd]
  simp_rw [Set.mem_ofPred_eq, uniformHypergraphMeasure_real_induceTuple_eq I]
  simp

/-- Two independent random $d$-hypergraphs $\Gamma_1, \Gamma_2$ with uniform marginal laws have
joint law `pairMeasure d N₁ N₂`. -/
theorem hasLaw_pair_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d N₁ N₂ : ℕ}
    {Γ₁ : Ω → TauCeti.UniformHypergraph d (Fin N₁)}
    {Γ₂ : Ω → TauCeti.UniformHypergraph d (Fin N₂)}
    (hΓ₁ : HasLaw Γ₁ (uniformHypergraphMeasure d (Fin N₁)) P)
    (hΓ₂ : HasLaw Γ₂ (uniformHypergraphMeasure d (Fin N₂)) P)
    (hind : IndepFun Γ₁ Γ₂ P) :
    HasLaw (fun ω ↦ (Γ₁ ω, Γ₂ ω)) (pairMeasure d N₁ N₂) P := by
  let _ : IsProbabilityMeasure P := hΓ₁.isProbabilityMeasure
  rw [pairMeasure_def]
  exact hind.hasLaw_prod hΓ₁ hΓ₂

/-- Event probability transfer from independent uniform random $d$-hypergraphs $(\Gamma_1,
\Gamma_2)$ on an arbitrary probability space to `pairMeasure d N₁ N₂`. -/
theorem measureReal_pair_eq_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d N₁ N₂ : ℕ}
    {Γ₁ : Ω → TauCeti.UniformHypergraph d (Fin N₁)}
    {Γ₂ : Ω → TauCeti.UniformHypergraph d (Fin N₂)}
    (hΓ₁ : HasLaw Γ₁ (uniformHypergraphMeasure d (Fin N₁)) P)
    (hΓ₂ : HasLaw Γ₂ (uniformHypergraphMeasure d (Fin N₂)) P)
    (hind : IndepFun Γ₁ Γ₂ P)
    (E : Set (TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin N₂))) :
    P.real {ω | (Γ₁ ω, Γ₂ ω) ∈ E} = (pairMeasure d N₁ N₂).real E :=
  (hasLaw_pair_of_indepFun hΓ₁ hΓ₂ hind).measureReal_eq
    (DiscreteMeasurableSpace.forall_measurableSet E)

/-- Counting random variable $W = |\{(I, J) \in \mathcal{A}_{N_1, \ell} \times
\mathcal{A}_{N_2, \ell} \mid \Gamma_{1, I} = \Gamma_{2, J}\}|$ of matching $\ell$-tuple pairs. -/
noncomputable def commonTupleCount (d N₁ N₂ ℓ : ℕ)
    (p : TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin N₂)) : ℕ :=
  #(Finset.univ.filter fun IJ : (Fin ℓ ↪ Fin N₁) × (Fin ℓ ↪ Fin N₂) ↦
    induceTuple p.1 IJ.1 = induceTuple p.2 IJ.2)

/-- Definitional unfolding of `commonTupleCount`. -/
theorem commonTupleCount_def (d N₁ N₂ ℓ : ℕ)
    (p : TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin N₂)) :
    commonTupleCount d N₁ N₂ ℓ p =
      #(Finset.univ.filter fun IJ : (Fin ℓ ↪ Fin N₁) × (Fin ℓ ↪ Fin N₂) ↦
        induceTuple p.1 IJ.1 = induceTuple p.2 IJ.2) := rfl

/-- Indicator-sum expansion of `(commonTupleCount d N₁ N₂ ℓ p : ℝ)` over injective $\ell$-tuples
$I$ and $J$. -/
theorem commonTupleCount_eq_sum_ite (d N₁ N₂ ℓ : ℕ)
    (p : TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin N₂)) :
    (commonTupleCount d N₁ N₂ ℓ p : ℝ) =
      ∑ I : Fin ℓ ↪ Fin N₁, ∑ J : Fin ℓ ↪ Fin N₂,
        if induceTuple p.1 I = induceTuple p.2 J then (1 : ℝ) else 0 := by
  rw [commonTupleCount_def, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
    ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
  split_ifs <;> simp

/-- Indicator-sum expansion of `(commonTupleCount d N₁ N₂ ℓ p : ℝ) ^ 2` over pairs of injective
$\ell$-tuples $(B, D) \in \mathcal{A}_{N_1, \ell}^2$ and $(A, C) \in \mathcal{A}_{N_2, \ell}^2$. -/
theorem commonTupleCount_sq_eq_sum_ite (d N₁ N₂ ℓ : ℕ)
    (p : TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin N₂)) :
    (commonTupleCount d N₁ N₂ ℓ p : ℝ) ^ 2 =
      ∑ B : Fin ℓ ↪ Fin N₁, ∑ D : Fin ℓ ↪ Fin N₁,
        ∑ A : Fin ℓ ↪ Fin N₂, ∑ C : Fin ℓ ↪ Fin N₂,
          if induceTuple p.1 B = induceTuple p.2 A ∧ induceTuple p.1 D = induceTuple p.2 C
          then (1 : ℝ) else 0 := by
  rw [sq, commonTupleCount_eq_sum_ite, Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun B _ ↦ Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun D _ ↦
    Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun C _ ↦ ?_
  by_cases h1 : induceTuple p.1 B = induceTuple p.2 A <;>
    by_cases h2 : induceTuple p.1 D = induceTuple p.2 C <;> simp [h1, h2]

/-- When $N_2 < \ell$, there are no injective $\ell$-tuples in `Fin N₂`, so `commonTupleCount`
vanishes identically. -/
theorem commonTupleCount_eq_zero_of_lt_right {d N₁ N₂ ℓ : ℕ} (hℓ : N₂ < ℓ)
    (p : TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin N₂)) :
    commonTupleCount d N₁ N₂ ℓ p = 0 := by
  rw [commonTupleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨_, J⟩ _
  have hle := Fintype.card_le_of_embedding J
  simp only [Fintype.card_fin] at hle
  omega

/-- When $N_1 < \ell$, there are no injective $\ell$-tuples in `Fin N₁`, so `commonTupleCount`
vanishes identically. -/
theorem commonTupleCount_eq_zero_of_lt_left {d N₁ N₂ ℓ : ℕ} (hℓ : N₁ < ℓ)
    (p : TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin N₂)) :
    commonTupleCount d N₁ N₂ ℓ p = 0 := by
  rw [commonTupleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨I, _⟩ _
  have hle := Fintype.card_le_of_embedding I
  simp only [Fintype.card_fin] at hle
  omega

/-- `0 < commonTupleCount d N₁ N₂ ℓ p` iff $p.1$ and $p.2$ share a common induced subhypergraph of
size $\ell$. -/
@[simp]
theorem commonTupleCount_pos_iff {d N₁ N₂ ℓ : ℕ}
    {p : TauCeti.UniformHypergraph d (Fin N₁) × TauCeti.UniformHypergraph d (Fin N₂)} :
    0 < commonTupleCount d N₁ N₂ ℓ p ↔ HasCommonInducedSubgraph p.1 p.2 ℓ := by
  rw [commonTupleCount_def, Finset.card_pos, Finset.filter_nonempty_iff]
  simp [Prod.exists, HasCommonInducedSubgraph]

/-- `commonTupleCount` belongs to $L^q(\mathrm{pairMeasure}\,d\,N_1\,N_2)$ for every $q \in
[0, \infty]$. -/
theorem memLp_commonTupleCount (d N₁ N₂ ℓ : ℕ) (q : ℝ≥0∞) :
    MemLp (fun p ↦ (commonTupleCount d N₁ N₂ ℓ p : ℝ)) q (pairMeasure d N₁ N₂) := by
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
    (Fintype.card ((Fin ℓ ↪ Fin N₁) × (Fin ℓ ↪ Fin N₂)) : ℝ)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_natCast]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-! ### 5. Asymptotic scale parameters -/

/-- Geometric mean vertex count $N = \sqrt{N_1 N_2}$. -/
noncomputable def geomMeanSize (N₁ N₂ : ℕ) : ℝ := Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ))

/-- Definitional unfolding of `geomMeanSize`. -/
theorem geomMeanSize_def (N₁ N₂ : ℕ) :
    geomMeanSize N₁ N₂ = Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) := rfl

/-- `geomMeanSize N₁ N₂` is strictly positive whenever $N_1 \ge 1$ and $N_2 \ge 1$. -/
theorem geomMeanSize_pos {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    0 < geomMeanSize N₁ N₂ :=
  Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hN₁) (Nat.cast_pos.mpr hN₂))

/-- When $N_2 \ge 1$, the geometric mean size satisfies $\sqrt{N_1} \le \sqrt{N_1 N_2}$. -/
theorem geomMeanSize_ge_sqrt_left (N₁ : ℕ) {N₂ : ℕ} (hN₂ : 1 ≤ N₂) :
    Real.sqrt (N₁ : ℝ) ≤ geomMeanSize N₁ N₂ := by
  rw [geomMeanSize_def]
  exact Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg N₁) (by exact_mod_cast hN₂))

/-- When $N_2 \le N_1$, the geometric mean size satisfies $\sqrt{N_1 N_2} \le N_1$. -/
theorem geomMeanSize_le_left {N₁ N₂ : ℕ} (h : N₂ ≤ N₁) :
    geomMeanSize N₁ N₂ ≤ (N₁ : ℝ) := by
  calc geomMeanSize N₁ N₂
      = Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) := rfl
    _ ≤ Real.sqrt ((N₁ : ℝ) * (N₁ : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Nat.cast_nonneg N₁))
    _ = (N₁ : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg N₁)

/-- As $N_1 \to \infty$, $\log(\sqrt{N_1 N_2(N_1)}) \to +\infty$ for every positive sequence
$N_2(N_1) \ge 1$. -/
theorem tendsto_log_geomMeanSize_atTop {N₂ : ℕ → ℕ} (hN₂ : ∀ N₁, 1 ≤ N₁ → 0 < N₂ N₁) :
    Filter.Tendsto (fun N₁ ↦ Real.log (geomMeanSize N₁ (N₂ N₁))) Filter.atTop Filter.atTop := by
  have hlow : Filter.Tendsto (fun N₁ : ℕ ↦ Real.log (N₁ : ℝ) / 2) Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlow
  filter_upwards [Filter.eventually_ge_atTop 1] with N₁ hN₁
  rw [← Real.log_sqrt (Nat.cast_nonneg N₁)]
  exact Real.log_le_log (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN₁))
    (geomMeanSize_ge_sqrt_left N₁ (hN₂ N₁ hN₁))

/-- Scaling constant $a = \frac{2}{\log 2} d!$. -/
noncomputable def scaleConst (d : ℕ) : ℝ := 2 / Real.log 2 * (d.factorial : ℝ)

/-- Definitional unfolding of `scaleConst`. -/
theorem scaleConst_def (d : ℕ) : scaleConst d = 2 / Real.log 2 * (d.factorial : ℝ) := rfl

/-- The scaling constant $a = \frac{2}{\log 2} d!$ is strictly positive for every
$d \in \mathbb{N}$. -/
theorem scaleConst_pos (d : ℕ) : 0 < scaleConst d := by
  rw [scaleConst_def]
  exact mul_pos (div_pos two_pos (Real.log_pos one_lt_two)) (Nat.cast_pos.mpr d.factorial_pos)

/-- Concentration center $x_{N_1} = (d! \log_2(N_1 N_2))^{1/(d - 1)} + d / 2$. -/
noncomputable def targetX (d N₁ N₂ : ℕ) : ℝ :=
  ((d.factorial : ℝ) * Real.logb 2 ((N₁ : ℝ) * (N₂ : ℝ))) ^ (1 / ((d : ℝ) - 1)) + (d : ℝ) / 2

/-- Definitional unfolding of `targetX`. -/
theorem targetX_def (d N₁ N₂ : ℕ) :
    targetX d N₁ N₂ =
      ((d.factorial : ℝ) * Real.logb 2 ((N₁ : ℝ) * (N₂ : ℝ))) ^ (1 / ((d : ℝ) - 1)) +
        (d : ℝ) / 2 := rfl

/-- Asymmetric-regime concentration center $y_{N_1} = (d! \log_2 N_1)^{1/(d - 1)} + d / 2$. -/
noncomputable def targetY (d N₁ : ℕ) : ℝ :=
  ((d.factorial : ℝ) * Real.logb 2 (N₁ : ℝ)) ^ (1 / ((d : ℝ) - 1)) + (d : ℝ) / 2

/-- Definitional unfolding of `targetY`. -/
theorem targetY_def (d N₁ : ℕ) :
    targetY d N₁ =
      ((d.factorial : ℝ) * Real.logb 2 (N₁ : ℝ)) ^ (1 / ((d : ℝ) - 1)) + (d : ℝ) / 2 := rfl

/-- Algebraic identity $a \log(\sqrt{N_1 N_2}) = d! \log_2(N_1 N_2)$ for positive vertex counts
$N_1, N_2 \ge 1$. -/
theorem scaleConst_mul_log_geomMeanSize (d : ℕ) {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    scaleConst d * Real.log (geomMeanSize N₁ N₂) =
      (d.factorial : ℝ) * Real.logb 2 ((N₁ : ℝ) * (N₂ : ℝ)) := by
  have hpos : 0 < (N₁ : ℝ) * (N₂ : ℝ) := mul_pos (Nat.cast_pos.mpr hN₁) (Nat.cast_pos.mpr hN₂)
  rw [scaleConst_def, geomMeanSize_def, Real.log_sqrt hpos.le, ← Real.log_div_log]
  ring

/-- Rewriting $(a \log N)^{1/(d - 1)} + d / 2$ as $x_{N_1} = \mathrm{targetX}\,d\,N_1\,N_2$ for
$N_1, N_2 \ge 1$. -/
theorem rpow_scaleConst_mul_log_add_eq_targetX (d : ℕ) {N₁ N₂ : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    (scaleConst d * Real.log (geomMeanSize N₁ N₂)) ^ (1 / ((d : ℝ) - 1)) + (d : ℝ) / 2 =
      targetX d N₁ N₂ := by
  rw [scaleConst_mul_log_geomMeanSize d hN₁ hN₂, targetX_def]

end Papers.arxiv_2405_04670
