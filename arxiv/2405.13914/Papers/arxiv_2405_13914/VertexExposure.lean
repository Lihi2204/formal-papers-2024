module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifei Yan, "The chromatic number of very
   dense random graphs", arXiv:2405.13914 (v1), https://arxiv.org/abs/2405.13914v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13914.Asymptotics
public import PaperLib.Probability.Martingale.Concentration

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Vertex-Exposure Filtration and Martingale on Binomial Random Graphs

This module constructs the edge-region splice algebra, vertex-exposure filtration, conditional
fiber-splice expectation, vertex-exposure martingale `X_i = 𝔼[s(G) | G_i]`, and uniform
step-Lipschitz difference bound for the binomial random graph `G(Fin n, q)`
(`arXiv:2405.13914v1`, Section 6):

1. **Edge-region splicing and product-measure laws on `G(V, q)`**:
   edge-region splicing `spliceGraphEdges`, product-measure invariance `map_spliceGraphEdges_prod`,
   and double-expectation collapse `integral_spliceGraphEdges_binomialRandom`.
2. **Prefix graphs, vertex-exposure filtration, and vertex-exposure martingale**:
   prefix edge sets `prefixEdgeSet`, induced prefix subgraphs `prefixGraph`, prefix graph splicing
   `splicePrefix`, the vertex-exposure filtration `vertexExposureFiltration`, almost-sure
   identification of prefix fiber integrals with `MeasureTheory.condExp`, the martingale
   `vertexExposureMartingale` (`X_i`) with exact boundary values `X_0 = 𝔼[s(G)]` and `X_n = s(G)`,
   and the deterministic uniform step bound `|X_i(G) - X_{i - 1}(G)| ≤ 1`.

## Main declarations

- `Papers.«arxiv-2405.13914».spliceGraphEdges`,
  `Papers.«arxiv-2405.13914».map_spliceGraphEdges_prod`,
  `Papers.«arxiv-2405.13914».integral_spliceGraphEdges_binomialRandom`
- `Papers.«arxiv-2405.13914».prefixEdgeSet`, `Papers.«arxiv-2405.13914».prefixGraph`,
  `Papers.«arxiv-2405.13914».splicePrefix`
- `Papers.«arxiv-2405.13914».vertexExposureMeasurableSpace`,
  `Papers.«arxiv-2405.13914».vertexExposureFiltration`,
  `Papers.«arxiv-2405.13914».condExp_vertexExposureFiltration_ae_eq`
- `Papers.«arxiv-2405.13914».vertexExposureMartingale`,
  `Papers.«arxiv-2405.13914».martingale_vertexExposureMartingale`,
  `Papers.«arxiv-2405.13914».abs_vertexExposureMartingale_succ_sub_le_one`,
  `Papers.«arxiv-2405.13914».abs_vertexExposureMartingale_sub_le_one`

## Source correspondence

- Section 6 (`\label{section5}`, `\label{Xi}`): `prefixGraph`, `splicePrefix`,
  `vertexExposureFiltration`, `vertexExposureMartingale`, `martingale_vertexExposureMartingale`.
- Section 6 (`\label{diff1}`, `\label{uniformbound}`): `abs_vertexExposureMartingale_sub_le_one`,
  `abs_vertexExposureMartingale_succ_sub_le_one`.
-/

public section

namespace Papers.arxiv_2405_13914

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Edge-region splicing and product-measure laws on `G(V, q)` -/

private lemma measurable_of_finite_dom {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

private def restrictGraphEdges {V : Type*} (R : Set (Sym2 V)) (G : SimpleGraph V) :
    SimpleGraph V :=
  fromEdgeSet (G.edgeSet ∩ R)

@[simp]
private lemma restrictGraphEdges_adj {V : Type*} (R : Set (Sym2 V)) (G : SimpleGraph V) (u v : V) :
    (restrictGraphEdges R G).Adj u v ↔ G.Adj u v ∧ s(u, v) ∈ R := by
  simp only [restrictGraphEdges, fromEdgeSet_adj, Set.mem_inter_iff, mem_edgeSet]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.ne_of_adj h.1⟩⟩

/-- Splices two simple graphs `G` and `H` along `R : Set (Sym2 V)`, taking edges inside `R` from
`G` and edges outside `R` from `H`. -/
def spliceGraphEdges {V : Type*} (R : Set (Sym2 V)) (G H : SimpleGraph V) : SimpleGraph V :=
  fromEdgeSet ((G.edgeSet ∩ R) ∪ (H.edgeSet ∩ Rᶜ))

/-- Unfolding lemma for `spliceGraphEdges`. -/
theorem spliceGraphEdges_def {V : Type*} (R : Set (Sym2 V)) (G H : SimpleGraph V) :
    spliceGraphEdges R G H = fromEdgeSet ((G.edgeSet ∩ R) ∪ (H.edgeSet ∩ Rᶜ)) := by rfl

/-- Propositional adjacency characterization for `spliceGraphEdges`. -/
theorem spliceGraphEdges_adj_iff {V : Type*} (R : Set (Sym2 V)) (G H : SimpleGraph V) (u v : V) :
    (spliceGraphEdges R G H).Adj u v ↔
      (s(u, v) ∈ R ∧ G.Adj u v) ∨ (s(u, v) ∉ R ∧ H.Adj u v) := by
  rw [spliceGraphEdges, fromEdgeSet_adj, Set.mem_union, Set.mem_inter_iff, Set.mem_inter_iff,
    mem_edgeSet, mem_edgeSet, Set.mem_compl_iff]
  exact ⟨fun h ↦ h.1.elim (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inr ⟨h2.2, h2.1⟩),
    fun h ↦ h.elim (fun ⟨hR, hadj⟩ ↦ ⟨Or.inl ⟨hadj, hR⟩, G.ne_of_adj hadj⟩)
      (fun ⟨hnR, hadj⟩ ↦ ⟨Or.inr ⟨hadj, hnR⟩, H.ne_of_adj hadj⟩)⟩

/-- Adjacency characterization for `spliceGraphEdges` with decidable region membership. -/
@[simp, grind =]
theorem spliceGraphEdges_adj {V : Type*} (R : Set (Sym2 V)) [DecidablePred (· ∈ R)]
    (G H : SimpleGraph V) (u v : V) :
    (spliceGraphEdges R G H).Adj u v ↔ if s(u, v) ∈ R then G.Adj u v else H.Adj u v := by
  rw [spliceGraphEdges_adj_iff]
  by_cases hR : s(u, v) ∈ R <;> simp [hR]

private lemma spliceGraphEdges_eq_sup {V : Type*} (R : Set (Sym2 V)) (G H : SimpleGraph V) :
    spliceGraphEdges R G H = restrictGraphEdges R G ⊔ restrictGraphEdges Rᶜ H := by
  ext u v
  rw [spliceGraphEdges_adj_iff, sup_adj, restrictGraphEdges_adj, restrictGraphEdges_adj,
    Set.mem_compl_iff]
  tauto

/-- Splicing a graph `G` with itself along any edge region returns `G`. -/
@[simp, grind =]
theorem spliceGraphEdges_self {V : Type*} (R : Set (Sym2 V)) (G : SimpleGraph V) :
    spliceGraphEdges R G G = G := by
  ext u v
  rw [spliceGraphEdges_adj_iff]
  by_cases hR : s(u, v) ∈ R <;> simp [hR]

private lemma map_restrictGraphEdges_prod_eq {V : Type*} [Finite V]
    (R : Set (Sym2 V)) (q : unitInterval) :
    (G(V, q)).map (fun G : SimpleGraph V ↦ (restrictGraphEdges R G, restrictGraphEdges Rᶜ G)) =
      ((G(V, q)).map (restrictGraphEdges R)).prod ((G(V, q)).map (restrictGraphEdges Rᶜ)) := by
  have hind := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_inter_const R).aemeasurable (measurable_inter_const Rᶜ).aemeasurable).mp
    (indepFun_inter_setBernoulli (Sym2.diagSetᶜ : Set (Sym2 V)) q disjoint_compl_right)
  have hcomp : ∀ S : Set (Sym2 V),
      restrictGraphEdges S ∘ (fromEdgeSet : Set (Sym2 V) → SimpleGraph V) =
        fromEdgeSet ∘ (· ∩ S) := fun S ↦ by
    ext A u v
    simp only [Function.comp_apply, restrictGraphEdges_adj, fromEdgeSet_adj, Set.mem_inter_iff]
    tauto
  have hmR : Measurable (restrictGraphEdges R : SimpleGraph V → SimpleGraph V) :=
    measurable_of_fintype_simpleGraph _
  have hmRc : Measurable (restrictGraphEdges Rᶜ : SimpleGraph V → SimpleGraph V) :=
    measurable_of_fintype_simpleGraph _
  rw [binomialRandom_eq_map,
    Measure.map_map (hmR.prodMk hmRc) measurable_fromEdgeSet,
    Measure.map_map hmR measurable_fromEdgeSet,
    Measure.map_map hmRc measurable_fromEdgeSet,
    hcomp R, hcomp Rᶜ,
    ← Measure.map_map measurable_fromEdgeSet (measurable_inter_const R),
    ← Measure.map_map measurable_fromEdgeSet (measurable_inter_const Rᶜ),
    Measure.map_prod_map _ _ measurable_fromEdgeSet measurable_fromEdgeSet,
    ← hind,
    Measure.map_map (measurable_fromEdgeSet.prodMap measurable_fromEdgeSet)
      ((measurable_inter_const R).prodMk (measurable_inter_const Rᶜ))]
  congr 1
  ext A u v <;> simp only [Function.comp_apply, Prod.map_apply, restrictGraphEdges_adj,
    fromEdgeSet_adj, Set.mem_inter_iff, Set.mem_compl_iff] <;> tauto

private lemma map_restrictGraphEdges_spliceGraphEdges_prod {V : Type*} [Finite V]
    (R : Set (Sym2 V)) (q : unitInterval) :
    ((G(V, q)).prod (G(V, q))).map
        (fun p : SimpleGraph V × SimpleGraph V ↦
          (restrictGraphEdges R p.1, spliceGraphEdges R p.1 p.2)) =
      (G(V, q)).map (fun G : SimpleGraph V ↦ (restrictGraphEdges R G, G)) := by
  let combine : SimpleGraph V × SimpleGraph V → SimpleGraph V × SimpleGraph V :=
    fun p ↦ (p.1, p.1 ⊔ p.2)
  have hm_comb : Measurable combine := measurable_of_finite_dom _
  have h1 : (fun p : SimpleGraph V × SimpleGraph V ↦
      (restrictGraphEdges R p.1, spliceGraphEdges R p.1 p.2)) =
      combine ∘ Prod.map (restrictGraphEdges R) (restrictGraphEdges Rᶜ) := by
    ext p <;> simp [combine, spliceGraphEdges_eq_sup]
  have h2 : (fun G : SimpleGraph V ↦ (restrictGraphEdges R G, G)) =
      combine ∘ (fun G ↦ (restrictGraphEdges R G, restrictGraphEdges Rᶜ G)) := by
    ext G
    · rfl
    · simp [combine, ← spliceGraphEdges_eq_sup, spliceGraphEdges_self]
  have hmR : Measurable (restrictGraphEdges R) := measurable_of_fintype_simpleGraph _
  have hmRc : Measurable (restrictGraphEdges Rᶜ) := measurable_of_fintype_simpleGraph _
  rw [h1, h2, ← Measure.map_map hm_comb (hmR.prodMap hmRc),
    ← Measure.map_prod_map (G(V, q)) (G(V, q)) hmR hmRc,
    ← map_restrictGraphEdges_prod_eq R q,
    Measure.map_map hm_comb (hmR.prodMk hmRc)]

/-- Splicing two independent `G(V, q)` random graphs along any edge region `R` yields `G(V, q)`. -/
theorem map_spliceGraphEdges_prod {V : Type*} [Finite V]
    (R : Set (Sym2 V)) (q : unitInterval) :
    ((G(V, q)).prod (G(V, q))).map
        (fun p : SimpleGraph V × SimpleGraph V ↦ spliceGraphEdges R p.1 p.2) =
      G(V, q) := by
  have h := congrArg (Measure.map Prod.snd) (map_restrictGraphEdges_spliceGraphEdges_prod R q)
  have hm1 : Measurable (fun p : SimpleGraph V × SimpleGraph V ↦
      (restrictGraphEdges R p.1, spliceGraphEdges R p.1 p.2)) := measurable_of_finite_dom _
  have hm2 : Measurable (fun G : SimpleGraph V ↦ (restrictGraphEdges R G, G)) :=
    measurable_of_finite_dom _
  rw [Measure.map_map measurable_snd hm1, Measure.map_map measurable_snd hm2] at h
  simpa [Function.comp_def] using h

/-- Double expectation of an observable applied to `spliceGraphEdges R G H` equals its single
expectation under `G(V, q)`. -/
theorem integral_spliceGraphEdges_binomialRandom {V : Type*} [Finite V]
    (R : Set (Sym2 V)) (q : unitInterval) (f : SimpleGraph V → ℝ) :
    ∫ G, (∫ H, f (spliceGraphEdges R G H) ∂G(V, q)) ∂G(V, q) = ∫ G, f G ∂G(V, q) := by
  have hm_sp : Measurable (fun p : SimpleGraph V × SimpleGraph V ↦
      spliceGraphEdges R p.1 p.2) := measurable_of_finite_dom _
  rw [← integral_prod (fun p : SimpleGraph V × SimpleGraph V ↦ f (spliceGraphEdges R p.1 p.2))
      Integrable.of_finite,
    ← integral_map hm_sp.aemeasurable (measurable_of_fintype_simpleGraph f).aestronglyMeasurable,
    map_spliceGraphEdges_prod]

/-! ### 2. Prefix graphs, vertex-exposure filtration, and vertex-exposure martingale -/

/-- The set of unordered vertex pairs inside the first `i` vertices `{u : Fin n | (u : ℕ) < i}`. -/
def prefixEdgeSet (n i : ℕ) : Set (Sym2 (Fin n)) :=
  {e : Sym2 (Fin n) | ∀ u ∈ e, (u : ℕ) < i}

/-- Unfolding lemma for `prefixEdgeSet`. -/
theorem prefixEdgeSet_def (n i : ℕ) :
    prefixEdgeSet n i = {e : Sym2 (Fin n) | ∀ u ∈ e, (u : ℕ) < i} := by rfl

/-- Membership of `s(u, v)` in `prefixEdgeSet n i`. -/
@[simp, grind =]
theorem mem_prefixEdgeSet_mk {n i : ℕ} {u v : Fin n} :
    s(u, v) ∈ prefixEdgeSet n i ↔ (u : ℕ) < i ∧ (v : ℕ) < i := by
  simp only [prefixEdgeSet, Set.mem_ofPred_eq, Sym2.mem_iff]
  exact ⟨fun h ↦ ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩,
    fun ⟨hu, hv⟩ w hw ↦ hw.elim (· ▸ hu) (· ▸ hv)⟩

/-- At step `0`, `prefixEdgeSet n 0` is empty. -/
@[simp, grind =]
theorem prefixEdgeSet_zero (n : ℕ) : prefixEdgeSet n 0 = ∅ := by
  ext e; induction e using Sym2.ind with | _ u v => simp

/-- For `n ≤ i`, `prefixEdgeSet n i` covers all of `Sym2 (Fin n)`. -/
theorem prefixEdgeSet_of_ge {n i : ℕ} (hi : n ≤ i) : prefixEdgeSet n i = Set.univ := by
  ext e; induction e using Sym2.ind with | _ u v =>
  simp [lt_of_lt_of_le u.isLt hi, lt_of_lt_of_le v.isLt hi]

/-- Monotonicity of `prefixEdgeSet n` with respect to the step index `i`. -/
theorem prefixEdgeSet_mono {n i j : ℕ} (hij : i ≤ j) :
    prefixEdgeSet n i ⊆ prefixEdgeSet n j :=
  fun _ he u hu ↦ lt_of_lt_of_le (he u hu) hij

/-- The induced prefix subgraph `G_i` of `G : SimpleGraph (Fin n)` on `{v : Fin n // (v : ℕ) < i}`.
-/
def prefixGraph {n : ℕ} (i : ℕ) (G : SimpleGraph (Fin n)) :
    SimpleGraph {v : Fin n // (v : ℕ) < i} :=
  G.induce {v : Fin n | (v : ℕ) < i}

/-- Unfolding lemma for `prefixGraph`. -/
theorem prefixGraph_def {n : ℕ} (i : ℕ) (G : SimpleGraph (Fin n)) :
    prefixGraph i G = G.induce {v : Fin n | (v : ℕ) < i} := by rfl

/-- Adjacency in `prefixGraph i G`. -/
@[simp, grind =]
theorem prefixGraph_adj {n i : ℕ} (G : SimpleGraph (Fin n))
    (u v : {x : Fin n // (x : ℕ) < i}) :
    (prefixGraph i G).Adj u v ↔ G.Adj u.1 v.1 := by rfl

/-- Splices the prefix subgraph `G_i` of `G` with the unrevealed edges of `H` outside the first `i`
vertices. -/
def splicePrefix {n : ℕ} (i : ℕ) (G H : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  spliceGraphEdges (prefixEdgeSet n i) G H

/-- Unfolding lemma for `splicePrefix`. -/
theorem splicePrefix_def {n : ℕ} (i : ℕ) (G H : SimpleGraph (Fin n)) :
    splicePrefix i G H = spliceGraphEdges (prefixEdgeSet n i) G H := by rfl

/-- Adjacency in `splicePrefix i G H`. -/
@[simp, grind =]
theorem splicePrefix_adj {n : ℕ} (i : ℕ) (G H : SimpleGraph (Fin n)) (u v : Fin n) :
    (splicePrefix i G H).Adj u v ↔
      if (u : ℕ) < i ∧ (v : ℕ) < i then G.Adj u v else H.Adj u v := by
  rw [splicePrefix, spliceGraphEdges_adj_iff, mem_prefixEdgeSet_mk]
  by_cases h : (u : ℕ) < i ∧ (v : ℕ) < i <;> simp [h]

/-- At step `0`, `splicePrefix 0 G H = H`. -/
@[simp, grind =]
theorem splicePrefix_zero {n : ℕ} (G H : SimpleGraph (Fin n)) :
    splicePrefix 0 G H = H := by
  ext u v; simp

/-- For `n ≤ i`, `splicePrefix i G H = G`. -/
theorem splicePrefix_of_ge {n i : ℕ} (hi : n ≤ i) (G H : SimpleGraph (Fin n)) :
    splicePrefix i G H = G := by
  ext u v; simp [lt_of_lt_of_le u.isLt hi, lt_of_lt_of_le v.isLt hi]

/-- Splicing `G` with itself at any step `i` returns `G`. -/
@[simp, grind =]
theorem splicePrefix_self {n : ℕ} (i : ℕ) (G : SimpleGraph (Fin n)) :
    splicePrefix i G G = G :=
  spliceGraphEdges_self _ G

/-- For `j ≤ i`, `splicePrefix i G H` has the same `j`-prefix subgraph as `G`. -/
@[simp]
theorem prefixGraph_splicePrefix_left {n i j : ℕ} (hij : j ≤ i) (G H : SimpleGraph (Fin n)) :
    prefixGraph j (splicePrefix i G H) = prefixGraph j G := by
  ext u v; simp [lt_of_lt_of_le u.2 hij, lt_of_lt_of_le v.2 hij]

/-- Nested left splicing: if `j ≤ i`, splicing `splicePrefix i G H₁` at `j` with `H₂` depends only
on `G` and `H₂`. -/
@[simp]
theorem splicePrefix_splicePrefix_left {n i j : ℕ} (hij : j ≤ i)
    (G H₁ H₂ : SimpleGraph (Fin n)) :
    splicePrefix j (splicePrefix i G H₁) H₂ = splicePrefix j G H₂ := by
  ext u v
  by_cases hj : (u : ℕ) < j ∧ (v : ℕ) < j
  · simp [hj, lt_of_lt_of_le hj.1 hij, lt_of_lt_of_le hj.2 hij]
  · simp [hj]

private lemma prefixGraph_eq_iff_restrictGraphEdges_eq {n i : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} :
    prefixGraph i G₁ = prefixGraph i G₂ ↔
      restrictGraphEdges (prefixEdgeSet n i) G₁ = restrictGraphEdges (prefixEdgeSet n i) G₂ := by
  constructor
  · intro h
    ext u v
    simp only [restrictGraphEdges_adj, mem_prefixEdgeSet_mk]
    by_cases huv : (u : ℕ) < i ∧ (v : ℕ) < i
    · have hadj : (prefixGraph i G₁).Adj ⟨u, huv.1⟩ ⟨v, huv.2⟩ ↔
          (prefixGraph i G₂).Adj ⟨u, huv.1⟩ ⟨v, huv.2⟩ := by rw [h]
      simp only [prefixGraph_adj] at hadj
      exact ⟨fun h1 ↦ ⟨hadj.mp h1.1, huv⟩, fun h2 ↦ ⟨hadj.mpr h2.1, huv⟩⟩
    · simp [huv]
  · intro h
    ext u v
    have hadj : (restrictGraphEdges (prefixEdgeSet n i) G₁).Adj u.1 v.1 ↔
        (restrictGraphEdges (prefixEdgeSet n i) G₂).Adj u.1 v.1 := by rw [h]
    simpa [u.2, v.2] using hadj

/-- If `prefixGraph i G₁ = prefixGraph i G₂`, then `splicePrefix i G₁ H = splicePrefix i G₂ H` for
every `H`. -/
theorem splicePrefix_congr_left {n i : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    (h : prefixGraph i G₁ = prefixGraph i G₂) (H : SimpleGraph (Fin n)) :
    splicePrefix i G₁ H = splicePrefix i G₂ H := by
  rw [splicePrefix, splicePrefix, spliceGraphEdges_eq_sup, spliceGraphEdges_eq_sup,
    prefixGraph_eq_iff_restrictGraphEdges_eq.mp h]

/-- The σ-algebra on `SimpleGraph (Fin n)` generated by the induced prefix graph `prefixGraph i`. -/
@[instance_reducible]
def vertexExposureMeasurableSpace (n i : ℕ) : MeasurableSpace (SimpleGraph (Fin n)) :=
  MeasurableSpace.comap (prefixGraph i) inferInstance

/-- Unfolding lemma for `vertexExposureMeasurableSpace`. -/
theorem vertexExposureMeasurableSpace_def (n i : ℕ) :
    vertexExposureMeasurableSpace n i = MeasurableSpace.comap (prefixGraph i) inferInstance := by
  rfl

private lemma vertexExposureMeasurableSpace_eq_comap_restrict (n i : ℕ) :
    vertexExposureMeasurableSpace n i =
      MeasurableSpace.comap (restrictGraphEdges (prefixEdgeSet n i)) inferInstance := by
  let lift : SimpleGraph {v : Fin n // (v : ℕ) < i} → SimpleGraph (Fin n) :=
    fun H ↦ fromEdgeSet (Sym2.map Subtype.val '' H.edgeSet)
  have hlift_comp : lift ∘ prefixGraph i = restrictGraphEdges (prefixEdgeSet n i) := by
    ext G u v
    simp only [Function.comp_apply, lift, fromEdgeSet_adj, Set.mem_image,
      restrictGraphEdges_adj, mem_prefixEdgeSet_mk]
    constructor
    · rintro ⟨⟨e, he, heq⟩, _⟩
      induction e using Sym2.ind with | _ a b =>
      have hadj : G.Adj a.1 b.1 := he
      change s(a.1, b.1) = s(u, v) at heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, a.2, b.2⟩
      · exact ⟨hadj.symm, b.2, a.2⟩
    · rintro ⟨hadj, hu, hv⟩
      exact ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj, rfl⟩, G.ne_of_adj hadj⟩
  have hpref_comp : prefixGraph i ∘ restrictGraphEdges (prefixEdgeSet n i) = prefixGraph i := by
    ext G u v; simp [u.2, v.2]
  refine le_antisymm ?_ ?_
  · rw [vertexExposureMeasurableSpace, ← hpref_comp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_fintype_simpleGraph _).comap_le
  · rw [← hlift_comp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_fintype_simpleGraph _).comap_le

/-- Monotonicity of `vertexExposureMeasurableSpace n` in `i`. -/
theorem vertexExposureMeasurableSpace_mono (n : ℕ) :
    Monotone (vertexExposureMeasurableSpace n) := by
  intro i j hij
  let emb : {v : Fin n // (v : ℕ) < i} → {v : Fin n // (v : ℕ) < j} :=
    fun v ↦ ⟨v.1, lt_of_lt_of_le v.2 hij⟩
  have hcomp : (prefixGraph i : SimpleGraph (Fin n) → _) =
      SimpleGraph.comap emb ∘ prefixGraph j := by ext G u v; rfl
  rw [vertexExposureMeasurableSpace, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_comap emb).comap_le

/-- Every step σ-algebra `vertexExposureMeasurableSpace n i` is a sub-σ-algebra of the ambient
measurable space on `SimpleGraph (Fin n)`. -/
theorem vertexExposureMeasurableSpace_le (n i : ℕ) :
    vertexExposureMeasurableSpace n i ≤
      (inferInstance : MeasurableSpace (SimpleGraph (Fin n))) :=
  (measurable_comap Subtype.val).comap_le

/-- At step `0`, `vertexExposureMeasurableSpace n 0` is the trivial σ-algebra `⊥`. -/
@[simp]
theorem vertexExposureMeasurableSpace_zero (n : ℕ) :
    vertexExposureMeasurableSpace n 0 = ⊥ := by
  have : IsEmpty {v : Fin n // (v : ℕ) < 0} := ⟨fun v ↦ Nat.not_lt_zero v.1 v.2⟩
  rw [eq_bot_iff]
  rintro s ⟨B, _, rfl⟩
  by_cases hB : (⊥ : SimpleGraph {v : Fin n // (v : ℕ) < 0}) ∈ B
  · have huniv : prefixGraph 0 ⁻¹' B = (Set.univ : Set (SimpleGraph (Fin n))) := by
      ext G; simp [Subsingleton.elim (prefixGraph 0 G) ⊥, hB]
    rw [huniv]; exact @MeasurableSet.univ _ ⊥
  · have hemp : prefixGraph 0 ⁻¹' B = (∅ : Set (SimpleGraph (Fin n))) := by
      ext G; simp [Subsingleton.elim (prefixGraph 0 G) ⊥, hB]
    rw [hemp]; exact @MeasurableSet.empty _ ⊥

/-- For `n ≤ i`, `vertexExposureMeasurableSpace n i` equals the full ambient σ-algebra on
`SimpleGraph (Fin n)`. -/
theorem vertexExposureMeasurableSpace_of_ge {n i : ℕ} (hi : n ≤ i) :
    vertexExposureMeasurableSpace n i =
      (inferInstance : MeasurableSpace (SimpleGraph (Fin n))) := by
  refine le_antisymm (vertexExposureMeasurableSpace_le n i) ?_
  let f : Fin n → {v : Fin n // (v : ℕ) < i} := fun v ↦ ⟨v, lt_of_lt_of_le v.isLt hi⟩
  have hid : (id : SimpleGraph (Fin n) → SimpleGraph (Fin n)) =
      SimpleGraph.comap f ∘ prefixGraph i := by ext G u v; rfl
  have hm : Measurable[vertexExposureMeasurableSpace n i, inferInstance]
      (id : SimpleGraph (Fin n) → SimpleGraph (Fin n)) := by
    rw [hid]
    exact (measurable_comap f).comp (Measurable.of_comap_le le_rfl)
  exact hm.comap_le.trans' (by simp)

/-- The vertex-exposure filtration `\{\mathcal{F}_i\}_{i \in \mathbb{N}}` on `SimpleGraph (Fin n)`,
where `\mathcal{F}_i` reveals all edges inside `{v : Fin n | (v : ℕ) < i}`. -/
def vertexExposureFiltration (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (SimpleGraph (Fin n))) where
  seq := vertexExposureMeasurableSpace n
  mono' := vertexExposureMeasurableSpace_mono n
  le' := vertexExposureMeasurableSpace_le n

/-- Evaluation of `vertexExposureFiltration n` at step `i`. -/
@[simp]
theorem vertexExposureFiltration_apply (n i : ℕ) :
    vertexExposureFiltration n i = vertexExposureMeasurableSpace n i := by rfl

private lemma stronglyMeasurable_of_prefixGraph {n i : ℕ} {f : SimpleGraph (Fin n) → ℝ}
    (hcongr : ∀ G₁ G₂ : SimpleGraph (Fin n), prefixGraph i G₁ = prefixGraph i G₂ → f G₁ = f G₂) :
    StronglyMeasurable[vertexExposureFiltration n i] f := by
  let rep : SimpleGraph {v : Fin n // (v : ℕ) < i} → SimpleGraph (Fin n) :=
    fun H ↦ fromEdgeSet (Sym2.map Subtype.val '' H.edgeSet)
  have hrep : ∀ G : SimpleGraph (Fin n),
      prefixGraph i (rep (prefixGraph i G)) = prefixGraph i G := by
    intro G; ext u v
    simp only [prefixGraph_adj, rep, fromEdgeSet_adj, Set.mem_image]
    constructor
    · rintro ⟨⟨e, he, heq⟩, _⟩
      induction e using Sym2.ind with | _ a b =>
      have hadj : G.Adj a.1 b.1 := he
      change s(a.1, b.1) = s(u.1, v.1) at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1 ▸ h2 ▸ hadj
      · exact h1 ▸ h2 ▸ hadj.symm
    · intro hadj
      exact ⟨⟨s(u, v), hadj, rfl⟩, G.ne_of_adj hadj⟩
  have hfactor : f = (fun H ↦ f (rep H)) ∘ prefixGraph i := by
    ext G; exact hcongr G (rep (prefixGraph i G)) (hrep G).symm
  rw [hfactor]
  exact (measurable_of_fintype_simpleGraph (fun H ↦ f (rep H))).stronglyMeasurable.comp_measurable
    (Measurable.of_comap_le le_rfl)

/-- Conditional expectation with respect to `vertexExposureFiltration n i` under `G(Fin n, q)`
agrees almost everywhere with the explicit splice integral
`∫ H, f (splicePrefix i G H) ∂G(Fin n, q)`. -/
theorem condExp_vertexExposureFiltration_ae_eq {n : ℕ} (q : unitInterval) (i : ℕ)
    (f : SimpleGraph (Fin n) → ℝ) :
    (G(Fin n, q))[f | vertexExposureFiltration n i] =ᵐ[G(Fin n, q)]
      fun G ↦ ∫ H, f (splicePrefix i G H) ∂G(Fin n, q) := by
  let μ := G(Fin n, q)
  let g : SimpleGraph (Fin n) → ℝ := fun G ↦ ∫ H, f (splicePrefix i G H) ∂μ
  have hm_le : vertexExposureFiltration n i ≤
      (inferInstance : MeasurableSpace (SimpleGraph (Fin n))) :=
    (vertexExposureFiltration n).le i
  have hg_sm : StronglyMeasurable[vertexExposureFiltration n i] g :=
    stronglyMeasurable_of_prefixGraph fun G₁ G₂ h ↦ by
      dsimp only [g]; congr 1 with H; rw [splicePrefix_congr_left h H]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le
    (integrable_binomialRandom_of_finite f q)
    (fun s _ _ ↦ (integrable_binomialRandom_of_finite g q).integrableOn)
    (fun s hs _ ↦ ?_)
    hg_sm.aestronglyMeasurable).symm
  rw [vertexExposureFiltration_apply, vertexExposureMeasurableSpace_eq_comap_restrict] at hs
  obtain ⟨B, _, rfl⟩ := hs
  have hmeasPre : MeasurableSet (restrictGraphEdges (prefixEdgeSet n i) ⁻¹' B) :=
    (Set.toFinite _).measurableSet
  rw [← integral_indicator hmeasPre, ← integral_indicator hmeasPre]
  let F : SimpleGraph (Fin n) × SimpleGraph (Fin n) → ℝ :=
    fun p ↦ B.indicator (fun _ ↦ (1 : ℝ)) p.1 * f p.2
  have h1 : (fun G : SimpleGraph (Fin n) ↦
      (restrictGraphEdges (prefixEdgeSet n i) ⁻¹' B).indicator g G) =
      fun G ↦ ∫ H, F (restrictGraphEdges (prefixEdgeSet n i) G, splicePrefix i G H) ∂μ := by
    ext G
    by_cases hG : restrictGraphEdges (prefixEdgeSet n i) G ∈ B
    · have hG' : G ∈ restrictGraphEdges (prefixEdgeSet n i) ⁻¹' B := hG
      rw [Set.indicator_of_mem hG']
      simp [F, g, Set.indicator_of_mem hG]
    · have hG' : G ∉ restrictGraphEdges (prefixEdgeSet n i) ⁻¹' B := hG
      rw [Set.indicator_of_notMem hG']
      simp [F, Set.indicator_of_notMem hG]
  have h2 : (fun G : SimpleGraph (Fin n) ↦
      (restrictGraphEdges (prefixEdgeSet n i) ⁻¹' B).indicator f G) =
      fun G ↦ F (restrictGraphEdges (prefixEdgeSet n i) G, G) := by
    ext G
    by_cases hG : restrictGraphEdges (prefixEdgeSet n i) G ∈ B <;> simp [F, hG]
  have hmF : Measurable F := measurable_of_finite_dom _
  have hm_pair1 : Measurable (fun p : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦
      (restrictGraphEdges (prefixEdgeSet n i) p.1, splicePrefix i p.1 p.2)) :=
    measurable_of_finite_dom _
  have hm_pair2 : Measurable (fun G : SimpleGraph (Fin n) ↦
      (restrictGraphEdges (prefixEdgeSet n i) G, G)) :=
    measurable_of_finite_dom _
  rw [h1, h2,
    ← integral_prod (fun p : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦
        F (restrictGraphEdges (prefixEdgeSet n i) p.1, splicePrefix i p.1 p.2))
      Integrable.of_finite,
    ← integral_map hm_pair1.aemeasurable hmF.aestronglyMeasurable]
  change ∫ x, F x ∂(((G(Fin n, q)).prod (G(Fin n, q))).map
    (fun p ↦ (restrictGraphEdges (prefixEdgeSet n i) p.1,
      spliceGraphEdges (prefixEdgeSet n i) p.1 p.2))) = _
  rw [map_restrictGraphEdges_spliceGraphEdges_prod,
    integral_map hm_pair2.aemeasurable hmF.aestronglyMeasurable]

/-- The vertex-exposure martingale `X_i(G) = ∫ H, s(splicePrefix i G H) ∂G(Fin n, q)` of the maximum
triangle-matching size `maxTriangleMatchingSize` in `G(Fin n, q)`. -/
noncomputable def vertexExposureMartingale (n : ℕ) (q : unitInterval) (i : ℕ)
    (G : SimpleGraph (Fin n)) : ℝ :=
  ∫ H : SimpleGraph (Fin n), (maxTriangleMatchingSize (splicePrefix i G H) : ℝ) ∂G(Fin n, q)

/-- Unfolding lemma for `vertexExposureMartingale`. -/
theorem vertexExposureMartingale_def (n : ℕ) (q : unitInterval) (i : ℕ)
    (G : SimpleGraph (Fin n)) :
    vertexExposureMartingale n q i G =
      ∫ H : SimpleGraph (Fin n),
        (maxTriangleMatchingSize (splicePrefix i G H) : ℝ) ∂G(Fin n, q) := by rfl

/-- At step `0`, `vertexExposureMartingale n q 0 G` equals `𝔼[s(G(Fin n, q))]` everywhere. -/
@[simp, grind =]
theorem vertexExposureMartingale_zero (n : ℕ) (q : unitInterval) (G : SimpleGraph (Fin n)) :
    vertexExposureMartingale n q 0 G =
      ∫ H : SimpleGraph (Fin n), (maxTriangleMatchingSize H : ℝ) ∂G(Fin n, q) := by
  simp [vertexExposureMartingale]

/-- For `n ≤ i`, `vertexExposureMartingale n q i G = (maxTriangleMatchingSize G : ℝ)` everywhere. -/
theorem vertexExposureMartingale_of_ge {n i : ℕ} (hi : n ≤ i) (q : unitInterval)
    (G : SimpleGraph (Fin n)) :
    vertexExposureMartingale n q i G = (maxTriangleMatchingSize G : ℝ) := by
  simp [vertexExposureMartingale, splicePrefix_of_ge hi]

/-- At step `n`, `vertexExposureMartingale n q n G = (maxTriangleMatchingSize G : ℝ)` everywhere. -/
@[simp, grind =]
theorem vertexExposureMartingale_self (n : ℕ) (q : unitInterval) (G : SimpleGraph (Fin n)) :
    vertexExposureMartingale n q n G = (maxTriangleMatchingSize G : ℝ) :=
  vertexExposureMartingale_of_ge le_rfl q G

/-- If `prefixGraph i G₁ = prefixGraph i G₂`, then `vertexExposureMartingale n q i G₁ =
vertexExposureMartingale n q i G₂`. -/
theorem vertexExposureMartingale_congr {n i : ℕ} (q : unitInterval)
    {G₁ G₂ : SimpleGraph (Fin n)} (h : prefixGraph i G₁ = prefixGraph i G₂) :
    vertexExposureMartingale n q i G₁ = vertexExposureMartingale n q i G₂ := by
  simp only [vertexExposureMartingale]; congr 1 with H; rw [splicePrefix_congr_left h H]

/-- For `j ≤ i`, `vertexExposureMartingale n q j (splicePrefix i G H) =
vertexExposureMartingale n q j G`. -/
@[simp]
theorem vertexExposureMartingale_splicePrefix_left {n i j : ℕ} (hij : j ≤ i) (q : unitInterval)
    (G H : SimpleGraph (Fin n)) :
    vertexExposureMartingale n q j (splicePrefix i G H) = vertexExposureMartingale n q j G :=
  vertexExposureMartingale_congr q (prefixGraph_splicePrefix_left hij G H)

/-- Almost-everywhere identification of `vertexExposureMartingale n q i` with
`(G(Fin n, q))[s | vertexExposureFiltration n i]`. -/
theorem vertexExposureMartingale_ae_eq_condExp (n : ℕ) (q : unitInterval) (i : ℕ) :
    vertexExposureMartingale n q i =ᵐ[G(Fin n, q)]
      (G(Fin n, q))[fun G ↦ (maxTriangleMatchingSize G : ℝ) | vertexExposureFiltration n i] := by
  unfold vertexExposureMartingale
  exact (condExp_vertexExposureFiltration_ae_eq (n := n) q i
    (fun G : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize G : ℝ))).symm

/-- `vertexExposureMartingale n q` is a martingale with respect to `vertexExposureFiltration n` and
`G(Fin n, q)`. -/
theorem martingale_vertexExposureMartingale (n : ℕ) (q : unitInterval) :
    Martingale (vertexExposureMartingale n q) (vertexExposureFiltration n) G(Fin n, q) := by
  have hadp : StronglyAdapted (vertexExposureFiltration n) (vertexExposureMartingale n q) :=
    fun i ↦ stronglyMeasurable_of_prefixGraph fun _ _ h ↦ vertexExposureMartingale_congr q h
  exact (martingale_condExp (fun G : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize G : ℝ))
    (vertexExposureFiltration n) G(Fin n, q)).congr hadp
    fun i ↦ (vertexExposureMartingale_ae_eq_condExp n q i).symm

/-- **Uniform vertex-Lipschitz difference bound**: for every step `k : ℕ` and every graph `G`,
`|X_{k + 1}(G) - X_k(G)| ≤ 1`. -/
theorem abs_vertexExposureMartingale_succ_sub_le_one (n : ℕ) (q : unitInterval) (k : ℕ)
    (G : SimpleGraph (Fin n)) :
    |vertexExposureMartingale n q (k + 1) G - vertexExposureMartingale n q k G| ≤ 1 := by
  by_cases hk : k < n
  · rw [vertexExposureMartingale_def, vertexExposureMartingale_def,
      ← integral_sub (integrable_binomialRandom_of_finite _ q)
        (integrable_binomialRandom_of_finite _ q)]
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ H : SimpleGraph (Fin n),
        ‖(maxTriangleMatchingSize (splicePrefix (k + 1) G H) : ℝ) -
          (maxTriangleMatchingSize (splicePrefix k G H) : ℝ)‖ ≤ 1 := by
      intro H
      rw [Real.norm_eq_abs]
      refine abs_sub_maxTriangleMatchingSize_real_le_one ⟨k, hk⟩ fun u w hu hw ↦ ?_
      have hu' : (u : ℕ) ≠ k := fun h ↦ hu (Fin.ext h)
      have hw' : (w : ℕ) ≠ k := fun h ↦ hw (Fin.ext h)
      have heqv : ((u : ℕ) < k + 1 ∧ (w : ℕ) < k + 1) ↔ ((u : ℕ) < k ∧ (w : ℕ) < k) := by omega
      simp only [splicePrefix_adj, heqv]
    exact (integral_mono (integrable_binomialRandom_of_finite _ q)
      (integrable_const 1) hpt).trans_eq (by simp)
  · have hge : n ≤ k := Nat.le_of_not_lt hk
    rw [vertexExposureMartingale_of_ge (by omega), vertexExposureMartingale_of_ge hge, sub_self,
      abs_zero]
    exact zero_le_one

/-- Indexed `1 ≤ i ≤ n` form of the uniform difference bound `|X_i(G) - X_{i - 1}(G)| ≤ 1`. -/
theorem abs_vertexExposureMartingale_sub_le_one {n i : ℕ} (hi : 1 ≤ i) (q : unitInterval)
    (G : SimpleGraph (Fin n)) :
    |vertexExposureMartingale n q i G - vertexExposureMartingale n q (i - 1) G| ≤ 1 := by
  have heq : i = (i - 1) + 1 := by omega
  conv_lhs => rw [heq]
  exact abs_vertexExposureMartingale_succ_sub_le_one n q (i - 1) G

end Papers.arxiv_2405_13914
