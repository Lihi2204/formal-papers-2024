module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Giovanne Santos,
   Mathias Schacht, "Canonical Ramsey numbers for partite hypergraphs", arXiv:2411.16218,
   https://arxiv.org/abs/2411.16218. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16218.CanonicalRamseyCompat
public import PaperLib.Combinatorics.ExtremalGraphTheory.PartiteBoxTuran
public import PaperLib.Combinatorics.Hypergraph.PartiteMatching
public import Mathlib.Tactic.Positivity

/-!
# Partite Hypergraphs, Canonical Colourings, and Bounded Colourings

Foundational carriers, invariants, canonical colouring predicates, partite Erdős–Rado numbers,
and bounded colouring definitions for finite `k`-partite `k`-uniform hypergraphs in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2411_16218.PartiteHypergraph`: finite `k`-partite `k`-uniform hypergraph
  $H = (V_1 \dot\cup \dots \dot\cup V_k, E)$ (`edges_subset_piFinset_iff`, `edges_subset_piFinset`),
  carrier bridges `PartiteHypergraph.toUniformHypergraph` and `PartiteHypergraph.toHypergraph`
  (`isPartite_toHypergraph`, `isUniform_toHypergraph`, `toHypergraph_size`), restrictions
  (`edgeRestrict`, `edgeSetRestrict`), and exact intersection agreement (`AgreesExactlyOn`,
  `agreeFinset`).
- `Papers.arxiv_2411_16218.completePartite`, `Papers.arxiv_2411_16218.completeEquipartite`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.density`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.inducedSub`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.spanningSub`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.copySet`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.link`: complete partite and equipartite hypergraphs,
  edge density, induced and spanning subhypergraphs, copy sets $K^{(k)}_{t_1,\dots,t_k}(H)$ with
  `TauCeti.UniformHypergraph.ContainsPartiteBox` bridge, and vertex link hypergraphs $H(v)$.
- `Papers.arxiv_2411_16218.PartiteHypergraph.IsJCanonicalOn`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.IsJCanonical`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.IsCanonicalOn`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.IsCanonical`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.IsMonochromaticOn`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.IsRainbowOn`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.HasJCanonicalCopy`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.HasCanonicalCopy`,
  `Papers.arxiv_2411_16218.IsPartiteErdosRado`,
  `Papers.arxiv_2411_16218.erdosRadoPartite`: $J$-canonical, monochromatic, and rainbow
  colourings, canonical copies, and the partite Erdős–Rado number $\mathrm{ER}(K^{(k)}_{t,\dots,t})$
  with Rado finiteness and equivalence to `Nat.multipartiteErdosRado`.
- `Papers.arxiv_2411_16218.tupleSet`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.colorCount`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.colorExtensionCount`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.IsDeltaJBoundedOn`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.IsDeltaJBounded`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.IsDeltajBoundedOn`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.IsDeltajBounded`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.IsBoundedColoringOn`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.IsBoundedColoring`: partial vertex tuples $V_J$,
  $(\delta, J)$-, $(\delta, j)$-, and $\boldsymbol{\delta}$-bounded colourings, the
  $(\delta_0, \emptyset)$ characterization, and heavy-tuple extraction.

## Source correspondence

Corresponds to `canonical-partite.tex`:
- Section 1, Definition 1.1 and remarks (lines 376–400): `edgeRestrict`, `edgeSetRestrict`,
  `edgeSetRestrict_eq_inter`, `edgeSetRestrict_eq_iff`, `PartiteHypergraph.IsJCanonicalOn`,
  `PartiteHypergraph.IsJCanonical`, `PartiteHypergraph.IsCanonicalOn`,
  `PartiteHypergraph.IsCanonical`, `PartiteHypergraph.isJCanonicalOn_empty_iff`,
  `PartiteHypergraph.isJCanonicalOn_univ_iff`, `PartiteHypergraph.HasCanonicalCopy`,
  `IsPartiteErdosRado`, `erdosRadoPartite`, `exists_isPartiteErdosRado`,
  `erdosRadoPartite_eq_multipartiteErdosRado`, `isLeast_erdosRadoPartite`,
  `erdosRadoPartite_le_iff`.
- Section 2.1 (lines 446–524): `PartiteHypergraph`, `PartiteHypergraph.density`,
  `PartiteHypergraph.copySet`, `PartiteHypergraph.link`, `PartiteHypergraph.sum_card_link_edges`,
  `PartiteHypergraph.finLastCases_mem_copySet_iff`.
- Section 2.2, Definition 2.2 and remarks (lines 551–583): `tupleSet`, `card_tupleSet_empty`,
  `card_tupleSet`, `PartiteHypergraph.edgeRestrict_mem_tupleSet`,
  `PartiteHypergraph.IsDeltaJBoundedOn`, `PartiteHypergraph.IsDeltaJBounded`,
  `PartiteHypergraph.IsDeltajBoundedOn`, `PartiteHypergraph.IsDeltajBounded`,
  `PartiteHypergraph.IsBoundedColoringOn`, `PartiteHypergraph.IsBoundedColoring`,
  `PartiteHypergraph.isDeltaJBoundedOn_empty_iff`,
  `PartiteHypergraph.exists_heavy_tuples_of_not_isDeltaJBoundedOn`.

## Formalization Notes

None in the definitions of Sections 1 and 2.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2411_16218

/-! ### 1. Finite `k`-Partite `k`-Uniform Hypergraphs and Carrier Bridges -/

/-- A finite `k`-partite `k`-uniform hypergraph on vertex classes `V : ∀ i : Fin k, Finset (α i)`,
represented by its finite set of transversal hyperedges `edges : Finset (∀ i : Fin k, α i)`. -/
@[ext]
structure PartiteHypergraph (k : ℕ) {α : Fin k → Type*} (V : ∀ i : Fin k, Finset (α i)) where
  /-- The finite set of hyperedges, each selecting one vertex from every vertex class `V i`. -/
  edges : Finset (∀ i : Fin k, α i)
  /-- Every hyperedge takes its `i`-th coordinate in the `i`-th vertex class `V i`. -/
  edges_subset : ∀ ⦃e : ∀ i : Fin k, α i⦄, e ∈ edges → ∀ i : Fin k, e i ∈ V i

/-- Equivalence between coordinatewise vertex-class membership and `E ⊆ Fintype.piFinset V`. -/
theorem edges_subset_piFinset_iff {k : ℕ} {α : Fin k → Type*} {V : ∀ i : Fin k, Finset (α i)}
    {E : Finset (∀ i : Fin k, α i)} :
    E ⊆ Fintype.piFinset V ↔ ∀ ⦃e : ∀ i : Fin k, α i⦄, e ∈ E → ∀ i : Fin k, e i ∈ V i := by
  simp only [Finset.subset_iff, Fintype.mem_piFinset]

section DisjointUnionEdges

variable {k : ℕ} {α : Fin k → Type*}

/-- Vertex subset `{x : Σ i, α i | x.2 = e x.1}` representing a transversal `e`. -/
def edgeToSet (e : ∀ i : Fin k, α i) : Set (Σ i : Fin k, α i) := {x | x.2 = e x.1}
/-- Definitional unfolding of `edgeToSet`. -/
lemma edgeToSet_def (e : ∀ i : Fin k, α i) : edgeToSet e = {x | x.2 = e x.1} := by rfl
/-- Membership characterization for `edgeToSet`. -/
@[simp, grind =] lemma mem_edgeToSet_iff {e : ∀ i : Fin k, α i} {x : Σ i : Fin k, α i} :
    x ∈ edgeToSet e ↔ x.2 = e x.1 := by rfl

/-- `edgeToSet e` coincides with `Set.range (fun i : Fin k ↦ ⟨i, e i⟩)`. -/
theorem edgeToSet_eq_range (e : ∀ i : Fin k, α i) :
    edgeToSet e = Set.range fun i : Fin k ↦ (⟨i, e i⟩ : Σ j, α j) := by
  ext ⟨i, v⟩
  simp only [mem_edgeToSet_iff, Set.mem_range]
  refine ⟨fun hv ↦ ⟨i, Sigma.ext rfl (heq_of_eq hv.symm)⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  injection hj with hji hval
  subst hji
  exact (eq_of_heq hval).symm

/-- Distinct transversal tuples determine distinct subsets of `Σ i : Fin k, α i`. -/
theorem edgeToSet_injective : Function.Injective (edgeToSet (α := α)) := by
  intro _ _ h
  funext i
  exact show (⟨i, _⟩ : Σ j, α j) ∈ edgeToSet _ from h ▸ rfl

/-- Coordinate restriction `e_J` of `e : ∀ i : Fin k, α i` to `J : Finset (Fin k)`. -/
def edgeRestrict (J : Finset (Fin k)) (e : ∀ i : Fin k, α i) : ∀ j : J, α j.1 := fun j ↦ e j.1
/-- Definitional unfolding of `edgeRestrict`. -/
lemma edgeRestrict_def (J : Finset (Fin k)) (e : ∀ i : Fin k, α i) :
    edgeRestrict J e = fun j : J ↦ e j.1 := by rfl
/-- Coordinatewise evaluation of `edgeRestrict`. -/
@[simp, grind =] lemma edgeRestrict_apply (J : Finset (Fin k)) (e : ∀ i : Fin k, α i) (j : J) :
    edgeRestrict J e j = e j.1 := by rfl
/-- Two tuples have equal `J`-restrictions iff they agree on every coordinate `j ∈ J`. -/
@[simp, grind =] theorem edgeRestrict_eq_iff {J : Finset (Fin k)} {e₁ e₂ : ∀ i : Fin k, α i} :
    edgeRestrict J e₁ = edgeRestrict J e₂ ↔ ∀ j ∈ J, e₁ j = e₂ j := by
  simp only [funext_iff, edgeRestrict_apply, Subtype.forall]

/-- Set-theoretic restriction `e ∩ ⋃_{j ∈ J} V_j` of `e` inside `Σ i : Fin k, α i`. -/
def edgeSetRestrict (J : Finset (Fin k)) (e : ∀ i : Fin k, α i) : Set (Σ i : Fin k, α i) :=
  {x | x.1 ∈ J ∧ x.2 = e x.1}
/-- Definitional unfolding of `edgeSetRestrict`. -/
lemma edgeSetRestrict_def (J : Finset (Fin k)) (e : ∀ i : Fin k, α i) :
    edgeSetRestrict J e = {x | x.1 ∈ J ∧ x.2 = e x.1} := by rfl
/-- Membership characterization for `edgeSetRestrict`. -/
@[simp, grind =] lemma mem_edgeSetRestrict_iff {J : Finset (Fin k)} {e : ∀ i : Fin k, α i}
    {x : Σ i : Fin k, α i} : x ∈ edgeSetRestrict J e ↔ x.1 ∈ J ∧ x.2 = e x.1 := by rfl

/-- For `∀ i, e i ∈ V i`, `edgeSetRestrict J e` equals `e ∩ ⋃_{j ∈ J} V_j` in `Σ i, α i`. -/
theorem edgeSetRestrict_eq_inter {V : ∀ i : Fin k, Finset (α i)} {e : ∀ i : Fin k, α i}
    (he : ∀ i : Fin k, e i ∈ V i) (J : Finset (Fin k)) :
    edgeSetRestrict J e =
      edgeToSet e ∩ ⋃ j ∈ J, {x : Σ i : Fin k, α i | x.1 = j ∧ x.2 ∈ V x.1} := by
  ext ⟨i, v⟩
  simp only [mem_edgeSetRestrict_iff, Set.mem_inter_iff, mem_edgeToSet_iff, Set.mem_iUnion,
    Set.mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨hiJ, hv⟩ ↦ ⟨hv, i, hiJ, rfl, hv ▸ he i⟩, fun ⟨hv, _, hjJ, h, _⟩ ↦ ⟨h ▸ hjJ, hv⟩⟩

/-- Restricting any edge to `∅` yields `∅`. -/
@[simp] theorem edgeSetRestrict_empty (e : ∀ i : Fin k, α i) : edgeSetRestrict ∅ e = ∅ := by
  ext
  simp
/-- Restricting any edge to `Finset.univ` yields `edgeToSet e`. -/
@[simp] theorem edgeSetRestrict_univ (e : ∀ i : Fin k, α i) :
    edgeSetRestrict Finset.univ e = edgeToSet e := by
  ext
  simp

/-- Two edges have equal set-theoretic `J`-restrictions iff they agree on all `j ∈ J`. -/
@[simp, grind =] theorem edgeSetRestrict_eq_iff {J : Finset (Fin k)} {e₁ e₂ : ∀ i : Fin k, α i} :
    edgeSetRestrict J e₁ = edgeSetRestrict J e₂ ↔ ∀ j ∈ J, e₁ j = e₂ j := by
  refine ⟨fun h j hj ↦ (show (⟨j, e₁ j⟩ : Σ i, α i) ∈ edgeSetRestrict J e₂ from h ▸ ⟨hj, rfl⟩).2,
    fun h ↦ ?_⟩
  ext ⟨i, v⟩
  simp only [mem_edgeSetRestrict_iff]
  exact and_congr_right fun hi ↦ by rw [h i hi]

/-- Equivalence between `edgeSetRestrict J` equality and `edgeRestrict J` equality. -/
theorem edgeSetRestrict_eq_iff_edgeRestrict_eq {J : Finset (Fin k)} {e₁ e₂ : ∀ i : Fin k, α i} :
    edgeSetRestrict J e₁ = edgeSetRestrict J e₂ ↔ edgeRestrict J e₁ = edgeRestrict J e₂ := by
  rw [edgeSetRestrict_eq_iff, edgeRestrict_eq_iff]

/-- Two edges `e₁, e₂` *agree on exactly `J`* (`e₁ ∩ e₂ ∈ V_J`) if `∀ i, e₁ i = e₂ i ↔ i ∈ J`. -/
def AgreesExactlyOn (J : Finset (Fin k)) (e₁ e₂ : ∀ i : Fin k, α i) : Prop :=
  ∀ i : Fin k, e₁ i = e₂ i ↔ i ∈ J
/-- Definitional unfolding of `AgreesExactlyOn`. -/
lemma agreesExactlyOn_def (J : Finset (Fin k)) (e₁ e₂ : ∀ i : Fin k, α i) :
    AgreesExactlyOn J e₁ e₂ = ∀ i : Fin k, e₁ i = e₂ i ↔ i ∈ J := by rfl
/-- Unfolding characterization of `AgreesExactlyOn`. -/
lemma agreesExactlyOn_iff {J : Finset (Fin k)} {e₁ e₂ : ∀ i : Fin k, α i} :
    AgreesExactlyOn J e₁ e₂ ↔ ∀ i : Fin k, e₁ i = e₂ i ↔ i ∈ J := by rfl

/-- In `Σ i, α i`, `edgeToSet e₁ ∩ edgeToSet e₂ = edgeSetRestrict J e₁` iff `AgreesExactlyOn`. -/
theorem edgeToSet_inter_eq_edgeSetRestrict_iff {J : Finset (Fin k)} {e₁ e₂ : ∀ i : Fin k, α i} :
    edgeToSet e₁ ∩ edgeToSet e₂ = edgeSetRestrict J e₁ ↔ AgreesExactlyOn J e₁ e₂ := by
  constructor
  · intro h i
    have hm : (⟨i, e₁ i⟩ : Σ j, α j) ∈ edgeToSet e₁ ∩ edgeToSet e₂ ↔
        (⟨i, e₁ i⟩ : Σ j, α j) ∈ edgeSetRestrict J e₁ := by rw [h]
    simpa [eq_comm] using hm
  · intro h
    ext ⟨i, v⟩
    simp only [Set.mem_inter_iff, mem_edgeToSet_iff, mem_edgeSetRestrict_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(h i).mp (h1.symm.trans h2), h1⟩,
      fun ⟨hi, h1⟩ ↦ ⟨h1, h1.trans ((h i).mpr hi)⟩⟩

/-- Finite set of coordinates `{i : Fin k | e₁ i = e₂ i}` on which `e₁` and `e₂` agree. -/
def agreeFinset [∀ i, DecidableEq (α i)] (e₁ e₂ : ∀ i : Fin k, α i) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ e₁ i = e₂ i
/-- Membership characterization for `agreeFinset`. -/
@[simp, grind =] lemma mem_agreeFinset_iff [∀ i, DecidableEq (α i)]
    {e₁ e₂ : ∀ i : Fin k, α i} {i : Fin k} : i ∈ agreeFinset e₁ e₂ ↔ e₁ i = e₂ i := by
  simp [agreeFinset]
/-- `AgreesExactlyOn J e₁ e₂` holds iff `agreeFinset e₁ e₂ = J`. -/
@[simp, grind =] theorem agreesExactlyOn_iff_agreeFinset_eq [∀ i, DecidableEq (α i)]
    {J : Finset (Fin k)} {e₁ e₂ : ∀ i : Fin k, α i} :
    AgreesExactlyOn J e₁ e₂ ↔ agreeFinset e₁ e₂ = J := by
  rw [Finset.ext_iff]
  simp [AgreesExactlyOn]

end DisjointUnionEdges

namespace PartiteHypergraph

section CarrierBridges

variable {k : ℕ} {α : Fin k → Type*} {V : ∀ i : Fin k, Finset (α i)}

/-- Every `PartiteHypergraph k V` satisfies `H.edges ⊆ Fintype.piFinset V`. -/
theorem edges_subset_piFinset (H : PartiteHypergraph k V) : H.edges ⊆ Fintype.piFinset V :=
  edges_subset_piFinset_iff.mpr H.edges_subset

/-- Construct a `PartiteHypergraph k V` from `E ⊆ Fintype.piFinset V`. -/
def ofSubsetPiFinset (E : Finset (∀ i : Fin k, α i)) (hE : E ⊆ Fintype.piFinset V) :
    PartiteHypergraph k V := ⟨E, edges_subset_piFinset_iff.mp hE⟩
/-- `(ofSubsetPiFinset E hE).edges = E`. -/
@[simp] theorem ofSubsetPiFinset_edges (E : Finset (∀ i : Fin k, α i))
    (hE : E ⊆ Fintype.piFinset V) : (ofSubsetPiFinset E hE).edges = E := by rfl

/-- Upper bound `#H.edges ≤ ∏ i : Fin k, #(V i)`. -/
theorem card_edges_le (H : PartiteHypergraph k V) : #H.edges ≤ ∏ i : Fin k, #(V i) :=
  (Finset.card_le_card H.edges_subset_piFinset).trans_eq (Fintype.card_piFinset V)

/-- If `H` has at least one hyperedge, every vertex class `V i` is nonempty. -/
theorem nonempty_part_of_edges_nonempty (H : PartiteHypergraph k V) (hne : H.edges.Nonempty)
    (i : Fin k) : (V i).Nonempty := by
  obtain ⟨e, he⟩ := hne
  exact ⟨e i, H.edges_subset he i⟩

/-- If some vertex class `V i` is empty, `H.edges = ∅`. -/
theorem edges_eq_empty_of_part_eq_empty (H : PartiteHypergraph k V) {i : Fin k} (hi : V i = ∅) :
    H.edges = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ he ↦ Finset.notMem_empty _ (hi ▸ H.edges_subset he i)

/-- Realization of `H` as a `TauCeti.UniformHypergraph k (Σ i : Fin k, α i)`. -/
def toUniformHypergraph [∀ i, DecidableEq (α i)] (H : PartiteHypergraph k V) :
    TauCeti.UniformHypergraph k (Σ i : Fin k, α i) :=
  TauCeti.UniformHypergraph.partiteHypergraph H.edges
/-- Definitional unfolding of `PartiteHypergraph.toUniformHypergraph`. -/
lemma toUniformHypergraph_def [∀ i, DecidableEq (α i)] (H : PartiteHypergraph k V) :
    H.toUniformHypergraph = TauCeti.UniformHypergraph.partiteHypergraph H.edges := by rfl
/-- Hyperedge count preservation for `PartiteHypergraph.toUniformHypergraph`. -/
@[simp, grind =] theorem card_edges_toUniformHypergraph [∀ i, DecidableEq (α i)]
    (H : PartiteHypergraph k V) : #H.toUniformHypergraph.edges = #H.edges :=
  TauCeti.UniformHypergraph.card_edges_partiteHypergraph H.edges

/-- Realization of `H` as a set-based `Hypergraph (Σ i : Fin k, α i)`. -/
def toHypergraph (H : PartiteHypergraph k V) : Hypergraph (Σ i : Fin k, α i) where
  vertexSet := {x | x.2 ∈ V x.1}
  edgeSet := edgeToSet '' (H.edges : Set (∀ i : Fin k, α i))
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, rfl⟩ x hx
    change x.2 ∈ V x.1
    rw [mem_edgeToSet_iff.mp hx]
    exact H.edges_subset he x.1
/-- Vertex set of `H.toHypergraph`. -/
@[simp] theorem toHypergraph_vertexSet (H : PartiteHypergraph k V) :
    Hypergraph.vertexSet H.toHypergraph = {x : Σ i : Fin k, α i | x.2 ∈ V x.1} := by rfl
/-- Hyperedge set of `H.toHypergraph`. -/
theorem toHypergraph_edgeSet (H : PartiteHypergraph k V) :
    Hypergraph.edgeSet H.toHypergraph = edgeToSet '' (H.edges : Set (∀ i : Fin k, α i)) := by rfl
/-- `edgeToSet e` lies in `H.toHypergraph.edgeSet` iff `e ∈ H.edges`. -/
@[simp, grind =] theorem edgeToSet_mem_toHypergraph_edgeSet_iff (H : PartiteHypergraph k V)
    {e : ∀ i : Fin k, α i} : edgeToSet e ∈ Hypergraph.edgeSet H.toHypergraph ↔ e ∈ H.edges :=
  edgeToSet_injective.mem_set_image

/-- Every `PartiteHypergraph k V` realizes a `k`-partite hypergraph (`Hypergraph.IsPartite k`). -/
theorem isPartite_toHypergraph (H : PartiteHypergraph k V) : H.toHypergraph.IsPartite k := by
  refine ⟨fun i ↦ {x : Σ j : Fin k, α j | x.1 = i ∧ x.2 ∈ V x.1}, ?_, ?_, ?_⟩
  · intro i₁ i₂ hne
    rw [Function.onFun, Set.disjoint_left]
    exact fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne (h1.symm.trans h2)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, toHypergraph_vertexSet]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨x.1, rfl, hx⟩⟩
  · rintro _ ⟨e, he, rfl⟩ i
    refine ⟨⟨i, e i⟩, ⟨rfl, rfl, H.edges_subset he i⟩, ?_⟩
    rintro ⟨j, v⟩ ⟨hv, hji, _⟩
    dsimp only at hv hji
    subst hji
    exact Sigma.ext rfl (heq_of_eq hv)

/-- Every `PartiteHypergraph k V` realizes a `k`-uniform hypergraph (`Hypergraph.IsUniform k`). -/
theorem isUniform_toHypergraph (H : PartiteHypergraph k V) : H.toHypergraph.IsUniform k :=
  H.isPartite_toHypergraph.isUniform

/-- The hyperedge size `H.toHypergraph.size` equals `#H.edges`. -/
@[simp, grind =] theorem toHypergraph_size (H : PartiteHypergraph k V) :
    H.toHypergraph.size = #H.edges := by
  rw [Hypergraph.size_def, toHypergraph_edgeSet, Set.ncard_image_of_injective _ edgeToSet_injective,
    Set.ncard_coe_finset]

/-- The vertex order `H.toHypergraph.order` equals `∑ i : Fin k, #(V i)`. -/
@[simp, grind =] theorem toHypergraph_order (H : PartiteHypergraph k V) :
    H.toHypergraph.order = ∑ i : Fin k, #(V i) := by
  have hV : Hypergraph.vertexSet H.toHypergraph =
      (((Finset.univ : Finset (Fin k)).sigma V : Finset _) : Set _) := by
    ext
    simp
  rw [Hypergraph.order_def, hV, Set.ncard_coe_finset, Finset.card_sigma]

/-- The edgeless `k`-partite `k`-uniform hypergraph on vertex classes `V`. -/
def empty (V : ∀ i : Fin k, Finset (α i)) : PartiteHypergraph k V :=
  ⟨∅, fun _ he ↦ False.elim (Finset.notMem_empty _ he)⟩
/-- `(empty V).edges = ∅`. -/
@[simp] theorem empty_edges (V : ∀ i : Fin k, Finset (α i)) : (empty V).edges = ∅ := by rfl

end CarrierBridges

end PartiteHypergraph

/-! ### 2. Complete Partite Hypergraphs, Density, Copy Sets, and Vertex Links -/

/-- The complete `k`-partite `k`-uniform hypergraph $K^{(k)}_{V_1,\dots,V_k}$ on `V`. -/
def completePartite {k : ℕ} {α : Fin k → Type*} (V : ∀ i : Fin k, Finset (α i)) :
    PartiteHypergraph k V :=
  ⟨Fintype.piFinset V, fun _ he i ↦ Fintype.mem_piFinset.mp he i⟩
/-- `(completePartite V).edges = Fintype.piFinset V`. -/
theorem completePartite_edges {k : ℕ} {α : Fin k → Type*}
    (V : ∀ i : Fin k, Finset (α i)) : (completePartite V).edges = Fintype.piFinset V := by rfl
/-- Membership in `(completePartite V).edges`. -/
@[simp, grind =] theorem mem_completePartite_edges_iff {k : ℕ} {α : Fin k → Type*}
    {V : ∀ i : Fin k, Finset (α i)} {e : ∀ i : Fin k, α i} :
    e ∈ (completePartite V).edges ↔ ∀ i : Fin k, e i ∈ V i := by exact Fintype.mem_piFinset
/-- `#(completePartite V).edges = ∏ i : Fin k, #(V i)`. -/
@[simp, grind =] theorem card_edges_completePartite {k : ℕ} {α : Fin k → Type*}
    (V : ∀ i : Fin k, Finset (α i)) : #(completePartite V).edges = ∏ i : Fin k, #(V i) :=
  Fintype.card_piFinset V

/-- The complete equipartite `k`-uniform hypergraph $K^{(k)}_{n,\dots,n}$ on `Fin n`. -/
def completeEquipartite (k n : ℕ) :
    PartiteHypergraph k (fun _ : Fin k ↦ (Finset.univ : Finset (Fin n))) :=
  completePartite fun _ : Fin k ↦ Finset.univ
/-- Definitional unfolding of `completeEquipartite`. -/
lemma completeEquipartite_def (k n : ℕ) :
    completeEquipartite k n =
      completePartite fun _ : Fin k ↦ (Finset.univ : Finset (Fin n)) := by rfl
/-- `(completeEquipartite k n).edges = Finset.univ`. -/
theorem completeEquipartite_edges (k n : ℕ) :
    (completeEquipartite k n).edges = Finset.univ := by exact Fintype.piFinset_univ
/-- Every `e : Fin k → Fin n` lies in `(completeEquipartite k n).edges`. -/
@[simp] theorem mem_completeEquipartite_edges {k n : ℕ} (e : Fin k → Fin n) :
    e ∈ (completeEquipartite k n).edges := by
  rw [completeEquipartite_edges]
  simp
/-- `#(completeEquipartite k n).edges = n ^ k`. -/
@[simp, grind =] theorem card_edges_completeEquipartite (k n : ℕ) :
    #(completeEquipartite k n).edges = n ^ k := by
  rw [completeEquipartite_edges]
  simp

namespace PartiteHypergraph

section Constructions

variable {k : ℕ} {α : Fin k → Type*} {V : ∀ i : Fin k, Finset (α i)}

/-- Partite edge density `d = #H.edges / ∏ i, #(V i)` (`0` when some `V i` is empty). -/
noncomputable def density (H : PartiteHypergraph k V) : ℝ :=
  (#H.edges : ℝ) / ∏ i : Fin k, (#(V i) : ℝ)
/-- Definitional unfolding of `PartiteHypergraph.density`. -/
lemma density_def (H : PartiteHypergraph k V) :
    H.density = (#H.edges : ℝ) / ∏ i : Fin k, (#(V i) : ℝ) := by rfl
/-- Partite hypergraph density is nonnegative. -/
theorem density_nonneg (H : PartiteHypergraph k V) : 0 ≤ H.density := by
  rw [density_def]
  positivity
/-- Partite hypergraph density is at most `1`. -/
theorem density_le_one (H : PartiteHypergraph k V) : H.density ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast H.card_edges_le)
    (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
/-- `(empty V).density = 0`. -/
@[simp] theorem density_empty (V : ∀ i : Fin k, Finset (α i)) : (empty V).density = 0 := by
  simp [density_def]

/-- When all vertex classes `V i` are nonempty, `(completePartite V).density = 1`. -/
theorem density_completePartite (hV : ∀ i : Fin k, (V i).Nonempty) :
    (completePartite V).density = 1 := by
  rw [density_def, card_edges_completePartite, Nat.cast_prod]
  exact div_self (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hV i).card_pos.ne')

/-- When `0 < n`, `(completeEquipartite k n).density = 1`. -/
theorem density_completeEquipartite {n : ℕ} (hn : 0 < n) :
    (completeEquipartite k n).density = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact density_completePartite fun _ ↦ Finset.univ_nonempty

/-- Unconditional identity `(#H.edges : ℝ) = H.density * ∏ i, (#(V i) : ℝ)`. -/
theorem card_edges_eq_density_mul_prod (H : PartiteHypergraph k V) :
    (#H.edges : ℝ) = H.density * ∏ i : Fin k, (#(V i) : ℝ) := by
  by_cases hV : ∀ i : Fin k, (V i).Nonempty
  · have hp : (∏ i : Fin k, (#(V i) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hV i).card_pos.ne'
    rw [density_def, div_mul_cancel₀ _ hp]
  · push Not at hV
    obtain ⟨i, hi⟩ := hV
    have h0 : (∏ j : Fin k, (#(V j) : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [H.edges_eq_empty_of_part_eq_empty hi, h0, mul_zero, Finset.card_empty, Nat.cast_zero]

/-- `0 < H.density` holds iff `H.edges` is nonempty. -/
@[simp, grind =] theorem density_pos_iff (H : PartiteHypergraph k V) :
    0 < H.density ↔ H.edges.Nonempty := by
  refine ⟨fun hd ↦ ?_, fun hne ↦ div_pos (Nat.cast_pos.mpr hne.card_pos)
    (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr
      (H.nonempty_part_of_edges_nonempty hne i).card_pos)⟩
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  simp [density_def, hemp] at hd

/-- If `0 < H.density`, every vertex class `V i` is nonempty. -/
theorem nonempty_part_of_density_pos (H : PartiteHypergraph k V) (hd : 0 < H.density)
    (i : Fin k) : (V i).Nonempty :=
  H.nonempty_part_of_edges_nonempty (H.density_pos_iff.mp hd) i

/-- Monotonicity of density under hyperedge inclusion on the same vertex classes. -/
theorem density_mono {H₁ H₂ : PartiteHypergraph k V} (h : H₁.edges ⊆ H₂.edges) :
    H₁.density ≤ H₂.density :=
  div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card h)
    (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Subhypergraph $H[U_1,\dots,U_k]$ induced on `U : ∀ i : Fin k, Finset (α i)`. -/
def inducedSub [∀ i, DecidableEq (α i)] (H : PartiteHypergraph k V)
    (U : ∀ i : Fin k, Finset (α i)) : PartiteHypergraph k U :=
  ⟨H.edges.filter fun e ↦ ∀ i : Fin k, e i ∈ U i, fun _ he ↦ (Finset.mem_filter.mp he).2⟩
/-- `(H.inducedSub U).edges = H.edges.filter (fun e ↦ ∀ i, e i ∈ U i)`. -/
theorem inducedSub_edges [∀ i, DecidableEq (α i)] (H : PartiteHypergraph k V)
    (U : ∀ i : Fin k, Finset (α i)) :
    (H.inducedSub U).edges = H.edges.filter fun e ↦ ∀ i : Fin k, e i ∈ U i := by rfl
/-- Membership in `(H.inducedSub U).edges`. -/
@[simp, grind =] theorem mem_inducedSub_edges_iff [∀ i, DecidableEq (α i)]
    (H : PartiteHypergraph k V) (U : ∀ i : Fin k, Finset (α i)) {e : ∀ i : Fin k, α i} :
    e ∈ (H.inducedSub U).edges ↔ e ∈ H.edges ∧ ∀ i : Fin k, e i ∈ U i := by
  exact Finset.mem_filter
/-- `(H.inducedSub U).edges ⊆ H.edges`. -/
theorem inducedSub_edges_subset [∀ i, DecidableEq (α i)] (H : PartiteHypergraph k V)
    (U : ∀ i : Fin k, Finset (α i)) : (H.inducedSub U).edges ⊆ H.edges := by
  exact Finset.filter_subset _ _

/-- `H.inducedSub V = H`. -/
@[simp] theorem inducedSub_self [∀ i, DecidableEq (α i)] (H : PartiteHypergraph k V) :
    H.inducedSub V = H := by
  ext e
  simp only [mem_inducedSub_edges_iff, and_iff_left_iff_imp]
  exact fun he ↦ H.edges_subset he

/-- Inducing `completePartite V` on `U i ⊆ V i` gives `completePartite U`. -/
@[simp] theorem completePartite_inducedSub [∀ i, DecidableEq (α i)]
    {U : ∀ i : Fin k, Finset (α i)} (hU : ∀ i : Fin k, U i ⊆ V i) :
    (completePartite V).inducedSub U = completePartite U := by
  ext e
  simp only [mem_inducedSub_edges_iff, mem_completePartite_edges_iff, and_iff_right_iff_imp]
  exact fun heU i ↦ hU i (heU i)

/-- Spanning subhypergraph on `V` with edge subset `E' ⊆ H.edges`. -/
def spanningSub (H : PartiteHypergraph k V) (E' : Finset (∀ i : Fin k, α i))
    (hE' : E' ⊆ H.edges) : PartiteHypergraph k V :=
  ⟨E', fun _ he ↦ H.edges_subset (hE' he)⟩
/-- `(H.spanningSub E' hE').edges = E'`. -/
theorem spanningSub_edges (H : PartiteHypergraph k V) (E' : Finset (∀ i : Fin k, α i))
    (hE' : E' ⊆ H.edges) : (H.spanningSub E' hE').edges = E' := by rfl
/-- Membership in `(H.spanningSub E' hE').edges`. -/
@[simp, grind =] theorem mem_spanningSub_edges_iff (H : PartiteHypergraph k V)
    (E' : Finset (∀ i : Fin k, α i)) (hE' : E' ⊆ H.edges) {e : ∀ i : Fin k, α i} :
    e ∈ (H.spanningSub E' hE').edges ↔ e ∈ E' := by rfl

/-- Copy set $K^{(k)}_{t_1,\dots,t_k}(H)$ of complete `k`-partite subhypergraphs in `H` with part
sizes `#(U i) = t i`. -/
def copySet [∀ i, DecidableEq (α i)] (H : PartiteHypergraph k V) (t : Fin k → ℕ) :
    Finset (∀ i : Fin k, Finset (α i)) :=
  (Fintype.piFinset fun i ↦ (V i).powersetCard (t i)).filter fun U ↦ Fintype.piFinset U ⊆ H.edges
/-- Definitional unfolding of `PartiteHypergraph.copySet`. -/
lemma copySet_def [∀ i, DecidableEq (α i)] (H : PartiteHypergraph k V) (t : Fin k → ℕ) :
    H.copySet t =
      (Fintype.piFinset fun i ↦ (V i).powersetCard (t i)).filter fun U ↦
        Fintype.piFinset U ⊆ H.edges := by rfl

/-- Membership characterization for `H.copySet t`. -/
@[simp, grind =] theorem mem_copySet_iff [∀ i, DecidableEq (α i)] (H : PartiteHypergraph k V)
    {t : Fin k → ℕ} {U : ∀ i : Fin k, Finset (α i)} :
    U ∈ H.copySet t ↔
      (∀ i : Fin k, U i ⊆ V i) ∧ (∀ i : Fin k, #(U i) = t i) ∧
        ∀ e : ∀ i : Fin k, α i, (∀ i : Fin k, e i ∈ U i) → e ∈ H.edges := by
  simp only [copySet_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powersetCard,
    forall_and, Finset.subset_iff]
  tauto

/-- If `U ∈ H.copySet t`, then `H.inducedSub U = completePartite U`. -/
theorem inducedSub_eq_completePartite_of_mem_copySet [∀ i, DecidableEq (α i)]
    {H : PartiteHypergraph k V} {t : Fin k → ℕ} {U : ∀ i : Fin k, Finset (α i)}
    (hU : U ∈ H.copySet t) : H.inducedSub U = completePartite U := by
  ext e
  simp only [mem_inducedSub_edges_iff, mem_completePartite_edges_iff, and_iff_right_iff_imp]
  exact ((H.mem_copySet_iff).mp hU).2.2 e

/-- Monotonicity of `copySet` under hyperedge inclusion. -/
theorem copySet_mono [∀ i, DecidableEq (α i)] {H₁ H₂ : PartiteHypergraph k V}
    (h : H₁.edges ⊆ H₂.edges) (t : Fin k → ℕ) : H₁.copySet t ⊆ H₂.copySet t := fun _ hU ↦
  let ⟨hUV, hc, hE⟩ := (H₁.mem_copySet_iff).mp hU
  (H₂.mem_copySet_iff).mpr ⟨hUV, hc, fun e he ↦ h (hE e he)⟩

/-- For positive part sizes `∀ i, 0 < t i`, `(H.copySet t).Nonempty` is equivalent to
`TauCeti.UniformHypergraph.ContainsPartiteBox (H.edges : Set _) t`. -/
theorem copySet_nonempty_iff_containsPartiteBox [∀ i, DecidableEq (α i)]
    (H : PartiteHypergraph k V) {t : Fin k → ℕ} (ht : ∀ i : Fin k, 0 < t i) :
    (H.copySet t).Nonempty ↔
      TauCeti.UniformHypergraph.ContainsPartiteBox (H.edges : Set (∀ i : Fin k, α i)) t := by
  rw [TauCeti.UniformHypergraph.containsPartiteBox_iff]
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, ?_⟩
  · obtain ⟨_, hc, hE⟩ := (H.mem_copySet_iff).mp hU
    exact ⟨U, hc, hE⟩
  rintro ⟨U, hc, hE⟩
  choose z hz using fun i ↦ Finset.card_pos.mp ((hc i).symm ▸ ht i)
  refine ⟨U, (H.mem_copySet_iff).mpr ⟨fun i₀ x hx ↦ ?_, hc, hE⟩⟩
  let e : ∀ i : Fin k, α i := fun i ↦ if h : i = i₀ then h ▸ x else z i
  have heU : ∀ i : Fin k, e i ∈ U i := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi
      simpa [e] using hx
    · simpa [e, hi] using hz i
  simpa [e] using H.edges_subset (hE e heU) i₀

/-- Copy set of `completePartite V` is `Fintype.piFinset (fun i ↦ (V i).powersetCard (t i))`. -/
theorem copySet_completePartite [∀ i, DecidableEq (α i)] (V : ∀ i : Fin k, Finset (α i))
    (t : Fin k → ℕ) :
    (completePartite V).copySet t = Fintype.piFinset fun i ↦ (V i).powersetCard (t i) := by
  rw [copySet_def, Finset.filter_true_of_mem]
  exact fun U hU ↦ Fintype.piFinset_subset U V fun i ↦
    (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hU i)).1

/-- `#((completePartite V).copySet t) = ∏ i : Fin k, (#(V i)).choose (t i)`. -/
@[simp, grind =] theorem card_copySet_completePartite [∀ i, DecidableEq (α i)]
    (V : ∀ i : Fin k, Finset (α i)) (t : Fin k → ℕ) :
    #((completePartite V).copySet t) = ∏ i : Fin k, (#(V i)).choose (t i) := by
  simp [copySet_completePartite, Fintype.card_piFinset]

end Constructions

section Link

variable {k : ℕ} {α : Fin (k + 1) → Type*} [∀ i, DecidableEq (α i)]
  {V : ∀ i : Fin (k + 1), Finset (α i)}

/-- Vertex link hypergraph $H(v)$ on the first `k` vertex classes `fun i ↦ V i.castSucc`. -/
def link (H : PartiteHypergraph (k + 1) V) (v : α (Fin.last k)) :
    PartiteHypergraph k (fun i : Fin k ↦ V i.castSucc) where
  edges := (Fintype.piFinset fun i : Fin k ↦ V i.castSucc).filter fun e₀ ↦
    Fin.lastCases (motive := α) v e₀ ∈ H.edges
  edges_subset := fun _ he i ↦ Fintype.mem_piFinset.mp (Finset.mem_filter.mp he).1 i
/-- Definitional unfolding of `(H.link v).edges`. -/
lemma link_edges_def (H : PartiteHypergraph (k + 1) V) (v : α (Fin.last k)) :
    (H.link v).edges = (Fintype.piFinset fun i : Fin k ↦ V i.castSucc).filter fun e₀ ↦
      Fin.lastCases (motive := α) v e₀ ∈ H.edges := by rfl
/-- `e₀ ∈ (H.link v).edges` iff `Fin.lastCases v e₀ ∈ H.edges`. -/
@[simp, grind =] theorem mem_link_edges_iff (H : PartiteHypergraph (k + 1) V) (v : α (Fin.last k))
    {e₀ : ∀ i : Fin k, α i.castSucc} :
    e₀ ∈ (H.link v).edges ↔ Fin.lastCases (motive := α) v e₀ ∈ H.edges := by
  rw [link_edges_def, Finset.mem_filter, Fintype.mem_piFinset, and_iff_right_iff_imp]
  exact fun he i ↦ by simpa using H.edges_subset he i.castSucc

/-- Double counting of edges via links: `∑ v ∈ V (Fin.last k), #(H.link v).edges = #H.edges`. -/
theorem sum_card_link_edges (H : PartiteHypergraph (k + 1) V) :
    ∑ v ∈ V (Fin.last k), #(H.link v).edges = #H.edges := by
  rw [← Finset.card_sigma]
  refine Finset.card_nbij (fun p ↦ Fin.lastCases (motive := α) p.1 p.2) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_sigma] at hp
    exact Finset.mem_coe.mpr ((H.mem_link_edges_iff p.1).mp hp.2)
  · intro p₁ _ p₂ _ h
    refine Sigma.ext (by simpa [Fin.lastCases_last] using congrFun h (Fin.last k)) (heq_of_eq ?_)
    funext i
    simpa [Fin.lastCases_castSucc] using congrFun h i.castSucc
  · intro e he
    rw [Finset.mem_coe] at he
    have hrec : Fin.lastCases (motive := α) (e (Fin.last k)) (fun i ↦ e i.castSucc) = e := by
      funext j
      induction j using Fin.lastCases with
      | last => simp
      | cast i => simp
    refine ⟨⟨e (Fin.last k), fun i ↦ e i.castSucc⟩, ?_, hrec⟩
    rw [Finset.mem_coe, Finset.mem_sigma, H.mem_link_edges_iff, hrec]
    exact ⟨H.edges_subset he (Fin.last k), he⟩

/-- Characterization of `(k + 1)`-partite copies `Fin.lastCases U_last U₀ ∈ H.copySet t` via link
copies `U₀ ∈ (H.link v).copySet (fun i ↦ t i.castSucc)` when `0 < t (Fin.last k)`. -/
theorem finLastCases_mem_copySet_iff (H : PartiteHypergraph (k + 1) V)
    {t : Fin (k + 1) → ℕ} (ht_last : 0 < t (Fin.last k))
    {U₀ : ∀ i : Fin k, Finset (α i.castSucc)} {U_last : Finset (α (Fin.last k))} :
    Fin.lastCases (motive := fun i ↦ Finset (α i)) U_last U₀ ∈ H.copySet t ↔
      U₀ ∈ (completePartite fun i : Fin k ↦ V i.castSucc).copySet (fun i ↦ t i.castSucc) ∧
        U_last ⊆ V (Fin.last k) ∧ #U_last = t (Fin.last k) ∧
        ∀ v ∈ U_last, U₀ ∈ (H.link v).copySet (fun i ↦ t i.castSucc) := by
  rw [H.mem_copySet_iff, mem_copySet_iff]
  simp only [mem_completePartite_edges_iff]
  constructor
  · rintro ⟨hsub, hcard, hE⟩
    refine ⟨⟨fun i ↦ by simpa using hsub i.castSucc, fun i ↦ by simpa using hcard i.castSucc,
      fun _ he i ↦ (by simpa using hsub i.castSucc : U₀ i ⊆ V i.castSucc) (he i)⟩,
      by simpa using hsub (Fin.last k), by simpa using hcard (Fin.last k),
      fun v hv ↦ (H.link v).mem_copySet_iff.mpr
        ⟨fun i ↦ by simpa using hsub i.castSucc, fun i ↦ by simpa using hcard i.castSucc,
          fun e₀ he₀ ↦ (H.mem_link_edges_iff v).mpr (hE _ fun j ↦ ?_)⟩⟩
    induction j using Fin.lastCases with
    | last => simpa using hv
    | cast i => simpa using he₀ i
  · rintro ⟨⟨hU₀_sub, hU₀_card, _⟩, hUlast_sub, hUlast_card, hlink⟩
    have _ : U_last.Nonempty := Finset.card_pos.mp (hUlast_card.symm ▸ ht_last)
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun e he ↦ ?_⟩
    · induction j using Fin.lastCases with
      | last => simpa using hUlast_sub
      | cast i => simpa using hU₀_sub i
    · induction j using Fin.lastCases with
      | last => simpa using hUlast_card
      | cast i => simpa using hU₀_card i
    · have hv : e (Fin.last k) ∈ U_last := by simpa using he (Fin.last k)
      have he₀ : ∀ i : Fin k, e i.castSucc ∈ U₀ i := fun i ↦ by simpa using he i.castSucc
      have hmem := ((H.link (e (Fin.last k))).mem_copySet_iff.mp (hlink _ hv)).2.2 _ he₀
      rw [H.mem_link_edges_iff] at hmem
      have hrec : Fin.lastCases (motive := α) (e (Fin.last k)) (fun i ↦ e i.castSucc) = e := by
        funext j
        induction j using Fin.lastCases with
        | last => simp
        | cast i => simp
      rwa [hrec] at hmem

end Link

end PartiteHypergraph

/-! ### 3. Canonical Colourings, Canonical Copies, and Partite Erdős–Rado Numbers -/

namespace PartiteHypergraph

section CanonicalColorings

variable {k : ℕ} {α : Fin k → Type*} {C : Type*} {V : ∀ i : Fin k, Finset (α i)}

/-- Ambient colouring `ϕ : (∀ i, α i) → C` is `J`-canonical on `H` if for all `e₁, e₂ ∈ H.edges`,
`ϕ e₁ = ϕ e₂ ↔ ∀ j ∈ J, e₁ j = e₂ j`. -/
def IsJCanonicalOn (H : PartiteHypergraph k V) (J : Finset (Fin k))
    (ϕ : (∀ i : Fin k, α i) → C) : Prop :=
  ∀ ⦃e₁ : ∀ i : Fin k, α i⦄, e₁ ∈ H.edges → ∀ ⦃e₂ : ∀ i : Fin k, α i⦄, e₂ ∈ H.edges →
    (ϕ e₁ = ϕ e₂ ↔ ∀ j ∈ J, e₁ j = e₂ j)
/-- Definitional unfolding of `IsJCanonicalOn`. -/
lemma isJCanonicalOn_def (H : PartiteHypergraph k V) (J : Finset (Fin k))
    (ϕ : (∀ i : Fin k, α i) → C) :
    H.IsJCanonicalOn J ϕ = (∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges →
      (ϕ e₁ = ϕ e₂ ↔ ∀ j ∈ J, e₁ j = e₂ j)) := by rfl
/-- Unfolding equivalence for `IsJCanonicalOn`. -/
lemma isJCanonicalOn_iff {H : PartiteHypergraph k V} {J : Finset (Fin k)}
    {ϕ : (∀ i : Fin k, α i) → C} :
    H.IsJCanonicalOn J ϕ ↔ ∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges →
      (ϕ e₁ = ϕ e₂ ↔ ∀ j ∈ J, e₁ j = e₂ j) := by rfl

/-- Reformulation of `IsJCanonicalOn` using `edgeRestrict J`. -/
theorem isJCanonicalOn_iff_edgeRestrict {H : PartiteHypergraph k V} {J : Finset (Fin k)}
    {ϕ : (∀ i : Fin k, α i) → C} :
    H.IsJCanonicalOn J ϕ ↔ ∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges →
      (ϕ e₁ = ϕ e₂ ↔ edgeRestrict J e₁ = edgeRestrict J e₂) := by
  simp only [isJCanonicalOn_iff, edgeRestrict_eq_iff]

/-- Reformulation of `IsJCanonicalOn` using `edgeSetRestrict J`. -/
theorem isJCanonicalOn_iff_edgeSetRestrict {H : PartiteHypergraph k V} {J : Finset (Fin k)}
    {ϕ : (∀ i : Fin k, α i) → C} :
    H.IsJCanonicalOn J ϕ ↔ ∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges →
      (ϕ e₁ = ϕ e₂ ↔ edgeSetRestrict J e₁ = edgeSetRestrict J e₂) := by
  simp only [isJCanonicalOn_iff, edgeSetRestrict_eq_iff]

/-- Edge-set colouring `ϕ : H.edges → C` is `J`-canonical on `H`. -/
def IsJCanonical (H : PartiteHypergraph k V) (J : Finset (Fin k)) (ϕ : H.edges → C) : Prop :=
  ∀ e₁ e₂ : H.edges, ϕ e₁ = ϕ e₂ ↔ ∀ j ∈ J, e₁.1 j = e₂.1 j
/-- Definitional unfolding of `IsJCanonical`. -/
lemma isJCanonical_def (H : PartiteHypergraph k V) (J : Finset (Fin k)) (ϕ : H.edges → C) :
    H.IsJCanonical J ϕ = (∀ e₁ e₂ : H.edges, ϕ e₁ = ϕ e₂ ↔ ∀ j ∈ J, e₁.1 j = e₂.1 j) := by rfl
/-- Unfolding equivalence for `IsJCanonical`. -/
lemma isJCanonical_iff {H : PartiteHypergraph k V} {J : Finset (Fin k)}
    {ϕ : H.edges → C} :
    H.IsJCanonical J ϕ ↔ ∀ e₁ e₂ : H.edges, ϕ e₁ = ϕ e₂ ↔ ∀ j ∈ J, e₁.1 j = e₂.1 j := by rfl

/-- Ambient colouring `ϕ` is canonical on `H` if it is `J`-canonical for some `J`. -/
def IsCanonicalOn (H : PartiteHypergraph k V) (ϕ : (∀ i : Fin k, α i) → C) : Prop :=
  ∃ J : Finset (Fin k), H.IsJCanonicalOn J ϕ
/-- Definitional unfolding of `IsCanonicalOn`. -/
lemma isCanonicalOn_def (H : PartiteHypergraph k V) (ϕ : (∀ i : Fin k, α i) → C) :
    H.IsCanonicalOn ϕ = ∃ J : Finset (Fin k), H.IsJCanonicalOn J ϕ := by rfl
/-- Unfolding equivalence for `IsCanonicalOn`. -/
lemma isCanonicalOn_iff {H : PartiteHypergraph k V}
    {ϕ : (∀ i : Fin k, α i) → C} :
    H.IsCanonicalOn ϕ ↔ ∃ J : Finset (Fin k), H.IsJCanonicalOn J ϕ := by rfl

/-- Edge-set colouring `ϕ : H.edges → C` is canonical on `H`. -/
def IsCanonical (H : PartiteHypergraph k V) (ϕ : H.edges → C) : Prop :=
  ∃ J : Finset (Fin k), H.IsJCanonical J ϕ
/-- Definitional unfolding of `IsCanonical`. -/
lemma isCanonical_def (H : PartiteHypergraph k V) (ϕ : H.edges → C) :
    H.IsCanonical ϕ = ∃ J : Finset (Fin k), H.IsJCanonical J ϕ := by rfl
/-- Unfolding equivalence for `IsCanonical`. -/
lemma isCanonical_iff {H : PartiteHypergraph k V} {ϕ : H.edges → C} :
    H.IsCanonical ϕ ↔ ∃ J : Finset (Fin k), H.IsJCanonical J ϕ := by rfl

/-- Ambient colouring `ϕ` is monochromatic on `H` if it is constant on `H.edges`. -/
def IsMonochromaticOn (H : PartiteHypergraph k V) (ϕ : (∀ i : Fin k, α i) → C) : Prop :=
  ∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges → ϕ e₁ = ϕ e₂
/-- Unfolding characterization of `IsMonochromaticOn`. -/
lemma isMonochromaticOn_iff {H : PartiteHypergraph k V} {ϕ : (∀ i : Fin k, α i) → C} :
    H.IsMonochromaticOn ϕ ↔ ∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges → ϕ e₁ = ϕ e₂ := by
  rfl
/-- Edge-set colouring `ϕ : H.edges → C` is monochromatic on `H`. -/
def IsMonochromatic (H : PartiteHypergraph k V) (ϕ : H.edges → C) : Prop :=
  ∀ e₁ e₂ : H.edges, ϕ e₁ = ϕ e₂
/-- Unfolding characterization of `IsMonochromatic`. -/
lemma isMonochromatic_iff {H : PartiteHypergraph k V} {ϕ : H.edges → C} :
    H.IsMonochromatic ϕ ↔ ∀ e₁ e₂ : H.edges, ϕ e₁ = ϕ e₂ := by rfl
/-- Ambient colouring `ϕ` is rainbow on `H` if it is injective on `H.edges`. -/
def IsRainbowOn (H : PartiteHypergraph k V) (ϕ : (∀ i : Fin k, α i) → C) : Prop :=
  ∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges → ϕ e₁ = ϕ e₂ → e₁ = e₂
/-- Unfolding characterization of `IsRainbowOn`. -/
lemma isRainbowOn_iff {H : PartiteHypergraph k V} {ϕ : (∀ i : Fin k, α i) → C} :
    H.IsRainbowOn ϕ ↔ ∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges → ϕ e₁ = ϕ e₂ → e₁ = e₂ := by
  rfl
/-- `H.IsRainbowOn ϕ` coincides with `Set.InjOn ϕ (H.edges : Set _)`. -/
theorem isRainbowOn_iff_injOn {H : PartiteHypergraph k V} {ϕ : (∀ i : Fin k, α i) → C} :
    H.IsRainbowOn ϕ ↔ Set.InjOn ϕ (H.edges : Set (∀ i : Fin k, α i)) := by rfl
/-- Edge-set colouring `ϕ : H.edges → C` is rainbow on `H` if `Function.Injective ϕ`. -/
def IsRainbow (H : PartiteHypergraph k V) (ϕ : H.edges → C) : Prop := Function.Injective ϕ
/-- Unfolding characterization of `IsRainbow`. -/
lemma isRainbow_iff {H : PartiteHypergraph k V} {ϕ : H.edges → C} :
    H.IsRainbow ϕ ↔ Function.Injective ϕ := by rfl

/-- `∅`-canonical ambient colourings are monochromatic. -/
@[simp] theorem isJCanonicalOn_empty_iff {H : PartiteHypergraph k V}
    {ϕ : (∀ i : Fin k, α i) → C} : H.IsJCanonicalOn ∅ ϕ ↔ H.IsMonochromaticOn ϕ := by
  simp [IsJCanonicalOn, IsMonochromaticOn]
/-- `∅`-canonical edge-set colourings are monochromatic. -/
@[simp] theorem isJCanonical_empty_iff {H : PartiteHypergraph k V} {ϕ : H.edges → C} :
    H.IsJCanonical ∅ ϕ ↔ H.IsMonochromatic ϕ := by simp [IsJCanonical, IsMonochromatic]

/-- `Finset.univ`-canonical (`[k]`-canonical) ambient colourings are rainbow. -/
@[simp] theorem isJCanonicalOn_univ_iff {H : PartiteHypergraph k V}
    {ϕ : (∀ i : Fin k, α i) → C} : H.IsJCanonicalOn Finset.univ ϕ ↔ H.IsRainbowOn ϕ :=
  ⟨fun h _ he₁ _ he₂ heq ↦ funext fun j ↦ (h he₁ he₂).mp heq j (Finset.mem_univ j),
    fun h _ he₁ _ he₂ ↦ ⟨fun heq j _ ↦ congrFun (h he₁ he₂ heq) j,
      fun hj ↦ congrArg ϕ (funext fun j ↦ hj j (Finset.mem_univ j))⟩⟩

/-- `Finset.univ`-canonical edge-set colourings are rainbow. -/
@[simp] theorem isJCanonical_univ_iff {H : PartiteHypergraph k V} {ϕ : H.edges → C} :
    H.IsJCanonical Finset.univ ϕ ↔ H.IsRainbow ϕ :=
  ⟨fun h e₁ e₂ heq ↦ Subtype.ext (funext fun j ↦ (h e₁ e₂).mp heq j (Finset.mem_univ j)),
    fun h _ _ ↦ ⟨fun heq j _ ↦ congrFun (congrArg Subtype.val (h heq)) j,
      fun hj ↦ congrArg ϕ (Subtype.ext (funext fun j ↦ hj j (Finset.mem_univ j)))⟩⟩

/-- Congruence of `IsJCanonicalOn` for colourings agreeing on `H.edges`. -/
theorem IsJCanonicalOn.congr {H : PartiteHypergraph k V} {J : Finset (Fin k)}
    {ϕ₁ ϕ₂ : (∀ i : Fin k, α i) → C} (h : H.IsJCanonicalOn J ϕ₁)
    (heq : ∀ e ∈ H.edges, ϕ₁ e = ϕ₂ e) : H.IsJCanonicalOn J ϕ₂ := fun e₁ he₁ e₂ he₂ ↦ by
  rw [← heq e₁ he₁, ← heq e₂ he₂]
  exact h he₁ he₂

/-- Equivalence between `IsJCanonical` on `fun e : H.edges ↦ ϕ e.1` and `IsJCanonicalOn`. -/
@[simp] theorem isJCanonical_restrict_iff (H : PartiteHypergraph k V) (J : Finset (Fin k))
    (ϕ : (∀ i : Fin k, α i) → C) :
    H.IsJCanonical J (fun e : H.edges ↦ ϕ e.1) ↔ H.IsJCanonicalOn J ϕ := by
  simp only [isJCanonical_iff, isJCanonicalOn_iff, Subtype.forall]
/-- Equivalence between `IsCanonical` on the restriction and `IsCanonicalOn`. -/
@[simp] theorem isCanonical_restrict_iff (H : PartiteHypergraph k V)
    (ϕ : (∀ i : Fin k, α i) → C) :
    H.IsCanonical (fun e : H.edges ↦ ϕ e.1) ↔ H.IsCanonicalOn ϕ := by
  simp only [isCanonical_iff, isCanonicalOn_iff, isJCanonical_restrict_iff]
/-- Equivalence between `IsRainbow` on the restriction and `IsRainbowOn`. -/
@[simp] theorem isRainbow_restrict_iff (H : PartiteHypergraph k V)
    (ϕ : (∀ i : Fin k, α i) → C) :
    H.IsRainbow (fun e : H.edges ↦ ϕ e.1) ↔ H.IsRainbowOn ϕ := by
  rw [← isJCanonical_univ_iff, ← isJCanonicalOn_univ_iff, isJCanonical_restrict_iff]

/-- Extension of `ϕ : H.edges → C` (`[Inhabited C]`) to `(∀ i : Fin k, α i) → C`. -/
noncomputable def extendColoring [Inhabited C] (H : PartiteHypergraph k V) (ϕ : H.edges → C) :
    (∀ i : Fin k, α i) → C := by
  classical exact fun e ↦ if h : e ∈ H.edges then ϕ ⟨e, h⟩ else default
/-- Evaluation of `H.extendColoring ϕ` on `e ∈ H.edges`. -/
@[simp] theorem extendColoring_of_mem [Inhabited C] (H : PartiteHypergraph k V) (ϕ : H.edges → C)
    {e : ∀ i : Fin k, α i} (he : e ∈ H.edges) : H.extendColoring ϕ e = ϕ ⟨e, he⟩ := by
  unfold extendColoring
  split_ifs
  rfl
/-- `H.extendColoring ϕ` is `J`-canonical on `H` iff `ϕ` is `J`-canonical on `H`. -/
@[simp] theorem isJCanonicalOn_extendColoring_iff [Inhabited C] (H : PartiteHypergraph k V)
    (J : Finset (Fin k)) (ϕ : H.edges → C) :
    H.IsJCanonicalOn J (H.extendColoring ϕ) ↔ H.IsJCanonical J ϕ := by
  rw [← H.isJCanonical_restrict_iff]
  have hf : (fun e : H.edges ↦ H.extendColoring ϕ e.1) = ϕ :=
    funext fun e ↦ H.extendColoring_of_mem ϕ e.2
  rw [hf]

/-- Downward closure of `IsJCanonicalOn` along hyperedge subsets. -/
theorem IsJCanonicalOn.mono_edges {V' : ∀ i : Fin k, Finset (α i)}
    {H' : PartiteHypergraph k V'} {H : PartiteHypergraph k V} {J : Finset (Fin k)}
    {ϕ : (∀ i : Fin k, α i) → C} (h : H.IsJCanonicalOn J ϕ) (hsub : H'.edges ⊆ H.edges) :
    H'.IsJCanonicalOn J ϕ := fun _ he₁ _ he₂ ↦ h (hsub he₁) (hsub he₂)
/-- `IsJCanonicalOn` passes to induced subhypergraphs. -/
theorem IsJCanonicalOn.inducedSub [∀ i, DecidableEq (α i)] {H : PartiteHypergraph k V}
    {J : Finset (Fin k)} {ϕ : (∀ i : Fin k, α i) → C} (h : H.IsJCanonicalOn J ϕ)
    (U : ∀ i : Fin k, Finset (α i)) : (H.inducedSub U).IsJCanonicalOn J ϕ :=
  h.mono_edges (H.inducedSub_edges_subset U)
/-- `IsRainbowOn` passes to induced subhypergraphs. -/
theorem IsRainbowOn.inducedSub [∀ i, DecidableEq (α i)] {H : PartiteHypergraph k V}
    {ϕ : (∀ i : Fin k, α i) → C} (h : H.IsRainbowOn ϕ) (U : ∀ i : Fin k, Finset (α i)) :
    (H.inducedSub U).IsRainbowOn ϕ := by
  rw [← isJCanonicalOn_univ_iff] at h ⊢
  exact h.inducedSub U

/-- On `completePartite U` over a uniform fiber `β`, `IsJCanonicalOn` coincides with
`Finset.IsCanonicalBox J ϕ U`. -/
@[simp] theorem isJCanonicalOn_completePartite_iff_isCanonicalBox {β : Type*}
    (U : Fin k → Finset β) (J : Finset (Fin k)) (ϕ : (Fin k → β) → C) :
    (completePartite U).IsJCanonicalOn J ϕ ↔ Finset.IsCanonicalBox J ϕ U := by
  rw [isJCanonicalOn_iff, Finset.isCanonicalBox_iff]
  simp only [mem_completePartite_edges_iff]
  exact ⟨fun h _ _ ha hb ↦ h ha hb, fun h _ ha _ hb ↦ h ha hb⟩

/-- `H` contains a `J`-canonical copy of $K^{(k)}_{t_1,\dots,t_k}$ under `ϕ`. -/
def HasJCanonicalCopy (H : PartiteHypergraph k V) (J : Finset (Fin k)) (t : Fin k → ℕ)
    (ϕ : (∀ i : Fin k, α i) → C) : Prop :=
  ∃ U : ∀ i : Fin k, Finset (α i),
    (∀ i : Fin k, U i ⊆ V i) ∧ (∀ i : Fin k, #(U i) = t i) ∧
      (∀ e : ∀ i : Fin k, α i, (∀ i : Fin k, e i ∈ U i) → e ∈ H.edges) ∧
      (completePartite U).IsJCanonicalOn J ϕ
/-- Definitional unfolding of `HasJCanonicalCopy`. -/
lemma hasJCanonicalCopy_def (H : PartiteHypergraph k V) (J : Finset (Fin k)) (t : Fin k → ℕ)
    (ϕ : (∀ i : Fin k, α i) → C) :
    H.HasJCanonicalCopy J t ϕ = ∃ U : ∀ i : Fin k, Finset (α i),
      (∀ i, U i ⊆ V i) ∧ (∀ i, #(U i) = t i) ∧ (∀ e, (∀ i, e i ∈ U i) → e ∈ H.edges) ∧
        (completePartite U).IsJCanonicalOn J ϕ := by rfl
/-- Unfolding characterization of `HasJCanonicalCopy`. -/
lemma hasJCanonicalCopy_iff {H : PartiteHypergraph k V} {J : Finset (Fin k)} {t : Fin k → ℕ}
    {ϕ : (∀ i : Fin k, α i) → C} :
    H.HasJCanonicalCopy J t ϕ ↔ ∃ U : ∀ i : Fin k, Finset (α i),
      (∀ i, U i ⊆ V i) ∧ (∀ i, #(U i) = t i) ∧ (∀ e, (∀ i, e i ∈ U i) → e ∈ H.edges) ∧
        (completePartite U).IsJCanonicalOn J ϕ := by rfl

/-- Characterization of `HasJCanonicalCopy` via `H.copySet t`. -/
theorem hasJCanonicalCopy_iff_exists_mem_copySet [∀ i, DecidableEq (α i)]
    (H : PartiteHypergraph k V) (J : Finset (Fin k)) (t : Fin k → ℕ)
    (ϕ : (∀ i : Fin k, α i) → C) :
    H.HasJCanonicalCopy J t ϕ ↔ ∃ U ∈ H.copySet t, (completePartite U).IsJCanonicalOn J ϕ := by
  simp only [HasJCanonicalCopy, H.mem_copySet_iff]
  refine exists_congr fun _ ↦ ?_
  tauto

/-- `H` contains a canonical copy of $K^{(k)}_{t_1,\dots,t_k}$ under `ϕ`. -/
def HasCanonicalCopy (H : PartiteHypergraph k V) (t : Fin k → ℕ)
    (ϕ : (∀ i : Fin k, α i) → C) : Prop :=
  ∃ J : Finset (Fin k), H.HasJCanonicalCopy J t ϕ
/-- Definitional unfolding of `HasCanonicalCopy`. -/
lemma hasCanonicalCopy_def (H : PartiteHypergraph k V) (t : Fin k → ℕ)
    (ϕ : (∀ i : Fin k, α i) → C) :
    H.HasCanonicalCopy t ϕ = ∃ J : Finset (Fin k), H.HasJCanonicalCopy J t ϕ := by rfl
/-- Unfolding characterization of `HasCanonicalCopy`. -/
@[simp, grind =] lemma hasCanonicalCopy_iff {H : PartiteHypergraph k V} {t : Fin k → ℕ}
    {ϕ : (∀ i : Fin k, α i) → C} :
    H.HasCanonicalCopy t ϕ ↔ ∃ J : Finset (Fin k), H.HasJCanonicalCopy J t ϕ := by rfl

/-- `H` contains a monochromatic copy of $K^{(k)}_{t_1,\dots,t_k}$ under `ϕ`. -/
def HasMonoCopy (H : PartiteHypergraph k V) (t : Fin k → ℕ)
    (ϕ : (∀ i : Fin k, α i) → C) : Prop := H.HasJCanonicalCopy ∅ t ϕ
/-- Unfolding characterization of `HasMonoCopy`. -/
lemma hasMonoCopy_iff {H : PartiteHypergraph k V} {t : Fin k → ℕ}
    {ϕ : (∀ i : Fin k, α i) → C} : H.HasMonoCopy t ϕ ↔ H.HasJCanonicalCopy ∅ t ϕ := by rfl
/-- `H` contains a rainbow copy of $K^{(k)}_{t_1,\dots,t_k}$ under `ϕ`. -/
def HasRainbowCopy (H : PartiteHypergraph k V) (t : Fin k → ℕ)
    (ϕ : (∀ i : Fin k, α i) → C) : Prop := H.HasJCanonicalCopy Finset.univ t ϕ
/-- Unfolding characterization of `HasRainbowCopy`. -/
lemma hasRainbowCopy_iff {H : PartiteHypergraph k V} {t : Fin k → ℕ}
    {ϕ : (∀ i : Fin k, α i) → C} :
    H.HasRainbowCopy t ϕ ↔ H.HasJCanonicalCopy Finset.univ t ϕ := by rfl
/-- Every `J`-canonical copy is a canonical copy. -/
theorem HasJCanonicalCopy.hasCanonicalCopy {H : PartiteHypergraph k V} {J : Finset (Fin k)}
    {t : Fin k → ℕ} {ϕ : (∀ i : Fin k, α i) → C} (h : H.HasJCanonicalCopy J t ϕ) :
    H.HasCanonicalCopy t ϕ := ⟨J, h⟩
/-- Every monochromatic copy is a canonical copy. -/
theorem HasMonoCopy.hasCanonicalCopy {H : PartiteHypergraph k V} {t : Fin k → ℕ}
    {ϕ : (∀ i : Fin k, α i) → C} (h : H.HasMonoCopy t ϕ) : H.HasCanonicalCopy t ϕ := ⟨∅, h⟩
/-- Every rainbow copy is a canonical copy. -/
theorem HasRainbowCopy.hasCanonicalCopy {H : PartiteHypergraph k V} {t : Fin k → ℕ}
    {ϕ : (∀ i : Fin k, α i) → C} (h : H.HasRainbowCopy t ϕ) :
    H.HasCanonicalCopy t ϕ := ⟨Finset.univ, h⟩

/-- Subhypergraph lifting for `HasJCanonicalCopy`: a nonempty `copySet t` inside a `J`-canonical
subhypergraph `H'` (`V' i ⊆ V i`, `H'.edges ⊆ H.edges`) yields a `J`-canonical `t`-copy in `H`. -/
theorem hasJCanonicalCopy_of_subhypergraph [∀ i, DecidableEq (α i)]
    {V' : ∀ i : Fin k, Finset (α i)} {H' : PartiteHypergraph k V'} {H : PartiteHypergraph k V}
    {J : Finset (Fin k)} {t : Fin k → ℕ} {ϕ : (∀ i : Fin k, α i) → C}
    (hV' : ∀ i : Fin k, V' i ⊆ V i) (hE' : H'.edges ⊆ H.edges)
    (hcan : H'.IsJCanonicalOn J ϕ) (hne : (H'.copySet t).Nonempty) :
    H.HasJCanonicalCopy J t ϕ := by
  obtain ⟨U, hU⟩ := hne
  obtain ⟨hUV', hUcard, hUE'⟩ := (H'.mem_copySet_iff).mp hU
  exact ⟨U, fun i ↦ (hUV' i).trans (hV' i), hUcard, fun e he ↦ hE' (hUE' e he),
    hcan.mono_edges fun e he ↦ hUE' e (mem_completePartite_edges_iff.mp he)⟩

end CanonicalColorings

end PartiteHypergraph

section ErdosRadoNumber

/-- Arrow predicate for partite canonical Ramsey numbers: every colouring
`ϕ : (completeEquipartite k n).edges → ℕ` yields a canonical copy of $K^{(k)}_{t,\dots,t}$. -/
def IsPartiteErdosRado (k n t : ℕ) : Prop :=
  ∀ ϕ : (completeEquipartite k n).edges → ℕ,
    (completeEquipartite k n).HasCanonicalCopy (fun _ ↦ t)
      (fun e ↦ ϕ ⟨e, mem_completeEquipartite_edges e⟩)
/-- Definitional unfolding of `IsPartiteErdosRado`. -/
lemma isPartiteErdosRado_def (k n t : ℕ) :
    IsPartiteErdosRado k n t = ∀ ϕ : (completeEquipartite k n).edges → ℕ,
      (completeEquipartite k n).HasCanonicalCopy (fun _ ↦ t)
        (fun e ↦ ϕ ⟨e, mem_completeEquipartite_edges e⟩) := by rfl

/-- Ambient-colouring equivalence for `IsPartiteErdosRado`. -/
theorem isPartiteErdosRado_iff_ambient {k n t : ℕ} :
    IsPartiteErdosRado k n t ↔
      ∀ ϕ : (Fin k → Fin n) → ℕ, (completeEquipartite k n).HasCanonicalCopy (fun _ ↦ t) ϕ :=
  ⟨fun h ϕ ↦ h (fun e ↦ ϕ e.1), fun h ϕ ↦ h (fun e ↦ ϕ ⟨e, mem_completeEquipartite_edges e⟩)⟩

/-- Exact equivalence between `IsPartiteErdosRado k n t` and `Nat.IsMultipartiteErdosRado k n t`. -/
@[simp, grind =] theorem isPartiteErdosRado_iff_isMultipartiteErdosRado {k n t : ℕ} :
    IsPartiteErdosRado k n t ↔ Nat.IsMultipartiteErdosRado k n t := by
  rw [isPartiteErdosRado_iff_ambient, Nat.isMultipartiteErdosRado_iff]
  refine forall_congr' fun ϕ ↦ ⟨?_, ?_⟩
  · rintro ⟨J, U, _, hc, _, hcan⟩
    exact ⟨U, J, hc, (PartiteHypergraph.isJCanonicalOn_completePartite_iff_isCanonicalBox U J ϕ).mp
      hcan⟩
  · rintro ⟨U, J, hc, hbox⟩
    exact ⟨J, U, fun _ ↦ Finset.subset_univ _, hc, fun e _ ↦ mem_completeEquipartite_edges e,
      (PartiteHypergraph.isJCanonicalOn_completePartite_iff_isCanonicalBox U J ϕ).mpr hbox⟩

/-- Rado's canonization theorem for partite hypergraphs: for every `k` and `t`, there exists
`n ≥ 1` satisfying `IsPartiteErdosRado k n t`. -/
theorem exists_isPartiteErdosRado (k t : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ IsPartiteErdosRado k n t :=
  let ⟨n, hn, h⟩ := Nat.exists_isMultipartiteErdosRado k t
  ⟨n, hn, isPartiteErdosRado_iff_isMultipartiteErdosRado.mpr h⟩

/-- Upward monotonicity of `IsPartiteErdosRado` in the host part size `n`. -/
theorem IsPartiteErdosRado.mono_left {k n n' t : ℕ} (h : IsPartiteErdosRado k n t)
    (hn : n ≤ n') : IsPartiteErdosRado k n' t :=
  isPartiteErdosRado_iff_isMultipartiteErdosRado.mpr
    ((isPartiteErdosRado_iff_isMultipartiteErdosRado.mp h).mono_left hn)

/-- Downward monotonicity of `IsPartiteErdosRado` in the target part size `t`. -/
theorem IsPartiteErdosRado.mono_right {k n t t' : ℕ} (h : IsPartiteErdosRado k n t)
    (ht : t' ≤ t) : IsPartiteErdosRado k n t' :=
  isPartiteErdosRado_iff_isMultipartiteErdosRado.mpr
    ((isPartiteErdosRado_iff_isMultipartiteErdosRado.mp h).mono_right ht)

/-- Partite canonical Ramsey (Erdős–Rado) number $\mathrm{ER}(K^{(k)}_{t,\dots,t})$: the smallest
integer `n` such that every edge colouring of $K^{(k)}_{n,\dots,n}$ yields a canonical copy of
$K^{(k)}_{t,\dots,t}$. -/
noncomputable def erdosRadoPartite (k t : ℕ) : ℕ := sInf {n : ℕ | IsPartiteErdosRado k n t}
/-- Definitional unfolding of `erdosRadoPartite`. -/
lemma erdosRadoPartite_def (k t : ℕ) :
    erdosRadoPartite k t = sInf {n : ℕ | IsPartiteErdosRado k n t} := by rfl

/-- `erdosRadoPartite k t` is the least natural number satisfying `IsPartiteErdosRado k n t`. -/
theorem isLeast_erdosRadoPartite (k t : ℕ) :
    IsLeast {n : ℕ | IsPartiteErdosRado k n t} (erdosRadoPartite k t) := by
  obtain ⟨n, _, hn⟩ := exists_isPartiteErdosRado k t
  exact ⟨Nat.sInf_mem ⟨n, hn⟩, fun _ hm ↦ Nat.sInf_le hm⟩

/-- Attainment: `IsPartiteErdosRado k (erdosRadoPartite k t) t` holds for all `k, t`. -/
theorem isPartiteErdosRado_erdosRadoPartite (k t : ℕ) :
    IsPartiteErdosRado k (erdosRadoPartite k t) t := (isLeast_erdosRadoPartite k t).1

/-- Threshold characterization: `erdosRadoPartite k t ≤ n ↔ IsPartiteErdosRado k n t`. -/
@[simp, grind =] theorem erdosRadoPartite_le_iff {k n t : ℕ} :
    erdosRadoPartite k t ≤ n ↔ IsPartiteErdosRado k n t :=
  ⟨fun hle ↦ (isPartiteErdosRado_erdosRadoPartite k t).mono_left hle,
    fun hn ↦ (isLeast_erdosRadoPartite k t).2 hn⟩

/-- For `1 ≤ k` and `1 ≤ t`, `erdosRadoPartite k t = Nat.multipartiteErdosRado k t`. -/
theorem erdosRadoPartite_eq_multipartiteErdosRado {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    erdosRadoPartite k t = Nat.multipartiteErdosRado k t := by
  apply IsLeast.unique (isLeast_erdosRadoPartite k t)
  simpa only [isPartiteErdosRado_iff_isMultipartiteErdosRado] using
    Nat.isLeast_multipartiteErdosRado hk ht

/-- Lower bound `t ≤ erdosRadoPartite k t` whenever `1 ≤ k`. -/
theorem le_erdosRadoPartite {k t : ℕ} (hk : 1 ≤ k) : t ≤ erdosRadoPartite k t :=
  Nat.le_of_isMultipartiteErdosRado hk
    (isPartiteErdosRado_iff_isMultipartiteErdosRado.mp (isPartiteErdosRado_erdosRadoPartite k t))

/-- Positivity `0 < erdosRadoPartite k t` whenever `1 ≤ k` and `1 ≤ t`. -/
theorem erdosRadoPartite_pos {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    0 < erdosRadoPartite k t := lt_of_lt_of_le (by omega) (le_erdosRadoPartite hk)

end ErdosRadoNumber

/-! ### 4. Partial Vertex Tuples $V_J$ and Bounded Colourings -/

section BoundedColorings

/-- Partial tuple set $V_J$: the finite set of `|J|`-tuples selecting one vertex in `V j` for each
`j ∈ J`. -/
def tupleSet {k : ℕ} {α : Fin k → Type*} (V : ∀ i : Fin k, Finset (α i))
    (J : Finset (Fin k)) : Finset (∀ j : J, α j.1) :=
  Fintype.piFinset fun j : J ↦ V j.1
/-- Definitional unfolding of `tupleSet`. -/
lemma tupleSet_def {k : ℕ} {α : Fin k → Type*} (V : ∀ i : Fin k, Finset (α i))
    (J : Finset (Fin k)) : tupleSet V J = Fintype.piFinset fun j : J ↦ V j.1 := by rfl
/-- Membership characterization for `tupleSet V J`. -/
@[simp, grind =] theorem mem_tupleSet_iff {k : ℕ} {α : Fin k → Type*}
    {V : ∀ i : Fin k, Finset (α i)} {J : Finset (Fin k)} {S : ∀ j : J, α j.1} :
    S ∈ tupleSet V J ↔ ∀ j : J, S j ∈ V j.1 := Fintype.mem_piFinset
/-- `#(tupleSet V J) = ∏ j ∈ J, #(V j)`. -/
@[simp, grind =] theorem card_tupleSet {k : ℕ} {α : Fin k → Type*}
    (V : ∀ i : Fin k, Finset (α i)) (J : Finset (Fin k)) :
    #(tupleSet V J) = ∏ j ∈ J, #(V j) := by
  rw [tupleSet_def, Fintype.card_piFinset, Finset.prod_coe_sort J fun j ↦ #(V j)]
/-- `#(tupleSet V ∅) = 1`. -/
theorem card_tupleSet_empty {k : ℕ} {α : Fin k → Type*}
    (V : ∀ i : Fin k, Finset (α i)) : #(tupleSet V ∅) = 1 := by simp
/-- `#(tupleSet V J) * #(tupleSet V Jᶜ) = ∏ i : Fin k, #(V i)`. -/
theorem card_tupleSet_mul_card_tupleSet_compl {k : ℕ} {α : Fin k → Type*}
    (V : ∀ i : Fin k, Finset (α i)) (J : Finset (Fin k)) :
    #(tupleSet V J) * #(tupleSet V Jᶜ) = ∏ i : Fin k, #(V i) := by
  rw [card_tupleSet, card_tupleSet, Finset.prod_mul_prod_compl]

namespace PartiteHypergraph

variable {k : ℕ} {α : Fin k → Type*} {C : Type*} {V : ∀ i : Fin k, Finset (α i)}

/-- Restricting any hyperedge `e ∈ H.edges` to `J` yields an element of `tupleSet V J`. -/
theorem edgeRestrict_mem_tupleSet (H : PartiteHypergraph k V) {e : ∀ i : Fin k, α i}
    (he : e ∈ H.edges) (J : Finset (Fin k)) : edgeRestrict J e ∈ tupleSet V J :=
  mem_tupleSet_iff.mpr fun j ↦ H.edges_subset he j.1

/-- At most `#(tupleSet V Jᶜ)` hyperedges of `H` have `J`-restriction equal to `S`. -/
theorem card_filter_edgeRestrict_le [∀ i, DecidableEq (α i)] (H : PartiteHypergraph k V)
    (J : Finset (Fin k)) (S : ∀ j : J, α j.1) :
    #(H.edges.filter fun e ↦ edgeRestrict J e = S) ≤ #(tupleSet V Jᶜ) := by
  refine Finset.card_le_card_of_injOn (fun e ↦ edgeRestrict Jᶜ e)
    (fun e he ↦ Finset.mem_coe.mpr
      (H.edgeRestrict_mem_tupleSet (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1 Jᶜ)) ?_
  intro e₁ he₁ e₂ he₂ hrest
  rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
  funext i
  by_cases hi : i ∈ J
  · exact congrFun (he₁.2.trans he₂.2.symm) ⟨i, hi⟩
  · exact congrFun hrest ⟨i, Finset.mem_compl.mpr hi⟩

/-- Total number of hyperedges `e ∈ H.edges` of colour `ℓ` under `ϕ`. -/
noncomputable def colorCount (H : PartiteHypergraph k V) (ϕ : (∀ i : Fin k, α i) → C)
    (ℓ : C) : ℕ := {e ∈ (H.edges : Set (∀ i : Fin k, α i)) | ϕ e = ℓ}.ncard
/-- Definitional unfolding of `colorCount`. -/
lemma colorCount_def (H : PartiteHypergraph k V) (ϕ : (∀ i : Fin k, α i) → C) (ℓ : C) :
    H.colorCount ϕ ℓ = {e ∈ (H.edges : Set (∀ i : Fin k, α i)) | ϕ e = ℓ}.ncard := by rfl
/-- `Finset.filter` characterization of `colorCount`. -/
@[simp] theorem colorCount_eq_card_filter [DecidableEq C] (H : PartiteHypergraph k V)
    (ϕ : (∀ i : Fin k, α i) → C) (ℓ : C) :
    H.colorCount ϕ ℓ = #(H.edges.filter fun e ↦ ϕ e = ℓ) := by
  have h : ((H.edges.filter fun e ↦ ϕ e = ℓ : Finset _) : Set _) =
      {e ∈ (H.edges : Set _) | ϕ e = ℓ} := by
    ext
    simp
  rw [colorCount_def, ← h, Set.ncard_coe_finset]
/-- `H.colorCount ϕ ℓ ≤ #H.edges`. -/
theorem colorCount_le_card_edges (H : PartiteHypergraph k V) (ϕ : (∀ i : Fin k, α i) → C)
    (ℓ : C) : H.colorCount ϕ ℓ ≤ #H.edges := by
  classical
  rw [H.colorCount_eq_card_filter]
  exact Finset.card_filter_le _ _

/-- Number of hyperedges `e ∈ H.edges` with `edgeRestrict J e = S` and `ϕ e = ℓ`. -/
noncomputable def colorExtensionCount (H : PartiteHypergraph k V) (J : Finset (Fin k))
    (S : ∀ j : J, α j.1) (ϕ : (∀ i : Fin k, α i) → C) (ℓ : C) : ℕ :=
  {e ∈ (H.edges : Set (∀ i : Fin k, α i)) | edgeRestrict J e = S ∧ ϕ e = ℓ}.ncard
/-- Definitional unfolding of `colorExtensionCount`. -/
lemma colorExtensionCount_def (H : PartiteHypergraph k V) (J : Finset (Fin k))
    (S : ∀ j : J, α j.1) (ϕ : (∀ i : Fin k, α i) → C) (ℓ : C) :
    H.colorExtensionCount J S ϕ ℓ =
      {e ∈ (H.edges : Set (∀ i : Fin k, α i)) | edgeRestrict J e = S ∧ ϕ e = ℓ}.ncard := by rfl
/-- `Finset.filter` characterization of `colorExtensionCount`. -/
@[simp] theorem colorExtensionCount_eq_card_filter [∀ i, DecidableEq (α i)] [DecidableEq C]
    (H : PartiteHypergraph k V) (J : Finset (Fin k)) (S : ∀ j : J, α j.1)
    (ϕ : (∀ i : Fin k, α i) → C) (ℓ : C) :
    H.colorExtensionCount J S ϕ ℓ = #(H.edges.filter fun e ↦ edgeRestrict J e = S ∧ ϕ e = ℓ) := by
  have h : ((H.edges.filter fun e ↦ edgeRestrict J e = S ∧ ϕ e = ℓ : Finset _) : Set _) =
      {e ∈ (H.edges : Set _) | edgeRestrict J e = S ∧ ϕ e = ℓ} := by
    ext
    simp
  rw [colorExtensionCount_def, ← h, Set.ncard_coe_finset]

/-- `H.colorExtensionCount J S ϕ ℓ ≤ #(tupleSet V Jᶜ)`. -/
theorem colorExtensionCount_le_card_tupleSet_compl (H : PartiteHypergraph k V)
    (J : Finset (Fin k)) (S : ∀ j : J, α j.1) (ϕ : (∀ i : Fin k, α i) → C) (ℓ : C) :
    H.colorExtensionCount J S ϕ ℓ ≤ #(tupleSet V Jᶜ) := by
  classical
  rw [H.colorExtensionCount_eq_card_filter]
  refine (Finset.card_le_card fun e he ↦ ?_).trans (H.card_filter_edgeRestrict_le J S)
  rw [Finset.mem_filter] at he ⊢
  exact ⟨he.1, he.2.1⟩

/-- For `J = ∅`, `H.colorExtensionCount ∅ S ϕ ℓ = H.colorCount ϕ ℓ`. -/
@[simp] theorem colorExtensionCount_empty (H : PartiteHypergraph k V)
    (S : ∀ j : (∅ : Finset (Fin k)), α j.1) (ϕ : (∀ i : Fin k, α i) → C) (ℓ : C) :
    H.colorExtensionCount ∅ S ϕ ℓ = H.colorCount ϕ ℓ := by
  rw [colorExtensionCount_def, colorCount_def]
  congr 1
  ext e
  simp [Subsingleton.elim (edgeRestrict ∅ e) S]

/-- Ambient colouring `ϕ` is `$(\delta, J)$-bounded` on `H` if all but at most `δ * |V_J|` tuples
`S ∈ V_J` satisfy `H.colorExtensionCount J S ϕ ℓ ≤ δ * |V_{[k] \setminus J}|` for every `ℓ`. -/
def IsDeltaJBoundedOn (H : PartiteHypergraph k V) (δ : ℝ) (J : Finset (Fin k))
    (ϕ : (∀ i : Fin k, α i) → C) : Prop :=
  (({S ∈ (tupleSet V J : Set (∀ j : J, α j.1)) |
      ¬ ∀ ℓ : C,
        (H.colorExtensionCount J S ϕ ℓ : ℝ) ≤ δ * (#(tupleSet V Jᶜ) : ℝ)}.ncard : ℝ) ≤
    δ * (#(tupleSet V J) : ℝ))
/-- Definitional unfolding of `IsDeltaJBoundedOn`. -/
lemma isDeltaJBoundedOn_def (H : PartiteHypergraph k V) (δ : ℝ) (J : Finset (Fin k))
    (ϕ : (∀ i : Fin k, α i) → C) :
    H.IsDeltaJBoundedOn δ J ϕ =
      (({S ∈ (tupleSet V J : Set (∀ j : J, α j.1)) |
          ¬ ∀ ℓ : C, (H.colorExtensionCount J S ϕ ℓ : ℝ) ≤
            δ * (#(tupleSet V Jᶜ) : ℝ)}.ncard : ℝ) ≤ δ * (#(tupleSet V J) : ℝ)) := by rfl
/-- Unfolding characterization of `IsDeltaJBoundedOn`. -/
lemma isDeltaJBoundedOn_iff {H : PartiteHypergraph k V} {δ : ℝ} {J : Finset (Fin k)}
    {ϕ : (∀ i : Fin k, α i) → C} :
    H.IsDeltaJBoundedOn δ J ϕ ↔
      (({S ∈ (tupleSet V J : Set (∀ j : J, α j.1)) |
          ¬ ∀ ℓ : C, (H.colorExtensionCount J S ϕ ℓ : ℝ) ≤
            δ * (#(tupleSet V Jᶜ) : ℝ)}.ncard : ℝ) ≤ δ * (#(tupleSet V J) : ℝ)) := by rfl

/-- Edge-set colouring `ϕ : H.edges → C` is `$(\delta, J)$-bounded` on `H`. -/
def IsDeltaJBounded (H : PartiteHypergraph k V) (δ : ℝ) (J : Finset (Fin k))
    (ϕ : H.edges → C) : Prop :=
  (({S ∈ (tupleSet V J : Set (∀ j : J, α j.1)) |
      ¬ ∀ ℓ : C, ({e : H.edges | edgeRestrict J e.1 = S ∧ ϕ e = ℓ}.ncard : ℝ) ≤
        δ * (#(tupleSet V Jᶜ) : ℝ)}.ncard : ℝ) ≤ δ * (#(tupleSet V J) : ℝ))
/-- Definitional unfolding of `IsDeltaJBounded`. -/
lemma isDeltaJBounded_def (H : PartiteHypergraph k V) (δ : ℝ) (J : Finset (Fin k))
    (ϕ : H.edges → C) :
    H.IsDeltaJBounded δ J ϕ =
      (({S ∈ (tupleSet V J : Set (∀ j : J, α j.1)) |
          ¬ ∀ ℓ : C, ({e : H.edges | edgeRestrict J e.1 = S ∧ ϕ e = ℓ}.ncard : ℝ) ≤
            δ * (#(tupleSet V Jᶜ) : ℝ)}.ncard : ℝ) ≤ δ * (#(tupleSet V J) : ℝ)) := by rfl
/-- Unfolding characterization of `IsDeltaJBounded`. -/
lemma isDeltaJBounded_iff {H : PartiteHypergraph k V} {δ : ℝ} {J : Finset (Fin k)}
    {ϕ : H.edges → C} :
    H.IsDeltaJBounded δ J ϕ ↔
      (({S ∈ (tupleSet V J : Set (∀ j : J, α j.1)) |
          ¬ ∀ ℓ : C, ({e : H.edges | edgeRestrict J e.1 = S ∧ ϕ e = ℓ}.ncard : ℝ) ≤
            δ * (#(tupleSet V Jᶜ) : ℝ)}.ncard : ℝ) ≤ δ * (#(tupleSet V J) : ℝ)) := by rfl

/-- Ambient colouring `ϕ` is `$(\delta, j)$-bounded` if `(δ, J)`-bounded for all `#J = j`. -/
def IsDeltajBoundedOn (H : PartiteHypergraph k V) (δ : ℝ) (j : ℕ)
    (ϕ : (∀ i : Fin k, α i) → C) : Prop :=
  ∀ J : Finset (Fin k), #J = j → H.IsDeltaJBoundedOn δ J ϕ
/-- Definitional unfolding of `IsDeltajBoundedOn`. -/
lemma isDeltajBoundedOn_def (H : PartiteHypergraph k V) (δ : ℝ) (j : ℕ)
    (ϕ : (∀ i : Fin k, α i) → C) :
    H.IsDeltajBoundedOn δ j ϕ = ∀ J : Finset (Fin k), #J = j → H.IsDeltaJBoundedOn δ J ϕ := by rfl
/-- Unfolding characterization of `IsDeltajBoundedOn`. -/
lemma isDeltajBoundedOn_iff {H : PartiteHypergraph k V} {δ : ℝ} {j : ℕ}
    {ϕ : (∀ i : Fin k, α i) → C} :
    H.IsDeltajBoundedOn δ j ϕ ↔ ∀ J : Finset (Fin k), #J = j → H.IsDeltaJBoundedOn δ J ϕ := by rfl

/-- Edge-set colouring `ϕ : H.edges → C` is `$(\delta, j)$-bounded` on `H`. -/
def IsDeltajBounded (H : PartiteHypergraph k V) (δ : ℝ) (j : ℕ) (ϕ : H.edges → C) : Prop :=
  ∀ J : Finset (Fin k), #J = j → H.IsDeltaJBounded δ J ϕ
/-- Unfolding characterization of `IsDeltajBounded`. -/
lemma isDeltajBounded_iff {H : PartiteHypergraph k V} {δ : ℝ} {j : ℕ}
    {ϕ : H.edges → C} :
    H.IsDeltajBounded δ j ϕ ↔ ∀ J : Finset (Fin k), #J = j → H.IsDeltaJBounded δ J ϕ := by rfl

/-- Ambient colouring `ϕ` is `$\boldsymbol{\delta}$-bounded` for `δ : Fin k → ℝ` if
`(δ j, j)`-bounded for every `j : Fin k`. -/
def IsBoundedColoringOn (H : PartiteHypergraph k V) (δ : Fin k → ℝ)
    (ϕ : (∀ i : Fin k, α i) → C) : Prop :=
  ∀ j : Fin k, H.IsDeltajBoundedOn (δ j) j.1 ϕ
/-- Definitional unfolding of `IsBoundedColoringOn`. -/
lemma isBoundedColoringOn_def (H : PartiteHypergraph k V) (δ : Fin k → ℝ)
    (ϕ : (∀ i : Fin k, α i) → C) :
    H.IsBoundedColoringOn δ ϕ = ∀ j : Fin k, H.IsDeltajBoundedOn (δ j) j.1 ϕ := by rfl
/-- Unfolding characterization of `IsBoundedColoringOn`. -/
lemma isBoundedColoringOn_iff {H : PartiteHypergraph k V} {δ : Fin k → ℝ}
    {ϕ : (∀ i : Fin k, α i) → C} :
    H.IsBoundedColoringOn δ ϕ ↔ ∀ j : Fin k, H.IsDeltajBoundedOn (δ j) j.1 ϕ := by rfl

/-- Elimination of `IsBoundedColoringOn` at any proper subset `J ≠ Finset.univ`. -/
theorem IsBoundedColoringOn.isDeltaJBoundedOn {H : PartiteHypergraph k V} {δ : Fin k → ℝ}
    {ϕ : (∀ i : Fin k, α i) → C} (hbdd : H.IsBoundedColoringOn δ ϕ)
    {J : Finset (Fin k)} (hJ : J ≠ Finset.univ) :
    H.IsDeltaJBoundedOn (δ ⟨#J, lt_of_le_of_ne
      ((Finset.card_le_univ J).trans_eq (Fintype.card_fin k))
      (fun heq ↦ hJ (Finset.eq_univ_of_card J (heq.trans (Fintype.card_fin k).symm)))⟩) J ϕ :=
  hbdd ⟨#J, _⟩ J rfl

/-- Edge-set colouring `ϕ : H.edges → C` is `$\boldsymbol{\delta}$-bounded` on `H`. -/
def IsBoundedColoring (H : PartiteHypergraph k V) (δ : Fin k → ℝ) (ϕ : H.edges → C) : Prop :=
  ∀ j : Fin k, H.IsDeltajBounded (δ j) j.1 ϕ
/-- Definitional unfolding of `IsBoundedColoring`. -/
lemma isBoundedColoring_def (H : PartiteHypergraph k V) (δ : Fin k → ℝ) (ϕ : H.edges → C) :
    H.IsBoundedColoring δ ϕ = ∀ j : Fin k, H.IsDeltajBounded (δ j) j.1 ϕ := by rfl
/-- Unfolding characterization of `IsBoundedColoring`. -/
lemma isBoundedColoring_iff {H : PartiteHypergraph k V} {δ : Fin k → ℝ}
    {ϕ : H.edges → C} :
    H.IsBoundedColoring δ ϕ ↔ ∀ j : Fin k, H.IsDeltajBounded (δ j) j.1 ϕ := by rfl

private lemma subtype_extension_ncard_eq (H : PartiteHypergraph k V) (J : Finset (Fin k))
    (S : ∀ j : J, α j.1) (ϕ : (∀ i : Fin k, α i) → C) (ℓ : C) :
    {e : H.edges | edgeRestrict J e.1 = S ∧ ϕ e.1 = ℓ}.ncard =
      H.colorExtensionCount J S ϕ ℓ := by
  rw [colorExtensionCount_def]
  have himg : Subtype.val '' {e : H.edges | edgeRestrict J e.1 = S ∧ ϕ e.1 = ℓ} =
      {e ∈ (H.edges : Set (∀ i : Fin k, α i)) | edgeRestrict J e = S ∧ ϕ e = ℓ} := by
    ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Finset.mem_coe]
    exact ⟨fun ⟨_, he, hP, rfl⟩ ↦ ⟨he, hP⟩, fun ⟨he, hP⟩ ↦ ⟨e, he, hP, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Congruence of `colorExtensionCount` for colourings agreeing on `H.edges`. -/
theorem colorExtensionCount_congr (H : PartiteHypergraph k V) {J : Finset (Fin k)}
    {S : ∀ j : J, α j.1} {ϕ₁ ϕ₂ : (∀ i : Fin k, α i) → C} {ℓ : C}
    (heq : ∀ e ∈ H.edges, ϕ₁ e = ϕ₂ e) :
    H.colorExtensionCount J S ϕ₁ ℓ = H.colorExtensionCount J S ϕ₂ ℓ := by
  rw [colorExtensionCount_def, colorExtensionCount_def]
  congr 1
  ext e
  exact and_congr_right fun he ↦ and_congr_right fun _ ↦ by rw [heq e he]

/-- Congruence of `IsDeltaJBoundedOn` for colourings agreeing on `H.edges`. -/
theorem IsDeltaJBoundedOn.congr {H : PartiteHypergraph k V} {δ : ℝ} {J : Finset (Fin k)}
    {ϕ₁ ϕ₂ : (∀ i : Fin k, α i) → C} (h : H.IsDeltaJBoundedOn δ J ϕ₁)
    (heq : ∀ e ∈ H.edges, ϕ₁ e = ϕ₂ e) : H.IsDeltaJBoundedOn δ J ϕ₂ := by
  rw [isDeltaJBoundedOn_def] at h ⊢
  simpa only [H.colorExtensionCount_congr heq] using h

/-- Equivalence between `IsDeltaJBounded` on `fun e : H.edges ↦ ϕ e.1` and `IsDeltaJBoundedOn`. -/
@[simp] theorem isDeltaJBounded_restrict_iff (H : PartiteHypergraph k V) (δ : ℝ)
    (J : Finset (Fin k)) (ϕ : (∀ i : Fin k, α i) → C) :
    H.IsDeltaJBounded δ J (fun e : H.edges ↦ ϕ e.1) ↔ H.IsDeltaJBoundedOn δ J ϕ := by
  simp only [isDeltaJBounded_def, isDeltaJBoundedOn_def, subtype_extension_ncard_eq]
/-- Equivalence between `IsDeltajBounded` on the restriction and `IsDeltajBoundedOn`. -/
@[simp] theorem isDeltajBounded_restrict_iff (H : PartiteHypergraph k V) (δ : ℝ) (j : ℕ)
    (ϕ : (∀ i : Fin k, α i) → C) :
    H.IsDeltajBounded δ j (fun e : H.edges ↦ ϕ e.1) ↔ H.IsDeltajBoundedOn δ j ϕ := by
  simp only [isDeltajBounded_iff, isDeltajBoundedOn_iff, isDeltaJBounded_restrict_iff]
/-- Equivalence between `IsBoundedColoring` on the restriction and `IsBoundedColoringOn`. -/
@[simp] theorem isBoundedColoring_restrict_iff (H : PartiteHypergraph k V) (δ : Fin k → ℝ)
    (ϕ : (∀ i : Fin k, α i) → C) :
    H.IsBoundedColoring δ (fun e : H.edges ↦ ϕ e.1) ↔ H.IsBoundedColoringOn δ ϕ := by
  simp only [isBoundedColoring_iff, isBoundedColoringOn_iff, isDeltajBounded_restrict_iff]

/-- Equivalence between `IsDeltaJBoundedOn` on `H.extendColoring ϕ` and `IsDeltaJBounded`. -/
@[simp] theorem isDeltaJBoundedOn_extendColoring_iff [Inhabited C] (H : PartiteHypergraph k V)
    (δ : ℝ) (J : Finset (Fin k)) (ϕ : H.edges → C) :
    H.IsDeltaJBoundedOn δ J (H.extendColoring ϕ) ↔ H.IsDeltaJBounded δ J ϕ := by
  rw [← H.isDeltaJBounded_restrict_iff]
  have hf : (fun e : H.edges ↦ H.extendColoring ϕ e.1) = ϕ :=
    funext fun e ↦ H.extendColoring_of_mem ϕ e.2
  rw [hf]
/-- Equivalence between `IsBoundedColoringOn` on `H.extendColoring ϕ` and `IsBoundedColoring`. -/
@[simp] theorem isBoundedColoringOn_extendColoring_iff [Inhabited C] (H : PartiteHypergraph k V)
    (δ : Fin k → ℝ) (ϕ : H.edges → C) :
    H.IsBoundedColoringOn δ (H.extendColoring ϕ) ↔ H.IsBoundedColoring δ ϕ := by
  simp only [isBoundedColoringOn_iff, isDeltajBoundedOn_iff, isDeltaJBoundedOn_extendColoring_iff,
    isBoundedColoring_iff, isDeltajBounded_iff]

/-- Monotonicity of `IsDeltaJBoundedOn` in `δ`. -/
theorem IsDeltaJBoundedOn.mono_delta {H : PartiteHypergraph k V} {δ₁ δ₂ : ℝ}
    {J : Finset (Fin k)} {ϕ : (∀ i : Fin k, α i) → C}
    (h : H.IsDeltaJBoundedOn δ₁ J ϕ) (hδ : δ₁ ≤ δ₂) : H.IsDeltaJBoundedOn δ₂ J ϕ := by
  rw [isDeltaJBoundedOn_def] at h ⊢
  have hsub : {S ∈ (tupleSet V J : Set _) |
        ¬ ∀ ℓ : C, (H.colorExtensionCount J S ϕ ℓ : ℝ) ≤ δ₂ * (#(tupleSet V Jᶜ) : ℝ)} ⊆
      {S ∈ (tupleSet V J : Set _) |
        ¬ ∀ ℓ : C, (H.colorExtensionCount J S ϕ ℓ : ℝ) ≤ δ₁ * (#(tupleSet V Jᶜ) : ℝ)} :=
    fun _ ⟨hS, hnot⟩ ↦ ⟨hS, fun hle ↦ hnot fun ℓ ↦
      (hle ℓ).trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))⟩
  have hfin : {S ∈ (tupleSet V J : Set _) |
      ¬ ∀ ℓ : C, (H.colorExtensionCount J S ϕ ℓ : ℝ) ≤ δ₁ * (#(tupleSet V Jᶜ) : ℝ)}.Finite :=
    (Finset.finite_toSet _).subset fun _ hx ↦ hx.1
  have hnc : ({S ∈ (tupleSet V J : Set _) |
        ¬ ∀ ℓ : C, (H.colorExtensionCount J S ϕ ℓ : ℝ) ≤
          δ₂ * (#(tupleSet V Jᶜ) : ℝ)}.ncard : ℝ) ≤
      ({S ∈ (tupleSet V J : Set _) |
        ¬ ∀ ℓ : C, (H.colorExtensionCount J S ϕ ℓ : ℝ) ≤
          δ₁ * (#(tupleSet V Jᶜ) : ℝ)}.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  exact hnc.trans (h.trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)))

/-- Exact characterization of `(δ₀, ∅)`-boundedness: for `δ₀ ≥ 0`, `ϕ` is `(δ₀, ∅)`-bounded on `H`
iff no colour appears more than `δ₀ * ∏ i, #(V i)` times in `H.edges`. -/
theorem isDeltaJBoundedOn_empty_iff (H : PartiteHypergraph k V) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (ϕ : (∀ i : Fin k, α i) → C) :
    H.IsDeltaJBoundedOn δ₀ ∅ ϕ ↔
      ∀ ℓ : C, (H.colorCount ϕ ℓ : ℝ) ≤ δ₀ * ∏ i : Fin k, (#(V i) : ℝ) := by
  let S₀ : ∀ j : (∅ : Finset (Fin k)), α j.1 := fun j ↦ False.elim (Finset.notMem_empty j.1 j.2)
  have hS₀_mem : S₀ ∈ tupleSet V ∅ :=
    mem_tupleSet_iff.mpr fun j ↦ False.elim (Finset.notMem_empty j.1 j.2)
  have hcompl : (#(tupleSet V (∅ : Finset (Fin k))ᶜ) : ℝ) = ∏ i : Fin k, (#(V i) : ℝ) := by
    rw [card_tupleSet, Finset.compl_empty, Nat.cast_prod]
  rw [isDeltaJBoundedOn_def, card_tupleSet_empty, Nat.cast_one, mul_one, hcompl]
  let B : Set (∀ j : (∅ : Finset (Fin k)), α j.1) :=
    {S ∈ (tupleSet V ∅ : Set _) |
      ¬ ∀ ℓ : C, (H.colorExtensionCount ∅ S ϕ ℓ : ℝ) ≤ δ₀ * ∏ i : Fin k, (#(V i) : ℝ)}
  change (B.ncard : ℝ) ≤ δ₀ ↔ _
  refine ⟨fun hle ℓ ↦ ?_, fun hgood ↦ ?_⟩
  · rcases lt_or_ge δ₀ 1 with hlt1 | hge1
    · have hlt_nat : B.ncard < 1 := by exact_mod_cast hle.trans_lt hlt1
      have hB_fin : B.Finite := (Finset.finite_toSet _).subset fun _ hx ↦ hx.1
      have hB_empty : B = ∅ := (Set.ncard_eq_zero (s := B) hB_fin).mp (by omega)
      have hnotMem : S₀ ∉ B := by simp [hB_empty]
      have hgood : ∀ ℓ' : C,
          (H.colorExtensionCount ∅ S₀ ϕ ℓ' : ℝ) ≤ δ₀ * ∏ i : Fin k, (#(V i) : ℝ) := by
        by_contra hbad
        exact hnotMem ⟨hS₀_mem, hbad⟩
      simpa using hgood ℓ
    · calc (H.colorCount ϕ ℓ : ℝ)
          ≤ (#H.edges : ℝ) := by exact_mod_cast H.colorCount_le_card_edges ϕ ℓ
        _ ≤ 1 * ∏ i : Fin k, (#(V i) : ℝ) := by
            rw [one_mul, ← Nat.cast_prod]
            exact_mod_cast H.card_edges_le
        _ ≤ δ₀ * ∏ i : Fin k, (#(V i) : ℝ) :=
            mul_le_mul_of_nonneg_right hge1 (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  · have hB_empty : B = ∅ := by
      ext S
      simp only [B, Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro _ ℓ
      simpa using hgood ℓ
    rw [hB_empty, Set.ncard_empty, Nat.cast_zero]
    exact hδ₀

/-- Witness extraction when `ϕ` is not `(δ, J)`-bounded: there exist `U_J ⊆ tupleSet V J` of size
strictly greater than `δ * #(tupleSet V J)` and `ℓ : (∀ j : J, α j.1) → C` such that each `S ∈ U_J`
has strictly more than `δ * #(tupleSet V Jᶜ)` extensions of colour `ℓ S`. -/
theorem exists_heavy_tuples_of_not_isDeltaJBoundedOn [Nonempty C] (H : PartiteHypergraph k V)
    {δ : ℝ} {J : Finset (Fin k)} {ϕ : (∀ i : Fin k, α i) → C}
    (hnot : ¬ H.IsDeltaJBoundedOn δ J ϕ) :
    ∃ (U_J : Finset (∀ j : J, α j.1)) (ℓ : (∀ j : J, α j.1) → C),
      U_J ⊆ tupleSet V J ∧ δ * (#(tupleSet V J) : ℝ) < (#U_J : ℝ) ∧
        ∀ S ∈ U_J, δ * (#(tupleSet V Jᶜ) : ℝ) < (H.colorExtensionCount J S ϕ (ℓ S) : ℝ) := by
  classical
  rw [isDeltaJBoundedOn_def, not_le] at hnot
  let P (S : ∀ j : J, α j.1) : Prop :=
    ∃ c : C, δ * (#(tupleSet V Jᶜ) : ℝ) < (H.colorExtensionCount J S ϕ c : ℝ)
  let U_J : Finset (∀ j : J, α j.1) := (tupleSet V J).filter P
  have hcoe : (U_J : Set _) = {S ∈ (tupleSet V J : Set _) |
      ¬ ∀ c : C, (H.colorExtensionCount J S ϕ c : ℝ) ≤ δ * (#(tupleSet V Jᶜ) : ℝ)} := by
    ext S
    simp only [U_J, P, Finset.coe_filter, Finset.mem_coe, not_forall, not_le]
  let c₀ : C := Classical.arbitrary C
  let ℓ : (∀ j : J, α j.1) → C := fun S ↦ if hS : P S then hS.choose else c₀
  refine ⟨U_J, ℓ, Finset.filter_subset _ _, ?_, fun S hS ↦ ?_⟩
  · rw [← Set.ncard_coe_finset U_J, hcoe]
    exact hnot
  · have hPS : P S := (Finset.mem_filter.mp hS).2
    have hℓ : ℓ S = hPS.choose := by
      dsimp only [ℓ]
      split_ifs
      rfl
    rw [hℓ]
    exact hPS.choose_spec

end PartiteHypergraph

end BoundedColorings

end Papers.arxiv_2411_16218
