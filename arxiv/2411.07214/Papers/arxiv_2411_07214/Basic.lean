module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor

import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Hypergraph Invariants, Embeddings, and Unified Index Basics

Formalizes Section 2 and the foundational definitions of Section 3 of R. Vishnupriya and
R. Rajkumar, "New matrices for spectral hypergraph theory, I" (`arXiv:2411.07214v1`), over the
edge-indexed finite multi-hypergraph carrier `MultiHypergraph V E`:

1. **Hypergraph invariants and constructions (Section 2)**:
   nonempty subset powerset $\mathcal{P}^*(S)$, nonempty-edge predicate, rank $\mathrm{rank}(H)$,
   included edges and $\partial(H)$, distinct edge support $E^*(H)$, edge multiplicity $m(S)$,
   loops, loopless / multiple-edge-free / simple / complete hypergraphs, minimum and maximum
   vertex degrees $\delta(H)$ and $\Delta(H)$, vertex deletion $H \setminus T$, and the canonical
   embedding `ofSimpleGraph` of a finite `SimpleGraph V` into `MultiHypergraph V (Sym2 V)`.
2. **Unordered 2-partitions and unified index (Section 3)**:
   unordered $2$-partitions $\tau(S)$, the unified index set $I(H)$, $e$-index $k = |I(H)|$,
   singleton embeddings, induced-subhypergraph index embeddings, and part adjacency
   `PartAdjMult` / `PartAdj`.

All results are proved in Lean with standard axioms.

## Main declarations

- Section 2 (`Part1.tex`, lines 68--107): `nonemptySubsets`, `HasNonemptyEdges`, `maxRank`,
  `IsIncludedEdge`, `HasNoIncludedEdges`, `includedEdgesGeTwo`, `includedEdgeCount`,
  `distinctEdges`, `edgeMult`, `IsLoop`, `IsLoopless`, `HasNoMultipleEdges`, `IsSimple`,
  `IsCompleteHypergraph`, `minDegree`, `maxDegree`, `deleteVerts`, `deleteVert`, `ofSimpleGraph`.
- Section 3 (`Part1.tex`, lines 116--142): `twoPartitions`, `unifiedIndex`, `eIndex`,
  `singletonIndex`, `singletonEmb`, `induceIndexEmb`, `PartAdjMult`, `PartAdj`.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`):
  - Section 2 (`\label{sec2}`, lines 68--107)
  - Section 3 (`\label{sec3}`, lines 116--142)

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset BigOperators

namespace Papers.arxiv_2411_07214

/-! ### Section 2: Hypergraph invariants and constructions -/

section Section2

variable {V E : Type*}

/-- The finite set $\mathcal{P}^*(S)$ of all nonempty subsets of a finset `S`. -/
noncomputable def nonemptySubsets (S : Finset V) : Finset (Finset V) :=
  @Finset.erase (Finset V) (Classical.decEq _) S.powerset ∅

/-- Definitional unfolding of `nonemptySubsets`. -/
lemma nonemptySubsets_def (S : Finset V) :
    nonemptySubsets S = @Finset.erase (Finset V) (Classical.decEq _) S.powerset ∅ := rfl

/-- Membership characterization of `nonemptySubsets`. -/
@[simp, grind =]
lemma mem_nonemptySubsets_iff {S A : Finset V} :
    A ∈ nonemptySubsets S ↔ A.Nonempty ∧ A ⊆ S := by
  classical
  rw [nonemptySubsets_def, Subsingleton.elim (Classical.decEq (Finset V)) inferInstance,
    Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty, and_comm]

/-- The cardinality of $\mathcal{P}^*(S)$ is `2 ^ #S - 1`. -/
@[simp, grind =]
theorem card_nonemptySubsets (S : Finset V) : #(nonemptySubsets S) = 2 ^ #S - 1 := by
  classical
  rw [nonemptySubsets_def, Subsingleton.elim (Classical.decEq (Finset V)) inferInstance,
    Finset.card_erase_of_mem (Finset.empty_mem_powerset S), Finset.card_powerset]

/-- Every active hyperedge `e ∈ H.edges` has a nonempty incident vertex set `H.inc e`. -/
def HasNonemptyEdges (H : MultiHypergraph V E) : Prop :=
  ∀ ⦃e⦄, e ∈ H.edges → (H.inc e).Nonempty

/-- Characterization of `HasNonemptyEdges`. -/
@[simp, grind =]
lemma hasNonemptyEdges_iff {H : MultiHypergraph V E} :
    HasNonemptyEdges H ↔ ∀ ⦃e⦄, e ∈ H.edges → (H.inc e).Nonempty := Iff.rfl

/-- The rank $\mathrm{rank}(H)$ of a multi-hypergraph `H`: maximum hyperedge cardinality
`#(H.inc e)` over `e ∈ H.edges`, or `0` if `H.edges` is empty. -/
noncomputable def maxRank (H : MultiHypergraph V E) : ℕ :=
  H.edges.sup fun e ↦ #(H.inc e)

/-- Definitional unfolding of `maxRank`. -/
lemma maxRank_def (H : MultiHypergraph V E) :
    maxRank H = H.edges.sup fun e ↦ #(H.inc e) := rfl

/-- Every active hyperedge of `H` has cardinality at most `maxRank H`. -/
lemma card_inc_le_maxRank {H : MultiHypergraph V E} {e : E} (he : e ∈ H.edges) :
    #(H.inc e) ≤ maxRank H :=
  Finset.le_sup (f := fun e ↦ #(H.inc e)) he

/-- Under `HasNonemptyEdges H`, `maxRank H = 0` if and only if `H.edges = ∅`. -/
theorem maxRank_eq_zero_iff {H : MultiHypergraph V E} (hH : HasNonemptyEdges H) :
    maxRank H = 0 ↔ H.edges = ∅ := by
  refine ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_, fun h ↦ by simp [maxRank, h]⟩
  have hle := card_inc_le_maxRank he
  rw [h, Nat.le_zero, Finset.card_eq_zero] at hle
  exact (hH he).ne_empty hle

/-- Whenever `H.edges` is nonempty, `maxRank H` is attained by some active hyperedge `e ∈ H.edges`.
-/
theorem exists_card_inc_eq_maxRank {H : MultiHypergraph V E} (he : H.edges.Nonempty) :
    ∃ e ∈ H.edges, #(H.inc e) = maxRank H := by
  obtain ⟨e, he_mem, hmax⟩ := Finset.exists_mem_eq_sup H.edges he fun e ↦ #(H.inc e)
  exact ⟨e, he_mem, hmax.symm⟩

/-- An active hyperedge `e ∈ H.edges` is *included* if there exists an active hyperedge
`e' ∈ H.edges` strictly containing `H.inc e` (`H.inc e ⊂ H.inc e'`). -/
def IsIncludedEdge (H : MultiHypergraph V E) (e : E) : Prop :=
  e ∈ H.edges ∧ ∃ e' ∈ H.edges, H.inc e ⊂ H.inc e'

/-- Characterization of `IsIncludedEdge`. -/
@[simp, grind =]
lemma isIncludedEdge_iff {H : MultiHypergraph V E} {e : E} :
    IsIncludedEdge H e ↔ e ∈ H.edges ∧ ∃ e' ∈ H.edges, H.inc e ⊂ H.inc e' := Iff.rfl

/-- `H` has *no included edges* if no active hyperedge is strictly contained in another. -/
def HasNoIncludedEdges (H : MultiHypergraph V E) : Prop :=
  ¬ ∃ e, IsIncludedEdge H e

/-- Characterization of `HasNoIncludedEdges`. -/
@[simp, grind =]
lemma hasNoIncludedEdges_iff {H : MultiHypergraph V E} :
    HasNoIncludedEdges H ↔ ∀ ⦃e⦄, e ∈ H.edges → ∀ ⦃e'⦄, e' ∈ H.edges → ¬ H.inc e ⊂ H.inc e' := by
  simp [HasNoIncludedEdges, IsIncludedEdge]

/-- The finset of active included hyperedge indices of `H` having cardinality at least `2`. -/
noncomputable def includedEdgesGeTwo (H : MultiHypergraph V E) : Finset E :=
  @Finset.filter E (fun e ↦ 2 ≤ #(H.inc e) ∧ ∃ e' ∈ H.edges, H.inc e ⊂ H.inc e')
    (Classical.decPred _) H.edges

/-- Definitional unfolding of `includedEdgesGeTwo`. -/
lemma includedEdgesGeTwo_def (H : MultiHypergraph V E) :
    includedEdgesGeTwo H =
      @Finset.filter E (fun e ↦ 2 ≤ #(H.inc e) ∧ ∃ e' ∈ H.edges, H.inc e ⊂ H.inc e')
        (Classical.decPred _) H.edges := rfl

/-- Membership characterization of `includedEdgesGeTwo`. -/
@[simp, grind =]
lemma mem_includedEdgesGeTwo_iff {H : MultiHypergraph V E} {e : E} :
    e ∈ includedEdgesGeTwo H ↔
      e ∈ H.edges ∧ 2 ≤ #(H.inc e) ∧ ∃ e' ∈ H.edges, H.inc e ⊂ H.inc e' := by
  classical
  rw [includedEdgesGeTwo_def]
  exact @Finset.mem_filter E _ (Classical.decPred _) H.edges e

/-- The count $\partial(H)$ of active included hyperedge indices of cardinality at least `2`. -/
noncomputable def includedEdgeCount (H : MultiHypergraph V E) : ℕ :=
  #(includedEdgesGeTwo H)

/-- Definitional unfolding of `includedEdgeCount`. -/
lemma includedEdgeCount_def (H : MultiHypergraph V E) :
    includedEdgeCount H = #(includedEdgesGeTwo H) := rfl

/-- If `H` has no included edges, then `includedEdgeCount H = 0`. -/
@[grind =]
theorem includedEdgeCount_eq_zero_of_hasNoIncludedEdges {H : MultiHypergraph V E}
    (h : HasNoIncludedEdges H) : includedEdgeCount H = 0 := by
  rw [includedEdgeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rcases mem_includedEdgesGeTwo_iff.mp he with ⟨heH, _, e', he'H, hsub⟩
  exact h ⟨e, heH, e', he'H, hsub⟩

/-- The support $E^*(H)$ of distinct vertex-incidence sets realized by active hyperedges of `H`. -/
noncomputable def distinctEdges (H : MultiHypergraph V E) : Finset (Finset V) :=
  @Finset.image E (Finset V) (Classical.decEq _) H.inc H.edges

/-- Definitional unfolding of `distinctEdges`. -/
lemma distinctEdges_def (H : MultiHypergraph V E) :
    distinctEdges H = @Finset.image E (Finset V) (Classical.decEq _) H.inc H.edges := rfl

/-- Membership characterization of `distinctEdges`. -/
@[simp, grind =]
lemma mem_distinctEdges_iff {H : MultiHypergraph V E} {S : Finset V} :
    S ∈ distinctEdges H ↔ ∃ e ∈ H.edges, H.inc e = S := by
  classical
  rw [distinctEdges_def]
  exact @Finset.mem_image E (Finset V) (Classical.decEq _) H.inc H.edges S

/-- The multiplicity $m(S)$ of a vertex subset `S` as a hyperedge in `H`. -/
noncomputable def edgeMult (H : MultiHypergraph V E) (S : Finset V) : ℕ :=
  #(@Finset.filter E (fun e ↦ H.inc e = S) (Classical.decPred _) H.edges)

/-- Definitional unfolding of `edgeMult`. -/
lemma edgeMult_def (H : MultiHypergraph V E) (S : Finset V) :
    edgeMult H S =
      #(@Finset.filter E (fun e ↦ H.inc e = S) (Classical.decPred _) H.edges) := rfl

/-- `S` lies in `distinctEdges H` if and only if `edgeMult H S` is positive. -/
theorem mem_distinctEdges_iff_edgeMult_pos {H : MultiHypergraph V E} {S : Finset V} :
    S ∈ distinctEdges H ↔ 0 < edgeMult H S := by
  classical
  rw [mem_distinctEdges_iff, edgeMult_def, Finset.card_pos]
  refine ⟨fun ⟨e, he, hinc⟩ ↦ ⟨e, ?_⟩, fun ⟨e, he⟩ ↦ ?_⟩
  · exact (@Finset.mem_filter E _ (Classical.decPred _) H.edges e).mpr ⟨he, hinc⟩
  · exact ⟨e, (@Finset.mem_filter E _ (Classical.decPred _) H.edges e).mp he⟩

/-- If `S ∉ distinctEdges H`, then `edgeMult H S = 0`. -/
lemma edgeMult_eq_zero_of_notMem_distinctEdges {H : MultiHypergraph V E} {S : Finset V}
    (hS : S ∉ distinctEdges H) : edgeMult H S = 0 := by
  by_contra hne
  exact hS (mem_distinctEdges_iff_edgeMult_pos.mpr (Nat.pos_of_ne_zero hne))

/-- Fiberwise summation along `H.inc` converts a sum over `H.edges` depending only on `H.inc e`
into a multiplicity-weighted sum over `distinctEdges H`. -/
theorem sum_edges_eq_sum_distinctEdges_mul_edgeMult {M : Type*} [AddCommMonoid M]
    (H : MultiHypergraph V E) (f : Finset V → M) :
    ∑ e ∈ H.edges, f (H.inc e) = ∑ S ∈ distinctEdges H, edgeMult H S • f S := by
  classical
  have hfib :
      ∑ S ∈ distinctEdges H, ∑ e ∈ H.edges with H.inc e = S, f (H.inc e) =
        ∑ e ∈ H.edges, f (H.inc e) :=
    Finset.sum_fiberwise_of_maps_to (g := H.inc)
      (fun e he ↦ mem_distinctEdges_iff.mpr ⟨e, he, rfl⟩) (fun e ↦ f (H.inc e))
  rw [← hfib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hcongr : ∑ e ∈ H.edges with H.inc e = S, f (H.inc e) =
      ∑ _e ∈ @Finset.filter E (fun e ↦ H.inc e = S) (Classical.decPred _) H.edges, f S := by
    rw [Subsingleton.elim (Classical.decPred fun e ↦ H.inc e = S) inferInstance]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [(Finset.mem_filter.mp he).2]
  rw [hcongr, Finset.sum_const, edgeMult_def]

/-- An active edge `e ∈ H.edges` is a *loop* if `#(H.inc e) = 1`. -/
def IsLoop (H : MultiHypergraph V E) (e : E) : Prop :=
  e ∈ H.edges ∧ #(H.inc e) = 1

/-- `H` is *loopless* if every active hyperedge has cardinality at least `2`. -/
def IsLoopless (H : MultiHypergraph V E) : Prop :=
  ∀ ⦃e⦄, e ∈ H.edges → 2 ≤ #(H.inc e)

/-- Every loopless hypergraph has nonempty active edges. -/
lemma IsLoopless.hasNonemptyEdges {H : MultiHypergraph V E} (h : IsLoopless H) :
    HasNonemptyEdges H := fun _ he ↦
  Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h he))

/-- Under `HasNonemptyEdges H`, `IsLoopless H` is equivalent to having no loops. -/
theorem isLoopless_iff_no_loops {H : MultiHypergraph V E} (hH : HasNonemptyEdges H) :
    IsLoopless H ↔ ¬ ∃ e, IsLoop H e := by
  refine ⟨fun hl ⟨e, he, hc⟩ ↦ ?_, fun hno e he ↦ ?_⟩
  · have := hl he; omega
  · have hpos := Finset.card_pos.mpr (hH he)
    by_contra hlt
    exact hno ⟨e, he, by omega⟩

/-- `H` has *no multiple edges* if `H.inc` is injective on `H.edges`. -/
def HasNoMultipleEdges (H : MultiHypergraph V E) : Prop :=
  Set.InjOn H.inc H.edges

/-- `H` has no multiple edges if and only if every subset `S` has multiplicity at most `1`. -/
theorem hasNoMultipleEdges_iff_edgeMult_le_one {H : MultiHypergraph V E} :
    HasNoMultipleEdges H ↔ ∀ S : Finset V, edgeMult H S ≤ 1 := by
  classical
  refine ⟨fun hinj S ↦ ?_, fun hmul e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  · rw [edgeMult_def, Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    have he₁' := (@Finset.mem_filter E _ (Classical.decPred _) H.edges e₁).mp he₁
    have he₂' := (@Finset.mem_filter E _ (Classical.decPred _) H.edges e₂).mp he₂
    exact hinj he₁'.1 he₂'.1 (he₁'.2.trans he₂'.2.symm)
  · have hle := hmul (H.inc e₁)
    rw [edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance, Finset.card_le_one]
      at hle
    exact hle e₁ (Finset.mem_filter.mpr ⟨he₁, rfl⟩) e₂ (Finset.mem_filter.mpr ⟨he₂, heq.symm⟩)

/-- When `H` has no multiple edges, every `S ∈ distinctEdges H` has multiplicity `1`. -/
lemma edgeMult_eq_one_of_mem_distinctEdges {H : MultiHypergraph V E}
    (hH : HasNoMultipleEdges H) {S : Finset V} (hS : S ∈ distinctEdges H) :
    edgeMult H S = 1 := by
  have hpos := mem_distinctEdges_iff_edgeMult_pos.mp hS
  have hle := hasNoMultipleEdges_iff_edgeMult_le_one.mp hH S
  omega

/-- A multi-hypergraph `H` is *simple* if it is loopless and has no multiple edges. -/
def IsSimple (H : MultiHypergraph V E) : Prop :=
  IsLoopless H ∧ HasNoMultipleEdges H

/-- A multi-hypergraph `H` is *complete* if it has no multiple edges and realizes every nonempty
subset of `H.verts` as an edge (`E*(H) = P*(V(H))`). -/
def IsCompleteHypergraph (H : MultiHypergraph V E) : Prop :=
  HasNoMultipleEdges H ∧ distinctEdges H = nonemptySubsets H.verts

/-- The minimum vertex degree $\delta(H)$ of `H`, or `0` when `H.verts` is empty. -/
noncomputable def minDegree (H : MultiHypergraph V E) : ℕ :=
  if h : H.verts.Nonempty then H.verts.inf' h H.degree else 0

/-- The maximum vertex degree $\Delta(H)$ of `H`. -/
noncomputable def maxDegree (H : MultiHypergraph V E) : ℕ :=
  H.verts.sup H.degree

/-- Definitional unfolding of `minDegree`. -/
lemma minDegree_def (H : MultiHypergraph V E) :
    minDegree H = if h : H.verts.Nonempty then H.verts.inf' h H.degree else 0 := rfl

/-- Definitional unfolding of `maxDegree`. -/
lemma maxDegree_def (H : MultiHypergraph V E) :
    maxDegree H = H.verts.sup H.degree := rfl

/-- Every vertex `v ∈ H.verts` has degree at least `minDegree H`. -/
lemma minDegree_le_degree {H : MultiHypergraph V E} {v : V} (hv : v ∈ H.verts) :
    minDegree H ≤ H.degree v := by
  have hne : H.verts.Nonempty := ⟨v, hv⟩
  rw [minDegree_def, dite_eq_left hne]
  exact Finset.inf'_le H.degree hv

/-- When `H.verts` is nonempty, `minDegree H` is attained by some vertex `v ∈ H.verts`. -/
theorem exists_degree_eq_minDegree {H : MultiHypergraph V E} (hV : H.verts.Nonempty) :
    ∃ v ∈ H.verts, H.degree v = minDegree H := by
  obtain ⟨v, hv, hmin⟩ := Finset.exists_mem_eq_inf' hV H.degree
  exact ⟨v, hv, by rw [minDegree_def, dite_eq_left hV, hmin]⟩

/-- Every vertex `v ∈ H.verts` has degree at most `maxDegree H`. -/
lemma degree_le_maxDegree {H : MultiHypergraph V E} {v : V} (hv : v ∈ H.verts) :
    H.degree v ≤ maxDegree H :=
  Finset.le_sup (f := H.degree) hv

/-- When `H.verts` is nonempty, `maxDegree H` is attained by some vertex `v ∈ H.verts`. -/
theorem exists_degree_eq_maxDegree {H : MultiHypergraph V E} (hV : H.verts.Nonempty) :
    ∃ v ∈ H.verts, H.degree v = maxDegree H := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup H.verts hV H.degree
  exact ⟨v, hv, hmax.symm⟩

/-- Deleting a set of vertices `T` from `H` produces the subhypergraph induced on `H.verts \ T`. -/
noncomputable def deleteVerts (H : MultiHypergraph V E) (T : Finset V) : MultiHypergraph V E :=
  H.induce (@SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) H.verts T)

/-- Deleting a single vertex `u` from `H` produces the subhypergraph induced on `H.verts.erase u`.
-/
noncomputable def deleteVert (H : MultiHypergraph V E) (u : V) : MultiHypergraph V E :=
  H.induce (@Finset.erase V (Classical.decEq _) H.verts u)

/-- Definitional unfolding of `deleteVerts`. -/
lemma deleteVerts_def (H : MultiHypergraph V E) (T : Finset V) :
    deleteVerts H T =
      H.induce (@SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) H.verts T) := rfl

/-- Definitional unfolding of `deleteVert`. -/
lemma deleteVert_def (H : MultiHypergraph V E) (u : V) :
    deleteVert H u = H.induce (@Finset.erase V (Classical.decEq _) H.verts u) := rfl

@[simp, grind =]
lemma deleteVerts_verts (H : MultiHypergraph V E) (T : Finset V) :
    (deleteVerts H T).verts =
      @SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) H.verts T := by
  classical
  rw [deleteVerts_def]
  ext v
  rw [MultiHypergraph.mem_induce_verts_iff,
    Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_sdiff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

@[simp, grind =]
lemma deleteVerts_edges (H : MultiHypergraph V E) (T : Finset V) :
    (deleteVerts H T).edges =
      @Finset.filter E (fun e ↦ Disjoint (H.inc e) T) (Classical.decPred _) H.edges := by
  classical
  rw [deleteVerts_def]
  ext e
  rw [MultiHypergraph.mem_induce_edges_iff, @Finset.mem_filter E _ (Classical.decPred _) H.edges e]
  refine and_congr_right fun he ↦ ?_
  rw [Subsingleton.elim (Classical.decEq V) inferInstance, Finset.subset_sdiff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨H.inc_subset_verts he, h⟩⟩

@[grind =]
lemma deleteVerts_inc_of_mem {H : MultiHypergraph V E} {T : Finset V} {e : E}
    (he : e ∈ (deleteVerts H T).edges) : (deleteVerts H T).inc e = H.inc e :=
  MultiHypergraph.induce_inc_of_mem he

@[simp, grind =]
lemma deleteVert_verts (H : MultiHypergraph V E) (u : V) :
    (deleteVert H u).verts = @Finset.erase V (Classical.decEq _) H.verts u := by
  classical
  rw [deleteVert_def]
  ext v
  rw [MultiHypergraph.mem_induce_verts_iff,
    Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_erase]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2, h⟩⟩

@[simp, grind =]
lemma deleteVert_edges (H : MultiHypergraph V E) (u : V) :
    (deleteVert H u).edges =
      @Finset.filter E (fun e ↦ u ∉ H.inc e) (Classical.decPred _) H.edges := by
  classical
  rw [deleteVert_def]
  ext e
  rw [MultiHypergraph.mem_induce_edges_iff, @Finset.mem_filter E _ (Classical.decPred _) H.edges e]
  refine and_congr_right fun he ↦ ?_
  rw [Subsingleton.elim (Classical.decEq V) inferInstance, Finset.subset_erase]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨H.inc_subset_verts he, h⟩⟩

@[grind =]
lemma deleteVert_inc_of_mem {H : MultiHypergraph V E} {u : V} {e : E}
    (he : e ∈ (deleteVert H u).edges) : (deleteVert H u).inc e = H.inc e :=
  MultiHypergraph.induce_inc_of_mem he

/-- Deleting a singleton vertex set `{u}` coincides with `deleteVert H u`. -/
@[simp, grind =]
lemma deleteVerts_singleton (H : MultiHypergraph V E) (u : V) :
    deleteVerts H {u} = deleteVert H u := by
  classical
  rw [deleteVerts_def, deleteVert_def, Subsingleton.elim (Classical.decEq V) inferInstance]
  change H.induce (H.verts \ {u}) = H.induce (H.verts.erase u)
  rw [Finset.sdiff_singleton_eq_erase]

/-- Canonical embedding of a finite simple graph `G : SimpleGraph V` into
`MultiHypergraph V (Sym2 V)`, with `verts = Finset.univ`, `edges = G.edgeFinset` (under classical
decidability), and `inc e` given by the two endpoints of `e` when `e ∈ G.edgeFinset`. -/
noncomputable def ofSimpleGraph [Fintype V] (G : SimpleGraph V) :
    MultiHypergraph V (Sym2 V) where
  verts := Finset.univ
  edges := @SimpleGraph.edgeFinset V G (Fintype.ofFinite _)
  inc e :=
    @ite _ (e ∈ G.edgeSet) (Classical.dec _)
      (@Sym2.toFinset V (Classical.decEq V) e) ∅
  inc_subset_verts _ _ v _ := Finset.mem_univ v
  inc_eq_empty_of_notMem e he := by
    classical
    have hnot : e ∉ G.edgeSet := by
      intro hmem
      exact he ((@SimpleGraph.mem_edgeFinset V G e (Fintype.ofFinite _)).mpr hmem)
    rw [Subsingleton.elim (Classical.dec (e ∈ G.edgeSet)) inferInstance]
    exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim

/-- Definitional unfolding of `ofSimpleGraph`. -/
lemma ofSimpleGraph_def [Fintype V] (G : SimpleGraph V) :
    (ofSimpleGraph G).verts = Finset.univ ∧
      (ofSimpleGraph G).edges = @SimpleGraph.edgeFinset V G (Fintype.ofFinite _) ∧
      ∀ e : Sym2 V, (ofSimpleGraph G).inc e =
        @ite _ (e ∈ G.edgeSet) (Classical.dec _)
          (@Sym2.toFinset V (Classical.decEq V) e) ∅ :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- The vertex set of `ofSimpleGraph G` is `Finset.univ`. -/
@[simp, grind =]
lemma verts_ofSimpleGraph [Fintype V] (G : SimpleGraph V) :
    (ofSimpleGraph G).verts = Finset.univ := rfl

/-- Membership in `(ofSimpleGraph G).edges` agrees with `G.edgeSet`. -/
@[simp, grind =]
lemma mem_edges_ofSimpleGraph_iff [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    e ∈ (ofSimpleGraph G).edges ↔ e ∈ G.edgeSet :=
  @SimpleGraph.mem_edgeFinset V G e (Fintype.ofFinite _)

/-- On an active edge `e ∈ G.edgeSet`, `(ofSimpleGraph G).inc e` is `e.toFinset`. -/
lemma inc_ofSimpleGraph_of_mem [Fintype V] {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (ofSimpleGraph G).inc e = @Sym2.toFinset V (Classical.decEq V) e := by
  classical
  change @ite _ (e ∈ G.edgeSet) (Classical.dec _) (@Sym2.toFinset V (Classical.decEq V) e) ∅ = _
  rw [Subsingleton.elim (Classical.dec (e ∈ G.edgeSet)) inferInstance]
  exact ite_eq_left_iff.mpr fun h ↦ (h he).elim

/-- Every `ofSimpleGraph G` is a simple multi-hypergraph (loopless and with no multiple edges). -/
theorem isSimple_ofSimpleGraph [Fintype V] (G : SimpleGraph V) : IsSimple (ofSimpleGraph G) := by
  classical
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  · have heG : e ∈ G.edgeSet := (mem_edges_ofSimpleGraph_iff G e).mp he
    rw [inc_ofSimpleGraph_of_mem heG, Subsingleton.elim (Classical.decEq V) inferInstance,
      Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet heG)]
  · have he₁G : e₁ ∈ G.edgeSet := (mem_edges_ofSimpleGraph_iff G e₁).mp he₁
    have he₂G : e₂ ∈ G.edgeSet := (mem_edges_ofSimpleGraph_iff G e₂).mp he₂
    rw [inc_ofSimpleGraph_of_mem he₁G, inc_ofSimpleGraph_of_mem he₂G,
      Subsingleton.elim (Classical.decEq V) inferInstance] at heq
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    have hab : a ≠ b := G.ne_of_adj (by simpa using he₁G)
    have hcd : c ≠ d := G.ne_of_adj (by simpa using he₂G)
    rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at heq
    have ha : a ∈ ({c, d} : Finset V) := heq ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ ({c, d} : Finset V) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · rfl
    · rw [Sym2.eq_swap]
    · exact (hab rfl).elim

/-- Vertex degrees in `ofSimpleGraph G` match graph degrees in `G`. -/
@[simp, grind =]
theorem degree_ofSimpleGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (ofSimpleGraph G).degree v = G.degree v := by
  classical
  rw [MultiHypergraph.degree_def, ← SimpleGraph.card_incidenceFinset_eq_degree]
  refine Finset.card_bij (fun e _ ↦ e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ h) (fun e he ↦ ?_)
  · rcases MultiHypergraph.mem_incEdges_iff.mp he with ⟨heE, hv⟩
    have heG : e ∈ G.edgeSet := (mem_edges_ofSimpleGraph_iff G e).mp heE
    rw [inc_ofSimpleGraph_of_mem heG, Subsingleton.elim (Classical.decEq V) inferInstance,
      Sym2.mem_toFinset] at hv
    exact G.mem_incidenceFinset.mpr ⟨heG, hv⟩
  · rcases G.mem_incidenceFinset.mp he with ⟨heG, hv⟩
    refine ⟨e, MultiHypergraph.mem_incEdges_iff.mpr
      ⟨(mem_edges_ofSimpleGraph_iff G e).mpr heG, ?_⟩, rfl⟩
    rw [inc_ofSimpleGraph_of_mem heG, Subsingleton.elim (Classical.decEq V) inferInstance,
      Sym2.mem_toFinset]
    exact hv

end Section2

/-! ### Section 3 (Part 1): Unordered 2-partitions, unified index, and part adjacency -/

section Section3A

variable {V E : Type*}

/-- The finset $\tau(S)$ of all unordered $2$-partitions $\{A, B\}$ of a finset `S`, i.e. pairs
of nonempty disjoint subsets whose union is `S`. -/
noncomputable def twoPartitions (S : Finset V) : Finset (Finset (Finset V)) :=
  @Finset.image (Finset V) (Finset (Finset V)) (Classical.decEq _)
    (fun A ↦ @Insert.insert (Finset V) (Finset (Finset V))
      (@Finset.instInsert _ (Classical.decEq _)) A
      {@SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) S A})
    (@Finset.erase (Finset V) (Classical.decEq _)
      (@Finset.erase (Finset V) (Classical.decEq _) S.powerset ∅) S)

/-- Definitional unfolding of `twoPartitions`. -/
lemma twoPartitions_def (S : Finset V) :
    twoPartitions S =
      @Finset.image (Finset V) (Finset (Finset V)) (Classical.decEq _)
        (fun A ↦ @Insert.insert (Finset V) (Finset (Finset V))
          (@Finset.instInsert _ (Classical.decEq _)) A
          {@SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) S A})
        (@Finset.erase (Finset V) (Classical.decEq _)
          (@Finset.erase (Finset V) (Classical.decEq _) S.powerset ∅) S) := rfl

/-- Membership characterization of `twoPartitions`: `P ∈ twoPartitions S` iff there exist
nonempty disjoint `A, B : Finset V` such that `A ∪ B = S` and `P = {A, B}`. -/
theorem mem_twoPartitions_iff {S : Finset V} {P : Finset (Finset V)} :
    P ∈ twoPartitions S ↔
      ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
        @Max.max (Finset V) (@Finset.instMax _ (Classical.decEq V)) A B = S ∧
        P = @Insert.insert (Finset V) (Finset (Finset V))
          (@Finset.instInsert _ (Classical.decEq _)) A {B} := by
  classical
  rw [twoPartitions_def, Subsingleton.elim (Classical.decEq V) inferInstance,
    Subsingleton.elim (Classical.decEq (Finset V)) inferInstance,
    Subsingleton.elim (Classical.decEq (Finset (Finset V))) inferInstance]
  change P ∈ ((S.powerset.erase ∅).erase S).image (fun A ↦ ({A, S \ A} : Finset (Finset V))) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_powerset] at hA
    rcases hA with ⟨hAne, hAe, hAS⟩
    have hAnon : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
    have hBnon : (S \ A).Nonempty := Finset.sdiff_nonempty.mpr fun hSA ↦
      hAne (Finset.Subset.antisymm hAS hSA)
    exact ⟨A, S \ A, hAnon, hBnon, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAS, rfl⟩
  · rintro ⟨A, B, hA, hB, hdisj, hunion, rfl⟩
    refine ⟨A, ?_, ?_⟩
    · rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_powerset]
      refine ⟨fun hAS ↦ ?_, hA.ne_empty, hunion ▸ Finset.subset_union_left⟩
      rw [← hAS] at hunion
      have hBA : B ⊆ A := hunion ▸ Finset.subset_union_right
      obtain ⟨x, hx⟩ := hB
      exact (Finset.disjoint_left.mp hdisj) (hBA hx) hx
    · have hB_eq : S \ A = B := by
        rw [← hunion, Finset.union_sdiff_cancel_left hdisj]
      rw [hB_eq]

/-- `twoPartitions ∅ = ∅`. -/
@[simp, grind =]
lemma twoPartitions_empty : twoPartitions (∅ : Finset V) = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  rcases mem_twoPartitions_iff.mp hP with ⟨A, _, hA, _, _, hunion, _⟩
  rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hunion
  have hsub : A ⊆ ∅ := hunion ▸ Finset.subset_union_left
  exact hA.ne_empty (Finset.subset_empty.mp hsub)

/-- `twoPartitions {v} = ∅`. -/
@[simp, grind =]
lemma twoPartitions_singleton (v : V) : twoPartitions ({v} : Finset V) = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  rcases mem_twoPartitions_iff.mp hP with ⟨A, B, hA, hB, hdisj, hunion, _⟩
  rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hunion
  have hA1 : A = {v} := by
    have := Finset.subset_singleton_iff.mp (hunion ▸ Finset.subset_union_left)
    exact this.resolve_left hA.ne_empty
  have hB1 : B = {v} := by
    have := Finset.subset_singleton_iff.mp (hunion ▸ Finset.subset_union_right)
    exact this.resolve_left hB.ne_empty
  exact (Finset.disjoint_left.mp hdisj) (hA1 ▸ Finset.mem_singleton_self v)
    (hB1 ▸ Finset.mem_singleton_self v)

/-- For distinct `u ≠ v`, `twoPartitions {u, v} = {{{u}, {v}}}`. -/
lemma twoPartitions_pair [DecidableEq V] {u v : V} (huv : u ≠ v) :
    twoPartitions ({u, v} : Finset V) = @Insert.insert (Finset (Finset V)) _
      (@Finset.instInsert _ (Classical.decEq _))
      (@Insert.insert (Finset V) (Finset (Finset V)) (@Finset.instInsert _ (Classical.decEq _))
        {u} {{v}}) ∅ := by
  classical
  rw [Subsingleton.elim (Classical.decEq (Finset V)) inferInstance,
    Subsingleton.elim (Classical.decEq (Finset (Finset V))) inferInstance]
  ext P
  rw [mem_twoPartitions_iff, Subsingleton.elim (Classical.decEq V) inferInstance,
    Subsingleton.elim (Classical.decEq (Finset V)) inferInstance]
  change (∃ A B, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = {u, v} ∧ P = {A, B}) ↔
    P ∈ ({{{u}, {v}}} : Finset (Finset (Finset V)))
  rw [Finset.mem_singleton]
  constructor
  · rintro ⟨A, B, hA, hB, hdisj, hunion, rfl⟩
    have hAsub : A ⊆ {u, v} := hunion ▸ Finset.subset_union_left
    have hBsub : B ⊆ {u, v} := hunion ▸ Finset.subset_union_right
    have hA_ne : A ≠ {u, v} := fun h ↦ by
      rw [h] at hdisj
      obtain ⟨x, hx⟩ := hB
      exact Finset.disjoint_left.mp hdisj (hBsub hx) hx
    have hB_ne : B ≠ {u, v} := fun h ↦ by
      rw [h] at hdisj
      obtain ⟨x, hx⟩ := hA
      exact Finset.disjoint_left.mp hdisj hx (hAsub hx)
    have hcases (X : Finset V) (hXn : X.Nonempty) (hXs : X ⊆ {u, v}) (hXne : X ≠ {u, v}) :
        X = {u} ∨ X = {v} := by
      have hc : #X ≤ #{u, v} := Finset.card_le_card hXs
      rw [Finset.card_pair huv] at hc
      have hpos : 0 < #X := Finset.card_pos.mpr hXn
      have hne2 : #X ≠ 2 := fun h2 ↦ hXne (Finset.eq_of_subset_of_card_le hXs
        (by rw [Finset.card_pair huv, h2]))
      have h1 : #X = 1 := by omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      rcases Finset.mem_insert.mp (hXs (Finset.mem_singleton_self x)) with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (by rw [Finset.mem_singleton.mp hx])
    rcases hcases A hA hAsub hA_ne with rfl | rfl <;>
        rcases hcases B hB hBsub hB_ne with rfl | rfl
    · exact ((Finset.disjoint_singleton.mp hdisj) rfl).elim
    · rfl
    · rw [Finset.pair_comm]
    · exact ((Finset.disjoint_singleton.mp hdisj) rfl).elim
  · rintro rfl
    exact ⟨{u}, {v}, Finset.singleton_nonempty u, Finset.singleton_nonempty v,
      Finset.disjoint_singleton.mpr huv, rfl, rfl⟩

/-- The cardinality of `twoPartitions S` for any nonempty finset `S` is `2 ^ (#S - 1) - 1`. -/
@[simp, grind =]
theorem card_twoPartitions (S : Finset V) (hS : S.Nonempty) :
    #(twoPartitions S) = 2 ^ (#S - 1) - 1 := by
  classical
  rw [twoPartitions_def, Subsingleton.elim (Classical.decEq V) inferInstance,
    Subsingleton.elim (Classical.decEq (Finset V)) inferInstance]
  set T : Finset (Finset V) := (S.powerset.erase ∅).erase S
  have hT_card : #T = 2 ^ #S - 2 := by
    have h1 : ∅ ∈ S.powerset := Finset.empty_mem_powerset S
    have h2 : S ∈ S.powerset.erase ∅ :=
      Finset.mem_erase.mpr ⟨hS.ne_empty, Finset.mem_powerset_self S⟩
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, Finset.card_powerset]
    omega
  have hfib : ∀ P ∈ T.image (fun A ↦ ({A, S \ A} : Finset (Finset V))),
      #(T.filter fun A ↦ ({A, S \ A} : Finset (Finset V)) = P) = 2 := by
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨A, hAT, rfl⟩
    have hA_mem := hAT
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_powerset] at hA_mem
    rcases hA_mem with ⟨hAne, hAe, hAS⟩
    have hB_mem : S \ A ∈ T := by
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_powerset]
      refine ⟨fun hSA ↦ hAe (by
          rw [← Finset.sdiff_sdiff_eq_self hAS, hSA, Finset.sdiff_self]),
        fun hSA ↦ hAne (Finset.Subset.antisymm hAS (Finset.sdiff_eq_empty_iff_subset.mp hSA)),
        Finset.sdiff_subset⟩
    have hne : A ≠ S \ A := fun h ↦ by
      have hdisj : Disjoint A (S \ A) := Finset.disjoint_sdiff
      rw [← h] at hdisj
      exact hAe ((Finset.disjoint_self_iff_empty A).mp hdisj)
    have hfilt : T.filter (fun B ↦ ({B, S \ B} : Finset (Finset V)) = {A, S \ A}) = {A, S \ A} := by
      ext B
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hBeq⟩
        have hBmem : B ∈ ({A, S \ A} : Finset (Finset V)) :=
          hBeq ▸ Finset.mem_insert_self B {S \ B}
        simpa [Finset.mem_insert, Finset.mem_singleton] using hBmem
      · rintro (rfl | rfl)
        · exact ⟨hAT, rfl⟩
        · refine ⟨hB_mem, ?_⟩
          rw [Finset.sdiff_sdiff_eq_self hAS, Finset.pair_comm]
    rw [hfilt, Finset.card_pair hne]
  have hsum :
      #T = ∑ P ∈ T.image (fun A ↦ ({A, S \ A} : Finset (Finset V))),
        #(T.filter fun A ↦ ({A, S \ A} : Finset (Finset V)) = P) := by
    rw [Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := fun A ↦ ({A, S \ A} : Finset (Finset V)))
        (fun A hA ↦ Finset.mem_image_of_mem _ hA) (fun _ ↦ 1)]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
  rw [hT_card] at hsum
  have hpow : 2 ^ #S = 2 * 2 ^ (#S - 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hS).ne'
    rw [hm, Nat.succ_sub_one, pow_succ']
  have hpos : 1 ≤ 2 ^ (#S - 1) := Nat.one_le_two_pow
  rw [Subsingleton.elim (Classical.decEq (Finset (Finset V))) inferInstance]
  omega

/-- Auxiliary: characterizing membership in `{A, B}` inside `twoPartitions`. -/
lemma mem_twoPartitions_iff_disjoint_union [DecidableEq V] [DecidableEq (Finset V)]
    {S A B : Finset V} :
    ({A, B} : Finset (Finset V)) ∈ twoPartitions S ↔
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S := by
  classical
  rw [mem_twoPartitions_iff, Subsingleton.elim (Classical.decEq V) inferInstance,
    Subsingleton.elim (Classical.decEq (Finset V)) inferInstance]
  constructor
  · rintro ⟨A', B', hA', hB', hdisj, hunion, hP⟩
    have hAB_ne : A ≠ B := fun h ↦ by
      have hA'_in : A' ∈ ({A, B} : Finset (Finset V)) :=
        hP ▸ Finset.mem_insert_self A' {B'}
      have hB'_in : B' ∈ ({A, B} : Finset (Finset V)) :=
        hP ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B')
      rw [h, Finset.mem_insert, Finset.mem_singleton, or_self] at hA'_in hB'_in
      rw [hA'_in, hB'_in] at hdisj
      exact hB'.ne_empty (hB'_in.trans ((Finset.disjoint_self_iff_empty B).mp hdisj))
    have hA_in : A ∈ ({A', B'} : Finset (Finset V)) :=
      hP.symm ▸ Finset.mem_insert_self A {B}
    have hB_in : B ∈ ({A', B'} : Finset (Finset V)) :=
      hP.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA_in hB_in
    rcases hA_in with rfl | rfl <;> rcases hB_in with rfl | rfl
    · exact (hAB_ne rfl).elim
    · exact ⟨hA', hB', hdisj, hunion⟩
    · exact ⟨hB', hA', hdisj.symm, Finset.union_comm A B ▸ hunion⟩
    · exact (hAB_ne rfl).elim
  · rintro ⟨hA, hB, hdisj, hunion⟩
    exact ⟨A, B, hA, hB, hdisj, hunion, rfl⟩

/-- The unified index set $I(H)$ of a multi-hypergraph `H`: all parts of $2$-partitions of
active edges of `H`, together with all singleton subsets `{v}` for `v ∈ H.verts`. -/
noncomputable def unifiedIndex (H : MultiHypergraph V E) : Finset (Finset V) :=
  @Max.max (Finset (Finset V)) (@Finset.instMax _ (Classical.decEq _))
    (@Finset.biUnion E (Finset V) (Classical.decEq _) H.edges
      fun e ↦ @Finset.biUnion (Finset (Finset V)) (Finset V) (Classical.decEq _)
        (twoPartitions (H.inc e)) id)
    (@Finset.image V (Finset V) (Classical.decEq _) (fun v ↦ ({v} : Finset V)) H.verts)

/-- Definitional unfolding of `unifiedIndex`. -/
lemma unifiedIndex_def (H : MultiHypergraph V E) :
    unifiedIndex H =
      @Max.max (Finset (Finset V)) (@Finset.instMax _ (Classical.decEq _))
        (@Finset.biUnion E (Finset V) (Classical.decEq _) H.edges
          fun e ↦ @Finset.biUnion (Finset (Finset V)) (Finset V) (Classical.decEq _)
            (twoPartitions (H.inc e)) id)
        (@Finset.image V (Finset V) (Classical.decEq _) (fun v ↦ ({v} : Finset V)) H.verts) := rfl

/-- The $e$-index $k = |I(H)|$ of `H`. -/
noncomputable def eIndex (H : MultiHypergraph V E) : ℕ :=
  #(unifiedIndex H)

/-- Definitional unfolding of `eIndex`. -/
lemma eIndex_def (H : MultiHypergraph V E) : eIndex H = #(unifiedIndex H) := rfl

/-- Membership characterization of `unifiedIndex H`: `S ∈ unifiedIndex H` iff either `S = {v}`
for some `v ∈ H.verts` or `S` is a proper nonempty subset of `H.inc e` for some `e ∈ H.edges`. -/
theorem mem_unifiedIndex_iff {H : MultiHypergraph V E} {S : Finset V} :
    S ∈ unifiedIndex H ↔
      (∃ v ∈ H.verts, S = {v}) ∨
        (∃ e ∈ H.edges, S.Nonempty ∧ S ⊂ H.inc e) := by
  classical
  rw [unifiedIndex_def, Subsingleton.elim (Classical.decEq (Finset V)) inferInstance]
  change S ∈ (H.edges.biUnion fun e ↦ (twoPartitions (H.inc e)).biUnion id) ∪
    (H.verts.image fun v ↦ ({v} : Finset V)) ↔ _
  rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro (⟨e, he, hS⟩ | ⟨v, hv, rfl⟩)
    · rw [Finset.mem_biUnion] at hS
      rcases hS with ⟨P, hP, hSP⟩
      rcases mem_twoPartitions_iff.mp hP with ⟨A, B, hA, hB, hdisj, hunion, rfl⟩
      rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hunion
      change S ∈ @Insert.insert (Finset V) (Finset (Finset V))
        (@Finset.instInsert _ (Classical.decEq _)) A {B} at hSP
      rw [Subsingleton.elim (Classical.decEq (Finset V)) inferInstance] at hSP
      change S ∈ ({A, B} : Finset (Finset V)) at hSP
      right
      rw [Finset.mem_insert, Finset.mem_singleton] at hSP
      rcases hSP with rfl | rfl
      · refine ⟨e, he, hA, ?_⟩
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hunion ▸ Finset.subset_union_left, fun h ↦ ?_⟩
        obtain ⟨x, hx⟩ := hB
        have hx' : x ∈ S ∪ B := Finset.subset_union_right hx
        rw [hunion, ← h] at hx'
        exact Finset.disjoint_left.mp hdisj hx' hx
      · refine ⟨e, he, hB, ?_⟩
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hunion ▸ Finset.subset_union_right, fun h ↦ ?_⟩
        obtain ⟨x, hx⟩ := hA
        have hx' : x ∈ A ∪ S := Finset.subset_union_left hx
        rw [hunion, ← h] at hx'
        exact Finset.disjoint_left.mp hdisj hx hx'
    · left; exact ⟨v, hv, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨e, he, hSne, hSsub⟩)
    · right; exact ⟨v, hv, rfl⟩
    · left
      refine ⟨e, he, Finset.mem_biUnion.mpr ⟨{S, H.inc e \ S}, ?_, Finset.mem_insert_self S _⟩⟩
      rw [mem_twoPartitions_iff, Subsingleton.elim (Classical.decEq V) inferInstance,
        Subsingleton.elim (Classical.decEq (Finset V)) inferInstance]
      exact ⟨S, H.inc e \ S, hSne, Finset.sdiff_nonempty.mpr hSsub.not_subset,
        Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSsub.subset, rfl⟩

/-- Every element of `unifiedIndex H` is nonempty. -/
lemma nonempty_of_mem_unifiedIndex {H : MultiHypergraph V E} {S : Finset V}
    (hS : S ∈ unifiedIndex H) : S.Nonempty := by
  rcases mem_unifiedIndex_iff.mp hS with ⟨v, _, rfl⟩ | ⟨_, _, hSne, _⟩
  · exact Finset.singleton_nonempty v
  · exact hSne

/-- Every element of `unifiedIndex H` is a subset of `H.verts`. -/
lemma subset_verts_of_mem_unifiedIndex {H : MultiHypergraph V E} {S : Finset V}
    (hS : S ∈ unifiedIndex H) : S ⊆ H.verts := by
  rcases mem_unifiedIndex_iff.mp hS with ⟨v, hv, rfl⟩ | ⟨e, he, _, hSsub⟩
  · exact Finset.singleton_subset_iff.mpr hv
  · exact hSsub.subset.trans (H.inc_subset_verts he)

/-- `{v} ∈ unifiedIndex H` if and only if `v ∈ H.verts`. -/
@[simp, grind =]
lemma singleton_mem_unifiedIndex_iff {H : MultiHypergraph V E} {v : V} :
    ({v} : Finset V) ∈ unifiedIndex H ↔ v ∈ H.verts := by
  refine ⟨fun h ↦ Finset.singleton_subset_iff.mp (subset_verts_of_mem_unifiedIndex h), fun hv ↦ ?_⟩
  exact mem_unifiedIndex_iff.mpr (Or.inl ⟨v, hv, rfl⟩)

/-- The element `{v}` of `unifiedIndex H` corresponding to a vertex `v ∈ H.verts`. -/
def singletonIndex (H : MultiHypergraph V E) (v : V) (hv : v ∈ H.verts) : unifiedIndex H :=
  ⟨{v}, singleton_mem_unifiedIndex_iff.mpr hv⟩

/-- Definitional unfolding of `singletonIndex`. -/
@[simp, grind =]
lemma coe_singletonIndex (H : MultiHypergraph V E) (v : V) (hv : v ∈ H.verts) :
    (singletonIndex H v hv : Finset V) = {v} := rfl

/-- Canonical embedding of `H.verts` into `unifiedIndex H` sending `v` to `{v}`. -/
def singletonEmb (H : MultiHypergraph V E) : H.verts ↪ unifiedIndex H where
  toFun v := singletonIndex H v.1 v.2
  inj' u v h := by
    have heq : ({u.1} : Finset V) = {v.1} := congrArg Subtype.val h
    exact Subtype.ext (Finset.singleton_injective heq)

/-- Application of `singletonEmb H` on a vertex `v : H.verts`. -/
@[simp, grind =]
lemma singletonEmb_apply (H : MultiHypergraph V E) (v : H.verts) :
    singletonEmb H v = singletonIndex H v.1 v.2 := rfl

/-- If `H.verts` is nonempty, then `eIndex H` is strictly positive. -/
lemma eIndex_pos {H : MultiHypergraph V E} (hV : H.verts.Nonempty) : 0 < eIndex H := by
  obtain ⟨v, hv⟩ := hV
  exact Finset.card_pos.mpr ⟨{v}, singleton_mem_unifiedIndex_iff.mpr hv⟩

/-- The $e$-index is at least `#H.verts`. -/
theorem card_verts_le_eIndex (H : MultiHypergraph V E) : #H.verts ≤ eIndex H := by
  rw [eIndex_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective (singletonEmb H) (singletonEmb H).injective

/-- For any vertex subset `S`, `unifiedIndex (H.induce S)` is a subset of `unifiedIndex H`. -/
theorem unifiedIndex_induce_subset (H : MultiHypergraph V E) (S : Finset V) :
    unifiedIndex (H.induce S) ⊆ unifiedIndex H := by
  intro A hA
  rcases mem_unifiedIndex_iff.mp hA with ⟨v, hv, rfl⟩ | ⟨e, he, hAne, hAsub⟩
  · exact singleton_mem_unifiedIndex_iff.mpr (MultiHypergraph.mem_induce_verts_iff.mp hv).1
  · have he' := (MultiHypergraph.mem_induce_edges_iff.mp he).1
    rw [MultiHypergraph.induce_inc_of_mem he] at hAsub
    exact mem_unifiedIndex_iff.mpr (Or.inr ⟨e, he', hAne, hAsub⟩)

/-- Canonical embedding of `unifiedIndex (H.induce S)` into `unifiedIndex H`. -/
def induceIndexEmb (H : MultiHypergraph V E) (S : Finset V) :
    unifiedIndex (H.induce S) ↪ unifiedIndex H where
  toFun A := ⟨A.1, unifiedIndex_induce_subset H S A.2⟩
  inj' _ _ h := by
    have heq : (_ : unifiedIndex H).1 = (_ : unifiedIndex H).1 := congrArg Subtype.val h
    exact Subtype.ext heq

/-- `S` and `S'` are adjacent in `H` with multiplicity `c ≥ 1` (`S ~^c S'`) if `S, S' ∈ I(H)`,
`Disjoint S S'`, and `edgeMult H (S ∪ S') = c ≥ 1`. -/
def PartAdjMult (H : MultiHypergraph V E) (S S' : Finset V) (c : ℕ) : Prop :=
  S ∈ unifiedIndex H ∧ S' ∈ unifiedIndex H ∧ 1 ≤ c ∧ Disjoint S S' ∧
    edgeMult H (@Max.max (Finset V) (@Finset.instMax _ (Classical.decEq V)) S S') = c

/-- Definitional unfolding of `PartAdjMult`. -/
@[grind =]
lemma partAdjMult_iff {H : MultiHypergraph V E} {S S' : Finset V} {c : ℕ} :
    PartAdjMult H S S' c ↔
      let _ := Classical.decEq V
      S ∈ unifiedIndex H ∧ S' ∈ unifiedIndex H ∧ 1 ≤ c ∧ Disjoint S S' ∧
        edgeMult H (S ∪ S') = c := by
  classical
  rw [PartAdjMult, Subsingleton.elim (Classical.decEq V) inferInstance]

/-- Equivalent formulation of `PartAdjMult` in terms of `twoPartitions` of an active edge. -/
theorem partAdjMult_iff_exists_twoPartitions [DecidableEq V] [DecidableEq (Finset V)]
    {H : MultiHypergraph V E} {S S' : Finset V} {c : ℕ} :
    PartAdjMult H S S' c ↔
      1 ≤ c ∧ Disjoint S S' ∧ edgeMult H (S ∪ S') = c ∧
        ∃ e ∈ distinctEdges H, ({S, S'} : Finset (Finset V)) ∈ twoPartitions e := by
  classical
  rw [partAdjMult_iff, Subsingleton.elim (Classical.decEq V) inferInstance]
  constructor
  · rintro ⟨hS, hS', hc, hdisj, hmul⟩
    have hSne := nonempty_of_mem_unifiedIndex hS
    have hS'ne := nonempty_of_mem_unifiedIndex hS'
    have hmem : S ∪ S' ∈ distinctEdges H :=
      mem_distinctEdges_iff_edgeMult_pos.mpr (by omega)
    exact ⟨hc, hdisj, hmul, S ∪ S', hmem,
      mem_twoPartitions_iff_disjoint_union.mpr ⟨hSne, hS'ne, hdisj, rfl⟩⟩
  · rintro ⟨hc, hdisj, hmul, E', hE', hP⟩
    rcases mem_twoPartitions_iff_disjoint_union.mp hP with ⟨hSne, hS'ne, _, hunion⟩
    rcases mem_distinctEdges_iff.mp hE' with ⟨e, he, hinc⟩
    have hSub : S ⊂ H.inc e := by
      rw [hinc, ← hunion, Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_union_left, fun heq ↦ ?_⟩
      obtain ⟨x, hx⟩ := hS'ne
      have hx' : x ∈ S ∪ S' := Finset.subset_union_right hx
      have hxS : x ∈ S := heq ▸ hx'
      exact Finset.disjoint_left.mp hdisj hxS hx
    have hSub' : S' ⊂ H.inc e := by
      rw [hinc, ← hunion, Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_union_right, fun heq ↦ ?_⟩
      obtain ⟨x, hx⟩ := hSne
      have hx' : x ∈ S ∪ S' := Finset.subset_union_left hx
      have hxS' : x ∈ S' := heq ▸ hx'
      exact Finset.disjoint_left.mp hdisj hx hxS'
    exact ⟨mem_unifiedIndex_iff.mpr (Or.inr ⟨e, he, hSne, hSub⟩),
      mem_unifiedIndex_iff.mpr (Or.inr ⟨e, he, hS'ne, hSub'⟩), hc, hdisj, hmul⟩

/-- `S` and `S'` are adjacent in `H` (`S ~ S'`) if there is `c ≥ 1` with `PartAdjMult H S S' c`. -/
def PartAdj (H : MultiHypergraph V E) (S S' : Finset V) : Prop :=
  ∃ c, PartAdjMult H S S' c

/-- Characterization of `PartAdj`. -/
@[simp, grind =]
lemma partAdj_iff {H : MultiHypergraph V E} {S S' : Finset V} :
    PartAdj H S S' ↔
      let _ := Classical.decEq V
      S ∈ unifiedIndex H ∧ S' ∈ unifiedIndex H ∧ Disjoint S S' ∧ 1 ≤ edgeMult H (S ∪ S') := by
  classical
  exact ⟨fun ⟨c, h⟩ ↦ by
      rcases partAdjMult_iff.mp h with ⟨hS, hS', hc, hd, hm⟩
      rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hm ⊢
      exact ⟨hS, hS', hd, hm ▸ hc⟩,
    fun h ↦ by
      rw [Subsingleton.elim (Classical.decEq V) inferInstance] at h
      refine ⟨edgeMult H (S ∪ S'), partAdjMult_iff.mpr ?_⟩
      rw [Subsingleton.elim (Classical.decEq V) inferInstance]
      exact ⟨h.1, h.2.1, h.2.2.2, h.2.2.1, rfl⟩⟩

/-- `PartAdj` is symmetric. -/
lemma PartAdj.symm {H : MultiHypergraph V E} {S S' : Finset V} (h : PartAdj H S S') :
    PartAdj H S' S := by
  classical
  rcases partAdj_iff.mp h with ⟨hS, hS', hd, hm⟩
  rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hm
  refine partAdj_iff.mpr ?_
  rw [Subsingleton.elim (Classical.decEq V) inferInstance]
  exact ⟨hS', hS, hd.symm, by rw [Finset.union_comm]; exact hm⟩

/-- `PartAdj` is irreflexive on nonempty subsets (and hence on `unifiedIndex H`). -/
lemma not_partAdj_self {H : MultiHypergraph V E} {S : Finset V} : ¬ PartAdj H S S := by
  intro h
  rcases partAdj_iff.mp h with ⟨hS, _, hd, _⟩
  exact (nonempty_of_mem_unifiedIndex hS).ne_empty ((Finset.disjoint_self_iff_empty S).mp hd)

end Section3A

end Papers.arxiv_2411_07214
