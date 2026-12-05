module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Tamás Schwarcz, "Monotonic Decompositions of Submodular Set
   Functions", arXiv:2406.04728, https://arxiv.org/abs/2406.04728, DOI:
   https://doi.org/10.1137/24m1675357. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.TrianglePacking.Fractional
public import PaperLib.MeasureTheory.SetAlgebra.Charges
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Preliminaries: Weighted Hypergraph/Graph Cut Functions and Finite Warm-up Decompositions

This module formalizes the combinatorial preliminaries of Section 2 (`\label{sec:prelim}`) of
*Monotonic Decompositions of Submodular Set Functions* (`arXiv:2406.04728`) inside
`namespace Papers.«arxiv-2406.04728»`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers:

1. **Weighted hypergraph cut, induced, and incident set functions**: `hypergraphConnEdges`,
   `hypergraphIndEdges`, `hypergraphCut`, `hypergraphInduced`, and `hypergraphIncident` on
   `Hypergraph V`, proving the three hyperedge-counting identities (`eq:cut`, `eq:i`, `eq:e`) and
   submodularity/supermodularity for nonnegative weights.
2. **Weighted simple-graph cut, induced, and incident set functions**: `graphCut`, `graphInduced`,
   and `graphIncident` on finite `SimpleGraph V`, bridging to `SimpleGraph.between`,
   `SimpleGraph.totalEdgeWeight`, and `G.toUniformHypergraph.toHypergraph`, proving the
   vertex-degree sum identity `e_w(X) + i_w(X) = ∑ v ∈ X, d_w({v})`, and deducing submodularity,
   monotonicity, supermodularity, and nonnegative-charge properties.
3. **Finite warm-up monotonic decompositions**: explicit cardinality-compensated sum- and
   diff-decompositions on finite ground sets.

## Main declarations

- `Papers.«arxiv-2406.04728».hypergraphConnEdges`,
  `Papers.«arxiv-2406.04728».hypergraphIndEdges`,
  `Papers.«arxiv-2406.04728».hypergraphCut`,
  `Papers.«arxiv-2406.04728».hypergraphInduced`,
  `Papers.«arxiv-2406.04728».hypergraphIncident`,
  `Papers.«arxiv-2406.04728».hypergraphCut_add`,
  `Papers.«arxiv-2406.04728».hypergraphInduced_add`,
  `Papers.«arxiv-2406.04728».hypergraphIncident_add`,
  `Papers.«arxiv-2406.04728».isSubmodularOn_hypergraphCut`,
  `Papers.«arxiv-2406.04728».isSupermodularOn_hypergraphInduced`,
  `Papers.«arxiv-2406.04728».isSubmodularOn_hypergraphIncident`.
- `Papers.«arxiv-2406.04728».isCutEdge`,
  `Papers.«arxiv-2406.04728».graphCut`,
  `Papers.«arxiv-2406.04728».graphInduced`,
  `Papers.«arxiv-2406.04728».graphIncident`,
  `Papers.«arxiv-2406.04728».graphCut_one_eq_between_ncard`,
  `Papers.«arxiv-2406.04728».graphIncident_add_graphInduced_eq_sum_singleton_cut`,
  `Papers.«arxiv-2406.04728».sum_graphCut_singleton`,
  `Papers.«arxiv-2406.04728».isNonnegChargeOn_graphIncident_add_graphInduced`,
  `Papers.«arxiv-2406.04728».isSubmodularOn_graphCut`,
  `Papers.«arxiv-2406.04728».isSubmodularOn_graphIncident`,
  `Papers.«arxiv-2406.04728».isSupermodularOn_graphInduced`.
- `Papers.«arxiv-2406.04728».finite_warmup_monotonic_decompositions`.

## Source correspondence

Corresponds to Section 2 (`\label{sec:prelim}`, equations `\label{eq:cut}`, `\label{eq:i}`,
`\label{eq:e}`, and the finite warm-up paragraph) of
`decomposition.tex` (`arXiv:2406.04728`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_04728

open MeasureTheory Set Finset
open scoped Hypergraph

/-! ### 1. Weighted Hypergraph Cut, Induced, and Incident Set Functions -/

section HypergraphFunctions

variable {V : Type*}

/-- Hyperedges of `H` connecting `X \ Y` and `Y \ X`, i.e., intersecting both `X \ Y` and
`Y \ X`. -/
def hypergraphConnEdges (H : Hypergraph V) (X Y : Set V) : Set (Set V) :=
  {F ∈ E(H) | (F ∩ (X \ Y)).Nonempty ∧ (F ∩ (Y \ X)).Nonempty}

/-- Definitional unfolding of `hypergraphConnEdges`. -/
theorem hypergraphConnEdges_def (H : Hypergraph V) (X Y : Set V) :
    hypergraphConnEdges H X Y =
      {F ∈ E(H) | (F ∩ (X \ Y)).Nonempty ∧ (F ∩ (Y \ X)).Nonempty} := by rfl

@[simp, grind =]
theorem mem_hypergraphConnEdges_iff {H : Hypergraph V} {X Y F : Set V} :
    F ∈ hypergraphConnEdges H X Y ↔
      F ∈ E(H) ∧ (F ∩ (X \ Y)).Nonempty ∧ (F ∩ (Y \ X)).Nonempty := by rfl

/-- `hypergraphConnEdges H X Y` is symmetric in `X` and `Y`. -/
theorem hypergraphConnEdges_comm (H : Hypergraph V) (X Y : Set V) :
    hypergraphConnEdges H X Y = hypergraphConnEdges H Y X := by
  ext F
  simp only [mem_hypergraphConnEdges_iff]
  tauto

/-- Every hyperedge in `hypergraphConnEdges H X Y` belongs to `E(H)`. -/
theorem hypergraphConnEdges_subset_edgeSet (H : Hypergraph V) (X Y : Set V) :
    hypergraphConnEdges H X Y ⊆ E(H) :=
  fun _ hF ↦ hF.1

/-- Hyperedges of `H` induced by `X`, i.e., `{F ∈ E(H) | F ⊆ X}`. -/
def hypergraphIndEdges (H : Hypergraph V) (X : Set V) : Set (Set V) :=
  {F ∈ E(H) | F ⊆ X}

/-- Definitional unfolding of `hypergraphIndEdges`. -/
theorem hypergraphIndEdges_def (H : Hypergraph V) (X : Set V) :
    hypergraphIndEdges H X = {F ∈ E(H) | F ⊆ X} := by rfl

@[simp, grind =]
theorem mem_hypergraphIndEdges_iff {H : Hypergraph V} {X F : Set V} :
    F ∈ hypergraphIndEdges H X ↔ F ∈ E(H) ∧ F ⊆ X := by rfl

/-- `hypergraphIndEdges H X` coincides with the edge set of `H.induce X`. -/
theorem hypergraphIndEdges_eq_induce_edgeSet (H : Hypergraph V) (X : Set V) :
    hypergraphIndEdges H X = E(H.induce X) := by rfl

/-- Every hyperedge in `hypergraphIndEdges H X` belongs to `E(H)`. -/
theorem hypergraphIndEdges_subset_edgeSet (H : Hypergraph V) (X : Set V) :
    hypergraphIndEdges H X ⊆ E(H) :=
  fun _ hF ↦ hF.1

/-- Weighted cut function `d_{H, w}(X) = ∑ᶠ F ∈ hypergraphConnEdges H X Xᶜ, w F` of a hypergraph
`H`. -/
noncomputable def hypergraphCut (H : Hypergraph V) (w : Set V → ℝ) (X : Set V) : ℝ :=
  ∑ᶠ F ∈ hypergraphConnEdges H X Xᶜ, w F

/-- Definitional unfolding of `hypergraphCut`. -/
theorem hypergraphCut_def (H : Hypergraph V) (w : Set V → ℝ) :
    hypergraphCut H w = fun X ↦ ∑ᶠ F ∈ hypergraphConnEdges H X Xᶜ, w F := by rfl

/-- Pointwise evaluation of `hypergraphCut`. -/
@[grind =]
theorem hypergraphCut_apply (H : Hypergraph V) (w : Set V → ℝ) (X : Set V) :
    hypergraphCut H w X = ∑ᶠ F ∈ hypergraphConnEdges H X Xᶜ, w F := by rfl

/-- Weighted induced-hyperedge function `i_{H, w}(X) = ∑ᶠ F ∈ hypergraphIndEdges H X, w F`. -/
noncomputable def hypergraphInduced (H : Hypergraph V) (w : Set V → ℝ) (X : Set V) : ℝ :=
  ∑ᶠ F ∈ hypergraphIndEdges H X, w F

/-- Definitional unfolding of `hypergraphInduced`. -/
theorem hypergraphInduced_def (H : Hypergraph V) (w : Set V → ℝ) :
    hypergraphInduced H w = fun X ↦ ∑ᶠ F ∈ hypergraphIndEdges H X, w F := by rfl

/-- Pointwise evaluation of `hypergraphInduced`. -/
@[grind =]
theorem hypergraphInduced_apply (H : Hypergraph V) (w : Set V → ℝ) (X : Set V) :
    hypergraphInduced H w X = ∑ᶠ F ∈ hypergraphIndEdges H X, w F := by rfl

/-- Weighted incident-hyperedge function `e_{H, w}(X) = i_{H, w}(X) + d_{H, w}(X)`. -/
noncomputable def hypergraphIncident (H : Hypergraph V) (w : Set V → ℝ) (X : Set V) : ℝ :=
  hypergraphInduced H w X + hypergraphCut H w X

/-- Definitional unfolding of `hypergraphIncident`. -/
theorem hypergraphIncident_def (H : Hypergraph V) (w : Set V → ℝ) :
    hypergraphIncident H w = fun X ↦ hypergraphInduced H w X + hypergraphCut H w X := by rfl

/-- Pointwise evaluation of `hypergraphIncident`. -/
@[grind =]
theorem hypergraphIncident_apply (H : Hypergraph V) (w : Set V → ℝ) (X : Set V) :
    hypergraphIncident H w X = hypergraphInduced H w X + hypergraphCut H w X := by rfl

@[simp, grind =]
theorem hypergraphCut_empty (H : Hypergraph V) (w : Set V → ℝ) :
    hypergraphCut H w ∅ = 0 := by
  have hem : hypergraphConnEdges H ∅ ∅ᶜ = ∅ := by
    ext F
    simp
  rw [hypergraphCut_apply, hem, finsum_mem_empty]

@[simp, grind =]
theorem hypergraphCut_univ (H : Hypergraph V) (w : Set V → ℝ) :
    hypergraphCut H w Set.univ = 0 := by
  have hem : hypergraphConnEdges H Set.univ Set.univᶜ = ∅ := by
    ext F
    simp
  rw [hypergraphCut_apply, hem, finsum_mem_empty]

/-- Symmetry of the weighted hypergraph cut function under complements. -/
theorem hypergraphCut_compl (H : Hypergraph V) (w : Set V → ℝ) (X : Set V) :
    hypergraphCut H w Xᶜ = hypergraphCut H w X := by
  rw [hypergraphCut_apply, hypergraphCut_apply, compl_compl, hypergraphConnEdges_comm]

/-- When every hyperedge of `H` is nonempty, `hypergraphInduced H w ∅ = 0`. -/
@[grind =]
theorem hypergraphInduced_empty_of_hasNonemptyEdges {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (w : Set V → ℝ) :
    hypergraphInduced H w ∅ = 0 := by
  have hem : hypergraphIndEdges H ∅ = ∅ := by
    ext F
    simp only [mem_hypergraphIndEdges_iff, Set.subset_empty_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hFE hF0
    exact (Hypergraph.hasNonemptyEdges_iff_empty_notMem.mp hne) (hF0 ▸ hFE)
  rw [hypergraphInduced_apply, hem, finsum_mem_empty]

/-- When every hyperedge of `H` is nonempty, `hypergraphIncident H w ∅ = 0`. -/
@[grind =]
theorem hypergraphIncident_empty_of_hasNonemptyEdges {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (w : Set V → ℝ) :
    hypergraphIncident H w ∅ = 0 := by
  rw [hypergraphIncident_apply, hypergraphInduced_empty_of_hasNonemptyEdges hne,
    hypergraphCut_empty, add_zero]

/-- On a hypergraph with finite edge set, `∑ᶠ F ∈ S, w F` rewrites as a filtered `Finset` sum over
`hE.toFinset`. -/
private lemma finsum_mem_subset_edgeSet {H : Hypergraph V} (hE : E(H).Finite)
    {S : Set (Set V)} (hS : S ⊆ E(H)) (w : Set V → ℝ) :
    (∑ᶠ F ∈ S, w F) = by classical exact ∑ F ∈ hE.toFinset, if F ∈ S then w F else 0 := by
  classical
  have hSf : S.Finite := hE.subset hS
  rw [finsum_mem_eq_finite_toFinset_sum _ hSf, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext F
  simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
  exact ⟨fun hF ↦ ⟨hS hF, hF⟩, fun hF ↦ hF.2⟩

/-- When `H` has finite edge set and nonempty hyperedges, `hypergraphIncident H w X` equals the
weight sum of all hyperedges meeting `X`. -/
theorem hypergraphIncident_eq_finsum_inter_nonempty {H : Hypergraph V} (hE : E(H).Finite)
    (hne : H.HasNonemptyEdges) (w : Set V → ℝ) (X : Set V) :
    hypergraphIncident H w X = ∑ᶠ F ∈ {F ∈ E(H) | (F ∩ X).Nonempty}, w F := by
  classical
  have hS1 : hypergraphIndEdges H X ⊆ E(H) := hypergraphIndEdges_subset_edgeSet H X
  have hS2 : hypergraphConnEdges H X Xᶜ ⊆ E(H) := hypergraphConnEdges_subset_edgeSet H X Xᶜ
  have hS3 : {F ∈ E(H) | (F ∩ X).Nonempty} ⊆ E(H) := fun _ h ↦ h.1
  rw [hypergraphIncident_apply, hypergraphInduced_apply, hypergraphCut_apply,
    finsum_mem_subset_edgeSet hE hS1, finsum_mem_subset_edgeSet hE hS2,
    finsum_mem_subset_edgeSet hE hS3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hFE : F ∈ E(H) := hE.mem_toFinset.mp hF
  have hFne : F.Nonempty := hne F hFE
  simp only [mem_hypergraphIndEdges_iff, mem_hypergraphConnEdges_iff, hFE, true_and,
    Set.sdiff_compl, Set.inter_self, Set.mem_ofPred_eq]
  have hXcX : Xᶜ \ X = Xᶜ := by ext x; simp
  rw [hXcX]
  by_cases hsub : F ⊆ X
  · have hFXc : ¬ (F ∩ Xᶜ).Nonempty := by
      rintro ⟨v, hvF, hvXc⟩
      exact hvXc (hsub hvF)
    simp [hsub, hFXc, hFne]
  · have hFXc : (F ∩ Xᶜ).Nonempty := by
      obtain ⟨v, hvF, hvX⟩ := Set.not_subset.mp hsub
      exact ⟨v, hvF, hvX⟩
    by_cases hFX : (F ∩ X).Nonempty
    · simp [hsub, hFX, hFXc]
    · simp [hsub, hFX, hFXc]

/-- Pointwise hyperedge indicator identity underlying equation `(eq:i)` for `hypergraphInduced`. -/
private lemma induced_indicator_identity (F X Y : Set V) :
    (by classical exact
      (if F ⊆ X then (1 : ℝ) else 0) + (if F ⊆ Y then 1 else 0) =
        (if F ⊆ X ∩ Y then 1 else 0) + (if F ⊆ X ∪ Y then 1 else 0) -
          (if ((F ∩ (X \ Y)).Nonempty ∧ (F ∩ (Y \ X)).Nonempty) ∧ F ⊆ X ∪ Y then 1 else 0)) := by
  classical
  by_cases hX : F ⊆ X <;> by_cases hY : F ⊆ Y
  · have hXY : F ⊆ X ∩ Y := Set.subset_inter hX hY
    have hXuY : F ⊆ X ∪ Y := hX.trans Set.subset_union_left
    have hno : ¬ (F ∩ (Y \ X)).Nonempty := by rintro ⟨v, hvF, -, hvX⟩; exact hvX (hX hvF)
    simp [hX, hY, hXY, hXuY, hno]
  · have hXY : ¬ F ⊆ X ∩ Y := fun h ↦ hY (h.trans Set.inter_subset_right)
    have hXuY : F ⊆ X ∪ Y := hX.trans Set.subset_union_left
    have hno : ¬ (F ∩ (Y \ X)).Nonempty := by rintro ⟨v, hvF, -, hvX⟩; exact hvX (hX hvF)
    simp [hX, hY, hXY, hXuY, hno]
  · have hXY : ¬ F ⊆ X ∩ Y := fun h ↦ hX (h.trans Set.inter_subset_left)
    have hXuY : F ⊆ X ∪ Y := hY.trans Set.subset_union_right
    have hno : ¬ (F ∩ (X \ Y)).Nonempty := by rintro ⟨v, hvF, -, hvY⟩; exact hvY (hY hvF)
    simp [hX, hY, hXY, hXuY, hno]
  · have hXY : ¬ F ⊆ X ∩ Y := fun h ↦ hX (h.trans Set.inter_subset_left)
    by_cases hXuY : F ⊆ X ∪ Y
    · have h1 : (F ∩ (X \ Y)).Nonempty := by
        obtain ⟨v, hvF, hvY⟩ := Set.not_subset.mp hY
        rcases hXuY hvF with hvX | hvY'
        · exact ⟨v, hvF, hvX, hvY⟩
        · exact (hvY hvY').elim
      have h2 : (F ∩ (Y \ X)).Nonempty := by
        obtain ⟨v, hvF, hvX⟩ := Set.not_subset.mp hX
        rcases hXuY hvF with hvX' | hvY
        · exact (hvX hvX').elim
        · exact ⟨v, hvF, hvY, hvX⟩
      simp [hX, hY, hXY, hXuY, h1, h2]
    · simp [hX, hY, hXY, hXuY]

/-- Pointwise hyperedge indicator identity underlying equation `(eq:e)` for `hypergraphIncident`. -/
private lemma incident_indicator_identity (F X Y : Set V) :
    (by classical exact
      ((if F ⊆ X then (1 : ℝ) else 0) +
          if (F ∩ X).Nonempty ∧ (F ∩ Xᶜ).Nonempty then 1 else 0) +
        ((if F ⊆ Y then 1 else 0) +
          if (F ∩ Y).Nonempty ∧ (F ∩ Yᶜ).Nonempty then 1 else 0) =
      ((if F ⊆ X ∩ Y then 1 else 0) +
          if (F ∩ (X ∩ Y)).Nonempty ∧ (F ∩ (X ∩ Y)ᶜ).Nonempty then 1 else 0) +
        ((if F ⊆ X ∪ Y then 1 else 0) +
          if (F ∩ (X ∪ Y)).Nonempty ∧ (F ∩ (X ∪ Y)ᶜ).Nonempty then 1 else 0) +
        if ((F ∩ (X \ Y)).Nonempty ∧ (F ∩ (Y \ X)).Nonempty) ∧ F ⊆ (X ∩ Y)ᶜ then 1 else 0) := by
  classical
  by_cases hF0 : F = ∅
  · subst hF0; simp
  · have hFne : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hF0
    have hinc : ∀ Z : Set V,
        (if F ⊆ Z then (1 : ℝ) else 0) +
          (if (F ∩ Z).Nonempty ∧ (F ∩ Zᶜ).Nonempty then 1 else 0) =
        if (F ∩ Z).Nonempty then 1 else 0 := fun Z ↦ by
      by_cases hsub : F ⊆ Z
      · have h2 : ¬ (F ∩ Zᶜ).Nonempty := fun ⟨v, hvF, hvZc⟩ ↦ hvZc (hsub hvF)
        simp [hsub, h2, hFne]
      · have h2 : (F ∩ Zᶜ).Nonempty := by
          obtain ⟨v, hvF, hvZ⟩ := Set.not_subset.mp hsub; exact ⟨v, hvF, hvZ⟩
        by_cases h1 : (F ∩ Z).Nonempty <;> simp [hsub, h1, h2]
    rw [hinc X, hinc Y, hinc (X ∩ Y), hinc (X ∪ Y)]
    by_cases hI : (F ∩ (X ∩ Y)).Nonempty
    · obtain ⟨v, hvF, hvX, hvY⟩ := hI
      have hI' : (F ∩ (X ∩ Y)).Nonempty := ⟨v, hvF, hvX, hvY⟩
      have hX : (F ∩ X).Nonempty := ⟨v, hvF, hvX⟩
      have hY : (F ∩ Y).Nonempty := ⟨v, hvF, hvY⟩
      have hU : (F ∩ (X ∪ Y)).Nonempty := ⟨v, hvF, Or.inl hvX⟩
      have hnot : ¬ F ⊆ Xᶜ ∪ Yᶜ := fun h ↦ (h hvF).elim (· hvX) (· hvY)
      simp [hI', hX, hY, hU, hnot]
    · have hsubC' : F ⊆ Xᶜ ∪ Yᶜ := fun v hvF ↦
        if hvX : v ∈ X then Or.inr fun hvY ↦ hI ⟨v, hvF, hvX, hvY⟩ else Or.inl hvX
      have hXiff : (F ∩ X).Nonempty ↔ (F ∩ (X \ Y)).Nonempty :=
        ⟨fun ⟨v, hvF, hvX⟩ ↦ ⟨v, hvF, hvX, fun hvY ↦ hI ⟨v, hvF, hvX, hvY⟩⟩,
         fun ⟨v, hvF, hvX, _⟩ ↦ ⟨v, hvF, hvX⟩⟩
      have hYiff : (F ∩ Y).Nonempty ↔ (F ∩ (Y \ X)).Nonempty :=
        ⟨fun ⟨v, hvF, hvY⟩ ↦ ⟨v, hvF, hvY, fun hvX ↦ hI ⟨v, hvF, hvX, hvY⟩⟩,
         fun ⟨v, hvF, hvY, _⟩ ↦ ⟨v, hvF, hvY⟩⟩
      have hUiff : (F ∩ (X ∪ Y)).Nonempty ↔ (F ∩ X).Nonempty ∨ (F ∩ Y).Nonempty := by
        constructor
        · rintro ⟨v, hvF, hvX | hvY⟩
          · exact Or.inl ⟨v, hvF, hvX⟩
          · exact Or.inr ⟨v, hvF, hvY⟩
        · rintro (⟨v, hvF, hvX⟩ | ⟨v, hvF, hvY⟩)
          · exact ⟨v, hvF, Or.inl hvX⟩
          · exact ⟨v, hvF, Or.inr hvY⟩
      by_cases hX : (F ∩ X).Nonempty <;> by_cases hY : (F ∩ Y).Nonempty
      · simp [hI, hsubC', hX, hY, hXiff.mp hX, hYiff.mp hY, hUiff.mpr (Or.inl hX)]
      · simp [hI, hX, hY, mt hYiff.mpr hY, hUiff.mpr (Or.inl hX)]
      · simp [hI, hX, hY, mt hXiff.mpr hX, hUiff.mpr (Or.inr hY)]
      · have hU : ¬ (F ∩ (X ∪ Y)).Nonempty := by rw [hUiff]; tauto
        simp [hI, hX, hY, hU, mt hXiff.mpr hX]

/-- Hypergraph induced-edge identity (`\label{eq:i}`):
`i_w(X) + i_w(Y) = i_w(X ∩ Y) + i_w(X ∪ Y) - w(E[X, Y] ∩ E[X ∪ Y])`. -/
theorem hypergraphInduced_add {H : Hypergraph V} (hE : E(H).Finite) (w : Set V → ℝ)
    (X Y : Set V) :
    hypergraphInduced H w X + hypergraphInduced H w Y =
      hypergraphInduced H w (X ∩ Y) + hypergraphInduced H w (X ∪ Y) -
        ∑ᶠ F ∈ hypergraphConnEdges H X Y ∩ hypergraphIndEdges H (X ∪ Y), w F := by
  classical
  have hS1 : hypergraphIndEdges H X ⊆ E(H) := hypergraphIndEdges_subset_edgeSet H X
  have hS2 : hypergraphIndEdges H Y ⊆ E(H) := hypergraphIndEdges_subset_edgeSet H Y
  have hS3 : hypergraphIndEdges H (X ∩ Y) ⊆ E(H) := hypergraphIndEdges_subset_edgeSet H (X ∩ Y)
  have hS4 : hypergraphIndEdges H (X ∪ Y) ⊆ E(H) := hypergraphIndEdges_subset_edgeSet H (X ∪ Y)
  have hS5 : hypergraphConnEdges H X Y ∩ hypergraphIndEdges H (X ∪ Y) ⊆ E(H) :=
    Set.inter_subset_left.trans (hypergraphConnEdges_subset_edgeSet H X Y)
  simp only [hypergraphInduced_apply]
  rw [finsum_mem_subset_edgeSet hE hS1, finsum_mem_subset_edgeSet hE hS2,
    finsum_mem_subset_edgeSet hE hS3, finsum_mem_subset_edgeSet hE hS4,
    finsum_mem_subset_edgeSet hE hS5, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hFE : F ∈ E(H) := hE.mem_toFinset.mp hF
  have hid := induced_indicator_identity F X Y
  have hmul := congrArg (· * w F) hid
  simp only [add_mul, sub_mul, ite_mul, one_mul, zero_mul] at hmul
  simpa only [mem_hypergraphIndEdges_iff, mem_hypergraphConnEdges_iff, Set.mem_inter_iff,
    hFE, true_and] using hmul

/-- Hypergraph incident-edge identity (`\label{eq:e}`):
`e_w(X) + e_w(Y) = e_w(X ∩ Y) + e_w(X ∪ Y) + w(E[X, Y] ∩ E[(X ∩ Y)ᶜ])`. -/
theorem hypergraphIncident_add {H : Hypergraph V} (hE : E(H).Finite) (w : Set V → ℝ)
    (X Y : Set V) :
    hypergraphIncident H w X + hypergraphIncident H w Y =
      hypergraphIncident H w (X ∩ Y) + hypergraphIncident H w (X ∪ Y) +
        ∑ᶠ F ∈ hypergraphConnEdges H X Y ∩ hypergraphIndEdges H (X ∩ Y)ᶜ, w F := by
  classical
  have hS5 : hypergraphConnEdges H X Y ∩ hypergraphIndEdges H (X ∩ Y)ᶜ ⊆ E(H) :=
    Set.inter_subset_left.trans (hypergraphConnEdges_subset_edgeSet H X Y)
  have hinc_eq : ∀ Z : Set V, hypergraphIncident H w Z =
      ∑ F ∈ hE.toFinset,
        ((if F ⊆ Z then w F else 0) +
          if (F ∩ Z).Nonempty ∧ (F ∩ Zᶜ).Nonempty then w F else 0) := fun Z ↦ by
    rw [hypergraphIncident_apply, hypergraphInduced_apply, hypergraphCut_apply,
      finsum_mem_subset_edgeSet hE (hypergraphIndEdges_subset_edgeSet H Z),
      finsum_mem_subset_edgeSet hE (hypergraphConnEdges_subset_edgeSet H Z Zᶜ),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun F hF ↦ ?_
    have hFE : F ∈ E(H) := hE.mem_toFinset.mp hF
    have hZcZ : Zᶜ \ Z = Zᶜ := by ext z; simp
    simp only [mem_hypergraphIndEdges_iff, mem_hypergraphConnEdges_iff, hFE, true_and,
      Set.sdiff_compl, Set.inter_self, hZcZ]
  rw [hinc_eq X, hinc_eq Y, hinc_eq (X ∩ Y), hinc_eq (X ∪ Y),
    finsum_mem_subset_edgeSet hE hS5, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hFE : F ∈ E(H) := hE.mem_toFinset.mp hF
  have hid := incident_indicator_identity F X Y
  have hmul := congrArg (· * w F) hid
  simp only [add_mul, ite_mul, one_mul, zero_mul] at hmul
  simpa only [mem_hypergraphIndEdges_iff, mem_hypergraphConnEdges_iff, Set.mem_inter_iff,
    hFE, true_and] using hmul

/-- Hypergraph cut identity (`\label{eq:cut}`):
`d_w(X) + d_w(Y) = d_w(X ∩ Y) + d_w(X ∪ Y) + w(E[X, Y] ∩ E[X ∪ Y]) + w(E[X, Y] ∩ E[(X ∩ Y)ᶜ])`. -/
theorem hypergraphCut_add {H : Hypergraph V} (hE : E(H).Finite) (w : Set V → ℝ) (X Y : Set V) :
    hypergraphCut H w X + hypergraphCut H w Y =
      hypergraphCut H w (X ∩ Y) + hypergraphCut H w (X ∪ Y) +
        (∑ᶠ F ∈ hypergraphConnEdges H X Y ∩ hypergraphIndEdges H (X ∪ Y), w F) +
        (∑ᶠ F ∈ hypergraphConnEdges H X Y ∩ hypergraphIndEdges H (X ∩ Y)ᶜ, w F) := by
  have hi := hypergraphInduced_add hE w X Y
  have he := hypergraphIncident_add hE w X Y
  simp only [hypergraphIncident_apply] at he
  linarith

private lemma finsum_mem_nonneg_of_subset_edgeSet {H : Hypergraph V} (hE : E(H).Finite)
    {S : Set (Set V)} (hS : S ⊆ E(H)) {w : Set V → ℝ} (hw : ∀ F ∈ E(H), 0 ≤ w F) :
    0 ≤ ∑ᶠ F ∈ S, w F := by
  classical
  rw [finsum_mem_subset_edgeSet hE hS]
  exact Finset.sum_nonneg fun F hF ↦ by
    split_ifs
    · exact hw F (hE.mem_toFinset.mp hF)
    · exact le_rfl

/-- Under nonnegative hyperedge weights, `hypergraphInduced H w` is supermodular on `Set.univ`. -/
theorem isSupermodularOn_hypergraphInduced {H : Hypergraph V} (hE : E(H).Finite)
    {w : Set V → ℝ} (hw : ∀ F ∈ E(H), 0 ≤ w F) :
    IsSupermodularOn Set.univ (hypergraphInduced H w) := by
  rw [isSupermodularOn_iff]
  intro X _ Y _
  have hi := hypergraphInduced_add hE w X Y
  have hnn := finsum_mem_nonneg_of_subset_edgeSet hE
    (S := hypergraphConnEdges H X Y ∩ hypergraphIndEdges H (X ∪ Y))
    (Set.inter_subset_left.trans (hypergraphConnEdges_subset_edgeSet H X Y)) hw
  linarith

/-- Under nonnegative hyperedge weights, `hypergraphIncident H w` is submodular on `Set.univ`. -/
theorem isSubmodularOn_hypergraphIncident {H : Hypergraph V} (hE : E(H).Finite)
    {w : Set V → ℝ} (hw : ∀ F ∈ E(H), 0 ≤ w F) :
    IsSubmodularOn Set.univ (hypergraphIncident H w) := by
  rw [isSubmodularOn_iff]
  intro X _ Y _
  have he := hypergraphIncident_add hE w X Y
  have hnn := finsum_mem_nonneg_of_subset_edgeSet hE
    (S := hypergraphConnEdges H X Y ∩ hypergraphIndEdges H (X ∩ Y)ᶜ)
    (Set.inter_subset_left.trans (hypergraphConnEdges_subset_edgeSet H X Y)) hw
  linarith

/-- Under nonnegative hyperedge weights, `hypergraphCut H w` is submodular on `Set.univ`. -/
theorem isSubmodularOn_hypergraphCut {H : Hypergraph V} (hE : E(H).Finite)
    {w : Set V → ℝ} (hw : ∀ F ∈ E(H), 0 ≤ w F) :
    IsSubmodularOn Set.univ (hypergraphCut H w) := by
  rw [isSubmodularOn_iff]
  intro X _ Y _
  have hd := hypergraphCut_add hE w X Y
  have hnn1 := finsum_mem_nonneg_of_subset_edgeSet hE
    (S := hypergraphConnEdges H X Y ∩ hypergraphIndEdges H (X ∪ Y))
    (Set.inter_subset_left.trans (hypergraphConnEdges_subset_edgeSet H X Y)) hw
  have hnn2 := finsum_mem_nonneg_of_subset_edgeSet hE
    (S := hypergraphConnEdges H X Y ∩ hypergraphIndEdges H (X ∩ Y)ᶜ)
    (Set.inter_subset_left.trans (hypergraphConnEdges_subset_edgeSet H X Y)) hw
  linarith

/-- Under nonnegative hyperedge weights, `hypergraphInduced H w` is monotone on `Set.univ`. -/
theorem monotoneOn_hypergraphInduced {H : Hypergraph V} (hE : E(H).Finite)
    {w : Set V → ℝ} (hw : ∀ F ∈ E(H), 0 ≤ w F) :
    MonotoneOn (hypergraphInduced H w) Set.univ := by
  intro X _ Y _ hXY
  classical
  rw [hypergraphInduced_apply, hypergraphInduced_apply,
    finsum_mem_subset_edgeSet hE (hypergraphIndEdges_subset_edgeSet H X),
    finsum_mem_subset_edgeSet hE (hypergraphIndEdges_subset_edgeSet H Y)]
  refine Finset.sum_le_sum fun F hF ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 ⟨h1.1, h1.2.trans hXY⟩
  · exact hw F (hE.mem_toFinset.mp hF)
  · exact le_rfl

/-- Under nonnegative hyperedge weights and nonempty hyperedges, `hypergraphIncident H w` is
monotone on `Set.univ`. -/
theorem monotoneOn_hypergraphIncident {H : Hypergraph V} (hE : E(H).Finite)
    (hne : H.HasNonemptyEdges) {w : Set V → ℝ} (hw : ∀ F ∈ E(H), 0 ≤ w F) :
    MonotoneOn (hypergraphIncident H w) Set.univ := by
  intro X _ Y _ hXY
  classical
  rw [hypergraphIncident_eq_finsum_inter_nonempty hE hne,
    hypergraphIncident_eq_finsum_inter_nonempty hE hne,
    finsum_mem_subset_edgeSet hE (S := {F ∈ E(H) | (F ∩ X).Nonempty}) (fun _ h ↦ h.1),
    finsum_mem_subset_edgeSet hE (S := {F ∈ E(H) | (F ∩ Y).Nonempty}) (fun _ h ↦ h.1)]
  refine Finset.sum_le_sum fun F hF ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    exact h2 ⟨h1.1, h1.2.mono (Set.inter_subset_inter_right F hXY)⟩
  · exact hw F (hE.mem_toFinset.mp hF)
  · exact le_rfl

end HypergraphFunctions

/-! ### 2. Weighted Simple-Graph Cut, Induced, and Incident Set Functions -/

section GraphFunctions

variable {V : Type*}

/-- Predicate asserting that an unordered pair `e : Sym2 V` crosses the cut `(X, Xᶜ)`, i.e., has
one endpoint in `X` and the other in `Xᶜ`. -/
def isCutEdge (X : Set V) (e : Sym2 V) : Prop :=
  (∃ u ∈ e, u ∈ X) ∧ (∃ v ∈ e, v ∉ X)

/-- Definitional unfolding of `isCutEdge`. -/
theorem isCutEdge_def (X : Set V) (e : Sym2 V) :
    isCutEdge X e = ((∃ u ∈ e, u ∈ X) ∧ (∃ v ∈ e, v ∉ X)) := by rfl

@[simp, grind =]
theorem isCutEdge_mk_iff (X : Set V) (u v : V) :
    isCutEdge X s(u, v) ↔ (u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X) := by
  simp only [isCutEdge_def, Sym2.mem_iff]
  constructor
  · rintro ⟨⟨a, rfl | rfl, ha⟩, ⟨b, rfl | rfl, hb⟩⟩
    · exact (hb ha).elim
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
    · exact (hb ha).elim
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact ⟨⟨u, Or.inl rfl, hu⟩, ⟨v, Or.inr rfl, hv⟩⟩
    · exact ⟨⟨v, Or.inr rfl, hv⟩, ⟨u, Or.inl rfl, hu⟩⟩

/-- Weighted cut function `d_{G, w}(X)` of a finite simple graph `G`: sum of `w e` over edges in
`G.edgeFinset` with one endpoint in `X` and one in `Xᶜ`. -/
noncomputable def graphCut (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (X : Set V) : ℝ :=
  by classical exact ∑ e ∈ G.edgeFinset, if isCutEdge X e then w e else 0

/-- Definitional unfolding of `graphCut`. -/
theorem graphCut_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) :
    graphCut G w = fun X ↦ by
      classical exact ∑ e ∈ G.edgeFinset, if isCutEdge X e then w e else 0 := by rfl

/-- Pointwise evaluation of `graphCut`. -/
@[grind =]
theorem graphCut_apply (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (X : Set V) :
    graphCut G w X = by
      classical exact ∑ e ∈ G.edgeFinset, if isCutEdge X e then w e else 0 := by rfl

/-- Weighted induced-edge function `i_{G, w}(X)` of a finite simple graph `G`: sum of `w e` over
edges in `G.edgeFinset` with both endpoints in `X`. -/
noncomputable def graphInduced (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (X : Set V) : ℝ :=
  by classical exact ∑ e ∈ G.edgeFinset, if ∀ u ∈ e, u ∈ X then w e else 0

/-- Definitional unfolding of `graphInduced`. -/
theorem graphInduced_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) :
    graphInduced G w = fun X ↦ by
      classical exact ∑ e ∈ G.edgeFinset, if ∀ u ∈ e, u ∈ X then w e else 0 := by rfl

/-- Pointwise evaluation of `graphInduced`. -/
@[grind =]
theorem graphInduced_apply (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (X : Set V) :
    graphInduced G w X = by
      classical exact ∑ e ∈ G.edgeFinset, if ∀ u ∈ e, u ∈ X then w e else 0 := by rfl

/-- Weighted incident-edge function `e_{G, w}(X)` of a finite simple graph `G`: sum of `w e` over
edges in `G.edgeFinset` with at least one endpoint in `X`. -/
noncomputable def graphIncident (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (X : Set V) : ℝ :=
  by classical exact ∑ e ∈ G.edgeFinset, if ∃ u ∈ e, u ∈ X then w e else 0

/-- Definitional unfolding of `graphIncident`. -/
theorem graphIncident_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) :
    graphIncident G w = fun X ↦ by
      classical exact ∑ e ∈ G.edgeFinset, if ∃ u ∈ e, u ∈ X then w e else 0 := by rfl

/-- Pointwise evaluation of `graphIncident`. -/
@[grind =]
theorem graphIncident_apply (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (X : Set V) :
    graphIncident G w X = by
      classical exact ∑ e ∈ G.edgeFinset, if ∃ u ∈ e, u ∈ X then w e else 0 := by rfl

section GraphProperties

variable (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

@[simp, grind =]
theorem graphCut_empty (w : Sym2 V → ℝ) : graphCut G w ∅ = 0 := by
  classical
  rw [graphCut_apply]
  exact Finset.sum_eq_zero fun e _ ↦ by
    have h : ¬ isCutEdge (∅ : Set V) e := fun h ↦ by obtain ⟨⟨u, -, hu⟩, -⟩ := h; exact hu
    simp [h]

@[simp, grind =]
theorem graphCut_univ (w : Sym2 V → ℝ) : graphCut G w Set.univ = 0 := by
  classical
  rw [graphCut_apply]
  exact Finset.sum_eq_zero fun e _ ↦ by
    have h : ¬ isCutEdge (Set.univ : Set V) e := fun h ↦ by
      obtain ⟨-, ⟨v, -, hv⟩⟩ := h; exact hv (Set.mem_univ v)
    simp [h]

/-- Complement symmetry `d_{G, w}(Xᶜ) = d_{G, w}(X)`. -/
theorem graphCut_compl (w : Sym2 V → ℝ) (X : Set V) :
    graphCut G w Xᶜ = graphCut G w X := by
  classical
  rw [graphCut_apply, graphCut_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hiff : isCutEdge Xᶜ e ↔ isCutEdge X e := by
    simp only [isCutEdge_def, Set.mem_compl_iff, not_not, and_comm]
  simp [hiff]

@[simp, grind =]
theorem graphInduced_empty (w : Sym2 V → ℝ) : graphInduced G w ∅ = 0 := by
  classical
  rw [graphInduced_apply]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  split_ifs with h
  · exact (h u (Sym2.mem_mk_left u v)).elim
  · rfl

@[simp, grind =]
theorem graphInduced_univ (w : Sym2 V → ℝ) :
    graphInduced G w Set.univ = G.totalEdgeWeight w := by
  classical
  rw [graphInduced_apply, SimpleGraph.totalEdgeWeight_eq_sum_edgeFinset]
  exact Finset.sum_congr rfl fun e _ ↦ by simp

@[simp, grind =]
theorem graphIncident_empty (w : Sym2 V → ℝ) : graphIncident G w ∅ = 0 := by
  classical
  rw [graphIncident_apply]
  exact Finset.sum_eq_zero fun e _ ↦ by simp

@[simp, grind =]
theorem graphIncident_univ (w : Sym2 V → ℝ) :
    graphIncident G w Set.univ = G.totalEdgeWeight w := by
  classical
  rw [graphIncident_apply, SimpleGraph.totalEdgeWeight_eq_sum_edgeFinset]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  simp

/-- `e_{G, w}(X) = i_{G, w}(X) + d_{G, w}(X)` for every `X : Set V`. -/
theorem graphIncident_eq_induced_add_cut (w : Sym2 V → ℝ) (X : Set V) :
    graphIncident G w X = graphInduced G w X + graphCut G w X := by
  classical
  rw [graphIncident_apply, graphInduced_apply, graphCut_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp [hu, hv]

/-- `d_{G, w}(X) = e_{G, w}(X) - i_{G, w}(X)` for every `X : Set V`. -/
theorem graphCut_eq_incident_sub_induced (w : Sym2 V → ℝ) (X : Set V) :
    graphCut G w X = graphIncident G w X - graphInduced G w X := by
  linarith [graphIncident_eq_induced_add_cut G w X]

/-- Bridge to Mathlib's `SimpleGraph.between`: under unit weights, `graphCut G (fun _ ↦ 1) X`
equals the edge cardinality `(G.between X Xᶜ).edgeSet.ncard`. -/
theorem graphCut_one_eq_between_ncard (X : Set V) :
    graphCut G (fun _ ↦ 1) X = ((G.between X Xᶜ).edgeSet.ncard : ℝ) := by
  classical
  rw [graphCut_apply]
  have hcard : (∑ e ∈ G.edgeFinset, if isCutEdge X e then (1 : ℝ) else 0) =
      ((G.edgeFinset.filter (isCutEdge X)).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hcard]
  congr 1
  rw [Set.ncard_eq_toFinset_card' (G.between X Xᶜ).edgeSet]
  congr 1
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    isCutEdge_mk_iff, Set.mem_toFinset, SimpleGraph.between_adj, Set.mem_compl_iff]

/-- Bridge to Mathlib's `(G.between X Xᶜ).edgeFinset` when membership in `X` is decidable. -/
theorem graphCut_one_eq_between_edgeFinset_card (X : Set V) [DecidablePred (· ∈ X)]
    [DecidablePred (· ∈ Xᶜ)] :
    graphCut G (fun _ ↦ 1) X = (#(G.between X Xᶜ).edgeFinset : ℝ) := by
  rw [graphCut_one_eq_between_ncard G X]
  congr 1
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

/-- Vertex-degree sum identity: `e_{G, w}(X) + i_{G, w}(X) = ∑ v ∈ X, d_{G, w}({v})`. -/
theorem graphIncident_add_graphInduced_eq_sum_singleton_cut (w : Sym2 V → ℝ) (X : Set V) :
    graphIncident G w X + graphInduced G w X =
      ∑ v ∈ (Set.toFinite X).toFinset, graphCut G w {v} := by
  classical
  rw [graphIncident_apply, graphInduced_apply, ← Finset.sum_add_distrib]
  simp_rw [graphCut_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := (SimpleGraph.mem_edgeFinset.mp he).ne
  have hterm : ∀ x : V,
      (if isCutEdge ({x} : Set V) s(u, v) then w s(u, v) else 0) =
        if x = u ∨ x = v then w s(u, v) else 0 := fun x ↦ by
    have hiff : isCutEdge ({x} : Set V) s(u, v) ↔ x = u ∨ x = v := by
      simp only [isCutEdge_mk_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, huv.symm⟩
        · exact Or.inr ⟨huv, rfl⟩
    simp [hiff]
  simp_rw [hterm]
  have hsum_rhs : (∑ x ∈ (Set.toFinite X).toFinset, if x = u ∨ x = v then w s(u, v) else 0) =
      (if u ∈ X then w s(u, v) else 0) + (if v ∈ X then w s(u, v) else 0) := by
    have hfilt : ((Set.toFinite X).toFinset.filter (fun x ↦ x = u ∨ x = v)) =
        (if u ∈ X then {u} else ∅) ∪ (if v ∈ X then {v} else ∅) := by
      ext x
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_union]
      by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
      · simp only [hu, hv, ↓reduceIte, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (· ▸ hu) (· ▸ hv), h⟩⟩
      · simp only [hu, hv, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty, or_false]
        exact ⟨fun h ↦ h.2.elim id (fun hxv ↦ (hv (hxv ▸ h.1)).elim),
          fun hxu ↦ ⟨hxu ▸ hu, Or.inl hxu⟩⟩
      · simp only [hu, hv, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty, false_or]
        exact ⟨fun h ↦ h.2.elim (fun hxu ↦ (hu (hxu ▸ h.1)).elim) id,
          fun hxv ↦ ⟨hxv ▸ hv, Or.inr hxv⟩⟩
      · simp only [hu, hv, ↓reduceIte, Finset.notMem_empty, or_self, iff_false, not_and]
        intro hxX hEq
        exact hEq.elim (fun hxu ↦ hu (hxu ▸ hxX)) (fun hxv ↦ hv (hxv ▸ hxX))
    rw [← Finset.sum_filter, hfilt, Finset.sum_union]
    · by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp [hu, hv]
    · by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp [hu, hv, huv]
  rw [hsum_rhs]
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp [hu, hv, Sym2.mem_iff]

/-- Weighted handshaking identity: `∑ v : V, d_{G, w}({v}) = 2 * w(E)`. -/
theorem sum_graphCut_singleton (w : Sym2 V → ℝ) :
    ∑ v : V, graphCut G w {v} = 2 * G.totalEdgeWeight w := by
  have h := graphIncident_add_graphInduced_eq_sum_singleton_cut G w Set.univ
  have hfin : (Set.toFinite (Set.univ : Set V)).toFinset = Finset.univ := by
    ext v; simp
  rw [graphIncident_univ, graphInduced_univ, hfin] at h
  linarith

/-- For nonnegative edge weights, `e_{G, w} + i_{G, w}` is a nonnegative charge on `Set.univ`. -/
theorem isNonnegChargeOn_graphIncident_add_graphInduced {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    IsNonnegChargeOn Set.univ (graphIncident G w + graphInduced G w) := by
  classical
  have hcut_nn : ∀ X : Set V, 0 ≤ graphCut G w X := fun X ↦ by
    rw [graphCut_apply]
    refine Finset.sum_nonneg fun e he ↦ ?_
    split_ifs
    · exact hw e he
    · exact le_rfl
  refine ⟨⟨?_, fun A _ B _ hdj ↦ ?_⟩, fun X _ ↦ ?_⟩
  · simp only [Pi.add_apply, graphIncident_empty, graphInduced_empty, add_zero]
  · simp only [Pi.add_apply, graphIncident_add_graphInduced_eq_sum_singleton_cut]
    have hU : (Set.toFinite (A ∪ B)).toFinset =
        (Set.toFinite A).toFinset ∪ (Set.toFinite B).toFinset := by
      ext v; simp
    have hdj' : Disjoint (Set.toFinite A).toFinset (Set.toFinite B).toFinset := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      exact Set.disjoint_left.mp hdj ((Set.toFinite A).mem_toFinset.mp hvA)
        ((Set.toFinite B).mem_toFinset.mp hvB)
    rw [hU, Finset.sum_union hdj']
  · simp only [Pi.add_apply, graphIncident_add_graphInduced_eq_sum_singleton_cut]
    exact Finset.sum_nonneg fun v _ ↦ hcut_nn {v}

/-- Under nonnegative edge weights, `graphInduced G w` is increasing on `Set.univ`. -/
theorem monotoneOn_graphInduced {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    MonotoneOn (graphInduced G w) Set.univ := by
  intro X _ Y _ hXY
  classical
  rw [graphInduced_apply, graphInduced_apply]
  refine Finset.sum_le_sum fun e he ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 fun u hu ↦ hXY (h1 u hu))
  · exact hw e he
  · exact le_rfl

/-- Under nonnegative edge weights, `graphIncident G w` is increasing on `Set.univ`. -/
theorem monotoneOn_graphIncident {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    MonotoneOn (graphIncident G w) Set.univ := by
  intro X _ Y _ hXY
  classical
  rw [graphIncident_apply, graphIncident_apply]
  refine Finset.sum_le_sum fun e he ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · obtain ⟨u, hue, huX⟩ := h1
    exact False.elim (h2 ⟨u, hue, hXY huX⟩)
  · exact hw e he
  · exact le_rfl

private lemma bool_supermod_ind (a b c d : Bool) {w : ℝ} (hw : 0 ≤ w) :
    (if a && b then w else 0) + (if c && d then w else 0) ≤
      (if (a || c) && (b || d) then w else 0) + (if (a && c) && (b && d) then w else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [hw]

private lemma bool_submod_inc (a b c d : Bool) {w : ℝ} (hw : 0 ≤ w) :
    (if (a || c) || (b || d) then w else 0) + (if (a && c) || (b && d) then w else 0) ≤
      (if a || b then w else 0) + (if c || d then w else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [hw]

/-- Under nonnegative edge weights, `graphInduced G w` is supermodular on `Set.univ`. -/
theorem isSupermodularOn_graphInduced {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    IsSupermodularOn Set.univ (graphInduced G w) := by
  rw [isSupermodularOn_iff]
  intro X _ Y _
  classical
  simp only [graphInduced_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  have hwe : 0 ≤ w s(u, v) := hw s(u, v) he
  have hterm : ∀ Z : Set V,
      (if ∀ z ∈ s(u, v), z ∈ Z then w s(u, v) else 0) =
        if decide (u ∈ Z) && decide (v ∈ Z) then w s(u, v) else 0 := fun Z ↦ by
    refine if_congr ?_ rfl rfl
    simp only [Sym2.mem_iff, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩,
      fun ⟨hu, hv⟩ z hz ↦ hz.elim (· ▸ hu) (· ▸ hv)⟩
  have hdec_and : ∀ p q : Prop, decide (p ∧ q) = (decide p && decide q) := fun p q ↦ by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  have hdec_or : ∀ p q : Prop, decide (p ∨ q) = (decide p || decide q) := fun p q ↦ by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  rw [hterm X, hterm Y, hterm (X ∩ Y), hterm (X ∪ Y)]
  simp only [Set.mem_inter_iff, Set.mem_union, hdec_and, hdec_or]
  exact bool_supermod_ind (decide (u ∈ X)) (decide (v ∈ X)) (decide (u ∈ Y)) (decide (v ∈ Y)) hwe

/-- Under nonnegative edge weights, `graphIncident G w` is submodular on `Set.univ`. -/
theorem isSubmodularOn_graphIncident {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    IsSubmodularOn Set.univ (graphIncident G w) := by
  rw [isSubmodularOn_iff]
  intro X _ Y _
  classical
  simp only [graphIncident_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  have hwe : 0 ≤ w s(u, v) := hw s(u, v) he
  have hterm : ∀ Z : Set V,
      (if ∃ z ∈ s(u, v), z ∈ Z then w s(u, v) else 0) =
        if decide (u ∈ Z) || decide (v ∈ Z) then w s(u, v) else 0 := fun Z ↦ by
    refine if_congr ?_ rfl rfl
    simp only [Sym2.mem_iff, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨z, hz, hzZ⟩ ↦ hz.elim (fun h ↦ Or.inl (h ▸ hzZ)) (fun h ↦ Or.inr (h ▸ hzZ)),
      fun h ↦ h.elim (fun hu ↦ ⟨u, Or.inl rfl, hu⟩) (fun hv ↦ ⟨v, Or.inr rfl, hv⟩)⟩
  have hdec_and : ∀ p q : Prop, decide (p ∧ q) = (decide p && decide q) := fun p q ↦ by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  have hdec_or : ∀ p q : Prop, decide (p ∨ q) = (decide p || decide q) := fun p q ↦ by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  rw [hterm X, hterm Y, hterm (X ∩ Y), hterm (X ∪ Y)]
  simp only [Set.mem_inter_iff, Set.mem_union, hdec_and, hdec_or]
  exact bool_submod_inc (decide (u ∈ X)) (decide (v ∈ X)) (decide (u ∈ Y)) (decide (v ∈ Y)) hwe

/-- Under nonnegative edge weights, `graphCut G w` is submodular on `Set.univ`. -/
theorem isSubmodularOn_graphCut {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    IsSubmodularOn Set.univ (graphCut G w) := by
  have heq : graphCut G w = graphIncident G w + (-graphInduced G w) := by
    ext X
    simp only [Pi.add_apply, Pi.neg_apply, graphCut_eq_incident_sub_induced, sub_eq_add_neg]
  rw [heq]
  exact (isSubmodularOn_graphIncident G hw).add
    ((isSubmodularOn_neg_iff Set.univ (graphInduced G w)).mpr
      (isSupermodularOn_graphInduced G hw))

end GraphProperties

end GraphFunctions

/-! ### 3. Finite Warm-up Monotonic Decompositions -/

section FiniteWarmup

/-- Finite-domain warm-up: for any submodular `φ : Set J → ℝ` on a finite type `J` with `φ ∅ = 0`,
for sufficiently large `c > 0`, `φ₁(X) = φ(X) + c * |X|` and `φ₂(X) = -c * |X|` yield both a
monotonic sum-decomposition `φ = φ₁ + φ₂` and a monotonic diff-decomposition `φ = φ₁ - (-φ₂)`. -/
theorem finite_warmup_monotonic_decompositions {J : Type*} [Finite J] {φ : Set J → ℝ}
    (hsub : IsSubmodularOn Set.univ φ) (h0 : φ ∅ = 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
      let φ₁ : Set J → ℝ := fun X ↦ φ X + c * ((Set.toFinite X).toFinset.card : ℝ)
      let φ₂ : Set J → ℝ := fun X ↦ -(c * ((Set.toFinite X).toFinset.card : ℝ))
      IsSumDecompOn Set.univ φ φ₁ φ₂ ∧ IsDiffDecompOn Set.univ φ φ₁ (-φ₂) := by
  classical
  let c₀ : ℝ := 2 * supNormOn Set.univ φ + 1
  have hc₀ : 0 < c₀ := by linarith [supNormOn_nonneg Set.univ φ]
  have hbdd : IsBoundedOn Set.univ φ := isBoundedOn_univ_of_finite φ
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  have hc_pos : 0 ≤ c := hc₀.le.trans hc
  let cardR : Set J → ℝ := fun X ↦ ((Set.toFinite X).toFinset.card : ℝ)
  have hcard_mod : IsModularOn Set.univ cardR := by
    rw [isModularOn_iff]
    intro A _ B _
    have hU : (Set.toFinite (A ∪ B)).toFinset =
        (Set.toFinite A).toFinset ∪ (Set.toFinite B).toFinset := by ext x; simp
    have hI : (Set.toFinite (A ∩ B)).toFinset =
        (Set.toFinite A).toFinset ∩ (Set.toFinite B).toFinset := by ext x; simp
    simp only [cardR, hU, hI]
    exact_mod_cast Finset.card_union_add_card_inter _ _
  have hcard_mono : MonotoneOn cardR Set.univ := fun A _ B _ hAB ↦ by
    dsimp only [cardR]
    exact_mod_cast Finset.card_le_card fun x hx ↦ by
      rw [Set.Finite.mem_toFinset] at hx ⊢
      exact hAB hx
  let φ₁ : Set J → ℝ := fun X ↦ φ X + c * cardR X
  let φ₂ : Set J → ℝ := fun X ↦ -(c * cardR X)
  have hsub1 : IsSubmodularOn Set.univ φ₁ :=
    hsub.add (hcard_mod.smul c).isSubmodularOn
  have hsub2 : IsSubmodularOn Set.univ φ₂ :=
    (hcard_mod.smul c).neg.isSubmodularOn
  have hsub_neg2 : IsSubmodularOn Set.univ (-φ₂) := by
    have hneg : -φ₂ = c • cardR := by ext X; simp [φ₂]
    rw [hneg]
    exact (hcard_mod.smul c).isSubmodularOn
  have hmono1 : MonotoneOn φ₁ Set.univ := by
    intro X _ Y _ hXY
    by_cases heq : X = Y
    · subst heq; exact le_rfl
    · have hss : (Set.toFinite X).toFinset ⊂ (Set.toFinite Y).toFinset := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun hfin ↦ heq ?_⟩
        · rw [Set.Finite.mem_toFinset] at hx ⊢; exact hXY hx
        · ext x
          have := Finset.ext_iff.mp hfin x
          simpa using this
      have hlt : (Set.toFinite X).toFinset.card + 1 ≤ (Set.toFinite Y).toFinset.card :=
        Finset.card_lt_card hss
      have hdiff : (1 : ℝ) ≤ cardR Y - cardR X := by
        have hR : ((Set.toFinite X).toFinset.card : ℝ) + 1 ≤
            ((Set.toFinite Y).toFinset.card : ℝ) := by exact_mod_cast hlt
        dsimp only [cardR]; linarith
      have hx := (abs_le.mp (abs_le_supNormOn hbdd (Set.mem_univ X))).2
      have hy := (abs_le.mp (abs_le_supNormOn hbdd (Set.mem_univ Y))).1
      have hphi : φ X - φ Y ≤ c := by dsimp only [c₀] at hc; linarith
      have hcmul : c ≤ c * (cardR Y - cardR X) := le_mul_of_one_le_right hc_pos hdiff
      dsimp only [φ₁]; linarith
  have hanti2 : AntitoneOn φ₂ Set.univ := fun X _ Y _ hXY ↦ by
    dsimp only [φ₂]
    linarith [mul_le_mul_of_nonneg_left (hcard_mono (Set.mem_univ X) (Set.mem_univ Y) hXY) hc_pos]
  have hmono_neg2 : MonotoneOn (-φ₂) Set.univ := (monotoneOn_neg_iff φ₂ Set.univ).mpr hanti2
  have h1_empty : φ₁ ∅ = 0 := by simp [φ₁, cardR, h0]
  have h2_empty : φ₂ ∅ = 0 := by simp [φ₂, cardR]
  refine ⟨⟨hsub1, hsub2, hmono1, hanti2, h1_empty, h2_empty, fun X _ ↦ by dsimp [φ₁, φ₂]; ring⟩,
    ⟨hsub1, hsub_neg2, hmono1, hmono_neg2, h1_empty, by simp,
      fun X _ ↦ by dsimp [φ₁, φ₂]; ring⟩⟩

end FiniteWarmup


end Papers.arxiv_2406_04728
