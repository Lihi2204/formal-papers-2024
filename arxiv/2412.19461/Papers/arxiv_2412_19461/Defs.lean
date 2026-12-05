module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxi Nie, "On Tight Tree‐Complete
   Hypergraph Ramsey Numbers", arXiv:2412.19461, https://arxiv.org/abs/2412.19461, DOI:
   https://doi.org/10.1002/jgt.70054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.TightTree
public import PaperLib.Combinatorics.Hypergraph.TuranDensity

import PaperLib.Combinatorics.GirthRamseyTheory.ForestRamsey
import PaperLib.Combinatorics.Ramsey.HypergraphRamsey

/-!
# Tight Tree–Complete Hypergraph Ramsey Numbers: Core Definitions and Ramsey API

This module formalizes the foundational definitions, structural invariants, Chvátal's exact `2`-tree
specialization, and open problems from Jiaxi Nie, *On tight tree-complete hypergraph Ramsey
numbers* (`arXiv:2412.19461`), built on `TauCeti.UniformHypergraph`:

1. **Hypergraph independence number (`indepNumber`)**: maximum cardinality of a strong independent
   set `I : Finset V` (`H.IsStrongIndep I`), attainment under `1 ≤ r`, threshold equivalences,
   evaluations on empty and complete hypergraphs, edge antitonicity, and isomorphism invariance.
2. **Non-trivial uniform hypergraphs (`IsNontrivial`)**: nonemptiness of the edge set together with
   empty total edge intersection (`∀ u, ∃ e ∈ H.edges, u ∉ e`), equivalence with `inf' = ∅`,
   transport along `activeCore`, `mapEmb`, `mapEquiv`, and `Iso`, minimum edge-count bounds
   (`2 ≤ #H.edges` for `1 ≤ r`, `r + 1 ≤ #T.edges` and `3 ≤ #T.edges` for non-trivial tight
   `r`-trees), and non-triviality of tight paths `tightPath r l` (`2 * r ≤ l`).
3. **Tight-tree transport (`isTightTree_mapEmb_iff`, `isTightTree_activeCore_iff`)**: invariance of
   `TauCeti.UniformHypergraph.IsTightTree` under vertex embeddings and isolated-vertex deletion.
4. **Copy containment and `$F$-free` hypergraphs (`ContainsCopy`, `IsFreeOf`)**: embedding of
   `F.activeCore` into `H`, realization of embedded copies as subhypergraphs of `H` preserving edge
   count, `IsTightTree`, and `IsNontrivial`, transitivity, monotonicity, and isomorphism invariance.
5. **Hypergraph–complete Ramsey numbers (`IsRamseyAt`, `ramseyNumber`)**: unconditional finiteness
   of `R(F, n)` via `Finset.hypergraphRamsey₂`, monotonicity in `N` and `n`, threshold equivalences,
   finite-type upper and lower bound builders, boundary evaluations, and isomorphism invariance.
6. **Chvátal's `2`-uniform tight-tree theorem (`ramseyNumber_eq_of_isTightTree_two`)**: exact
   evaluation `R(T, n) = #T.edges * (n - 1) + 1` for every tight `2`-tree `T` and `1 ≤ n`.
7. **Open conjectures and questions**: `TightTreeRamseyConjecture`, `KalaiTightTreeConjecture`,
   `TightTreeRamseyLinearEdgeQuestion`, and `exists_linear_edge_lower_bound_two` (`r = 2`).

## Main declarations

- `Papers.arxiv_2412_19461.indepNumber`, `le_indepNumber_iff`, `indepNumber_lt_iff`,
  `indepNumber_empty`, `indepNumber_complete`, `indepNumber_congr`
- `Papers.arxiv_2412_19461.IsNontrivial`, `isNontrivial_iff_of_isTightTree`,
  `isNontrivial_iff_inf'_eq_empty`, `three_le_card_edges_of_isTightTree_of_isNontrivial`,
  `not_isNontrivial_of_isTightTree_of_card_edges_le_two`
- `Papers.arxiv_2412_19461.isTightTree_mapEmb_iff`, `isTightTree_activeCore_iff`
- `Papers.arxiv_2412_19461.ContainsCopy`, `IsFreeOf`, `exists_subhypergraph_of_containsCopy`,
  `ContainsCopy.trans`, `IsFreeOf.mono_edges`, `IsFreeOf.congr_left`, `IsFreeOf.congr_right`
- `Papers.arxiv_2412_19461.IsRamseyAt`, `ramseyNumber`, `exists_isRamseyAt`,
  `ramseyNumber_le_iff`, `lt_ramseyNumber_iff`, `ramseyNumber_mono`,
  `ramseyNumber_le_of_forall_isFreeOf_le_indepNumber`,
  `card_add_one_le_ramseyNumber_of_isFreeOf_of_indepNumber_lt`
- `Papers.arxiv_2412_19461.ramseyNumber_eq_of_isTightTree_two`
- `Papers.arxiv_2412_19461.TightTreeRamseyConjecture`, `KalaiTightTreeConjecture`,
  `TightTreeRamseyLinearEdgeQuestion`, `exists_linear_edge_lower_bound_two`

## Source correspondence

All references below refer to `main.tex`:

- Section 1, line 80: `indepNumber`, `ContainsCopy`, `IsFreeOf`, `IsRamseyAt`, `ramseyNumber`.
- Section 1, line 82: `ramseyNumber_eq_of_isTightTree_two`.
- Section 1, Definition 1 and Eq. (1) (lines 84–89): reused via
  `TauCeti.UniformHypergraph.IsTightTreeOrdering` and `TauCeti.UniformHypergraph.IsTightTree`, with
  `isTightTree_mapEmb_iff` and `isTightTree_activeCore_iff`.
- Section 1, line 91 & line 108: `IsNontrivial`,
  `not_isNontrivial_of_isTightTree_of_card_edges_le_two`,
  `three_le_card_edges_of_isTightTree_of_isNontrivial`.
- Section 1, Conjecture 1 (lines 101–106): `TightTreeRamseyConjecture`.
- Section 2, Conjecture 2 (lines 121–123): `KalaiTightTreeConjecture`.
- Section 5, Question 3 (lines 519–524): `TightTreeRamseyLinearEdgeQuestion`,
  `exists_linear_edge_lower_bound_two`.
-/

public section

open Finset

namespace Papers.arxiv_2412_19461

/-! ### 1. Hypergraph independence number -/

section IndepNumber

variable {r : ℕ} {U V : Type*}

/-- The independence number `\alpha(H)` of an `r`-uniform hypergraph `H`: the supremum of the
cardinalities of finite strong independent vertex subsets `I : Finset V` containing no hyperedge
of `H`. -/
noncomputable def indepNumber (H : TauCeti.UniformHypergraph r V) : ℕ :=
  sSup {k : ℕ | ∃ I : Finset V, H.IsStrongIndep I ∧ #I = k}

/-- Definitional unfolding of `indepNumber H`. -/
lemma indepNumber_def (H : TauCeti.UniformHypergraph r V) :
    indepNumber H = sSup {k : ℕ | ∃ I : Finset V, H.IsStrongIndep I ∧ #I = k} := by rfl

private lemma bddAbove_indepSizes [Finite V] (H : TauCeti.UniformHypergraph r V) :
    BddAbove {k : ℕ | ∃ I : Finset V, H.IsStrongIndep I ∧ #I = k} := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V, by rintro _ ⟨I, _, rfl⟩; exact I.card_le_univ⟩

/-- Every strong independent set of `H` has cardinality at most `indepNumber H`. -/
theorem card_le_indepNumber_of_isStrongIndep [Finite V] {H : TauCeti.UniformHypergraph r V}
    {I : Finset V} (hI : H.IsStrongIndep I) : #I ≤ indepNumber H :=
  le_csSup (bddAbove_indepSizes H) ⟨I, hI, rfl⟩

/-- Upper-bound characterization: `indepNumber H ≤ n` iff every strong independent set has size
at most `n`. -/
theorem indepNumber_le_iff [Finite V] {H : TauCeti.UniformHypergraph r V} {n : ℕ} :
    indepNumber H ≤ n ↔ ∀ I : Finset V, H.IsStrongIndep I → #I ≤ n := by
  refine ⟨fun h I hI ↦ (card_le_indepNumber_of_isStrongIndep hI).trans h, fun h ↦ ?_⟩
  rw [indepNumber_def]
  rcases Set.eq_empty_or_nonempty {k : ℕ | ∃ I : Finset V, H.IsStrongIndep I ∧ #I = k} with
    hempty | hne
  · rw [hempty]; simp
  · refine csSup_le hne ?_; rintro _ ⟨I, hI, rfl⟩; exact h I hI

/-- The independence number of `H` never exceeds `Fintype.card V`. -/
theorem indepNumber_le_card [Fintype V] (H : TauCeti.UniformHypergraph r V) :
    indepNumber H ≤ Fintype.card V :=
  indepNumber_le_iff.mpr fun I _ ↦ I.card_le_univ

/-- For `1 ≤ r`, `indepNumber H` is attained by a strong independent set of `H`. -/
theorem exists_isStrongIndep_card_eq_indepNumber [Finite V] (H : TauCeti.UniformHypergraph r V)
    (hr : 1 ≤ r) : ∃ I : Finset V, H.IsStrongIndep I ∧ #I = indepNumber H := by
  have hne : ({k : ℕ | ∃ I : Finset V, H.IsStrongIndep I ∧ #I = k}).Nonempty :=
    ⟨0, ⟨∅, H.isStrongIndep_empty hr, card_empty⟩⟩
  exact Nat.sSup_mem hne (bddAbove_indepSizes H)

/-- For `1 ≤ r`, `n ≤ indepNumber H` iff `H` has a strong independent set of size at least `n`. -/
theorem le_indepNumber_iff [Finite V] {H : TauCeti.UniformHypergraph r V} {n : ℕ} (hr : 1 ≤ r) :
    n ≤ indepNumber H ↔ ∃ I : Finset V, H.IsStrongIndep I ∧ n ≤ #I := by
  refine ⟨fun h ↦ ?_, fun ⟨I, hI, hn⟩ ↦ hn.trans (card_le_indepNumber_of_isStrongIndep hI)⟩
  obtain ⟨I, hI, hcard⟩ := exists_isStrongIndep_card_eq_indepNumber H hr
  exact ⟨I, hI, h.trans_eq hcard.symm⟩

/-- For `1 ≤ r`, `n ≤ indepNumber H` iff `H` has a strong independent set of size `n`. -/
theorem le_indepNumber_iff_exists_card_eq [Finite V] {H : TauCeti.UniformHypergraph r V} {n : ℕ}
    (hr : 1 ≤ r) : n ≤ indepNumber H ↔ ∃ I : Finset V, H.IsStrongIndep I ∧ #I = n := by
  rw [le_indepNumber_iff hr]
  refine ⟨fun ⟨J, hJ, hnJ⟩ ↦ ?_, fun ⟨I, hI, hEq⟩ ↦ ⟨I, hI, hEq.symm.le⟩⟩
  obtain ⟨I, hIJ, hIcard⟩ := exists_subset_card_eq hnJ
  exact ⟨I, hJ.subset hIJ, hIcard⟩

/-- For `1 ≤ r`, `indepNumber H < n` iff every strong independent set of `H` has size `< n`. -/
theorem indepNumber_lt_iff [Finite V] {H : TauCeti.UniformHypergraph r V} {n : ℕ} (hr : 1 ≤ r) :
    indepNumber H < n ↔ ∀ I : Finset V, H.IsStrongIndep I → #I < n := by
  rw [← not_le, le_indepNumber_iff hr]; push Not; rfl

/-- For `1 ≤ r`, `empty r V` has independence number `Fintype.card V`. -/
@[simp, grind =] theorem indepNumber_empty [Fintype V] (hr : 1 ≤ r) :
    indepNumber (TauCeti.UniformHypergraph.empty r V) = Fintype.card V := by
  refine le_antisymm (indepNumber_le_card _) ((le_indepNumber_iff hr).mpr ⟨univ, ?_, card_univ.ge⟩)
  exact TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun _ he ↦
    absurd he (by rw [TauCeti.UniformHypergraph.edges_empty]; exact notMem_empty _)

/-- For `1 ≤ r`, `complete r V` has independence number `min (Fintype.card V) (r - 1)`. -/
@[simp, grind =] theorem indepNumber_complete [Fintype V] (hr : 1 ≤ r) :
    indepNumber (TauCeti.UniformHypergraph.complete r V) = min (Fintype.card V) (r - 1) := by
  apply le_antisymm
  · refine le_min (indepNumber_le_card _) (indepNumber_le_iff.mpr fun I hI ↦ ?_)
    by_contra! hlt
    obtain ⟨e, heI, her⟩ := exists_subset_card_eq (show r ≤ #I by omega)
    exact TauCeti.UniformHypergraph.isStrongIndep_iff.mp hI e
      (TauCeti.UniformHypergraph.mem_edges_complete.mpr her) heI
  · have hmin : min (Fintype.card V) (r - 1) ≤ #(univ : Finset V) := by
      rw [card_univ]; exact min_le_left _ _
    obtain ⟨I, -, hIcard⟩ := exists_subset_card_eq hmin
    refine (le_indepNumber_iff_exists_card_eq hr).mpr
      ⟨I, TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e he heI ↦ ?_, hIcard⟩
    have her : #e = r := TauCeti.UniformHypergraph.mem_edges_complete.mp he
    have hle : #e ≤ #I := card_le_card heI
    have hIr : #I ≤ r - 1 := hIcard.trans_le (min_le_right _ _)
    omega

/-- Adding hyperedges can only decrease or preserve `indepNumber`. -/
theorem indepNumber_anti_edges [Finite V] {H₁ H₂ : TauCeti.UniformHypergraph r V}
    (h : H₁.edges ⊆ H₂.edges) : indepNumber H₂ ≤ indepNumber H₁ :=
  indepNumber_le_iff.mpr fun _ hI ↦ card_le_indepNumber_of_isStrongIndep <|
    TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e he heI ↦
      TauCeti.UniformHypergraph.isStrongIndep_iff.mp hI e (h he) heI

private lemma indepNumber_le_of_iso [Finite U] [Finite V] {H₁ : TauCeti.UniformHypergraph r U}
    {H₂ : TauCeti.UniformHypergraph r V} (φ : H₁.Iso H₂) : indepNumber H₁ ≤ indepNumber H₂ := by
  refine indepNumber_le_iff.mpr fun I hI ↦ ?_
  rw [← card_map φ.toEquiv.toEmbedding]
  refine card_le_indepNumber_of_isStrongIndep <|
    TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e' he' he'sub ↦ ?_
  have he : e'.map φ.toEquiv.symm.toEmbedding ∈ H₁.edges := by
    have hback : (e'.map φ.toEquiv.symm.toEmbedding).map φ.toEquiv.toEmbedding = e' := by
      ext b; simp
    exact φ.map_mem_edges_iff.mp (hback.symm ▸ he')
  refine TauCeti.UniformHypergraph.isStrongIndep_iff.mp hI _ he fun a ha ↦ ?_
  rcases mem_map.mp ha with ⟨b, hb, rfl⟩
  rcases mem_map.mp (he'sub hb) with ⟨a', ha', hφ⟩
  exact (show φ.toEquiv.symm b = a' by rw [← hφ]; exact φ.toEquiv.symm_apply_apply a') ▸ ha'

/-- Isomorphic finite `r`-uniform hypergraphs have equal independence numbers. -/
theorem indepNumber_congr [Finite U] [Finite V] {H₁ : TauCeti.UniformHypergraph r U}
    {H₂ : TauCeti.UniformHypergraph r V} (φ : H₁.Iso H₂) : indepNumber H₁ = indepNumber H₂ :=
  le_antisymm (indepNumber_le_of_iso φ) (indepNumber_le_of_iso φ.symm)

/-- Pushing forward along a vertex bijection preserves `indepNumber`. -/
@[simp, grind =] theorem indepNumber_mapEquiv [Finite U] [Finite V] (φ : U ≃ V)
    (H : TauCeti.UniformHypergraph r U) : indepNumber (H.mapEquiv φ) = indepNumber H :=
  (indepNumber_congr (H.isoMapEquiv φ)).symm

end IndepNumber

/-! ### 2. Non-trivial hypergraphs -/

section IsNontrivial

variable {r : ℕ} {U V : Type*}

private lemma activeCore_mapEmb_subtype [DecidableEq U] (H : TauCeti.UniformHypergraph r U) :
    H.activeCore.mapEmb (Function.Embedding.subtype _) = H := by
  ext e; rw [TauCeti.UniformHypergraph.mem_mapEmb_edges_iff]
  have hsub : ∀ {f : Finset U}, f ∈ H.edges →
      (f.subtype (· ∈ H.activeVertices)).map (Function.Embedding.subtype _) = f := fun {f} hf ↦ by
    ext u; simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hu⟩ ↦ hu,
      fun hu ↦ ⟨TauCeti.UniformHypergraph.mem_activeVertices_iff.mpr ⟨f, hf, hu⟩, hu⟩⟩
  refine ⟨?_, fun he ↦ ⟨e.subtype (· ∈ H.activeVertices), ?_, hsub he⟩⟩
  · rintro ⟨e₀, he₀, rfl⟩; rw [TauCeti.UniformHypergraph.edges_activeCore] at he₀
    rcases mem_image.mp he₀ with ⟨f, hf, rfl⟩; rwa [hsub hf]
  · rw [TauCeti.UniformHypergraph.edges_activeCore]; exact mem_image_of_mem _ he

/-- An `r`-uniform hypergraph `H` is **non-trivial** if it has at least one hyperedge and no vertex
belongs to all of its hyperedges (`\bigcap_{e \in H} e = \emptyset`). -/
def IsNontrivial (H : TauCeti.UniformHypergraph r U) : Prop :=
  H.edges.Nonempty ∧ ∀ u : U, ∃ e ∈ H.edges, u ∉ e

/-- Definitional unfolding of `IsNontrivial H`. -/
lemma isNontrivial_def (H : TauCeti.UniformHypergraph r U) :
    IsNontrivial H = (H.edges.Nonempty ∧ ∀ u : U, ∃ e ∈ H.edges, u ∉ e) := by rfl

/-- Logical characterization of `IsNontrivial H`. -/
@[grind =] lemma isNontrivial_iff {H : TauCeti.UniformHypergraph r U} :
    IsNontrivial H ↔ H.edges.Nonempty ∧ ∀ u : U, ∃ e ∈ H.edges, u ∉ e := Iff.rfl

/-- A tight `r`-tree `T` is non-trivial iff no vertex belongs to all hyperedges of `T`. -/
theorem isNontrivial_iff_of_isTightTree [DecidableEq U] {T : TauCeti.UniformHypergraph r U}
    (hT : T.IsTightTree) : IsNontrivial T ↔ ¬ ∃ u : U, ∀ e ∈ T.edges, u ∈ e := by
  rw [isNontrivial_iff, and_iff_right hT.edges_nonempty]; push Not; rfl

/-- When `H.edges.Nonempty`, `IsNontrivial H` holds iff `H.edges.inf' he id = ∅`. -/
theorem isNontrivial_iff_inf'_eq_empty [DecidableEq U] {H : TauCeti.UniformHypergraph r U}
    (he : H.edges.Nonempty) : IsNontrivial H ↔ H.edges.inf' he id = ∅ := by
  rw [isNontrivial_iff, and_iff_right he, eq_empty_iff_forall_notMem]
  simp only [mem_inf', id_eq, not_forall, exists_prop]

/-- Pushing forward along a vertex embedding `f : U ↪ V` preserves and reflects `IsNontrivial`. -/
@[simp, grind =] theorem isNontrivial_mapEmb_iff {f : U ↪ V}
    {H : TauCeti.UniformHypergraph r U} : IsNontrivial (H.mapEmb f) ↔ IsNontrivial H := by
  rw [isNontrivial_iff, isNontrivial_iff]
  constructor
  · rintro ⟨⟨e', he'⟩, hall⟩
    rcases TauCeti.UniformHypergraph.mem_mapEmb_edges_iff.mp he' with ⟨e₁, he₁, _⟩
    refine ⟨⟨e₁, he₁⟩, fun u ↦ ?_⟩
    obtain ⟨e'', he'', hnot⟩ := hall (f u)
    rcases TauCeti.UniformHypergraph.mem_mapEmb_edges_iff.mp he'' with ⟨e₀, he₀, rfl⟩
    exact ⟨e₀, he₀, fun hu ↦ hnot (mem_map_of_mem f hu)⟩
  · rintro ⟨⟨e₁, he₁⟩, hall⟩
    refine ⟨⟨e₁.map f, TauCeti.UniformHypergraph.mem_mapEmb_edges_iff.mpr ⟨e₁, he₁, rfl⟩⟩,
      fun v ↦ ?_⟩
    by_cases hv : ∃ u : U, f u = v
    · rcases hv with ⟨u, rfl⟩; obtain ⟨e₀, he₀, hnot⟩ := hall u
      refine ⟨e₀.map f, TauCeti.UniformHypergraph.mem_mapEmb_edges_iff.mpr ⟨e₀, he₀, rfl⟩,
        fun hmem ↦ ?_⟩
      rcases mem_map.mp hmem with ⟨u', hu', hfu⟩; exact hnot (f.injective hfu ▸ hu')
    · push Not at hv
      refine ⟨e₁.map f, TauCeti.UniformHypergraph.mem_mapEmb_edges_iff.mpr ⟨e₁, he₁, rfl⟩,
        fun hmem ↦ ?_⟩
      rcases mem_map.mp hmem with ⟨u, _, hfu⟩; exact hv u hfu

/-- Deleting isolated vertices preserves and reflects `IsNontrivial`. -/
@[simp, grind =] theorem isNontrivial_activeCore_iff [DecidableEq U]
    {H : TauCeti.UniformHypergraph r U} : IsNontrivial H.activeCore ↔ IsNontrivial H := by
  rw [← isNontrivial_mapEmb_iff (f := Function.Embedding.subtype _), activeCore_mapEmb_subtype]

/-- Pushing forward along a bijection preserves and reflects `IsNontrivial`. -/
@[simp, grind =] theorem isNontrivial_mapEquiv_iff (φ : U ≃ V)
    {H : TauCeti.UniformHypergraph r U} : IsNontrivial (H.mapEquiv φ) ↔ IsNontrivial H := by
  rw [← TauCeti.UniformHypergraph.mapEmb_toEmbedding_eq_mapEquiv, isNontrivial_mapEmb_iff]

/-- Isomorphic uniform hypergraphs are simultaneously non-trivial. -/
theorem IsNontrivial.congr {H₁ : TauCeti.UniformHypergraph r U}
    {H₂ : TauCeti.UniformHypergraph r V} (φ : H₁.Iso H₂) : IsNontrivial H₁ ↔ IsNontrivial H₂ := by
  rw [← φ.mapEquiv_eq, isNontrivial_mapEquiv_iff]

/-- For `1 ≤ r`, every non-trivial `r`-uniform hypergraph has at least two hyperedges. -/
theorem two_le_card_edges_of_isNontrivial (hr : 1 ≤ r) {H : TauCeti.UniformHypergraph r U}
    (hnt : IsNontrivial H) : 2 ≤ #H.edges := by
  classical
  rcases hnt with ⟨⟨e₁, he₁⟩, hall⟩
  obtain ⟨u, hu⟩ := card_pos.mp (by rw [H.edge_card e₁ he₁]; omega)
  obtain ⟨e₂, he₂, hu₂⟩ := hall u
  exact one_lt_card_iff.mpr ⟨e₁, e₂, he₁, he₂, fun hEq ↦ hu₂ (hEq ▸ hu)⟩

/-- Every non-trivial tight `r`-tree with `1 ≤ r` has at least `r + 1` hyperedges. -/
theorem rank_add_one_le_card_edges_of_isTightTree_of_isNontrivial [DecidableEq U] (hr : 1 ≤ r)
    {T : TauCeti.UniformHypergraph r U} (hT : T.IsTightTree) (hnt : IsNontrivial T) :
    r + 1 ≤ #T.edges := by
  rcases hT with ⟨t, e, hord⟩
  rw [hord.card_edges_eq]
  have ht1 : 1 ≤ t := hord.1
  let S : ℕ → Finset (Fin t) := fun k ↦ (univ : Finset (Fin t)).filter (·.1 < k)
  have hS_ne : ∀ k : ℕ, 1 ≤ k → (S k).Nonempty := fun k hk ↦
    ⟨⟨0, ht1⟩, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
  have hpref : ∀ k : ℕ, (hk1 : 1 ≤ k) → k ≤ t →
      r + 1 - k ≤ #((S k).inf' (hS_ne k hk1) e) := by
    intro k hk1 hkt
    induction k, hk1 using Nat.le_induction with
    | base =>
      have hS1 : S 1 = {⟨0, ht1⟩} := by
        ext i; simp only [S, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
      have heq : (S 1).inf' (hS_ne 1 le_rfl) e = e ⟨0, ht1⟩ := by simp [hS1]
      rw [heq, T.edge_card _ (hord.mem_edges ⟨0, ht1⟩)]; omega
    | @succ m hm ih =>
      let i : Fin t := ⟨m, hkt⟩
      have hSm : S (m + 1) = insert i (S m) := by
        ext j; simp only [S, i, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      have hinf_step : (S (m + 1)).inf' (hS_ne (m + 1) (by omega)) e =
          e i ∩ (S m).inf' (hS_ne m hm) e := by ext u; simp [hSm, mem_inf']
      obtain ⟨z, p, hpi, hzi, _, hsub⟩ := hord.2.2 i (by dsimp [i]; omega)
      set Pm : Finset U := (S m).inf' (hS_ne m hm) e
      have hunion_le : #(Pm ∪ (e i).erase z) ≤ r :=
        (card_le_card (union_subset (inf'_le e (mem_filter.mpr ⟨mem_univ p, hpi⟩)) hsub)).trans_eq
          (T.edge_card _ (hord.mem_edges p))
      have herase : #((e i).erase z) + 1 = r := by
        rw [card_erase_add_one hzi, T.edge_card _ (hord.mem_edges i)]
      have hinter_le : #(Pm ∩ (e i).erase z) ≤ #(e i ∩ Pm) := card_le_card fun u hu ↦
        mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hu).2, (mem_inter.mp hu).1⟩
      have hmod := card_union_add_card_inter Pm ((e i).erase z)
      have hih : r + 1 - m ≤ #Pm := ih (Nat.le_of_succ_le hkt)
      rw [hinf_step]; omega
  have hSt : (S t).inf' (hS_ne t ht1) e = T.edges.inf' ⟨e ⟨0, ht1⟩, hord.mem_edges _⟩ id := by
    ext u; simp only [S, mem_inf', mem_filter, mem_univ, true_and, ← hord.2.1, mem_image, id_eq]
    exact ⟨fun hall _ ⟨i, hi⟩ ↦ hi ▸ hall i i.2, fun hall i _ ↦ hall (e i) ⟨i, rfl⟩⟩
  have hinf_empty := (isNontrivial_iff_inf'_eq_empty ⟨e ⟨0, ht1⟩, hord.mem_edges _⟩).mp hnt
  have hle := hpref t ht1 le_rfl
  rw [hSt, hinf_empty, card_empty] at hle; omega

/-- Every non-trivial tight `r`-tree with `2 ≤ r` has at least `3` hyperedges. -/
theorem three_le_card_edges_of_isTightTree_of_isNontrivial [DecidableEq U] (hr : 2 ≤ r)
    {T : TauCeti.UniformHypergraph r U} (hT : T.IsTightTree) (hnt : IsNontrivial T) :
    3 ≤ #T.edges := by
  have := rank_add_one_le_card_edges_of_isTightTree_of_isNontrivial (by omega) hT hnt; omega

/-- For `2 ≤ r`, any tight `r`-tree with at most `2` hyperedges is trivial (`¬ IsNontrivial T`). -/
theorem not_isNontrivial_of_isTightTree_of_card_edges_le_two [DecidableEq U] (hr : 2 ≤ r)
    {T : TauCeti.UniformHypergraph r U} (hT : T.IsTightTree) (hle : #T.edges ≤ 2) :
    ¬ IsNontrivial T := fun hnt ↦ by
  have := three_le_card_edges_of_isTightTree_of_isNontrivial hr hT hnt; omega

/-- For `1 ≤ r ≤ l`, `tightPath r l` on `Fin l` is non-trivial if and only if `2 * r ≤ l`. -/
theorem isNontrivial_tightPath_iff {l : ℕ} (hr : 1 ≤ r) (hrl : r ≤ l) :
    IsNontrivial (TauCeti.UniformHypergraph.tightPath r l) ↔ 2 * r ≤ l := by
  rw [isNontrivial_iff_of_isTightTree (TauCeti.UniformHypergraph.tightPath_isTightTree hr hrl)]
  refine ⟨fun hnot ↦ ?_, fun h2r ⟨u, hu⟩ ↦ ?_⟩
  · by_contra! hlt
    refine hnot ⟨⟨l - r, by omega⟩, fun e he ↦ ?_⟩
    rcases TauCeti.UniformHypergraph.mem_tightPath_edges_iff.mp he with ⟨i, hi, rfl⟩
    exact TauCeti.UniformHypergraph.mem_tightPathEdge_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
  · by_cases hlt : u.1 < r
    · have hmem := hu (TauCeti.UniformHypergraph.tightPathEdge r l (l - r))
        (TauCeti.UniformHypergraph.mem_tightPath_edges_iff.mpr ⟨l - r, by omega, rfl⟩)
      have := (TauCeti.UniformHypergraph.mem_tightPathEdge_iff.mp hmem).1; omega
    · have hmem := hu (TauCeti.UniformHypergraph.tightPathEdge r l 0)
        (TauCeti.UniformHypergraph.mem_tightPath_edges_iff.mpr ⟨0, by omega, rfl⟩)
      have := (TauCeti.UniformHypergraph.mem_tightPathEdge_iff.mp hmem).2; omega

/-- For `1 ≤ r`, `tightPath r (2 * r)` is a non-trivial tight `r`-tree with `r + 1` hyperedges. -/
theorem isTightTree_and_isNontrivial_tightPath_two_mul (hr : 1 ≤ r) :
    (TauCeti.UniformHypergraph.tightPath r (2 * r)).IsTightTree ∧
      IsNontrivial (TauCeti.UniformHypergraph.tightPath r (2 * r)) ∧
      #(TauCeti.UniformHypergraph.tightPath r (2 * r)).edges = r + 1 :=
  ⟨TauCeti.UniformHypergraph.tightPath_isTightTree hr (by omega),
    (isNontrivial_tightPath_iff hr (by omega)).mpr le_rfl,
    by rw [TauCeti.UniformHypergraph.card_edges_tightPath hr (by omega)]; omega⟩

end IsNontrivial

/-! ### 3. Tight-tree transport along `mapEmb` and `activeCore` -/

section TightTreeTransport

variable {r : ℕ} {U V : Type*}

/-- Pushing forward along a vertex embedding `f : U ↪ V` preserves and reflects `IsTightTree`. -/
@[simp, grind =] theorem isTightTree_mapEmb_iff [DecidableEq U] [DecidableEq V] {f : U ↪ V}
    {T : TauCeti.UniformHypergraph r U} : (T.mapEmb f).IsTightTree ↔ T.IsTightTree := by
  rw [TauCeti.UniformHypergraph.isTightTree_iff, TauCeti.UniformHypergraph.isTightTree_iff]
  constructor
  · rintro ⟨t, e', hord'⟩
    rcases TauCeti.UniformHypergraph.isTightTreeOrdering_iff.mp hord' with ⟨ht, himg', hstep'⟩
    classical
    have hex : ∀ i : Fin t, ∃ e₀ ∈ T.edges, e₀.map f = e' i := fun i ↦
      TauCeti.UniformHypergraph.mem_mapEmb_edges_iff.mp (himg' ▸ mem_image_of_mem e' (mem_univ i))
    let e : Fin t → Finset U := fun i ↦ (hex i).choose
    have he_mem : ∀ i : Fin t, e i ∈ T.edges := fun i ↦ (hex i).choose_spec.1
    have he_map : ∀ i : Fin t, (e i).map f = e' i := fun i ↦ (hex i).choose_spec.2
    refine ⟨t, e, TauCeti.UniformHypergraph.isTightTreeOrdering_iff.mpr ⟨ht, ?_, fun i hi ↦ ?_⟩⟩
    · ext g; simp only [mem_image, mem_univ, true_and]
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ he_mem i, fun hg ↦ ?_⟩
      have hg' : g.map f ∈ univ.image e' :=
        himg' ▸ TauCeti.UniformHypergraph.mem_mapEmb_edges_iff.mpr ⟨g, hg, rfl⟩
      rcases mem_image.mp hg' with ⟨i, _, hgi⟩
      exact ⟨i, Finset.map_injective f ((he_map i).trans hgi)⟩
    · obtain ⟨w, p, hpi, hwi, hfresh', hsub'⟩ := hstep' i hi
      rcases mem_map.mp (he_map i ▸ hwi) with ⟨z, hzi, rfl⟩
      refine ⟨z, p, hpi, hzi, fun k hki hzk ↦ hfresh' k hki (he_map k ▸ mem_map_of_mem f hzk),
        fun u hu ↦ ?_⟩
      have hfu : f u ∈ (e' i).erase (f z) := by
        rw [← he_map i, ← Finset.map_erase]; exact mem_map_of_mem f hu
      rcases mem_map.mp (he_map p ▸ hsub' hfu) with ⟨u', hu', hfu'⟩
      exact f.injective hfu' ▸ hu'
  · rintro ⟨t, e, hord⟩
    rcases TauCeti.UniformHypergraph.isTightTreeOrdering_iff.mp hord with ⟨ht, himg, hstep⟩
    refine ⟨t, fun i ↦ (e i).map f,
      TauCeti.UniformHypergraph.isTightTreeOrdering_iff.mpr ⟨ht, ?_, fun i hi ↦ ?_⟩⟩
    · ext g
      simp only [mem_image, mem_univ, true_and,
        TauCeti.UniformHypergraph.mem_mapEmb_edges_iff, ← himg]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, ⟨i, rfl⟩, hi⟩,
        fun ⟨_, ⟨i, hi⟩, hfg⟩ ↦ ⟨i, (congrArg (Finset.map f) hi).trans hfg⟩⟩
    · obtain ⟨z, p, hpi, hzi, hfresh, hsub⟩ := hstep i hi
      refine ⟨f z, p, hpi, mem_map_of_mem f hzi, fun k hki hmem ↦ ?_, fun v hv ↦ ?_⟩
      · rcases mem_map.mp hmem with ⟨u, hu, hfu⟩; exact hfresh k hki (f.injective hfu ▸ hu)
      · change v ∈ ((e i).map f).erase (f z) at hv
        rw [← Finset.map_erase] at hv; exact Finset.map_subset_map.mpr hsub hv

/-- Restricting to active (non-isolated) vertices preserves and reflects `IsTightTree`. -/
@[simp, grind =] theorem isTightTree_activeCore_iff [DecidableEq U]
    {T : TauCeti.UniformHypergraph r U} : T.activeCore.IsTightTree ↔ T.IsTightTree := by
  rw [← isTightTree_mapEmb_iff (f := Function.Embedding.subtype _), activeCore_mapEmb_subtype]

end TightTreeTransport

/-! ### 4. Copy containment and `$F$-free` hypergraphs -/

section ContainsCopy

variable {r : ℕ} {U V W : Type*}

/-- `H` **contains a copy** of `F` (`ContainsCopy F H`) if `F.activeCore` embeds into `H`. -/
def ContainsCopy [DecidableEq U] [DecidableEq V] (F : TauCeti.UniformHypergraph r U)
    (H : TauCeti.UniformHypergraph r V) : Prop := F.activeCore.Embeds H

/-- `H` is **`$F$-free`** (`IsFreeOf F H`) if `H` contains no copy of `F`. -/
def IsFreeOf [DecidableEq U] [DecidableEq V] (F : TauCeti.UniformHypergraph r U)
    (H : TauCeti.UniformHypergraph r V) : Prop := ¬ ContainsCopy F H

/-- Definitional unfolding of `ContainsCopy F H`. -/
lemma containsCopy_def [DecidableEq U] [DecidableEq V] (F : TauCeti.UniformHypergraph r U)
    (H : TauCeti.UniformHypergraph r V) : ContainsCopy F H = F.activeCore.Embeds H := by rfl

/-- Logical characterization of `ContainsCopy F H`. -/
@[grind =] lemma containsCopy_iff [DecidableEq U] [DecidableEq V]
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V} :
    ContainsCopy F H ↔ F.activeCore.Embeds H := Iff.rfl

/-- Definitional unfolding of `IsFreeOf F H`. -/
lemma isFreeOf_def [DecidableEq U] [DecidableEq V] (F : TauCeti.UniformHypergraph r U)
    (H : TauCeti.UniformHypergraph r V) : IsFreeOf F H = ¬ ContainsCopy F H := by rfl

/-- Logical characterization of `IsFreeOf F H`. -/
@[grind =] lemma isFreeOf_iff [DecidableEq U] [DecidableEq V]
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V} :
    IsFreeOf F H ↔ ¬ ContainsCopy F H := Iff.rfl

/-- Any full-vertex embedding `F.Embeds H` witnesses `ContainsCopy F H`. -/
theorem containsCopy_of_embeds [DecidableEq U] [DecidableEq V]
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V}
    (h : F.Embeds H) : ContainsCopy F H := by
  rcases TauCeti.UniformHypergraph.embeds_iff.mp F.activeCore_embeds_self with ⟨f, hf⟩
  rcases TauCeti.UniformHypergraph.embeds_iff.mp h with ⟨g, hg⟩
  exact (hg.comp hf).embeds

/-- When `Fintype.card U ≤ Fintype.card V`, `ContainsCopy F H` is equivalent to `F.Embeds H`. -/
theorem containsCopy_iff_embeds_of_card_le [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V}
    (hcard : Fintype.card U ≤ Fintype.card V) : ContainsCopy F H ↔ F.Embeds H :=
  (TauCeti.UniformHypergraph.embeds_iff_activeCore_embeds_of_card_le hcard).symm

/-- When `F.activeVertices = univ`, `ContainsCopy F H` is equivalent to `F.Embeds H`. -/
theorem containsCopy_iff_embeds_of_activeVertices_eq_univ [Fintype U] [DecidableEq U]
    [DecidableEq V] {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V}
    (hact : F.activeVertices = univ) : ContainsCopy F H ↔ F.Embeds H := by
  refine ⟨fun hc ↦ ?_, containsCopy_of_embeds⟩
  rcases TauCeti.UniformHypergraph.embeds_iff.mp hc with ⟨g, hg⟩
  rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hg with ⟨hginj, hghom⟩
  let ι : U → ↥F.activeVertices := fun u ↦ ⟨u, hact ▸ mem_univ u⟩
  refine TauCeti.UniformHypergraph.embeds_iff.mpr ⟨g ∘ ι, TauCeti.UniformHypergraph.isEmbed_iff.mpr
    ⟨hginj.comp fun _ _ hEq ↦ congrArg Subtype.val hEq,
      TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have himg : e.image (g ∘ ι) = (e.subtype (· ∈ F.activeVertices)).image g := by
    ext v; simp only [mem_image, Function.comp_apply, mem_subtype, Subtype.exists]
    exact ⟨fun ⟨u, hu, huv⟩ ↦ ⟨u, hact ▸ mem_univ u, hu, huv⟩,
      fun ⟨u, _, hu, huv⟩ ↦ ⟨u, hu, huv⟩⟩
  rw [himg]
  exact hghom.image_mem
    (by rw [TauCeti.UniformHypergraph.edges_activeCore]; exact mem_image_of_mem _ he)

/-- Edge inclusion `F.edges ⊆ H.edges` on a shared vertex type implies `ContainsCopy F H`. -/
theorem containsCopy_of_edges_subset [DecidableEq V]
    {F H : TauCeti.UniformHypergraph r V} (h : F.edges ⊆ H.edges) : ContainsCopy F H :=
  containsCopy_of_embeds <| TauCeti.UniformHypergraph.embeds_iff.mpr
    ⟨id, TauCeti.UniformHypergraph.isEmbed_iff.mpr
      ⟨Function.injective_id, (TauCeti.UniformHypergraph.isHom_id F).mono_right h⟩⟩

/-- If `ContainsCopy F H`, pushing `F.activeCore` forward along the embedding realizes a concrete
subhypergraph `F'` of `H` preserving edge count, `IsTightTree`, and `IsNontrivial`. -/
theorem exists_subhypergraph_of_containsCopy [DecidableEq U] [DecidableEq V]
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V}
    (h : ContainsCopy F H) :
    ∃ F' : TauCeti.UniformHypergraph r V,
      F'.edges ⊆ H.edges ∧ #F'.edges = #F.edges ∧
        (F.IsTightTree ↔ F'.IsTightTree) ∧ (IsNontrivial F ↔ IsNontrivial F') := by
  rcases TauCeti.UniformHypergraph.embeds_iff.mp h with ⟨g, hg⟩
  rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hg with ⟨hginj, hghom⟩
  let emb : ↥F.activeVertices ↪ V := ⟨g, hginj⟩
  refine ⟨F.activeCore.mapEmb emb, fun e he ↦ ?_, ?_, ?_, ?_⟩
  · rcases TauCeti.UniformHypergraph.mem_mapEmb_edges_iff.mp he with ⟨e₀, he₀, rfl⟩
    rw [Finset.map_eq_image]; exact hghom.image_mem he₀
  · rw [TauCeti.UniformHypergraph.card_edges_mapEmb,
      TauCeti.UniformHypergraph.card_edges_activeCore]
  · rw [isTightTree_mapEmb_iff, isTightTree_activeCore_iff]
  · rw [isNontrivial_mapEmb_iff, isNontrivial_activeCore_iff]

/-- Copy containment is transitive across arbitrary vertex types. -/
theorem ContainsCopy.trans [DecidableEq U] [DecidableEq V] [DecidableEq W]
    {F : TauCeti.UniformHypergraph r U} {G : TauCeti.UniformHypergraph r V}
    {H : TauCeti.UniformHypergraph r W}
    (h₁ : ContainsCopy F G) (h₂ : ContainsCopy G H) : ContainsCopy F H := by
  rcases TauCeti.UniformHypergraph.embeds_iff.mp h₁ with ⟨f, hf⟩
  rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  rcases TauCeti.UniformHypergraph.embeds_iff.mp h₂ with ⟨g, hg⟩
  have hf_act : ∀ x : ↥F.activeVertices, f x ∈ G.activeVertices := fun x ↦ by
    rcases TauCeti.UniformHypergraph.mem_activeVertices_iff.mp x.2 with ⟨e, he, hxe⟩
    have he₀ : e.subtype (· ∈ F.activeVertices) ∈ F.activeCore.edges := by
      rw [TauCeti.UniformHypergraph.edges_activeCore]; exact mem_image_of_mem _ he
    exact TauCeti.UniformHypergraph.mem_activeVertices_iff.mpr
      ⟨(e.subtype (· ∈ F.activeVertices)).image f, hfhom.image_mem he₀,
        mem_image_of_mem f (mem_subtype.mpr hxe)⟩
  let f' : ↥F.activeVertices → ↥G.activeVertices := fun x ↦ ⟨f x, hf_act x⟩
  have hf'emb : F.activeCore.IsEmbed G.activeCore f' := by
    refine TauCeti.UniformHypergraph.isEmbed_iff.mpr
      ⟨fun x y hEq ↦ hfinj (congrArg Subtype.val hEq),
        TauCeti.UniformHypergraph.isHom_iff.mpr fun e₀ he₀ ↦ ?_⟩
    have himg : e₀.image f' = (e₀.image f).subtype (· ∈ G.activeVertices) := by
      ext ⟨v, hv⟩; simp [f']
    rw [himg, TauCeti.UniformHypergraph.edges_activeCore]
    exact mem_image_of_mem _ (hfhom.image_mem he₀)
  exact (hg.comp hf'emb).embeds

/-- Passing to a subhypergraph preserves `$F$-freeness`. -/
theorem IsFreeOf.mono_edges [DecidableEq U] [DecidableEq V]
    {F : TauCeti.UniformHypergraph r U} {H₁ H₂ : TauCeti.UniformHypergraph r V}
    (h : IsFreeOf F H₂) (hsub : H₁.edges ⊆ H₂.edges) : IsFreeOf F H₁ :=
  fun hc ↦ h (hc.trans (containsCopy_of_edges_subset hsub))

/-- Isomorphic host hypergraphs are simultaneously `$F$-free`. -/
theorem IsFreeOf.congr_right {V₁ V₂ : Type*} [DecidableEq U] [DecidableEq V₁] [DecidableEq V₂]
    {F : TauCeti.UniformHypergraph r U}
    {H₁ : TauCeti.UniformHypergraph r V₁} {H₂ : TauCeti.UniformHypergraph r V₂}
    (φ : H₁.Iso H₂) : IsFreeOf F H₁ ↔ IsFreeOf F H₂ :=
  ⟨fun h hc ↦ h (hc.trans (containsCopy_of_embeds φ.symm.isInducedEmbed.isEmbed.embeds)),
   fun h hc ↦ h (hc.trans (containsCopy_of_embeds φ.isInducedEmbed.isEmbed.embeds))⟩

/-- Pushing the host hypergraph forward along a bijection preserves and reflects `IsFreeOf`. -/
@[simp, grind =] theorem isFreeOf_mapEquiv_right_iff {V₁ V₂ : Type*}
    [DecidableEq U] [DecidableEq V₁] [DecidableEq V₂] (φ : V₁ ≃ V₂)
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V₁} :
    IsFreeOf F (H.mapEquiv φ) ↔ IsFreeOf F H :=
  (IsFreeOf.congr_right (H.isoMapEquiv φ)).symm

/-- Isomorphic pattern hypergraphs determine equivalent `IsFreeOf` predicates. -/
theorem IsFreeOf.congr_left {U₁ U₂ : Type*} [DecidableEq U₁] [DecidableEq U₂] [DecidableEq V]
    {F₁ : TauCeti.UniformHypergraph r U₁} {F₂ : TauCeti.UniformHypergraph r U₂}
    {H : TauCeti.UniformHypergraph r V} (φ : F₁.Iso F₂) : IsFreeOf F₁ H ↔ IsFreeOf F₂ H :=
  ⟨fun h hc ↦ h ((containsCopy_of_embeds φ.isInducedEmbed.isEmbed.embeds).trans hc),
   fun h hc ↦ h ((containsCopy_of_embeds φ.symm.isInducedEmbed.isEmbed.embeds).trans hc)⟩

private lemma containsCopy_self_activeCore [DecidableEq U] (F : TauCeti.UniformHypergraph r U) :
    ContainsCopy F F.activeCore :=
  TauCeti.UniformHypergraph.embeds_iff.mpr ⟨id, TauCeti.UniformHypergraph.isEmbed_iff.mpr
    ⟨Function.injective_id, TauCeti.UniformHypergraph.isHom_id F.activeCore⟩⟩

/-- Replacing `F` by `F.activeCore` leaves `ContainsCopy` unchanged. -/
@[simp, grind =] theorem containsCopy_activeCore_left_iff [DecidableEq U] [DecidableEq V]
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V} :
    ContainsCopy F.activeCore H ↔ ContainsCopy F H :=
  ⟨fun hc ↦ (containsCopy_self_activeCore F).trans hc,
   fun hc ↦ (containsCopy_of_embeds F.activeCore_embeds_self).trans hc⟩

/-- Replacing `F` by `F.activeCore` leaves `IsFreeOf` unchanged. -/
@[simp, grind =] theorem isFreeOf_activeCore_left_iff [DecidableEq U] [DecidableEq V]
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V} :
    IsFreeOf F.activeCore H ↔ IsFreeOf F H :=
  not_congr containsCopy_activeCore_left_iff

end ContainsCopy

/-! ### 5. Hypergraph–complete Ramsey number `R(F, n)` -/

section RamseyNumber

variable {r : ℕ} {U V : Type*}

/-- `IsRamseyAt F n N` holds when every `$F$-free` `r`-uniform hypergraph on `Fin N` contains a
strong independent set of cardinality `n`. -/
def IsRamseyAt [DecidableEq U] (F : TauCeti.UniformHypergraph r U) (n N : ℕ) : Prop :=
  ∀ H : TauCeti.UniformHypergraph r (Fin N),
    IsFreeOf F H → ∃ I : Finset (Fin N), H.IsStrongIndep I ∧ #I = n

/-- Definitional unfolding of `IsRamseyAt F n N`. -/
lemma isRamseyAt_def [DecidableEq U] (F : TauCeti.UniformHypergraph r U) (n N : ℕ) :
    IsRamseyAt F n N = (∀ H : TauCeti.UniformHypergraph r (Fin N),
      IsFreeOf F H → ∃ I : Finset (Fin N), H.IsStrongIndep I ∧ #I = n) := by rfl

/-- Logical characterization of `IsRamseyAt F n N`. -/
@[grind =] lemma isRamseyAt_iff [DecidableEq U] {F : TauCeti.UniformHypergraph r U} {n N : ℕ} :
    IsRamseyAt F n N ↔ ∀ H : TauCeti.UniformHypergraph r (Fin N),
      IsFreeOf F H → ∃ I : Finset (Fin N), H.IsStrongIndep I ∧ #I = n := Iff.rfl

/-- The **hypergraph–complete Ramsey number** `R(F, n)`: the minimum integer `N` such that every
`$F$-free` `r`-uniform hypergraph on `Fin N` has a strong independent set of cardinality `n`. -/
noncomputable def ramseyNumber [DecidableEq U] (F : TauCeti.UniformHypergraph r U) (n : ℕ) : ℕ :=
  sInf {N : ℕ | IsRamseyAt F n N}

/-- Definitional unfolding of `ramseyNumber F n`. -/
lemma ramseyNumber_def [DecidableEq U] (F : TauCeti.UniformHypergraph r U) (n : ℕ) :
    ramseyNumber F n = sInf {N : ℕ | IsRamseyAt F n N} := by rfl

/-- For `1 ≤ r`, `IsRamseyAt F n N` holds iff `n ≤ indepNumber H` for every `$F$-free` `H`. -/
theorem isRamseyAt_iff_le_indepNumber [DecidableEq U] {F : TauCeti.UniformHypergraph r U}
    {n N : ℕ} (hr : 1 ≤ r) :
    IsRamseyAt F n N ↔
      ∀ H : TauCeti.UniformHypergraph r (Fin N), IsFreeOf F H → n ≤ indepNumber H := by
  simp_rw [isRamseyAt_def, le_indepNumber_iff_exists_card_eq hr]

/-- Unconditional finiteness of `R(F, n)` via `Finset.hypergraphRamsey₂`. -/
theorem exists_isRamseyAt [DecidableEq U] (F : TauCeti.UniformHypergraph r U) (n : ℕ) :
    ∃ N : ℕ, IsRamseyAt F n N := by
  classical
  let s := #F.activeVertices
  let N := Finset.hypergraphRamsey₂ r s n
  refine ⟨N, fun H hfree ↦ ?_⟩
  let c : {e : Finset (Fin N) // e.card = r} → Fin 2 := fun e ↦ if e.1 ∈ H.edges then 0 else 1
  rcases Finset.isHypergraphRamsey₂_iff.mp (Finset.isHypergraphRamsey₂_hypergraphRamsey₂ r s n) c
    with ⟨S, hScard, hSmono⟩ | ⟨I, hIcard, hImono⟩
  · let φ : ↥F.activeVertices ≃ ↥S := Fintype.equivOfCardEq (by simp [s, hScard])
    let g : ↥F.activeVertices → Fin N := fun x ↦ (φ x).1
    have hginj : Function.Injective g := Subtype.val_injective.comp φ.injective
    refine False.elim <| hfree <| TauCeti.UniformHypergraph.embeds_iff.mpr
      ⟨g, TauCeti.UniformHypergraph.isEmbed_iff.mpr
        ⟨hginj, TauCeti.UniformHypergraph.isHom_iff.mpr fun e₀ he₀ ↦ ?_⟩⟩
    have hecard : (e₀.image g).card = r :=
      (card_image_of_injective e₀ hginj).trans (F.activeCore.edge_card e₀ he₀)
    have hesub : e₀.image g ⊆ S := fun y hy ↦ by
      rcases mem_image.mp hy with ⟨x, _, rfl⟩; exact (φ x).2
    have hc0 := Finset.isUniformMono_iff.mp hSmono (e₀.image g) hecard hesub
    dsimp [c] at hc0; by_contra hnot; simp [hnot] at hc0
  · refine ⟨I, TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e he heI ↦ ?_, hIcard⟩
    have hc1 := Finset.isUniformMono_iff.mp hImono e (H.edge_card e he) heI
    dsimp [c] at hc1; simp [he] at hc1

/-- Upward monotonicity of `IsRamseyAt F n N` in the host vertex count `N`. -/
theorem IsRamseyAt.mono [DecidableEq U] {F : TauCeti.UniformHypergraph r U} {n N₁ N₂ : ℕ}
    (h : IsRamseyAt F n N₁) (hle : N₁ ≤ N₂) : IsRamseyAt F n N₂ := by
  intro H hfree
  let emb : Fin N₁ ↪ Fin N₂ := Fin.castLEEmb hle
  let H₁ : TauCeti.UniformHypergraph r (Fin N₁) :=
    { edges := (univ.powersetCard r).filter fun e ↦ e.map emb ∈ H.edges
      edge_card := fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2 }
  have hemb : H₁.Embeds H := TauCeti.UniformHypergraph.embeds_iff.mpr
    ⟨emb, TauCeti.UniformHypergraph.isEmbed_iff.mpr
      ⟨emb.injective, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ by
        rw [← Finset.map_eq_image]; exact (mem_filter.mp he).2⟩⟩
  obtain ⟨I₁, hI₁, hcard₁⟩ := h H₁ fun hc ↦ hfree (hc.trans (containsCopy_of_embeds hemb))
  refine ⟨I₁.map emb, TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e₂ he₂ he₂sub ↦ ?_,
    (card_map emb).trans hcard₁⟩
  let e₁ : Finset (Fin N₁) := I₁.filter fun x ↦ emb x ∈ e₂
  have hmap : e₁.map emb = e₂ := by
    ext y; simp only [e₁, mem_map, mem_filter]
    refine ⟨fun ⟨x, ⟨_, hxy⟩, hxe⟩ ↦ hxe ▸ hxy, fun hy ↦ ?_⟩
    rcases mem_map.mp (he₂sub hy) with ⟨x, hxI, rfl⟩; exact ⟨x, ⟨hxI, hy⟩, rfl⟩
  have he₁card : #e₁ = r := by rw [← card_map emb, hmap, H.edge_card e₂ he₂]
  exact TauCeti.UniformHypergraph.isStrongIndep_iff.mp hI₁ e₁
    (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ e₁, he₁card⟩, hmap.symm ▸ he₂⟩)
    (filter_subset _ I₁)

/-- Downward monotonicity of `IsRamseyAt F n N` in the target independent-set size `n`. -/
theorem IsRamseyAt.anti_target [DecidableEq U] {F : TauCeti.UniformHypergraph r U} {n₁ n₂ N : ℕ}
    (h : IsRamseyAt F n₂ N) (hle : n₁ ≤ n₂) : IsRamseyAt F n₁ N := fun H hfree ↦ by
  obtain ⟨J, hJ, hJcard⟩ := h H hfree
  obtain ⟨I, hIJ, hIcard⟩ := exists_subset_card_eq (hle.trans_eq hJcard.symm)
  exact ⟨I, hJ.subset hIJ, hIcard⟩

/-- Attainment of `ramseyNumber F n`: `IsRamseyAt F n (ramseyNumber F n)` always holds. -/
theorem isRamseyAt_ramseyNumber [DecidableEq U] (F : TauCeti.UniformHypergraph r U) (n : ℕ) :
    IsRamseyAt F n (ramseyNumber F n) :=
  Nat.sInf_mem (s := {N : ℕ | IsRamseyAt F n N}) (exists_isRamseyAt F n)

/-- Threshold characterization: `ramseyNumber F n ≤ N` if and only if `IsRamseyAt F n N`. -/
@[simp, grind =] theorem ramseyNumber_le_iff [DecidableEq U] {F : TauCeti.UniformHypergraph r U}
    {n N : ℕ} : ramseyNumber F n ≤ N ↔ IsRamseyAt F n N :=
  ⟨fun hle ↦ (isRamseyAt_ramseyNumber F n).mono hle, fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization: `N < ramseyNumber F n` iff `¬ IsRamseyAt F n N`. -/
@[simp, grind =] theorem lt_ramseyNumber_iff [DecidableEq U] {F : TauCeti.UniformHypergraph r U}
    {n N : ℕ} : N < ramseyNumber F n ↔ ¬ IsRamseyAt F n N := by
  rw [← not_le, ramseyNumber_le_iff]

/-- Monotonicity of `ramseyNumber F n` in the independent-set target `n`. -/
theorem ramseyNumber_mono [DecidableEq U] (F : TauCeti.UniformHypergraph r U) {n₁ n₂ : ℕ}
    (hle : n₁ ≤ n₂) : ramseyNumber F n₁ ≤ ramseyNumber F n₂ :=
  ramseyNumber_le_iff.mpr ((isRamseyAt_ramseyNumber F n₂).anti_target hle)

/-- Monotonicity of `ramseyNumber F n` under `ContainsCopy`. -/
theorem ramseyNumber_mono_of_containsCopy [DecidableEq U] [DecidableEq V]
    {F₁ : TauCeti.UniformHypergraph r U} {F₂ : TauCeti.UniformHypergraph r V}
    (h : ContainsCopy F₁ F₂) (n : ℕ) : ramseyNumber F₁ n ≤ ramseyNumber F₂ n :=
  ramseyNumber_le_iff.mpr fun H hfree ↦
    isRamseyAt_ramseyNumber F₂ n H fun hc ↦ hfree (h.trans hc)

/-- Upper-bound builder via `indepNumber` on `Fin N`. -/
theorem ramseyNumber_le_of_forall_isFreeOf_le_indepNumber [DecidableEq U]
    {F : TauCeti.UniformHypergraph r U} {n N : ℕ} (hr : 1 ≤ r)
    (h : ∀ H : TauCeti.UniformHypergraph r (Fin N), IsFreeOf F H → n ≤ indepNumber H) :
    ramseyNumber F n ≤ N := by
  rwa [ramseyNumber_le_iff, isRamseyAt_iff_le_indepNumber hr]

/-- Strict lower-bound builder from any `$F$-free` `H` on a finite type `V` with
`indepNumber H < n`. -/
theorem card_lt_ramseyNumber_of_isFreeOf_of_indepNumber_lt [DecidableEq U] [Fintype V]
    [DecidableEq V] {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V}
    {n : ℕ} (hr : 1 ≤ r) (hfree : IsFreeOf F H) (hind : indepNumber H < n) :
    Fintype.card V < ramseyNumber F n := by
  rw [lt_ramseyNumber_iff, isRamseyAt_iff_le_indepNumber hr]; push Not
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  exact ⟨H.mapEquiv φ, (isFreeOf_mapEquiv_right_iff φ).mpr hfree, by rwa [indepNumber_mapEquiv]⟩

/-- Non-strict lower-bound builder `Fintype.card V + 1 ≤ ramseyNumber F n` from any `$F$-free` `H`
on `V` with `indepNumber H < n`. -/
theorem card_add_one_le_ramseyNumber_of_isFreeOf_of_indepNumber_lt [DecidableEq U] [Fintype V]
    [DecidableEq V] {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V}
    {n : ℕ} (hr : 1 ≤ r) (hfree : IsFreeOf F H) (hind : indepNumber H < n) :
    Fintype.card V + 1 ≤ ramseyNumber F n :=
  Nat.succ_le_of_lt (card_lt_ramseyNumber_of_isFreeOf_of_indepNumber_lt hr hfree hind)

/-- For `1 ≤ r`, `ramseyNumber F 0 = 0`. -/
@[grind =] theorem ramseyNumber_zero [DecidableEq U] {F : TauCeti.UniformHypergraph r U}
    (hr : 1 ≤ r) : ramseyNumber F 0 = 0 :=
  Nat.eq_zero_of_le_zero <|
    ramseyNumber_le_iff.mpr fun H _ ↦ ⟨∅, H.isStrongIndep_empty hr, card_empty⟩

/-- For `1 ≤ r` and `F.edges.Nonempty`, `n ≤ ramseyNumber F n` for every `n : ℕ`. -/
theorem le_ramseyNumber_of_edges_nonempty [DecidableEq U] {F : TauCeti.UniformHypergraph r U}
    {n : ℕ} (hr : 1 ≤ r) (hne : F.edges.Nonempty) : n ≤ ramseyNumber F n := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · exact Nat.zero_le _
  · have hfree : IsFreeOf F (TauCeti.UniformHypergraph.empty r (Fin (n - 1))) := fun hc ↦ by
      rcases TauCeti.UniformHypergraph.embeds_iff.mp hc with ⟨g, hg⟩
      rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hg with ⟨_, hghom⟩
      rcases hne with ⟨e, he⟩
      have he₀ : e.subtype (· ∈ F.activeVertices) ∈ F.activeCore.edges := by
        rw [TauCeti.UniformHypergraph.edges_activeCore]; exact mem_image_of_mem _ he
      have himg := hghom.image_mem he₀
      rw [TauCeti.UniformHypergraph.edges_empty] at himg; exact notMem_empty _ himg
    have hind : indepNumber (TauCeti.UniformHypergraph.empty r (Fin (n - 1))) < n := by
      rw [indepNumber_empty hr, Fintype.card_fin]; omega
    have hle := card_add_one_le_ramseyNumber_of_isFreeOf_of_indepNumber_lt hr hfree hind
    rw [Fintype.card_fin] at hle; omega

/-- Whenever `F.edges.Nonempty` and `n < r`, `ramseyNumber F n = n`. -/
theorem ramseyNumber_eq_self_of_lt_rank [DecidableEq U] {F : TauCeti.UniformHypergraph r U}
    {n : ℕ} (hne : F.edges.Nonempty) (hnr : n < r) : ramseyNumber F n = n := by
  refine le_antisymm ?_ (le_ramseyNumber_of_edges_nonempty (by omega) hne)
  refine ramseyNumber_le_iff.mpr fun H _ ↦
    ⟨univ, TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e he _ ↦ ?_, by simp⟩
  have hle : #e ≤ n := by simpa using e.card_le_univ
  have her : #e = r := H.edge_card e he
  omega

/-- Deleting isolated vertices from `F` leaves `ramseyNumber F n` unchanged. -/
@[simp, grind =] theorem ramseyNumber_activeCore_eq [DecidableEq U]
    (F : TauCeti.UniformHypergraph r U) (n : ℕ) :
    ramseyNumber F.activeCore n = ramseyNumber F n :=
  le_antisymm
    (ramseyNumber_mono_of_containsCopy (containsCopy_of_embeds F.activeCore_embeds_self) n)
    (ramseyNumber_mono_of_containsCopy (containsCopy_self_activeCore F) n)

/-- Isomorphic pattern hypergraphs have equal Ramsey numbers `R(F₁, n) = R(F₂, n)`. -/
theorem ramseyNumber_congr {U₁ U₂ : Type*} [DecidableEq U₁] [DecidableEq U₂]
    {F₁ : TauCeti.UniformHypergraph r U₁} {F₂ : TauCeti.UniformHypergraph r U₂} {n : ℕ}
    (φ : F₁.Iso F₂) : ramseyNumber F₁ n = ramseyNumber F₂ n :=
  le_antisymm
    (ramseyNumber_mono_of_containsCopy
      (containsCopy_of_embeds φ.isInducedEmbed.isEmbed.embeds) n)
    (ramseyNumber_mono_of_containsCopy
      (containsCopy_of_embeds φ.symm.isInducedEmbed.isEmbed.embeds) n)

end RamseyNumber

/-! ### 6. Chvátal's exact `2`-uniform tight-tree Ramsey theorem -/

section ChvatalTwoTree

private lemma isRamseyAt_two_iff_isEdgeRamsey₂ {U : Type*} [DecidableEq U]
    (T : TauCeti.UniformHypergraph 2 U) (n N : ℕ) :
    IsRamseyAt T n N ↔
      (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂ T.toSimpleGraph (⊤ : SimpleGraph (Fin n)) := by
  let eqv : ↥T.activeVertices ≃ ↥(T.edges.biUnion id) :=
    ⟨fun x ↦ ⟨x.1, T.activeVertices_def ▸ x.2⟩, fun y ↦ ⟨y.1, T.activeVertices_def.symm ▸ y.2⟩,
     fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  rw [isRamseyAt_iff, SimpleGraph.isEdgeRamsey₂_iff]
  constructor
  · intro hR C
    rw [or_iff_not_imp_left]; intro hnot0
    classical
    let G₀ : SimpleGraph (Fin N) := C.labelGraph 0
    let H : TauCeti.UniformHypergraph 2 (Fin N) := G₀.toUniformHypergraph
    have hfree : IsFreeOf T H := fun hc ↦ by
      rcases TauCeti.UniformHypergraph.embeds_iff.mp hc with ⟨g, hg⟩
      rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hg with ⟨hginj, hghom⟩
      refine hnot0 ⟨⟨⟨g ∘ eqv.symm, fun {u v} huv ↦ ?_⟩, hginj.comp eqv.symm.injective⟩⟩
      have heT : ({u.1, v.1} : Finset U) ∈ T.edges :=
        TauCeti.UniformHypergraph.toSimpleGraph_adj.mp huv
      have hpair : ({eqv.symm u, eqv.symm v} : Finset ↥T.activeVertices) =
          ({u.1, v.1} : Finset U).subtype (· ∈ T.activeVertices) := by
        ext w; simp only [mem_insert, mem_singleton, mem_subtype, Subtype.ext_iff]; rfl
      have he₀ : ({eqv.symm u, eqv.symm v} : Finset ↥T.activeVertices) ∈ T.activeCore.edges := by
        rw [hpair, TauCeti.UniformHypergraph.edges_activeCore]; exact mem_image_of_mem _ heT
      have himg := hghom.image_mem he₀
      rw [image_insert, image_singleton] at himg
      exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mp himg
    obtain ⟨I, hIndep, hIcard⟩ := hR H hfree
    have hcl : (C.labelGraph 1).IsNClique n I := by
      rw [SimpleGraph.TopEdgeLabeling.labelGraph_one_eq_compl C]
      refine ⟨fun x hx y hy hxy ↦ (SimpleGraph.compl_adj G₀ x y).mpr ⟨hxy, fun hadj ↦ ?_⟩, hIcard⟩
      exact TauCeti.UniformHypergraph.isStrongIndep_iff.mp hIndep {x, y}
        (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hadj)
        (insert_subset hx (singleton_subset_iff.mpr hy))
    exact (SimpleGraph.not_cliqueFree_iff_top_isContained n).mp hcl.not_cliqueFree
  · intro hE H hfree
    let C : SimpleGraph.TopEdgeLabeling (Fin N) (Fin 2) :=
      SimpleGraph.EdgeLabeling.mk
        (fun x y _ ↦ if ({x, y} : Finset (Fin N)) ∈ H.edges then 0 else 1)
        (fun x y _ ↦ by rw [Finset.pair_comm])
    rcases hE C with h0 | h1
    · obtain ⟨f⟩ := h0
      refine False.elim <| hfree <| TauCeti.UniformHypergraph.embeds_iff.mpr
        ⟨f ∘ eqv, TauCeti.UniformHypergraph.isEmbed_iff.mpr
          ⟨f.injective.comp eqv.injective,
            TauCeti.UniformHypergraph.isHom_iff.mpr fun e₀ he₀ ↦ ?_⟩⟩
      obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp (T.activeCore.edge_card e₀ he₀)
      have heT : ({(eqv u).1, (eqv v).1} : Finset U) ∈ T.edges := by
        have hmem :
            ({u, v} : Finset ↥T.activeVertices).map (Function.Embedding.subtype _) ∈
              (T.activeCore.mapEmb (Function.Embedding.subtype _)).edges :=
          TauCeti.UniformHypergraph.mem_mapEmb_edges_iff.mpr ⟨{u, v}, he₀, rfl⟩
        rw [activeCore_mapEmb_subtype] at hmem; simpa [eqv] using hmem
      have hadj0 : (C.labelGraph 0).Adj (f (eqv u)) (f (eqv v)) :=
        f.toHom.map_adj (TauCeti.UniformHypergraph.toSimpleGraph_adj.mpr heT)
      obtain ⟨_, hget⟩ :=
        (SimpleGraph.TopEdgeLabeling.labelGraph_adj (f (eqv u)) (f (eqv v))).mp hadj0
      rw [SimpleGraph.EdgeLabeling.get_mk] at hget
      rw [image_insert, image_singleton]
      change {f (eqv u), f (eqv v)} ∈ H.edges
      by_contra hnot; rw [ite_eq_right hnot] at hget; exact one_ne_zero hget
    · obtain ⟨g⟩ := h1
      let I : Finset (Fin N) := univ.map ⟨g, g.injective⟩
      refine ⟨I, TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e he heI ↦ ?_, by simp [I]⟩
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (H.edge_card e he)
      obtain ⟨i, -, rfl⟩ := mem_map.mp (heI (mem_insert_self x {y}))
      obtain ⟨j, -, rfl⟩ := mem_map.mp (heI (mem_insert_of_mem (mem_singleton_self y)))
      dsimp only [Function.Embedding.coeFn_mk] at hxy he ⊢
      have hij : i ≠ j := fun hEq ↦ hxy (congrArg g hEq)
      have hadj1 : (C.labelGraph 1).Adj (g i) (g j) := g.toHom.map_adj hij
      obtain ⟨_, hget⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj (g i) (g j)).mp hadj1
      rw [SimpleGraph.EdgeLabeling.get_mk, ite_eq_left he] at hget
      exact zero_ne_one hget

/-- **Chvátal's tree–complete Ramsey theorem (1977)** in `2`-uniform hypergraph form: for every
tight `2`-tree `T` and every `1 ≤ n`, `ramseyNumber T n = #T.edges * (n - 1) + 1`. -/
theorem ramseyNumber_eq_of_isTightTree_two {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 2 U} (hT : T.IsTightTree) {n : ℕ} (hn : 1 ≤ n) :
    ramseyNumber T n = #T.edges * (n - 1) + 1 := by
  have heq : ramseyNumber T n =
      SimpleGraph.edgeRamseyNumber₂ T.toSimpleGraph (⊤ : SimpleGraph (Fin n)) := by
    rw [ramseyNumber_def, SimpleGraph.edgeRamseyNumber₂_def]
    congr 1; ext N; exact isRamseyAt_two_iff_isEdgeRamsey₂ T n N
  rw [heq, hT.isTree_toSimpleGraph.edgeRamseyNumber₂_completeGraph hn]
  have hcard : Nat.card ↥(T.edges.biUnion id) = #T.edges + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hT.card_biUnion_eq]
    have := hT.one_le_card_edges; omega
  rw [hcard, Nat.add_sub_cancel]

end ChvatalTwoTree

/-! ### 7. Open conjectures and questions -/

section Conjectures

/-- **Nie's tight-tree Ramsey conjecture** (Jiaxi Nie, `arXiv:2412.19461`): for every `r ≥ 5` and
every non-trivial tight `r`-tree `T`, there exist positive constants `c₁, c₂ > 0` such that
`c₁ * n ^ (r - 1) ≤ R(T, n) ≤ c₂ * n ^ (r - 1)` for every integer `n ≥ 1`. -/
def TightTreeRamseyConjecture : Prop :=
  ∀ ⦃r : ℕ⦄, 5 ≤ r → ∀ (m : ℕ) (T : TauCeti.UniformHypergraph r (Fin m)),
    T.IsTightTree → IsNontrivial T → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
      c₁ * (n : ℝ) ^ (r - 1) ≤ (ramseyNumber T n : ℝ) ∧
        (ramseyNumber T n : ℝ) ≤ c₂ * (n : ℝ) ^ (r - 1)

/-- Definitional unfolding of `TightTreeRamseyConjecture`. -/
lemma tightTreeRamseyConjecture_def :
    TightTreeRamseyConjecture =
      (∀ ⦃r : ℕ⦄, 5 ≤ r → ∀ (m : ℕ) (T : TauCeti.UniformHypergraph r (Fin m)),
        T.IsTightTree → IsNontrivial T → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
          c₁ * (n : ℝ) ^ (r - 1) ≤ (ramseyNumber T n : ℝ) ∧
            (ramseyNumber T n : ℝ) ≤ c₂ * (n : ℝ) ^ (r - 1)) := by rfl

/-- Logical characterization of `TightTreeRamseyConjecture`. -/
@[grind =] lemma tightTreeRamseyConjecture_iff :
    TightTreeRamseyConjecture ↔
      ∀ ⦃r : ℕ⦄, 5 ≤ r → ∀ (m : ℕ) (T : TauCeti.UniformHypergraph r (Fin m)),
        T.IsTightTree → IsNontrivial T → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
          c₁ * (n : ℝ) ^ (r - 1) ≤ (ramseyNumber T n : ℝ) ∧
            (ramseyNumber T n : ℝ) ≤ c₂ * (n : ℝ) ^ (r - 1) := Iff.rfl

/-- **Kalai's tight-tree Turán conjecture** (extending Erdős–Sós; Erdős 1964, Frankl–Füredi 1987):
for every `r ≥ 2`, tight `r`-tree `T`, and `$T$-free` `H` on `Fin n`,
`#H.edges ≤ ((#T.edges - 1) / r) * n.choose (r - 1)`. -/
def KalaiTightTreeConjecture : Prop :=
  ∀ ⦃r m n : ℕ⦄, 2 ≤ r →
    ∀ (T : TauCeti.UniformHypergraph r (Fin m)) (H : TauCeti.UniformHypergraph r (Fin n)),
      T.IsTightTree → IsFreeOf T H →
        (#H.edges : ℝ) ≤ ((#T.edges - 1 : ℕ) : ℝ) / (r : ℝ) * (n.choose (r - 1) : ℝ)

/-- Definitional unfolding of `KalaiTightTreeConjecture`. -/
lemma kalaiTightTreeConjecture_def :
    KalaiTightTreeConjecture =
      (∀ ⦃r m n : ℕ⦄, 2 ≤ r →
        ∀ (T : TauCeti.UniformHypergraph r (Fin m)) (H : TauCeti.UniformHypergraph r (Fin n)),
          T.IsTightTree → IsFreeOf T H →
            (#H.edges : ℝ) ≤ ((#T.edges - 1 : ℕ) : ℝ) / (r : ℝ) * (n.choose (r - 1) : ℝ)) := by rfl

/-- Logical characterization of `KalaiTightTreeConjecture`. -/
@[grind =] lemma kalaiTightTreeConjecture_iff :
    KalaiTightTreeConjecture ↔
      ∀ ⦃r m n : ℕ⦄, 2 ≤ r →
        ∀ (T : TauCeti.UniformHypergraph r (Fin m)) (H : TauCeti.UniformHypergraph r (Fin n)),
          T.IsTightTree → IsFreeOf T H →
            (#H.edges : ℝ) ≤ ((#T.edges - 1 : ℕ) : ℝ) / (r : ℝ) * (n.choose (r - 1) : ℝ) := Iff.rfl

/-- **Nie's linear-in-`#T.edges` Ramsey lower-bound question** (Jiaxi Nie, `arXiv:2412.19461`):
for every `r ≥ 2`, there exists `c > 0` such that every non-trivial tight `r`-tree `T` and `n ≥ r`
satisfy `c * #T.edges * n ^ (r - 1) ≤ R(T, n)`. -/
def TightTreeRamseyLinearEdgeQuestion : Prop :=
  ∀ ⦃r : ℕ⦄, 2 ≤ r → ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (T : TauCeti.UniformHypergraph r (Fin m)),
      T.IsTightTree → IsNontrivial T →
        ∀ n : ℕ, r ≤ n → c * (#T.edges : ℝ) * (n : ℝ) ^ (r - 1) ≤ (ramseyNumber T n : ℝ)

/-- Definitional unfolding of `TightTreeRamseyLinearEdgeQuestion`. -/
lemma tightTreeRamseyLinearEdgeQuestion_def :
    TightTreeRamseyLinearEdgeQuestion =
      (∀ ⦃r : ℕ⦄, 2 ≤ r → ∃ c : ℝ, 0 < c ∧
        ∀ (m : ℕ) (T : TauCeti.UniformHypergraph r (Fin m)),
          T.IsTightTree → IsNontrivial T →
            ∀ n : ℕ, r ≤ n → c * (#T.edges : ℝ) * (n : ℝ) ^ (r - 1) ≤ (ramseyNumber T n : ℝ)) := by
  rfl

/-- Logical characterization of `TightTreeRamseyLinearEdgeQuestion`. -/
@[grind =] lemma tightTreeRamseyLinearEdgeQuestion_iff :
    TightTreeRamseyLinearEdgeQuestion ↔
      ∀ ⦃r : ℕ⦄, 2 ≤ r → ∃ c : ℝ, 0 < c ∧
        ∀ (m : ℕ) (T : TauCeti.UniformHypergraph r (Fin m)),
          T.IsTightTree → IsNontrivial T →
            ∀ n : ℕ, r ≤ n → c * (#T.edges : ℝ) * (n : ℝ) ^ (r - 1) ≤ (ramseyNumber T n : ℝ) :=
  Iff.rfl

/-- For every tight `2`-tree `T` and `n ≥ 2`, `(1 / 2) * #T.edges * n ≤ R(T, n)`. -/
theorem one_half_mul_card_edges_mul_le_ramseyNumber_two {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 2 U} (hT : T.IsTightTree) {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 : ℝ) * (#T.edges : ℝ) * (n : ℝ) ≤ (ramseyNumber T n : ℝ) := by
  rw [ramseyNumber_eq_of_isTightTree_two hT (by omega)]
  have hnat : #T.edges * n ≤ 2 * (#T.edges * (n - 1) + 1) := by
    calc #T.edges * n
        ≤ #T.edges * (2 * (n - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (#T.edges * (n - 1)) := by ring
      _ ≤ 2 * (#T.edges * (n - 1) + 1) := by omega
  have hreal : (#T.edges : ℝ) * (n : ℝ) ≤ 2 * ((#T.edges * (n - 1) + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Positive resolution of the `r = 2` instance of `TightTreeRamseyLinearEdgeQuestion` with
explicit constant `c = 1 / 2`. -/
theorem exists_linear_edge_lower_bound_two :
    ∃ c : ℝ, 0 < c ∧
      ∀ (m : ℕ) (T : TauCeti.UniformHypergraph 2 (Fin m)),
        T.IsTightTree → IsNontrivial T →
          ∀ n : ℕ, 2 ≤ n → c * (#T.edges : ℝ) * (n : ℝ) ^ (2 - 1) ≤ (ramseyNumber T n : ℝ) := by
  refine ⟨1 / 2, by norm_num, fun _ T hT _ n hn ↦ ?_⟩
  simpa using one_half_mul_card_edges_mul_le_ramseyNumber_two hT hn

end Conjectures

end Papers.arxiv_2412_19461
