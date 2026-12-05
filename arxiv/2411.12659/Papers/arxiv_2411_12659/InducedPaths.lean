module
/- Source paper attribution (adapted work):
   Authors: Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Title: "Induced even cycles in locally sparse graphs", arXiv:2411.12659 (v1),
   https://arxiv.org/abs/2411.12659v1 (2024).
   Copyright © 2024 Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties per Section 5 of CC BY 4.0 (Disclaimer of Warranties).
   Modification notice: This Lean 4 file is an AI-generated formalization adapted from the
   source preprint; adaptation implies no endorsement by the original authors. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.Basic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Induced Paths: Unordered Sets, Endpoints, Embeddings, and Subpaths

This module develops the foundational induced-path infrastructure used in Section 3 of Ding, Gao,
Liu, Luan, and Sun, *"Induced even cycles in locally sparse graphs"* (`arXiv:2411.12659v1`),
using only standard Lean axioms:

1. **Unordered induced `s`-paths, endpoints, and internal vertices**:
   `Papers.arxiv_2411_12659.IsInducedPathSet`,
   `Papers.arxiv_2411_12659.inducedPathFinsets`,
   `Papers.arxiv_2411_12659.inducedPathEndpoints`, and
   `Papers.arxiv_2411_12659.inducedPathInternal`, together with membership characterizations,
   subset inclusions, and endpoint/internal-vertex cardinalities (`2` and `s - 1` for `1 ≤ s`).
2. **Ordered path embeddings and symmetry**:
   automorphism classification of `pathGraph (s + 1)` (`1 ≤ s`) as `Iso.refl` or
   `TauCeti.pathGraphRevIso (s + 1)` (`Papers.arxiv_2411_12659.aut_pathGraph_eq_refl_or_rev`),
   the `2`-to-`1` equivalence `Papers.arxiv_2411_12659.pathEmbeddingEquivProdBool` giving
   `Nat.card (pathGraph (s + 1) ↪g G) = 2 * #(inducedPathFinsets G s)`, and the fixed-start and
   fixed-endpoint equivalences (`Papers.arxiv_2411_12659.pathEmbeddingFixedStartEquiv`,
   `Papers.arxiv_2411_12659.pathEmbeddingFixedEndpointsEquiv`).
3. **Contiguous subintervals and subpath rigidity**:
   `Papers.arxiv_2411_12659.pathSubintervalEmbedding`,
   `Papers.arxiv_2411_12659.isInducedPathSet_subinterval`,
   `Papers.arxiv_2411_12659.not_both_endpoints_mem_of_subpath`, and
   `Papers.arxiv_2411_12659.eq_prefix_or_suffix_of_subpath_pred`.

## Main declarations

* `Papers.arxiv_2411_12659.IsInducedPathSet`,
  `Papers.arxiv_2411_12659.inducedPathFinsets`,
  `Papers.arxiv_2411_12659.inducedPathEndpoints`,
  `Papers.arxiv_2411_12659.inducedPathInternal`.
* `Papers.arxiv_2411_12659.pathEmbeddingSet`,
  `Papers.arxiv_2411_12659.isoInduceOfPathEmbedding`,
  `Papers.arxiv_2411_12659.aut_pathGraph_eq_refl_or_rev`,
  `Papers.arxiv_2411_12659.map_pathEmbedding_eq_iff`,
  `Papers.arxiv_2411_12659.pathEmbeddingEquivProdBool`,
  `Papers.arxiv_2411_12659.natCard_pathGraph_embedding`,
  `Papers.arxiv_2411_12659.card_pathGraph_embedding`,
  `Papers.arxiv_2411_12659.pathEmbeddingFixedStartEquiv`,
  `Papers.arxiv_2411_12659.pathEmbeddingFixedEndpointsEquiv`.
* `Papers.arxiv_2411_12659.pathSubintervalEmbedding`,
  `Papers.arxiv_2411_12659.isInducedPathSet_subinterval`,
  `Papers.arxiv_2411_12659.mem_inducedPathFinsets_subinterval`,
  `Papers.arxiv_2411_12659.not_both_endpoints_mem_of_subpath`,
  `Papers.arxiv_2411_12659.eq_prefix_or_suffix_of_subpath_pred`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12659v1`, Section 3,
preliminaries to  and ):
* Induced `s`-path finsets, endpoints, internal vertices, `2`-to-`1` ordered/unordered count,
  and contiguous subpath prefix/suffix characterization.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_12659

open Finset SimpleGraph

section InducedPaths

variable {V : Type*}

/-- A finite vertex subset `S : Finset V` forms an induced `s`-path in `G` if `#S = s + 1` and
`G.induce (S : Set V)` is isomorphic to `pathGraph (s + 1)`. -/
def IsInducedPathSet (G : SimpleGraph V) (s : ℕ) (S : Finset V) : Prop :=
  #S = s + 1 ∧ Nonempty (pathGraph (s + 1) ≃g G.induce (S : Set V))

/-- Definitional expansion of `Papers.arxiv_2411_12659.IsInducedPathSet`. -/
theorem isInducedPathSet_def (G : SimpleGraph V) (s : ℕ) (S : Finset V) :
    IsInducedPathSet G s S =
      (#S = s + 1 ∧ Nonempty (pathGraph (s + 1) ≃g G.induce (S : Set V))) := by
  rfl

/-- Characterization of `Papers.arxiv_2411_12659.IsInducedPathSet`. -/
@[simp, grind =]
theorem isInducedPathSet_iff {G : SimpleGraph V} {s : ℕ} {S : Finset V} :
    IsInducedPathSet G s S ↔
      #S = s + 1 ∧ Nonempty (pathGraph (s + 1) ≃g G.induce (S : Set V)) :=
  Iff.rfl

/-- Every vertex set satisfying `IsInducedPathSet G s S` has cardinality `s + 1`. -/
theorem IsInducedPathSet.card_eq {G : SimpleGraph V} {s : ℕ} {S : Finset V}
    (h : IsInducedPathSet G s S) : #S = s + 1 := h.1

/-- The finset of all `(s + 1)`-element vertex subsets inducing a path of length `s` in `G`. -/
noncomputable def inducedPathFinsets [Fintype V] (G : SimpleGraph V) (s : ℕ) :
    Finset (Finset V) := by
  classical exact (Finset.univ.powersetCard (s + 1)).filter (IsInducedPathSet G s)

/-- Definitional expansion of `Papers.arxiv_2411_12659.inducedPathFinsets`. -/
theorem inducedPathFinsets_def [Fintype V] (G : SimpleGraph V) (s : ℕ) :
    inducedPathFinsets G s = by
      classical exact (Finset.univ.powersetCard (s + 1)).filter (IsInducedPathSet G s) := by
  rfl

/-- A finset `S` belongs to `inducedPathFinsets G s` if and only if
`IsInducedPathSet G s S`. -/
@[simp, grind =]
theorem mem_inducedPathFinsets [Fintype V] {G : SimpleGraph V} {s : ℕ} {S : Finset V} :
    S ∈ inducedPathFinsets G s ↔ IsInducedPathSet G s S := by
  classical
  rw [inducedPathFinsets_def, mem_filter, mem_powersetCard]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨subset_univ S, h.1⟩, h⟩⟩

/-- The endpoints of an induced path set `S` in `G` (`v ∈ S` with `#(S.filter (G.Adj v)) = 1`). -/
noncomputable def inducedPathEndpoints (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical exact S.filter fun v ↦ #(S.filter (G.Adj v)) = 1

/-- Definitional expansion of `Papers.arxiv_2411_12659.inducedPathEndpoints`. -/
theorem inducedPathEndpoints_def (G : SimpleGraph V) (S : Finset V) :
    inducedPathEndpoints G S = by
      classical exact S.filter fun v ↦ #(S.filter (G.Adj v)) = 1 := by
  rfl

/-- Membership in `inducedPathEndpoints G S` when `G.Adj` is decidable. -/
@[simp, grind =]
theorem mem_inducedPathEndpoints {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {v : V} :
    v ∈ inducedPathEndpoints G S ↔ v ∈ S ∧ #(S.filter (G.Adj v)) = 1 := by
  classical
  rw [inducedPathEndpoints_def, mem_filter]
  exact and_congr_right fun _ ↦ (congrArg (· = 1) (congrArg Finset.card
    (Finset.filter_congr_decidable S (G.Adj v) _))).to_iff

/-- `inducedPathEndpoints G S` is a subset of `S`. -/
theorem inducedPathEndpoints_subset (G : SimpleGraph V) (S : Finset V) :
    inducedPathEndpoints G S ⊆ S := by
  classical
  rw [inducedPathEndpoints_def]
  exact filter_subset _ S

/-- `inducedPathEndpoints G S` is a subset of `S` for an induced path `S`. -/
theorem IsInducedPathSet.inducedPathEndpoints_subset {G : SimpleGraph V} {s : ℕ} {S : Finset V}
    (_ : IsInducedPathSet G s S) : inducedPathEndpoints G S ⊆ S :=
  Papers.arxiv_2411_12659.inducedPathEndpoints_subset G S

/-- The internal vertices of an induced path set `S` in `G`
(`S \ inducedPathEndpoints G S`). -/
noncomputable def inducedPathInternal (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical exact S \ inducedPathEndpoints G S

/-- Definitional expansion of `Papers.arxiv_2411_12659.inducedPathInternal`. -/
theorem inducedPathInternal_def (G : SimpleGraph V) (S : Finset V) :
    inducedPathInternal G S = by classical exact S \ inducedPathEndpoints G S := by
  rfl

/-- Membership in `inducedPathInternal G S`. -/
@[simp, grind =]
theorem mem_inducedPathInternal {G : SimpleGraph V} {S : Finset V} {v : V} :
    v ∈ inducedPathInternal G S ↔ v ∈ S ∧ v ∉ inducedPathEndpoints G S := by
  classical
  rw [inducedPathInternal_def]
  exact mem_sdiff

/-- `inducedPathInternal G S` is a subset of `S`. -/
theorem inducedPathInternal_subset (G : SimpleGraph V) (S : Finset V) :
    inducedPathInternal G S ⊆ S := fun _ hv ↦ (mem_inducedPathInternal.mp hv).1

/-- `inducedPathInternal G S` is a subset of `S` for an induced path `S`. -/
theorem IsInducedPathSet.inducedPathInternal_subset {G : SimpleGraph V} {s : ℕ} {S : Finset V}
    (_ : IsInducedPathSet G s S) : inducedPathInternal G S ⊆ S :=
  Papers.arxiv_2411_12659.inducedPathInternal_subset G S

/-- Endpoints and internal vertices of `S` are disjoint. -/
theorem IsInducedPathSet.disjoint_endpoints_internal {G : SimpleGraph V} {s : ℕ} {S : Finset V}
    (_ : IsInducedPathSet G s S) :
    Disjoint (inducedPathEndpoints G S) (inducedPathInternal G S) :=
  Finset.disjoint_left.mpr fun _ hv_end hv_int ↦ (mem_inducedPathInternal.mp hv_int).2 hv_end

/-- The vertex finset `Finset.univ.map f.toEmbedding` of `f : pathGraph n ↪g G`. -/
def pathEmbeddingSet {G : SimpleGraph V} {n : ℕ} (f : pathGraph n ↪g G) : Finset V :=
  Finset.univ.map f.toEmbedding

/-- Definitional expansion of `Papers.arxiv_2411_12659.pathEmbeddingSet`. -/
theorem pathEmbeddingSet_def {G : SimpleGraph V} {n : ℕ} (f : pathGraph n ↪g G) :
    pathEmbeddingSet f = Finset.univ.map f.toEmbedding := by
  rfl

/-- Cardinality of `pathEmbeddingSet f` equals `n`. -/
@[simp]
theorem card_pathEmbeddingSet {G : SimpleGraph V} {n : ℕ} (f : pathGraph n ↪g G) :
    #(pathEmbeddingSet f) = n := by
  rw [pathEmbeddingSet_def]
  simp

/-- Membership characterization of `pathEmbeddingSet f`. -/
@[simp]
theorem mem_pathEmbeddingSet {G : SimpleGraph V} {n : ℕ} {f : pathGraph n ↪g G} {v : V} :
    v ∈ pathEmbeddingSet f ↔ ∃ i : Fin n, f i = v := by
  rw [pathEmbeddingSet_def]
  simp

/-- Canonical isomorphism `pathGraph n ≃g G.induce (Finset.univ.map f.toEmbedding)` induced by
`f : pathGraph n ↪g G`. -/
noncomputable def isoInduceOfPathEmbedding {G : SimpleGraph V} {n : ℕ} (f : pathGraph n ↪g G) :
    pathGraph n ≃g G.induce ((Finset.univ.map f.toEmbedding : Finset V) : Set V) where
  toEquiv := Equiv.ofBijective
    (fun i ↦ ⟨f i, mem_map_of_mem f.toEmbedding (mem_univ i)⟩)
    ⟨fun _ _ h ↦ f.injective (Subtype.mk.inj h),
      fun ⟨_, hy⟩ ↦ by obtain ⟨i, _, rfl⟩ := mem_map.mp hy; exact ⟨i, rfl⟩⟩
  map_rel_iff' := f.map_rel_iff

/-- For every induced embedding `f : pathGraph (s + 1) ↪g G`, its image finset
`Finset.univ.map f.toEmbedding` satisfies `IsInducedPathSet G s`. -/
theorem isInducedPathSet_pathEmbeddingSet {G : SimpleGraph V} {s : ℕ}
    (f : pathGraph (s + 1) ↪g G) :
    IsInducedPathSet G s (Finset.univ.map f.toEmbedding) :=
  ⟨by simp, ⟨isoInduceOfPathEmbedding f⟩⟩

private lemma degree_pathGraph_eq_one_iff {s : ℕ} (hs : 1 ≤ s) (i : Fin (s + 1)) :
    (pathGraph (s + 1)).degree i = 1 ↔ i.1 = 0 ∨ i.1 = s := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hi0 : i.1 = 0
  · have hset : (pathGraph (s + 1)).neighborFinset i = {⟨1, by omega⟩} := by
      ext j; simp only [mem_neighborFinset, pathGraph_adj, mem_singleton, Fin.ext_iff]; omega
    simp [hi0, hset]
  · by_cases his : i.1 = s
    · have hset : (pathGraph (s + 1)).neighborFinset i = {⟨s - 1, by omega⟩} := by
        ext j; simp only [mem_neighborFinset, pathGraph_adj, mem_singleton, Fin.ext_iff]; omega
      simp [his, hset]
    · simp only [hi0, his, or_self, iff_false]
      let j₁ : Fin (s + 1) := ⟨i.1 - 1, by omega⟩
      let j₂ : Fin (s + 1) := ⟨i.1 + 1, by omega⟩
      have hj₁ : j₁ ∈ (pathGraph (s + 1)).neighborFinset i := by
        rw [mem_neighborFinset, pathGraph_adj]; dsimp [j₁]; omega
      have hj₂ : j₂ ∈ (pathGraph (s + 1)).neighborFinset i := by
        rw [mem_neighborFinset, pathGraph_adj]; dsimp [j₂]; omega
      have hne : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]
      have hle2 := one_lt_card_iff.mpr ⟨j₁, j₂, hj₁, hj₂, hne⟩
      omega

private lemma card_filter_adj_map_pathEmbedding {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (f : pathGraph n ↪g G) (i : Fin n) :
    #((Finset.univ.map f.toEmbedding).filter (G.Adj (f i))) = (pathGraph n).degree i := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (Finset.univ.map f.toEmbedding).filter (G.Adj (f i)) =
      ((pathGraph n).neighborFinset i).map f.toEmbedding := by
    ext v
    simp only [mem_filter, mem_map, mem_univ, true_and, mem_neighborFinset]
    constructor
    · rintro ⟨⟨j, rfl⟩, hadj⟩
      exact ⟨j, f.map_rel_iff.mp hadj, rfl⟩
    · rintro ⟨j, hadj, rfl⟩
      exact ⟨⟨j, rfl⟩, f.map_rel_iff.mpr hadj⟩
  rw [hset, card_map]

/-- For `1 ≤ s` and `f : pathGraph (s + 1) ↪g G`, the endpoints of
`Finset.univ.map f.toEmbedding` are `{f 0, f s}`. -/
theorem inducedPathEndpoints_pathEmbeddingSet [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    (hs : 1 ≤ s) (f : pathGraph (s + 1) ↪g G) :
    inducedPathEndpoints G (Finset.univ.map f.toEmbedding) =
      {f ⟨0, by omega⟩, f ⟨s, by omega⟩} := by
  classical
  ext v
  rw [mem_inducedPathEndpoints]
  simp only [mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding, mem_insert, mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i, rfl⟩, hcard⟩
    rw [card_filter_adj_map_pathEmbedding f i, degree_pathGraph_eq_one_iff hs i] at hcard
    rcases hcard with hi0 | his
    · exact Or.inl (congrArg f (Fin.ext hi0))
    · exact Or.inr (congrArg f (Fin.ext his))
  · rintro (rfl | rfl)
    · refine ⟨⟨⟨0, by omega⟩, rfl⟩, ?_⟩
      rw [card_filter_adj_map_pathEmbedding, degree_pathGraph_eq_one_iff hs]; exact Or.inl rfl
    · refine ⟨⟨⟨s, by omega⟩, rfl⟩, ?_⟩
      rw [card_filter_adj_map_pathEmbedding, degree_pathGraph_eq_one_iff hs]; exact Or.inr rfl

/-- For `1 ≤ s` and `f : pathGraph (s + 1) ↪g G`, the internal vertices of
`Finset.univ.map f.toEmbedding` are `{f i | 0 < i < s}`. -/
theorem inducedPathInternal_pathEmbeddingSet [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    (hs : 1 ≤ s) (f : pathGraph (s + 1) ↪g G) :
    inducedPathInternal G (Finset.univ.map f.toEmbedding) =
      (Finset.univ.filter fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s).image f := by
  ext v
  rw [mem_inducedPathInternal, inducedPathEndpoints_pathEmbeddingSet hs f]
  simp only [mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding, mem_insert, mem_singleton,
    not_or, mem_image, mem_filter]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i, rfl⟩, hne0, hnes⟩
    have h0 : i.1 ≠ 0 := fun h ↦ hne0 (congrArg f (Fin.ext h))
    have hs' : i.1 ≠ s := fun h ↦ hnes (congrArg f (Fin.ext h))
    exact ⟨i, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨i, ⟨hi0, his⟩, rfl⟩
    refine ⟨⟨i, rfl⟩, ?_, ?_⟩ <;>
      (intro h; have := congrArg Fin.val (f.injective h); dsimp at this; omega)

/-- Every induced `s`-path finset `S` is the image of an ordered embedding
`pathGraph (s + 1) ↪g G`. -/
theorem IsInducedPathSet.exists_pathEmbedding_eq {G : SimpleGraph V} {s : ℕ}
    {S : Finset V} (hS : IsInducedPathSet G s S) :
    ∃ f : pathGraph (s + 1) ↪g G, Finset.univ.map f.toEmbedding = S := by
  obtain ⟨_, ⟨iso⟩⟩ := hS
  refine ⟨(Embedding.induce (S : Set V)).comp iso.toEmbedding, ?_⟩
  ext v; simp only [mem_map, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (iso i).2, fun hv ↦ ⟨iso.symm ⟨v, hv⟩, by simp⟩⟩

/-- Every induced `s`-path (`1 ≤ s`) has exactly `2` endpoints. -/
theorem IsInducedPathSet.card_inducedPathEndpoints {G : SimpleGraph V} {s : ℕ} {S : Finset V}
    (hS : IsInducedPathSet G s S) (hs : 1 ≤ s) : #(inducedPathEndpoints G S) = 2 := by
  classical
  obtain ⟨f, rfl⟩ := IsInducedPathSet.exists_pathEmbedding_eq hS
  rw [inducedPathEndpoints_pathEmbeddingSet hs f, card_pair]
  intro h; have := congrArg Fin.val (f.injective h); dsimp at this; omega

/-- Every induced `s`-path (`1 ≤ s`) has `s - 1` internal vertices. -/
theorem IsInducedPathSet.card_inducedPathInternal {G : SimpleGraph V} {s : ℕ} {S : Finset V}
    (hS : IsInducedPathSet G s S) (hs : 1 ≤ s) : #(inducedPathInternal G S) = s - 1 := by
  classical
  have hcard : #(inducedPathInternal G S) = #S - #(inducedPathEndpoints G S) := by
    rw [inducedPathInternal_def]
    exact card_sdiff_of_subset (by convert hS.inducedPathEndpoints_subset)
  rw [hcard, hS.card_eq, hS.card_inducedPathEndpoints hs]; omega

private lemma aut_pathGraph_eq_refl_of_zero {s : ℕ}
    (τ : pathGraph (s + 1) ≃g pathGraph (s + 1)) (h0 : (τ ⟨0, by omega⟩).1 = 0) :
    τ = Iso.refl := by
  have hall : ∀ (k : ℕ) (hk : k < s + 1), (τ ⟨k, hk⟩).1 = k := fun k ↦ by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact h0
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have hm := ih m (by omega) (by omega)
        have hadj' := τ.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl) :
          (pathGraph (s + 1)).Adj ⟨m, by omega⟩ ⟨m + 1, hk⟩)
        rw [pathGraph_adj, hm] at hadj'
        rcases hadj' with h1 | h2
        · omega
        · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · omega
          · have hm1 := ih (m - 1) (by omega) (by omega)
            have hinj :=
              τ.injective (Fin.ext (by omega : (τ ⟨m + 1, hk⟩).1 = (τ ⟨m - 1, _⟩).1))
            have := congrArg Fin.val hinj; dsimp at this; omega
  ext i; exact hall i.1 i.2

private lemma comp_pathGraphRevIso_apply {G : SimpleGraph V} {n : ℕ}
    (f : pathGraph n ↪g G) (i : Fin n) :
    (f.comp (TauCeti.pathGraphRevIso n).toEmbedding) i = f i.rev := by
  change f ((TauCeti.pathGraphRevIso n) i) = f i.rev
  rw [TauCeti.pathGraphRevIso_apply]

/-- Every graph automorphism of `pathGraph (s + 1)` (`1 ≤ s`) is either `Iso.refl` or the reversal
automorphism `TauCeti.pathGraphRevIso (s + 1)`. -/
theorem aut_pathGraph_eq_refl_or_rev {s : ℕ} (hs : 1 ≤ s)
    (σ : pathGraph (s + 1) ≃g pathGraph (s + 1)) :
    σ = Iso.refl ∨ σ = TauCeti.pathGraphRevIso (s + 1) := by
  have hdeg : (pathGraph (s + 1)).degree (σ ⟨0, by omega⟩) = 1 := by
    rw [σ.degree_eq]; exact (degree_pathGraph_eq_one_iff hs ⟨0, by omega⟩).mpr (Or.inl rfl)
  rcases (degree_pathGraph_eq_one_iff hs (σ ⟨0, by omega⟩)).mp hdeg with h0 | hs_eq
  · exact Or.inl (aut_pathGraph_eq_refl_of_zero σ h0)
  · right
    let τ := (TauCeti.pathGraphRevIso (s + 1)).comp σ
    have hτ0 : (τ ⟨0, by omega⟩).1 = 0 := by
      have hτ_eval : τ ⟨0, by omega⟩ = (σ ⟨0, by omega⟩).rev := by
        change (TauCeti.pathGraphRevIso (s + 1)) (σ ⟨0, by omega⟩) = _
        rw [TauCeti.pathGraphRevIso_apply]
      rw [hτ_eval, Fin.val_rev, hs_eq]; omega
    have hτ_refl := aut_pathGraph_eq_refl_of_zero τ hτ0
    ext i
    have hi : ((TauCeti.pathGraphRevIso (s + 1)) (σ i)).rev = i.rev :=
      congrArg Fin.rev (congrFun (congrArg DFunLike.coe hτ_refl) i)
    simp only [TauCeti.pathGraphRevIso_apply, Fin.rev_rev] at hi
    simp [hi]

/-- Two ordered induced embeddings `f₁ f₂ : pathGraph (s + 1) ↪g G` (`1 ≤ s`) have the same image
finset if and only if they are equal or differ by `TauCeti.pathGraphRevIso (s + 1)`. -/
theorem map_pathEmbedding_eq_iff {G : SimpleGraph V} {s : ℕ} (hs : 1 ≤ s)
    (f₁ f₂ : pathGraph (s + 1) ↪g G) :
    Finset.univ.map f₁.toEmbedding = Finset.univ.map f₂.toEmbedding ↔
      f₁ = f₂ ∨ f₁ = f₂.comp (TauCeti.pathGraphRevIso (s + 1)).toEmbedding := by
  constructor
  · intro heq
    let S₁ := Finset.univ.map f₁.toEmbedding
    let S₂ := Finset.univ.map f₂.toEmbedding
    let castIso : G.induce (S₁ : Set V) ≃g G.induce (S₂ : Set V) :=
      { toFun := fun x ↦ ⟨x.1, by dsimp only [S₂]; rw [← heq]; exact x.2⟩
        invFun := fun y ↦ ⟨y.1, by dsimp only [S₁]; rw [heq]; exact y.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let σ : pathGraph (s + 1) ≃g pathGraph (s + 1) :=
      (isoInduceOfPathEmbedding f₂).symm.comp (castIso.comp (isoInduceOfPathEmbedding f₁))
    have hσ_eval : ∀ i : Fin (s + 1), f₂ (σ i) = f₁ i := fun i ↦
      congrArg Subtype.val ((isoInduceOfPathEmbedding f₂).apply_symm_apply
        (castIso ((isoInduceOfPathEmbedding f₁) i)))
    rcases aut_pathGraph_eq_refl_or_rev hs σ with hrefl | hrev
    · left; ext i; simpa [hrefl] using (hσ_eval i).symm
    · right; ext i; simpa [hrev] using (hσ_eval i).symm
  · rintro (rfl | rfl)
    · rfl
    · ext v
      simp only [mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j.rev, ?_⟩⟩
      · rwa [comp_pathGraphRevIso_apply] at hi
      · rw [comp_pathGraphRevIso_apply, Fin.rev_rev]; exact hj

/-- Noncomputable `2`-to-`1` equivalence between ordered induced embeddings
`pathGraph (s + 1) ↪g G` (`1 ≤ s`) and `{S // S ∈ inducedPathFinsets G s} × Bool`. -/
noncomputable def pathEmbeddingEquivProdBool [Fintype V] (G : SimpleGraph V) {s : ℕ}
    (hs : 1 ≤ s) :
    (pathGraph (s + 1) ↪g G) ≃ {S : Finset V // S ∈ inducedPathFinsets G s} × Bool := by
  let rep : {S : Finset V // S ∈ inducedPathFinsets G s} → (pathGraph (s + 1) ↪g G) :=
    fun S ↦ (IsInducedPathSet.exists_pathEmbedding_eq (mem_inducedPathFinsets.mp S.2)).choose
  have hrep : ∀ S, Finset.univ.map (rep S).toEmbedding = S.1 := fun S ↦
    (IsInducedPathSet.exists_pathEmbedding_eq (mem_inducedPathFinsets.mp S.2)).choose_spec
  let rev := (TauCeti.pathGraphRevIso (s + 1)).toEmbedding
  let Φ : {S : Finset V // S ∈ inducedPathFinsets G s} × Bool → (pathGraph (s + 1) ↪g G) :=
    fun ⟨S, b⟩ ↦ if b then (rep S).comp rev else rep S
  have hΦ_map : ∀ p, Finset.univ.map (Φ p).toEmbedding = p.1.1 := by
    rintro ⟨S, b⟩; cases b
    · exact hrep S
    · simp only [Φ, ↓reduceIte]
      rw [(map_pathEmbedding_eq_iff hs ((rep S).comp rev) (rep S)).mpr (Or.inr rfl), hrep S]
  refine (Equiv.ofBijective Φ ⟨?_, ?_⟩).symm
  · rintro ⟨S₁, b₁⟩ ⟨S₂, b₂⟩ heq
    have hS : S₁ = S₂ := Subtype.ext (by rw [← hΦ_map (S₁, b₁), heq, hΦ_map (S₂, b₂)])
    subst hS
    by_cases hb : b₁ = b₂
    · exact Prod.ext rfl hb
    · exfalso
      have hne : rep S₁ ≠ (rep S₁).comp rev := fun h ↦ by
        have h0 := congrArg (· ⟨0, by omega⟩) h
        dsimp only [rev] at h0
        rw [comp_pathGraphRevIso_apply] at h0
        have hval := congrArg Fin.val ((rep S₁).injective h0)
        rw [Fin.val_rev] at hval; dsimp at hval; omega
      cases b₁ <;> cases b₂ <;> simp_all [Φ]
  · intro f
    let S : Finset V := Finset.univ.map f.toEmbedding
    have hS_mem : S ∈ inducedPathFinsets G s :=
      mem_inducedPathFinsets.mpr (isInducedPathSet_pathEmbeddingSet f)
    rcases (map_pathEmbedding_eq_iff hs f (rep ⟨S, hS_mem⟩)).mp (hrep ⟨S, hS_mem⟩).symm with
      h1 | h2
    · exact ⟨(⟨S, hS_mem⟩, false), h1.symm⟩
    · exact ⟨(⟨S, hS_mem⟩, true), h2.symm⟩

/-- On any finite simple graph `G` and `1 ≤ s`, the number of ordered induced embeddings
`pathGraph (s + 1) ↪g G` equals `2 * #(inducedPathFinsets G s)`. -/
theorem natCard_pathGraph_embedding [Fintype V] (G : SimpleGraph V) {s : ℕ} (hs : 1 ≤ s) :
    Nat.card (pathGraph (s + 1) ↪g G) = 2 * #(inducedPathFinsets G s) := by
  rw [Nat.card_congr (pathEmbeddingEquivProdBool G hs), Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_eq_fintype_card, Fintype.card_bool,
    mul_comm]

/-- `Fintype.card` version of the `2`-to-`1` count between `pathGraph (s + 1) ↪g G` and
`inducedPathFinsets G s` (`1 ≤ s`). -/
theorem card_pathGraph_embedding [Fintype V] (G : SimpleGraph V) {s : ℕ}
    [Fintype (pathGraph (s + 1) ↪g G)] (hs : 1 ≤ s) :
    Fintype.card (pathGraph (s + 1) ↪g G) = 2 * #(inducedPathFinsets G s) := by
  rw [← Nat.card_eq_fintype_card, natCard_pathGraph_embedding G hs]

/-- Bijection between ordered induced `s`-paths (`1 ≤ s`) starting at `x` and unordered induced
`s`-paths having `x` as an endpoint. -/
noncomputable def pathEmbeddingFixedStartEquiv [Fintype V] (G : SimpleGraph V) {s : ℕ}
    (hs : 1 ≤ s) (x : V) :
    {f : pathGraph (s + 1) ↪g G // f 0 = x} ≃
      {S : Finset V // S ∈ inducedPathFinsets G s ∧ x ∈ inducedPathEndpoints G S} := by
  refine Equiv.ofBijective
    (fun f ↦ ⟨Finset.univ.map f.1.toEmbedding,
      mem_inducedPathFinsets.mpr (isInducedPathSet_pathEmbeddingSet f.1), by
        classical
        rw [inducedPathEndpoints_pathEmbeddingSet hs f.1]
        exact mem_insert.mpr (Or.inl f.2.symm)⟩)
    ⟨?_, ?_⟩
  · rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
    rcases (map_pathEmbedding_eq_iff hs f₁ f₂).mp (Subtype.mk.inj heq) with rfl | hrev
    · rfl
    · exfalso
      have h0 := congrArg (· 0) hrev
      rw [comp_pathGraphRevIso_apply] at h0
      have hval := congrArg Fin.val (f₂.injective (hf₂.trans (hf₁.symm.trans h0)))
      rw [Fin.val_rev] at hval; dsimp at hval; omega
  · rintro ⟨S, hS_mem, hx_end⟩
    classical
    obtain ⟨f₀, rfl⟩ := IsInducedPathSet.exists_pathEmbedding_eq
      (mem_inducedPathFinsets.mp hS_mem)
    rw [inducedPathEndpoints_pathEmbeddingSet hs f₀, mem_insert, mem_singleton] at hx_end
    rcases hx_end with rfl | rfl
    · exact ⟨⟨f₀, rfl⟩, rfl⟩
    · let f₁ := f₀.comp (TauCeti.pathGraphRevIso (s + 1)).toEmbedding
      have hf₁0 : f₁ 0 = f₀ ⟨s, by omega⟩ := by
        dsimp only [f₁]
        rw [comp_pathGraphRevIso_apply]
        exact congrArg f₀ (Fin.ext (by simp))
      exact ⟨⟨f₁, hf₁0⟩, Subtype.ext ((map_pathEmbedding_eq_iff hs f₁ f₀).mpr (Or.inr rfl))⟩

/-- Coercion value of `pathEmbeddingFixedStartEquiv G hs x f`. -/
@[simp]
theorem coe_pathEmbeddingFixedStartEquiv_apply [Fintype V] (G : SimpleGraph V) {s : ℕ}
    (hs : 1 ≤ s) (x : V) (f : {f : pathGraph (s + 1) ↪g G // f 0 = x}) :
    (pathEmbeddingFixedStartEquiv G hs x f).1 = Finset.univ.map f.1.toEmbedding := by
  rfl

/-- Bijection between ordered induced `s`-paths (`1 ≤ s`) from `x` to `y` (`x ≠ y`) and unordered
induced `s`-paths with endpoint set `{x, y}`. -/
noncomputable def pathEmbeddingFixedEndpointsEquiv [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {s : ℕ} (hs : 1 ≤ s) {x y : V} (hxy : x ≠ y) :
    {f : pathGraph (s + 1) ↪g G // f 0 = x ∧ f ⟨s, by omega⟩ = y} ≃
      {S : Finset V // S ∈ inducedPathFinsets G s ∧ inducedPathEndpoints G S = {x, y}} := by
  refine Equiv.ofBijective
    (fun f ↦ ⟨Finset.univ.map f.1.toEmbedding,
      mem_inducedPathFinsets.mpr (isInducedPathSet_pathEmbeddingSet f.1), by
        rw [inducedPathEndpoints_pathEmbeddingSet hs f.1]
        have h0 : f.1 ⟨0, by omega⟩ = x := f.2.1
        rw [h0, f.2.2]⟩)
    ⟨?_, ?_⟩
  · rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
    have hinj := (pathEmbeddingFixedStartEquiv G hs x).injective
      (Subtype.ext (Subtype.mk.inj heq) :
        pathEmbeddingFixedStartEquiv G hs x ⟨f₁, hf₁.1⟩ =
          pathEmbeddingFixedStartEquiv G hs x ⟨f₂, hf₂.1⟩)
    exact Subtype.ext (Subtype.mk.inj hinj)
  · rintro ⟨S, hS_mem, hend⟩
    obtain ⟨f₀, rfl⟩ := IsInducedPathSet.exists_pathEmbedding_eq
      (mem_inducedPathFinsets.mp hS_mem)
    rw [inducedPathEndpoints_pathEmbeddingSet hs f₀] at hend
    have hx_mem : x ∈ ({f₀ ⟨0, by omega⟩, f₀ ⟨s, by omega⟩} : Finset V) := by rw [hend]; simp
    have hy_mem : y ∈ ({f₀ ⟨0, by omega⟩, f₀ ⟨s, by omega⟩} : Finset V) := by rw [hend]; simp
    simp only [mem_insert, mem_singleton] at hx_mem hy_mem
    rcases hx_mem with hx0 | hxs <;> rcases hy_mem with hy0 | hys
    · exact False.elim (hxy (hx0.trans hy0.symm))
    · exact ⟨⟨f₀, hx0.symm, hys.symm⟩, rfl⟩
    · let f₁ := f₀.comp (TauCeti.pathGraphRevIso (s + 1)).toEmbedding
      have hf₁0 : f₁ 0 = x := by
        dsimp only [f₁]
        rw [comp_pathGraphRevIso_apply, hxs]
        exact congrArg f₀ (Fin.ext (by simp))
      have hf₁s : f₁ ⟨s, by omega⟩ = y := by
        dsimp only [f₁]
        rw [comp_pathGraphRevIso_apply, hy0]
        exact congrArg f₀ (Fin.ext (by simp))
      exact ⟨⟨f₁, hf₁0, hf₁s⟩,
        Subtype.ext ((map_pathEmbedding_eq_iff hs f₁ f₀).mpr (Or.inr rfl))⟩
    · exact False.elim (hxy (hxs.trans hys.symm))

/-- Coercion value of `pathEmbeddingFixedEndpointsEquiv G hs hxy f`. -/
@[simp]
theorem coe_pathEmbeddingFixedEndpointsEquiv_apply [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {s : ℕ} (hs : 1 ≤ s) {x y : V} (hxy : x ≠ y)
    (f : {f : pathGraph (s + 1) ↪g G // f 0 = x ∧ f ⟨s, by omega⟩ = y}) :
    (pathEmbeddingFixedEndpointsEquiv G hs hxy f).1 = Finset.univ.map f.1.toEmbedding := by
  rfl

/-- Contiguous subinterval embedding `pathGraph (k + 1) ↪g pathGraph (s + 1)` (`j ↦ a + j`). -/
def pathSubintervalEmbedding {a k s : ℕ} (hak : a + k ≤ s) :
    pathGraph (k + 1) ↪g pathGraph (s + 1) :=
  { toFun := fun j ↦ ⟨a + j.1, by omega⟩
    inj' := fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)
    map_rel_iff' := by
      intro i j
      change (pathGraph (s + 1)).Adj ⟨a + i.1, _⟩ ⟨a + j.1, _⟩ ↔ (pathGraph (k + 1)).Adj i j
      simp only [pathGraph_adj]; omega }

/-- Value of `pathSubintervalEmbedding hak` at index `j`. -/
@[simp]
theorem pathSubintervalEmbedding_apply {a k s : ℕ} (hak : a + k ≤ s) (j : Fin (k + 1)) :
    pathSubintervalEmbedding hak j = ⟨a + j.1, by omega⟩ := by
  rfl

/-- Contiguous subinterval subpath lemma: for `f : pathGraph (s + 1) ↪g G` and `a + k ≤ s`, the
image `{f (a + j) | j : Fin (k + 1)}` is an induced `k`-path subset of `Finset.univ.map f` (and for
`1 ≤ k` has endpoints `{f a, f (a + k)}`). -/
theorem isInducedPathSet_subinterval [DecidableEq V] {G : SimpleGraph V} {a k s : ℕ}
    (hak : a + k ≤ s) (f : pathGraph (s + 1) ↪g G) :
    let sub := Finset.univ.image fun j : Fin (k + 1) ↦ f ⟨a + j.1, by omega⟩
    IsInducedPathSet G k sub ∧
      sub ⊆ Finset.univ.map f.toEmbedding ∧
      (1 ≤ k → inducedPathEndpoints G sub = {f ⟨a, by omega⟩, f ⟨a + k, by omega⟩}) := by
  let g : pathGraph (k + 1) ↪g G := f.comp (pathSubintervalEmbedding hak)
  have hsub_eq : (Finset.univ.image fun j : Fin (k + 1) ↦ f ⟨a + j.1, by omega⟩) =
      Finset.univ.map g.toEmbedding := by
    ext v
    simp only [mem_image, mem_univ, true_and, mem_map, RelEmbedding.coe_toEmbedding]
    rfl
  refine ⟨hsub_eq ▸ isInducedPathSet_pathEmbeddingSet g, ?_, fun hk ↦ ?_⟩
  · intro v hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact mem_map_of_mem f.toEmbedding (mem_univ _)
  · rw [hsub_eq, inducedPathEndpoints_pathEmbeddingSet hk g]
    have h0 : g ⟨0, by omega⟩ = f ⟨a, by omega⟩ :=
      congrArg f (Fin.ext (Nat.add_zero a))
    have hk' : g ⟨k, by omega⟩ = f ⟨a + k, by omega⟩ := rfl
    rw [h0, hk']

/-- On a finite graph, the contiguous subinterval `{f (a + j) | j : Fin (k + 1)}` belongs to
`inducedPathFinsets G k`. -/
theorem mem_inducedPathFinsets_subinterval [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a k s : ℕ} (hak : a + k ≤ s) (f : pathGraph (s + 1) ↪g G) :
    (Finset.univ.image fun j : Fin (k + 1) ↦ f ⟨a + j.1, by omega⟩) ∈
      inducedPathFinsets G k :=
  mem_inducedPathFinsets.mpr (isInducedPathSet_subinterval hak f).1

/-- No proper connected induced subset `S' ⊆ Finset.univ.map f` (`i < s`) of an induced
`s`-path `f : pathGraph (s + 1) ↪g G` can contain both endpoints `f 0` and `f s`. -/
theorem not_both_endpoints_mem_of_subpath {G : SimpleGraph V} {i s : ℕ} (his : i < s)
    (f : pathGraph (s + 1) ↪g G) {S' : Finset V} (hS' : IsInducedPathSet G i S')
    (hsub : S' ⊆ Finset.univ.map f.toEmbedding) :
    f ⟨0, by omega⟩ ∉ S' ∨ f ⟨s, by omega⟩ ∉ S' := by
  by_contra hboth; push Not at hboth; obtain ⟨h0_mem, hs_mem⟩ := hboth
  obtain ⟨g, rfl⟩ := IsInducedPathSet.exists_pathEmbedding_eq hS'
  obtain ⟨a, ha⟩ : ∃ a : Fin (i + 1), g a = f ⟨0, by omega⟩ := by simpa using h0_mem
  obtain ⟨b, hb⟩ : ∃ b : Fin (i + 1), g b = f ⟨s, by omega⟩ := by simpa using hs_mem
  have hmem_map : ∀ x : Fin (i + 1), ∃ j : Fin (s + 1), f j = g x := fun x ↦ by
    simpa using hsub (mem_map_of_mem g.toEmbedding (mem_univ x))
  choose ψ hψ using hmem_map
  let hom : pathGraph (i + 1) →g pathGraph (s + 1) :=
    { toFun := ψ
      map_rel' := fun {x y} hadj ↦ by
        rw [← f.map_rel_iff, hψ x, hψ y]; exact g.map_rel_iff.mpr hadj }
  obtain ⟨w⟩ := (connected_pathGraph_add_one i) a b
  have hψa : ψ a = ⟨0, by omega⟩ := f.injective ((hψ a).trans ha)
  have hψb : ψ b = ⟨s, by omega⟩ := f.injective ((hψ b).trans hb)
  have hfull : Finset.univ.map f.toEmbedding ⊆ Finset.univ.map g.toEmbedding := fun v hv ↦ by
    obtain ⟨j, _, rfl⟩ := mem_map.mp hv
    have hj_supp : j ∈ (w.map hom).support :=
      Walk.mem_support_hasse_of_ge_of_le (α := Fin (s + 1)) (x := j) (w.map hom)
        (by change ψ a ≤ j; rw [hψa]; exact Fin.zero_le j)
        (by change j ≤ ψ b; rw [hψb]; exact Fin.le_last j)
    rw [Walk.support_map, List.mem_map] at hj_supp
    obtain ⟨x, _, hxj⟩ := hj_supp
    change ψ x = j at hxj; change f j ∈ _; rw [← hxj, hψ x]
    exact mem_map_of_mem g.toEmbedding (mem_univ x)
  have hcard_le := card_le_card hfull
  simp only [card_map, card_univ, Fintype.card_fin] at hcard_le; omega

/-- Every induced `(s - 1)`-subpath `S' ⊆ Finset.univ.map f` (`2 ≤ s`) of an ordered induced
`s`-path `f` is either the prefix `{f 0, ..., f (s - 1)}` or the suffix `{f 1, ..., f s}`. -/
theorem eq_prefix_or_suffix_of_subpath_pred [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    (hs : 2 ≤ s) (f : pathGraph (s + 1) ↪g G) {S' : Finset V}
    (hS' : IsInducedPathSet G (s - 1) S') (hsub : S' ⊆ Finset.univ.map f.toEmbedding) :
    S' = (Finset.univ.image fun j : Fin s ↦ f ⟨0 + j.1, by omega⟩) ∨
      S' = (Finset.univ.image fun j : Fin s ↦ f ⟨1 + j.1, by omega⟩) := by
  have hcardS' : #S' = s := by rw [hS'.card_eq]; omega
  rcases not_both_endpoints_mem_of_subpath (by omega : s - 1 < s) f hS' hsub with hnot0 | hnots
  · right
    let suf := Finset.univ.image fun j : Fin s ↦ f ⟨1 + j.1, by omega⟩
    have hsuf_card : #suf = s := by
      rw [card_image_of_injective _ (fun i j h ↦ Fin.ext (by
        have := Fin.mk.inj (f.injective h); omega)), card_univ, Fintype.card_fin]
    refine eq_of_subset_of_card_le (fun v hv ↦ ?_) (by rw [hsuf_card, hcardS'])
    obtain ⟨j, _, rfl⟩ := mem_map.mp (hsub hv)
    have hj0 : j.1 ≠ 0 := fun h0 ↦ hnot0 ((Fin.ext h0 : j = ⟨0, by omega⟩) ▸ hv)
    exact mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, mem_univ _, congrArg f (Fin.ext (by dsimp; omega))⟩
  · left
    let pre := Finset.univ.image fun j : Fin s ↦ f ⟨0 + j.1, by omega⟩
    have hpre_card : #pre = s := by
      rw [card_image_of_injective _ (fun i j h ↦ Fin.ext (by
        have := Fin.mk.inj (f.injective h); omega)), card_univ, Fintype.card_fin]
    refine eq_of_subset_of_card_le (fun v hv ↦ ?_) (by rw [hpre_card, hcardS'])
    obtain ⟨j, _, rfl⟩ := mem_map.mp (hsub hv)
    have hjs : j.1 ≠ s := fun hs' ↦ hnots ((Fin.ext hs' : j = ⟨s, by omega⟩) ▸ hv)
    exact mem_image.mpr ⟨⟨j.1, by omega⟩, mem_univ _, congrArg f (Fin.ext (by dsimp; omega))⟩

end InducedPaths

end Papers.arxiv_2411_12659
