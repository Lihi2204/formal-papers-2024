module

/-
Source paper attribution (adapted work):
- Source: Karim Adiprasito and Zuzana Patáková, "A higher-dimensional version of Fáry's Theorem",
  arXiv:2404.12265v3, https://arxiv.org/abs/2404.12265v3; published in Bulletin of the London
  Mathematical Society (2025), https://doi.org/10.1112/blms.70036.
- Copyright: Copyright © 2024 Karim Adiprasito, Zuzana Patáková (retained under CC BY 4.0).
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
  Disclaimer of Warranties and Limitation of Liability).
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source
  paper above. Nothing in this adaptation implies endorsement by the original authors, journal, or
  licensor.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgeContraction

/-!
# Edge Contractions, Edge Subdivisions, and Strong Inducedness (Section 1.2)

This module formalizes Section 1.2 (*Edge contractions & subdivisions*) of Karim Adiprasito and
Zuzana Patáková, *"A higher-dimensional version of Fáry's Theorem"*, `arXiv:2404.12265v3`, on
canonical `PreAbstractSimplicialComplex` carriers:

- missing-simplex characterization of valid edges (`validEdge_iff_no_missingSimplex`): an edge
  `e = {u, v} ∈ Γ` (`u ≠ v`) satisfies the link condition `IsContractibleEdge Γ u v` if and only
  if `e` is not contained in any missing simplex of `Γ`;
- monotonicity and inducedness preservation of edge subdivisions
  (`edgeSubdivision_mono_and_induced`):
  for `Γ ≤ Δ` (respectively `IsInduced Γ Δ`) and `{u, v} ∈ Γ`, `stellarSubdivision Γ {u, v} w` is
  a subcomplex (respectively an induced subcomplex) of `stellarSubdivision Δ {u, v} w`;
- Figure 3: explicit `6`-vertex complex `figure3AmbientComplex` (`Fin 7` with fresh subdivision
  vertex `6`) certifying simultaneously:
  1. edge `f = {0, 1}` is NOT valid because `{0, 1, 5}` is a missing `2`-simplex containing `f`;
  2. edge `e = {1, 4}` IS valid in `Δ`;
  3. for the non-induced subcomplex `Γ = {14, 34}`, `subd_e Γ ≤ subd_e Δ` is a subcomplex that is
     NOT induced (certified by the `2`-simplex `{6, 3, 4}` in `subd_e Δ \ subd_e Γ`);
- Lemma 7: if `Γ` is a strongly induced subcomplex of `Δ` and `e = {u, v}` is a valid edge of `Γ`,
  then `e` is also a valid edge of `Δ` (arising from the fact
  `missingSimplex_of_stronglyInduced_inter_two_le` that missing simplices of `Δ` meeting `Γ` in at
  least two vertices are missing simplices of `Γ`) and `edgeContract Γ u v` is a strongly induced
  subcomplex of `edgeContract Δ u v` (`stronglyInduced_edgeContract`);
- Lemma 8: if `Γ` is a strongly induced subcomplex of `Δ` and `e = {u, v}` is an edge of `Γ`, then
  `subd_e Γ` (embedded on the left summand) is a strongly induced subcomplex of the biased derived
  subdivision `(subd_e Δ)'` of the pair `subd_e Γ ≤ subd_e Δ`
  (`stronglyInduced_edgeSubd_biasedDerived`).

All declarations in this file are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2404_12265.validEdge_iff_no_missingSimplex`: equivalence between valid edges
  (`IsContractibleEdge`) and avoidance of missing simplices.
- `Papers.arxiv_2404_12265.edgeSubdivision_mono_and_induced`: preservation of subcomplexes
  and induced subcomplexes under edge subdivision.
- `Papers.arxiv_2404_12265.missingSimplex_of_stronglyInduced_inter_two_le`: missing simplices
  of `Δ` intersecting a strongly induced `Γ` in `≥ 2` vertices are missing simplices of `Γ`.
- `Papers.arxiv_2404_12265.stronglyInduced_edgeContract`: Lemma 7.
- `Papers.arxiv_2404_12265.stronglyInduced_edgeSubd_biasedDerived`: Lemma 8.
- `Papers.arxiv_2404_12265.figure3AmbientComplex`,
  `Papers.arxiv_2404_12265.figure3Subcomplex`,
  `Papers.arxiv_2404_12265.figure3_subd_contr_witness`: Figure 3 complete witness.

## Source correspondence

- Section 1.2 (`triangulations.tex`, lines 807--812): `validEdge_iff_no_missingSimplex`,
  `edgeSubdivision_mono_and_induced`.
- Figure 3 (`triangulations.tex`, lines 813--817): `figure3AmbientComplex`, `figure3Subcomplex`,
  `figure3_subd_contr_witness`.
- Lemma 7 (`triangulations.tex`, lines 822--832):
  `missingSimplex_of_stronglyInduced_inter_two_le`, `stronglyInduced_edgeContract`.
- Lemma 8 (`triangulations.tex`, lines 837--843): `stronglyInduced_edgeSubd_biasedDerived`.
-/

public section

open Finset PreAbstractSimplicialComplex

namespace Papers.arxiv_2404_12265

/-! ### 1. Valid Edges, Missing Simplices, and Edge Subdivisions -/

section BasicEdgeProperties

variable {ι : Type*} [DecidableEq ι]

/-- An edge `{u, v} ∈ Γ` (`u ≠ v`) is valid (`IsContractibleEdge Γ u v`) if and only if `{u, v}`
is not contained in any missing simplex of `Γ` (Section 1.2, line 808). -/
theorem validEdge_iff_no_missingSimplex {Γ : PreAbstractSimplicialComplex ι}
    {u v : ι} (huv : u ≠ v) (he : ({u, v} : Finset ι) ∈ Γ) :
    IsContractibleEdge Γ u v ↔
      ¬ ∃ σ : Finset ι, IsMissingSimplex Γ σ ∧ ({u, v} : Finset ι) ⊆ σ :=
  isContractibleEdge_iff_not_exists_isMissingSimplex huv he

/-- Let `Γ ≤ Δ` and let `{u, v}` be an edge of `Γ`. Then the edge subdivision
`stellarSubdivision Γ {u, v} w` is a subcomplex of `stellarSubdivision Δ {u, v} w`, and if `Γ` is
an induced subcomplex of `Δ`, then `stellarSubdivision Γ {u, v} w` is an induced subcomplex of
`stellarSubdivision Δ {u, v} w` (Section 1.2, lines 810--811). -/
theorem edgeSubdivision_mono_and_induced {Γ Δ : PreAbstractSimplicialComplex ι}
    {u v w : ι} (he : ({u, v} : Finset ι) ∈ Γ) :
    (Γ ≤ Δ →
      stellarSubdivision Γ {u, v} w ≤ stellarSubdivision Δ {u, v} w) ∧
    (IsInduced Γ Δ →
      IsInduced (stellarSubdivision Γ {u, v} w) (stellarSubdivision Δ {u, v} w)) :=
  ⟨fun hle ↦ stellarSubdivision_mono hle, fun hind ↦ hind.stellarSubdivision (v := w) he⟩

end BasicEdgeProperties

/-! ### 2. Strong Inducedness under Valid Edge Contraction and Edge Subdivision (Lemmata 7 & 8) -/

section LemmataSevenAndEight

variable {ι : Type*} [DecidableEq ι] {Γ Δ : PreAbstractSimplicialComplex ι}

/-- Proof-step fact from Lemma 7 (`triangulations.tex`, line 827): if `Γ` is a strongly induced
subcomplex of `Δ`, then every missing simplex of `Δ` intersecting `Γ` in more than a single vertex
is a missing simplex of `Γ`. -/
theorem missingSimplex_of_stronglyInduced_inter_two_le
    [DecidablePred fun v : ι ↦ ({v} : Finset ι) ∈ Γ]
    (h : IsStronglyInduced Γ Δ) {σ : Finset ι} (hmiss : IsMissingSimplex Δ σ)
    (hinter : 2 ≤ (σ.filter fun v ↦ ({v} : Finset ι) ∈ Γ).card) :
    IsMissingSimplex Γ σ :=
  h.isMissingSimplex_of_two_le_card_inter hmiss hinter

/-- **Preservation of strong inducedness and validity under edge contraction** (Lemma 7): let `Γ`
be a strongly induced subcomplex of `Δ` and let `{u, v}` be a valid edge of `Γ`. Then `{u, v}` is
also a valid edge of `Δ` (so `edgeContract Δ u v` is a genuine valid edge contraction) and
`edgeContract Γ u v` is a strongly induced subcomplex of `edgeContract Δ u v`. -/
theorem stronglyInduced_edgeContract
    (h : IsStronglyInduced Γ Δ) {u v : ι} (hvalid : IsContractibleEdge Γ u v) :
    IsContractibleEdge Δ u v ∧
    IsStronglyInduced (edgeContract Γ u v) (edgeContract Δ u v) :=
  ⟨h.isContractibleEdge_ambient hvalid, h.edgeContract hvalid⟩

/-- **Strong inducedness of edge subdivision after biased derived subdivision** (Lemma 8): let `Γ`
be a strongly induced subcomplex of `Δ` and let `{u, v}` be an edge (or any nonempty face
`{u, v} ∈ Γ`) of `Γ`. Then `stellarSubdivision Γ {u, v} w` (embedded on the left summand via
`Sum.inl`) is a strongly induced subcomplex of the biased derived subdivision of the pair
`stellarSubdivision Γ {u, v} w ≤ stellarSubdivision Δ {u, v} w`. -/
theorem stronglyInduced_edgeSubd_biasedDerived
    (h : IsStronglyInduced Γ Δ) {u v w : ι} (he : ({u, v} : Finset ι) ∈ Γ) :
    IsStronglyInduced
      ((stellarSubdivision Γ {u, v} w).map (Sum.inl : ι → ι ⊕ Finset ι))
      (biasedDerivedSubdivision
        (stellarSubdivision Γ {u, v} w) (stellarSubdivision Δ {u, v} w)) :=
  h.edgeSubdBiased he

end LemmataSevenAndEight

/-! ### 3. Figure 3 Witness (Invalid Edge, Valid Edge, and Non-Induced Edge Subdivision) -/

section Figure3Witness

/-- The `6`-vertex ambient complex `Δ` from Figure 3 on `Fin 7` (where vertices `0, 1, 2, 3, 4, 5`
correspond to 1-indexed `1, 2, 3, 4, 5, 6`, and vertex `6` is reserved as the fresh subdivision
vertex `v`): facets are the `2`-simplices `{1, 2, 4}`, `{1, 3, 4}`, `{0, 1, 4}` (corresponding to
`{2, 3, 5}`, `{2, 4, 5}`, `{1, 2, 5}`) together with the two hollow boundary edges `{0, 5}`,
`{1, 5}` (corresponding to `{1, 6}`, `{2, 6}`) forming the missing triangle `{0, 1, 5}`
(`{1, 2, 6}`). -/
@[expose] def figure3AmbientComplex : PreAbstractSimplicialComplex (Fin 7) :=
  ofFacetFinset {{1, 2, 4}, {1, 3, 4}, {0, 1, 4}, {0, 5}, {1, 5}}

/-- Definitional unfolding of `figure3AmbientComplex`. -/
theorem figure3AmbientComplex_def :
    figure3AmbientComplex = ofFacetFinset {{1, 2, 4}, {1, 3, 4}, {0, 1, 4}, {0, 5}, {1, 5}} :=
  rfl

/-- Membership characterization for `figure3AmbientComplex`. -/
@[simp] theorem mem_figure3AmbientComplex_iff {σ : Finset (Fin 7)} :
    σ ∈ figure3AmbientComplex ↔
      σ.Nonempty ∧
        ∃ φ ∈ ({{1, 2, 4}, {1, 3, 4}, {0, 1, 4}, {0, 5}, {1, 5}} : Finset (Finset (Fin 7))),
          σ ⊆ φ :=
  mem_ofFacetFinset_iff

/-- The subcomplex `Γ ≤ Δ` from Figure 3 with top-dimensional faces `{1, 4}` and `{3, 4}`
(corresponding to 1-indexed `{2, 5}` and `{4, 5}`). -/
@[expose] def figure3Subcomplex : PreAbstractSimplicialComplex (Fin 7) :=
  ofFacetFinset {{1, 4}, {3, 4}}

/-- Definitional unfolding of `figure3Subcomplex`. -/
theorem figure3Subcomplex_def :
    figure3Subcomplex = ofFacetFinset {{1, 4}, {3, 4}} :=
  rfl

/-- Membership characterization for `figure3Subcomplex`. -/
@[simp] theorem mem_figure3Subcomplex_iff {σ : Finset (Fin 7)} :
    σ ∈ figure3Subcomplex ↔
      σ.Nonempty ∧ ∃ φ ∈ ({{1, 4}, {3, 4}} : Finset (Finset (Fin 7))), σ ⊆ φ :=
  mem_ofFacetFinset_iff

private lemma not_mem_figure3AmbientComplex_of_not_subset {σ : Finset (Fin 7)}
    (h : ¬ σ ⊆ {1, 2, 4} ∧ ¬ σ ⊆ {1, 3, 4} ∧ ¬ σ ⊆ {0, 1, 4} ∧ ¬ σ ⊆ {0, 5} ∧ ¬ σ ⊆ {1, 5}) :
    σ ∉ figure3AmbientComplex := by
  rw [mem_figure3AmbientComplex_iff]
  rintro ⟨_, φ, hφ, hsub⟩
  simp only [mem_insert, mem_singleton] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · exact h.1 hsub
  · exact h.2.1 hsub
  · exact h.2.2.1 hsub
  · exact h.2.2.2.1 hsub
  · exact h.2.2.2.2 hsub

private lemma figure3_isMissingSimplex_015 :
    IsMissingSimplex figure3AmbientComplex {0, 1, 5} := by
  refine ⟨by decide, not_mem_figure3AmbientComplex_of_not_subset (by decide),
    fun τ hτne hτssub ↦ ?_⟩
  rw [mem_figure3AmbientComplex_iff]
  refine ⟨hτne, ?_⟩
  have hnot_all : ¬ ({0, 1, 5} : Finset (Fin 7)) ⊆ τ := hτssub.2
  by_cases h5 : (5 : Fin 7) ∈ τ
  · by_cases h0 : (0 : Fin 7) ∈ τ
    · have h1 : (1 : Fin 7) ∉ τ := fun h1 ↦ hnot_all (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
      refine ⟨{0, 5}, by decide, fun x hx ↦ ?_⟩
      have hx' := hτssub.1 hx
      simp only [mem_insert, mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (h1 hx).elim
      · exact Or.inr rfl
    · refine ⟨{1, 5}, by decide, fun x hx ↦ ?_⟩
      have hx' := hτssub.1 hx
      simp only [mem_insert, mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · exact (h0 hx).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
  · refine ⟨{0, 1, 4}, by decide, fun x hx ↦ ?_⟩
    have hx' := hτssub.1 hx
    simp only [mem_insert, mem_singleton] at hx' ⊢
    rcases hx' with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact (h5 hx).elim

private lemma figure3_isContractibleEdge_14 :
    IsContractibleEdge figure3AmbientComplex 1 4 := by
  have he_in : ({1, 4} : Finset (Fin 7)) ∈ figure3AmbientComplex :=
    mem_figure3AmbientComplex_iff.mpr ⟨by decide, {1, 2, 4}, by decide, by decide⟩
  rw [isContractibleEdge_iff_not_exists_isMissingSimplex (by decide) he_in]
  rintro ⟨σ, hmiss, h14σ⟩
  have h4σ : (4 : Fin 7) ∈ σ := h14σ (by decide)
  have h1σ : (1 : Fin 7) ∈ σ := h14σ (by decide)
  have hcard_ge3 : 3 ≤ σ.card := by
    by_contra hlt
    have hle2 : σ.card ≤ 2 := by omega
    have heq : ({1, 4} : Finset (Fin 7)) = σ :=
      Finset.eq_of_subset_of_card_le h14σ (by simpa using hle2)
    exact hmiss.2.1 (heq ▸ he_in)
  have hno_pair : ∀ a b : Fin 7, ({a, b} : Finset (Fin 7)) ∉ figure3AmbientComplex →
      a ∈ σ → b ∈ σ → False := fun a b hnot ha hb ↦ by
    have hss : ({a, b} : Finset (Fin 7)) ⊂ σ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
      · simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [← heq] at hcard_ge3
        have hle : ({a, b} : Finset (Fin 7)).card ≤ 2 := Finset.card_le_two
        omega
    exact hnot (hmiss.2.2 {a, b} (by simp) hss)
  have h5not : (5 : Fin 7) ∉ σ := fun h5σ ↦
    hno_pair 4 5 (not_mem_figure3AmbientComplex_of_not_subset (by decide)) h4σ h5σ
  have h6not : (6 : Fin 7) ∉ σ := fun h6σ ↦
    hno_pair 1 6 (not_mem_figure3AmbientComplex_of_not_subset (by decide)) h1σ h6σ
  have hsub01234 : σ ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 7)) := fun x hx ↦ by
    fin_cases x
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact (h5not hx).elim
    · exact (h6not hx).elim
  by_cases h0 : (0 : Fin 7) ∈ σ
  · have h2 : (2 : Fin 7) ∉ σ := fun h2 ↦
      hno_pair 0 2 (not_mem_figure3AmbientComplex_of_not_subset (by decide)) h0 h2
    have h3 : (3 : Fin 7) ∉ σ := fun h3 ↦
      hno_pair 0 3 (not_mem_figure3AmbientComplex_of_not_subset (by decide)) h0 h3
    have hsub : σ ⊆ {0, 1, 4} := fun x hx ↦ by
      have hx' := hsub01234 hx
      simp only [mem_insert, mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (h2 hx).elim
      · exact (h3 hx).elim
      · exact Or.inr (Or.inr rfl)
    exact hmiss.2.1 (mem_figure3AmbientComplex_iff.mpr ⟨hmiss.1, {0, 1, 4}, by decide, hsub⟩)
  · by_cases h2 : (2 : Fin 7) ∈ σ
    · have h3 : (3 : Fin 7) ∉ σ := fun h3 ↦
        hno_pair 2 3 (not_mem_figure3AmbientComplex_of_not_subset (by decide)) h2 h3
      have hsub : σ ⊆ {1, 2, 4} := fun x hx ↦ by
        have hx' := hsub01234 hx
        simp only [mem_insert, mem_singleton] at hx' ⊢
        rcases hx' with rfl | rfl | rfl | rfl | rfl
        · exact (h0 hx).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact (h3 hx).elim
        · exact Or.inr (Or.inr rfl)
      exact hmiss.2.1 (mem_figure3AmbientComplex_iff.mpr ⟨hmiss.1, {1, 2, 4}, by decide, hsub⟩)
    · have hsub : σ ⊆ {1, 3, 4} := fun x hx ↦ by
        have hx' := hsub01234 hx
        simp only [mem_insert, mem_singleton] at hx' ⊢
        rcases hx' with rfl | rfl | rfl | rfl | rfl
        · exact (h0 hx).elim
        · exact Or.inl rfl
        · exact (h2 hx).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      exact hmiss.2.1 (mem_figure3AmbientComplex_iff.mpr ⟨hmiss.1, {1, 3, 4}, by decide, hsub⟩)

/-- **Figure 3**: on `Δ = figure3AmbientComplex` and `Γ = figure3Subcomplex` (with fresh vertex
`6` for `v`):
1. `{0, 1, 5}` is a missing `2`-simplex of `Δ`, certifying that edge `f = {0, 1}` is NOT valid;
2. edge `e = {1, 4}` IS valid in `Δ`;
3. `Γ ≤ Δ` and `{6} ∉ Δ`, and `stellarSubdivision Γ {1, 4} 6 ≤ stellarSubdivision Δ {1, 4} 6`, yet
   `stellarSubdivision Γ {1, 4} 6` is NOT an induced subcomplex of `stellarSubdivision Δ {1, 4} 6`
   as certified by the `2`-simplex `{6, 3, 4}` whose vertices `{6}`, `{3}`, `{4}` all belong to
   `stellarSubdivision Γ {1, 4} 6`. -/
theorem figure3_subd_contr_witness :
    IsMissingSimplex figure3AmbientComplex {0, 1, 5} ∧
    ¬ IsContractibleEdge figure3AmbientComplex 0 1 ∧
    IsContractibleEdge figure3AmbientComplex 1 4 ∧
    figure3Subcomplex ≤ figure3AmbientComplex ∧
    ({6} : Finset (Fin 7)) ∉ figure3AmbientComplex ∧
    stellarSubdivision figure3Subcomplex {1, 4} 6 ≤
      stellarSubdivision figure3AmbientComplex {1, 4} 6 ∧
    ({6, 3, 4} : Finset (Fin 7)) ∈ stellarSubdivision figure3AmbientComplex {1, 4} 6 ∧
    ({6, 3, 4} : Finset (Fin 7)) ∉ stellarSubdivision figure3Subcomplex {1, 4} 6 ∧
    ¬ IsInduced (stellarSubdivision figure3Subcomplex {1, 4} 6)
        (stellarSubdivision figure3AmbientComplex {1, 4} 6) := by
  have hf_in : ({0, 1} : Finset (Fin 7)) ∈ figure3AmbientComplex :=
    mem_figure3AmbientComplex_iff.mpr ⟨by decide, {0, 1, 4}, by decide, by decide⟩
  have hnot_f : ¬ IsContractibleEdge figure3AmbientComplex 0 1 := by
    rw [isContractibleEdge_iff_not_exists_isMissingSimplex (by decide) hf_in]
    push Not
    exact ⟨{0, 1, 5}, figure3_isMissingSimplex_015, by decide⟩
  have hle : figure3Subcomplex ≤ figure3AmbientComplex := by
    intro σ hσ
    change σ ∈ figure3Subcomplex at hσ
    change σ ∈ figure3AmbientComplex
    rw [mem_figure3Subcomplex_iff] at hσ
    rw [mem_figure3AmbientComplex_iff]
    obtain ⟨hne, φ, hφ, hsub⟩ := hσ
    refine ⟨hne, ?_⟩
    simp only [mem_insert, mem_singleton] at hφ
    rcases hφ with rfl | rfl <;> exact ⟨{1, 3, 4}, by decide, hsub.trans (by decide)⟩
  have h6_fresh : ({6} : Finset (Fin 7)) ∉ figure3AmbientComplex :=
    not_mem_figure3AmbientComplex_of_not_subset (by decide)
  have h634_in_Δ :
      ({6, 3, 4} : Finset (Fin 7)) ∈ stellarSubdivision figure3AmbientComplex {1, 4} 6 := by
    have h6_not_34 : (6 : Fin 7) ∉ ({3, 4} : Finset (Fin 7)) := by decide
    change insert 6 ({3, 4} : Finset (Fin 7)) ∈ stellarSubdivision figure3AmbientComplex {1, 4} 6
    rw [insert_mem_stellarSubdivision_iff h6_not_34]
    exact ⟨by decide,
      mem_figure3AmbientComplex_iff.mpr ⟨by decide, {1, 3, 4}, by decide, by decide⟩⟩
  have h634_not_Γ :
      ({6, 3, 4} : Finset (Fin 7)) ∉ stellarSubdivision figure3Subcomplex {1, 4} 6 := by
    have h6_not_34 : (6 : Fin 7) ∉ ({3, 4} : Finset (Fin 7)) := by decide
    change insert 6 ({3, 4} : Finset (Fin 7)) ∉ stellarSubdivision figure3Subcomplex {1, 4} 6
    rw [insert_mem_stellarSubdivision_iff h6_not_34]
    rintro ⟨_, hmem⟩
    rw [mem_figure3Subcomplex_iff] at hmem
    obtain ⟨_, φ, hφ, hs⟩ := hmem
    simp only [mem_insert, mem_singleton] at hφ
    rcases hφ with rfl | rfl <;> exact absurd hs (by decide)
  have hnot_ind : ¬ IsInduced (stellarSubdivision figure3Subcomplex {1, 4} 6)
      (stellarSubdivision figure3AmbientComplex {1, 4} 6) := by
    intro hind
    refine h634_not_Γ (hind.2 {6, 3, 4} h634_in_Δ fun w hw ↦ ?_)
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · have h6_not_empty : (6 : Fin 7) ∉ (∅ : Finset (Fin 7)) := by decide
      change insert 6 (∅ : Finset (Fin 7)) ∈ stellarSubdivision figure3Subcomplex {1, 4} 6
      rw [insert_mem_stellarSubdivision_iff h6_not_empty]
      exact ⟨by decide, mem_figure3Subcomplex_iff.mpr ⟨by decide, {1, 4}, by decide, by decide⟩⟩
    · rw [mem_stellarSubdivision_iff_of_notMem (by decide)]
      exact ⟨mem_figure3Subcomplex_iff.mpr ⟨by decide, {3, 4}, by decide, by decide⟩, by decide⟩
    · rw [mem_stellarSubdivision_iff_of_notMem (by decide)]
      exact ⟨mem_figure3Subcomplex_iff.mpr ⟨by decide, {3, 4}, by decide, by decide⟩, by decide⟩
  exact ⟨figure3_isMissingSimplex_015, hnot_f, figure3_isContractibleEdge_14, hle, h6_fresh,
    stellarSubdivision_mono hle, h634_in_Δ, h634_not_Γ, hnot_ind⟩

end Figure3Witness

end Papers.arxiv_2404_12265
