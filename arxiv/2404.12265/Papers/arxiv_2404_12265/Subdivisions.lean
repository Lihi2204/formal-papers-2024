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

public import PaperLib.AlgebraicTopology.SimplicialComplex.BiasedDerived

/-!
# Subdivisions, Induced Subcomplexes, and Biased Derived Subdivisions (Section 1.1)

This module formalizes Section 1.1 (*Subdivisions*) of Karim Adiprasito and Zuzana Patáková,
*"A higher-dimensional version of Fáry's Theorem"*, `arXiv:2404.12265v3`, on canonical
`PreAbstractSimplicialComplex` carriers:

- compatibility and inducedness of derived (barycentric) subdivisions
  (`derived_subcomplex_isInduced`, together with the canonical simplicial isomorphism
  `PreAbstractSimplicialComplex.derivedSubcomplexEquiv` from
  `PaperLib.AlgebraicTopology.SimplicialComplex.BiasedDerived`);
- strong inducedness vs. inducedness (`IsStronglyInduced.isInduced`) together with both concrete
  `Fin 4` four-cycle witnesses from Figure 1: the `4`-cycle inside a `4`-cycle plus diagonal
  (`figure1_left_derived_induced_not_stronglyInduced`) and inside a filled triangle plus two edges
  (`figure1_right_derived_induced_not_stronglyInduced`);
- Lemma 6: if `Γ` is an induced subcomplex of `Δ`, then `Γ` (embedded on the left summand via
  `Sum.inl`) is a strongly induced subcomplex of the biased derived subdivision
  `biasedDerivedSubdivision Γ Δ` (`biasedDerivedSubdivision_isStronglyInduced`), which for finite
  `Δ` is obtained by forward stellar subdivisions at faces of `Δ \ Γ` in reverse order of inclusion
  (`biasedDerivedSubdivision_stellarMoveReachable`);
- Figure 2: explicit `Fin 3` calculation for an edge `{0, 1}` inside a `2`-simplex `{0, 1, 2}`
  certifying both strong inducedness of the biased derived subdivision and the star-intersection
  identity `Γ ∩ st_{1, 123} Δ' = simplex {1, 2}` (`figure2_biasedDerived_edge_triangle`).

All declarations in this file are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2404_12265.derived_subcomplex_isInduced`: derived subdivision of `Γ ≤ Δ` is
  an induced subcomplex of the derived subdivision of `Δ` (and coincides with its induced
  restriction on the vertices of `derivedSubcomplex Γ Δ`).
- `Papers.arxiv_2404_12265.biasedDerivedSubdivision_isStronglyInduced`: Lemma 6.
- `Papers.arxiv_2404_12265.biasedDerivedSubdivision_stellarMoveReachable`: reverse-inclusion
  stellar-subdivision realization of the biased derived subdivision on finite complexes.
- `Papers.arxiv_2404_12265.figure1_left_derived_induced_not_stronglyInduced`,
  `Papers.arxiv_2404_12265.fourCycleTriangleComplex`,
  `Papers.arxiv_2404_12265.figure1_right_derived_induced_not_stronglyInduced`: Figure 1
  witnesses (left and right panels).
- `Papers.arxiv_2404_12265.figure2_biasedDerived_edge_triangle`: Figure 2 witness and explicit
  star-intersection computation.

## Source correspondence

- Section 1.1 (`triangulations.tex`, lines 772--787): `derived_subcomplex_isInduced`,
  `PreAbstractSimplicialComplex.derivedSubcomplexEquiv`,
  `biasedDerivedSubdivision_stellarMoveReachable`.
- Figure 1 (`triangulations.tex`, lines 780--783):
  `figure1_left_derived_induced_not_stronglyInduced`,
  `figure1_right_derived_induced_not_stronglyInduced`.
- Lemma 6 (`triangulations.tex`, lines 788--790): `biasedDerivedSubdivision_isStronglyInduced`.
- Figure 2 (`triangulations.tex`, lines 799--802): `figure2_biasedDerived_edge_triangle`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace Papers.arxiv_2404_12265

/-! ### 1. Compatibility and Inducedness of Derived Subdivisions -/

section DerivedCompatibility

variable {ι : Type*}

/-- For any pair `(Γ, Δ)`, the derived subcomplex `derivedSubcomplex Γ Δ` is an induced
subcomplex of the derived subdivision `barycentricSubdivision Δ`, and coincides with the
induced restriction of `barycentricSubdivision Δ` to the vertices of `derivedSubcomplex Γ Δ`
(Section 1.1 and Footnote 2). -/
theorem derived_subcomplex_isInduced (Γ Δ : PreAbstractSimplicialComplex ι) :
    IsInduced (derivedSubcomplex Γ Δ)
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Δ).toPreAbstractSimplicialComplex ∧
    derivedSubcomplex Γ Δ =
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Δ).toPreAbstractSimplicialComplex.induceOn (derivedSubcomplex Γ Δ).vertices := by
  have hind := isInduced_derivedSubcomplex Γ Δ
  exact ⟨hind, (isInduced_iff_eq_restrict.mp hind).2⟩

end DerivedCompatibility

/-! ### 2. Biased Derived Subdivision and Strong Inducedness (Lemma 6) -/

section BiasedDerivedLemma

variable {ι : Type*} [DecidableEq ι]

/-- **Biased derived subdivision makes an induced subcomplex strongly induced** (Lemma 6): if `Γ`
is an induced subcomplex of `Δ`, then `Γ` (embedded on the left summand via `Sum.inl`) is a
strongly induced subcomplex of the biased derived subdivision `biasedDerivedSubdivision Γ Δ`. -/
theorem biasedDerivedSubdivision_isStronglyInduced
    {Γ Δ : PreAbstractSimplicialComplex ι} (h : IsInduced Γ Δ) :
    IsStronglyInduced (Γ.map (Sum.inl : ι → ι ⊕ Finset ι)) (biasedDerivedSubdivision Γ Δ) :=
  isStronglyInduced_biasedDerivedSubdivision h

/-- For a finite simplicial complex `Δ` and any subcomplex `Γ ≤ Δ`, the biased derived subdivision
`biasedDerivedSubdivision Γ Δ` is obtained from `Δ.map Sum.inl` by a finite sequence of forward
stellar subdivisions at the faces of `Δ \ Γ` in reverse order of inclusion, and is therefore PL
homeomorphic to `Δ`. -/
theorem biasedDerivedSubdivision_stellarMoveReachable
    {Γ Δ : PreAbstractSimplicialComplex ι} (h : Γ ≤ Δ) (hfin : Δ.faces.Finite) :
    Relation.ReflTransGen IsStellarMove
      (Δ.map (Sum.inl : ι → ι ⊕ Finset ι)) (biasedDerivedSubdivision Γ Δ) ∧
    PLHomeomorphic Δ (biasedDerivedSubdivision Γ Δ) :=
  ⟨stellarMoveReachable_biasedDerivedSubdivision h hfin,
    plHomeomorphic_biasedDerivedSubdivision h hfin⟩

end BiasedDerivedLemma

/-! ### 3. Concrete Witnesses from Figure 1 and Figure 2 -/

section FigureWitnesses

/-- **Figure 1 (left panel)**: for the `4`-cycle `Γ = {01, 12, 23, 03}` on `Fin 4` inside
`Δ = {01, 12, 23, 03, 13}`, `Γ` is not induced in `Δ`; after one derived subdivision, `D Γ` is an
induced subcomplex of `D Δ`, yet `D Γ` is NOT strongly induced in `D Δ` (certified by the
barycenter vertex `v = {1, 3}`). -/
theorem figure1_left_derived_induced_not_stronglyInduced :
    ¬ IsInduced fourCycleComplex fourCycleDiagComplex ∧
    IsInduced (derivedSubcomplex fourCycleComplex fourCycleDiagComplex)
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        fourCycleDiagComplex).toPreAbstractSimplicialComplex ∧
    ¬ IsStronglyInduced (derivedSubcomplex fourCycleComplex fourCycleDiagComplex)
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        fourCycleDiagComplex).toPreAbstractSimplicialComplex :=
  ⟨not_isInduced_fourCycle_fourCycleDiag, isInduced_and_not_isStronglyInduced_derived_fourCycle.1,
    isInduced_and_not_isStronglyInduced_derived_fourCycle.2⟩

/-- The ambient complex `Δ = {013, 12, 23}` on `Fin 4` from the right panel of Figure 1
(corresponding to 1-indexed `{124, 23, 34}`), consisting of one `2`-simplex `{0, 1, 3}` and two
edges `{1, 2}`, `{2, 3}`. -/
def fourCycleTriangleComplex : PreAbstractSimplicialComplex (Fin 4) :=
  ofFacetFinset {{0, 1, 3}, {1, 2}, {2, 3}}

/-- Definitional unfolding of `fourCycleTriangleComplex`. -/
theorem fourCycleTriangleComplex_def :
    fourCycleTriangleComplex = ofFacetFinset {{0, 1, 3}, {1, 2}, {2, 3}} :=
  rfl

/-- Membership characterization for `fourCycleTriangleComplex`. -/
@[simp] theorem mem_fourCycleTriangleComplex_iff {σ : Finset (Fin 4)} :
    σ ∈ fourCycleTriangleComplex ↔
      σ.Nonempty ∧ ∃ φ ∈ ({{0, 1, 3}, {1, 2}, {2, 3}} : Finset (Finset (Fin 4))), σ ⊆ φ :=
  mem_ofFacetFinset_iff

/-- **Figure 1 (right panel)**: for the `4`-cycle `Γ = {01, 12, 23, 03}` on `Fin 4` inside
`Δ = {013, 12, 23}` (`fourCycleTriangleComplex`), `Γ ≤ Δ` becomes an induced subcomplex `D Γ ≤ D Δ`
after derived subdivision, yet is NOT strongly induced in `D Δ` because the closed star of the
`2`-simplex barycenter `v = {0, 1, 3}` meets `D Γ` in the path of two edges `{{0}, {0, 1}}` and
`{{0}, {0, 3}}`, whose vertices `{0, 1}` and `{0, 3}` are incomparable and do not span a single
simplex of `D Γ`. -/
theorem figure1_right_derived_induced_not_stronglyInduced :
    fourCycleComplex ≤ fourCycleTriangleComplex ∧
    IsInduced (derivedSubcomplex fourCycleComplex fourCycleTriangleComplex)
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        fourCycleTriangleComplex).toPreAbstractSimplicialComplex ∧
    ¬ IsStronglyInduced (derivedSubcomplex fourCycleComplex fourCycleTriangleComplex)
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        fourCycleTriangleComplex).toPreAbstractSimplicialComplex := by
  have hle : fourCycleComplex ≤ fourCycleTriangleComplex := by
    intro σ hσ
    change σ ∈ fourCycleComplex at hσ
    change σ ∈ fourCycleTriangleComplex
    rw [mem_fourCycleComplex_iff] at hσ
    rw [mem_fourCycleTriangleComplex_iff]
    obtain ⟨hne, φ, hφ, hsub⟩ := hσ
    refine ⟨hne, ?_⟩
    simp only [mem_insert, mem_singleton] at hφ
    rcases hφ with rfl | rfl | rfl | rfl
    · exact ⟨{0, 1, 3}, by decide, hsub.trans (by decide)⟩
    · exact ⟨{1, 2}, by decide, hsub⟩
    · exact ⟨{2, 3}, by decide, hsub⟩
    · exact ⟨{0, 1, 3}, by decide, hsub.trans (by decide)⟩
  refine ⟨hle, isInduced_derivedSubcomplex _ _, fun hsi ↦ ?_⟩
  have h013_mem : ({0, 1, 3} : Finset (Fin 4)) ∈ fourCycleTriangleComplex :=
    mem_fourCycleTriangleComplex_iff.mpr ⟨by decide, {0, 1, 3}, by decide, Finset.Subset.rfl⟩
  have h01_mem : ({0, 1} : Finset (Fin 4)) ∈ fourCycleComplex := by
    rw [mem_fourCycleComplex_iff]
    exact ⟨by decide, {0, 1}, by decide, Finset.Subset.rfl⟩
  have h03_mem : ({0, 3} : Finset (Fin 4)) ∈ fourCycleComplex := by
    rw [mem_fourCycleComplex_iff]
    exact ⟨by decide, {3, 0}, by decide, by decide⟩
  have h013_not : ({0, 1, 3} : Finset (Fin 4)) ∉ fourCycleComplex := by
    intro hmem
    rw [mem_fourCycleComplex_iff] at hmem
    obtain ⟨_, φ, hφ, hsub⟩ := hmem
    simp only [mem_insert, mem_singleton] at hφ
    rcases hφ with rfl | rfl | rfl | rfl <;> exact absurd hsub (by decide)
  let v013 : TauCeti.SetLike.Face fourCycleTriangleComplex := ⟨{0, 1, 3}, h013_mem⟩
  let v01 : TauCeti.SetLike.Face fourCycleTriangleComplex := ⟨{0, 1}, hle h01_mem⟩
  let v03 : TauCeti.SetLike.Face fourCycleTriangleComplex := ⟨{0, 3}, hle h03_mem⟩
  have hv013_in : ({v013} : Finset _) ∈
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        fourCycleTriangleComplex).toPreAbstractSimplicialComplex :=
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision _).singleton_mem v013
  have hv013_not :
      ({v013} : Finset _) ∉ derivedSubcomplex fourCycleComplex fourCycleTriangleComplex := by
    intro hmem
    exact h013_not ((mem_derivedSubcomplex_iff.mp hmem).2 v013 (mem_singleton_self v013))
  obtain ⟨τ, hτΓ, hτeq⟩ := hsi.2 {v013} hv013_in hv013_not
  have hv01_in : ({v01} : Finset _) ∈
      derivedSubcomplex fourCycleComplex fourCycleTriangleComplex ⊓
        closedStar (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          fourCycleTriangleComplex).toPreAbstractSimplicialComplex {v013} := by
    refine ⟨⟨(TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision _).singleton_mem v01,
      fun σ hσ ↦ (mem_singleton.mp hσ) ▸ h01_mem⟩,
      mem_closedStar.mpr ⟨(TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        _).singleton_mem v01, ?_⟩⟩
    change ({v01, v013} : Finset _) ∈
      TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision fourCycleTriangleComplex
    rw [TauCeti.PreAbstractSimplicialComplex.pair_mem_barycentricSubdivision_iff]
    exact Or.inl (show ({0, 1} : Finset (Fin 4)) ⊆ {0, 1, 3} by decide)
  have hv03_in : ({v03} : Finset _) ∈
      derivedSubcomplex fourCycleComplex fourCycleTriangleComplex ⊓
        closedStar (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          fourCycleTriangleComplex).toPreAbstractSimplicialComplex {v013} := by
    refine ⟨⟨(TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision _).singleton_mem v03,
      fun σ hσ ↦ (mem_singleton.mp hσ) ▸ h03_mem⟩,
      mem_closedStar.mpr ⟨(TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        _).singleton_mem v03, ?_⟩⟩
    change ({v03, v013} : Finset _) ∈
      TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision fourCycleTriangleComplex
    rw [TauCeti.PreAbstractSimplicialComplex.pair_mem_barycentricSubdivision_iff]
    exact Or.inl (show ({0, 3} : Finset (Fin 4)) ⊆ {0, 1, 3} by decide)
  rw [hτeq, mem_simplex] at hv01_in hv03_in
  have hv01_τ : v01 ∈ τ := hv01_in.2 (mem_singleton_self v01)
  have hv03_τ : v03 ∈ τ := hv03_in.2 (mem_singleton_self v03)
  have hτ_mem := hτΓ ⟨v01, hv01_τ⟩
  have hchain := TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
    (mem_derivedSubcomplex_iff.mp hτ_mem).1 hv01_τ hv03_τ
  rcases hchain with h13 | h31
  · exact absurd (show ({0, 1} : Finset (Fin 4)) ⊆ {0, 3} from h13) (by decide)
  · exact absurd (show ({0, 3} : Finset (Fin 4)) ⊆ {0, 1} from h31) (by decide)

/-- **Figure 2**: let `Δ` be the `2`-simplex on `Fin 3` and `Γ` be
the edge `{0, 1}` (corresponding to 1-indexed `{1, 2}` inside `{1, 2, 3}`). In the biased derived
subdivision `Δ' = biasedDerivedSubdivision Γ Δ`, `Γ.map Sum.inl` is strongly induced, the
highlighted edge `σ = {Sum.inl 0, Sum.inr univ}` belongs to `Δ' \ Γ`, and
`(Γ.map Sum.inl) ⊓ closedStar Δ' σ = simplex ({0, 1}.image Sum.inl)`. -/
theorem figure2_biasedDerived_edge_triangle :
    let Γ := simplex ({0, 1} : Finset (Fin 3))
    let Δ := simplex (Finset.univ : Finset (Fin 3))
    let Δ' := biasedDerivedSubdivision Γ Δ
    let σ : Finset (Fin 3 ⊕ Finset (Fin 3)) := {Sum.inl 0, Sum.inr Finset.univ}
    IsStronglyInduced (Γ.map Sum.inl) Δ' ∧
    σ ∈ Δ' ∧ σ ∉ Γ.map Sum.inl ∧
    (Γ.map Sum.inl) ⊓ closedStar Δ' σ =
      simplex (({0, 1} : Finset (Fin 3)).image Sum.inl) := by
  dsimp only
  let Γ := simplex ({0, 1} : Finset (Fin 3))
  let Δ := simplex (Finset.univ : Finset (Fin 3))
  let Δ' := biasedDerivedSubdivision Γ Δ
  let σ : Finset (Fin 3 ⊕ Finset (Fin 3)) := {Sum.inl 0, Sum.inr Finset.univ}
  have hpreL_σ : σ.preimage Sum.inl Sum.inl_injective.injOn = {0} := by
    ext v; simp [σ]
  have hpreR_σ : σ.preimage Sum.inr Sum.inr_injective.injOn = {Finset.univ} := by
    ext τ; simp [σ]
  have hσ_mem : σ ∈ Δ' := by
    change σ ∈ biasedDerivedSubdivision Γ Δ
    rw [mem_biasedDerivedSubdivision_iff, hpreL_σ, hpreR_σ]
    refine ⟨⟨Sum.inl 0, by simp [σ]⟩, ?_, ?_, ?_, ?_⟩
    · intro _; exact mem_simplex.mpr ⟨by decide, by decide⟩
    · intro τ hτ
      rw [mem_singleton.mp hτ]
      refine ⟨mem_simplex.mpr ⟨by decide, subset_univ _⟩, fun hmem ↦ ?_⟩
      have hsub := (mem_simplex.mp hmem).2
      exact absurd hsub (by decide)
    · intro a ha b hb
      rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact Or.inl Subset.rfl
    · intro τ hτ
      rw [mem_singleton.mp hτ]; exact subset_univ _
  have hσ_not : σ ∉ Γ.map Sum.inl := by
    rw [mem_map_inl_iff_preimage_inr_eq_empty hσ_mem, hpreR_σ]
    exact singleton_ne_empty _
  refine ⟨isStronglyInduced_biasedDerived_edge_triangle, hσ_mem, hσ_not, SetLike.ext fun ρ ↦ ?_⟩
  rw [mem_inf, mem_closedStar, mem_simplex]
  constructor
  · rintro ⟨hρΓ, _, _⟩
    obtain ⟨ω, hωΓ, rfl⟩ := mem_map_iff.mp hρΓ
    obtain ⟨hωne, hωsub⟩ := mem_simplex.mp hωΓ
    exact ⟨hωne.image _, Finset.image_subset_image hωsub⟩
  · rintro ⟨hρne, hρsub⟩
    obtain ⟨ω, hωsub, rfl⟩ := Finset.subset_image_iff.mp hρsub
    have hωne : ω.Nonempty := Finset.Nonempty.of_image hρne
    have hωΓ : ω ∈ Γ := mem_simplex.mpr ⟨hωne, hωsub⟩
    have hωmap : ω.image Sum.inl ∈ Γ.map (Sum.inl : Fin 3 → Fin 3 ⊕ Finset (Fin 3)) :=
      mem_map_iff.mpr ⟨ω, hωΓ, rfl⟩
    refine ⟨hωmap, map_inl_le_biasedDerivedSubdivision Γ Δ hωmap, ?_⟩
    have hpreL : (ω.image Sum.inl ∪ σ).preimage Sum.inl Sum.inl_injective.injOn = ω ∪ {0} := by
      ext v
      simp only [mem_preimage, mem_union, mem_image, Sum.inl.injEq, exists_eq_right]
      have : Sum.inl v ∈ σ ↔ v ∈ ({0} : Finset (Fin 3)) := by
        rw [← hpreL_σ, mem_preimage]
      rw [this]
    have hpreR : (ω.image Sum.inl ∪ σ).preimage Sum.inr Sum.inr_injective.injOn =
        {Finset.univ} := by
      ext τ; simp [σ]
    change ω.image Sum.inl ∪ σ ∈ biasedDerivedSubdivision Γ Δ
    rw [mem_biasedDerivedSubdivision_iff, hpreL, hpreR]
    refine ⟨hρne.mono subset_union_left, ?_, ?_, ?_, ?_⟩
    · intro _
      exact mem_simplex.mpr ⟨hωne.mono subset_union_left,
        union_subset hωsub (by decide)⟩
    · intro τ hτ
      rw [mem_singleton.mp hτ]
      refine ⟨mem_simplex.mpr ⟨by decide, subset_univ _⟩, fun hmem ↦ ?_⟩
      exact absurd (mem_simplex.mp hmem).2 (by decide)
    · intro a ha b hb
      rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact Or.inl Subset.rfl
    · intro τ hτ
      rw [mem_singleton.mp hτ]; exact subset_univ _

end FigureWitnesses

end Papers.arxiv_2404_12265
