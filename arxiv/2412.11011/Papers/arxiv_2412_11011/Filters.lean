module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Santos Monteiro, "Algebraic
   Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces",
   arXiv:2412.11011 (v1), https://arxiv.org/abs/2412.11011v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11011.Defs

/-!
# Filters, Filter Bases, Ultrafilters, and Continuity via Filters

Set-theoretic filters, filter bases, upward closures, ultrafilter characterizations, the finite
intersection property, pushforward and pullback filter bases, and topological compactness and
continuity via filters for Section 1.1 of `arXiv:2412.11011v1` (Rodrigo Santos Monteiro).

## Main declarations

- `Papers.arxiv_2412_11011.Filter.isFilterSets_nhds_sets`, `isFilterBasisSets_isOpen_nhds`,
  `upwardClosure_isOpen_nhds`, `isFilterSets_upwardClosure_iff`,
  `isProperFilterSets_upwardClosure_iff`, `upwardClosure_eq_sInter_isFilterSets`: filter examples
  and basis generation criteria.
- `Papers.arxiv_2412_11011.Filter.isUltrafilterSets_tfae`, `isUltrafilterSets_sets_tfae`,
  `HasFiniteIntersectionProperty.exists_ultrafilter`, `map_sets_eq_upwardClosure_image`,
  `comap_neBot_of_preimage_nonempty`, `comap_sets_eq_upwardClosure_preimage`: ultrafilters, FIP,
  and pushforward/pullback bases.
- `Papers.arxiv_2412_11011.Topology.compactSpace_iff_forall_ultrafilter_le_nhds`,
  `continuous_iff_forall_filter_neBot_le_nhds`: topological compactness and continuity via filters.

## Source correspondence

- Preprint: Rodrigo Santos Monteiro, `arXiv:2412.11011v1` (`TCC-Arxiv.tex`, Section 1.1):
  `\label{filters}`, `\label{filter}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11011

open _root_.Filter _root_.Set _root_.Topology

/-! ### Section 1.1: Filters, Bases, Ultrafilters, and Continuity via Filters -/

namespace Filter

section ExamplesAndBases

variable {X : Type*}

/-- Every Mathlib filter `F : Filter X` forms a set-theoretic filter on `X`. -/
theorem isFilterSets_sets (F : Filter X) : IsFilterSets F.sets :=
  isFilterSets_iff.mpr ⟨⟨univ, Filter.univ_mem⟩, fun _ _ hA hB ↦ Filter.inter_mem hA hB,
    fun _ _ hA hAC ↦ Filter.mem_of_superset hA hAC⟩
/-- In a topological space `X`, `(𝓝 x).sets` is a set-theoretic filter on `X`. -/
theorem isFilterSets_nhds_sets [TopologicalSpace X] (x : X) : IsFilterSets (𝓝 x).sets :=
  isFilterSets_sets (𝓝 x)
/-- In a topological space `X`, `(𝓝 x).sets` is a proper set-theoretic filter on `X`. -/
theorem isProperFilterSets_nhds_sets [TopologicalSpace X] (x : X) :
    IsProperFilterSets (𝓝 x).sets := isProperFilterSets_sets_of_neBot (𝓝 x)
/-- For any sequence `s : ℕ → X`, `(seqTailFilter s).sets` is a set-theoretic filter on `X`. -/
theorem isFilterSets_seqTailFilter_sets (s : ℕ → X) : IsFilterSets (seqTailFilter s).sets :=
  isFilterSets_sets (seqTailFilter s)
/-- For any sequence `s : ℕ → X`, `(seqTailFilter s).sets` is a proper set-theoretic filter. -/
theorem isProperFilterSets_seqTailFilter_sets (s : ℕ → X) :
    IsProperFilterSets (seqTailFilter s).sets := isProperFilterSets_sets_of_neBot (seqTailFilter s)
/-- `(seqTailFilter s).sets` equals the upward closure of all sequence tails `s '' Set.Ici n₀`. -/
theorem seqTailFilter_sets_eq_upwardClosure_tails (s : ℕ → X) :
    (seqTailFilter s).sets = upwardClosure (Set.range fun n₀ : ℕ ↦ s '' Set.Ici n₀) := by
  ext A; rw [Filter.mem_sets, mem_seqTailFilter_iff, mem_upwardClosure_iff]
  refine ⟨fun ⟨n₀, hn₀⟩ ↦ ⟨s '' Set.Ici n₀, ⟨n₀, rfl⟩, ?_⟩,
    fun ⟨_, ⟨n₀, rfl⟩, hsub⟩ ↦ ⟨n₀, fun n hn ↦ hsub ⟨n, hn, rfl⟩⟩⟩
  rintro _ ⟨n, hn, rfl⟩; exact hn₀ n hn
/-- If `ℬ` is a filter basis of a set-theoretic filter `Φ`, then `Φ = upwardClosure ℬ`. -/
theorem IsFilterBasisSets.eq_upwardClosure {ℬ Φ : Set (Set X)}
    (hΦ : IsFilterSets Φ) (hℬ : IsFilterBasisSets ℬ Φ) : Φ = upwardClosure ℬ := by
  obtain ⟨hsub, hbasis⟩ := isFilterBasisSets_iff.mp hℬ
  obtain ⟨_, _, hup⟩ := isFilterSets_iff.mp hΦ
  ext A; rw [mem_upwardClosure_iff]
  exact ⟨fun hA ↦ hbasis hA, fun ⟨B, hB, hBA⟩ ↦ hup (hsub hB) hBA⟩
/-- Every family `ℬ : Set (Set X)` is a filter basis of `upwardClosure ℬ`. -/
theorem isFilterBasisSets_upwardClosure (ℬ : Set (Set X)) :
    IsFilterBasisSets ℬ (upwardClosure ℬ) :=
  isFilterBasisSets_iff.mpr ⟨subset_upwardClosure ℬ, fun _ hB ↦ mem_upwardClosure_iff.mp hB⟩
/-- Open neighborhoods `{U : Set X | IsOpen U ∧ x ∈ U}` form a filter basis of `(𝓝 x).sets`. -/
theorem isFilterBasisSets_isOpen_nhds [TopologicalSpace X] (x : X) :
    IsFilterBasisSets {U : Set X | IsOpen U ∧ x ∈ U} (𝓝 x).sets := by
  rw [isFilterBasisSets_iff]
  refine ⟨fun U hU ↦ hU.1.mem_nhds hU.2, fun V hV ↦ ?_⟩
  obtain ⟨U, hUV, hUopen, hxU⟩ := mem_nhds_iff.mp hV; exact ⟨U, ⟨hUopen, hxU⟩, hUV⟩
/-- In a topological space `X`, `upwardClosure {U : Set X | IsOpen U ∧ x ∈ U} = (𝓝 x).sets`. -/
@[simp] theorem upwardClosure_isOpen_nhds [TopologicalSpace X] (x : X) :
    upwardClosure {U : Set X | IsOpen U ∧ x ∈ U} = (𝓝 x).sets :=
  ((isFilterBasisSets_isOpen_nhds x).eq_upwardClosure (isFilterSets_nhds_sets x)).symm
/-- For nonempty `ℬ : Set (Set X)`, `upwardClosure ℬ` is a set-theoretic filter iff every pair of
members of `ℬ` admits a common subset in `ℬ`. -/
theorem isFilterSets_upwardClosure_iff {ℬ : Set (Set X)} (hℬ : ℬ.Nonempty) :
    IsFilterSets (upwardClosure ℬ) ↔ ∀ ⦃B C : Set X⦄, B ∈ ℬ → C ∈ ℬ → ∃ D ∈ ℬ, D ⊆ B ∩ C := by
  rw [isFilterSets_iff]
  refine ⟨fun ⟨_, hinter, _⟩ B C hB hC ↦ mem_upwardClosure_iff.mp
    (hinter (subset_upwardClosure ℬ hB) (subset_upwardClosure ℬ hC)), fun hdir ↦ ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨B, hB⟩ := hℬ; exact ⟨B, subset_upwardClosure ℬ hB⟩
  · intro F₁ F₂ hF₁ hF₂
    obtain ⟨A, hA, hAF₁⟩ := mem_upwardClosure_iff.mp hF₁
    obtain ⟨B, hB, hBF₂⟩ := mem_upwardClosure_iff.mp hF₂
    obtain ⟨D, hD, hDAB⟩ := hdir hA hB
    exact mem_upwardClosure_iff.mpr ⟨D, hD, hDAB.trans (Set.inter_subset_inter hAF₁ hBF₂)⟩
  · intro A C hA hAC
    obtain ⟨B, hB, hBA⟩ := mem_upwardClosure_iff.mp hA
    exact mem_upwardClosure_iff.mpr ⟨B, hB, hBA.trans hAC⟩
/-- For nonempty `ℬ : Set (Set X)`, `upwardClosure ℬ` is a proper set-theoretic filter iff every
member of `ℬ` is nonempty and `ℬ` is downward directed under inclusion. -/
theorem isProperFilterSets_upwardClosure_iff {ℬ : Set (Set X)} (hℬ : ℬ.Nonempty) :
    IsProperFilterSets (upwardClosure ℬ) ↔
      (∀ B ∈ ℬ, B.Nonempty) ∧ ∀ ⦃B C : Set X⦄, B ∈ ℬ → C ∈ ℬ → ∃ D ∈ ℬ, D ⊆ B ∩ C := by
  rw [isProperFilterSets_iff_isFilterSets, isFilterSets_upwardClosure_iff hℬ, mem_upwardClosure_iff]
  refine ⟨fun ⟨hdir, hemp⟩ ↦ ⟨fun B hB ↦ ?_, hdir⟩,
    fun ⟨hne, hdir⟩ ↦ ⟨hdir, fun ⟨B, hB, hBemp⟩ ↦ (hne B hB).ne_empty
      (Set.subset_empty_iff.mp hBemp)⟩⟩
  rw [Set.nonempty_iff_ne_empty]; rintro rfl; exact hemp ⟨∅, hB, Subset.rfl⟩
/-- When nonempty `ℬ : Set (Set X)` is downward directed under inclusion, `upwardClosure ℬ` equals
the intersection of all set-theoretic filters containing `ℬ`. -/
theorem upwardClosure_eq_sInter_isFilterSets {ℬ : Set (Set X)} (hℬ : ℬ.Nonempty)
    (hdir : ∀ ⦃B C : Set X⦄, B ∈ ℬ → C ∈ ℬ → ∃ D ∈ ℬ, D ⊆ B ∩ C) :
    upwardClosure ℬ = ⋂₀ {Φ : Set (Set X) | IsFilterSets Φ ∧ ℬ ⊆ Φ} := by
  refine Subset.antisymm (fun A hA ↦ ?_)
    (Set.sInter_subset_of_mem ⟨(isFilterSets_upwardClosure_iff hℬ).mpr hdir,
      subset_upwardClosure ℬ⟩)
  obtain ⟨B, hB, hBA⟩ := mem_upwardClosure_iff.mp hA
  exact Set.mem_sInter.mpr fun Φ ⟨hΦ, hℬΦ⟩ ↦ (isFilterSets_iff.mp hΦ).2.2 (hℬΦ hB) hBA

end ExamplesAndBases

section UltrafiltersAndFIP
variable {X Y : Type*}

/-- `IsUltrafilterSets F.sets` holds iff `F` is the underlying filter of an `Ultrafilter X`. -/
theorem isUltrafilterSets_sets_iff_exists_ultrafilter (F : Filter X) :
    IsUltrafilterSets F.sets ↔ ∃ u : Ultrafilter X, (u : Filter X) = F :=
  ⟨fun hF ↦ ⟨ultrafilterSetsEquiv X ⟨F.sets, hF⟩,
    Filter.ext fun A ↦ mem_ultrafilterSetsEquiv_iff ⟨F.sets, hF⟩ A⟩,
    fun ⟨u, hu⟩ ↦ hu ▸ isUltrafilterSets_sets u⟩
/-- Three-way characterization of ultrafilters among proper set-theoretic filters `Φ` on `X`:
maximality, complement dichotomy (`A ∈ Φ ∨ Aᶜ ∈ Φ`), and prime union splitting. -/
theorem isUltrafilterSets_tfae {Φ : Set (Set X)} (hΦ : IsProperFilterSets Φ) :
    List.TFAE [IsUltrafilterSets Φ, ∀ A : Set X, A ∈ Φ ∨ Aᶜ ∈ Φ,
      ∀ A B : Set X, A ∪ B ∈ Φ → A ∈ Φ ∨ B ∈ Φ] := by
  tfae_have 1 → 2 := fun h ↦ (isUltrafilterSets_iff_compl_mem_or_mem.mp h).2
  tfae_have 2 → 3 := by
    intro h A B hAB; by_contra hnot; push Not at hnot; obtain ⟨hA, hB⟩ := hnot
    obtain ⟨_, hemp, _, hinter⟩ := isProperFilterSets_iff.mp hΦ
    have hcompl : (A ∪ B)ᶜ ∈ Φ := by
      rw [Set.compl_union]; exact hinter ((h A).resolve_left hA) ((h B).resolve_left hB)
    exact hemp (by rw [← Set.inter_compl_self (A ∪ B)]; exact hinter hAB hcompl)
  tfae_have 3 → 2 := fun h A ↦ h A Aᶜ (by rw [Set.union_compl_self]; exact hΦ.univ_mem)
  tfae_have 2 → 1 := fun h ↦ isUltrafilterSets_iff_compl_mem_or_mem.mpr ⟨hΦ, h⟩
  tfae_finish
/-- `IsUltrafilterSets Φ` holds iff `Φ` is a proper filter and splits binary unions. -/
theorem isUltrafilterSets_iff_union_mem {Φ : Set (Set X)} :
    IsUltrafilterSets Φ ↔ IsProperFilterSets Φ ∧ ∀ A B : Set X, A ∪ B ∈ Φ → A ∈ Φ ∨ B ∈ Φ :=
  ⟨fun h ↦ ⟨h.1, ((isUltrafilterSets_tfae h.1).out 1 3).mp h⟩,
    fun ⟨hΦ, hunion⟩ ↦ ((isUltrafilterSets_tfae hΦ).out 1 3).mpr hunion⟩
/-- Three-way characterization of ultrafilters for a proper Mathlib filter `F : Filter X`. -/
theorem isUltrafilterSets_sets_tfae (F : Filter X) [F.NeBot] :
    List.TFAE [IsUltrafilterSets F.sets, ∀ A : Set X, A ∈ F ∨ Aᶜ ∈ F,
      ∀ A B : Set X, A ∪ B ∈ F → A ∈ F ∨ B ∈ F] :=
  isUltrafilterSets_tfae (isProperFilterSets_sets_of_neBot F)
/-- A proper filter `F` satisfies `IsUltrafilterSets F.sets` iff `∀ A, A ∈ F ∨ Aᶜ ∈ F`. -/
theorem isUltrafilterSets_sets_iff_mem_or_compl_mem (F : Filter X) [F.NeBot] :
    IsUltrafilterSets F.sets ↔ ∀ A : Set X, A ∈ F ∨ Aᶜ ∈ F :=
  (isUltrafilterSets_sets_tfae F).out 1 2
/-- A proper filter `F` satisfies `IsUltrafilterSets F.sets` iff `F` splits unions. -/
theorem isUltrafilterSets_sets_iff_union_mem (F : Filter X) [F.NeBot] :
    IsUltrafilterSets F.sets ↔ ∀ A B : Set X, A ∪ B ∈ F → A ∈ F ∨ B ∈ F :=
  (isUltrafilterSets_sets_tfae F).out 1 3
/-- For a proper filter `F`, complement dichotomy is equivalent to union splitting. -/
theorem mem_or_compl_mem_iff_union_mem (F : Filter X) [F.NeBot] :
    (∀ A : Set X, A ∈ F ∨ Aᶜ ∈ F) ↔ ∀ A B : Set X, A ∪ B ∈ F → A ∈ F ∨ B ∈ F :=
  (isUltrafilterSets_sets_tfae F).out 2 3
/-- For any `x : X`, the principal filter `(pure x).sets` is a set-theoretic ultrafilter. -/
theorem isUltrafilterSets_pure_sets (x : X) : IsUltrafilterSets (pure x : Filter X).sets := by
  rw [Filter.pure_sets]; exact isUltrafilterSets_principal_point x
/-- The tail filter of the constant sequence at `x : X` equals `pure x`. -/
@[simp] theorem seqTailFilter_const (x : X) : seqTailFilter (fun _ : ℕ ↦ x) = pure x := by
  rw [seqTailFilter_def, Filter.map_const]
/-- The set family of the constant-sequence tail filter at `x` is `{A : Set X | x ∈ A}`. -/
theorem seqTailFilter_const_sets (x : X) :
    (seqTailFilter (fun _ : ℕ ↦ x)).sets = {A : Set X | x ∈ A} := by
  rw [seqTailFilter_const, Filter.pure_sets]
/-- Ultrafilter lemma: every family `𝒜 : Set (Set X)` with the finite intersection property is
contained in some `u : Ultrafilter X`. -/
theorem HasFiniteIntersectionProperty.exists_ultrafilter {𝒜 : Set (Set X)}
    (h𝒜 : HasFiniteIntersectionProperty 𝒜) : ∃ u : Ultrafilter X, 𝒜 ⊆ (u : Filter X).sets := by
  refine Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty 𝒜 fun F hF ↦ ?_
  rw [Set.sInter_eq_biInter]; exact hasFiniteIntersectionProperty_iff.mp h𝒜 F hF
/-- Ultrafilter lemma (set-theoretic form): every family `𝒜 : Set (Set X)` with the finite
intersection property is contained in a set-theoretic ultrafilter `Ψ`. -/
theorem HasFiniteIntersectionProperty.exists_isUltrafilterSets {𝒜 : Set (Set X)}
    (h𝒜 : HasFiniteIntersectionProperty 𝒜) : ∃ Ψ : Set (Set X), IsUltrafilterSets Ψ ∧ 𝒜 ⊆ Ψ :=
  let ⟨u, hu⟩ := h𝒜.exists_ultrafilter; ⟨(u : Filter X).sets, isUltrafilterSets_sets u, hu⟩
/-- `(Filter.map f F).sets` equals `upwardClosure` of the elementwise images `f '' A` (`A ∈ F`). -/
theorem map_sets_eq_upwardClosure_image (f : X → Y) (F : Filter X) :
    (Filter.map f F).sets = upwardClosure ((fun A : Set X ↦ f '' A) '' F.sets) := by
  ext B; rw [Filter.mem_sets, Filter.mem_map, mem_upwardClosure_iff]
  exact ⟨fun hB ↦ ⟨f '' (f ⁻¹' B), ⟨f ⁻¹' B, hB, rfl⟩, Set.image_preimage_subset f B⟩,
    fun ⟨_, ⟨A, hA, rfl⟩, hAB⟩ ↦ Filter.mem_of_superset hA (Set.image_subset_iff.mp hAB)⟩
/-- If `f ⁻¹' G` is nonempty for every `G ∈ 𝒢`, then `Filter.comap f 𝒢` is proper (`NeBot`). -/
theorem comap_neBot_of_preimage_nonempty {f : X → Y} {𝒢 : Filter Y}
    (h : ∀ G ∈ 𝒢, (f ⁻¹' G).Nonempty) : (Filter.comap f 𝒢).NeBot := Filter.comap_neBot h
/-- `(Filter.comap f 𝒢).sets` equals `upwardClosure` of the preimages `f ⁻¹' G` (`G ∈ 𝒢`). -/
theorem comap_sets_eq_upwardClosure_preimage (f : X → Y) (𝒢 : Filter Y) :
    (Filter.comap f 𝒢).sets = upwardClosure ((fun G : Set Y ↦ f ⁻¹' G) '' 𝒢.sets) := by
  ext A; rw [Filter.mem_sets, Filter.mem_comap, mem_upwardClosure_iff]
  exact ⟨fun ⟨G, hG, hGA⟩ ↦ ⟨f ⁻¹' G, ⟨G, hG, rfl⟩, hGA⟩,
    fun ⟨_, ⟨G, hG, rfl⟩, hGA⟩ ↦ ⟨G, hG, hGA⟩⟩

end UltrafiltersAndFIP
end Filter

namespace Topology

section FilterTopologyCharacterizations

variable {X : Type*} [TopologicalSpace X]

/-- `X` is compact iff every `u : Ultrafilter X` converges (`(u : Filter X) ≤ 𝓝 x`). -/
theorem compactSpace_iff_forall_ultrafilter_le_nhds :
    CompactSpace X ↔ ∀ u : Ultrafilter X, ∃ x : X, (u : Filter X) ≤ 𝓝 x :=
  (compactSpace_net_ultrafilter_tfae X).out 1 4
/-- `X` is compact iff every set-theoretic ultrafilter `Ψ` contains `(𝓝 x).sets` for some `x`. -/
theorem compactSpace_iff_forall_isUltrafilterSets_nhds_subset :
    CompactSpace X ↔ ∀ Ψ : Set (Set X), IsUltrafilterSets Ψ → ∃ x : X, (𝓝 x).sets ⊆ Ψ := by
  rw [compactSpace_iff_forall_isUltrafilterSets_tendsto X]
  refine forall₂_congr fun Ψ _ ↦ exists_congr fun x ↦ ?_
  rw [isFilterSetsTendsto_iff]; rfl
/-- A map `f : X → Y` between topological spaces is continuous iff for every proper filter
`F : Filter X` converging to `x : X` (`F ≤ 𝓝 x`), `Filter.map f F ≤ 𝓝 (f x)`. -/
theorem continuous_iff_forall_filter_neBot_le_nhds {Y : Type*} [TopologicalSpace Y] {f : X → Y} :
    Continuous f ↔ ∀ (F : Filter X) [F.NeBot] (x : X), F ≤ 𝓝 x → Filter.map f F ≤ 𝓝 (f x) :=
  ⟨fun hf _ _ x hFx ↦ (Filter.map_mono hFx).trans (hf.tendsto x),
    fun h ↦ continuous_iff_continuousAt.mpr fun x ↦ h (𝓝 x) x le_rfl⟩

end FilterTopologyCharacterizations
end Topology

end Papers.arxiv_2412_11011
