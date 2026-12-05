module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery Isaev, "A Constructive Approach to
   Complete Spaces", arXiv:2412.20835 (v1), https://arxiv.org/abs/2412.20835. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Equivalence
public import PaperLib.Order.Frame.Point
public import Papers.arxiv_2412_20835.RealOperations
public import Papers.arxiv_2412_20835.StronglyRegular

/-!
# Strong Completion of Strongly Regular Cover Spaces and Duality with Sober Spaces

This module formalizes strongly complete cover spaces, weakly dense cover embeddings, extension of
strongly Cauchy maps and cover maps along weakly dense embeddings, the strong completion $C(X)$ of
strongly regular cover spaces and reflectiveness of strongly complete cover spaces in strongly
regular cover spaces, open and completely prime open filters, sober topological spaces and their
equivalence with strongly complete cover spaces under strongly Cauchy maps, and strong completeness
of cover spaces with strongly proper strongly regular bases (including metric spaces and `ℝ`) under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.20835».IsStronglyCompleteCover`,
  `Papers.«arxiv-2412.20835».weaklyCauchyFilterLim`,
  `Papers.«arxiv-2412.20835».coverNhdsFilter_weaklyCauchyFilterLim_sets`: strongly complete cover
  spaces, unique limits of weakly Cauchy filters, and neighborhood filter characterization.
- `Papers.«arxiv-2412.20835».IsWeaklyDenseCoverEmbedding`,
  `Papers.«arxiv-2412.20835».isWeaklyCauchyFilter_liftCauchyFilter`,
  `Papers.«arxiv-2412.20835».isStronglyCompleteCover_iff_of_isWeaklyDenseCoverEmbedding`,
  `Papers.«arxiv-2412.20835».weaklyDenseLift`, `Papers.«arxiv-2412.20835».weaklyDenseLiftCoverMap`:
  weakly dense cover embeddings, weakly Cauchy filter lifting, and map extension.
- `Papers.«arxiv-2412.20835».StrongCoverCompletion`,
  `Papers.«arxiv-2412.20835».strongCompletionUnit`,
  `Papers.«arxiv-2412.20835».strongCompletionCoverEquiv`,
  `Papers.«arxiv-2412.20835».StrongComplCovCat`,
  `Papers.«arxiv-2412.20835».strongCompletionFunctor`,
  `Papers.«arxiv-2412.20835».strongCompletionAdjunction`: strong completion $C(X)$ and
  reflectiveness of strongly complete cover spaces in `StrongRegCovCat`.
- `Papers.«arxiv-2412.20835».IsOpenFilter`, `Papers.«arxiv-2412.20835».IsCompletelyPrimeOpenFilter`,
  `Papers.«arxiv-2412.20835».IsSoberByOpenFilters`,
  `Papers.«arxiv-2412.20835».isSoberByOpenFilters_coverTop`,
  `Papers.«arxiv-2412.20835».isStronglyCompleteCover_topCover_of_isSoberByOpenFilters`,
  `Papers.«arxiv-2412.20835».isStronglyCauchyMap_iff_continuous`,
  `Papers.«arxiv-2412.20835».strongComplCauchyCovEquivStrongRegSoberTop`: open-filter sobriety and
  categorical equivalence between strongly complete cover spaces and strongly regular sober spaces.
- `Papers.«arxiv-2412.20835».isCauchyFilter_of_isStronglyProper_base`,
  `Papers.«arxiv-2412.20835».isStronglyCompleteCover_of_precoverBase`,
  `Papers.«arxiv-2412.20835».MetricCover.isCompleteCover_iff_isStronglyCompleteCover`: strongly
  proper strongly regular base completeness criteria and metric / real strong completeness.

## Source correspondence

Corresponds to the second half of Section 6 (`\label{sec:strongly-regular}`, lines 1271–1430) and
Section 8 strongly proper / strongly regular base completeness (lines 1926–1959) of
`cover-spaces.tex` in `arXiv:2412.20835v1`.
-/

@[expose] public section

namespace Papers.arxiv_2412_20835

open CategoryTheory Filter Set Topology

universe u v w

/-! ### Strongly complete cover spaces and limit-point characterization -/

/-- A cover space `X` is strongly complete if it is strongly regular, separated, and every weakly
Cauchy filter on `X` is Cauchy-equivalent to `coverNhdsFilter x` for some `x : X`. -/
class IsStronglyCompleteCover (X : Type u) [CoverSpace X] : Prop
    extends IsStronglyRegularCover X, IsSeparatedCover X where
  /-- Every weakly Cauchy filter on `X` is Cauchy-equivalent to `coverNhdsFilter x` for some `x`. -/
  exists_cauchyFilterEquiv_coverNhdsFilter_of_isWeaklyCauchyFilter :
    ∀ ⦃F : Filter X⦄, IsWeaklyCauchyFilter F → ∃ x : X, CauchyFilterEquiv F (coverNhdsFilter x)

instance (priority := 100) instIsCompleteCoverOfIsStronglyCompleteCover
    {X : Type u} [CoverSpace X] [IsStronglyCompleteCover X] : IsCompleteCover X where
  exists_cauchyFilterEquiv_coverNhdsFilter {_} hF :=
    IsStronglyCompleteCover.exists_cauchyFilterEquiv_coverNhdsFilter_of_isWeaklyCauchyFilter
      hF.isWeaklyCauchyFilter

instance (X : Type u) : IsStronglyCompleteCover (DiscreteCover X) where
  exists_cauchyFilterEquiv_coverNhdsFilter_of_isWeaklyCauchyFilter {_} hF := by
    have hcov : IsCauchyCover
        (Set.range fun x : DiscreteCover X ↦ ({x} : Set (DiscreteCover X))) :=
      DiscreteCover.isCauchyCover_iff.mpr (isSetCover_iff.mpr fun x ↦ ⟨{x}, mem_range_self x, rfl⟩)
    obtain ⟨_, ⟨x, rfl⟩, hxF⟩ := hF.exists_mem_of_isCauchyCover hcov
    exact ⟨x, cauchyFilterEquiv_of_sets_subset_right (isCauchyFilter_coverNhdsFilter x) fun _ hU ↦
      mem_of_superset hxF (singleton_subset_iff.mpr (DiscreteCover.isCoverNhds_iff.mp hU))⟩

section StronglyCompleteCover
variable {X : Type u} [CoverSpace X]

/-- Unfolding characterization of `IsStronglyCompleteCover`. -/
theorem isStronglyCompleteCover_iff : IsStronglyCompleteCover X ↔
    IsStronglyRegularCover X ∧ IsSeparatedCover X ∧
      ∀ F : Filter X, IsWeaklyCauchyFilter F → ∃ x : X, CauchyFilterEquiv F (coverNhdsFilter x) :=
  ⟨fun h ↦ ⟨h.toIsStronglyRegularCover, h.toIsSeparatedCover, fun _ hF ↦
      h.exists_cauchyFilterEquiv_coverNhdsFilter_of_isWeaklyCauchyFilter hF⟩,
    fun ⟨hreg, hsep, hex⟩ ↦ @IsStronglyCompleteCover.mk X _ hreg hsep fun {_} hF ↦ hex _ hF⟩
/-- Classical equivalence between `IsStronglyCompleteCover X` and `IsCompleteCover X`. -/
theorem isStronglyCompleteCover_iff_isCompleteCover [IsStronglyRegularCover X] :
    IsStronglyCompleteCover X ↔ IsCompleteCover X :=
  ⟨fun _ ↦ inferInstance, fun h ↦
    @IsStronglyCompleteCover.mk X _ ‹_› h.toIsSeparatedCover fun {_} hF ↦
      h.exists_cauchyFilterEquiv_coverNhdsFilter (isWeaklyCauchyFilter_iff_isCauchyFilter.mp hF)⟩

variable [IsStronglyCompleteCover X]

/-- Unique point `x : X` with `(coverNhdsFilter x).sets ⊆ F.sets` for a weakly Cauchy filter `F`. -/
theorem existsUnique_coverNhdsFilter_sets_subset_of_isWeaklyCauchyFilter {F : Filter X}
    (hF : IsWeaklyCauchyFilter F) : ∃! x : X, (coverNhdsFilter x).sets ⊆ F.sets := by
  obtain ⟨x, hx⟩ :=
    IsStronglyCompleteCover.exists_cauchyFilterEquiv_coverNhdsFilter_of_isWeaklyCauchyFilter hF
  refine ⟨x, coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv.mpr hx, fun y hy ↦ ?_⟩
  exact PointsEquiv.eq <| pointsEquiv_iff_cauchyFilterEquiv_coverNhdsFilter.mpr <|
    (coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv.mp hy).symm.trans_of_isWeaklyProperFilter
      hF.isWeaklyProperFilter hx
/-- Every weakly Cauchy filter `F` in `X` is Cauchy-equivalent to a unique `coverNhdsFilter x`. -/
theorem existsUnique_cauchyFilterEquiv_coverNhdsFilter_of_isWeaklyCauchyFilter {F : Filter X}
    (hF : IsWeaklyCauchyFilter F) : ∃! x : X, CauchyFilterEquiv F (coverNhdsFilter x) := by
  simp_rw [← coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv]
  exact existsUnique_coverNhdsFilter_sets_subset_of_isWeaklyCauchyFilter hF
/-- Limit point $F^\vee$ of a weakly Cauchy filter `F` in a strongly complete cover space `X`. -/
noncomputable def weaklyCauchyFilterLim {F : Filter X} (hF : IsWeaklyCauchyFilter F) : X :=
  (existsUnique_coverNhdsFilter_sets_subset_of_isWeaklyCauchyFilter hF).choose
/-- Definitional formula for `weaklyCauchyFilterLim`. -/
theorem weaklyCauchyFilterLim_def {F : Filter X} (hF : IsWeaklyCauchyFilter F) :
    weaklyCauchyFilterLim hF =
      (existsUnique_coverNhdsFilter_sets_subset_of_isWeaklyCauchyFilter hF).choose := rfl
/-- The neighborhood filter of `weaklyCauchyFilterLim hF` has sets contained in `F`. -/
theorem coverNhdsFilter_weaklyCauchyFilterLim_sets_subset {F : Filter X}
    (hF : IsWeaklyCauchyFilter F) : (coverNhdsFilter (weaklyCauchyFilterLim hF)).sets ⊆ F.sets :=
  (existsUnique_coverNhdsFilter_sets_subset_of_isWeaklyCauchyFilter hF).choose_spec.1
/-- Every weakly Cauchy filter `F` is Cauchy-equivalent to the neighborhood filter of its limit. -/
theorem cauchyFilterEquiv_weaklyCauchyFilterLim {F : Filter X} (hF : IsWeaklyCauchyFilter F) :
    CauchyFilterEquiv F (coverNhdsFilter (weaklyCauchyFilterLim hF)) :=
  coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv.mp
    (coverNhdsFilter_weaklyCauchyFilterLim_sets_subset hF)
/-- Uniqueness of `weaklyCauchyFilterLim` via `CauchyFilterEquiv`. -/
theorem eq_weaklyCauchyFilterLim_of_cauchyFilterEquiv {F : Filter X} (hF : IsWeaklyCauchyFilter F)
    {x : X} (hx : CauchyFilterEquiv F (coverNhdsFilter x)) : x = weaklyCauchyFilterLim hF :=
  (existsUnique_coverNhdsFilter_sets_subset_of_isWeaklyCauchyFilter hF).choose_spec.2 x
    (coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv.mpr hx)
/-- Combined existence and uniqueness specification for `weaklyCauchyFilterLim`. -/
theorem weaklyCauchyFilterLim_spec {F : Filter X} (hF : IsWeaklyCauchyFilter F) :
    CauchyFilterEquiv F (coverNhdsFilter (weaklyCauchyFilterLim hF)) ∧
      ∀ x : X, CauchyFilterEquiv F (coverNhdsFilter x) → x = weaklyCauchyFilterLim hF :=
  ⟨cauchyFilterEquiv_weaklyCauchyFilterLim hF,
    fun _ ↦ eq_weaklyCauchyFilterLim_of_cauchyFilterEquiv hF⟩
/-- The limit of a point neighborhood filter `coverNhdsFilter x` is `x` itself. -/
@[simp] theorem weaklyCauchyFilterLim_coverNhdsFilter (x : X) :
    weaklyCauchyFilterLim (isWeaklyCauchyFilter_coverNhdsFilter x) = x :=
  ((existsUnique_coverNhdsFilter_sets_subset_of_isWeaklyCauchyFilter
    (isWeaklyCauchyFilter_coverNhdsFilter x)).choose_spec.2 x Subset.rfl).symm
/-- On any Cauchy filter `F`, `weaklyCauchyFilterLim` agrees with `cauchyFilterLim`. -/
theorem weaklyCauchyFilterLim_eq_cauchyFilterLim {F : Filter X} (hF : IsCauchyFilter F) :
    weaklyCauchyFilterLim hF.isWeaklyCauchyFilter = cauchyFilterLim hF :=
  ((existsUnique_coverNhdsFilter_sets_subset_of_isWeaklyCauchyFilter
    hF.isWeaklyCauchyFilter).choose_spec.2 _ (coverNhdsFilter_cauchyFilterLim_sets_subset hF)).symm
/-- Constructive characterization of `(coverNhdsFilter (weaklyCauchyFilterLim hF)).sets`. -/
theorem coverNhdsFilter_weaklyCauchyFilterLim_sets {F : Filter X} (hF : IsWeaklyCauchyFilter F) :
    (coverNhdsFilter (weaklyCauchyFilterLim hF)).sets =
      {U : Set X | ∃ V ∈ F, CoverStronglyRatherBelow V U} := by
  ext U; refine ⟨fun hU ↦ ?_, fun ⟨V, hVF, hVU⟩ ↦ ?_⟩
  · obtain ⟨V, hVnhds, hVU⟩ := hU.exists_coverStronglyRatherBelow
    exact ⟨V, coverNhdsFilter_weaklyCauchyFilterLim_sets_subset hF hVnhds, hVU⟩
  · exact (cauchyFilterEquiv_weaklyCauchyFilterLim hF).mem_of_coverStronglyRatherBelow
      hF.isWeaklyProperFilter hVU hVF
/-- Characterization of cover neighborhoods of `weaklyCauchyFilterLim hF`. -/
@[simp, grind =] theorem isCoverNhds_weaklyCauchyFilterLim_iff {F : Filter X}
    (hF : IsWeaklyCauchyFilter F) {U : Set X} :
    IsCoverNhds (weaklyCauchyFilterLim hF) U ↔ ∃ V ∈ F, CoverStronglyRatherBelow V U :=
  (mem_coverNhdsFilter_iff (x := weaklyCauchyFilterLim hF) (U := U)).symm.trans
    (Set.ext_iff.mp (coverNhdsFilter_weaklyCauchyFilterLim_sets hF) U)

end StronglyCompleteCover

instance {ι : Type u} {X : ι → Type v} [∀ i, CoverSpace (X i)]
    [∀ i, IsStronglyCompleteCover (X i)] : IsStronglyCompleteCover (∀ i, X i) where
  exists_cauchyFilterEquiv_coverNhdsFilter_of_isWeaklyCauchyFilter {F} hF := by
    refine ⟨fun i ↦ weaklyCauchyFilterLim ((isCoverMap_eval i).isStronglyCauchyMap hF), ?_⟩
    rw [cauchyFilterEquiv_iff_satisfiesCauchyCondition_sup,
      satisfiesCauchyCondition_iff_inter_nonempty]; intro C hC
    have hC' : C ∈ precoverClosure (piSubbase X) := by
      rwa [← cauchyCovers_pi_eq_precoverClosure, mem_cauchyCovers_iff]
    refine precoverClosure_filter_nonempty (fun E hE ↦ ?_) C hC'
    rcases mem_iUnion.mp hE with ⟨i, D, hD, rfl⟩
    obtain ⟨U, hUD, hUF, hUx⟩ :=
      cauchyFilterEquiv_weaklyCauchyFilterLim ((isCoverMap_eval i).isStronglyCauchyMap hF) hD
    exact ⟨(fun y : ∀ j, X j ↦ y i) ⁻¹' U, ⟨mem_map.mp hUF, mem_coverNhdsFilter_iff.mpr
      ((isCoverMap_eval i).isCoverNhds_preimage (mem_coverNhdsFilter_iff.mp hUx))⟩,
      mem_image_of_mem _ hUD⟩

instance {X : Type u} {Y : Type v} [CoverSpace X] [CoverSpace Y]
    [IsStronglyCompleteCover X] [IsStronglyCompleteCover Y] :
    IsStronglyCompleteCover (X × Y) where
  exists_cauchyFilterEquiv_coverNhdsFilter_of_isWeaklyCauchyFilter {F} hF := by
    refine ⟨(weaklyCauchyFilterLim (isCoverMap_fst.isStronglyCauchyMap hF),
      weaklyCauchyFilterLim (isCoverMap_snd.isStronglyCauchyMap hF)), ?_⟩
    rw [cauchyFilterEquiv_iff_satisfiesCauchyCondition_sup,
      satisfiesCauchyCondition_iff_inter_nonempty]; intro C hC
    have hC' : C ∈ precoverClosure (prodSubbase X Y) := by
      rwa [← cauchyCovers_prod_eq_precoverClosure, mem_cauchyCovers_iff]
    refine precoverClosure_filter_nonempty (fun E hE ↦ ?_) C hC'
    rcases hE with ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩
    · obtain ⟨U, hUD, hUF, hUp⟩ :=
        cauchyFilterEquiv_weaklyCauchyFilterLim (isCoverMap_fst.isStronglyCauchyMap hF) hD
      exact ⟨Prod.fst ⁻¹' U, ⟨mem_map.mp hUF, mem_coverNhdsFilter_iff.mpr
        (isCoverMap_fst.isCoverNhds_preimage (mem_coverNhdsFilter_iff.mp hUp))⟩,
        mem_image_of_mem _ hUD⟩
    · obtain ⟨V, hVD, hVF, hVp⟩ :=
        cauchyFilterEquiv_weaklyCauchyFilterLim (isCoverMap_snd.isStronglyCauchyMap hF) hD
      exact ⟨Prod.snd ⁻¹' V, ⟨mem_map.mp hVF, mem_coverNhdsFilter_iff.mpr
        (isCoverMap_snd.isCoverNhds_preimage (mem_coverNhdsFilter_iff.mp hVp))⟩,
        mem_image_of_mem _ hVD⟩

/-! ### Weakly dense cover embeddings, filter lifting, and map extension -/

/-- A function `f : X → Y` between precover spaces is a weakly dense cover embedding if it is a
cover embedding and its range is cover-weakly-dense in `Y`. -/
def IsWeaklyDenseCoverEmbedding {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    (f : X → Y) : Prop := IsCoverEmbedding f ∧ IsCoverWeaklyDenseRange f

section WeaklyDenseEmbedding
variable {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]

/-- Definitional equality for `IsWeaklyDenseCoverEmbedding`. -/
theorem isWeaklyDenseCoverEmbedding_def (f : X → Y) :
    IsWeaklyDenseCoverEmbedding f = (IsCoverEmbedding f ∧ IsCoverWeaklyDenseRange f) := rfl
/-- Unfolding equivalence for `IsWeaklyDenseCoverEmbedding`. -/
@[grind =] theorem isWeaklyDenseCoverEmbedding_iff {f : X → Y} :
    IsWeaklyDenseCoverEmbedding f ↔ IsCoverEmbedding f ∧ IsCoverWeaklyDenseRange f := Iff.rfl
/-- Every weakly dense cover embedding is a cover embedding. -/
theorem IsWeaklyDenseCoverEmbedding.isCoverEmbedding {f : X → Y}
    (hf : IsWeaklyDenseCoverEmbedding f) : IsCoverEmbedding f := hf.1
/-- Every weakly dense cover embedding is a cover map. -/
theorem IsWeaklyDenseCoverEmbedding.isCoverMap {f : X → Y}
    (hf : IsWeaklyDenseCoverEmbedding f) : IsCoverMap f := hf.1.isCoverMap
/-- Every weakly dense cover embedding is a strongly Cauchy map. -/
theorem IsWeaklyDenseCoverEmbedding.isStronglyCauchyMap {f : X → Y}
    (hf : IsWeaklyDenseCoverEmbedding f) : IsStronglyCauchyMap f :=
  hf.isCoverMap.isStronglyCauchyMap
/-- Every weakly dense cover embedding has cover-weakly-dense range. -/
theorem IsWeaklyDenseCoverEmbedding.isCoverWeaklyDenseRange {f : X → Y}
    (hf : IsWeaklyDenseCoverEmbedding f) : IsCoverWeaklyDenseRange f := hf.2

end WeaklyDenseEmbedding

/-- Every dense cover embedding into a cover space is constructively weakly dense. -/
theorem IsDenseCoverEmbedding.isWeaklyDenseCoverEmbedding {X : Type u} {Y : Type v}
    [PrecoverSpace X] [CoverSpace Y] {f : X → Y} (hf : IsDenseCoverEmbedding f) :
    IsWeaklyDenseCoverEmbedding f :=
  ⟨hf.isCoverEmbedding, isCoverWeaklyDenseRange_iff.mpr hf.isCoverDense_range.isCoverWeaklyDense⟩
/-- Classical equivalence between `IsWeaklyDenseCoverEmbedding` and `IsDenseCoverEmbedding`. -/
theorem isWeaklyDenseCoverEmbedding_iff_isDenseCoverEmbedding {X : Type u} {Y : Type v}
    [PrecoverSpace X] [CoverSpace Y] {f : X → Y} :
    IsWeaklyDenseCoverEmbedding f ↔ IsDenseCoverEmbedding f := by
  rw [isWeaklyDenseCoverEmbedding_iff, isDenseCoverEmbedding_iff, isCoverWeaklyDenseRange_iff,
    isCoverWeaklyDense_def, @isWeaklyDense_iff_dense Y (CoverSpace.toTopologicalSpace Y),
    isCoverDense_iff_dense]

/-- Constructively, lifting a weakly proper filter along a map with cover-weakly-dense range into a
cover space yields a weakly proper filter. -/
theorem isWeaklyProperFilter_liftCauchyFilter {X : Type u} {Y : Type v} [CoverSpace Y]
    {f : X → Y} (hf : IsCoverWeaklyDenseRange f) {F : Filter Y} (hF : IsWeaklyProperFilter F) :
    IsWeaklyProperFilter (liftCauchyFilter f F) := by
  rw [isWeaklyProperFilter_iff] at hF ⊢; rintro ⟨V, V', hVU, hV'V, hV'F⟩
  have hint_open : IsCoverOpen (coverInterior V) := isOpen_toTopologicalSpace_iff.mp
    (coverInterior_def V ▸ @isOpen_interior Y (CoverSpace.toTopologicalSpace Y) V)
  have hint_disj : coverInterior V ∩ Set.range f = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_; rintro _ ⟨hyint, _, rfl⟩
    exact hVU (mem_coverInterior_iff.mp hyint).mem
  have hint_empty : coverInterior V = ∅ :=
    (isCoverWeaklyDense_iff.mp (isCoverWeaklyDenseRange_iff.mp hf)) _ hint_open hint_disj
  exact hF (eq_empty_of_subset hV'V.subset_coverInterior hint_empty ▸ hV'F)

/-- Constructively, lifting any weakly Cauchy filter `F` on a cover space `Y` along a weakly dense
cover embedding `f : X → Y` yields a weakly Cauchy filter on `X`. -/
theorem isWeaklyCauchyFilter_liftCauchyFilter {X : Type u} {Y : Type v}
    [PrecoverSpace X] [CoverSpace Y] {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f)
    {F : Filter Y} (hF : IsWeaklyCauchyFilter F) :
    IsWeaklyCauchyFilter (liftCauchyFilter f F) := by
  rw [isWeaklyCauchyFilter_iff]
  refine ⟨isWeaklyProperFilter_liftCauchyFilter hf.isCoverWeaklyDenseRange hF.isWeaklyProperFilter,
    fun C hC ↦ ?_⟩
  obtain ⟨V', ⟨V, ⟨U, hUC, hVU⟩, hV'V⟩, hV'F⟩ :=
    hF.exists_mem_of_isCauchyCover (hf.isCoverEmbedding.isCauchyCover_induced hC).ratherBelow
  exact ⟨U, hUC, mem_liftCauchyFilter_iff.mpr ⟨V, V', hVU, hV'V, hV'F⟩⟩

/-- Constructively, pushing `liftCauchyFilter f F` forward along `f` for any weakly Cauchy filter
`F` on a cover space `Y` yields a filter Cauchy-equivalent to `F`. -/
theorem cauchyFilterEquiv_map_liftCauchyFilter_of_isWeaklyCauchyFilter {X : Type u} {Y : Type v}
    [CoverSpace Y] (f : X → Y) {F : Filter Y} (hF : IsWeaklyCauchyFilter F) :
    CauchyFilterEquiv (Filter.map f (liftCauchyFilter f F)) F := by
  rw [cauchyFilterEquiv_iff]; intro C hC
  obtain ⟨V', ⟨V, hVC, hV'V⟩, hV'F⟩ := hF.exists_mem_of_isCauchyCover hC.ratherBelow
  exact ⟨V, hVC, mem_map.mpr (mem_liftCauchyFilter_iff.mpr ⟨V, V', Subset.rfl, hV'V, hV'F⟩),
    mem_of_superset hV'F hV'V.subset⟩

section WeaklyDenseLift
variable {X : Type u} {Y : Type v} {Z : Type w} [CoverSpace X] [CoverSpace Y]

/-- Constructive completeness criterion along a weakly dense cover embedding `f : X → Y` from a
strongly regular cover space `X` into a separated strongly regular cover space `Y`. -/
theorem isStronglyCompleteCover_iff_of_isWeaklyDenseCoverEmbedding
    [IsStronglyRegularCover X] [IsStronglyRegularCover Y] [IsSeparatedCover Y]
    {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f) :
    IsStronglyCompleteCover Y ↔
      ∀ F : Filter X, IsStronglyRegularWeaklyCauchyFilter F →
        ∃ y : Y, CauchyFilterEquiv (Filter.map f F) (coverNhdsFilter y) := by
  rw [isStronglyCompleteCover_iff]
  refine ⟨fun ⟨_, _, hex⟩ F hF ↦ hex _ (hf.isStronglyCauchyMap hF.isWeaklyCauchyFilter),
    fun h ↦ ⟨‹_›, ‹_›, fun F hF ↦ ?_⟩⟩
  have hG : IsWeaklyCauchyFilter (liftCauchyFilter f F) :=
    isWeaklyCauchyFilter_liftCauchyFilter hf hF
  have hG' : IsStronglyRegularWeaklyCauchyFilter
      (strongRegularizeWeaklyCauchyFilter (liftCauchyFilter f F)) :=
    isStronglyRegularWeaklyCauchyFilter_strongRegularizeWeaklyCauchyFilter hG
  obtain ⟨y, hy⟩ := h _ hG'
  have hmap := hf.isStronglyCauchyMap.cauchyFilterEquiv hG'.isWeaklyCauchyFilter
    (cauchyFilterEquiv_strongRegularizeWeaklyCauchyFilter hG)
  exact ⟨y, (cauchyFilterEquiv_map_liftCauchyFilter_of_isWeaklyCauchyFilter f hF).symm
    |>.trans_of_isWeaklyProperFilter (hG.isWeaklyProperFilter.map f)
    (hmap.symm.trans_of_isWeaklyProperFilter (hG'.isWeaklyProperFilter.map f) hy)⟩

/-- Classical variant of `isStronglyCompleteCover_iff_of_isWeaklyDenseCoverEmbedding` quantified
over `IsRegularCauchyFilter`. -/
theorem isStronglyCompleteCover_iff_forall_isRegularCauchyFilter_of_isWeaklyDenseCoverEmbedding
    [IsStronglyRegularCover X] [IsStronglyRegularCover Y] [IsSeparatedCover Y]
    {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f) :
    IsStronglyCompleteCover Y ↔
      ∀ F : Filter X, IsRegularCauchyFilter F →
        ∃ y : Y, CauchyFilterEquiv (Filter.map f F) (coverNhdsFilter y) := by
  rw [isStronglyCompleteCover_iff_of_isWeaklyDenseCoverEmbedding hf]
  exact forall_congr' fun _ ↦
    imp_congr_left isStronglyRegularWeaklyCauchyFilter_iff_isRegularCauchyFilter

variable [CoverSpace Z] [IsStronglyCompleteCover Z]

/-- Canonical extension $\widetilde{g} : Y \to Z$ of a strongly Cauchy map `g : X → Z` into a
strongly complete cover space `Z` along a weakly dense cover embedding `f : X → Y`. -/
noncomputable def weaklyDenseLift {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f)
    {g : X → Z} (hg : IsStronglyCauchyMap g) (y : Y) : Z :=
  weaklyCauchyFilterLim
    (hg (isWeaklyCauchyFilter_liftCauchyFilter hf (isWeaklyCauchyFilter_coverNhdsFilter y)))
/-- Unapplied definitional formula for `weaklyDenseLift`. -/
theorem weaklyDenseLift_def {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f)
    {g : X → Z} (hg : IsStronglyCauchyMap g) : weaklyDenseLift hf hg = fun y : Y ↦
      weaklyCauchyFilterLim (hg (isWeaklyCauchyFilter_liftCauchyFilter hf
        (isWeaklyCauchyFilter_coverNhdsFilter y))) := rfl
/-- Pointwise evaluation formula for `weaklyDenseLift`. -/
theorem weaklyDenseLift_apply {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f)
    {g : X → Z} (hg : IsStronglyCauchyMap g) (y : Y) : weaklyDenseLift hf hg y =
      weaklyCauchyFilterLim (hg (isWeaklyCauchyFilter_liftCauchyFilter hf
        (isWeaklyCauchyFilter_coverNhdsFilter y))) := rfl
/-- Pointwise membership transfer for `weaklyDenseLift`. -/
theorem weaklyDenseLift_apply_of_mem {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f)
    {g : X → Z} (hg : IsStronglyCauchyMap g) {V V' : Set Y} {U' U : Set Z}
    (hfg : f ⁻¹' V ⊆ g ⁻¹' U') (hV'V : CoverRatherBelow V' V)
    (hU'U : CoverStronglyRatherBelow U' U) {y : Y} (hy : y ∈ V') : weaklyDenseLift hf hg y ∈ U := by
  have hyV : IsCoverNhds y V := hV'V.mono_left (singleton_subset_iff.mpr hy)
  obtain ⟨V'', hyV'', hV''V⟩ := hyV.exists_coverRatherBelow
  exact ((isCoverNhds_weaklyCauchyFilterLim_iff _).mpr ⟨U', mem_map.mpr
    (mem_liftCauchyFilter_iff.mpr ⟨V, V'', hfg, hV''V, mem_coverNhdsFilter_iff.mpr hyV''⟩),
    hU'U⟩).mem
/-- The extension `weaklyDenseLift hf hg : Y → Z` is a strongly Cauchy map. -/
theorem isStronglyCauchyMap_weaklyDenseLift {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f)
    {g : X → Z} (hg : IsStronglyCauchyMap g) : IsStronglyCauchyMap (weaklyDenseLift hf hg) := by
  rw [isStronglyCauchyMap_iff]; intro F hF; rw [isWeaklyCauchyFilter_iff]
  refine ⟨hF.isWeaklyProperFilter.map _, fun C hC ↦ ?_⟩
  obtain ⟨U', ⟨U, hUC, hU'U⟩, hU'map⟩ :=
    (hg (isWeaklyCauchyFilter_liftCauchyFilter hf hF)).exists_mem_of_isCauchyCover
      hC.stronglyRatherBelow
  obtain ⟨V, V', hfg, hV'V, hV'F⟩ := mem_liftCauchyFilter_iff.mp (mem_map.mp hU'map)
  exact ⟨U, hUC, mem_map.mpr (mem_of_superset hV'F fun _ hy ↦
    weaklyDenseLift_apply_of_mem hf hg hfg hV'V hU'U hy)⟩
/-- Pointwise agreement of `weaklyDenseLift hf hg` with `g` on `f x`. -/
@[simp] theorem weaklyDenseLift_comp_apply {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f)
    {g : X → Z} (hg : IsStronglyCauchyMap g) (x : X) : weaklyDenseLift hf hg (f x) = g x := by
  refine isSeparatedCover_iff_forall_isCoverNhds_mem.mp inferInstance _ _ fun W hW ↦ ?_
  obtain ⟨W', hW'map, hW'W⟩ := (isCoverNhds_weaklyCauchyFilterLim_iff _).mp hW
  obtain ⟨V, V', hfg, hV'V, hfxV'⟩ := mem_liftCauchyFilter_iff.mp (mem_map.mp hW'map)
  exact hW'W.subset (hfg (hV'V.subset (mem_coverNhdsFilter_iff.mp hfxV').mem))
/-- `weaklyDenseLift hf hg` extends `g` along `f`. -/
theorem weaklyDenseLift_comp {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f)
    {g : X → Z} (hg : IsStronglyCauchyMap g) : weaklyDenseLift hf hg ∘ f = g :=
  funext (weaklyDenseLift_comp_apply hf hg)
/-- Uniqueness of strongly Cauchy extensions along a weakly dense cover embedding. -/
theorem weaklyDenseLift_unique {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f)
    {g : X → Z} (hg : IsStronglyCauchyMap g) {g' : Y → Z} (hg' : IsStronglyCauchyMap g')
    (hg'f : g' ∘ f = g) : g' = weaklyDenseLift hf hg :=
  hg'.isCauchyMap.eq_of_comp_isCoverWeaklyDenseRange hf.isCoverWeaklyDenseRange
    (isStronglyCauchyMap_weaklyDenseLift hf hg).isCauchyMap
    (hg'f.trans (weaklyDenseLift_comp hf hg).symm)
/-- Unique extension of strongly Cauchy maps along a weakly dense cover embedding. -/
theorem existsUnique_stronglyCauchyMap_comp_eq {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f)
    {g : X → Z} (hg : IsStronglyCauchyMap g) : ∃! g' : Y → Z, IsStronglyCauchyMap g' ∧ g' ∘ f = g :=
  ⟨weaklyDenseLift hf hg, ⟨isStronglyCauchyMap_weaklyDenseLift hf hg, weaklyDenseLift_comp hf hg⟩,
    fun _ ⟨hg', hg'f⟩ ↦ weaklyDenseLift_unique hf hg hg' hg'f⟩
/-- `weaklyDenseLift` preserves cover maps into strongly complete cover spaces. -/
theorem IsCoverMap.weaklyDenseLift {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f)
    {g : X → Z} (hg : IsCoverMap g) :
    IsCoverMap (Papers.arxiv_2412_20835.weaklyDenseLift hf hg.isStronglyCauchyMap) := by
  rw [isCoverMap_iff]; intro D hD
  refine (hf.isCoverEmbedding.isCauchyCover_induced
    (hg hD.stronglyRatherBelow)).ratherBelow.ratherBelow.of_refines ?_
  rintro V'' ⟨V', ⟨V, ⟨_, ⟨W', ⟨W, hWD, hW'W⟩, rfl⟩, hfg⟩, hV'V⟩, hV''V'⟩
  exact ⟨Papers.arxiv_2412_20835.weaklyDenseLift hf hg.isStronglyCauchyMap ⁻¹' W,
    mem_image_of_mem _ hWD, fun _ hy ↦
      weaklyDenseLift_apply_of_mem hf hg.isStronglyCauchyMap hfg hV'V hW'W (hV''V'.subset hy)⟩
/-- Unique extension of cover maps along a weakly dense cover embedding. -/
theorem existsUnique_coverMap_comp_eq_of_isWeaklyDenseCoverEmbedding
    {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f) {g : X → Z} (hg : IsCoverMap g) :
    ∃! g' : Y → Z, IsCoverMap g' ∧ g' ∘ f = g :=
  ⟨weaklyDenseLift hf hg.isStronglyCauchyMap,
    ⟨hg.weaklyDenseLift hf, weaklyDenseLift_comp hf hg.isStronglyCauchyMap⟩,
    fun _ ⟨hg', hg'f⟩ ↦
      weaklyDenseLift_unique hf hg.isStronglyCauchyMap hg'.isStronglyCauchyMap hg'f⟩
/-- Bundled `CoverMap` extension along a weakly dense cover embedding. -/
noncomputable def weaklyDenseLiftCoverMap {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f)
    (g : CoverMap X Z) : CoverMap Y Z :=
  ⟨weaklyDenseLift hf g.isCoverMap.isStronglyCauchyMap, g.isCoverMap.weaklyDenseLift hf⟩
/-- Underlying function of `weaklyDenseLiftCoverMap`. -/
theorem coe_weaklyDenseLiftCoverMap {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f)
    (g : CoverMap X Z) :
    ⇑(weaklyDenseLiftCoverMap hf g) = weaklyDenseLift hf g.isCoverMap.isStronglyCauchyMap := rfl
/-- Pointwise agreement of `weaklyDenseLiftCoverMap hf g` with `g` on `f x`. -/
@[simp] theorem weaklyDenseLiftCoverMap_apply_comp {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f)
    (g : CoverMap X Z) (x : X) : weaklyDenseLiftCoverMap hf g (f x) = g x :=
  weaklyDenseLift_comp_apply hf g.isCoverMap.isStronglyCauchyMap x

end WeaklyDenseLift

/-! ### Strong completion $C(X)$ and reflectiveness -/

/-- Strong completion $C(X)$ of a cover space `X`, carried by strongly regular weakly Cauchy
filters on `X`. -/
def StrongCoverCompletion (X : Type u) [CoverSpace X] : Type u :=
  StronglyRegularWeaklyCauchyFilter X
/-- Equivalence between `StronglyRegularWeaklyCauchyFilter X` and `StrongCoverCompletion X`. -/
def StrongCoverCompletion.ofStronglyRegularWeaklyCauchyFilter (X : Type u) [CoverSpace X] :
    StronglyRegularWeaklyCauchyFilter X ≃ StrongCoverCompletion X := Equiv.refl _
/-- Underlying filter of a point in `StrongCoverCompletion X`. -/
def StrongCoverCompletion.toFilter {X : Type u} [CoverSpace X] (F : StrongCoverCompletion X) :
    Filter X := StronglyRegularWeaklyCauchyFilter.toFilter F

instance (X : Type u) [CoverSpace X] : SetLike (StrongCoverCompletion X) (Set X) where
  coe F := F.toFilter.sets
  coe_injective _ _ h := StronglyRegularWeaklyCauchyFilter.ext (Filter.sets_injective h)

section StrongCoverCompletionCarrier
variable {X : Type u} [CoverSpace X]

/-- Extensionality for points of `StrongCoverCompletion X` via subset membership. -/
@[ext] theorem StrongCoverCompletion.ext {F G : StrongCoverCompletion X}
    (h : ∀ U : Set X, U ∈ F ↔ U ∈ G) : F = G := SetLike.ext h
/-- Membership in `F.toFilter` coincides with `SetLike` membership in `StrongCoverCompletion X`. -/
@[simp] theorem StrongCoverCompletion.mem_toFilter_iff {F : StrongCoverCompletion X} {U : Set X} :
    U ∈ F.toFilter ↔ U ∈ F := Iff.rfl
/-- Every point of `StrongCoverCompletion X` is a strongly regular weakly Cauchy filter on `X`. -/
theorem StrongCoverCompletion.isStronglyRegularWeaklyCauchyFilter (F : StrongCoverCompletion X) :
    IsStronglyRegularWeaklyCauchyFilter F.toFilter :=
  StronglyRegularWeaklyCauchyFilter.isStronglyRegularWeaklyCauchyFilter F
/-- Every point of `StrongCoverCompletion X` is a weakly Cauchy filter on `X`. -/
theorem StrongCoverCompletion.isWeaklyCauchyFilter (F : StrongCoverCompletion X) :
    IsWeaklyCauchyFilter F.toFilter := StronglyRegularWeaklyCauchyFilter.isWeaklyCauchyFilter F
/-- Every point of `StrongCoverCompletion X` is a weakly proper filter on `X`. -/
theorem StrongCoverCompletion.isWeaklyProperFilter (F : StrongCoverCompletion X) :
    IsWeaklyProperFilter F.toFilter := F.isStronglyRegularWeaklyCauchyFilter.isWeaklyProperFilter
/-- For `U : Set X`, `strongCompletionBasicOpen U` ($\widetilde{U}$) is `{F | U ∈ F}`. -/
def strongCompletionBasicOpen (U : Set X) : Set (StrongCoverCompletion X) :=
  {F : StrongCoverCompletion X | U ∈ F}
/-- Definitional equality for `strongCompletionBasicOpen`. -/
theorem strongCompletionBasicOpen_def (U : Set X) :
    strongCompletionBasicOpen U = {F : StrongCoverCompletion X | U ∈ F} := rfl
/-- Membership characterization for `strongCompletionBasicOpen U`. -/
@[simp, grind =] theorem mem_strongCompletionBasicOpen_iff
    {F : StrongCoverCompletion X} {U : Set X} : F ∈ strongCompletionBasicOpen U ↔ U ∈ F := Iff.rfl
/-- `strongCompletionBasicOpen` is monotone under subset inclusion. -/
theorem strongCompletionBasicOpen_mono {U V : Set X} (hUV : U ⊆ V) :
    strongCompletionBasicOpen U ⊆ strongCompletionBasicOpen V :=
  fun F hF ↦ F.toFilter.sets_of_superset hF hUV
/-- `strongCompletionBasicOpen` preserves binary intersections. -/
@[simp] theorem strongCompletionBasicOpen_inter (U V : Set X) :
    strongCompletionBasicOpen (U ∩ V) =
      strongCompletionBasicOpen U ∩ strongCompletionBasicOpen V :=
  Set.ext fun F ↦ ⟨fun h ↦ ⟨strongCompletionBasicOpen_mono inter_subset_left h,
      strongCompletionBasicOpen_mono inter_subset_right h⟩,
    fun ⟨hU, hV⟩ ↦ F.toFilter.inter_sets hU hV⟩
/-- Constructively, `strongCompletionBasicOpen (Vᶜ) ⊆ (strongCompletionBasicOpen V)ᶜ`. -/
theorem strongCompletionBasicOpen_compl_subset_compl (V : Set X) :
    strongCompletionBasicOpen (Vᶜ) ⊆ (strongCompletionBasicOpen V)ᶜ :=
  fun F hFc hFV ↦ F.isWeaklyProperFilter.notMem_compl hFV hFc

end StrongCoverCompletionCarrier

instance (X : Type u) [CoverSpace X] : PrecoverSpace (StrongCoverCompletion X) where
  cauchyCovers :=
    {C | ∃ C' : Set (Set X), IsCauchyCover C' ∧ Refines (strongCompletionBasicOpen '' C') C}
  isSetCover_of_mem := by
    rintro C ⟨C', hC', href⟩; refine isSetCover_iff.mpr fun F ↦ ?_
    obtain ⟨U', hU'C', hU'F⟩ := F.isWeaklyCauchyFilter.exists_mem_of_isCauchyCover hC'
    obtain ⟨V, hVC, hsub⟩ := href (mem_image_of_mem _ hU'C'); exact ⟨V, hVC, hsub hU'F⟩
  univ_singleton_mem := ⟨{Set.univ}, isCauchyCover_singleton_univ X, refines_singleton_univ _⟩
  mem_of_refines := by rintro C D ⟨C', hC', href⟩ hCD; exact ⟨C', hC', href.trans hCD⟩
  inter_mem := by
    rintro C D ⟨C', hC', hrefC⟩ hD
    let D' : Set X → Set (Set X) := fun U' ↦
      {V' : Set X | ∃ U ∈ C, ∃ V ∈ D U,
        strongCompletionBasicOpen U' ⊆ U ∧ strongCompletionBasicOpen V' ⊆ V}
    have hD' : ∀ U' ∈ C', IsCauchyCover (D' U') := fun U' hU'C' ↦ by
      obtain ⟨U₀, hU₀C, hU'U₀⟩ := hrefC (mem_image_of_mem _ hU'C')
      obtain ⟨D₀, hD₀, hrefD₀⟩ := hD U₀ hU₀C
      refine hD₀.mono fun V' hV'D₀ ↦ ?_
      obtain ⟨V₀, hV₀D, hV'V₀⟩ := hrefD₀ (mem_image_of_mem _ hV'D₀)
      exact ⟨U₀, hU₀C, V₀, hV₀D, hU'U₀, hV'V₀⟩
    refine ⟨_, hC'.inter_dep hD', ?_⟩
    rintro _ ⟨W', ⟨U', _, V', ⟨U, hUC, V, hVD, hU', hV'⟩, rfl⟩, rfl⟩
    exact ⟨U ∩ V, ⟨U, hUC, V, hVD, rfl⟩,
      (strongCompletionBasicOpen_inter U' V').symm ▸ inter_subset_inter hU' hV'⟩

section StrongCoverCompletionPrecover
variable {X : Type u} [CoverSpace X]

/-- Unfolding characterization of `IsCauchyCover` on `StrongCoverCompletion X`. -/
theorem isCauchyCover_strongCoverCompletion_iff {C : Set (Set (StrongCoverCompletion X))} :
    IsCauchyCover C ↔
      ∃ C' : Set (Set X), IsCauchyCover C' ∧ Refines (strongCompletionBasicOpen '' C') C := Iff.rfl
/-- For every Cauchy cover `C'` of `X`, `strongCompletionBasicOpen '' C'` is Cauchy on `C(X)`. -/
theorem IsCauchyCover.image_strongCompletionBasicOpen {C' : Set (Set X)} (hC' : IsCauchyCover C') :
    IsCauchyCover (strongCompletionBasicOpen '' C') := ⟨C', hC', Refines.refl _⟩
/-- Constructively, `strongCompletionBasicOpen` preserves `CoverStronglyRatherBelow`. -/
theorem CoverStronglyRatherBelow.strongCompletionBasicOpen {V U : Set X}
    (hVU : CoverStronglyRatherBelow V U) :
    CoverStronglyRatherBelow (Papers.arxiv_2412_20835.strongCompletionBasicOpen V)
      (Papers.arxiv_2412_20835.strongCompletionBasicOpen U) := by
  rw [coverStronglyRatherBelow_iff] at hVU ⊢
  refine hVU.image_strongCompletionBasicOpen.of_refines ?_
  rintro _ ⟨W, rfl | hWU, rfl⟩
  · exact ⟨(Papers.arxiv_2412_20835.strongCompletionBasicOpen V)ᶜ, Or.inl rfl,
      strongCompletionBasicOpen_compl_subset_compl V⟩
  · rw [mem_singleton_iff.mp hWU]
    exact ⟨Papers.arxiv_2412_20835.strongCompletionBasicOpen U, Or.inr rfl, Subset.rfl⟩
/-- Constructively, `StrongCoverCompletion X` is a strongly regular precover space when `X` is. -/
theorem isStronglyRegularPrecover_strongCoverCompletion [IsStronglyRegularCover X] :
    IsStronglyRegularPrecover (StrongCoverCompletion X) := by
  rw [isStronglyRegularPrecover_iff]; rintro C ⟨C', hC', hrefC⟩
  refine ⟨_, hC'.stronglyRatherBelow, ?_⟩
  rintro _ ⟨V', ⟨U', hU'C', hV'U'⟩, rfl⟩
  obtain ⟨U, hUC, hsub⟩ := hrefC (mem_image_of_mem _ hU'C')
  exact ⟨strongCompletionBasicOpen V',
    ⟨U, hUC, hV'U'.strongCompletionBasicOpen.mono_right hsub⟩, Subset.rfl⟩

end StrongCoverCompletionPrecover

instance (X : Type u) [CoverSpace X] [IsStronglyRegularCover X] :
    CoverSpace (StrongCoverCompletion X) :=
  isStronglyRegularPrecover_strongCoverCompletion.toCoverSpace
instance (X : Type u) [CoverSpace X] [IsStronglyRegularCover X] :
    IsStronglyRegularCover (StrongCoverCompletion X) :=
  isStronglyRegularPrecover_strongCoverCompletion.isStronglyRegularCover

/-- Canonical unit map $\eta_X : X \to C(X)$ sending `x` to its neighborhood filter. -/
def strongCompletionUnit {X : Type u} [CoverSpace X] [IsStronglyRegularCover X] (x : X) :
    StrongCoverCompletion X := StronglyRegularWeaklyCauchyFilter.ofPoint x

section StrongCompletionUnit
variable {X : Type u} [CoverSpace X] [IsStronglyRegularCover X]

/-- Definitional equality for `strongCompletionUnit`. -/
theorem strongCompletionUnit_def :
    (strongCompletionUnit : X → StrongCoverCompletion X) =
      StronglyRegularWeaklyCauchyFilter.ofPoint := rfl
/-- Underlying filter of `strongCompletionUnit x`. -/
@[simp] theorem toFilter_strongCompletionUnit (x : X) :
    (strongCompletionUnit x).toFilter = coverNhdsFilter x := rfl
/-- Membership characterization for `strongCompletionUnit x`. -/
@[simp, grind =] theorem mem_strongCompletionUnit_iff {x : X} {U : Set X} :
    U ∈ strongCompletionUnit x ↔ IsCoverNhds x U := Iff.rfl
/-- Preimage of `strongCompletionBasicOpen U` under `strongCompletionUnit` is `coverInterior U`. -/
@[simp] theorem preimage_strongCompletionUnit_strongCompletionBasicOpen (U : Set X) :
    strongCompletionUnit ⁻¹' strongCompletionBasicOpen U = coverInterior U :=
  Set.ext fun _ ↦ mem_coverInterior_iff.symm
/-- `strongCompletionUnit : X → StrongCoverCompletion X` is a cover map. -/
theorem isCoverMap_strongCompletionUnit :
    IsCoverMap (strongCompletionUnit : X → StrongCoverCompletion X) := by
  rintro D ⟨C', hC', href⟩; refine hC'.ratherBelow.of_refines ?_
  rintro V' ⟨U', hU'C', hV'U'⟩; obtain ⟨W, hWD, hUW⟩ := href (mem_image_of_mem _ hU'C')
  exact ⟨strongCompletionUnit ⁻¹' W, mem_image_of_mem _ hWD,
    fun _ hx ↦ hUW (hV'U'.mono_left (singleton_subset_iff.mpr hx))⟩
/-- `strongCompletionUnit : X → StrongCoverCompletion X` is a cover embedding. -/
theorem isCoverEmbedding_strongCompletionUnit :
    IsCoverEmbedding (strongCompletionUnit : X → StrongCoverCompletion X) := by
  refine ⟨isCoverMap_strongCompletionUnit, fun C hC ↦ ⟨C, hC, ?_⟩⟩
  rintro _ ⟨U, hUC, rfl⟩
  exact ⟨strongCompletionBasicOpen U, ⟨U, hUC, fun _ hx ↦ hx.mem⟩, Subset.rfl⟩
/-- Constructively, `strongCompletionUnit ⁻¹' V ∈ F` for every cover neighborhood `V` of `F`. -/
theorem preimage_strongCompletionUnit_mem_of_isCoverNhds {F : StrongCoverCompletion X}
    {V : Set (StrongCoverCompletion X)} (hV : IsCoverNhds F V) :
    strongCompletionUnit ⁻¹' V ∈ F := by
  obtain ⟨C', hC', href⟩ := isCauchyCover_strongCoverCompletion_iff.mp (isCoverNhds_iff.mp hV)
  obtain ⟨V', ⟨U', hU'C', hV'U'⟩, hV'F⟩ :=
    F.isWeaklyCauchyFilter.exists_mem_of_isCauchyCover hC'.ratherBelow
  have hFU' : F ∈ strongCompletionBasicOpen U' := F.toFilter.sets_of_superset hV'F hV'U'.subset
  obtain ⟨W, hWFV, hU'W⟩ := href (mem_image_of_mem _ hU'C')
  have hU'V : strongCompletionBasicOpen U' ⊆ V := Subset.trans hU'W (hWFV (hU'W hFU'))
  exact F.toFilter.sets_of_superset hV'F fun _ hx ↦
    hU'V (hV'U'.mono_left (singleton_subset_iff.mpr hx))
/-- Constructively, `strongCompletionUnit` has cover-weakly-dense range. -/
theorem isCoverWeaklyDenseRange_strongCompletionUnit :
    IsCoverWeaklyDenseRange (strongCompletionUnit : X → StrongCoverCompletion X) := by
  rw [isCoverWeaklyDenseRange_iff, isCoverWeaklyDense_iff]; intro V hVo hVdisj
  refine eq_empty_iff_forall_notMem.mpr fun F hFV ↦ ?_
  have hpre_mem : strongCompletionUnit ⁻¹' V ∈ F.toFilter :=
    preimage_strongCompletionUnit_mem_of_isCoverNhds ((isCoverOpen_def V ▸ hVo) F hFV)
  have hpre_empty : strongCompletionUnit ⁻¹' V = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
    eq_empty_iff_forall_notMem.mp hVdisj (strongCompletionUnit x) ⟨hx, x, rfl⟩
  exact isWeaklyProperFilter_iff.mp F.isWeaklyProperFilter (hpre_empty ▸ hpre_mem)
/-- Constructively, `strongCompletionUnit` is a weakly dense cover embedding. -/
theorem isWeaklyDenseCoverEmbedding_strongCompletionUnit :
    IsWeaklyDenseCoverEmbedding (strongCompletionUnit : X → StrongCoverCompletion X) :=
  ⟨isCoverEmbedding_strongCompletionUnit, isCoverWeaklyDenseRange_strongCompletionUnit⟩

end StrongCompletionUnit

instance (X : Type u) [CoverSpace X] [IsStronglyRegularCover X] :
    IsSeparatedCover (StrongCoverCompletion X) where
  eq_of_pointsEquiv {F G} hFG := by
    have hequiv : CauchyFilterEquiv F.toFilter G.toFilter := fun C' hC' ↦
      let ⟨_, ⟨U', hU'C', rfl⟩, hFU', hGU'⟩ := hFG hC'.image_strongCompletionBasicOpen
      ⟨U', hU'C', hFU', hGU'⟩
    exact StronglyRegularWeaklyCauchyFilter.ext <|
      F.isStronglyRegularWeaklyCauchyFilter.eq_of_cauchyFilterEquiv
        G.isStronglyRegularWeaklyCauchyFilter hequiv

instance (X : Type u) [CoverSpace X] [IsStronglyRegularCover X] :
    IsStronglyCompleteCover (StrongCoverCompletion X) := by
  refine (isStronglyCompleteCover_iff_of_isWeaklyDenseCoverEmbedding
    isWeaklyDenseCoverEmbedding_strongCompletionUnit).mpr fun F hF ↦ ?_
  let y : StrongCoverCompletion X :=
    StrongCoverCompletion.ofStronglyRegularWeaklyCauchyFilter X ⟨F, hF⟩
  exact ⟨y, cauchyFilterEquiv_of_sets_subset_right (isCauchyFilter_coverNhdsFilter y)
    fun _ hV ↦ mem_map.mpr (preimage_strongCompletionUnit_mem_of_isCoverNhds hV)⟩

/-- Two strongly Cauchy maps out of `StrongCoverCompletion X` into a separated strongly regular
cover space `Y` agree iff they agree on `strongCompletionUnit`. -/
theorem eq_of_comp_strongCompletionUnit {X : Type u} {Y : Type v}
    [CoverSpace X] [IsStronglyRegularCover X] [CoverSpace Y] [IsStronglyRegularCover Y]
    [IsSeparatedCover Y] {f g : StrongCoverCompletion X → Y}
    (hf : IsStronglyCauchyMap f) (hg : IsStronglyCauchyMap g)
    (h : ∀ x : X, f (strongCompletionUnit x) = g (strongCompletionUnit x)) : f = g :=
  hf.isCauchyMap.eq_of_comp_isCoverWeaklyDenseRange
    isCoverWeaklyDenseRange_strongCompletionUnit hg.isCauchyMap (funext h)

section StrongCompletionUniqueness
variable {X : Type u} {Y : Type v} [CoverSpace X] [IsStronglyRegularCover X]
  [CoverSpace Y] [IsStronglyCompleteCover Y]

/-- Canonical `CoverEquiv` between `StrongCoverCompletion X` and any strongly complete `Y` with a
weakly dense cover embedding `f : X → Y`. -/
noncomputable def strongCompletionCoverEquiv {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f) :
    CoverEquiv (StrongCoverCompletion X) Y where
  toFun := weaklyDenseLift isWeaklyDenseCoverEmbedding_strongCompletionUnit hf.isStronglyCauchyMap
  invFun := weaklyDenseLift hf isCoverMap_strongCompletionUnit.isStronglyCauchyMap
  left_inv F := congrFun (eq_of_comp_strongCompletionUnit
    ((isStronglyCauchyMap_weaklyDenseLift hf
      isCoverMap_strongCompletionUnit.isStronglyCauchyMap).comp
      (isStronglyCauchyMap_weaklyDenseLift
        isWeaklyDenseCoverEmbedding_strongCompletionUnit hf.isStronglyCauchyMap))
    (isStronglyCauchyMap_id _) fun x ↦ by simp) F
  right_inv y := congrFun (((isStronglyCauchyMap_weaklyDenseLift
      isWeaklyDenseCoverEmbedding_strongCompletionUnit hf.isStronglyCauchyMap).comp
      (isStronglyCauchyMap_weaklyDenseLift hf
        isCoverMap_strongCompletionUnit.isStronglyCauchyMap)).isCauchyMap
      |>.eq_of_comp_isCoverWeaklyDenseRange hf.isCoverWeaklyDenseRange (isCauchyMap_id Y)
        (by ext x; simp)) y
  isCoverMap_toFun := hf.isCoverMap.weaklyDenseLift isWeaklyDenseCoverEmbedding_strongCompletionUnit
  isCoverMap_invFun := isCoverMap_strongCompletionUnit.weaklyDenseLift hf
/-- Action of `strongCompletionCoverEquiv hf` on `strongCompletionUnit x`. -/
@[simp] theorem strongCompletionCoverEquiv_strongCompletionUnit {f : X → Y}
    (hf : IsWeaklyDenseCoverEmbedding f) (x : X) :
    strongCompletionCoverEquiv hf (strongCompletionUnit x) = f x :=
  weaklyDenseLift_comp_apply isWeaklyDenseCoverEmbedding_strongCompletionUnit
    hf.isStronglyCauchyMap x
/-- Uniqueness of `strongCompletionCoverEquiv hf` among `CoverEquiv`s commuting with `f`. -/
theorem strongCompletionCoverEquiv_unique {f : X → Y} (hf : IsWeaklyDenseCoverEmbedding f)
    (e : CoverEquiv (StrongCoverCompletion X) Y)
    (he : ∀ x : X, e (strongCompletionUnit x) = f x) : e = strongCompletionCoverEquiv hf :=
  CoverEquiv.ext <| congrFun <| weaklyDenseLift_unique
    isWeaklyDenseCoverEmbedding_strongCompletionUnit hf.isStronglyCauchyMap
    e.isCoverMap_toFun.isStronglyCauchyMap (funext he)

end StrongCompletionUniqueness

/-- Classical `CoverEquiv` identifying `StrongCoverCompletion X` with `CoverCompletion X`. -/
noncomputable def strongCompletionCoverEquivCoverCompletion (X : Type u) [CoverSpace X] :
    CoverEquiv (StrongCoverCompletion X) (CoverCompletion X) where
  toFun F := CoverCompletion.ofRegularCauchyFilter X ⟨F.toFilter,
    isStronglyRegularWeaklyCauchyFilter_iff_isRegularCauchyFilter.mp
      F.isStronglyRegularWeaklyCauchyFilter⟩
  invFun G := StrongCoverCompletion.ofStronglyRegularWeaklyCauchyFilter X ⟨G.toFilter,
    isStronglyRegularWeaklyCauchyFilter_iff_isRegularCauchyFilter.mpr G.isRegularCauchyFilter⟩
  left_inv _ := StrongCoverCompletion.ext fun _ ↦ Iff.rfl
  right_inv _ := CoverCompletion.ext fun _ ↦ Iff.rfl
  isCoverMap_toFun := by
    rintro D ⟨C', hC', href⟩; refine hC'.image_strongCompletionBasicOpen.of_refines ?_
    rintro _ ⟨U', hU'C', rfl⟩; obtain ⟨W, hWD, hsub⟩ := href (mem_image_of_mem _ hU'C')
    exact ⟨_, mem_image_of_mem _ hWD, fun _ hFU' ↦ hsub hFU'⟩
  isCoverMap_invFun := by
    rintro D ⟨C', hC', href⟩; refine hC'.image_coverCompletionBasicOpen.of_refines ?_
    rintro _ ⟨U', hU'C', rfl⟩; obtain ⟨W, hWD, hsub⟩ := href (mem_image_of_mem _ hU'C')
    exact ⟨_, mem_image_of_mem _ hWD, fun _ hGU' ↦ hsub hGU'⟩
/-- `strongCompletionCoverEquivCoverCompletion X` commutes with completion units. -/
@[simp] theorem strongCompletionCoverEquivCoverCompletion_strongCompletionUnit {X : Type u}
    [CoverSpace X] [IsStronglyRegularCover X] (x : X) :
    strongCompletionCoverEquivCoverCompletion X (strongCompletionUnit x) = completionUnit x :=
  CoverCompletion.ext fun _ ↦ Iff.rfl

section StrongCompletionMap
variable {X : Type u} {Y : Type v} [CoverSpace X] [IsStronglyRegularCover X]
  [CoverSpace Y] [IsStronglyRegularCover Y]

/-- Functorial action $C(f) : C(X) \to C(Y)$ on a strongly Cauchy map `f : X → Y`. -/
noncomputable def strongCompletionMap {f : X → Y} (hf : IsStronglyCauchyMap f) :
    StrongCoverCompletion X → StrongCoverCompletion Y :=
  weaklyDenseLift isWeaklyDenseCoverEmbedding_strongCompletionUnit
    (isCoverMap_strongCompletionUnit.isStronglyCauchyMap.comp hf)
/-- `strongCompletionMap hf` is a strongly Cauchy map whenever `hf : IsStronglyCauchyMap f`. -/
theorem isStronglyCauchyMap_strongCompletionMap {f : X → Y} (hf : IsStronglyCauchyMap f) :
    IsStronglyCauchyMap (strongCompletionMap hf) :=
  isStronglyCauchyMap_weaklyDenseLift isWeaklyDenseCoverEmbedding_strongCompletionUnit
    (isCoverMap_strongCompletionUnit.isStronglyCauchyMap.comp hf)
/-- `strongCompletionMap` preserves cover maps. -/
theorem IsCoverMap.strongCompletionMap {f : X → Y} (hf : IsCoverMap f) :
    IsCoverMap (Papers.arxiv_2412_20835.strongCompletionMap hf.isStronglyCauchyMap) :=
  (isCoverMap_strongCompletionUnit.comp hf).weaklyDenseLift
    isWeaklyDenseCoverEmbedding_strongCompletionUnit
/-- Action of `strongCompletionMap hf` on `strongCompletionUnit x`. -/
@[simp] theorem strongCompletionMap_strongCompletionUnit {f : X → Y}
    (hf : IsStronglyCauchyMap f) (x : X) :
    strongCompletionMap hf (strongCompletionUnit x) = strongCompletionUnit (f x) :=
  weaklyDenseLift_comp_apply isWeaklyDenseCoverEmbedding_strongCompletionUnit
    (isCoverMap_strongCompletionUnit.isStronglyCauchyMap.comp hf) x
/-- `strongCompletionMap` preserves composition of strongly Cauchy maps. -/
theorem strongCompletionMap_comp {Z : Type w} [CoverSpace Z] [IsStronglyRegularCover Z]
    {g : Y → Z} {f : X → Y} (hg : IsStronglyCauchyMap g) (hf : IsStronglyCauchyMap f) :
    strongCompletionMap (hg.comp hf) = strongCompletionMap hg ∘ strongCompletionMap hf :=
  eq_of_comp_strongCompletionUnit (isStronglyCauchyMap_strongCompletionMap (hg.comp hf))
    ((isStronglyCauchyMap_strongCompletionMap hg).comp
      (isStronglyCauchyMap_strongCompletionMap hf)) fun x ↦ by simp

end StrongCompletionMap

/-- `strongCompletionMap` sends the identity map on `X` to `id` on `StrongCoverCompletion X`. -/
@[simp] theorem strongCompletionMap_id (X : Type u) [CoverSpace X] [IsStronglyRegularCover X] :
    strongCompletionMap (isStronglyCauchyMap_id X) = id :=
  eq_of_comp_strongCompletionUnit
    (isStronglyCauchyMap_strongCompletionMap (isStronglyCauchyMap_id X))
    (isStronglyCauchyMap_id _) fun x ↦ by simp

/-- The full subcategory of `CovCat` consisting of strongly complete cover spaces. -/
abbrev StrongComplCovCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun X : CovCat.{u} ↦ IsStronglyCompleteCover X)
instance (X : StrongComplCovCat.{u}) : IsStronglyCompleteCover X.obj := X.property
instance (X : StrongComplCovCat.{u}) : IsStronglyRegularCover X.obj :=
  X.property.toIsStronglyRegularCover
/-- Construct an object of `StrongComplCovCat` from a strongly complete cover space. -/
def StrongComplCovCat.of (X : Type u) [CoverSpace X] [IsStronglyCompleteCover X] :
    StrongComplCovCat.{u} := ⟨CovCat.of X, inferInstance⟩
/-- Full subcategory inclusion functor from `StrongComplCovCat` into `CovCat`. -/
def strongComplToCov : StrongComplCovCat.{u} ⥤ CovCat.{u} := ObjectProperty.ι _
/-- Full subcategory inclusion functor from `StrongComplCovCat` into `StrongRegCovCat`. -/
def strongComplToStrongReg : StrongComplCovCat.{u} ⥤ StrongRegCovCat.{u} where
  obj X := ⟨X.obj, inferInstance⟩; map f := ObjectProperty.homMk f.hom
/-- Fully faithful witness for `strongComplToStrongReg`. -/
def strongComplToStrongRegFullyFaithful : strongComplToStrongReg.{u}.FullyFaithful where
  preimage f := ObjectProperty.homMk f.hom
instance : strongComplToStrongReg.{u}.Full := strongComplToStrongRegFullyFaithful.full
instance : strongComplToStrongReg.{u}.Faithful := strongComplToStrongRegFullyFaithful.faithful

/-- Strong completion functor `StrongRegCovCat ⥤ StrongComplCovCat`. -/
noncomputable def strongCompletionFunctor : StrongRegCovCat.{u} ⥤ StrongComplCovCat.{u} where
  obj X := StrongComplCovCat.of (StrongCoverCompletion X.obj)
  map f := ObjectProperty.homMk (CovCat.ofHom
    ⟨strongCompletionMap f.hom.hom.isCoverMap.isStronglyCauchyMap,
      f.hom.hom.isCoverMap.strongCompletionMap⟩)
  map_id X := by
    apply ObjectProperty.hom_ext; ext F; exact congrFun (strongCompletionMap_id X.obj) F
  map_comp f g := by
    apply ObjectProperty.hom_ext; ext F
    exact congrFun (strongCompletionMap_comp g.hom.hom.isCoverMap.isStronglyCauchyMap
      f.hom.hom.isCoverMap.isStronglyCauchyMap) F

/-- Canonical counit `CoverMap` from `StrongCoverCompletion Y` to `Y`. -/
noncomputable def strongCompletionCounit (Y : Type u)
    [CoverSpace Y] [IsStronglyCompleteCover Y] : CoverMap (StrongCoverCompletion Y) Y :=
  weaklyDenseLiftCoverMap (isWeaklyDenseCoverEmbedding_strongCompletionUnit (X := Y))
    (CoverMap.id Y)
private theorem isStronglyCauchyMap_strongCompletionCounit (Y : Type u)
    [CoverSpace Y] [IsStronglyCompleteCover Y] : IsStronglyCauchyMap (strongCompletionCounit Y) :=
  (strongCompletionCounit Y).isCoverMap.isStronglyCauchyMap
@[simp] private theorem strongCompletionCounit_unit {Y : Type u}
    [CoverSpace Y] [IsStronglyCompleteCover Y] (y : Y) :
    strongCompletionCounit Y (strongCompletionUnit y) = y :=
  weaklyDenseLiftCoverMap_apply_comp
    (isWeaklyDenseCoverEmbedding_strongCompletionUnit (X := Y)) (CoverMap.id Y) y

/-- Unit natural transformation of `strongCompletionAdjunction`. -/
noncomputable def strongCompletionUnitNatTrans :
    𝟭 StrongRegCovCat.{u} ⟶ strongCompletionFunctor.{u} ⋙ strongComplToStrongReg.{u} where
  app _ := ObjectProperty.homMk
    (CovCat.ofHom ⟨strongCompletionUnit, isCoverMap_strongCompletionUnit⟩)
  naturality _ _ f := by
    apply ObjectProperty.hom_ext; ext x
    exact (strongCompletionMap_strongCompletionUnit f.hom.hom.isCoverMap.isStronglyCauchyMap x).symm
/-- Counit natural transformation of `strongCompletionAdjunction`. -/
noncomputable def strongCompletionCounitNatTrans :
    strongComplToStrongReg.{u} ⋙ strongCompletionFunctor.{u} ⟶ 𝟭 StrongComplCovCat.{u} where
  app Y := ObjectProperty.homMk (CovCat.ofHom (strongCompletionCounit Y.obj))
  naturality Y₁ Y₂ g := by
    apply ObjectProperty.hom_ext; apply CovCat.ext; intro F
    have heq : (⇑(strongCompletionCounit Y₂.obj) ∘
        strongCompletionMap g.hom.hom.isCoverMap.isStronglyCauchyMap) =
        (⇑g.hom.hom ∘ ⇑(strongCompletionCounit Y₁.obj)) :=
      eq_of_comp_strongCompletionUnit
        ((isStronglyCauchyMap_strongCompletionCounit Y₂.obj).comp
          (isStronglyCauchyMap_strongCompletionMap g.hom.hom.isCoverMap.isStronglyCauchyMap))
        (g.hom.hom.isCoverMap.isStronglyCauchyMap.comp
          (isStronglyCauchyMap_strongCompletionCounit Y₁.obj)) fun y ↦ by simp
    exact congrFun heq F
/-- Adjunction `strongCompletionFunctor ⊣ strongComplToStrongReg`. -/
noncomputable def strongCompletionAdjunction :
    strongCompletionFunctor.{u} ⊣ strongComplToStrongReg.{u} where
  unit := strongCompletionUnitNatTrans
  counit := strongCompletionCounitNatTrans
  left_triangle_components X := by
    apply ObjectProperty.hom_ext; apply CovCat.ext; intro F
    have heq : (⇑(strongCompletionCounit (StrongCoverCompletion X.obj)) ∘
        strongCompletionMap isCoverMap_strongCompletionUnit.isStronglyCauchyMap) = id :=
      eq_of_comp_strongCompletionUnit
        ((isStronglyCauchyMap_strongCompletionCounit (StrongCoverCompletion X.obj)).comp
          (isStronglyCauchyMap_strongCompletionMap
            isCoverMap_strongCompletionUnit.isStronglyCauchyMap))
        (isStronglyCauchyMap_id (StrongCoverCompletion X.obj)) fun x ↦ by simp
    exact congrFun heq F
  right_triangle_components Y := by
    apply ObjectProperty.hom_ext; apply CovCat.ext; intro y
    exact strongCompletionCounit_unit (Y := (Y.obj : Type u)) y

noncomputable instance : Reflective strongComplToStrongReg.{u} where
  L := strongCompletionFunctor.{u}
  adj := strongCompletionAdjunction.{u}

/-! ### Open filters, sober spaces, and topological bridges -/

section OpenFilters
variable {X : Type u} [TopologicalSpace X]

/-- A filter `F` on `X` is open if every `U ∈ F` contains an open set `V ∈ F`. -/
def IsOpenFilter (F : Filter X) : Prop := ∀ ⦃U : Set X⦄, U ∈ F → ∃ V ∈ F, IsOpen V ∧ V ⊆ U
/-- Definitional equality for `IsOpenFilter`. -/
theorem isOpenFilter_def (F : Filter X) :
    IsOpenFilter F = (∀ ⦃U : Set X⦄, U ∈ F → ∃ V ∈ F, IsOpen V ∧ V ⊆ U) := rfl
/-- Unfolding equivalence for `IsOpenFilter`. -/
@[grind =] theorem isOpenFilter_iff {F : Filter X} :
    IsOpenFilter F ↔ ∀ U : Set X, U ∈ F → ∃ V ∈ F, IsOpen V ∧ V ⊆ U := Iff.rfl
/-- Two open filters are equal iff they contain the same open sets. -/
theorem IsOpenFilter.ext_isOpen {F G : Filter X} (hF : IsOpenFilter F) (hG : IsOpenFilter G)
    (h : ∀ U : Set X, IsOpen U → (U ∈ F ↔ U ∈ G)) : F = G := by
  ext U; refine ⟨fun hUF ↦ ?_, fun hUG ↦ ?_⟩
  · obtain ⟨V, hVF, hVo, hVU⟩ := hF hUF; exact mem_of_superset ((h V hVo).mp hVF) hVU
  · obtain ⟨V, hVG, hVo, hVU⟩ := hG hUG; exact mem_of_superset ((h V hVo).mpr hVG) hVU
/-- Every point neighborhood filter `𝓝 x` is an open filter. -/
theorem isOpenFilter_nhds (x : X) : IsOpenFilter (𝓝 x) := fun _ hU ↦
  let ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU; ⟨V, hVo.mem_nhds hxV, hVo, hVU⟩

/-- An open filter `F` on `X` is completely prime if whenever an arbitrary union `⋃₀ 𝒮` of open
sets belongs to `F`, some member `U ∈ 𝒮` belongs to `F`. -/
def IsCompletelyPrimeOpenFilter (F : Filter X) : Prop :=
  IsOpenFilter F ∧ ∀ ⦃𝒮 : Set (Set X)⦄, (∀ U ∈ 𝒮, IsOpen U) → ⋃₀ 𝒮 ∈ F → ∃ U ∈ 𝒮, U ∈ F
/-- Definitional equality for `IsCompletelyPrimeOpenFilter`. -/
theorem isCompletelyPrimeOpenFilter_def (F : Filter X) :
    IsCompletelyPrimeOpenFilter F = (IsOpenFilter F ∧
      ∀ ⦃𝒮 : Set (Set X)⦄, (∀ U ∈ 𝒮, IsOpen U) → ⋃₀ 𝒮 ∈ F → ∃ U ∈ 𝒮, U ∈ F) := rfl
/-- Unfolding equivalence for `IsCompletelyPrimeOpenFilter`. -/
@[grind =] theorem isCompletelyPrimeOpenFilter_iff {F : Filter X} :
    IsCompletelyPrimeOpenFilter F ↔ IsOpenFilter F ∧
      ∀ 𝒮 : Set (Set X), (∀ U ∈ 𝒮, IsOpen U) → ⋃₀ 𝒮 ∈ F → ∃ U ∈ 𝒮, U ∈ F := Iff.rfl
/-- Every completely prime open filter is an open filter. -/
theorem IsCompletelyPrimeOpenFilter.isOpenFilter {F : Filter X}
    (hF : IsCompletelyPrimeOpenFilter F) : IsOpenFilter F := hF.1
/-- Complete-primality elimination for `⋃₀ 𝒮 ∈ F` on families of open sets. -/
theorem IsCompletelyPrimeOpenFilter.exists_mem_of_sUnion_mem {F : Filter X}
    (hF : IsCompletelyPrimeOpenFilter F) {𝒮 : Set (Set X)} (hSo : ∀ U ∈ 𝒮, IsOpen U)
    (hS : ⋃₀ 𝒮 ∈ F) : ∃ U ∈ 𝒮, U ∈ F := hF.2 hSo hS
/-- Every completely prime open filter is weakly proper (`∅ ∉ F`), obtained from `𝒮 = ∅`. -/
theorem IsCompletelyPrimeOpenFilter.isWeaklyProperFilter {F : Filter X}
    (hF : IsCompletelyPrimeOpenFilter F) : IsWeaklyProperFilter F := by
  rw [isWeaklyProperFilter_iff]; intro hempty
  have hs : ⋃₀ (∅ : Set (Set X)) ∈ F := by rwa [sUnion_empty]
  obtain ⟨_, hmem, _⟩ := hF.exists_mem_of_sUnion_mem (fun _ h ↦ False.elim h) hs; exact hmem
/-- Complete-primality elimination for indexed unions `⋃ i, U i ∈ F` of open sets. -/
theorem IsCompletelyPrimeOpenFilter.exists_mem_of_iUnion_mem {ι : Sort*} {F : Filter X}
    (hF : IsCompletelyPrimeOpenFilter F) {U : ι → Set X} (hUo : ∀ i, IsOpen (U i))
    (hU : (⋃ i, U i) ∈ F) : ∃ i : ι, U i ∈ F := by
  have hs : ⋃₀ (Set.range U) ∈ F := by rwa [sUnion_range]
  obtain ⟨_, ⟨i, rfl⟩, hiF⟩ :=
    hF.exists_mem_of_sUnion_mem (by rintro _ ⟨i, rfl⟩; exact hUo i) hs
  exact ⟨i, hiF⟩
/-- Characterization of `IsCompletelyPrimeOpenFilter` via indexed families of open subsets. -/
theorem isCompletelyPrimeOpenFilter_iff_iUnion {F : Filter X} :
    IsCompletelyPrimeOpenFilter F ↔ IsOpenFilter F ∧
      ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) ∈ F → ∃ i, U i ∈ F := by
  refine ⟨fun hF ↦ ⟨hF.isOpenFilter, fun _ _ hUo hU ↦ hF.exists_mem_of_iUnion_mem hUo hU⟩,
    fun ⟨hopen, hiU⟩ ↦ ⟨hopen, fun 𝒮 hSo hS ↦ ?_⟩⟩
  have hU : (⋃ i : 𝒮, (i : Set X)) ∈ F := by rw [← sUnion_eq_iUnion]; exact hS
  obtain ⟨⟨U, hU𝒮⟩, hUF⟩ := hiU 𝒮 Subtype.val (fun i ↦ hSo i.1 i.2) hU
  exact ⟨U, hU𝒮, hUF⟩
/-- Every point neighborhood filter `𝓝 x` is a completely prime open filter. -/
theorem isCompletelyPrimeOpenFilter_nhds (x : X) : IsCompletelyPrimeOpenFilter (𝓝 x) :=
  ⟨isOpenFilter_nhds x, fun _ hSo hS ↦
    let ⟨U, hU𝒮, hxU⟩ := mem_of_mem_nhds hS; ⟨U, hU𝒮, (hSo U hU𝒮).mem_nhds hxU⟩⟩
/-- Bridge between `IsCompletelyPrimeOpenFilter` and `Order.IsCompletelyPrimeFilter` on
`TopologicalSpace.Opens X`. -/
theorem isCompletelyPrimeOpenFilter_iff_opens {F : Filter X} :
    IsCompletelyPrimeOpenFilter F ↔ IsOpenFilter F ∧
      Order.IsCompletelyPrimeFilter {U : TopologicalSpace.Opens X | (U : Set X) ∈ F} := by
  rw [isCompletelyPrimeOpenFilter_iff, Order.isCompletelyPrimeFilter_iff]
  refine and_congr_right fun _ ↦ ⟨fun hprim ↦ ?_, fun ⟨_, _, _, _, hsSup⟩ 𝒮 hSo hS ↦ ?_⟩
  · refine ⟨univ_mem, isWeaklyProperFilter_iff.mp
      (IsCompletelyPrimeOpenFilter.isWeaklyProperFilter ⟨‹_›, hprim⟩),
      fun _ _ hx hy ↦ inter_mem hx hy, fun _ _ hx hxy ↦ mem_of_superset hx hxy, fun S hSF ↦ ?_⟩
    have hcoe : ((sSup S : TopologicalSpace.Opens X) : Set X) =
        ⋃₀ ((SetLike.coe : TopologicalSpace.Opens X → Set X) '' S) := by
      ext x; simp only [SetLike.mem_coe, TopologicalSpace.Opens.mem_sSup, mem_sUnion, mem_image,
        exists_exists_and_eq_and]
    rw [mem_ofPred_eq, hcoe] at hSF
    obtain ⟨_, ⟨U, hUS, rfl⟩, hUF⟩ := hprim _ (by rintro _ ⟨U, _, rfl⟩; exact U.isOpen) hSF
    exact ⟨U, hUS, hUF⟩
  · let T : Set (TopologicalSpace.Opens X) := {V : TopologicalSpace.Opens X | (V : Set X) ∈ 𝒮}
    have hcoe : ((sSup T : TopologicalSpace.Opens X) : Set X) = ⋃₀ 𝒮 := by
      ext x
      simp only [SetLike.mem_coe, TopologicalSpace.Opens.mem_sSup, mem_sUnion, T, mem_ofPred_eq]
      exact ⟨fun ⟨V, hV𝒮, hxV⟩ ↦ ⟨V, hV𝒮, hxV⟩, fun ⟨U, hU𝒮, hxU⟩ ↦ ⟨⟨U, hSo U hU𝒮⟩, hU𝒮, hxU⟩⟩
    obtain ⟨V, hVT, hVF⟩ := hsSup (show sSup T ∈ {U : TopologicalSpace.Opens X | (U : Set X) ∈ F}
      from by rw [mem_ofPred_eq, hcoe]; exact hS)
    exact ⟨V, hVT, hVF⟩

/-- Open filter on `X` associated to a localic point `ξ : Locale.PT (TopologicalSpace.Opens X)`. -/
def openFilterOfPT (ξ : Locale.PT (TopologicalSpace.Opens X)) : Filter X where
  sets := {U : Set X | ∃ V : TopologicalSpace.Opens X, ξ V ∧ (V : Set X) ⊆ U}
  univ_sets := ⟨⊤, ξ.isCompletelyPrimeFilter_setOf.top_mem, subset_univ _⟩
  sets_of_superset := by rintro _ _ ⟨V, hV, hsub⟩ hUU'; exact ⟨V, hV, hsub.trans hUU'⟩
  inter_sets := by
    rintro _ _ ⟨V₁, h₁, hs₁⟩ ⟨V₂, h₂, hs₂⟩
    exact ⟨V₁ ⊓ V₂, ξ.isCompletelyPrimeFilter_setOf.inf_mem h₁ h₂, inter_subset_inter hs₁ hs₂⟩
/-- Open-set membership characterization for `openFilterOfPT ξ`. -/
@[simp] theorem mem_openFilterOfPT_opens_iff (ξ : Locale.PT (TopologicalSpace.Opens X))
    (U : TopologicalSpace.Opens X) : (U : Set X) ∈ openFilterOfPT ξ ↔ ξ U :=
  ⟨fun ⟨_, hξV, hVU⟩ ↦ ξ.isCompletelyPrimeFilter_setOf.mem_of_le hξV hVU,
    fun hξU ↦ ⟨U, hξU, Subset.rfl⟩⟩
/-- For every localic point `ξ`, `openFilterOfPT ξ` is a completely prime open filter. -/
theorem isCompletelyPrimeOpenFilter_openFilterOfPT (ξ : Locale.PT (TopologicalSpace.Opens X)) :
    IsCompletelyPrimeOpenFilter (openFilterOfPT ξ) := by
  refine isCompletelyPrimeOpenFilter_iff_opens.mpr
    ⟨fun _ ⟨V, hξV, hVU⟩ ↦ ⟨V, (mem_openFilterOfPT_opens_iff ξ V).mpr hξV, V.isOpen, hVU⟩, ?_⟩
  have heq : {U : TopologicalSpace.Opens X | (U : Set X) ∈ openFilterOfPT ξ} =
      {U : TopologicalSpace.Opens X | ξ U} := Set.ext fun U ↦ mem_openFilterOfPT_opens_iff ξ U
  rw [heq]; exact ξ.isCompletelyPrimeFilter_setOf
/-- Localic point of `TopologicalSpace.Opens X` associated to a completely prime open filter. -/
def ptOfCompletelyPrimeOpenFilter {F : Filter X} (hF : IsCompletelyPrimeOpenFilter F) :
    Locale.PT (TopologicalSpace.Opens X) :=
  Locale.PT.ofCompletelyPrimeFilter
    (.ofSet {U : TopologicalSpace.Opens X | (U : Set X) ∈ F}
      (isCompletelyPrimeOpenFilter_iff_opens.mp hF).2)
/-- Evaluation formula for `ptOfCompletelyPrimeOpenFilter`. -/
@[simp] theorem ptOfCompletelyPrimeOpenFilter_apply
    {F : Filter X} (hF : IsCompletelyPrimeOpenFilter F) (U : TopologicalSpace.Opens X) :
    ptOfCompletelyPrimeOpenFilter hF U ↔ (U : Set X) ∈ F :=
  Locale.PT.ofCompletelyPrimeFilter_apply _ U
private theorem openFilterOfPT_ptOfCompletelyPrimeOpenFilter {F : Filter X}
    (hF : IsCompletelyPrimeOpenFilter F) :
    openFilterOfPT (ptOfCompletelyPrimeOpenFilter hF) = F :=
  (isCompletelyPrimeOpenFilter_openFilterOfPT _).isOpenFilter.ext_isOpen hF.isOpenFilter
    fun U hUo ↦ mem_openFilterOfPT_opens_iff _ ⟨U, hUo⟩
private theorem openFilterOfPT_localePointOfSpacePoint (x : X) :
    openFilterOfPT (Locale.localePointOfSpacePoint X x) = 𝓝 x :=
  (isCompletelyPrimeOpenFilter_openFilterOfPT _).isOpenFilter.ext_isOpen (isOpenFilter_nhds x)
    fun U hUo ↦ (mem_openFilterOfPT_opens_iff _ ⟨U, hUo⟩).trans hUo.mem_nhds_iff.symm

end OpenFilters

/-- A topological space `X` is sober (in the open-filter sense) if every completely prime open
filter on `X` equals `𝓝 x` for a unique point `x : X`. -/
def IsSoberByOpenFilters (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ F : Filter X, IsCompletelyPrimeOpenFilter F → ∃! x : X, F = 𝓝 x
/-- Definitional equality for `IsSoberByOpenFilters`. -/
theorem isSoberByOpenFilters_def (X : Type u) [TopologicalSpace X] :
    IsSoberByOpenFilters X =
      (∀ F : Filter X, IsCompletelyPrimeOpenFilter F → ∃! x : X, F = 𝓝 x) := rfl
/-- Unfolding equivalence for `IsSoberByOpenFilters`. -/
theorem isSoberByOpenFilters_iff {X : Type u} [TopologicalSpace X] :
    IsSoberByOpenFilters X ↔
      ∀ F : Filter X, IsCompletelyPrimeOpenFilter F → ∃! x : X, F = 𝓝 x := Iff.rfl

/-- Equivalence between `IsSoberByOpenFilters X` and `T0Space X ∧ QuasiSober X`. -/
theorem isSoberByOpenFilters_iff_t0Space_and_quasiSober {X : Type u} [TopologicalSpace X] :
    IsSoberByOpenFilters X ↔ T0Space X ∧ QuasiSober X := by
  rw [Locale.t0Space_and_quasiSober_iff_isHomeomorph_localePointOfSpacePoint]
  have hpt_eq : ∀ {F : Filter X} (hF : IsCompletelyPrimeOpenFilter F) (x : X),
      (F = 𝓝 x) ↔ ptOfCompletelyPrimeOpenFilter hF = Locale.localePointOfSpacePoint X x := by
    intro F hF x; refine ⟨fun h ↦ FrameHom.ext fun U ↦ propext ?_, fun h ↦ ?_⟩
    · rw [ptOfCompletelyPrimeOpenFilter_apply, h, U.isOpen.mem_nhds_iff]; rfl
    · rw [← openFilterOfPT_ptOfCompletelyPrimeOpenFilter hF, h,
        openFilterOfPT_localePointOfSpacePoint]
  refine ⟨fun hsob ↦ ?_, fun hhomeo F hF ↦ ?_⟩
  · have hbij : Function.Bijective (Locale.localePointOfSpacePoint X) := by
      refine ⟨fun x y hxy ↦ ?_, fun ξ ↦ ?_⟩
      · have huniq := hsob (𝓝 x) (isCompletelyPrimeOpenFilter_nhds x)
        have hy : 𝓝 x = 𝓝 y := by
          rw [← openFilterOfPT_localePointOfSpacePoint x, hxy,
            openFilterOfPT_localePointOfSpacePoint]
        exact huniq.unique rfl hy
      · obtain ⟨x, hx, _⟩ := hsob (openFilterOfPT ξ) (isCompletelyPrimeOpenFilter_openFilterOfPT ξ)
        refine ⟨x, FrameHom.ext fun U ↦ ?_⟩
        have hmem := congrArg (fun G : Filter X ↦ (U : Set X) ∈ G) hx
        change (x ∈ (U : Set X)) = ξ U
        simpa only [mem_openFilterOfPT_opens_iff, U.isOpen.mem_nhds_iff] using hmem.symm
    let e : X ≃ Locale.PT (TopologicalSpace.Opens X) := Equiv.ofBijective _ hbij
    have hcont_inv : Continuous e.symm := continuous_def.mpr fun A hA ↦
      (Locale.PT.isOpen_iff _ _).mpr ⟨⟨A, hA⟩, Set.ext fun ξ ↦ by
        obtain ⟨x, rfl⟩ := e.surjective ξ
        simp only [mem_ofPred_eq, mem_preimage, Equiv.symm_apply_apply]; rfl⟩
    exact (Homeomorph.mk e Locale.continuous_localePointOfSpacePoint hcont_inv).isHomeomorph
  · obtain ⟨x, hx⟩ := hhomeo.bijective.2 (ptOfCompletelyPrimeOpenFilter hF)
    exact ⟨x, (hpt_eq hF x).mpr hx.symm, fun y hy ↦
      hhomeo.bijective.1 (((hpt_eq hF y).mp hy).symm.trans hx.symm)⟩

/-- Constructively, if `X` is a strongly complete cover space, then `CoverTop X` is sober. -/
theorem isSoberByOpenFilters_coverTop (X : Type u) [CoverSpace X] [IsStronglyCompleteCover X] :
    IsSoberByOpenFilters (CoverTop X) := by
  intro F hF; let F' : Filter X := F
  have hF_wc : IsWeaklyCauchyFilter F' := by
    rw [isWeaklyCauchyFilter_iff]; refine ⟨hF.isWeaklyProperFilter, fun C hC ↦ ?_⟩
    have huniv : ⋃₀ (coverInterior '' C) = Set.univ := eq_univ_iff_forall.mpr fun x ↦
      let ⟨O, hOC, hxO⟩ := isSetCover_iff.mp hC.coverInterior_image.isSetCover x
      mem_sUnion.mpr ⟨O, hOC, hxO⟩
    obtain ⟨_, ⟨U, hUC, rfl⟩, hUF⟩ := hF.exists_mem_of_sUnion_mem
      (by rintro _ ⟨U, _, rfl⟩; exact @isOpen_interior (CoverTop X) _ U) (huniv.symm ▸ univ_mem)
    exact ⟨U, hUC, mem_of_superset hUF (@interior_subset (CoverTop X) _ U)⟩
  have hF_sr : IsStronglyRegularWeaklyCauchyFilter F' := by
    refine ⟨hF_wc, fun U hUF ↦ ?_⟩
    obtain ⟨O, hOF, hOo, hOU⟩ := hF.isOpenFilter hUF
    let 𝒮 : Set (Set (CoverTop X)) :=
      {W : Set (CoverTop X) | IsOpen W ∧ CoverStronglyRatherBelow (X := X) W O}
    have hOeq : O = ⋃₀ 𝒮 := by
      refine Subset.antisymm (fun x hxO ↦ ?_) (sUnion_subset fun W ⟨_, hWO⟩ ↦ hWO.subset)
      obtain ⟨V, hxV, hVO⟩ := (CoverTop.isOpen_iff.mp hOo x hxO).exists_coverStronglyRatherBelow
      exact ⟨coverInterior V, ⟨@isOpen_interior (CoverTop X) _ V,
        hVO.mono_left (@interior_subset (CoverTop X) _ V)⟩, mem_coverInterior_iff.mpr hxV⟩
    have h𝒮o : ∀ W ∈ 𝒮, IsOpen W := fun _ hW ↦ hW.1
    obtain ⟨W, ⟨_, hWO⟩, hWF⟩ := hF.exists_mem_of_sUnion_mem h𝒮o (hOeq ▸ hOF)
    exact ⟨W, hWF, hWO.mono_right hOU⟩
  let x : X := weaklyCauchyFilterLim hF_wc; let x' : CoverTop X := x
  have hFx : F = 𝓝 x' := by
    rw [← CoverTop.coverNhdsFilter_eq_nhds x']
    exact hF_sr.eq_of_cauchyFilterEquiv (isStronglyRegularWeaklyCauchyFilter_coverNhdsFilter x)
      (cauchyFilterEquiv_weaklyCauchyFilterLim hF_wc)
  refine ⟨x', hFx, fun y hFy ↦ ?_⟩
  refine isSeparatedCover_iff_coverNhdsFilter_injective.mp (inferInstance : IsSeparatedCover X) ?_
  change coverNhdsFilter (X := CoverTop X) y = coverNhdsFilter (X := CoverTop X) x'
  rw [CoverTop.coverNhdsFilter_eq_nhds y, CoverTop.coverNhdsFilter_eq_nhds x']
  exact hFy.symm.trans hFx

/-- For any strongly complete cover space `X`, `CoverTop X` is `T0Space`. -/
theorem t0Space_coverTop (X : Type u) [CoverSpace X] [IsStronglyCompleteCover X] :
    T0Space (CoverTop X) :=
  (isSoberByOpenFilters_iff_t0Space_and_quasiSober.mp (isSoberByOpenFilters_coverTop X)).1
instance (X : Type u) [CoverSpace X] [IsStronglyCompleteCover X] : QuasiSober (CoverTop X) :=
  (isSoberByOpenFilters_iff_t0Space_and_quasiSober.mp (isSoberByOpenFilters_coverTop X)).2

/-- Constructively, every strongly regular weakly Cauchy filter on `TopCover X` is a completely
prime open filter on `X`. -/
theorem isCompletelyPrimeOpenFilter_of_topCover {X : Type u} [TopologicalSpace X]
    {F : Filter (TopCover X)} (hF : IsStronglyRegularWeaklyCauchyFilter F) :
    IsCompletelyPrimeOpenFilter (X := X) F := by
  have hopen : IsOpenFilter (X := X) F := fun U hUF ↦ by
    obtain ⟨V, hVF, hVU⟩ := hF.exists_coverStronglyRatherBelow hUF
    have hVsub : V ⊆ @interior X _ U := fun x hxV ↦ by
      obtain ⟨W, rfl | hWU, hWnhds⟩ :=
        TopCover.isCauchyCover_iff.mp (coverStronglyRatherBelow_iff.mp hVU) x
      · exact False.elim (mem_of_mem_nhds hWnhds hxV)
      · rw [mem_singleton_iff.mp hWU] at hWnhds; exact mem_interior_iff_mem_nhds.mpr hWnhds
    exact ⟨@interior X _ U, mem_of_superset hVF hVsub, isOpen_interior, interior_subset⟩
  refine ⟨hopen, fun 𝒮 hSo hS ↦ ?_⟩
  obtain ⟨V, hVF, hVS⟩ := hF.exists_coverStronglyRatherBelow hS
  have hcov : IsCauchyCover (X := TopCover X) ({Vᶜ} ∪ 𝒮) := by
    rw [TopCover.isCauchyCover_iff]; intro x
    obtain ⟨A, rfl | hAU, hAnhds⟩ :=
      TopCover.isCauchyCover_iff.mp (coverStronglyRatherBelow_iff.mp hVS) x
    · exact ⟨Vᶜ, Or.inl rfl, hAnhds⟩
    · rw [mem_singleton_iff.mp hAU] at hAnhds
      obtain ⟨W, hW𝒮, hxW⟩ := mem_of_mem_nhds hAnhds
      exact ⟨W, Or.inr hW𝒮, (hSo W hW𝒮).mem_nhds hxW⟩
  obtain ⟨W, hWVc | hW𝒮, hWF⟩ := hF.isWeaklyCauchyFilter.exists_mem_of_isCauchyCover hcov
  · rw [mem_singleton_iff.mp hWVc] at hWF
    exact False.elim (hF.isWeaklyProperFilter.notMem_compl hVF hWF)
  · exact ⟨W, hW𝒮, hWF⟩

private theorem coverNhdsFilter_topCover_eq_nhds_of_isTopStronglyRegular {X : Type u}
    [TopologicalSpace X] (hreg : IsTopStronglyRegular X) (x : TopCover X) :
    coverNhdsFilter x = 𝓝 x := by
  ext U; rw [mem_coverNhdsFilter_iff, isCoverNhds_iff, TopCover.isCauchyCover_iff]
  refine ⟨fun h ↦ ?_, fun hU y ↦ ?_⟩
  · obtain ⟨W, hWU, hWnhds⟩ := h x; exact mem_of_superset hWnhds (hWU (mem_of_mem_nhds hWnhds))
  · obtain ⟨O, hOU, hOo, hxO⟩ := mem_nhds_iff.mp hU
    obtain ⟨V, _, hxV, hVO⟩ := isTopStronglyRegular_iff.mp hreg O hOo x hxO
    rcases (hVO ▸ mem_univ y : y ∈ interior (Vᶜ) ∪ O) with hyi | hyO
    · exact ⟨interior (Vᶜ), fun hxi ↦ False.elim (interior_subset hxi hxV),
        isOpen_interior.mem_nhds hyi⟩
    · exact ⟨O, fun _ ↦ hOU, hOo.mem_nhds hyO⟩

/-- Constructively, if `X` is topologically strongly regular and sober (`IsSoberByOpenFilters X`),
then `TopCover X` equipped with its strongly regular cover structure is strongly complete. -/
theorem isStronglyCompleteCover_topCover_of_isTopStronglyRegular {X : Type u}
    [TopologicalSpace X] (hreg : IsTopStronglyRegular X) (hsob : IsSoberByOpenFilters X) :
    @IsStronglyCompleteCover (TopCover X)
      (TopCover.isStronglyRegularPrecover_of_isTopStronglyRegular hreg).toCoverSpace := by
  let c : CoverSpace (TopCover X) :=
    (TopCover.isStronglyRegularPrecover_of_isTopStronglyRegular hreg).toCoverSpace
  have hsr : @IsStronglyRegularCover (TopCover X) c :=
    (TopCover.isStronglyRegularPrecover_of_isTopStronglyRegular hreg).isStronglyRegularCover
  have hsep : @IsSeparatedCover (TopCover X) c := by
    refine @IsSeparatedCover.mk (TopCover X) c fun x y hxy ↦ ?_
    have hsub : ∀ {a b : TopCover X}, PointsEquiv a b →
        ∀ U : Set (TopCover X), IsOpen U → a ∈ U → b ∈ U := fun hab U hUo haU ↦ by
      obtain ⟨V, _, haV, hVU⟩ := isTopStronglyRegular_iff.mp hreg U hUo _ haU
      have hcov : IsCauchyCover (X := TopCover X) {interior (Vᶜ), U} := fun z ↦
        (hVU ▸ mem_univ z : z ∈ interior (Vᶜ) ∪ U).elim
          (fun hzi ↦ ⟨interior (Vᶜ), Or.inl rfl, isOpen_interior.mem_nhds hzi⟩)
          (fun hzU ↦ ⟨U, Or.inr rfl, hUo.mem_nhds hzU⟩)
      obtain ⟨W, rfl | hWU, haW, hbW⟩ := pointsEquiv_iff.mp hab _ hcov
      · exact False.elim (interior_subset haW haV)
      · rwa [mem_singleton_iff.mp hWU] at hbW
    have hnhds : 𝓝 x = 𝓝 y := (isOpenFilter_nhds x).ext_isOpen (isOpenFilter_nhds y) fun U hUo ↦ by
      rw [hUo.mem_nhds_iff, hUo.mem_nhds_iff]; exact ⟨hsub hxy U hUo, hsub hxy.symm U hUo⟩
    exact (hsob (𝓝 (x : X)) (isCompletelyPrimeOpenFilter_nhds (x : X))).unique rfl hnhds
  refine @IsStronglyCompleteCover.mk (TopCover X) c hsr hsep fun {F} hF ↦ ?_
  let G : Filter (TopCover X) := strongRegularizeWeaklyCauchyFilter F
  have hG_sr : IsStronglyRegularWeaklyCauchyFilter G :=
    @isStronglyRegularWeaklyCauchyFilter_strongRegularizeWeaklyCauchyFilter (TopCover X) c hsr F hF
  obtain ⟨x, hx, _⟩ := hsob G (isCompletelyPrimeOpenFilter_of_topCover hG_sr)
  let x' : TopCover X := x
  have hx' : G = coverNhdsFilter x' :=
    hx.trans (coverNhdsFilter_topCover_eq_nhds_of_isTopStronglyRegular hreg x').symm
  exact ⟨x', hx' ▸ (@cauchyFilterEquiv_strongRegularizeWeaklyCauchyFilter
    (TopCover X) c hsr F hF).symm⟩

/-- For any regular topological space `X` satisfying `IsSoberByOpenFilters X`, `TopCover X` is
strongly complete. -/
theorem isStronglyCompleteCover_topCover_of_isSoberByOpenFilters {X : Type u}
    [TopologicalSpace X] [RegularSpace X] (hsob : IsSoberByOpenFilters X) :
    IsStronglyCompleteCover (TopCover X) := by
  have hreg : IsTopStronglyRegular X := isTopStronglyRegular_iff_regularSpace.mpr inferInstance
  let c₀ : CoverSpace (TopCover X) := inferInstance
  have heq : c₀ = (TopCover.isStronglyRegularPrecover_of_isTopStronglyRegular hreg).toCoverSpace :=
    CoverSpace.ext rfl
  change @IsStronglyCompleteCover (TopCover X) c₀; rw [heq]
  exact isStronglyCompleteCover_topCover_of_isTopStronglyRegular hreg hsob

instance (X : Type u) [TopologicalSpace X] [RegularSpace X] [T0Space X] [QuasiSober X] :
    IsStronglyCompleteCover (TopCover X) :=
  isStronglyCompleteCover_topCover_of_isSoberByOpenFilters
    (isSoberByOpenFilters_iff_t0Space_and_quasiSober.mpr ⟨inferInstance, inferInstance⟩)

/-- Constructively, if `X` is a complete cover space and `Y` is a cover space, `f : X → Y` is a
Cauchy map iff it is continuous with respect to the induced cover topologies. -/
theorem isCauchyMap_iff_continuous {X : Type u} {Y : Type v}
    [CoverSpace X] [IsCompleteCover X] [CoverSpace Y] {f : X → Y} :
    IsCauchyMap f ↔
      @Continuous X Y (CoverSpace.toTopologicalSpace X) (CoverSpace.toTopologicalSpace Y) f := by
  refine ⟨IsCauchyMap.continuous, fun hf ↦ isCauchyMap_iff.mpr fun F hF ↦ ?_⟩
  rw [isCauchyFilter_iff]; refine ⟨hF.isProperFilter.map f, fun C hC ↦ ?_⟩
  let x : X := cauchyFilterLim hF; obtain ⟨U, hUC, hfxU⟩ := hC.exists_isCoverNhds (f x)
  have hxpre : IsCoverNhds x (f ⁻¹' U) := by
    rw [isCoverNhds_iff_mem_nhds] at hfxU ⊢
    exact (@Continuous.continuousAt X Y
      (CoverSpace.toTopologicalSpace X) (CoverSpace.toTopologicalSpace Y) f x hf) hfxU
  exact ⟨U, hUC, mem_map.mpr
    (coverNhdsFilter_cauchyFilterLim_sets_subset hF (mem_coverNhdsFilter_iff.mpr hxpre))⟩
/-- Constructively, if `X` is a strongly complete cover space and `Y` is a cover space, `f : X → Y`
is strongly Cauchy iff it is continuous with respect to the induced cover topologies. -/
theorem isStronglyCauchyMap_iff_continuous {X : Type u} {Y : Type v}
    [CoverSpace X] [IsStronglyCompleteCover X] [CoverSpace Y] {f : X → Y} :
    IsStronglyCauchyMap f ↔
      @Continuous X Y (CoverSpace.toTopologicalSpace X) (CoverSpace.toTopologicalSpace Y) f := by
  refine ⟨IsStronglyCauchyMap.continuous, fun hf ↦ isStronglyCauchyMap_iff.mpr fun F hF ↦ ?_⟩
  rw [isWeaklyCauchyFilter_iff]; refine ⟨hF.isWeaklyProperFilter.map f, fun C hC ↦ ?_⟩
  let x : X := weaklyCauchyFilterLim hF; obtain ⟨U, hUC, hfxU⟩ := hC.exists_isCoverNhds (f x)
  have hxpre : IsCoverNhds x (f ⁻¹' U) := by
    rw [isCoverNhds_iff_mem_nhds] at hfxU ⊢
    exact (@Continuous.continuousAt X Y
      (CoverSpace.toTopologicalSpace X) (CoverSpace.toTopologicalSpace Y) f x hf) hfxU
  exact ⟨U, hUC, mem_map.mpr
    (coverNhdsFilter_weaklyCauchyFilterLim_sets_subset hF (mem_coverNhdsFilter_iff.mpr hxpre))⟩
/-- Constructively, out of a strongly complete cover space `X`, strongly Cauchy maps coincide with
Cauchy maps. -/
theorem isStronglyCauchyMap_iff_isCauchyMap {X : Type u} {Y : Type v}
    [CoverSpace X] [IsStronglyCompleteCover X] [CoverSpace Y] {f : X → Y} :
    IsStronglyCauchyMap f ↔ IsCauchyMap f :=
  isStronglyCauchyMap_iff_continuous.trans isCauchyMap_iff_continuous.symm

/-! ### Categorical equivalence with strongly regular sober spaces -/

/-- Bundled strongly Cauchy map between precover spaces `X` and `Y`. -/
structure StronglyCauchyMap (X : Type u) (Y : Type v) [PrecoverSpace X] [PrecoverSpace Y] where
  /-- The underlying function. -/
  toFun : X → Y
  /-- Proof that `toFun` preserves weakly Cauchy filters. -/
  isStronglyCauchyMap_toFun : IsStronglyCauchyMap toFun

instance {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y] :
    FunLike (StronglyCauchyMap X Y) X Y where
  coe := StronglyCauchyMap.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for `StronglyCauchyMap`. -/
@[ext] theorem StronglyCauchyMap.ext {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    {f g : StronglyCauchyMap X Y} (h : ∀ x : X, f x = g x) : f = g := DFunLike.ext f g h
/-- Every bundled `StronglyCauchyMap` satisfies `IsStronglyCauchyMap`. -/
theorem StronglyCauchyMap.isStronglyCauchyMap {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] (f : StronglyCauchyMap X Y) : IsStronglyCauchyMap f :=
  f.isStronglyCauchyMap_toFun
/-- Identity bundled `StronglyCauchyMap`. -/
def StronglyCauchyMap.id (X : Type u) [PrecoverSpace X] : StronglyCauchyMap X X :=
  ⟨_root_.id, isStronglyCauchyMap_id X⟩
/-- Composition of bundled `StronglyCauchyMap`s. -/
def StronglyCauchyMap.comp {X : Type u} {Y : Type v} {Z : Type w}
    [PrecoverSpace X] [PrecoverSpace Y] [PrecoverSpace Z]
    (g : StronglyCauchyMap Y Z) (f : StronglyCauchyMap X Y) : StronglyCauchyMap X Z :=
  ⟨g ∘ f, g.isStronglyCauchyMap.comp f.isStronglyCauchyMap⟩

/-- Bundled object of the category of cover spaces and strongly Cauchy maps. -/
structure StrongCauchyCovCat where
  /-- Construct an object of `StrongCauchyCovCat` from a cover space. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Cover space structure on `carrier`. -/
  [str : CoverSpace carrier]

instance (X : StrongCauchyCovCat.{u}) : CoverSpace X.carrier := X.str
instance : CoeSort StrongCauchyCovCat.{u} (Type u) := ⟨StrongCauchyCovCat.carrier⟩

/-- Morphisms in `StrongCauchyCovCat` wrapping bundled `StronglyCauchyMap`s. -/
@[ext] structure StrongCauchyCovCat.Hom (X Y : StrongCauchyCovCat.{u}) where
  /-- The underlying `StronglyCauchyMap`. -/
  hom' : StronglyCauchyMap X Y

instance : LargeCategory StrongCauchyCovCat.{u} where
  Hom := StrongCauchyCovCat.Hom; id X := ⟨StronglyCauchyMap.id X⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
instance : ConcreteCategory.{u} StrongCauchyCovCat.{u} (fun X Y ↦ StronglyCauchyMap X Y) where
  hom := StrongCauchyCovCat.Hom.hom'; ofHom f := ⟨f⟩
  hom_ofHom _ := rfl; ofHom_hom _ := rfl; id_apply _ := rfl; comp_apply _ _ _ := rfl

/-- Extract the underlying `StronglyCauchyMap` from a morphism in `StrongCauchyCovCat`. -/
abbrev StrongCauchyCovCat.Hom.hom {X Y : StrongCauchyCovCat.{u}}
    (f : StrongCauchyCovCat.Hom X Y) : StronglyCauchyMap X Y :=
  ConcreteCategory.hom (C := StrongCauchyCovCat.{u}) f
/-- Bundle a `StronglyCauchyMap` as a morphism in `StrongCauchyCovCat`. -/
abbrev StrongCauchyCovCat.ofHom {X Y : Type u} [CoverSpace X] [CoverSpace Y]
    (f : StronglyCauchyMap X Y) : StrongCauchyCovCat.of X ⟶ StrongCauchyCovCat.of Y :=
  ConcreteCategory.ofHom (C := StrongCauchyCovCat.{u}) f
/-- Pointwise extensionality for morphisms in `StrongCauchyCovCat`. -/
@[ext] theorem StrongCauchyCovCat.ext {X Y : StrongCauchyCovCat.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X, f x = g x) : f = g := ConcreteCategory.hom_ext f g h
/-- Forgetful functor from `StrongCauchyCovCat` to `TopCat` sending `X` to `CoverTop X`. -/
def strongCauchyCovToTop : StrongCauchyCovCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (CoverTop X)
  map f := TopCat.ofHom ⟨f.hom, f.hom.isStronglyCauchyMap.continuous_coverTop⟩

/-- Full subcategory of `StrongCauchyCovCat` consisting of strongly complete cover spaces. -/
abbrev StrongComplCauchyCovCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun X : StrongCauchyCovCat.{u} ↦ IsStronglyCompleteCover X)
instance (X : StrongComplCauchyCovCat.{u}) : IsStronglyCompleteCover X.obj := X.property
/-- Construct an object of `StrongComplCauchyCovCat` from a strongly complete cover space. -/
def StrongComplCauchyCovCat.of (X : Type u) [CoverSpace X] [IsStronglyCompleteCover X] :
    StrongComplCauchyCovCat.{u} := ⟨StrongCauchyCovCat.of X, inferInstance⟩
/-- Full subcategory inclusion `StrongComplCauchyCovCat ⥤ StrongCauchyCovCat`. -/
def strongComplCauchyCovToStrongCauchyCov :
    StrongComplCauchyCovCat.{u} ⥤ StrongCauchyCovCat.{u} := ObjectProperty.ι _

/-- Full subcategory of `TopCat` consisting of strongly regular sober topological spaces. -/
abbrev StrongRegSoberTopCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory
    (fun X : TopCat.{u} ↦ IsTopStronglyRegular X ∧ T0Space X ∧ QuasiSober X)
/-- Underlying `RegularSpace` instance for an object of `StrongRegSoberTopCat`. -/
scoped instance instRegularSpaceStrongRegSoberTopCatObj (X : StrongRegSoberTopCat.{u}) :
    RegularSpace X.obj :=
  isTopStronglyRegular_iff_regularSpace.mp X.property.1
/-- Underlying `T0Space` instance for an object of `StrongRegSoberTopCat`. -/
scoped instance instT0SpaceStrongRegSoberTopCatObj (X : StrongRegSoberTopCat.{u}) :
    T0Space X.obj := X.property.2.1
/-- Underlying `QuasiSober` instance for an object of `StrongRegSoberTopCat`. -/
scoped instance instQuasiSoberStrongRegSoberTopCatObj (X : StrongRegSoberTopCat.{u}) :
    QuasiSober X.obj := X.property.2.2
/-- Construct an object of `StrongRegSoberTopCat` from a strongly regular sober space. -/
def StrongRegSoberTopCat.of (X : Type u) [TopologicalSpace X]
    (hreg : IsTopStronglyRegular X) [T0Space X] [QuasiSober X] : StrongRegSoberTopCat.{u} :=
  ⟨TopCat.of X, hreg, inferInstance, inferInstance⟩
/-- Full subcategory inclusion `StrongRegSoberTopCat ⥤ TopCat`. -/
def strongRegSoberTopToTop : StrongRegSoberTopCat.{u} ⥤ TopCat.{u} := ObjectProperty.ι _

/-- Restriction of `strongCauchyCovToTop` to `StrongComplCauchyCovCat ⥤ StrongRegSoberTopCat`. -/
def strongComplCauchyCovToStrongRegSoberTop :
    StrongComplCauchyCovCat.{u} ⥤ StrongRegSoberTopCat.{u} where
  obj X := let _ : IsStronglyCompleteCover X.obj := X.property
    ⟨TopCat.of (CoverTop X.obj), isTopStronglyRegular_coverTop X.obj,
      t0Space_coverTop X.obj, inferInstance⟩
  map f := ObjectProperty.homMk
    (TopCat.ofHom ⟨f.hom.hom, f.hom.hom.isStronglyCauchyMap.continuous_coverTop⟩)
/-- `strongComplCauchyCovToStrongRegSoberTop` restricts `strongCauchyCovToTop`. -/
theorem strongComplCauchyCovToStrongRegSoberTop_comp_ι :
    strongComplCauchyCovToStrongRegSoberTop.{u} ⋙ strongRegSoberTopToTop.{u} =
      strongComplCauchyCovToStrongCauchyCov.{u} ⋙ strongCauchyCovToTop.{u} := rfl
/-- Inverse functor `StrongRegSoberTopCat ⥤ StrongComplCauchyCovCat` sending `X` to `TopCover X`. -/
noncomputable def strongRegSoberTopToStrongComplCauchyCov :
    StrongRegSoberTopCat.{u} ⥤ StrongComplCauchyCovCat.{u} where
  obj Y := StrongComplCauchyCovCat.of (TopCover Y.obj)
  map g := ObjectProperty.homMk <| StrongCauchyCovCat.ofHom
    ⟨g.hom.hom, (IsCoverMap.of_continuous_ofTop g.hom.hom.continuous).isStronglyCauchyMap⟩

/-- Categorical equivalence between strongly complete cover spaces with strongly Cauchy maps and
strongly regular sober topological spaces. -/
noncomputable def strongComplCauchyCovEquivStrongRegSoberTop :
    StrongComplCauchyCovCat.{u} ≌ StrongRegSoberTopCat.{u} where
  functor := strongComplCauchyCovToStrongRegSoberTop.{u}
  inverse := strongRegSoberTopToStrongComplCauchyCov.{u}
  unitIso := NatIso.ofComponents (fun X ↦
      have : IsStronglyCompleteCover X.obj := X.property
      have htop : @CoverSpace.toTopologicalSpace (TopCover (CoverTop X.obj))
          (@PrecoverSpace.ofTop (CoverTop X.obj) _) = CoverSpace.toTopologicalSpace X.obj :=
        @CoverSpace.toTopologicalSpace_ofTop (CoverTop X.obj) _ inferInstance
      have hsc : @IsStronglyCauchyMap X.obj (TopCover (CoverTop X.obj)) X.obj.str.toPrecoverSpace
          (@PrecoverSpace.ofTop (CoverTop X.obj) _) id :=
        (@isStronglyCauchyMap_iff_continuous X.obj (TopCover (CoverTop X.obj)) X.obj.str ‹_›
          (@CoverSpace.ofTop (CoverTop X.obj) _ inferInstance) id).mpr <|
          @Continuous.mk X.obj (TopCover (CoverTop X.obj)) (CoverSpace.toTopologicalSpace X.obj)
            (@CoverSpace.toTopologicalSpace (TopCover (CoverTop X.obj))
              (@PrecoverSpace.ofTop (CoverTop X.obj) _)) id fun _ hU ↦ by rwa [htop] at hU
      { hom := ObjectProperty.homMk ⟨⟨id, hsc⟩⟩
        inv := ObjectProperty.homMk
          ⟨⟨id, (@isCoverMap_id_topCover_coverTop X.obj X.obj.str).isStronglyCauchyMap⟩⟩
        hom_inv_id := by apply ObjectProperty.hom_ext; ext; rfl
        inv_hom_id := by apply ObjectProperty.hom_ext; ext; rfl })
    (fun _ ↦ by apply ObjectProperty.hom_ext; ext; rfl)
  counitIso := NatIso.ofComponents (fun Y ↦
      have hY : @CoverSpace.toTopologicalSpace Y.obj
          (@PrecoverSpace.ofTop Y.obj Y.obj.str) = Y.obj.str :=
        @CoverSpace.toTopologicalSpace_ofTop Y.obj Y.obj.str inferInstance
      { hom := ObjectProperty.homMk <| TopCat.ofHom
          ⟨fun y ↦ (y : Y.obj), Continuous.mk fun U hU ↦ by
            change @IsOpen Y.obj
              (@CoverSpace.toTopologicalSpace Y.obj (@PrecoverSpace.ofTop Y.obj Y.obj.str)) U
            rwa [hY]⟩
        inv := ObjectProperty.homMk <| TopCat.ofHom
          ⟨fun y ↦ (y : CoverTop (TopCover Y.obj)), Continuous.mk fun U hU ↦ by
            change @IsOpen Y.obj
              (@CoverSpace.toTopologicalSpace Y.obj (@PrecoverSpace.ofTop Y.obj Y.obj.str)) U at hU
            rwa [hY] at hU⟩
        hom_inv_id := by apply ObjectProperty.hom_ext; ext; rfl
        inv_hom_id := by apply ObjectProperty.hom_ext; ext; rfl })
    (fun _ ↦ by apply ObjectProperty.hom_ext; ext; rfl)
  functor_unitIso_comp _ := by apply ObjectProperty.hom_ext; ext; rfl

/-! ### Strongly proper strongly regular bases and metric strong completeness -/

/-- Constructively, if `B` is a strongly regular base generating the Cauchy covers of `X` and `F`
is a strongly regular weakly Cauchy filter on `X`, then every `U ∈ F` admits `V ∈ F` with
`B.StronglyRatherBelow V U`. -/
theorem exists_base_stronglyRatherBelow_of_isStronglyRegularWeaklyCauchyFilter
    {X : Type u} [PrecoverSpace X] {B : PrecoverBase X}
    (hB_eq : PrecoverSpace.cauchyCovers (X := X) = precoverClosure (B : Set (Set (Set X))))
    (hB_reg : B.IsStronglyRegular) {F : Filter X} (hF : IsStronglyRegularWeaklyCauchyFilter F)
    {U : Set X} (hU : U ∈ F) : ∃ V ∈ F, B.StronglyRatherBelow V U := by
  obtain ⟨V, hVF, hVU⟩ := hF.exists_coverStronglyRatherBelow hU
  have hmem : ({Vᶜ, U} : Set (Set X)) ∈ precoverClosure (B : Set (Set (Set X))) := by
    rw [← hB_eq, mem_cauchyCovers_iff, ← coverStronglyRatherBelow_iff]; exact hVU
  have hshr : IsCauchyCover
      {W : Set X | ∃ A ∈ ({Vᶜ, U} : Set (Set X)), B.StronglyRatherBelow W A} := by
    rw [← mem_cauchyCovers_iff, hB_eq]; exact hB_reg.stronglyRatherBelow_mem_precoverClosure hmem
  have hcov : IsCauchyCover ({Vᶜ} ∪ {W : Set X | B.StronglyRatherBelow W U}) := by
    refine hshr.of_refines ?_; rintro W ⟨A, rfl | hAU, hWA⟩
    · exact ⟨Vᶜ, Or.inl rfl, hWA.subset⟩
    · rw [mem_singleton_iff.mp hAU] at hWA; exact ⟨W, Or.inr hWA, Subset.rfl⟩
  obtain ⟨W, hWVc | hWU, hWF⟩ := hF.isWeaklyCauchyFilter.exists_mem_of_isCauchyCover hcov
  · rw [mem_singleton_iff.mp hWVc] at hWF
    exact False.elim (hF.isWeaklyProperFilter.notMem_compl hVF hWF)
  · exact ⟨W, hWF, hWU⟩

/-- Constructively, if `X` admits a strongly proper strongly regular base `B`, then every strongly
regular weakly Cauchy filter on `X` is a Cauchy filter. -/
theorem isCauchyFilter_of_isStronglyProper_base {X : Type u} [PrecoverSpace X]
    {B : PrecoverBase X}
    (hB_eq : PrecoverSpace.cauchyCovers (X := X) = precoverClosure (B : Set (Set (Set X))))
    (hB_reg : B.IsStronglyRegular) (hB_prop : B.IsStronglyProper)
    {F : Filter X} (hF : IsStronglyRegularWeaklyCauchyFilter F) : IsCauchyFilter F := by
  refine ⟨fun U hUF ↦ ?_, hF.isWeaklyCauchyFilter.satisfiesCauchyCondition⟩
  obtain ⟨V, hVF, hVU⟩ :=
    exists_base_stronglyRatherBelow_of_isStronglyRegularWeaklyCauchyFilter hB_eq hB_reg hF hUF
  have hcov : IsCauchyCover {W ∈ ({Vᶜ, U} : Set (Set X)) | W.Nonempty} := by
    rw [← mem_cauchyCovers_iff, hB_eq]
    exact subset_precoverClosure _ (hB_prop (PrecoverBase.stronglyRatherBelow_iff.mp hVU))
  obtain ⟨W, ⟨rfl | hWU, hWne⟩, hWF⟩ := hF.isWeaklyCauchyFilter.exists_mem_of_isCauchyCover hcov
  · exact False.elim (hF.isWeaklyProperFilter.notMem_compl hVF hWF)
  · rwa [mem_singleton_iff.mp hWU] at hWne

/-- Constructively, if a complete cover space `X` admits a strongly proper strongly regular base
`B`, then `X` is strongly complete. -/
theorem isStronglyCompleteCover_of_precoverBase {X : Type u} [CoverSpace X] [IsCompleteCover X]
    {B : PrecoverBase X}
    (hB_eq : PrecoverSpace.cauchyCovers (X := X) = precoverClosure (B : Set (Set (Set X))))
    (hB_reg : B.IsStronglyRegular) (hB_prop : B.IsStronglyProper) : IsStronglyCompleteCover X := by
  have hsr : IsStronglyRegularCover X := isStronglyRegularCover_of_precoverBase hB_eq hB_reg
  refine @IsStronglyCompleteCover.mk X _ hsr inferInstance fun {F} hF ↦ ?_
  let G : Filter X := strongRegularizeWeaklyCauchyFilter F
  have hG_sr : IsStronglyRegularWeaklyCauchyFilter G :=
    @isStronglyRegularWeaklyCauchyFilter_strongRegularizeWeaklyCauchyFilter X _ hsr F hF
  have hG_cauchy : IsCauchyFilter G :=
    isCauchyFilter_of_isStronglyProper_base hB_eq hB_reg hB_prop hG_sr
  obtain ⟨x, hx⟩ := IsCompleteCover.exists_cauchyFilterEquiv_coverNhdsFilter hG_cauchy
  exact ⟨x, (@cauchyFilterEquiv_strongRegularizeWeaklyCauchyFilter X _ hsr F hF).symm.trans
    hG_cauchy.isProperFilter hx⟩

/-- Constructively, for any metric space `X`, `MetricCover X` is complete iff strongly complete. -/
theorem MetricCover.isCompleteCover_iff_isStronglyCompleteCover (X : Type u) [MetricSpace X] :
    IsCompleteCover (MetricCover X) ↔ IsStronglyCompleteCover (MetricCover X) :=
  ⟨fun h ↦ @isStronglyCompleteCover_of_precoverBase (MetricCover X) _ h
    (UniformCoverStructure.ofPseudoMetricSpace X).toPrecoverBase rfl
    (UniformCoverStructure.isStronglyRegular_toPrecoverBase_ofPseudoMetricSpace X)
    (UniformCoverStructure.isStronglyProper_toPrecoverBase_ofPseudoMetricSpace X),
    fun _ ↦ inferInstance⟩
/-- For any metric space `X`, `MetricCover X` is a complete cover space iff `CompleteSpace X`. -/
theorem MetricCover.isCompleteCover_iff_completeSpace (X : Type u) [MetricSpace X] :
    IsCompleteCover (MetricCover X) ↔ CompleteSpace X := by
  rw [isCompleteCover_iff]
  have hnhds : ∀ x : MetricCover X, coverNhdsFilter x = @nhds X _ x := fun x ↦
    (coverNhdsFilter_eq_nhds x).trans <| congrArg (fun t : TopologicalSpace X ↦ @nhds X t x)
      (CoverSpace.toTopologicalSpace_ofPseudoMetric X)
  refine ⟨fun ⟨_, hex⟩ ↦ ⟨fun {F} hFc ↦ ?_⟩, fun hcomp ↦ ⟨inferInstance, fun F hF ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hex F (MetricCover.isCauchyFilter_iff_cauchy.mpr hFc)
    have hsub := coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv.mpr hx
    rw [hnhds x] at hsub; exact ⟨x, hsub⟩
  · obtain ⟨x, hx⟩ := @CompleteSpace.complete X _ hcomp F
      (MetricCover.isCauchyFilter_iff_cauchy.mp hF)
    refine ⟨x, coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv.mp ?_⟩; rwa [hnhds x]
/-- For any metric space `X`, `MetricCover X` is strongly complete iff `CompleteSpace X`. -/
theorem MetricCover.isStronglyCompleteCover_iff_completeSpace (X : Type u) [MetricSpace X] :
    IsStronglyCompleteCover (MetricCover X) ↔ CompleteSpace X :=
  (MetricCover.isCompleteCover_iff_isStronglyCompleteCover X).symm.trans
    (MetricCover.isCompleteCover_iff_completeSpace X)

instance (X : Type u) [MetricSpace X] [CompleteSpace X] : IsCompleteCover (MetricCover X) :=
  (MetricCover.isCompleteCover_iff_completeSpace X).mpr inferInstance
instance (X : Type u) [MetricSpace X] [CompleteSpace X] :
    IsStronglyCompleteCover (MetricCover X) :=
  (MetricCover.isStronglyCompleteCover_iff_completeSpace X).mpr inferInstance
instance instIsStronglyCompleteCoverReal : IsStronglyCompleteCover ℝ :=
  isStronglyCompleteCover_of_precoverBase
    (B := (UniformCoverStructure.ofPseudoMetricSpace ℝ).toPrecoverBase) rfl
    (UniformCoverStructure.isStronglyRegular_toPrecoverBase_ofPseudoMetricSpace ℝ)
    (UniformCoverStructure.isStronglyProper_toPrecoverBase_ofPseudoMetricSpace ℝ)

end Papers.arxiv_2412_20835
