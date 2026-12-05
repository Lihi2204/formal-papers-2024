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

public import Mathlib.Topology.UniformSpace.Cauchy
public import Papers.arxiv_2412_20835.Basic

/-!
# Cauchy Filters and Regular Representatives

This module formalizes Cauchy filters, Cauchy maps, equivalence of Cauchy filters, and regular
Cauchy filter representatives under standard Lean axioms. Dedekind cuts, Dedekind filters, and
their equivalence with regular Cauchy filters on `ℚ` are formalized in `Dedekind.lean`.

In Mathlib, the lattice order on `Filter X` is reverse set inclusion (`F ≤ G` means
`G.sets ⊆ F.sets`). Accordingly, set-theoretic filter inclusion "$F \subseteq G$" from the paper is
stated explicitly as `F.sets ⊆ G.sets` (alongside `G ≤ F`), binary filter intersection "$F \cap G$"
is `F ⊔ G`, and the intersection of all Cauchy subfilters of `F` is formalized as
`regularizeCauchyFilter F` (equal to the supremum over Cauchy filters `G` with `G.sets ⊆ F.sets`).

## Main declarations

- `Papers.«arxiv-2412.20835».IsProperFilter`,
  `Papers.«arxiv-2412.20835».SatisfiesCauchyCondition`,
  `Papers.«arxiv-2412.20835».IsCauchyFilter`,
  `Papers.«arxiv-2412.20835».coverNhdsFilter`: proper filters, the Cauchy cover condition, Cauchy
  filters, and the point neighborhood filter $x^\wedge$, together with subbase, uniform, and metric
  characterizations.
- `Papers.«arxiv-2412.20835».IsCauchyMap`,
  `Papers.«arxiv-2412.20835».IsCauchyMap.continuous`: Cauchy maps and their continuity with respect
  to the induced cover topologies.
- `Papers.«arxiv-2412.20835».CauchyFilterEquiv`,
  `Papers.«arxiv-2412.20835».CauchyFilter`,
  `Papers.«arxiv-2412.20835».IsRegularCauchyFilter`,
  `Papers.«arxiv-2412.20835».regularizeCauchyFilter`,
  `Papers.«arxiv-2412.20835».RegularCauchyFilter`: equivalence of Cauchy filters, bundled Cauchy
  and regular Cauchy filters, minimality of regular Cauchy filters, and existence and uniqueness of
  regular Cauchy representatives.

## Source correspondence

Corresponds to Section 4 (`\label{sec:filters}`, lines 568–693 of `cover-spaces.tex`):
- Proper filters, Cauchy filters, and point neighborhood filters $x^\wedge$: lines 575–585.
- Subbase and metric Cauchy filter characterizations (`\label{prop:cauchy-filter}`,
  `\label{cor:metric-cauchy-filter}`): lines 587–598.
- Cauchy maps and continuity (`\label{prop:cauchy-continuous}`): lines 603–616.
- Equivalence of Cauchy filters and the rather-below transfer lemma (`\label{lem:cauchy-filter-rb}`,
  `\label{prop:cauchy-filter-equiv}`): lines 618–645.
- Regular Cauchy filters, minimality, and unique regular representatives
  (`\label{prop:regular-minimal}`, `\label{prop:regular-filter-repr}`): lines 647–693.
-/

@[expose] public section

namespace Papers.arxiv_2412_20835

open Filter Set Topology
open scoped Uniformity

universe u v w

/-! ### Proper filters, Cauchy filters, and neighborhood filters -/

/-- A filter `F` on `X` is proper if every member of `F` is nonempty. -/
def IsProperFilter {X : Type u} (F : Filter X) : Prop :=
  ∀ ⦃U : Set X⦄, U ∈ F → U.Nonempty

/-- Definitional equality for `IsProperFilter`. -/
theorem isProperFilter_def {X : Type u} (F : Filter X) :
    IsProperFilter F = (∀ ⦃U : Set X⦄, U ∈ F → U.Nonempty) := rfl

/-- Unfolding equivalence for `IsProperFilter`. -/
theorem isProperFilter_iff {X : Type u} {F : Filter X} :
    IsProperFilter F ↔ ∀ U ∈ F, U.Nonempty := Iff.rfl

/-- Every member of a proper filter is nonempty. -/
theorem IsProperFilter.nonempty_of_mem {X : Type u} {F : Filter X}
    (hF : IsProperFilter F) {U : Set X} (hU : U ∈ F) : U.Nonempty := hF hU

/-- The empty set does not belong to any proper filter. -/
theorem IsProperFilter.empty_notMem {X : Type u} {F : Filter X}
    (hF : IsProperFilter F) : ∅ ∉ F :=
  fun h => Set.not_nonempty_empty (hF h)

/-- A filter is proper if and only if it does not contain the empty set. -/
theorem isProperFilter_iff_empty_notMem {X : Type u} {F : Filter X} :
    IsProperFilter F ↔ ∅ ∉ F := by
  refine ⟨IsProperFilter.empty_notMem, fun h U hU => ?_⟩
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  exact h hU

/-- `IsProperFilter F` is equivalent to Mathlib's `Filter.NeBot F`. -/
theorem isProperFilter_iff_neBot {X : Type u} {F : Filter X} :
    IsProperFilter F ↔ F.NeBot :=
  forall_mem_nonempty_iff_neBot

/-- Every proper filter is `NeBot`. -/
theorem IsProperFilter.neBot {X : Type u} {F : Filter X} (hF : IsProperFilter F) : F.NeBot :=
  isProperFilter_iff_neBot.mp hF

/-- Any subfilter (in set-inclusion order `F.sets ⊆ G.sets`) of a proper filter is proper. -/
theorem IsProperFilter.mono_sets {X : Type u} {F G : Filter X}
    (hG : IsProperFilter G) (hFG : F.sets ⊆ G.sets) : IsProperFilter F :=
  fun _ hU => hG (hFG hU)

/-- Pushforward of a proper filter along any map is proper. -/
theorem IsProperFilter.map {X : Type u} {Y : Type v} {F : Filter X}
    (hF : IsProperFilter F) (f : X → Y) : IsProperFilter (Filter.map f F) := by
  intro V hV
  obtain ⟨x, hx⟩ := hF (mem_map.mp hV)
  exact ⟨f x, hx⟩

/-- A filter `F` on a precover space `X` satisfies the Cauchy condition if it intersects every
Cauchy cover of `X`. -/
def SatisfiesCauchyCondition {X : Type u} [PrecoverSpace X] (F : Filter X) : Prop :=
  ∀ ⦃C : Set (Set X)⦄, IsCauchyCover C → ∃ U ∈ C, U ∈ F

/-- Definitional equality for `SatisfiesCauchyCondition`. -/
theorem satisfiesCauchyCondition_def {X : Type u} [PrecoverSpace X] (F : Filter X) :
    SatisfiesCauchyCondition F = (∀ ⦃C : Set (Set X)⦄, IsCauchyCover C → ∃ U ∈ C, U ∈ F) := rfl

/-- Unfolding equivalence for `SatisfiesCauchyCondition`. -/
theorem satisfiesCauchyCondition_iff {X : Type u} [PrecoverSpace X] {F : Filter X} :
    SatisfiesCauchyCondition F ↔ ∀ C : Set (Set X), IsCauchyCover C → ∃ U ∈ C, U ∈ F := Iff.rfl

/-- Characterization of `SatisfiesCauchyCondition` via nonemptiness of `F.sets ∩ C`. -/
theorem satisfiesCauchyCondition_iff_inter_nonempty {X : Type u} [PrecoverSpace X]
    {F : Filter X} :
    SatisfiesCauchyCondition F ↔ ∀ C : Set (Set X), IsCauchyCover C → (F.sets ∩ C).Nonempty := by
  rw [satisfiesCauchyCondition_iff]
  refine forall₂_congr fun C _ => ?_
  exact ⟨fun ⟨U, hUC, hUF⟩ => ⟨U, hUF, hUC⟩, fun ⟨U, hUF, hUC⟩ => ⟨U, hUC, hUF⟩⟩

/-- If `F` satisfies the Cauchy condition and `F.sets ⊆ G.sets`, then `G` also satisfies the Cauchy
condition. -/
theorem SatisfiesCauchyCondition.mono_sets {X : Type u} [PrecoverSpace X] {F G : Filter X}
    (hF : SatisfiesCauchyCondition F) (hFG : F.sets ⊆ G.sets) :
    SatisfiesCauchyCondition G := by
  intro C hC
  obtain ⟨U, hUC, hUF⟩ := hF hC
  exact ⟨U, hUC, hFG hUF⟩

/-- A Cauchy filter on a precover space `X` is a proper filter satisfying the Cauchy condition. -/
def IsCauchyFilter {X : Type u} [PrecoverSpace X] (F : Filter X) : Prop :=
  IsProperFilter F ∧ SatisfiesCauchyCondition F

/-- Definitional equality for `IsCauchyFilter`. -/
theorem isCauchyFilter_def {X : Type u} [PrecoverSpace X] (F : Filter X) :
    IsCauchyFilter F = (IsProperFilter F ∧ SatisfiesCauchyCondition F) := rfl

/-- Unfolding equivalence for `IsCauchyFilter`. -/
theorem isCauchyFilter_iff {X : Type u} [PrecoverSpace X] {F : Filter X} :
    IsCauchyFilter F ↔ IsProperFilter F ∧ ∀ C : Set (Set X), IsCauchyCover C → ∃ U ∈ C, U ∈ F :=
  Iff.rfl

/-- Every Cauchy filter is proper. -/
theorem IsCauchyFilter.isProperFilter {X : Type u} [PrecoverSpace X] {F : Filter X}
    (hF : IsCauchyFilter F) : IsProperFilter F := hF.1

/-- Every Cauchy filter is `NeBot`. -/
theorem IsCauchyFilter.neBot {X : Type u} [PrecoverSpace X] {F : Filter X}
    (hF : IsCauchyFilter F) : F.NeBot := hF.1.neBot

/-- Every Cauchy filter satisfies the Cauchy condition. -/
theorem IsCauchyFilter.satisfiesCauchyCondition {X : Type u} [PrecoverSpace X] {F : Filter X}
    (hF : IsCauchyFilter F) : SatisfiesCauchyCondition F := hF.2

/-- Every Cauchy cover contains a member of any Cauchy filter. -/
theorem IsCauchyFilter.exists_mem_of_isCauchyCover {X : Type u} [PrecoverSpace X] {F : Filter X}
    (hF : IsCauchyFilter F) {C : Set (Set X)} (hC : IsCauchyCover C) : ∃ U ∈ C, U ∈ F :=
  hF.2 hC

/-- If `F` is a Cauchy filter, `G` is proper, and `F.sets ⊆ G.sets`, then `G` is a Cauchy filter. -/
theorem IsCauchyFilter.of_sets_subset {X : Type u} [PrecoverSpace X] {F G : Filter X}
    (hF : IsCauchyFilter F) (hG : IsProperFilter G) (hFG : F.sets ⊆ G.sets) :
    IsCauchyFilter G :=
  ⟨hG, hF.2.mono_sets hFG⟩

/-- The cover neighborhood filter $x^\wedge$ of a point `x` in a precover space `X`, consisting of
all cover neighborhoods of `x`. -/
def coverNhdsFilter {X : Type u} [PrecoverSpace X] (x : X) : Filter X where
  sets := {U : Set X | IsCoverNhds x U}
  univ_sets := IsCoverNhds.univ x
  sets_of_superset hU hUV := hU.mono hUV
  inter_sets hU hV := hU.inter hV

/-- The underlying set collection of `coverNhdsFilter x` is `{U | IsCoverNhds x U}`. -/
theorem coverNhdsFilter_sets {X : Type u} [PrecoverSpace X] (x : X) :
    (coverNhdsFilter x).sets = {U : Set X | IsCoverNhds x U} := rfl

/-- Membership in `coverNhdsFilter x` is equivalent to `IsCoverNhds x`. -/
@[simp, grind =]
theorem mem_coverNhdsFilter_iff {X : Type u} [PrecoverSpace X] {x : X} {U : Set X} :
    U ∈ coverNhdsFilter x ↔ IsCoverNhds x U := Iff.rfl

/-- For every point `x` in a precover space, `coverNhdsFilter x` is a proper filter. -/
theorem isProperFilter_coverNhdsFilter {X : Type u} [PrecoverSpace X] (x : X) :
    IsProperFilter (coverNhdsFilter x) :=
  fun _ hU => ⟨x, hU.mem⟩

/-- For every point `x` in a cover space `X`, `coverNhdsFilter x` is a Cauchy filter. -/
theorem isCauchyFilter_coverNhdsFilter {X : Type u} [CoverSpace X] (x : X) :
    IsCauchyFilter (coverNhdsFilter x) := by
  refine ⟨isProperFilter_coverNhdsFilter x, fun C hC => ?_⟩
  obtain ⟨V, ⟨U, hUC, hVU⟩, hxV⟩ := hC.ratherBelow.exists_mem x
  exact ⟨U, hUC, mem_coverNhdsFilter_iff.mpr (hVU.mono_left (singleton_subset_iff.mpr hxV))⟩

/-- In a cover space `X`, `coverNhdsFilter x` coincides with the topological neighborhood filter in
$S(X)$. -/
theorem coverNhdsFilter_eq_nhds {X : Type u} [CoverSpace X] (x : X) :
    coverNhdsFilter x = @nhds X (CoverSpace.toTopologicalSpace X) x :=
  Filter.ext fun _ => isCoverNhds_iff_mem_nhds

/-- Wrapper form of `coverNhdsFilter_eq_nhds` on `CoverTop X`. -/
@[simp]
theorem CoverTop.coverNhdsFilter_eq_nhds {X : Type u} [CoverSpace X] (x : CoverTop X) :
    coverNhdsFilter x = 𝓝 x :=
  Papers.arxiv_2412_20835.coverNhdsFilter_eq_nhds x

/-- On an indiscrete cover space, a filter is Cauchy if and only if it is proper. -/
@[simp]
theorem IndiscreteCover.isCauchyFilter_iff {X : Type u} {F : Filter (IndiscreteCover X)} :
    IsCauchyFilter F ↔ IsProperFilter F :=
  ⟨IsCauchyFilter.isProperFilter, fun hF =>
    ⟨hF, fun _ hC => ⟨Set.univ, IndiscreteCover.isCauchyCover_iff.mp hC, univ_mem⟩⟩⟩

/-- On a discrete cover space, a filter is Cauchy if and only if it is a principal point filter
`pure x`. -/
theorem DiscreteCover.isCauchyFilter_iff {X : Type u} {F : Filter (DiscreteCover X)} :
    IsCauchyFilter F ↔ ∃ x : DiscreteCover X, F = pure x := by
  constructor
  · intro hF
    have hcov :
        IsCauchyCover (Set.range fun x : DiscreteCover X => ({x} : Set (DiscreteCover X))) :=
      DiscreteCover.isCauchyCover_iff.mpr (isSetCover_iff.mpr fun x =>
        ⟨{x}, mem_range_self x, mem_singleton x⟩)
    obtain ⟨_, ⟨x, rfl⟩, hxF⟩ := hF.exists_mem_of_isCauchyCover hcov
    refine ⟨x, le_antisymm (Filter.le_pure_iff.mpr hxF) ?_⟩
    intro U hUF
    obtain ⟨y, hyU, hyx⟩ := hF.isProperFilter (inter_mem hUF hxF)
    rwa [mem_pure, ← mem_singleton_iff.mp hyx]
  · rintro ⟨x, rfl⟩
    refine ⟨fun _ hU => ⟨x, mem_pure.mp hU⟩, fun C hC => ?_⟩
    obtain ⟨U, hUC, hxU⟩ := mem_sUnion_of_isSetCover (DiscreteCover.isCauchyCover_iff.mp hC) x
    exact ⟨U, hUC, mem_pure.mpr hxU⟩

/-! ### Subbase, uniform, and metric characterizations of Cauchy filters -/

/-- If `B` generates the Cauchy covers of `X` (`cauchyCovers = precoverClosure B`), then a proper
filter `F` is Cauchy if and only if `F` meets every cover in `B`. -/
theorem isCauchyFilter_iff_of_cauchyCovers_eq_precoverClosure {X : Type u} [PrecoverSpace X]
    {B : Set (Set (Set X))} (hB : PrecoverSpace.cauchyCovers (X := X) = precoverClosure B)
    {F : Filter X} (hF : IsProperFilter F) :
    IsCauchyFilter F ↔ ∀ C ∈ B, ∃ U ∈ C, U ∈ F := by
  constructor
  · intro h C hCB
    have hC : IsCauchyCover C := by
      rw [← mem_cauchyCovers_iff, hB]
      exact subset_precoverClosure B hCB
    exact h.exists_mem_of_isCauchyCover hC
  · intro h
    refine ⟨hF, satisfiesCauchyCondition_iff_inter_nonempty.mpr fun C hC => ?_⟩
    have hC' : C ∈ precoverClosure B := by rwa [← hB, mem_cauchyCovers_iff]
    refine precoverClosure_filter_nonempty (fun D hDB => ?_) C hC'
    obtain ⟨U, hUD, hUF⟩ := h D hDB
    exact ⟨U, hUF, hUD⟩

/-- Characterization of Cauchy filters on `PrecoverSpace.ofSubbase B hB` for proper filters. -/
theorem isCauchyFilter_ofSubbase_iff {X : Type u} {B : Set (Set (Set X))}
    (hB : IsPrecoverSubbase B) {F : Filter X} (hF : IsProperFilter F) :
    @IsCauchyFilter X (PrecoverSpace.ofSubbase B hB) F ↔ ∀ C ∈ B, ∃ U ∈ C, U ∈ F :=
  @isCauchyFilter_iff_of_cauchyCovers_eq_precoverClosure X (PrecoverSpace.ofSubbase B hB) B
    rfl F hF

/-- Full characterization of Cauchy filters on `PrecoverSpace.ofSubbase B hB`. -/
theorem isCauchyFilter_ofSubbase_iff' {X : Type u} {B : Set (Set (Set X))}
    (hB : IsPrecoverSubbase B) {F : Filter X} :
    @IsCauchyFilter X (PrecoverSpace.ofSubbase B hB) F ↔
      IsProperFilter F ∧ ∀ C ∈ B, ∃ U ∈ C, U ∈ F :=
  ⟨fun h => ⟨h.1, (isCauchyFilter_ofSubbase_iff hB h.1).mp h⟩,
    fun ⟨hF, h⟩ => (isCauchyFilter_ofSubbase_iff hB hF).mpr h⟩

/-- On a uniform space `X` equipped with `CoverSpace.ofUniformSpace X`, Cauchy filters coincide with
Mathlib's `Cauchy` filters. -/
theorem isCauchyFilter_ofUniformSpace_iff_cauchy {X : Type u} [UniformSpace X] {F : Filter X} :
    @IsCauchyFilter X (CoverSpace.ofUniformSpace X).toPrecoverSpace F ↔ Cauchy F := by
  let p : PrecoverSpace X := (CoverSpace.ofUniformSpace X).toPrecoverSpace
  rw [cauchy_iff]
  constructor
  · intro hF
    refine ⟨hF.isProperFilter.neBot, fun s hs => ?_⟩
    obtain ⟨r, hr, hrsymm, hrr⟩ := comp_symm_mem_uniformity_sets hs
    let C : Set (Set X) := Set.range fun z : X => {y : X | (z, y) ∈ r}
    have hC : @IsCauchyCover X p C :=
      PrecoverClosure.of_mem ⟨r, hr, Refines.refl C⟩
    obtain ⟨t, ⟨z, rfl⟩, htF⟩ := @IsCauchyFilter.exists_mem_of_isCauchyCover X p F hF C hC
    refine ⟨{y : X | (z, y) ∈ r}, htF, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact hrr ⟨z, hrsymm.symm z x hx, hy⟩
  · rintro ⟨hne, hF⟩
    have hprop : IsProperFilter F := isProperFilter_iff_neBot.mpr hne
    refine (@isCauchyFilter_iff_of_cauchyCovers_eq_precoverClosure X p
      (UniformCoverStructure.ofUniformSpace X).uniformCovers rfl F hprop).mpr ?_
    rintro C ⟨s, hs, href⟩
    obtain ⟨t, htF, hts⟩ := hF s hs
    obtain ⟨x, hxt⟩ := hprop htF
    obtain ⟨U, hUC, hUsub⟩ := href (mem_range_self x)
    refine ⟨U, hUC, mem_of_superset htF (Subset.trans (fun y hyt => ?_) hUsub)⟩
    exact hts ⟨hxt, hyt⟩

/-- Wrapper form of `isCauchyFilter_ofUniformSpace_iff_cauchy` on `UniformCover X`. -/
@[simp]
theorem UniformCover.isCauchyFilter_iff_cauchy {X : Type u} [UniformSpace X]
    {F : Filter (UniformCover X)} :
    IsCauchyFilter F ↔ Cauchy F :=
  @isCauchyFilter_ofUniformSpace_iff_cauchy X _ F

/-- On a (pseudo)metric space `X` equipped with `CoverSpace.ofPseudoMetric X`, a proper filter `F`
is Cauchy if and only if for every `ε > 0` it contains an open ball of radius `ε`. -/
theorem isCauchyFilter_ofPseudoMetric_iff_ball {X : Type u} [PseudoMetricSpace X] {F : Filter X}
    (hF : IsProperFilter F) :
    @IsCauchyFilter X (CoverSpace.ofPseudoMetric X).toPrecoverSpace F ↔
      ∀ ε > (0 : ℝ), ∃ x : X, Metric.ball x ε ∈ F := by
  let p : PrecoverSpace X := (CoverSpace.ofPseudoMetric X).toPrecoverSpace
  rw [@isCauchyFilter_iff_of_cauchyCovers_eq_precoverClosure X p
    (UniformCoverStructure.ofPseudoMetricSpace X).uniformCovers rfl F hF]
  constructor
  · intro h ε hε
    let C : Set (Set X) := Set.range fun x : X => Metric.ball x ε
    obtain ⟨U, ⟨x, rfl⟩, hUF⟩ := h C ⟨ε, hε, Refines.refl C⟩
    exact ⟨x, hUF⟩
  · rintro h C ⟨ε, hε, href⟩
    obtain ⟨x, hxF⟩ := h ε hε
    obtain ⟨U, hUC, hUsub⟩ := href (mem_range_self x)
    exact ⟨U, hUC, mem_of_superset hxF hUsub⟩

/-- Full open-ball characterization of Cauchy filters for `CoverSpace.ofPseudoMetric X`. -/
theorem isCauchyFilter_ofPseudoMetric_iff {X : Type u} [PseudoMetricSpace X] {F : Filter X} :
    @IsCauchyFilter X (CoverSpace.ofPseudoMetric X).toPrecoverSpace F ↔
      IsProperFilter F ∧ ∀ ε > (0 : ℝ), ∃ x : X, Metric.ball x ε ∈ F :=
  ⟨fun h => ⟨h.1, (isCauchyFilter_ofPseudoMetric_iff_ball h.1).mp h⟩,
    fun ⟨hF, h⟩ => (isCauchyFilter_ofPseudoMetric_iff_ball hF).mpr h⟩

/-- On `CoverSpace.ofPseudoMetric X`, Cauchy filters coincide with Mathlib's `Cauchy` filters. -/
theorem isCauchyFilter_ofPseudoMetric_iff_cauchy {X : Type u} [PseudoMetricSpace X]
    {F : Filter X} :
    @IsCauchyFilter X (CoverSpace.ofPseudoMetric X).toPrecoverSpace F ↔ Cauchy F := by
  rw [CoverSpace.ofPseudoMetric_eq_ofUniformSpace, isCauchyFilter_ofUniformSpace_iff_cauchy]

/-- On `MetricCover X`, a proper filter is Cauchy if and only if it contains an `ε`-ball for every
`ε > 0`. -/
theorem MetricCover.isCauchyFilter_iff_ball {X : Type u} [PseudoMetricSpace X]
    {F : Filter (MetricCover X)} (hF : IsProperFilter F) :
    IsCauchyFilter F ↔ ∀ ε > (0 : ℝ), ∃ x : MetricCover X, Metric.ball x ε ∈ F :=
  @isCauchyFilter_ofPseudoMetric_iff_ball X _ F hF

/-- On `MetricCover X`, Cauchy filters coincide with Mathlib's `Cauchy` filters. -/
@[simp]
theorem MetricCover.isCauchyFilter_iff_cauchy {X : Type u} [PseudoMetricSpace X]
    {F : Filter (MetricCover X)} :
    IsCauchyFilter F ↔ Cauchy F :=
  @isCauchyFilter_ofPseudoMetric_iff_cauchy X _ F

/-! ### Cauchy maps and continuity -/

/-- A function `f : X → Y` between precover spaces is a Cauchy map if pushing forward along `f`
preserves Cauchy filters. -/
def IsCauchyMap {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    (f : X → Y) : Prop :=
  ∀ ⦃F : Filter X⦄, IsCauchyFilter F → IsCauchyFilter (Filter.map f F)

/-- Definitional equality for `IsCauchyMap`. -/
theorem isCauchyMap_def {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    (f : X → Y) :
    IsCauchyMap f = (∀ ⦃F : Filter X⦄, IsCauchyFilter F → IsCauchyFilter (Filter.map f F)) := rfl

/-- Unfolding equivalence for `IsCauchyMap`. -/
theorem isCauchyMap_iff {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    {f : X → Y} :
    IsCauchyMap f ↔ ∀ F : Filter X, IsCauchyFilter F → IsCauchyFilter (Filter.map f F) := Iff.rfl

/-- Applying a Cauchy map to a Cauchy filter yields a Cauchy filter. -/
theorem IsCauchyMap.map {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    {f : X → Y} (hf : IsCauchyMap f) {F : Filter X} (hF : IsCauchyFilter F) :
    IsCauchyFilter (Filter.map f F) := hf hF

/-- The identity map on any precover space is a Cauchy map. -/
@[simp]
theorem isCauchyMap_id (X : Type u) [PrecoverSpace X] : IsCauchyMap (id : X → X) := by
  intro F hF
  rwa [Filter.map_id]

/-- Lambda form of `isCauchyMap_id`. -/
@[simp]
theorem isCauchyMap_id' (X : Type u) [PrecoverSpace X] : IsCauchyMap (fun x : X => x) :=
  isCauchyMap_id X

/-- Cauchy maps are closed under composition. -/
theorem IsCauchyMap.comp {X : Type u} {Y : Type v} {Z : Type w}
    [PrecoverSpace X] [PrecoverSpace Y] [PrecoverSpace Z]
    {g : Y → Z} {f : X → Y} (hg : IsCauchyMap g) (hf : IsCauchyMap f) :
    IsCauchyMap (g ∘ f) := by
  intro F hF
  rw [← Filter.map_map]
  exact hg (hf hF)

/-- Every map whose preimage functor preserves Cauchy covers is a Cauchy map. -/
theorem isCauchyMap_of_preimage_cauchyCover {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] {f : X → Y}
    (hf : ∀ ⦃D : Set (Set Y)⦄, IsCauchyCover D → IsCauchyCover ((fun V => f ⁻¹' V) '' D)) :
    IsCauchyMap f := by
  intro F hF
  refine ⟨hF.isProperFilter.map f, fun D hD => ?_⟩
  obtain ⟨U, ⟨V, hVD, rfl⟩, hUF⟩ := hF.exists_mem_of_isCauchyCover (hf hD)
  exact ⟨V, hVD, mem_map.mpr hUF⟩

/-- Every Cauchy map between cover spaces is continuous with respect to the induced topologies
$S(X)$ and $S(Y)$. -/
theorem IsCauchyMap.continuous {X : Type u} {Y : Type v} [CoverSpace X] [CoverSpace Y]
    {f : X → Y} (hf : IsCauchyMap f) :
    @Continuous X Y (CoverSpace.toTopologicalSpace X) (CoverSpace.toTopologicalSpace Y) f := by
  let tx : TopologicalSpace X := CoverSpace.toTopologicalSpace X
  let ty : TopologicalSpace Y := CoverSpace.toTopologicalSpace Y
  rw [@continuous_def X Y tx ty]
  intro U hUopen
  rw [isOpen_toTopologicalSpace_iff] at hUopen ⊢
  rw [isCoverOpen_def] at hUopen ⊢
  intro x hfx
  have hcov : IsCauchyCover {V : Set Y | f x ∈ V → V ⊆ U} :=
    isCoverNhds_iff.mp (hUopen (f x) hfx)
  obtain ⟨V, hVU, hVmap⟩ := (hf (isCauchyFilter_coverNhdsFilter x)).exists_mem_of_isCauchyCover hcov
  have hxV : IsCoverNhds x (f ⁻¹' V) := mem_coverNhdsFilter_iff.mp (mem_map.mp hVmap)
  exact hxV.mono (preimage_mono (hVU hxV.mem))

/-- Wrapper form of `IsCauchyMap.continuous` on `CoverTop`. -/
theorem IsCauchyMap.continuous_coverTop {X : Type u} {Y : Type v} [CoverSpace X] [CoverSpace Y]
    {f : CoverTop X → CoverTop Y} (hf : IsCauchyMap f) : Continuous f :=
  IsCauchyMap.continuous (X := X) (Y := Y) hf

/-! ### Equivalence of Cauchy filters and regular Cauchy filters -/

/-- Two filters `F` and `G` on a precover space `X` are Cauchy-equivalent if every Cauchy cover
contains a set belonging to both `F` and `G`. -/
def CauchyFilterEquiv {X : Type u} [PrecoverSpace X] (F G : Filter X) : Prop :=
  ∀ ⦃C : Set (Set X)⦄, IsCauchyCover C → ∃ U ∈ C, U ∈ F ∧ U ∈ G

/-- Definitional equality for `CauchyFilterEquiv`. -/
theorem cauchyFilterEquiv_def {X : Type u} [PrecoverSpace X] (F G : Filter X) :
    CauchyFilterEquiv F G = (∀ ⦃C : Set (Set X)⦄, IsCauchyCover C → ∃ U ∈ C, U ∈ F ∧ U ∈ G) := rfl

/-- Unfolding equivalence for `CauchyFilterEquiv`. -/
theorem cauchyFilterEquiv_iff {X : Type u} [PrecoverSpace X] {F G : Filter X} :
    CauchyFilterEquiv F G ↔ ∀ C : Set (Set X), IsCauchyCover C → ∃ U ∈ C, U ∈ F ∧ U ∈ G := Iff.rfl

/-- `CauchyFilterEquiv F G` is equivalent to `SatisfiesCauchyCondition (F ⊔ G)` (where
`(F ⊔ G).sets = F.sets ∩ G.sets`). -/
theorem cauchyFilterEquiv_iff_satisfiesCauchyCondition_sup {X : Type u} [PrecoverSpace X]
    {F G : Filter X} :
    CauchyFilterEquiv F G ↔ SatisfiesCauchyCondition (F ⊔ G) := Iff.rfl

/-- When `F` is a proper filter, `CauchyFilterEquiv F G` holds if and only if the filter
intersection `F ⊔ G` (whose member sets are `F.sets ∩ G.sets`) is a Cauchy filter. -/
theorem cauchyFilterEquiv_iff_isCauchyFilter_sup_of_isProperFilter {X : Type u} [PrecoverSpace X]
    {F G : Filter X} (hF : IsProperFilter F) :
    CauchyFilterEquiv F G ↔ IsCauchyFilter (F ⊔ G) :=
  ⟨fun h => ⟨hF.mono_sets inter_subset_left, h⟩, fun h => h.2⟩

/-- Two Cauchy filters `F` and `G` are equivalent if and only if their filter intersection `F ⊔ G`
is a Cauchy filter. -/
theorem cauchyFilterEquiv_iff_isCauchyFilter_sup {X : Type u} [PrecoverSpace X]
    {F G : Filter X} (hF : IsCauchyFilter F) :
    CauchyFilterEquiv F G ↔ IsCauchyFilter (F ⊔ G) :=
  cauchyFilterEquiv_iff_isCauchyFilter_sup_of_isProperFilter hF.isProperFilter

/-- `CauchyFilterEquiv` is symmetric. -/
theorem CauchyFilterEquiv.symm {X : Type u} [PrecoverSpace X] {F G : Filter X}
    (h : CauchyFilterEquiv F G) : CauchyFilterEquiv G F := by
  intro C hC
  obtain ⟨U, hUC, hUF, hUG⟩ := h hC
  exact ⟨U, hUC, hUG, hUF⟩

/-- Symmetry equivalence for `CauchyFilterEquiv`. -/
theorem cauchyFilterEquiv_comm {X : Type u} [PrecoverSpace X] {F G : Filter X} :
    CauchyFilterEquiv F G ↔ CauchyFilterEquiv G F :=
  ⟨CauchyFilterEquiv.symm, CauchyFilterEquiv.symm⟩

/-- Any filter satisfying the Cauchy condition is Cauchy-equivalent to itself. -/
theorem SatisfiesCauchyCondition.cauchyFilterEquiv_refl {X : Type u} [PrecoverSpace X]
    {F : Filter X} (hF : SatisfiesCauchyCondition F) : CauchyFilterEquiv F F := by
  intro C hC
  obtain ⟨U, hUC, hUF⟩ := hF hC
  exact ⟨U, hUC, hUF, hUF⟩

/-- Every Cauchy filter is equivalent to itself. -/
theorem IsCauchyFilter.cauchyFilterEquiv_refl {X : Type u} [PrecoverSpace X]
    {F : Filter X} (hF : IsCauchyFilter F) : CauchyFilterEquiv F F :=
  hF.satisfiesCauchyCondition.cauchyFilterEquiv_refl

/-- If `F` is a Cauchy filter and `F.sets ⊆ G.sets` (i.e. `G ≤ F` in Mathlib's `Filter` order), then
`F` and `G` are Cauchy-equivalent. -/
theorem cauchyFilterEquiv_of_sets_subset_left {X : Type u} [PrecoverSpace X]
    {F G : Filter X} (hF : IsCauchyFilter F) (hFG : F.sets ⊆ G.sets) :
    CauchyFilterEquiv F G := by
  intro C hC
  obtain ⟨U, hUC, hUF⟩ := hF.exists_mem_of_isCauchyCover hC
  exact ⟨U, hUC, hUF, hFG hUF⟩

/-- If `G` is a Cauchy filter and `G.sets ⊆ F.sets` (i.e. `F ≤ G` in Mathlib's `Filter` order), then
`F` and `G` are Cauchy-equivalent. -/
theorem cauchyFilterEquiv_of_sets_subset_right {X : Type u} [PrecoverSpace X]
    {F G : Filter X} (hG : IsCauchyFilter G) (hGF : G.sets ⊆ F.sets) :
    CauchyFilterEquiv F G :=
  (cauchyFilterEquiv_of_sets_subset_left hG hGF).symm

/-- Every Cauchy map preserves Cauchy equivalence of filters. -/
theorem IsCauchyMap.cauchyFilterEquiv {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] {f : X → Y} (hf : IsCauchyMap f)
    {F G : Filter X} (hF : IsCauchyFilter F) (hFG : CauchyFilterEquiv F G) :
    CauchyFilterEquiv (Filter.map f F) (Filter.map f G) := by
  rw [cauchyFilterEquiv_iff_isCauchyFilter_sup (hf hF), ← Filter.map_sup]
  exact hf ((cauchyFilterEquiv_iff_isCauchyFilter_sup hF).mp hFG)

/-- Transfer of membership along `CoverRatherBelow` across equivalent filters: if `F` is proper, `F`
and `G` are Cauchy-equivalent, `CoverRatherBelow V U`, and `V ∈ F`, then `U ∈ G`. -/
theorem CauchyFilterEquiv.mem_of_coverRatherBelow {X : Type u} [PrecoverSpace X]
    {F G : Filter X} (hF : IsProperFilter F) (hFG : CauchyFilterEquiv F G)
    {V U : Set X} (hVU : CoverRatherBelow V U) (hVF : V ∈ F) : U ∈ G := by
  obtain ⟨W, hWimp, hWF, hWG⟩ := hFG (coverRatherBelow_iff.mp hVU)
  have hover : SetsOverlap W V := setsOverlap_def W V ▸ hF (inter_mem hWF hVF)
  exact mem_of_superset hWG (hWimp hover)

/-- Transitivity of `CauchyFilterEquiv` in a cover space `X` through any proper middle filter
`G`. -/
theorem CauchyFilterEquiv.trans {X : Type u} [CoverSpace X] {F G H : Filter X}
    (hFG : CauchyFilterEquiv F G) (hG : IsProperFilter G) (hGH : CauchyFilterEquiv G H) :
    CauchyFilterEquiv F H := by
  intro C hC
  obtain ⟨V, ⟨U, hUC, hVU⟩, hVF, hVG⟩ := hFG hC.ratherBelow
  exact ⟨U, hUC, mem_of_superset hVF hVU.subset, hGH.mem_of_coverRatherBelow hG hVU hVG⟩

/-- Bundled Cauchy filter on a precover space `X`. -/
@[ext]
structure CauchyFilter (X : Type u) [PrecoverSpace X] where
  /-- The underlying filter on `X`. -/
  toFilter : Filter X
  /-- Proof that `toFilter` is a Cauchy filter. -/
  isCauchyFilter' : IsCauchyFilter toFilter

instance (X : Type u) [PrecoverSpace X] : SetLike (CauchyFilter X) (Set X) where
  coe F := F.toFilter.sets
  coe_injective _ _ h := CauchyFilter.ext (Filter.sets_injective h)

/-- Membership in `F.toFilter` coincides with `SetLike` membership in `F`. -/
@[simp]
theorem CauchyFilter.mem_toFilter_iff {X : Type u} [PrecoverSpace X] {F : CauchyFilter X}
    {U : Set X} : U ∈ F.toFilter ↔ U ∈ F := Iff.rfl

/-- Membership in `CauchyFilter.mk` unfolds to membership in the underlying filter. -/
@[simp]
theorem CauchyFilter.mem_mk {X : Type u} [PrecoverSpace X] {F : Filter X}
    {hF : IsCauchyFilter F} {U : Set X} :
    U ∈ (⟨F, hF⟩ : CauchyFilter X) ↔ U ∈ F := Iff.rfl

/-- Every bundled `CauchyFilter` satisfies `IsCauchyFilter`. -/
theorem CauchyFilter.isCauchyFilter {X : Type u} [PrecoverSpace X] (F : CauchyFilter X) :
    IsCauchyFilter F.toFilter := F.isCauchyFilter'

/-- Every bundled `CauchyFilter` is proper. -/
theorem CauchyFilter.isProperFilter {X : Type u} [PrecoverSpace X] (F : CauchyFilter X) :
    IsProperFilter F.toFilter := F.isCauchyFilter'.isProperFilter

/-- Every bundled `CauchyFilter` is `NeBot`. -/
theorem CauchyFilter.neBot {X : Type u} [PrecoverSpace X] (F : CauchyFilter X) :
    F.toFilter.NeBot := F.isCauchyFilter'.neBot

/-- Bundled neighborhood Cauchy filter $x^\wedge$ of a point `x` in a cover space `X`. -/
def CauchyFilter.ofPoint {X : Type u} [CoverSpace X] (x : X) : CauchyFilter X :=
  ⟨coverNhdsFilter x, isCauchyFilter_coverNhdsFilter x⟩

/-- Underlying filter of `CauchyFilter.ofPoint`. -/
@[simp]
theorem CauchyFilter.toFilter_ofPoint {X : Type u} [CoverSpace X] (x : X) :
    (CauchyFilter.ofPoint x).toFilter = coverNhdsFilter x := rfl

/-- Membership in `CauchyFilter.ofPoint x` is equivalent to `IsCoverNhds x`. -/
@[simp]
theorem CauchyFilter.mem_ofPoint_iff {X : Type u} [CoverSpace X] {x : X} {U : Set X} :
    U ∈ CauchyFilter.ofPoint x ↔ IsCoverNhds x U := Iff.rfl

/-- Pushforward of a bundled `CauchyFilter` along a Cauchy map. -/
def CauchyFilter.map {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    {f : X → Y} (hf : IsCauchyMap f) (F : CauchyFilter X) : CauchyFilter Y :=
  ⟨Filter.map f F.toFilter, hf F.isCauchyFilter⟩

/-- Membership in `CauchyFilter.map hf F`. -/
@[simp]
theorem CauchyFilter.mem_map_iff {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    {f : X → Y} {hf : IsCauchyMap f} {F : CauchyFilter X} {V : Set Y} :
    V ∈ F.map hf ↔ f ⁻¹' V ∈ F := Iff.rfl

/-- Bundled version of the rather-below transfer lemma for equivalent Cauchy filters. -/
theorem CauchyFilter.mem_of_coverRatherBelow {X : Type u} [PrecoverSpace X]
    {F G : CauchyFilter X} (hFG : CauchyFilterEquiv F.toFilter G.toFilter)
    {V U : Set X} (hVU : CoverRatherBelow V U) (hVF : V ∈ F) : U ∈ G :=
  hFG.mem_of_coverRatherBelow F.isProperFilter hVU hVF

/-- Equivalence of Cauchy filters forms a `Setoid` on `CauchyFilter X` in any cover space `X`. -/
instance CauchyFilter.instSetoid (X : Type u) [CoverSpace X] : Setoid (CauchyFilter X) where
  r F G := CauchyFilterEquiv F.toFilter G.toFilter
  iseqv :=
    { refl := fun F => F.isCauchyFilter.cauchyFilterEquiv_refl
      symm := fun h => h.symm
      trans := fun {_ G _} hFG hGH => hFG.trans G.isProperFilter hGH }

/-- Unfolding characterization of `≈` on `CauchyFilter X`. -/
theorem CauchyFilter.equiv_iff {X : Type u} [CoverSpace X] {F G : CauchyFilter X} :
    F ≈ G ↔ CauchyFilterEquiv F.toFilter G.toFilter := Iff.rfl

/-- A Cauchy filter `F` on a precover space `X` is regular if every member `U ∈ F` admits a member
`V ∈ F` that is rather below `U`. -/
def IsRegularCauchyFilter {X : Type u} [PrecoverSpace X] (F : Filter X) : Prop :=
  IsCauchyFilter F ∧ ∀ ⦃U : Set X⦄, U ∈ F → ∃ V ∈ F, CoverRatherBelow V U

/-- Definitional equality for `IsRegularCauchyFilter`. -/
theorem isRegularCauchyFilter_def {X : Type u} [PrecoverSpace X] (F : Filter X) :
    IsRegularCauchyFilter F =
      (IsCauchyFilter F ∧ ∀ ⦃U : Set X⦄, U ∈ F → ∃ V ∈ F, CoverRatherBelow V U) := rfl

/-- Unfolding equivalence for `IsRegularCauchyFilter`. -/
theorem isRegularCauchyFilter_iff {X : Type u} [PrecoverSpace X] {F : Filter X} :
    IsRegularCauchyFilter F ↔
      IsCauchyFilter F ∧ ∀ U ∈ F, ∃ V ∈ F, CoverRatherBelow V U := Iff.rfl

/-- Every regular Cauchy filter is a Cauchy filter. -/
theorem IsRegularCauchyFilter.isCauchyFilter {X : Type u} [PrecoverSpace X] {F : Filter X}
    (hF : IsRegularCauchyFilter F) : IsCauchyFilter F := hF.1

/-- Every regular Cauchy filter is proper. -/
theorem IsRegularCauchyFilter.isProperFilter {X : Type u} [PrecoverSpace X] {F : Filter X}
    (hF : IsRegularCauchyFilter F) : IsProperFilter F := hF.1.isProperFilter

/-- Every regular Cauchy filter is `NeBot`. -/
theorem IsRegularCauchyFilter.neBot {X : Type u} [PrecoverSpace X] {F : Filter X}
    (hF : IsRegularCauchyFilter F) : F.NeBot := hF.1.neBot

/-- Regularity interpolation for a regular Cauchy filter. -/
theorem IsRegularCauchyFilter.exists_coverRatherBelow {X : Type u} [PrecoverSpace X] {F : Filter X}
    (hF : IsRegularCauchyFilter F) {U : Set X} (hU : U ∈ F) :
    ∃ V ∈ F, CoverRatherBelow V U := hF.2 hU

/-- For every point `x` in a cover space `X`, the neighborhood filter `coverNhdsFilter x` is a
regular Cauchy filter. -/
theorem isRegularCauchyFilter_coverNhdsFilter {X : Type u} [CoverSpace X] (x : X) :
    IsRegularCauchyFilter (coverNhdsFilter x) :=
  ⟨isCauchyFilter_coverNhdsFilter x, fun _ hU => hU.exists_coverRatherBelow⟩

/-- Minimality of regular Cauchy filters under set inclusion: if `F` is a regular Cauchy filter and
`F` is Cauchy-equivalent to `G`, then `F.sets ⊆ G.sets`. -/
theorem IsRegularCauchyFilter.sets_subset_of_cauchyFilterEquiv {X : Type u} [PrecoverSpace X]
    {F G : Filter X} (hF : IsRegularCauchyFilter F) (hFG : CauchyFilterEquiv F G) :
    F.sets ⊆ G.sets := by
  intro U hU
  obtain ⟨V, hVF, hVU⟩ := hF.exists_coverRatherBelow hU
  exact hFG.mem_of_coverRatherBelow hF.isProperFilter hVU hVF

/-- `Filter` order version of `IsRegularCauchyFilter.sets_subset_of_cauchyFilterEquiv` (`G ≤ F`
means `F.sets ⊆ G.sets`). -/
theorem IsRegularCauchyFilter.ge_of_cauchyFilterEquiv {X : Type u} [PrecoverSpace X]
    {F G : Filter X} (hF : IsRegularCauchyFilter F) (hFG : CauchyFilterEquiv F G) :
    G ≤ F :=
  hF.sets_subset_of_cauchyFilterEquiv hFG

/-- Any two equivalent regular Cauchy filters are equal. -/
theorem IsRegularCauchyFilter.eq_of_cauchyFilterEquiv {X : Type u} [PrecoverSpace X]
    {F G : Filter X} (hF : IsRegularCauchyFilter F) (hG : IsRegularCauchyFilter G)
    (hFG : CauchyFilterEquiv F G) : F = G :=
  Filter.ext <| Set.ext_iff.mp <| Subset.antisymm
    (hF.sets_subset_of_cauchyFilterEquiv hFG)
    (hG.sets_subset_of_cauchyFilterEquiv hFG.symm)

/-- The intersection of all Cauchy subfilters of `F` (`G.sets ⊆ F.sets`). When `F` is a Cauchy
filter in a cover space, this is the unique regular Cauchy filter equivalent to `F`. -/
def regularizeCauchyFilter {X : Type u} [PrecoverSpace X] (F : Filter X) : Filter X where
  sets := {U : Set X | ∀ G : Filter X, IsCauchyFilter G → G.sets ⊆ F.sets → U ∈ G}
  univ_sets _ _ _ := univ_mem
  sets_of_superset hU hUV G hG hGF := mem_of_superset (hU G hG hGF) hUV
  inter_sets hU hV G hG hGF := inter_mem (hU G hG hGF) (hV G hG hGF)

/-- Underlying member sets of `regularizeCauchyFilter F`. -/
theorem regularizeCauchyFilter_sets {X : Type u} [PrecoverSpace X] (F : Filter X) :
    (regularizeCauchyFilter F).sets =
      {U : Set X | ∀ G : Filter X, IsCauchyFilter G → G.sets ⊆ F.sets → U ∈ G} := rfl

/-- Membership characterization for `regularizeCauchyFilter F`. -/
@[simp, grind =]
theorem mem_regularizeCauchyFilter_iff {X : Type u} [PrecoverSpace X] {F : Filter X}
    {U : Set X} :
    U ∈ regularizeCauchyFilter F ↔
      ∀ G : Filter X, IsCauchyFilter G → G.sets ⊆ F.sets → U ∈ G := Iff.rfl

/-- Expression of `regularizeCauchyFilter F` as the `Filter` supremum (set-theoretic intersection)
over all Cauchy subfilters of `F`. -/
theorem regularizeCauchyFilter_eq_biSup {X : Type u} [PrecoverSpace X] (F : Filter X) :
    regularizeCauchyFilter F =
      ⨆ (G : Filter X) (_ : IsCauchyFilter G ∧ G.sets ⊆ F.sets), G := by
  ext U
  simp [mem_iSup]

/-- If `F` is a Cauchy filter, `(regularizeCauchyFilter F).sets ⊆ F.sets`. -/
theorem regularizeCauchyFilter_sets_subset {X : Type u} [PrecoverSpace X] {F : Filter X}
    (hF : IsCauchyFilter F) : (regularizeCauchyFilter F).sets ⊆ F.sets :=
  fun _ hU => hU F hF Subset.rfl

/-- If `F` is a Cauchy filter, `regularizeCauchyFilter F` is a proper filter. -/
theorem isProperFilter_regularizeCauchyFilter {X : Type u} [PrecoverSpace X] {F : Filter X}
    (hF : IsCauchyFilter F) : IsProperFilter (regularizeCauchyFilter F) :=
  hF.isProperFilter.mono_sets (regularizeCauchyFilter_sets_subset hF)

/-- In a cover space, `regularizeCauchyFilter F` is a Cauchy filter whenever `F` is a Cauchy
filter. -/
theorem isCauchyFilter_regularizeCauchyFilter {X : Type u} [CoverSpace X] {F : Filter X}
    (hF : IsCauchyFilter F) : IsCauchyFilter (regularizeCauchyFilter F) := by
  refine ⟨isProperFilter_regularizeCauchyFilter hF, fun C hC => ?_⟩
  obtain ⟨V, ⟨U, hUC, hVU⟩, hVF⟩ := hF.exists_mem_of_isCauchyCover hC.ratherBelow
  refine ⟨U, hUC, fun G hG hGF => ?_⟩
  exact (cauchyFilterEquiv_of_sets_subset_right hG hGF).mem_of_coverRatherBelow
    hF.isProperFilter hVU hVF

/-- In a cover space, `regularizeCauchyFilter F` is Cauchy-equivalent to `F` whenever `F` is a
Cauchy filter. -/
theorem cauchyFilterEquiv_regularizeCauchyFilter {X : Type u} [CoverSpace X] {F : Filter X}
    (hF : IsCauchyFilter F) : CauchyFilterEquiv (regularizeCauchyFilter F) F :=
  cauchyFilterEquiv_of_sets_subset_left (isCauchyFilter_regularizeCauchyFilter hF)
    (regularizeCauchyFilter_sets_subset hF)

/-- Auxiliary double-shrunk Cauchy subfilter `{U | ∃ W ∈ F, ∃ V, W ≺ V ∧ V ≺ U}` used to prove
regularity of `regularizeCauchyFilter F`. -/
private def doubleShrinkFilter {X : Type u} [PrecoverSpace X] (F : Filter X) : Filter X where
  sets := {U : Set X | ∃ W ∈ F, ∃ V : Set X, CoverRatherBelow W V ∧ CoverRatherBelow V U}
  univ_sets := ⟨Set.univ, univ_mem, Set.univ,
    CoverRatherBelow.univ_right _, CoverRatherBelow.univ_right _⟩
  sets_of_superset := by
    rintro U U' ⟨W, hWF, V, hWV, hVU⟩ hUU'
    exact ⟨W, hWF, V, hWV, hVU.mono_right hUU'⟩
  inter_sets := by
    rintro U₁ U₂ ⟨W₁, hW₁, V₁, hWV₁, hVU₁⟩ ⟨W₂, hW₂, V₂, hWV₂, hVU₂⟩
    exact ⟨W₁ ∩ W₂, inter_mem hW₁ hW₂, V₁ ∩ V₂, hWV₁.inter hWV₂, hVU₁.inter hVU₂⟩

private theorem doubleShrinkFilter_sets_subset {X : Type u} [PrecoverSpace X] (F : Filter X) :
    (doubleShrinkFilter F).sets ⊆ F.sets := by
  rintro U ⟨W, hWF, V, hWV, hVU⟩
  exact mem_of_superset hWF (hWV.subset.trans hVU.subset)

private theorem isCauchyFilter_doubleShrinkFilter {X : Type u} [CoverSpace X] {F : Filter X}
    (hF : IsCauchyFilter F) : IsCauchyFilter (doubleShrinkFilter F) := by
  refine ⟨hF.isProperFilter.mono_sets (doubleShrinkFilter_sets_subset F), fun C hC => ?_⟩
  obtain ⟨W, ⟨V, ⟨U, hUC, hVU⟩, hWV⟩, hWF⟩ :=
    hF.exists_mem_of_isCauchyCover hC.ratherBelow.ratherBelow
  exact ⟨U, hUC, W, hWF, V, hWV, hVU⟩

/-- In a cover space, the intersection `regularizeCauchyFilter F` of all Cauchy subfilters of any
Cauchy filter `F` is a regular Cauchy filter. -/
theorem isRegularCauchyFilter_regularizeCauchyFilter {X : Type u} [CoverSpace X] {F : Filter X}
    (hF : IsCauchyFilter F) : IsRegularCauchyFilter (regularizeCauchyFilter F) := by
  refine ⟨isCauchyFilter_regularizeCauchyFilter hF, fun U hUM => ?_⟩
  obtain ⟨W, hWF, V, hWV, hVU⟩ :=
    hUM (doubleShrinkFilter F) (isCauchyFilter_doubleShrinkFilter hF)
      (doubleShrinkFilter_sets_subset F)
  have hVM : V ∈ regularizeCauchyFilter F :=
    (cauchyFilterEquiv_regularizeCauchyFilter hF).symm.mem_of_coverRatherBelow
      hF.isProperFilter hWV hWF
  exact ⟨V, hVM, hVU⟩

/-- Explicit characterization of members of `regularizeCauchyFilter F` for any Cauchy filter `F` in
a cover space: `U ∈ regularizeCauchyFilter F ↔ ∃ V ∈ F, CoverRatherBelow V U`. -/
theorem mem_regularizeCauchyFilter_iff_exists_coverRatherBelow {X : Type u} [CoverSpace X]
    {F : Filter X} (hF : IsCauchyFilter F) {U : Set X} :
    U ∈ regularizeCauchyFilter F ↔ ∃ V ∈ F, CoverRatherBelow V U := by
  constructor
  · intro hU
    obtain ⟨V, hVM, hVU⟩ :=
      (isRegularCauchyFilter_regularizeCauchyFilter hF).exists_coverRatherBelow hU
    exact ⟨V, regularizeCauchyFilter_sets_subset hF hVM, hVU⟩
  · rintro ⟨V, hVF, hVU⟩
    exact (cauchyFilterEquiv_regularizeCauchyFilter hF).symm.mem_of_coverRatherBelow
      hF.isProperFilter hVU hVF

/-- `regularizeCauchyFilter F` is the unique regular Cauchy filter equivalent to `F`. -/
theorem eq_regularizeCauchyFilter_of_isRegularCauchyFilter {X : Type u} [CoverSpace X]
    {F G : Filter X} (hF : IsCauchyFilter F) (hG : IsRegularCauchyFilter G)
    (hGF : CauchyFilterEquiv G F) : G = regularizeCauchyFilter F :=
  hG.eq_of_cauchyFilterEquiv (isRegularCauchyFilter_regularizeCauchyFilter hF)
    (hGF.trans hF.isProperFilter (cauchyFilterEquiv_regularizeCauchyFilter hF).symm)

/-- Existence and uniqueness of a regular Cauchy filter equivalent to any Cauchy filter `F` in a
cover space `X`. -/
theorem existsUnique_regularCauchyFilter_equiv {X : Type u} [CoverSpace X] {F : Filter X}
    (hF : IsCauchyFilter F) :
    ∃! G : Filter X, IsRegularCauchyFilter G ∧ CauchyFilterEquiv G F :=
  ⟨regularizeCauchyFilter F,
    ⟨isRegularCauchyFilter_regularizeCauchyFilter hF, cauchyFilterEquiv_regularizeCauchyFilter hF⟩,
    fun _ ⟨hG, hGF⟩ => eq_regularizeCauchyFilter_of_isRegularCauchyFilter hF hG hGF⟩

/-- Regularizing an already regular Cauchy filter leaves it unchanged. -/
theorem IsRegularCauchyFilter.regularizeCauchyFilter_eq {X : Type u} [CoverSpace X]
    {F : Filter X} (hF : IsRegularCauchyFilter F) : regularizeCauchyFilter F = F :=
  (eq_regularizeCauchyFilter_of_isRegularCauchyFilter hF.isCauchyFilter hF
    hF.isCauchyFilter.cauchyFilterEquiv_refl).symm

/-- Bundled regular Cauchy filter on a precover space `X`. -/
@[ext]
structure RegularCauchyFilter (X : Type u) [PrecoverSpace X] where
  /-- The underlying filter on `X`. -/
  toFilter : Filter X
  /-- Proof that `toFilter` is a regular Cauchy filter. -/
  isRegularCauchyFilter' : IsRegularCauchyFilter toFilter

instance (X : Type u) [PrecoverSpace X] : SetLike (RegularCauchyFilter X) (Set X) where
  coe F := F.toFilter.sets
  coe_injective _ _ h := RegularCauchyFilter.ext (Filter.sets_injective h)

/-- Membership in `F.toFilter` coincides with `SetLike` membership in `F`. -/
@[simp]
theorem RegularCauchyFilter.mem_toFilter_iff {X : Type u} [PrecoverSpace X]
    {F : RegularCauchyFilter X} {U : Set X} : U ∈ F.toFilter ↔ U ∈ F := Iff.rfl

/-- Membership in `RegularCauchyFilter.mk` unfolds to membership in the underlying filter. -/
@[simp]
theorem RegularCauchyFilter.mem_mk {X : Type u} [PrecoverSpace X] {F : Filter X}
    {hF : IsRegularCauchyFilter F} {U : Set X} :
    U ∈ (⟨F, hF⟩ : RegularCauchyFilter X) ↔ U ∈ F := Iff.rfl

/-- Every bundled `RegularCauchyFilter` satisfies `IsRegularCauchyFilter`. -/
theorem RegularCauchyFilter.isRegularCauchyFilter {X : Type u} [PrecoverSpace X]
    (F : RegularCauchyFilter X) : IsRegularCauchyFilter F.toFilter := F.isRegularCauchyFilter'

/-- Every bundled `RegularCauchyFilter` satisfies `IsCauchyFilter`. -/
theorem RegularCauchyFilter.isCauchyFilter {X : Type u} [PrecoverSpace X]
    (F : RegularCauchyFilter X) : IsCauchyFilter F.toFilter :=
  F.isRegularCauchyFilter'.isCauchyFilter

/-- Every bundled `RegularCauchyFilter` is proper. -/
theorem RegularCauchyFilter.isProperFilter {X : Type u} [PrecoverSpace X]
    (F : RegularCauchyFilter X) : IsProperFilter F.toFilter :=
  F.isRegularCauchyFilter'.isProperFilter

/-- Underlying bundled `CauchyFilter` of a `RegularCauchyFilter`. -/
def RegularCauchyFilter.toCauchyFilter {X : Type u} [PrecoverSpace X]
    (F : RegularCauchyFilter X) : CauchyFilter X :=
  ⟨F.toFilter, F.isCauchyFilter⟩

/-- `toCauchyFilter` is injective. -/
theorem RegularCauchyFilter.toCauchyFilter_injective (X : Type u) [PrecoverSpace X] :
    Function.Injective (RegularCauchyFilter.toCauchyFilter (X := X)) :=
  fun _ _ h => RegularCauchyFilter.ext (congrArg CauchyFilter.toFilter h)

/-- The regular Cauchy neighborhood filter $x^\wedge$ associated to a point `x` in a cover space
`X`. -/
def RegularCauchyFilter.ofPoint {X : Type u} [CoverSpace X] (x : X) : RegularCauchyFilter X :=
  ⟨coverNhdsFilter x, isRegularCauchyFilter_coverNhdsFilter x⟩

/-- Underlying filter of `RegularCauchyFilter.ofPoint`. -/
@[simp]
theorem RegularCauchyFilter.toFilter_ofPoint {X : Type u} [CoverSpace X] (x : X) :
    (RegularCauchyFilter.ofPoint x).toFilter = coverNhdsFilter x := rfl

/-- Membership in `RegularCauchyFilter.ofPoint x` is equivalent to `IsCoverNhds x`. -/
@[simp]
theorem RegularCauchyFilter.mem_ofPoint_iff {X : Type u} [CoverSpace X] {x : X} {U : Set X} :
    U ∈ RegularCauchyFilter.ofPoint x ↔ IsCoverNhds x U := Iff.rfl

/-- Canonical regularization sending any bundled `CauchyFilter X` to its unique equivalent
`RegularCauchyFilter X`. -/
def CauchyFilter.regularize {X : Type u} [CoverSpace X] (F : CauchyFilter X) :
    RegularCauchyFilter X :=
  ⟨regularizeCauchyFilter F.toFilter, isRegularCauchyFilter_regularizeCauchyFilter F.isCauchyFilter⟩

/-- Underlying filter of `CauchyFilter.regularize`. -/
@[simp]
theorem CauchyFilter.toFilter_regularize {X : Type u} [CoverSpace X] (F : CauchyFilter X) :
    F.regularize.toFilter = regularizeCauchyFilter F.toFilter := rfl

/-- Equivalence between Cauchy filter equivalence classes and bundled regular Cauchy filters. -/
def CauchyFilter.quotientEquivRegularCauchyFilter (X : Type u) [CoverSpace X] :
    Quotient (CauchyFilter.instSetoid X) ≃ RegularCauchyFilter X where
  toFun := Quotient.lift CauchyFilter.regularize fun F G hFG => by
    apply RegularCauchyFilter.ext
    have hrel : CauchyFilterEquiv F.regularize.toFilter G.toFilter :=
      (cauchyFilterEquiv_regularizeCauchyFilter F.isCauchyFilter).trans F.isProperFilter hFG
    exact eq_regularizeCauchyFilter_of_isRegularCauchyFilter G.isCauchyFilter
      F.regularize.isRegularCauchyFilter hrel
  invFun R := Quotient.mk _ R.toCauchyFilter
  left_inv := Quotient.ind fun F => Quotient.sound <|
    cauchyFilterEquiv_regularizeCauchyFilter F.isCauchyFilter
  right_inv R := RegularCauchyFilter.ext R.isRegularCauchyFilter.regularizeCauchyFilter_eq

end Papers.arxiv_2412_20835
