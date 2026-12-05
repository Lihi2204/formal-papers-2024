module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Balcerzak, Tomasz Natkaniec, Piotr
   Szuca, "Point-set games and functions with the hereditary small oscillation property",
   arXiv:2405.15263, https://arxiv.org/abs/2405.15263. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.Perfect
public import Papers.arxiv_2405_15263.DescriptivePrelims
public import Papers.arxiv_2405_15263.Oscillation

import PaperLib.SetTheory.Descriptive.TotallyImperfect
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Order.Zorn
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.CantorScheme
import Mathlib.Topology.MetricSpace.Perfect
import TauCeti.MeasureTheory.Measure.Lebesgue.CantorSet
import TauCeti.Topology.Baire.BaireMeasurableMap

/-!
# Measurable Applications of Hereditary Small Oscillation

This module formalizes the descriptive and measure-theoretic parts of Section 4 ("Applications") of
Marek Balcerzak, Tomasz Natkaniec, and Piotr Szuca, *Point-set games and functions with the
hereditary small oscillation property* (`arXiv:2405.15263v1`), under standard Lean axioms.
Game determinacy and winning-strategy characterizations (Corollaries 4.3–4.5) and intended-domain
witnesses on `ℝ` are formalized in `Papers.«arxiv-2405.15263».MeasurableGames`.

For Polish spaces, we study the three families of large sets introduced in Section 4:
* `perf X`: nonempty perfect subsets of `X`, linked to Marczewski `(s)`-measurable functions;
* `perfPos μ`: perfect subsets of `X` of positive `μ`-measure for a finite atomless Borel measure
  `μ`, linked to `μ`-completion measurable functions (`MeasureTheory.NullMeasurable f μ`);
* `gRes X`: `G_δ` subsets of `X` that are comeager in some nonempty open subset, linked to Baire
  measurable functions (`IsBaireMeasurable f`).

We establish the comeager-continuity equivalence for `IsBaireMeasurable`, the Borel-subset
splitting equivalence between `NullSingletonClass μ` and nonatomicity for finite Borel measures on
Polish spaces, the three continuous-restriction (`HasHCRP`) characterizations, equivalence of
`HasHSOP` and `HasHCRP` for all three families, and set-family density (including the coinitial
self-supporting refinement `selfSupportingPerfPos μ` and concrete counterexamples showing that raw
`perfPos μ` need not satisfy `IsDenseFamily`).

## Main declarations

* `Papers.«arxiv-2405.15263».perf`, `perfPos`, `gRes`, `bairesigma`, `IsBaireMeasurable`,
  `isBaireMeasurable_iff_exists_mem_residual_continuousOn`,
  `nullSingletonClass_iff_forall_measurableSet_exists_subset_measure_lt`: large-set families,
  Baire measurability via comeager continuity, and equivalence of `NullSingletonClass` with
  nonatomicity of finite Borel measures on Polish spaces.
* `Papers.«arxiv-2405.15263».isMarczewskiMeasurable_iff_hasHCRP_perf`,
  `nullMeasurable_iff_hasHCRP_perfPos`, `isBaireMeasurable_iff_hasHCRP_gRes`: continuous
  restriction characterizations of Marczewski, `μ`-completion, and Baire measurability.
* `Papers.«arxiv-2405.15263».HasHSOP.isMarczewskiMeasurable`, `hasHSOP_perf_iff_hasHCRP_perf`,
  `HasHSOP.nullMeasurable`, `hasHSOP_perfPos_iff_hasHCRP_perfPos`,
  `HasHSOP.isBaireMeasurable`, `hasHSOP_gRes_iff_hasHCRP_gRes`: equivalence of `HasHSOP` and
  `HasHCRP` for `perf`, `perfPos`, and `gRes`.
* `Papers.«arxiv-2405.15263».isDenseFamily_perf`, `isDenseFamily_gRes`, `selfSupportingPerfPos`,
  `isDenseFamily_selfSupportingPerfPos`, `perfect_cantorSet`,
  `not_isDenseFamily_perfPos_restrict_real`,
  `exists_isFiniteMeasure_isOpenPosMeasure_not_isDenseFamily_perfPos_real`: density of `perf`,
  `gRes`, and `selfSupportingPerfPos μ`, and failure of `IsDenseFamily` for raw `perfPos μ`.

## Source correspondence

* Large-set families, comeager continuity, nonatomicity, and HCRP characterizations in
  `arXiv:2405.15263v1` (lines 387–400): `perf`, `perfPos`, `gRes`, `bairesigma`,
  `IsBaireMeasurable`, `isBaireMeasurable_iff_exists_mem_residual_continuousOn`,
  `nullSingletonClass_iff_forall_measurableSet_exists_subset_measure_lt`,
  `isMarczewskiMeasurable_iff_hasHCRP_perf`, `nullMeasurable_iff_hasHCRP_perfPos`,
  `isBaireMeasurable_iff_hasHCRP_gRes`.
* Proposition 4.1 (`\label{propa}`, lines 404–442): `HasHSOP.isMarczewskiMeasurable`,
  `hasHSOP_perf_iff_hasHCRP_perf`, `HasHSOP.nullMeasurable`, `hasHSOP_perfPos_iff_hasHCRP_perfPos`,
  `HasHSOP.isBaireMeasurable`, `hasHSOP_gRes_iff_hasHCRP_gRes`.
* Density remark (lines 448–450): `isDenseFamily_perf`, `isDenseFamily_gRes`,
  `selfSupportingPerfPos`, `isDenseFamily_selfSupportingPerfPos`,
  `not_isDenseFamily_perfPos_restrict_real`,
  `exists_isFiniteMeasure_isOpenPosMeasure_not_isDenseFamily_perfPos_real`.
* Corollaries 4.3–4.5 (`\label{c1}`, `\label{c2}`, `\label{c3}`, lines 452–500): formalized in
  `Papers.«arxiv-2405.15263».MeasurableGames`.
-/

public section

namespace Papers.arxiv_2405_15263

open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology ENNReal

/-! ### 1. Large-set families, Baire measurability, and HCRP characterizations -/

section LargeFamiliesAndHCRP

/-- The family `Perf` of all nonempty perfect subsets of a topological space `X`. -/
def perf (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {P : Set X | Perfect P ∧ P.Nonempty}

theorem perf_def (X : Type*) [TopologicalSpace X] :
    perf X = {P : Set X | Perfect P ∧ P.Nonempty} := by rfl

@[simp, grind =] theorem mem_perf_iff {X : Type*} [TopologicalSpace X] {P : Set X} :
    P ∈ perf X ↔ Perfect P ∧ P.Nonempty := by rfl

/-- Every member of `perf X` is nonempty. -/
theorem nonempty_of_mem_perf {X : Type*} [TopologicalSpace X] {P : Set X} (hP : P ∈ perf X) :
    P.Nonempty := hP.2

/-- Every member of `perf X` is closed. -/
theorem isClosed_of_mem_perf {X : Type*} [TopologicalSpace X] {P : Set X} (hP : P ∈ perf X) :
    IsClosed P := hP.1.closed

/-- In a nonempty perfect space, `Set.univ` belongs to `perf X`. -/
theorem univ_mem_perf (X : Type*) [TopologicalSpace X] [PerfectSpace X] [Nonempty X] :
    (Set.univ : Set X) ∈ perf X :=
  ⟨PerfectSpace.univ_perfect X, Set.univ_nonempty⟩

/-- The family `Perf⁺` of all perfect subsets of `X` having strictly positive `μ`-measure. -/
def perfPos {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) : Set (Set X) :=
  {P : Set X | Perfect P ∧ 0 < μ P}

theorem perfPos_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) :
    perfPos μ = {P : Set X | Perfect P ∧ 0 < μ P} := by rfl

@[simp, grind =] theorem mem_perfPos_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {P : Set X} :
    P ∈ perfPos μ ↔ Perfect P ∧ 0 < μ P := by rfl

/-- Every member of `perfPos μ` is nonempty since its `μ`-measure is strictly positive. -/
theorem nonempty_of_mem_perfPos {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {P : Set X} (hP : P ∈ perfPos μ) : P.Nonempty :=
  nonempty_of_measure_ne_zero hP.2.ne'

/-- Every member of `perfPos μ` belongs to `perf X`. -/
theorem perfPos_subset_perf {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) : perfPos μ ⊆ perf X :=
  fun _ hP ↦ ⟨hP.1, nonempty_of_mem_perfPos hP⟩

/-- Every member of `perfPos μ` is closed. -/
theorem isClosed_of_mem_perfPos {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {P : Set X} (hP : P ∈ perfPos μ) : IsClosed P := hP.1.closed

/-- The family `G_Res` of `G_δ` subsets `G ⊆ X` that are comeager in some nonempty open set `U`
(`G ⊆ U` and `IsMeagre (U \ G)`). -/
def gRes (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {G : Set X | IsGδ G ∧ ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ G ⊆ U ∧ IsMeagre (U \ G)}

theorem gRes_def (X : Type*) [TopologicalSpace X] :
    gRes X =
      {G : Set X | IsGδ G ∧
        ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ G ⊆ U ∧ IsMeagre (U \ G)} := by rfl

@[simp, grind =] theorem mem_gRes_iff {X : Type*} [TopologicalSpace X] {G : Set X} :
    G ∈ gRes X ↔ IsGδ G ∧ ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ G ⊆ U ∧ IsMeagre (U \ G) := by rfl

/-- Every nonempty open subset `U ⊆ X` belongs to `gRes X`. -/
theorem isOpen_mem_gRes {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) : U ∈ gRes X :=
  ⟨hU.isGδ, U, hU, hne, Subset.rfl, by simpa using IsMeagre.empty⟩

/-- In a Baire space, every member of `gRes X` is nonempty. -/
theorem nonempty_of_mem_gRes {X : Type*} [TopologicalSpace X] [BaireSpace X] {G : Set X}
    (hG : G ∈ gRes X) : G.Nonempty := by
  rcases hG with ⟨_, U, hUo, hUne, _, hUG⟩
  rw [nonempty_iff_ne_empty]
  rintro rfl
  rw [sdiff_empty] at hUG
  exact not_isMeagre_of_isOpen hUo hUne hUG

/-- The `σ`-algebra of sets having the property of Baire (`BaireMeasurableSet`) on `X`. -/
@[instance_reducible]
def bairesigma (X : Type*) [TopologicalSpace X] : MeasurableSpace X :=
  eventuallyMeasurableSpace (borel X) (residual X)

theorem bairesigma_def (X : Type*) [TopologicalSpace X] :
    bairesigma X = eventuallyMeasurableSpace (borel X) (residual X) := by rfl

/-- Measurable sets in `bairesigma X` are precisely the `BaireMeasurableSet`s. -/
@[simp, grind =] theorem measurableSet_bairesigma_iff {X : Type*} [TopologicalSpace X]
    {s : Set X} : @MeasurableSet X (bairesigma X) s ↔ BaireMeasurableSet s := by rfl

/-- A function `f : X → ℝ` is Baire measurable when preimages of open subsets of `ℝ` have the
property of Baire (`BaireMeasurableSet`). -/
def IsBaireMeasurable {X : Type*} [TopologicalSpace X] (f : X → ℝ) : Prop :=
  ∀ U : Set ℝ, IsOpen U → BaireMeasurableSet (f ⁻¹' U)

theorem isBaireMeasurable_def {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    IsBaireMeasurable f = ∀ U : Set ℝ, IsOpen U → BaireMeasurableSet (f ⁻¹' U) := by rfl

@[simp, grind =] theorem isBaireMeasurable_iff {X : Type*} [TopologicalSpace X] {f : X → ℝ} :
    IsBaireMeasurable f ↔ ∀ U : Set ℝ, IsOpen U → BaireMeasurableSet (f ⁻¹' U) := by rfl

/-- `IsBaireMeasurable f` is equivalent to `@Measurable X ℝ (bairesigma X) _ f`. -/
theorem isBaireMeasurable_iff_measurable_bairesigma {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} : IsBaireMeasurable f ↔ @Measurable X ℝ (bairesigma X) _ f :=
  ⟨fun h ↦ @measurable_of_isOpen ℝ X _ _ _ (bairesigma X) f h,
    fun hf _ hU ↦ hf hU.measurableSet⟩

/-- `IsBaireMeasurable f` is equivalent to every Borel subset of `ℝ` having Baire-measurable
preimage. -/
theorem isBaireMeasurable_iff_forall_measurableSet {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} :
    IsBaireMeasurable f ↔ ∀ ⦃B : Set ℝ⦄, MeasurableSet B → BaireMeasurableSet (f ⁻¹' B) :=
  isBaireMeasurable_iff_measurable_bairesigma

/-- Every Borel-measurable function `f : X → ℝ` is Baire measurable. -/
theorem IsBaireMeasurable.of_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : X → ℝ} (hf : Measurable f) : IsBaireMeasurable f :=
  fun _ hU ↦ (hf hU.measurableSet).baireMeasurableSet

/-- Every continuous function `f : X → ℝ` is Baire measurable. -/
theorem Continuous.isBaireMeasurable {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) : IsBaireMeasurable f :=
  fun _ hU ↦ (hU.preimage hf).baireMeasurableSet

/-- If `f : X → ℝ` is continuous on a comeager subset `H ∈ residual X`, then `f` is Baire
measurable. -/
theorem isBaireMeasurable_of_continuousOn_residual {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {H : Set X} (hH : H ∈ residual X) (hfH : ContinuousOn f H) :
    IsBaireMeasurable f := by
  rw [isBaireMeasurable_iff]
  intro U hU
  obtain ⟨O, hO_open, hOH⟩ := continuousOn_iff'.mp hfH U hU
  rw [BaireMeasurableSet.iff_residualEq_isOpen]
  refine ⟨O, hO_open, eventuallyEqSet_iff.mpr ?_⟩
  filter_upwards [hH] with x hxH
  exact ⟨fun hxU ↦ ((Set.ext_iff.mp hOH x).mp ⟨hxU, hxH⟩).1,
    fun hxO ↦ ((Set.ext_iff.mp hOH x).mpr ⟨hxO, hxH⟩).1⟩

/-- A real-valued function `f : X → ℝ` on a topological space `X` is Baire measurable if and only
if there exists a comeager subset `G ∈ residual X` on which `f` is continuous. -/
theorem isBaireMeasurable_iff_exists_mem_residual_continuousOn {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} : IsBaireMeasurable f ↔ ∃ G ∈ residual X, ContinuousOn f G := by
  refine ⟨fun hf ↦ ?_, fun ⟨G, hG, hfG⟩ ↦ isBaireMeasurable_of_continuousOn_residual hG hfG⟩
  obtain ⟨G, _, hG_res, hfG⟩ :=
    TauCeti.exists_isGδ_mem_residual_continuousOn (isBaireMeasurable_iff.mp hf)
  exact ⟨G, hG_res, hfG⟩

private lemma measure_pos_of_sdiff_lt_half_local {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A F : Set X} (hpos : 0 < μ A) (hfin : μ A ≠ ∞) (hdiff : μ (A \ F) < μ A / 2) : 0 < μ F := by
  by_contra hnot
  have hF0 : μ F = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have hle : μ A ≤ μ (A \ F) := by
    conv_lhs => rw [← inter_union_sdiff A F]
    exact ((measure_mono (union_subset_union_left _ inter_subset_right)).trans
      (measure_union_le _ _)).trans_eq (by rw [hF0, zero_add])
  exact not_lt_of_ge hle (hdiff.trans (ENNReal.half_lt_self hpos.ne' hfin))

/-- On a Polish space `X`, a finite Borel measure `μ` is atomless (`NullSingletonClass μ`) if and
only if `μ` is nonatomic in the sense that every Borel set `s` with `0 < μ s` contains a Borel
subset `t ⊆ s` satisfying `0 < μ t` and `μ t < μ s`. -/
theorem nullSingletonClass_iff_forall_measurableSet_exists_subset_measure_lt {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] :
    NullSingletonClass μ ↔
      ∀ s : Set X, MeasurableSet s → 0 < μ s →
        ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s := by
  refine ⟨fun hatom s hs hμs ↦ ?_, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  · have _ : NullSingletonClass μ := hatom
    have _ : μ.WeaklyRegular :=
      Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure μ
    obtain ⟨F, hFs, hF_cl, hμ_diff⟩ :=
      hs.exists_isClosed_sdiff_lt (measure_ne_top μ s) (ENNReal.half_pos hμs.ne').ne'
    have hμF : 0 < μ F :=
      measure_pos_of_sdiff_lt_half_local hμs (measure_ne_top μ s) hμ_diff
    let K : Set X := relMeasureSupport μ F
    have hK_perf : Perfect K := perfect_relMeasureSupport μ hF_cl
    have hKs : K ⊆ s := (relMeasureSupport_subset μ F).trans hFs
    obtain ⟨x, hxK⟩ := relMeasureSupport_nonempty_of_measure_pos hμF
    obtain ⟨y, ⟨_, hyK⟩, hyx⟩ := preperfect_iff_nhds.mp hK_perf.2 x hxK univ univ_mem
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hyx.symm
    have ht_pos : 0 < μ (K ∩ U) := measure_relMeasureSupport_inter_pos hxK (hUo.mem_nhds hxU)
    have hv_pos : 0 < μ (K ∩ V) := measure_relMeasureSupport_inter_pos hyK (hVo.mem_nhds hyV)
    have ht_meas : MeasurableSet (K ∩ U) := hK_perf.closed.measurableSet.inter hUo.measurableSet
    have hv_meas : MeasurableSet (K ∩ V) := hK_perf.closed.measurableSet.inter hVo.measurableSet
    have hdisj : Disjoint (K ∩ U) (K ∩ V) := hUV.mono inter_subset_right inter_subset_right
    have hlt : μ (K ∩ U) < μ s :=
      (ENNReal.lt_add_right (measure_ne_top μ _) hv_pos.ne').trans_le
        ((measure_union hdisj hv_meas).symm.le.trans
          (measure_mono (union_subset (inter_subset_left.trans hKs) (inter_subset_left.trans hKs))))
    exact ⟨K ∩ U, inter_subset_left.trans hKs, ht_meas, ht_pos, hlt⟩
  · by_contra hne
    obtain ⟨t, ht_sub, _, ht_pos, ht_lt⟩ :=
      h {x} (measurableSet_singleton x) (pos_iff_ne_zero.mpr hne)
    rcases subset_singleton_iff_eq.mp ht_sub with rfl | rfl
    · exact ht_pos.ne' measure_empty
    · exact lt_irrefl _ ht_lt

/-- Szpilrajn's characterization: on a Polish space `X`, `f : X → ℝ` is Marczewski `(s)`-measurable
if and only if `f` has the hereditary continuous restriction property with respect to `perf X`. -/
theorem isMarczewskiMeasurable_iff_hasHCRP_perf {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {f : X → ℝ} : IsMarczewskiMeasurable f ↔ HasHCRP (perf X) f := by
  rw [isMarczewskiMeasurable_iff_forall_perfect_exists_continuousOn, hasHCRP_iff]
  refine ⟨fun h P ⟨hP, hne⟩ ↦ ?_, fun h P hP hne ↦ ?_⟩
  · obtain ⟨Q, hQP, hQp, hQne, hfQ⟩ := h hP hne
    exact ⟨Q, ⟨hQp, hQne⟩, hQP, hfQ⟩
  · obtain ⟨Q, ⟨hQp, hQne⟩, hQP, hfQ⟩ := h P ⟨hP, hne⟩
    exact ⟨Q, hQP, hQp, hQne, hfQ⟩

/-- Brown–Elalaoui-Talibi characterization for `Perf⁺`: on a Polish space `X` with a finite
atomless Borel measure `μ`, `f : X → ℝ` is measurable with respect to the completion of `μ`
(`NullMeasurable f μ`) if and only if `f` satisfies `HasHCRP (perfPos μ) f`. -/
theorem nullMeasurable_iff_hasHCRP_perfPos {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {f : X → ℝ} : NullMeasurable f μ ↔ HasHCRP (perfPos μ) f := by
  rw [nullMeasurable_iff_forall_perfect_pos_measure_exists_continuousOn μ, hasHCRP_iff]
  refine ⟨fun h P ⟨hP, hμP⟩ ↦ ?_, fun h P hP hμP ↦ ?_⟩
  · obtain ⟨Q, hQP, hQp, hμQ, hfQ⟩ := h hP hμP
    exact ⟨Q, ⟨hQp, hμQ⟩, hQP, hfQ⟩
  · obtain ⟨Q, ⟨hQp, hμQ⟩, hQP, hfQ⟩ := h P ⟨hP, hμP⟩
    exact ⟨Q, hQP, hQp, hμQ, hfQ⟩

/-- Brown–Elalaoui-Talibi characterization for `G_Res`: on a Polish space `X`, `f : X → ℝ` is Baire
measurable if and only if `f` satisfies `HasHCRP (gRes X) f`. -/
theorem isBaireMeasurable_iff_hasHCRP_gRes {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {f : X → ℝ} : IsBaireMeasurable f ↔ HasHCRP (gRes X) f := by
  rw [hasHCRP_iff]
  refine ⟨fun hf G hG ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨H, hH_gδ, hH_res, hfH⟩ :=
      TauCeti.exists_isGδ_mem_residual_continuousOn (isBaireMeasurable_iff.mp hf)
    rcases hG with ⟨hG_gδ, U, hUo, hUne, hGU, hUG⟩
    have hHc_meagre : IsMeagre Hᶜ := by rw [IsMeagre, compl_compl]; exact hH_res
    refine ⟨G ∩ H, ⟨hG_gδ.inter hH_gδ, U, hUo, hUne, inter_subset_left.trans hGU, ?_⟩,
      inter_subset_left, hfH.mono inter_subset_right⟩
    refine IsMeagre.mono (fun x hx ↦ ?_) (hUG.union hHc_meagre)
    by_cases hxG : x ∈ G
    · exact Or.inr fun hxH ↦ hx.2 ⟨hxG, hxH⟩
    · exact Or.inl ⟨hx.1, hxG⟩
  · classical
    let GoodSet : Set X → Prop := fun V ↦
      IsOpen V ∧ V.Nonempty ∧ ∃ Q ⊆ V, IsMeagre (V \ Q) ∧ ContinuousOn f Q
    let Fam : Set (Set (Set X)) :=
      {𝒥 : Set (Set X) | (∀ V ∈ 𝒥, GoodSet V) ∧ 𝒥.PairwiseDisjoint id}
    obtain ⟨𝒥, _, h𝒥_max⟩ := zorn_subset_nonempty Fam
      (fun c hc_sub hc_chain _ ↦ ⟨⋃₀ c, ⟨fun V ⟨𝒥', h𝒥'c, hV⟩ ↦ (hc_sub h𝒥'c).1 V hV,
        fun V₁ ⟨𝒥₁, h₁, hV₁⟩ V₂ ⟨𝒥₂, h₂, hV₂⟩ hne ↦
          (hc_chain.total h₁ h₂).elim (fun h12 ↦ (hc_sub h₂).2 (h12 hV₁) hV₂ hne)
            (fun h21 ↦ (hc_sub h₁).2 hV₁ (h21 hV₂) hne)⟩,
        fun _ hmem ↦ subset_sUnion_of_mem hmem⟩)
      ∅ ⟨fun _ hm ↦ hm.elim, pairwiseDisjoint_empty⟩
    have h𝒥_good : ∀ V ∈ 𝒥, GoodSet V := h𝒥_max.1.1
    have h𝒥_disj : 𝒥.PairwiseDisjoint id := h𝒥_max.1.2
    have h𝒥_cnt : 𝒥.Countable :=
      h𝒥_disj.countable_of_isOpen (fun V hV ↦ (h𝒥_good V hV).1) (fun V hV ↦ (h𝒥_good V hV).2.1)
    let W : Set X := ⋃ V ∈ 𝒥, V
    have hW_open : IsOpen W := isOpen_biUnion fun V hV ↦ (h𝒥_good V hV).1
    have hW_dense : Dense W := by
      rw [dense_iff_closure_eq, ← compl_empty_iff]
      by_contra hne_emp
      have hU₀_ne : (closure W)ᶜ.Nonempty := nonempty_iff_ne_empty.mpr hne_emp
      have hU₀_open : IsOpen (closure W)ᶜ := isClosed_closure.isOpen_compl
      obtain ⟨Q, hQ_gRes, hQU₀, hfQ⟩ := h (closure W)ᶜ (isOpen_mem_gRes hU₀_open hU₀_ne)
      have hQ_ne : Q.Nonempty := nonempty_of_mem_gRes hQ_gRes
      rcases hQ_gRes with ⟨_, U₁, hU₁_open, _, hQU₁, hU₁Q⟩
      let V₁ : Set X := U₁ ∩ (closure W)ᶜ
      have hQV₁ : Q ⊆ V₁ := subset_inter hQU₁ hQU₀
      have hV₁_good : GoodSet V₁ :=
        ⟨hU₁_open.inter hU₀_open, hQ_ne.mono hQV₁, Q, hQV₁,
          IsMeagre.mono (sdiff_le_sdiff_right inter_subset_left) hU₁Q, hfQ⟩
      have hV₁_disj : ∀ V ∈ 𝒥, Disjoint V₁ V := fun V hV ↦
        disjoint_left.mpr fun x hxV₁ hxV ↦ hxV₁.2 (subset_closure (mem_biUnion hV hxV))
      have hins : insert V₁ 𝒥 ∈ Fam :=
        ⟨fun V hV ↦ hV.elim (fun heq ↦ heq ▸ hV₁_good) (h𝒥_good V),
          h𝒥_disj.insert fun V hV _ ↦ hV₁_disj V hV⟩
      have hV₁_mem : V₁ ∈ 𝒥 :=
        ((h𝒥_max.2 hins (subset_insert V₁ 𝒥)).antisymm (subset_insert V₁ 𝒥)) ▸ mem_insert V₁ 𝒥
      exact hV₁_good.2.1.ne_empty ((hV₁_disj V₁ hV₁_mem).eq_bot_of_self)
    choose Q hQV hVQ_meagre hfQ using fun V : 𝒥 ↦ (h𝒥_good V.1 V.2).2.2
    have _ : Countable 𝒥 := h𝒥_cnt.to_subtype
    let H : Set X := ⋃ V : 𝒥, Q V
    have hH_res : H ∈ residual X := by
      suffices hHc : IsMeagre Hᶜ by rwa [IsMeagre, compl_compl] at hHc
      have hsub : Hᶜ ⊆ Wᶜ ∪ ⋃ V : 𝒥, (V.1 \ Q V) := fun x hxH ↦ by
        by_cases hxW : x ∈ W
        · obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp hxW
          refine Or.inr (mem_iUnion.mpr ⟨⟨V, hV⟩, hxV, fun hxQV ↦ hxH ?_⟩)
          exact mem_iUnion.mpr ⟨⟨V, hV⟩, hxQV⟩
        · exact Or.inl hxW
      have hW_meagre : IsMeagre Wᶜ := by
        rw [IsMeagre, compl_compl]
        exact residual_of_dense_open hW_open hW_dense
      exact IsMeagre.mono hsub (hW_meagre.union (isMeagre_iUnion hVQ_meagre))
    have hfH : ContinuousOn f H := by
      rw [continuousOn_iff_forall_oscillationWithin_eq_zero]
      intro x hxH
      obtain ⟨V₀, hxQV₀⟩ := mem_iUnion.mp hxH
      have hxV₀ : x ∈ V₀.1 := hQV V₀ hxQV₀
      have hHV₀ : H ∩ V₀.1 = Q V₀ ∩ V₀.1 := by
        ext y
        refine ⟨fun ⟨hyH, hyV₀⟩ ↦ ⟨?_, hyV₀⟩, fun ⟨hyQ, hyV₀⟩ ↦ ⟨mem_iUnion.mpr ⟨V₀, hyQ⟩, hyV₀⟩⟩
        obtain ⟨V, hyQV⟩ := mem_iUnion.mp hyH
        have hVV₀ : V = V₀ := by
          apply Subtype.ext
          by_contra hne
          exact Set.disjoint_left.mp (h𝒥_disj V.2 V₀.2 hne) (hQV V hyQV) hyV₀
        exact hVV₀ ▸ hyQV
      rw [oscillationWithin_congr_nhds ((h𝒥_good V₀.1 V₀.2).1.mem_nhds hxV₀) hHV₀ f]
      exact (continuousOn_iff_forall_oscillationWithin_eq_zero f (Q V₀)).mp (hfQ V₀) x hxQV₀
    exact isBaireMeasurable_of_continuousOn_residual hH_res hfH

end LargeFamiliesAndHCRP

/-! ### 2. Equivalence of HSOP and HCRP (Proposition 4.1) -/

section Proposition41

/-- On a Polish space `X`, if `f : X → ℝ` has the hereditary small oscillation property with
respect to `perf X`, then `f` satisfies `HasHCRP (perf X) f`. -/
theorem HasHSOP.hasHCRP_perf {X : Type*} [TopologicalSpace X] [PolishSpace X] {f : X → ℝ}
    (hf : HasHSOP (perf X) f) : HasHCRP (perf X) f := by
  let _ := upgradeIsCompletelyMetrizable X
  rw [hasHSOP_iff] at hf
  rw [hasHCRP_iff]
  rintro P ⟨hP_perf, hP_ne⟩
  let α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hα_pos (n : ℕ) : 0 < α n := by dsimp [α]; positivity
  let ε : ℕ → ℝ≥0∞ := fun n ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)
  have hε_pos (n : ℕ) : 0 < ε n := ENNReal.pow_pos (by simp) (n + 1)
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mpr
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
  obtain ⟨Q_init, ⟨hQi_perf, hQi_ne⟩, hQi_sub, _⟩ := hf 1 zero_lt_one P ⟨hP_perf, hP_ne⟩
  let Node := {S : Set X // Perfect S ∧ S.Nonempty}
  have hex_step (S : Node) (n : ℕ) : ∃ Q₀ Q₁ : Set X,
      (Perfect Q₀ ∧ Q₀.Nonempty ∧ Q₀ ⊆ S.1 ∧ Metric.ediam Q₀ ≤ ε n ∧
        ∀ x ∈ Q₀, oscillationWithin f Q₀ x < ENNReal.ofReal (α n)) ∧
      (Perfect Q₁ ∧ Q₁.Nonempty ∧ Q₁ ⊆ S.1 ∧ Metric.ediam Q₁ ≤ ε n ∧
        ∀ x ∈ Q₁, oscillationWithin f Q₁ x < ENNReal.ofReal (α n)) ∧
      Disjoint Q₀ Q₁ := by
    obtain ⟨C₀, C₁, hC₀, hC₁, hdisj⟩ := S.2.1.small_diam_splitting S.2.2 (hε_pos n)
    obtain ⟨Q₀, ⟨hQ₀p, hQ₀ne⟩, hQ₀C₀, hQ₀osc⟩ := hf (α n) (hα_pos n) C₀ ⟨hC₀.1, hC₀.2.1⟩
    obtain ⟨Q₁, ⟨hQ₁p, hQ₁ne⟩, hQ₁C₁, hQ₁osc⟩ := hf (α n) (hα_pos n) C₁ ⟨hC₁.1, hC₁.2.1⟩
    refine ⟨Q₀, Q₁,
      ⟨hQ₀p, hQ₀ne, hQ₀C₀.trans hC₀.2.2.1, (Metric.ediam_mono hQ₀C₀).trans hC₀.2.2.2, hQ₀osc⟩,
      ⟨hQ₁p, hQ₁ne, hQ₁C₁.trans hC₁.2.2.1, (Metric.ediam_mono hQ₁C₁).trans hC₁.2.2.2, hQ₁osc⟩,
      hdisj.mono hQ₀C₀ hQ₁C₁⟩
  choose split0 split1 hsplit0 hsplit1 hsplit_disj using hex_step
  let D : List Bool → Node := fun l ↦ l.rec ⟨Q_init, hQi_perf, hQi_ne⟩ fun b l S ↦ match b with
    | false => ⟨split0 S l.length, (hsplit0 S l.length).1, (hsplit0 S l.length).2.1⟩
    | true => ⟨split1 S l.length, (hsplit1 S l.length).1, (hsplit1 S l.length).2.1⟩
  let A : List Bool → Set X := fun l ↦ (D l).1
  have hchild_sub (l : List Bool) (b : Bool) : A (b :: l) ⊆ A l := by
    cases b; exacts [(hsplit0 (D l) l.length).2.2.1, (hsplit1 (D l) l.length).2.2.1]
  have hchild_osc (l : List Bool) (b : Bool) :
      ∀ x ∈ A (b :: l), oscillationWithin f (A (b :: l)) x < ENNReal.ofReal (α l.length) := by
    cases b; exacts [(hsplit0 (D l) l.length).2.2.2.2, (hsplit1 (D l) l.length).2.2.2.2]
  have hanti : CantorScheme.ClosureAntitone A :=
    CantorScheme.Antitone.closureAntitone hchild_sub fun l ↦ (D l).2.1.closed
  have hdisj : CantorScheme.Disjoint A := by
    rintro l (a | a) (b | b) hab
    exacts [absurd rfl hab, hsplit_disj (D l) l.length, (hsplit_disj (D l) l.length).symm,
      absurd rfl hab]
  have hdiam : CantorScheme.VanishingDiam A := fun z ↦ by
    refine (tendsto_add_atTop_iff_nat 1).mp <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε_tendsto
        (fun _ ↦ bot_le) fun n ↦ ?_
    rw [PiNat.res_succ]
    change Metric.ediam (A (z n :: PiNat.res z n)) ≤ ε n
    cases hz : z n
    · simpa [A, D, hz, PiNat.res_length] using (hsplit0 (D (PiNat.res z n)) n).2.2.2.1
    · simpa [A, D, hz, PiNat.res_length] using (hsplit1 (D (PiNat.res z n)) n).2.2.2.1
  have hdom : (CantorScheme.inducedMap A).1 = Set.univ :=
    hanti.map_of_vanishingDiam hdiam fun l ↦ (D l).2.2
  let g : (ℕ → Bool) → X := fun z ↦ (CantorScheme.inducedMap A).2 ⟨z, hdom ▸ mem_univ z⟩
  have hg_cont : Continuous g := hdiam.map_continuous.comp (by fun_prop)
  have hg_inj : Injective g := fun _ _ hxy ↦ congrArg Subtype.val (hdisj.map_injective hxy)
  have hcomp : IsCompact (range g) := isCompact_range hg_cont
  have hQ_perf : Perfect (range g) := by
    refine ⟨hcomp.isClosed, preperfect_iff_nhds.mpr ?_⟩
    rintro _ ⟨w, rfl⟩ U hU
    let wSeq : ℕ → ℕ → Bool := fun n ↦ Function.update w n (!w n)
    have h_tendsto : Tendsto wSeq atTop (𝓝 w) :=
      tendsto_pi_nhds.mpr fun k ↦ tendsto_atTop_of_eventually_const (i₀ := k + 1)
        fun n (hn : k + 1 ≤ n) ↦ Function.update_of_ne (f := w) (Nat.ne_of_gt hn).symm (!w n)
    obtain ⟨n, hnU⟩ := ((hg_cont.tendsto w).comp h_tendsto).eventually hU |>.exists
    refine ⟨g (wSeq n), ⟨hnU, mem_range_self (wSeq n)⟩, hg_inj.ne fun h ↦ ?_⟩
    have hc : wSeq n n = w n := congrFun h n
    simp [wSeq] at hc
  have hQ_sub : range g ⊆ P := by
    refine Subset.trans ?_ hQi_sub
    rintro _ ⟨z, rfl⟩
    simpa [A, D] using CantorScheme.map_mem (A := A) ⟨z, hdom ▸ mem_univ z⟩ 0
  have hf_cont : ContinuousOn f (range g) := by
    rw [continuousOn_iff_forall_oscillationWithin_eq_zero]
    rintro _ ⟨z, rfl⟩
    refine oscillationWithin_eq_zero_of_forall_pos_lt fun β hβ ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hβ
    let l : List Bool := PiNat.res z n
    let b : Bool := z n
    have hgz_mem : g z ∈ A (b :: l) := by
      simpa [b, l, PiNat.res_succ] using
        CantorScheme.map_mem (A := A) ⟨z, hdom ▸ mem_univ z⟩ (n + 1)
    let Cyl : Set (ℕ → Bool) := ⋂ i : Fin (n + 1), (fun y : ℕ → Bool ↦ y i.1) ⁻¹' {z i.1}
    have hCyl_open : IsOpen Cyl := isOpen_iInter_of_finite fun i ↦
      (isOpen_discrete ({z i.1} : Set Bool)).preimage (continuous_apply i.1)
    let O : Set X := (g '' Cylᶜ)ᶜ
    have hO_open : IsOpen O :=
      ((hCyl_open.isClosed_compl.isCompact.image hg_cont).isClosed).isOpen_compl
    have hgz_O : g z ∈ O := by
      rintro ⟨y, hy_not, hyz⟩
      exact hy_not (hg_inj hyz ▸ mem_iInter.mpr fun _ ↦ rfl)
    have hres_eq : ∀ {y : ℕ → Bool}, y ∈ Cyl → ∀ k ≤ n + 1, PiNat.res y k = PiNat.res z k := by
      intro y hy k hk
      induction k with
      | zero => simp [PiNat.res_zero]
      | succ m ih =>
        have hm_lt : m < n + 1 := hk
        have hyz_m : y m = z m := mem_iInter.mp hy ⟨m, hm_lt⟩
        rw [PiNat.res_succ, PiNat.res_succ, hyz_m, ih (Nat.le_of_lt hm_lt)]
    have hrg_sub : range g ∩ O ⊆ A (b :: l) := by
      rintro _ ⟨⟨y, rfl⟩, hyO⟩
      have hy_Cyl : y ∈ Cyl := by
        by_contra hy_not
        exact hyO ⟨y, hy_not, rfl⟩
      have hres : PiNat.res y (n + 1) = b :: l := by
        simpa [b, l, PiNat.res_succ] using hres_eq hy_Cyl (n + 1) le_rfl
      rw [← hres]
      exact CantorScheme.map_mem (A := A) ⟨y, hdom ▸ mem_univ y⟩ (n + 1)
    have hosc_le :
        oscillationWithin f (range g) (g z) ≤ oscillationWithin f (A (b :: l)) (g z) := by
      have hcongr : range g ∩ O = (range g ∩ O) ∩ O := by rw [inter_assoc, inter_self]
      rw [oscillationWithin_congr_nhds (hO_open.mem_nhds hgz_O) hcongr f]
      exact oscillationWithin_mono_set hrg_sub f (g z)
    have hosc_lt : oscillationWithin f (A (b :: l)) (g z) < ENNReal.ofReal (α n) := by
      simpa [l, PiNat.res_length] using hchild_osc l b (g z) hgz_mem
    exact (hosc_le.trans_lt hosc_lt).trans_le (ENNReal.ofReal_le_ofReal hn.le)
  exact ⟨range g, ⟨hQ_perf, range_nonempty g⟩, hQ_sub, hf_cont⟩

/-- On a Polish space `X`, if `f : X → ℝ` satisfies `HasHSOP (perf X) f`, then `f` is Marczewski
`(s)`-measurable. -/
theorem HasHSOP.isMarczewskiMeasurable {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {f : X → ℝ} (hf : HasHSOP (perf X) f) : IsMarczewskiMeasurable f :=
  isMarczewskiMeasurable_iff_hasHCRP_perf.mpr hf.hasHCRP_perf

/-- Equivalence of `HasHSOP (perf X) f` and `HasHCRP (perf X) f` on any Polish space `X`. -/
theorem hasHSOP_perf_iff_hasHCRP_perf {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {f : X → ℝ} : HasHSOP (perf X) f ↔ HasHCRP (perf X) f :=
  ⟨HasHSOP.hasHCRP_perf, HasHCRP.hasHSOP⟩

private lemma perfect_biUnion_finset {X : Type*} [TopologicalSpace X] {s : Finset (Set X)}
    (hs : ∀ Q ∈ s, Perfect Q) : Perfect (⋃ Q ∈ s, Q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun _ hx ↦ by simp at hx⟩
  | insert R t _ ih =>
    have hR : Perfect R := hs R (Finset.mem_insert_self R t)
    have ht : Perfect (⋃ Q ∈ t, Q) := ih fun Q hQ ↦ hs Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.set_biUnion_insert]
    exact ⟨hR.closed.union ht.closed, fun x hx ↦ hx.elim
      (fun hxR ↦ (hR.acc x hxR).mono (principal_mono.mpr subset_union_left))
      (fun hxt ↦ (ht.acc x hxt).mono (principal_mono.mpr subset_union_right))⟩

private lemma exists_perfect_subset_sdiff_lt_oscillationWithin {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {f : X → ℝ} (hf : HasHSOP (perfPos μ) f) {T : Set X}
    (hT : Perfect T) (hμT : 0 < μ T) {ε : ℝ≥0∞} (hε : 0 < ε) {α : ℝ} (hα : 0 < α) :
    ∃ S ⊆ T, Perfect S ∧ μ (T \ S) < ε ∧
      ∀ x ∈ S, oscillationWithin f S x < ENNReal.ofReal α := by
  classical
  have _ : μ.WeaklyRegular := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure μ
  let Good : Set (Set X) → Prop := fun 𝒥 ↦
    (∀ Q ∈ 𝒥, Q ⊆ T ∧ Perfect Q ∧ 0 < μ Q ∧
      ∀ x ∈ Q, oscillationWithin f Q x < ENNReal.ofReal α) ∧ 𝒥.PairwiseDisjoint id
  obtain ⟨𝒥, _, h𝒥_max⟩ := zorn_subset_nonempty {𝒥 : Set (Set X) | Good 𝒥}
    (fun c hc_sub hc_chain _ ↦ ⟨⋃₀ c, ⟨⟨fun Q ⟨𝒥', h𝒥'c, hQ⟩ ↦ (hc_sub h𝒥'c).1 Q hQ,
      fun Q₁ ⟨𝒥₁, h₁, hQ₁⟩ Q₂ ⟨𝒥₂, h₂, hQ₂⟩ hne ↦
        (hc_chain.total h₁ h₂).elim (fun h12 ↦ (hc_sub h₂).2 (h12 hQ₁) hQ₂ hne)
          (fun h21 ↦ (hc_sub h₁).2 hQ₁ (h21 hQ₂) hne)⟩,
      fun _ hmem ↦ subset_sUnion_of_mem hmem⟩⟩)
    ∅ ⟨fun _ hm ↦ hm.elim, pairwiseDisjoint_empty⟩
  have h𝒥_good := h𝒥_max.1.1
  have h𝒥_disj := h𝒥_max.1.2
  have h𝒥_cnt : 𝒥.Countable := countable_of_pairwiseDisjoint_measure_pos μ
    (fun Q hQ ↦ (h𝒥_good Q hQ).2.1.closed.measurableSet)
    (fun Q hQ ↦ (h𝒥_good Q hQ).2.2.1) h𝒥_disj
  let U : Set X := ⋃ Q ∈ 𝒥, Q
  have hU_sub : U ⊆ T := iUnion₂_subset fun Q hQ ↦ (h𝒥_good Q hQ).1
  have hU_meas : MeasurableSet U :=
    MeasurableSet.biUnion h𝒥_cnt fun Q hQ ↦ (h𝒥_good Q hQ).2.1.closed.measurableSet
  have hTU_null : μ (T \ U) = 0 := by
    by_contra hne0
    have hdiff_meas : MeasurableSet (T \ U) := hT.closed.measurableSet.diff hU_meas
    obtain ⟨F, hFTU, hF_cl, hμ_diff⟩ :=
      hdiff_meas.exists_isClosed_sdiff_lt (measure_ne_top μ (T \ U)) (ENNReal.half_pos hne0).ne'
    have hμF : 0 < μ F :=
      measure_pos_of_sdiff_lt_half_local (pos_iff_ne_zero.mpr hne0) (measure_ne_top μ _) hμ_diff
    let K : Set X := condensationKernel F
    have hK_mem : K ∈ perfPos μ :=
      ⟨perfect_condensationKernel hF_cl, by rwa [measure_condensationKernel_eq]⟩
    obtain ⟨Q₀, ⟨hQ₀p, hQ₀pos⟩, hQ₀K, hQ₀osc⟩ := (hasHSOP_iff _ _).mp hf α hα K hK_mem
    have hQ₀TU : Q₀ ⊆ T \ U := hQ₀K.trans ((condensationKernel_subset F).trans hFTU)
    have hQ₀_disj : ∀ Q ∈ 𝒥, Disjoint Q₀ Q := fun Q hQ ↦
      disjoint_left.mpr fun x hxQ₀ hxQ ↦ (hQ₀TU hxQ₀).2 (mem_biUnion hQ hxQ)
    have hins : Good (insert Q₀ 𝒥) :=
      ⟨fun Q hQ ↦ hQ.elim (fun heq ↦ heq ▸ ⟨hQ₀TU.trans sdiff_subset, hQ₀p, hQ₀pos, hQ₀osc⟩)
        (h𝒥_good Q), h𝒥_disj.insert fun Q hQ _ ↦ hQ₀_disj Q hQ⟩
    have hQ₀_mem : Q₀ ∈ 𝒥 :=
      ((h𝒥_max.2 hins (subset_insert Q₀ 𝒥)).antisymm (subset_insert Q₀ 𝒥)) ▸ mem_insert Q₀ 𝒥
    exact hQ₀pos.ne' (by simp [(hQ₀_disj Q₀ hQ₀_mem).eq_bot_of_self])
  have hμU : 0 < μ U := by
    refine pos_iff_ne_zero.mpr fun hU0 ↦ hμT.ne' <| nonpos_iff_eq_zero.mp ?_
    calc μ T ≤ μ (T \ U) + μ U := by
          conv_lhs => rw [← sdiff_union_of_subset hU_sub]
          exact measure_union_le _ _
      _ = 0 := by rw [hTU_null, hU0, add_zero]
  have h𝒥_ne : 𝒥.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp [U] at hμU
  obtain ⟨g, hg⟩ := h𝒥_cnt.exists_eq_range h𝒥_ne
  let A : ℕ → Set X := fun n ↦ ⋃ Q ∈ (Finset.range (n + 1)).image g, Q
  have hA_meas (n : ℕ) : MeasurableSet (A n) :=
    Finset.measurableSet_biUnion _ fun Q hQ ↦ by
      rcases Finset.mem_image.mp hQ with ⟨k, _, rfl⟩
      exact (h𝒥_good (g k) (hg ▸ mem_range_self k)).2.1.closed.measurableSet
  have hUA_anti : Antitone (fun n ↦ U \ A n) := fun m n hmn ↦
    sdiff_le_sdiff_left (biUnion_mono (Finset.image_subset_image (Finset.range_mono (by omega)))
      fun _ _ ↦ Subset.rfl)
  have hUA_iInter : (⋂ n, (U \ A n)) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hxU : x ∈ U := (mem_iInter.mp hx 0).1
    obtain ⟨Q, hQ𝒥, hxQ⟩ := mem_iUnion₂.mp hxU
    rw [hg] at hQ𝒥
    rcases hQ𝒥 with ⟨k, rfl⟩
    exact (mem_iInter.mp hx k).2
      (mem_biUnion (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩) hxQ)
  have htend : Tendsto (fun n ↦ μ (U \ A n)) atTop (𝓝 0) := by
    have h0 : μ (⋂ n, (U \ A n)) = 0 := by rw [hUA_iInter, measure_empty]
    rw [← h0]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hU_meas.diff (hA_meas n)).nullMeasurableSet)
      hUA_anti ⟨0, measure_ne_top μ _⟩
  obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
  let s : Finset (Set X) := (Finset.range (N + 1)).image g
  have hs_sub : (s : Set (Set X)) ⊆ 𝒥 := by
    intro Q hQ
    rcases Finset.mem_coe.mp hQ |> Finset.mem_image.mp with ⟨k, _, rfl⟩
    exact hg ▸ mem_range_self k
  let S : Set X := ⋃ Q ∈ s, Q
  have hTS_lt : μ (T \ S) < ε := by
    have hsub : T \ S ⊆ (T \ U) ∪ (U \ A N) := fun x ⟨hxT, hxS⟩ ↦
      (em (x ∈ U)).elim (fun hxU ↦ Or.inr ⟨hxU, hxS⟩) (fun hxU ↦ Or.inl ⟨hxT, hxU⟩)
    calc μ (T \ S) ≤ μ (T \ U) + μ (U \ A N) := (measure_mono hsub).trans (measure_union_le _ _)
      _ = μ (U \ A N) := by rw [hTU_null, zero_add]
      _ < ε := hN
  refine ⟨S, iUnion₂_subset fun Q hQ ↦ (h𝒥_good Q (hs_sub hQ)).1,
    perfect_biUnion_finset fun Q hQ ↦ (h𝒥_good Q (hs_sub hQ)).2.1, hTS_lt, fun x hxS ↦ ?_⟩
  obtain ⟨Q₀, hQ₀s, hxQ₀⟩ := mem_iUnion₂.mp hxS
  let O : Set X := (⋃ Q ∈ s.erase Q₀, Q)ᶜ
  have hO_open : IsOpen O :=
    ((s.erase Q₀).finite_toSet.isClosed_biUnion fun Q hQ ↦
      (h𝒥_good Q (hs_sub (Finset.mem_of_mem_erase hQ))).2.1.closed).isOpen_compl
  have hxO : x ∈ O := by
    simp only [O, mem_compl_iff, mem_iUnion, Finset.mem_erase, ne_eq, not_exists]
    intro Q hQ hxQ
    exact Set.disjoint_left.mp (h𝒥_disj (hs_sub hQ₀s) (hs_sub hQ.2) (Ne.symm hQ.1)) hxQ₀ hxQ
  have hSO_eq : S ∩ O = Q₀ ∩ O := by
    ext y
    refine ⟨fun ⟨hyS, hyO⟩ ↦ ⟨?_, hyO⟩, fun ⟨hyQ₀, hyO⟩ ↦ ⟨mem_biUnion hQ₀s hyQ₀, hyO⟩⟩
    obtain ⟨Q, hQs, hyQ⟩ := mem_iUnion₂.mp hyS
    by_cases hQQ₀ : Q = Q₀
    · exact hQQ₀ ▸ hyQ
    · exact (hyO (mem_biUnion (Finset.mem_erase.mpr ⟨hQQ₀, hQs⟩) hyQ)).elim
  rw [oscillationWithin_congr_nhds (hO_open.mem_nhds hxO) hSO_eq f]
  exact (h𝒥_good Q₀ (hs_sub hQ₀s)).2.2.2 x hxQ₀

/-- On a Polish space `X` with a finite atomless Borel measure `μ`, `HasHSOP (perfPos μ) f`
implies `HasHCRP (perfPos μ) f`. -/
theorem HasHSOP.hasHCRP_perfPos {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {f : X → ℝ} (hf : HasHSOP (perfPos μ) f) : HasHCRP (perfPos μ) f := by
  classical
  rw [hasHCRP_iff]
  rintro P ⟨hP_perf, hμP⟩
  have hμP_fin : μ P ≠ ∞ := measure_ne_top μ P
  let ε : ℕ → ℝ≥0∞ := fun n ↦ μ P * (2⁻¹ : ℝ≥0∞) ^ (n + 2)
  have hε_pos (n : ℕ) : 0 < ε n :=
    ENNReal.mul_pos hμP.ne' (pow_ne_zero (n + 2) (by norm_num))
  let α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hα_pos (n : ℕ) : 0 < α n := by dsimp [α]; positivity
  have hhalf_mul_two : (2⁻¹ : ℝ≥0∞) * 2 = 1 :=
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have htsum_half : (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j) = 2 := by
    rw [ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      refine ENNReal.sub_eq_of_eq_add (by norm_num) ?_
      calc (1 : ℝ≥0∞) = 2⁻¹ * (1 + 1) := by rw [one_add_one_eq_two, hhalf_mul_two]
        _ = 2⁻¹ + 2⁻¹ := by rw [mul_add, mul_one]
    rw [hsub, inv_inv]
  have hsum_lt_half (k : ℕ) : (∑ j ∈ Finset.range k, ε j) < μ P / 2 := by
    have h2inv_ne0 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by norm_num
    have h2inv_fin : (2⁻¹ : ℝ≥0∞) ≠ ∞ := by norm_num
    have hstrict : ∑ j ∈ Finset.range k, (2⁻¹ : ℝ≥0∞) ^ j < 2 := by
      induction k with
      | zero => norm_num
      | succ m ih =>
        rw [Finset.sum_range_succ']
        have hmul : (∑ x ∈ Finset.range m, (2⁻¹ : ℝ≥0∞) ^ x) * 2⁻¹ < 2 * 2⁻¹ :=
          ENNReal.mul_lt_mul_left h2inv_ne0 h2inv_fin ih
        calc (∑ x ∈ Finset.range m, (2⁻¹ : ℝ≥0∞) ^ (x + 1)) + (2⁻¹ : ℝ≥0∞) ^ 0
          _ = (∑ x ∈ Finset.range m, (2⁻¹ : ℝ≥0∞) ^ x) * 2⁻¹ + 1 := by
              rw [Finset.sum_mul]; simp [pow_succ]
          _ < 2 * 2⁻¹ + 1 :=
              ENNReal.add_lt_add_right (by norm_num) hmul
          _ = 2 := by rw [mul_comm (2 : ℝ≥0∞), hhalf_mul_two, one_add_one_eq_two]
    have hgeom : ∑ j ∈ Finset.range k, (2⁻¹ : ℝ≥0∞) ^ (j + 2) < 2⁻¹ := by
      have h1 : ∑ j ∈ Finset.range k, (2⁻¹ : ℝ≥0∞) ^ (j + 2) =
          (∑ j ∈ Finset.range k, (2⁻¹ : ℝ≥0∞) ^ j) * ((2⁻¹ : ℝ≥0∞) ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add]
      rw [h1]
      calc (∑ j ∈ Finset.range k, (2⁻¹ : ℝ≥0∞) ^ j) * ((2⁻¹ : ℝ≥0∞) ^ 2)
        _ < 2 * ((2⁻¹ : ℝ≥0∞) ^ 2) :=
            ENNReal.mul_lt_mul_left (pow_ne_zero 2 h2inv_ne0)
              (ENNReal.pow_ne_top h2inv_fin) hstrict
        _ = 2⁻¹ := by rw [sq, ← mul_assoc, mul_comm (2 : ℝ≥0∞), hhalf_mul_two, one_mul]
    have hrew : (∑ j ∈ Finset.range k, ε j) =
        (∑ j ∈ Finset.range k, (2⁻¹ : ℝ≥0∞) ^ (j + 2)) * μ P := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hrew, ENNReal.div_eq_inv_mul]
    exact ENNReal.mul_lt_mul_left hμP.ne' hμP_fin hgeom
  let State (k : ℕ) := {S : Set X // S ⊆ P ∧ Perfect S ∧
    μ (P \ S) ≤ ∑ j ∈ Finset.range k, ε j ∧
    (∀ m, k = m + 1 → ∀ x ∈ S, oscillationWithin f S x < ENNReal.ofReal (α m))}
  let stepState (n : ℕ) (st : State n) :
      {st' : State (n + 1) // st'.1 ⊆ st.1 ∧ μ (st.1 \ st'.1) < ε n} := by
    have hpos_st : 0 < μ st.1 :=
      measure_pos_of_sdiff_lt_half_local hμP hμP_fin (st.2.2.2.1.trans_lt (hsum_lt_half n))
    let hex := exists_perfect_subset_sdiff_lt_oscillationWithin μ hf st.2.2.1 hpos_st
      (hε_pos n) (hα_pos n)
    let S' := hex.choose
    have hS' := hex.choose_spec
    refine ⟨⟨S', hS'.1.trans st.2.1, hS'.2.1, ?_, fun m hm ↦ ?_⟩, hS'.1, hS'.2.2.1⟩
    · have hsub : P \ S' ⊆ (P \ st.1) ∪ (st.1 \ S') := fun x ⟨hxP, hxS'⟩ ↦
        (em (x ∈ st.1)).elim (fun hxst ↦ Or.inr ⟨hxst, hxS'⟩) (fun hxst ↦ Or.inl ⟨hxP, hxst⟩)
      rw [Finset.sum_range_succ]
      exact (measure_mono hsub).trans
        ((measure_union_le _ _).trans (add_le_add st.2.2.2.1 hS'.2.2.1.le))
    · have hmn : m = n := Nat.succ.inj hm.symm
      exact hmn ▸ hS'.2.2.2
  let seq : ∀ k : ℕ, State k := fun k ↦ Nat.rec
    ⟨P, Subset.rfl, hP_perf, by simp, fun m hm ↦ absurd hm (Nat.succ_ne_zero m).symm⟩
    (fun n st ↦ (stepState n st).1) k
  let S : ℕ → Set X := fun k ↦ (seq k).1
  have hS_sdiff : ∀ n, μ (S n \ S (n + 1)) < ε n := fun n ↦ (stepState n (seq n)).2.2
  let S_inf : Set X := ⋂ n : ℕ, S n
  have hS_inf_sub : S_inf ⊆ P := (iInter_subset S 0).trans (seq 0).2.1
  have hS_inf_cl : IsClosed S_inf := isClosed_iInter fun n ↦ (seq n).2.2.1.closed
  have hP_sdiff_sub : P \ S_inf ⊆ (S 0 \ S 1) ∪ ⋃ n : ℕ, (S (n + 1) \ S (n + 2)) := by
    intro x ⟨hxP, hxInf⟩
    rw [mem_iInter, not_forall] at hxInf
    let m := Nat.find hxInf
    have hm_not : x ∉ S m := Nat.find_spec hxInf
    have hm_ne0 : m ≠ 0 := fun hm0 ↦ by
      have hx0 : x ∉ S 0 := hm0 ▸ hm_not
      exact hx0 hxP
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
    have hkl : k < Nat.find hxInf := by change k < m; omega
    have hxk : x ∈ S k := by
      by_contra hnot
      exact Nat.find_min hxInf hkl hnot
    rcases k with _ | j
    · have hm1 : m = 1 := hk
      exact Or.inl ⟨hxk, hm1 ▸ hm_not⟩
    · have hmj : m = j + 2 := hk
      exact Or.inr (mem_iUnion.mpr ⟨j, hxk, hmj ▸ hm_not⟩)
  have hquart : (2⁻¹ : ℝ≥0∞) ^ 2 = 4⁻¹ := by
    rw [sq, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hμ_tail : (∑' n : ℕ, μ (S (n + 1) \ S (n + 2))) ≤ μ P * 4⁻¹ := by
    calc ∑' n : ℕ, μ (S (n + 1) \ S (n + 2))
      _ ≤ ∑' n : ℕ, ε (n + 1) :=
          Summable.tsum_le_tsum (fun n ↦ (hS_sdiff (n + 1)).le)
            CompleteLattice.summable CompleteLattice.summable
      _ = μ P * ((2⁻¹ : ℝ≥0∞) ^ 3 * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n) := by
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          dsimp [ε]
          rw [show n + 1 + 2 = 3 + n by omega, pow_add]
      _ = μ P * 4⁻¹ := by
          rw [htsum_half, pow_succ (2⁻¹ : ℝ≥0∞) 2, mul_assoc (2⁻¹ ^ 2), hhalf_mul_two, mul_one,
            hquart]
  have hμ_diff_lt : μ (P \ S_inf) < μ P / 2 := by
    have h0_lt : μ (S 0 \ S 1) < μ P * 4⁻¹ := by
      simpa [ε, hquart] using hS_sdiff 0
    have hle : μ (P \ S_inf) ≤ μ (S 0 \ S 1) + ∑' n : ℕ, μ (S (n + 1) \ S (n + 2)) :=
      (measure_mono hP_sdiff_sub).trans
        ((measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _)))
    have hquart_add : μ P * 4⁻¹ + μ P * 4⁻¹ = μ P / 2 := by
      rw [← mul_add, ENNReal.div_eq_inv_mul, mul_comm (2 : ℝ≥0∞)⁻¹]
      congr 1
      have h4_mul_2 : (4⁻¹ : ℝ≥0∞) * 2 = 2⁻¹ := by
        rw [← hquart, sq, mul_assoc, hhalf_mul_two, mul_one]
      calc (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 4⁻¹ * (1 + 1) := by rw [mul_add, mul_one]
        _ = 2⁻¹ := by rw [one_add_one_eq_two, h4_mul_2]
    refine hle.trans_lt ?_
    rw [← hquart_add]
    exact ENNReal.add_lt_add_of_lt_of_le
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hμP_fin (by norm_num : (4⁻¹ : ℝ≥0∞) ≠ ∞)) hμ_tail)
      h0_lt hμ_tail
  have hμ_Sinf : 0 < μ S_inf := measure_pos_of_sdiff_lt_half_local hμP hμP_fin hμ_diff_lt
  have hf_Sinf : ContinuousOn f S_inf := by
    rw [continuousOn_iff_forall_oscillationWithin_eq_zero]
    intro x hx
    refine oscillationWithin_eq_zero_of_forall_pos_lt fun β hβ ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hβ
    have hx_n1 : x ∈ S (n + 1) := mem_iInter.mp hx (n + 1)
    have hosc_n1 : oscillationWithin f (S (n + 1)) x < ENNReal.ofReal (α n) :=
      (seq (n + 1)).2.2.2.2 n rfl x hx_n1
    exact ((oscillationWithin_mono_set (iInter_subset S (n + 1)) f x).trans_lt hosc_n1).trans_le
      (ENNReal.ofReal_le_ofReal hn.le)
  let Q : Set X := condensationKernel S_inf
  refine ⟨Q, ⟨perfect_condensationKernel hS_inf_cl, ?_⟩,
    (condensationKernel_subset S_inf).trans hS_inf_sub,
    hf_Sinf.mono (condensationKernel_subset S_inf)⟩
  rwa [measure_condensationKernel_eq]

/-- On a Polish space `X` with a finite atomless Borel measure `μ`, if `f : X → ℝ` satisfies
`HasHSOP (perfPos μ) f`, then `f` is `μ`-completion measurable (`NullMeasurable f μ`). -/
theorem HasHSOP.nullMeasurable {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {f : X → ℝ} (hf : HasHSOP (perfPos μ) f) : NullMeasurable f μ :=
  (nullMeasurable_iff_hasHCRP_perfPos μ).mpr (hf.hasHCRP_perfPos μ)

/-- Equivalence of `HasHSOP (perfPos μ) f` and `HasHCRP (perfPos μ) f` on a Polish space `X` for a
finite atomless Borel measure `μ`. -/
theorem hasHSOP_perfPos_iff_hasHCRP_perfPos {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {f : X → ℝ} : HasHSOP (perfPos μ) f ↔ HasHCRP (perfPos μ) f :=
  ⟨HasHSOP.hasHCRP_perfPos μ, HasHCRP.hasHSOP⟩

private lemma isGδ_biUnion_of_pairwiseDisjoint_isOpen {X : Type*} [TopologicalSpace X]
    {𝒥 : Set (Set X)} (hdisj : 𝒥.PairwiseDisjoint id) (hopen : ∀ V ∈ 𝒥, IsOpen V)
    {Q : ∀ V ∈ 𝒥, Set X} (hsub : ∀ (V) (hV : V ∈ 𝒥), Q V hV ⊆ V)
    (hgδ : ∀ (V) (hV : V ∈ 𝒥), IsGδ (Q V hV)) :
    IsGδ (⋃ (V) (hV : V ∈ 𝒥), Q V hV) := by
  classical
  choose O hO_open hO_eq using fun (V : 𝒥) ↦ isGδ_iff_eq_iInter_nat.mp (hgδ V.1 V.2)
  have heq : (⋃ (V) (hV : V ∈ 𝒥), Q V hV) = ⋂ n : ℕ, ⋃ V : 𝒥, (O V n ∩ V.1) := by
    ext x
    simp only [mem_iUnion, mem_iInter, mem_inter_iff]
    refine ⟨fun ⟨V, hV, hxQ⟩ n ↦ ⟨⟨V, hV⟩, ?_, hsub V hV hxQ⟩, fun hall ↦ ?_⟩
    · have hxI : x ∈ ⋂ m : ℕ, O ⟨V, hV⟩ m := hO_eq ⟨V, hV⟩ ▸ hxQ
      exact mem_iInter.mp hxI n
    · obtain ⟨V₀, _, hxV₀⟩ := hall 0
      refine ⟨V₀.1, V₀.2, ?_⟩
      rw [hO_eq V₀, mem_iInter]
      intro n
      obtain ⟨Vₙ, hxOₙ, hxVₙ⟩ := hall n
      have hV_eq : Vₙ = V₀ := by
        apply Subtype.ext
        by_contra hne
        exact Set.disjoint_left.mp (hdisj Vₙ.2 V₀.2 hne) hxVₙ hxV₀
      exact hV_eq ▸ hxOₙ
  rw [heq]
  exact IsGδ.iInter_of_isOpen fun n ↦ isOpen_iUnion fun V ↦ (hO_open V n).inter (hopen V.1 V.2)

private lemma exists_gRes_subset_oscillationWithin {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {f : X → ℝ} (hf : HasHSOP (gRes X) f) {G U : Set X} (hG_gδ : IsGδ G)
    (hUo : IsOpen U) (hUG : IsMeagre (U \ G)) {α : ℝ} (hα : 0 < α) :
    ∃ H : Set X, IsGδ H ∧ H ⊆ G ∧ IsMeagre (U \ H) ∧
      ∀ x ∈ H, oscillationWithin f H x < ENNReal.ofReal α := by
  classical
  let GoodSet : Set X → Prop := fun V ↦
    IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∃ Q ⊆ G ∩ V, IsGδ Q ∧ IsMeagre (V \ Q) ∧
        ∀ x ∈ Q, oscillationWithin f Q x < ENNReal.ofReal α
  let Fam : Set (Set (Set X)) :=
    {𝒥 : Set (Set X) | (∀ V ∈ 𝒥, GoodSet V) ∧ 𝒥.PairwiseDisjoint id}
  obtain ⟨𝒥, _, h𝒥_max⟩ := zorn_subset_nonempty Fam
    (fun c hc_sub hc_chain _ ↦ ⟨⋃₀ c, ⟨fun V ⟨𝒥', h𝒥'c, hV⟩ ↦ (hc_sub h𝒥'c).1 V hV,
      fun V₁ ⟨𝒥₁, h₁, hV₁⟩ V₂ ⟨𝒥₂, h₂, hV₂⟩ hne ↦
        (hc_chain.total h₁ h₂).elim (fun h12 ↦ (hc_sub h₂).2 (h12 hV₁) hV₂ hne)
          (fun h21 ↦ (hc_sub h₁).2 hV₁ (h21 hV₂) hne)⟩,
      fun _ hmem ↦ subset_sUnion_of_mem hmem⟩)
    ∅ ⟨fun _ hm ↦ hm.elim, pairwiseDisjoint_empty⟩
  have h𝒥_good := h𝒥_max.1.1
  have h𝒥_disj := h𝒥_max.1.2
  have h𝒥_cnt : 𝒥.Countable :=
    h𝒥_disj.countable_of_isOpen (fun V hV ↦ (h𝒥_good V hV).1) (fun V hV ↦ (h𝒥_good V hV).2.1)
  let W : Set X := ⋃ V ∈ 𝒥, V
  have hW_open : IsOpen W := isOpen_biUnion fun V hV ↦ (h𝒥_good V hV).1
  have hU_sub_clW : U ⊆ closure W := by
    intro x hxU
    by_contra hx_not_cl
    let U₀ : Set X := U ∩ (closure W)ᶜ
    have hU₀_open : IsOpen U₀ := hUo.inter isClosed_closure.isOpen_compl
    have hU₀_ne : U₀.Nonempty := ⟨x, hxU, hx_not_cl⟩
    have hsub_GU₀ : U₀ \ (G ∩ U₀) ⊆ U \ G := fun y hy ↦ ⟨hy.1.1, fun hyG ↦ hy.2 ⟨hyG, hy.1⟩⟩
    have hGU₀_mem : G ∩ U₀ ∈ gRes X :=
      ⟨hG_gδ.inter hU₀_open.isGδ, U₀, hU₀_open, hU₀_ne, inter_subset_right,
        IsMeagre.mono hsub_GU₀ hUG⟩
    obtain ⟨Q, hQ_mem, hQ_sub, hQ_osc⟩ := (hasHSOP_iff _ _).mp hf α hα (G ∩ U₀) hGU₀_mem
    have hQ_ne : Q.Nonempty := nonempty_of_mem_gRes hQ_mem
    rcases hQ_mem with ⟨hQ_gδ, U₁, hU₁_open, _, hQU₁, hU₁Q⟩
    let V₁ : Set X := U₁ ∩ U₀
    have hQV₁ : Q ⊆ G ∩ V₁ := fun y hyQ ↦ ⟨(hQ_sub hyQ).1, hQU₁ hyQ, (hQ_sub hyQ).2⟩
    have hV₁_good : GoodSet V₁ :=
      ⟨hU₁_open.inter hU₀_open, hQ_ne.mono (hQV₁.trans inter_subset_right),
        inter_subset_right.trans inter_subset_left, Q, hQV₁, hQ_gδ,
        IsMeagre.mono (sdiff_le_sdiff_right inter_subset_left) hU₁Q, hQ_osc⟩
    have hV₁_disj : ∀ V ∈ 𝒥, Disjoint V₁ V := fun V hV ↦
      disjoint_left.mpr fun y hyV₁ hyV ↦ hyV₁.2.2 (subset_closure (mem_biUnion hV hyV))
    have hins : insert V₁ 𝒥 ∈ Fam :=
      ⟨fun V hV ↦ hV.elim (fun heq ↦ heq ▸ hV₁_good) (h𝒥_good V),
        h𝒥_disj.insert fun V hV _ ↦ hV₁_disj V hV⟩
    have hV₁_mem : V₁ ∈ 𝒥 :=
      ((h𝒥_max.2 hins (subset_insert V₁ 𝒥)).antisymm (subset_insert V₁ 𝒥)) ▸ mem_insert V₁ 𝒥
    exact hV₁_good.2.1.ne_empty ((hV₁_disj V₁ hV₁_mem).eq_bot_of_self)
  have hUW_nd : IsNowhereDense (U \ W) := by
    have hcl_nd : IsNowhereDense (closure W \ W) := by
      rw [(isClosed_closure.sdiff hW_open).isNowhereDense_iff, eq_empty_iff_forall_notMem]
      intro y hy
      have hy_cl : y ∈ closure W := (interior_subset hy).1
      obtain ⟨z, hz_int, hzW⟩ :=
        mem_closure_iff.mp hy_cl (interior (closure W \ W)) isOpen_interior hy
      exact (interior_subset hz_int).2 hzW
    have hsub_cl : U \ W ⊆ closure W \ W := fun y hy ↦ ⟨hU_sub_clW hy.1, hy.2⟩
    exact IsNowhereDense.mono hsub_cl hcl_nd
  choose Q hQ_sub hQ_gδ hVQ_meagre hQ_osc using fun (V : 𝒥) ↦ (h𝒥_good V.1 V.2).2.2.2
  have _ : Countable 𝒥 := h𝒥_cnt.to_subtype
  let H : Set X := ⋃ (V) (hV : V ∈ 𝒥), Q ⟨V, hV⟩
  have hH_gδ : IsGδ H := isGδ_biUnion_of_pairwiseDisjoint_isOpen h𝒥_disj
    (fun V hV ↦ (h𝒥_good V hV).1)
    (fun V hV ↦ (hQ_sub ⟨V, hV⟩).trans inter_subset_right)
    (fun V hV ↦ hQ_gδ ⟨V, hV⟩)
  have hH_sub_G : H ⊆ G := iUnion₂_subset fun V hV ↦ (hQ_sub ⟨V, hV⟩).trans inter_subset_left
  have hUH_meagre : IsMeagre (U \ H) := by
    have hsub : U \ H ⊆ (U \ W) ∪ ⋃ V : 𝒥, (V.1 \ Q V) := fun x ⟨hxU, hxH⟩ ↦ by
      by_cases hxW : x ∈ W
      · obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp hxW
        refine Or.inr (mem_iUnion.mpr ⟨⟨V, hV⟩, hxV, fun hxQ ↦ hxH ?_⟩)
        exact mem_iUnion₂.mpr ⟨V, hV, hxQ⟩
      · exact Or.inl ⟨hxU, hxW⟩
    exact IsMeagre.mono hsub (hUW_nd.isMeagre.union (isMeagre_iUnion hVQ_meagre))
  refine ⟨H, hH_gδ, hH_sub_G, hUH_meagre, fun x hxH ↦ ?_⟩
  obtain ⟨V₀, hV₀, hxQ₀⟩ := mem_iUnion₂.mp hxH
  have hxV₀ : x ∈ V₀ := (hQ_sub ⟨V₀, hV₀⟩ hxQ₀).2
  have hHV₀ : H ∩ V₀ = Q ⟨V₀, hV₀⟩ := by
    ext y
    refine ⟨fun ⟨hyH, hyV₀⟩ ↦ ?_, fun hyQ ↦ ⟨mem_iUnion₂.mpr ⟨V₀, hV₀, hyQ⟩,
      (hQ_sub ⟨V₀, hV₀⟩ hyQ).2⟩⟩
    obtain ⟨V, hV, hyQ⟩ := mem_iUnion₂.mp hyH
    have hVV₀ : V = V₀ := by
      by_contra hne
      exact Set.disjoint_left.mp (h𝒥_disj hV hV₀ hne) ((hQ_sub ⟨V, hV⟩ hyQ).2) hyV₀
    subst hVV₀
    exact hyQ
  have hQ₀V₀ : Q ⟨V₀, hV₀⟩ ∩ V₀ = Q ⟨V₀, hV₀⟩ :=
    inter_eq_left.mpr ((hQ_sub ⟨V₀, hV₀⟩).trans inter_subset_right)
  rw [oscillationWithin_congr_nhds ((h𝒥_good V₀ hV₀).1.mem_nhds hxV₀)
    (hHV₀.trans hQ₀V₀.symm) f]
  exact hQ_osc ⟨V₀, hV₀⟩ x hxQ₀

/-- On a Polish space `X`, `HasHSOP (gRes X) f` implies `HasHCRP (gRes X) f`. -/
theorem HasHSOP.hasHCRP_gRes {X : Type*} [TopologicalSpace X] [PolishSpace X] {f : X → ℝ}
    (hf : HasHSOP (gRes X) f) : HasHCRP (gRes X) f := by
  rw [hasHCRP_iff]
  rintro G ⟨hG_gδ, U, hUo, hUne, hGU, hUG⟩
  let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hα_pos (k : ℕ) : 0 < α k := by dsimp [α]; positivity
  choose H hH_gδ hH_sub hUH_meagre hH_osc using fun k : ℕ ↦
    exists_gRes_subset_oscillationWithin hf hG_gδ hUo hUG (hα_pos k)
  let H_inf : Set X := ⋂ k : ℕ, H k
  have hH_inf_gδ : IsGδ H_inf := IsGδ.iInter hH_gδ
  have hH_inf_sub : H_inf ⊆ G := (iInter_subset H 0).trans (hH_sub 0)
  have hUH_inf_meagre : IsMeagre (U \ H_inf) := by
    have heq : U \ H_inf = ⋃ k : ℕ, (U \ H k) := by
      ext x; simp [H_inf, not_forall, exists_and_left]
    rw [heq]
    exact isMeagre_iUnion hUH_meagre
  refine ⟨H_inf, ⟨hH_inf_gδ, U, hUo, hUne, hH_inf_sub.trans hGU, hUH_inf_meagre⟩, hH_inf_sub, ?_⟩
  rw [continuousOn_iff_forall_oscillationWithin_eq_zero]
  intro x hx
  refine oscillationWithin_eq_zero_of_forall_pos_lt fun β hβ ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hβ
  exact ((oscillationWithin_mono_set (iInter_subset H k) f x).trans_lt
    (hH_osc k x (mem_iInter.mp hx k))).trans_le (ENNReal.ofReal_le_ofReal hk.le)

/-- On a Polish space `X`, if `f : X → ℝ` satisfies `HasHSOP (gRes X) f`, then `f` is Baire
measurable. -/
theorem HasHSOP.isBaireMeasurable {X : Type*} [TopologicalSpace X] [PolishSpace X] {f : X → ℝ}
    (hf : HasHSOP (gRes X) f) : IsBaireMeasurable f :=
  isBaireMeasurable_iff_hasHCRP_gRes.mpr hf.hasHCRP_gRes

/-- Equivalence of `HasHSOP (gRes X) f` and `HasHCRP (gRes X) f` on any Polish space `X`. -/
theorem hasHSOP_gRes_iff_hasHCRP_gRes {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {f : X → ℝ} : HasHSOP (gRes X) f ↔ HasHCRP (gRes X) f :=
  ⟨HasHSOP.hasHCRP_gRes, HasHCRP.hasHSOP⟩

end Proposition41

/-! ### 3. Density of `perf`, `gRes`, and `selfSupportingPerfPos`, and `perfPos` counterexamples -/

section DensityAndPerfPosErratum

/-- In any regular space `X`, the family `perf X` of nonempty perfect sets is dense
(`IsDenseFamily (perf X)`). -/
theorem isDenseFamily_perf {X : Type*} [TopologicalSpace X] [RegularSpace X] :
    IsDenseFamily (perf X) := by
  rw [isDenseFamily_iff]
  rintro P ⟨hP_perf, _⟩ x hxP U hU
  obtain ⟨F, hF_nhds, hF_cl, hF_sub⟩ := exists_mem_nhds_isClosed_subset hU
  have hxV : x ∈ interior F := mem_interior_iff_mem_nhds.mpr hF_nhds
  obtain ⟨hQ_perf, hQ_ne⟩ := hP_perf.closure_nhds_inter x hxP hxV isOpen_interior
  refine ⟨closure (interior F ∩ P), ⟨hQ_perf, hQ_ne⟩, fun y hy ↦ ?_⟩
  exact ⟨hP_perf.closed.closure_subset_iff.mpr inter_subset_right hy,
    hF_sub (hF_cl.closure_subset_iff.mpr (inter_subset_left.trans interior_subset) hy)⟩

/-- In any topological space `X`, the family `gRes X` of locally comeager `G_δ` sets is dense
(`IsDenseFamily (gRes X)`). -/
theorem isDenseFamily_gRes {X : Type*} [TopologicalSpace X] : IsDenseFamily (gRes X) := by
  rw [isDenseFamily_iff]
  rintro G ⟨hG_gδ, U, hUo, _, hGU, hUG⟩ x hxG V hV
  obtain ⟨V₀, hV₀V, hV₀o, hxV₀⟩ := mem_nhds_iff.mp hV
  let W : Set X := U ∩ V₀
  have hsub_W : W \ (G ∩ W) ⊆ U \ G := fun y hy ↦ ⟨hy.1.1, fun hyG ↦ hy.2 ⟨hyG, hy.1⟩⟩
  exact ⟨G ∩ W, ⟨hG_gδ.inter (hUo.inter hV₀o).isGδ, W, hUo.inter hV₀o,
    ⟨x, hGU hxG, hxV₀⟩, inter_subset_right, IsMeagre.mono hsub_W hUG⟩,
    fun y hy ↦ ⟨hy.1, hV₀V hy.2.2⟩⟩

/-- The self-supporting subfamily `(Perf⁺)_supp` of `perfPos μ`: perfect sets `P` of positive
`μ`-measure that coincide with their relative measure support (`relMeasureSupport μ P = P`). -/
def selfSupportingPerfPos {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) : Set (Set X) :=
  {P : Set X | Perfect P ∧ 0 < μ P ∧ relMeasureSupport μ P = P}

theorem selfSupportingPerfPos_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) :
    selfSupportingPerfPos μ =
      {P : Set X | Perfect P ∧ 0 < μ P ∧ relMeasureSupport μ P = P} := by rfl

@[simp, grind =] theorem mem_selfSupportingPerfPos_iff {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {P : Set X} :
    P ∈ selfSupportingPerfPos μ ↔ Perfect P ∧ 0 < μ P ∧ relMeasureSupport μ P = P := by rfl

/-- `selfSupportingPerfPos μ` is a subfamily of `perfPos μ`. -/
theorem selfSupportingPerfPos_subset_perfPos {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) : selfSupportingPerfPos μ ⊆ perfPos μ :=
  fun _ hP ↦ ⟨hP.1, hP.2.1⟩

/-- Every member of `selfSupportingPerfPos μ` is nonempty. -/
theorem nonempty_of_mem_selfSupportingPerfPos {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {P : Set X} (hP : P ∈ selfSupportingPerfPos μ) : P.Nonempty :=
  nonempty_of_mem_perfPos (selfSupportingPerfPos_subset_perfPos μ hP)

/-- Every member of `selfSupportingPerfPos μ` is closed. -/
theorem isClosed_of_mem_selfSupportingPerfPos {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {P : Set X} (hP : P ∈ selfSupportingPerfPos μ) : IsClosed P := hP.1.closed

/-- Coinitiality of `selfSupportingPerfPos μ` inside `perfPos μ` on a second-countable space under
an atomless measure `μ`: every `P ∈ perfPos μ` contains `relMeasureSupport μ P` as a member of
`selfSupportingPerfPos μ` with the same `μ`-measure. -/
theorem exists_mem_selfSupportingPerfPos_subset {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] (μ : Measure X) [NullSingletonClass μ]
    {P : Set X} (hP : P ∈ perfPos μ) :
    ∃ Q ∈ selfSupportingPerfPos μ, Q ⊆ P ∧ μ Q = μ P :=
  ⟨relMeasureSupport μ P,
    ⟨perfect_relMeasureSupport μ hP.1.closed,
      (measure_relMeasureSupport_eq μ P).symm ▸ hP.2, relMeasureSupport_idem μ P⟩,
    relMeasureSupport_subset μ P, measure_relMeasureSupport_eq μ P⟩

/-- On a regular second-countable space with an atomless Borel measure `μ`, the self-supporting
subfamily `selfSupportingPerfPos μ` satisfies `IsDenseFamily`. -/
theorem isDenseFamily_selfSupportingPerfPos {X : Type*} [TopologicalSpace X] [RegularSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] (μ : Measure X) [NullSingletonClass μ] :
    IsDenseFamily (selfSupportingPerfPos μ) := by
  rw [isDenseFamily_iff]
  rintro P ⟨hP_perf, _, hP_supp⟩ x hxP U hU
  obtain ⟨F, hF_nhds, hF_cl, hF_sub⟩ := exists_mem_nhds_isClosed_subset hU
  have hx_supp : x ∈ relMeasureSupport μ P := hP_supp.symm ▸ hxP
  have hPF_pos : 0 < μ (P ∩ F) := (mem_relMeasureSupport_iff.mp hx_supp).2 F hF_nhds
  let Q : Set X := relMeasureSupport μ (P ∩ F)
  refine ⟨Q, ⟨perfect_relMeasureSupport μ (hP_perf.closed.inter hF_cl),
    (measure_relMeasureSupport_eq μ (P ∩ F)).symm ▸ hPF_pos, relMeasureSupport_idem μ (P ∩ F)⟩,
    (relMeasureSupport_subset μ (P ∩ F)).trans (inter_subset_inter_right P hF_sub)⟩

/-- The ternary Cantor set `cantorSet ⊆ ℝ` is perfect. -/
theorem perfect_cantorSet : Perfect cantorSet := by
  let e := cantorSetHomeomorphNatToBool.symm
  refine ⟨isClosed_cantorSet, preperfect_iff_nhds.mpr fun x hx U hU ↦ ?_⟩
  let w : ℕ → Bool := cantorSetHomeomorphNatToBool ⟨x, hx⟩
  have hew : (e w : ℝ) = x := by
    change ((cantorSetHomeomorphNatToBool.symm (cantorSetHomeomorphNatToBool ⟨x, hx⟩) :
      cantorSet) : ℝ) = x
    simp
  let wSeq : ℕ → ℕ → Bool := fun n ↦ Function.update w n (!w n)
  have htend : Tendsto wSeq atTop (𝓝 w) :=
    tendsto_pi_nhds.mpr fun k ↦ tendsto_atTop_of_eventually_const (i₀ := k + 1)
      fun n (hn : k + 1 ≤ n) ↦ Function.update_of_ne (f := w) (Nat.ne_of_gt hn).symm (!w n)
  have hcont : Continuous (fun z : ℕ → Bool ↦ (e z : ℝ)) :=
    continuous_subtype_val.comp e.continuous
  have hlim : Tendsto (fun z : ℕ → Bool ↦ (e z : ℝ)) (𝓝 w) (𝓝 x) := hew ▸ hcont.tendsto w
  obtain ⟨n, hnU⟩ := (hlim.comp htend).eventually hU |>.exists
  refine ⟨(e (wSeq n) : ℝ), ⟨hnU, (e (wSeq n)).2⟩, fun heq ↦ ?_⟩
  have hsub_eq : e (wSeq n) = e w := Subtype.ext (heq.trans hew.symm)
  have hc : wSeq n n = w n := congrFun (e.injective hsub_eq) n
  simp [wSeq] at hc

private lemma perfect_cantorSet_union_Icc_two_three : Perfect (cantorSet ∪ Icc (2 : ℝ) 3) := by
  have hpc := perfect_cantorSet
  have hIcc_perf : Perfect (Icc (2 : ℝ) 3) :=
    ⟨isClosed_Icc, isPreconnected_Icc.preperfect_of_nontrivial
      ⟨2, ⟨le_rfl, by norm_num⟩, 3, ⟨by norm_num, le_rfl⟩, by norm_num⟩⟩
  exact ⟨isClosed_cantorSet.union isClosed_Icc, fun x hx ↦ hx.elim
    (fun hxc ↦ (hpc.acc x hxc).mono (principal_mono.mpr subset_union_left))
    (fun hxi ↦ (hIcc_perf.acc x hxi).mono (principal_mono.mpr subset_union_right))⟩

/-- Counterexample on `ℝ` for `μ₀ = volume.restrict (Icc 0 3)`: `μ₀` is a finite atomless Borel
measure on the Polish space `ℝ` without isolated points, yet `perfPos μ₀` is not a dense family
(`¬ IsDenseFamily (perfPos μ₀)`), witnessed by `P = cantorSet ∪ Icc 2 3` at `0 ∈ P`. -/
theorem not_isDenseFamily_perfPos_restrict_real :
    IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 3)) ∧
      NullSingletonClass (volume.restrict (Icc (0 : ℝ) 3)) ∧
      ¬ IsDenseFamily (perfPos (volume.restrict (Icc (0 : ℝ) 3))) := by
  let μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 3)
  have hfin : IsFiniteMeasure μ₀ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hfin, inferInstance, fun hDense ↦ ?_⟩
  let P : Set ℝ := cantorSet ∪ Icc (2 : ℝ) 3
  have hP_pos : 0 < μ₀ P := by
    have hIcc : μ₀ (Icc (2 : ℝ) 3) = 1 := by
      rw [Measure.restrict_apply measurableSet_Icc,
        inter_eq_self_of_subset_left (Icc_subset_Icc (by norm_num) le_rfl), Real.volume_Icc]
      norm_num
    exact (zero_lt_one.trans_eq hIcc.symm).trans_le (measure_mono subset_union_right)
  obtain ⟨Q, ⟨_, hμQ⟩, hQ_sub⟩ := (isDenseFamily_iff _).mp hDense P
    ⟨perfect_cantorSet_union_Icc_two_three, hP_pos⟩ 0 (Or.inl zero_mem_cantorSet) (Iio (2 : ℝ))
    (Iio_mem_nhds zero_lt_two)
  have hPU_sub : P ∩ Iio (2 : ℝ) ⊆ cantorSet := by
    rintro y ⟨hyc | ⟨hy2, _⟩, hy_lt⟩
    · exact hyc
    · linarith [mem_Iio.mp hy_lt]
  have hμQ_zero : μ₀ Q = 0 := nonpos_iff_eq_zero.mp <|
    (measure_mono (hQ_sub.trans hPU_sub)).trans <|
      (Measure.restrict_le_self _).trans_eq TauCeti.volume_cantorSet
  exact hμQ.ne' hμQ_zero

/-- Stronger counterexample on `ℝ`: there exists a finite atomless Borel measure `μ` on `ℝ` that is
strictly positive on every nonempty open set (`μ.IsOpenPosMeasure`), yet `perfPos μ` still fails
`IsDenseFamily` (`¬ IsDenseFamily (perfPos μ)`). -/
theorem exists_isFiniteMeasure_isOpenPosMeasure_not_isDenseFamily_perfPos_real :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ NullSingletonClass μ ∧ μ.IsOpenPosMeasure ∧
      ¬ IsDenseFamily (perfPos μ) := by
  let ν : ℕ → Measure ℝ := fun n ↦
    ((4⁻¹ : ℝ≥0∞) ^ (n + 1)) • volume.restrict (Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1))
  let μ : Measure ℝ := Measure.sum ν
  have h2n_le (n : ℕ) : 2 * (n + 1) ≤ 2 ^ (n + 2) := by
    induction n with
    | zero => norm_num
    | succ k ih => rw [pow_succ _ (k + 2)]; omega
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [Measure.sum_apply_of_countable]
    have hbound (n : ℕ) : ν n univ ≤ 2 * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
      simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo]
      have hlen : (n : ℝ) + 1 - (-(n : ℝ) - 1) = (2 * (n + 1) : ℕ) := by push_cast; ring
      rw [hlen, ENNReal.ofReal_natCast]
      have hcast : ((2 * (n + 1) : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (n + 2) := by exact_mod_cast h2n_le n
      have h4 : (4⁻¹ : ℝ≥0∞) = 2⁻¹ * 2⁻¹ := by
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
      have hmul2 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
      calc (4⁻¹ : ℝ≥0∞) ^ (n + 1) * ((2 * (n + 1) : ℕ) : ℝ≥0∞)
        _ ≤ (4⁻¹ : ℝ≥0∞) ^ (n + 1) * (2 : ℝ≥0∞) ^ (n + 2) := by gcongr
        _ = ((2⁻¹ : ℝ≥0∞) ^ (n + 1) * (2⁻¹ : ℝ≥0∞) ^ (n + 1)) * ((2 : ℝ≥0∞) ^ (n + 1) * 2) := by
            rw [h4, mul_pow, pow_succ (2 : ℝ≥0∞) (n + 1)]
        _ = 2 * ((2⁻¹ : ℝ≥0∞) ^ (n + 1) * ((2⁻¹ * 2) ^ (n + 1))) := by rw [mul_pow]; ring
        _ = 2 * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by rw [hmul2, one_pow, mul_one]
    have htsum_lt : (∑' n : ℕ, (2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 1)) < ∞ := by
      have h2_inv : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      have hrew : (fun n : ℕ ↦ (2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 1)) =
          fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n := by
        ext n; rw [pow_succ', ← mul_assoc, h2_inv, one_mul]
      have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
        refine ENNReal.sub_eq_of_eq_add (by norm_num) ?_
        calc (1 : ℝ≥0∞) = (1 + 1) * 2⁻¹ := by rw [one_add_one_eq_two, h2_inv]
          _ = 2⁻¹ + 2⁻¹ := by rw [add_mul, one_mul]
      rw [hrew, ENNReal.tsum_geometric, hsub, inv_inv]
      norm_num
    exact (Summable.tsum_le_tsum hbound CompleteLattice.summable
      CompleteLattice.summable).trans_lt htsum_lt⟩
  have hatom : NullSingletonClass μ := ⟨fun x ↦ by
    rw [Measure.sum_apply _ (measurableSet_singleton x)]
    have h0 (n : ℕ) : ν n {x} = 0 := by
      simp only [ν, smul_apply, smul_eq_mul]
      have hs0 : (volume.restrict (Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1))) {x} = 0 :=
        measure_singleton x
      rw [hs0, mul_zero]
    simp [h0]⟩
  have hopenPos : μ.IsOpenPosMeasure := ⟨fun U hUo ⟨y, hyU⟩ hμU0 ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt |y|
    have hyI : y ∈ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) := ⟨by linarith [abs_lt.mp hn],
      by linarith [abs_lt.mp hn]⟩
    have hpos_vol : 0 < volume (U ∩ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1)) :=
      (hUo.inter isOpen_Ioo).measure_pos volume ⟨y, hyU, hyI⟩
    have hνn_pos : 0 < ν n U := by
      simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply hUo.measurableSet]
      exact ENNReal.mul_pos (pow_ne_zero (n + 1) (by norm_num)) hpos_vol.ne'
    exact (hνn_pos.trans_le (Measure.le_sum ν n U)).ne' hμU0⟩
  refine ⟨μ, hfin, hatom, hopenPos, fun hDense ↦ ?_⟩
  let P : Set ℝ := cantorSet ∪ Icc (2 : ℝ) 3
  have hP_pos : 0 < μ P :=
    (isOpen_Ioo.measure_pos μ ⟨5 / 2, by norm_num, by norm_num⟩).trans_le
      (measure_mono (Ioo_subset_Icc_self.trans subset_union_right))
  obtain ⟨Q, ⟨_, hμQ⟩, hQ_sub⟩ := (isDenseFamily_iff _).mp hDense P
    ⟨perfect_cantorSet_union_Icc_two_three, hP_pos⟩ 0 (Or.inl zero_mem_cantorSet) (Iio (2 : ℝ))
    (Iio_mem_nhds zero_lt_two)
  have hPU_sub : P ∩ Iio (2 : ℝ) ⊆ cantorSet := by
    rintro y ⟨hyc | ⟨hy2, _⟩, hy_lt⟩
    · exact hyc
    · linarith [mem_Iio.mp hy_lt]
  have hμ_cantor : μ cantorSet = 0 := by
    rw [Measure.sum_apply _ isClosed_cantorSet.measurableSet]
    have h0 (n : ℕ) : ν n cantorSet = 0 := by
      simp only [ν, smul_apply, smul_eq_mul]
      have hc0 : (volume.restrict (Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1))) cantorSet = 0 :=
        nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq TauCeti.volume_cantorSet)
      rw [hc0, mul_zero]
    simp [h0]
  exact hμQ.ne' (measure_mono_null (hQ_sub.trans hPU_sub) hμ_cantor)

end DensityAndPerfPosErratum

end Papers.arxiv_2405_15263

end
