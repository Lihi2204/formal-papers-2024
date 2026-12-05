module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, "Boundedness of some
   convolution-type operators on metric measure spaces", arXiv:2403.10437,
   https://arxiv.org/abs/2403.10437v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import TauCeti.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Metric Measure Spaces, Besicovitch Families, and Metric Convolutions

This module develops the foundational definitions and structural theorems for metric measure
spaces, metric convolutions, signed filter convolutions, averaging operators, Besicovitch ball
families, equal-radius Besicovitch constants, and adapted filters, proved in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2403_10437.IsTauAdditive`, `Papers.arxiv_2403_10437.HasFullSupport`,
  `Papers.arxiv_2403_10437.IsBoundedFiniteMeasure`, `Papers.arxiv_2403_10437.IsMetricMeasure`:
  $\tau$-additivity, full topological support, finiteness on bounded Borel sets, and metric measure
  spaces.
* `Papers.arxiv_2403_10437.separableSpace_support_of_isBoundedFiniteMeasure` and
  `Papers.arxiv_2403_10437.isTauAdditive_iff_hasFullSupport_of_isBoundedFiniteMeasure`:
  separability of $\mathrm{supp}\,\mu$ and the equivalence between $\tau$-additivity and full
  support for boundedly finite Borel measures on metric spaces.
* `Papers.arxiv_2403_10437.IsBoundedLocallyIntegrable`,
  `Papers.arxiv_2403_10437.openMetricConv`, `Papers.arxiv_2403_10437.closedMetricConv`,
  `Papers.arxiv_2403_10437.IsTauAdditiveSigned`, `Papers.arxiv_2403_10437.openFilterConv`,
  `Papers.arxiv_2403_10437.closedFilterConv`, `Papers.arxiv_2403_10437.openAveragingOp`,
  `Papers.arxiv_2403_10437.closedAveragingOp`: bounded local integrability, metric convolutions,
  signed filter convolutions, and ball averaging operators.
* `Papers.arxiv_2403_10437.IsUniformlyBoundedOpenBallCover`,
  `Papers.arxiv_2403_10437.IsCenteredOpenBallCover`,
  `Papers.arxiv_2403_10437.IsOpenBesicovitchFamily`,
  `Papers.arxiv_2403_10437.IsOpenEqualRadiusBesicovitchFamily` (and closed counterparts),
  `Papers.arxiv_2403_10437.equalRadiusBesicovitchConst`,
  `Papers.arxiv_2403_10437.HasEqualRadiusBesicovitch`,
  `Papers.arxiv_2403_10437.openEqualRadiusBesicovitchConst_eq_closedEqualRadiusBesicovitchConst`,
  and `Papers.arxiv_2403_10437.equalRadiusBesicovitchConst_pi_fin`.
* `Papers.arxiv_2403_10437.IsOpenAdaptedFilter`,
  `Papers.arxiv_2403_10437.IsClosedAdaptedFilter`, and support inclusion into
  $\mathrm{supp}\,\mu$.

## Source correspondence

* Unlabelled Definition 1.1: `IsTauAdditive`, `IsBoundedFiniteMeasure`, `IsMetricMeasure`.
* Definition 1.2: `IsBoundedLocallyIntegrable`,
  `IsBoundedLocallyIntegrable.aestronglyMeasurable`, `openMetricConv`, `closedMetricConv`.
* Definition 1.3: `IsTauAdditiveSigned`, `openFilterConv`,
  `closedFilterConv`.
* Definition 2.1 and Bogachev Proposition 7.2.10 discussion: `HasFullSupport`,
  `IsTauAdditive.hasFullSupport`, `separableSpace_support_of_isBoundedFiniteMeasure`,
  `isTauAdditive_iff_hasFullSupport_of_isBoundedFiniteMeasure`.
* Definition 2.2: `openAveragingOp`, `closedAveragingOp`.
* Definition 2.3 and $(0, 1)$ illustration: `IsUniformlyBoundedOpenBallCover`,
  `IsUniformlyBoundedClosedBallCover`, `IsCenteredOpenBallCover`, `IsCenteredClosedBallCover`,
  `isUniformlyBoundedOpenBallCover_singleton_univ_Ioo`,
  `isCenteredOpenBallCover_singleton_univ_Ioo`, `singleton_univ_eq_range_ball_inv_Ioo`.
* Definition 2.4, `[Al2, Proposition 4.6]`, and `[Sw, Proposition 23]`:
  `IsOpenBesicovitchFamily`, `IsClosedBesicovitchFamily`, `IsOpenEqualRadiusBesicovitchFamily`,
  `IsClosedEqualRadiusBesicovitchFamily`, `openEqualRadiusBesicovitchConst`,
  `closedEqualRadiusBesicovitchConst`, `equalRadiusBesicovitchConst`, `HasEqualRadiusBesicovitch`,
  `openEqualRadiusBesicovitchConst_eq_closedEqualRadiusBesicovitchConst`,
  `equalRadiusBesicovitchConst_pi_fin`, `equalRadiusBesicovitchConst_plane_linf`.
* Definition 2.10 and filter support remark: `IsOpenAdaptedFilter`,
  `IsClosedAdaptedFilter`, `IsOpenAdaptedFilter.image_support_subset`,
  `IsClosedAdaptedFilter.image_support_subset`.
* Section 3 (`Some remainders on the notion of \tau-additivity`):
  `IsTauAdditive.of_hereditarilyLindelofSpace`, `IsTauAdditive.of_separableSpace`,
  `IsTauAdditive.of_innerRegularWRT_isCompact_isOpen`, `IsTauAdditive.of_innerRegular`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_10437

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### $\tau$-additivity, full support, bounded finiteness, and metric measure spaces -/

/-- A measure $\mu$ on a topological measurable space is $\tau$-additive ($\tau$-smooth) if for
every collection $\mathcal{C}$ of open sets, $\mu(\bigcup \mathcal{C})$ equals the supremum of the
measures of finite subunions from $\mathcal{C}$. -/
def IsTauAdditive {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ 𝒞 : Set (Set X), (∀ U ∈ 𝒞, IsOpen U) →
    μ (⋃₀ 𝒞) = ⨆ (ℱ : Finset (Set X)) (_ : (↑ℱ : Set (Set X)) ⊆ 𝒞), μ (⋃ U ∈ ℱ, U)

/-- Explicit unfolding of `IsTauAdditive`. -/
theorem isTauAdditive_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) :
    IsTauAdditive μ ↔ ∀ 𝒞 : Set (Set X), (∀ U ∈ 𝒞, IsOpen U) →
      μ (⋃₀ 𝒞) = ⨆ (ℱ : Finset (Set X)) (_ : (↑ℱ : Set (Set X)) ⊆ 𝒞), μ (⋃ U ∈ ℱ, U) :=
  Iff.rfl

private lemma biUnion_finset_subset_sUnion {X : Type*} {𝒞 : Set (Set X)} {ℱ : Finset (Set X)}
    (hℱ : (↑ℱ : Set (Set X)) ⊆ 𝒞) : (⋃ U ∈ ℱ, U) ⊆ ⋃₀ 𝒞 :=
  iUnion₂_subset fun _ hU ↦ subset_sUnion_of_mem (hℱ hU)

/-- Universe-polymorphic indexed-union formulation of $\tau$-additivity for open families. -/
theorem IsTauAdditive.measure_iUnion {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsTauAdditive μ) {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) : μ (⋃ i, U i) = ⨆ s : Finset ι, μ (⋃ i ∈ s, U i) := by
  classical
  have hsU : ⋃ i, U i = ⋃₀ Set.range U := by ext x; simp
  rw [hsU, hμ (Set.range U) (by rintro _ ⟨i, rfl⟩; exact hU i)]
  apply le_antisymm
  · refine iSup₂_le fun ℱ hℱ ↦ ?_
    choose idx hidx using fun V : ℱ ↦ hℱ V.2
    refine le_iSup_of_le (ℱ.attach.image idx) (measure_mono fun x hx ↦ ?_)
    rcases mem_iUnion₂.mp hx with ⟨V, hVℱ, hxV⟩
    refine mem_iUnion₂.mpr ⟨idx ⟨V, hVℱ⟩, Finset.mem_image_of_mem idx (Finset.mem_attach _ _), ?_⟩
    rwa [hidx ⟨V, hVℱ⟩]
  · refine iSup_le fun s ↦ le_iSup₂_of_le (s.image U) (by simp [Finset.coe_image])
      (measure_mono fun x hx ↦ ?_)
    rcases mem_iUnion₂.mp hx with ⟨i, his, hxi⟩
    exact mem_iUnion₂.mpr ⟨U i, Finset.mem_image_of_mem U his, hxi⟩

/-- Indexed-family characterization of $\tau$-additivity. -/
theorem isTauAdditive_iff_iUnion.{u} {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) : IsTauAdditive μ ↔ ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsOpen (U i)) →
      μ (⋃ i, U i) = ⨆ s : Finset ι, μ (⋃ i ∈ s, U i) := by
  refine ⟨fun hμ _ U hU ↦ hμ.measure_iUnion U hU, fun h 𝒞 h𝒞 ↦ ?_⟩
  classical
  rw [sUnion_eq_iUnion]
  have hi := h (ι := 𝒞) Subtype.val (fun U ↦ h𝒞 U.1 U.2)
  rw [hi]
  apply le_antisymm
  · refine iSup_le fun s ↦ ?_
    have hℱ : (↑(s.image Subtype.val) : Set (Set X)) ⊆ 𝒞 := fun _ hV ↦ by
      rcases Finset.mem_image.mp hV with ⟨W, _, rfl⟩; exact W.2
    refine le_iSup₂_of_le (s.image Subtype.val) hℱ (measure_mono fun x hx ↦ ?_)
    rcases mem_iUnion₂.mp hx with ⟨W, hWs, hxW⟩
    exact mem_iUnion₂.mpr ⟨W.1, Finset.mem_image_of_mem Subtype.val hWs, hxW⟩
  · refine iSup₂_le fun ℱ hℱ ↦ ?_
    let s : Finset 𝒞 := ℱ.attach.map
      ⟨fun V ↦ ⟨V.1, hℱ V.2⟩, fun _ _ h' ↦ Subtype.ext (by simpa using congrArg Subtype.val h')⟩
    refine le_iSup_of_le s (measure_mono fun x hx ↦ ?_)
    rcases mem_iUnion₂.mp hx with ⟨V, hVℱ, hxV⟩
    exact mem_iUnion₂.mpr
      ⟨⟨V, hℱ hVℱ⟩, Finset.mem_map.mpr ⟨⟨V, hVℱ⟩, Finset.mem_attach _ _, rfl⟩, hxV⟩

/-- A measure $\mu$ has full support if the complement of $\mathrm{supp}\,\mu$ is $\mu$-null. -/
def HasFullSupport {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) : Prop :=
  μ (μ.support)ᶜ = 0

/-- Explicit unfolding of `HasFullSupport`. -/
theorem hasFullSupport_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) :
    HasFullSupport μ ↔ μ (μ.support)ᶜ = 0 := Iff.rfl

/-- Having full support is equivalent to $\mathrm{supp}\,\mu$ belonging to the a.e. filter. -/
@[simp, grind =]
theorem hasFullSupport_iff_ae {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} : HasFullSupport μ ↔ μ.support ∈ ae μ := by
  rw [hasFullSupport_def, mem_ae_iff]

/-- Every $\tau$-additive measure has full support. -/
theorem IsTauAdditive.hasFullSupport {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsTauAdditive μ) : HasFullSupport μ := by
  rw [HasFullSupport, Measure.compl_support_eq_sUnion,
    hμ {U : Set X | IsOpen U ∧ μ U = 0} (fun _ hU ↦ hU.1)]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun ℱ hℱ ↦ nonpos_iff_eq_zero.mpr ?_)
  exact (measure_biUnion_null_iff ℱ.countable_toSet).mpr fun U hU ↦ (hℱ hU).2

private lemma measure_sUnion_eq_iSup_of_countable_subcover {X : Type*}
    [MeasurableSpace X] (μ : Measure X) {𝒞 : Set (Set X)} {A : Set X}
    (hnull : μ (⋃₀ 𝒞 \ A) = 0) (hcnt : ∃ 𝒟 ⊆ 𝒞, 𝒟.Countable ∧ A ∩ ⋃₀ 𝒞 ⊆ ⋃₀ 𝒟) :
    μ (⋃₀ 𝒞) = ⨆ (ℱ : Finset (Set X)) (_ : (↑ℱ : Set (Set X)) ⊆ 𝒞), μ (⋃ U ∈ ℱ, U) := by
  classical
  apply le_antisymm
  · rcases hcnt with ⟨𝒟, h𝒟sub, h𝒟cnt, h𝒟cov⟩
    have hcov : ⋃₀ 𝒞 ⊆ ⋃₀ 𝒟 ∪ (⋃₀ 𝒞 \ A) := fun x hx ↦
      if hxA : x ∈ A then Or.inl (h𝒟cov ⟨hxA, hx⟩) else Or.inr ⟨hx, hxA⟩
    have hle𝒟 : μ (⋃₀ 𝒞) ≤ μ (⋃₀ 𝒟) :=
      (measure_mono hcov).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))
    refine hle𝒟.trans ?_
    rcases 𝒟.eq_empty_or_nonempty with rfl | h𝒟ne
    · simp
    · obtain ⟨f, rfl⟩ := h𝒟cnt.exists_eq_range h𝒟ne
      rw [sUnion_range, MeasureTheory.measure_iUnion_eq_iSup_accumulate]
      refine iSup_le fun n ↦ ?_
      let ℱ : Finset (Set X) := (Finset.range (n + 1)).image f
      have hℱ : (↑ℱ : Set (Set X)) ⊆ 𝒞 := fun _ hU ↦ by
        rcases Finset.mem_image.mp hU with ⟨k, _, rfl⟩; exact h𝒟sub (mem_range_self k)
      refine le_iSup₂_of_le ℱ hℱ (measure_mono fun x hx ↦ ?_)
      rcases mem_accumulate.mp hx with ⟨k, hkn, hxk⟩
      exact mem_iUnion₂.mpr ⟨f k, Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega)), hxk⟩
  · exact iSup₂_le fun ℱ hℱ ↦ measure_mono (biUnion_finset_subset_sUnion hℱ)

/-- On a hereditarily Lindelöf space, every measure is $\tau$-additive. -/
theorem IsTauAdditive.of_hereditarilyLindelofSpace {X : Type*} [TopologicalSpace X]
    [HereditarilyLindelofSpace X] [MeasurableSpace X] (μ : Measure X) : IsTauAdditive μ := by
  intro 𝒞 h𝒞
  refine measure_sUnion_eq_iSup_of_countable_subcover μ (A := Set.univ) (by simp) ?_
  obtain ⟨𝒟, h𝒟sub, h𝒟cnt, h𝒟cov⟩ := (HereditarilyLindelofSpace.isLindelof (⋃₀ 𝒞))
    |>.elim_countable_subcover_image (b := 𝒞) (c := id) h𝒞 (by simp [sUnion_eq_biUnion])
  exact ⟨𝒟, h𝒟sub, h𝒟cnt, inter_subset_right.trans (by simpa [sUnion_eq_biUnion] using h𝒟cov)⟩

/-- On a separable pseudo-metric space, every measure is $\tau$-additive. -/
theorem IsTauAdditive.of_separableSpace {X : Type*} [PseudoMetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] (μ : Measure X) : IsTauAdditive μ :=
  IsTauAdditive.of_hereditarilyLindelofSpace μ

/-- Every measure that is inner regular on open sets with respect to compact sets is
$\tau$-additive. -/
theorem IsTauAdditive.of_innerRegularWRT_isCompact_isOpen {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : μ.InnerRegularWRT IsCompact IsOpen) :
    IsTauAdditive μ := by
  intro 𝒞 h𝒞
  apply le_antisymm
  · refine le_of_forall_lt fun r hr ↦ ?_
    obtain ⟨K, hKsub, hKcomp, hrK⟩ := hμ (isOpen_sUnion h𝒞) r hr
    obtain ⟨ℱ, hℱsub, hℱfin, hKℱ⟩ :=
      hKcomp.elim_finite_subcover_image h𝒞 (by simpa [sUnion_eq_biUnion] using hKsub)
    classical
    let ℱ' : Finset (Set X) := hℱfin.toFinset
    have hℱ'sub : (↑ℱ' : Set (Set X)) ⊆ 𝒞 := by simpa [ℱ'] using hℱsub
    exact hrK.trans_le ((measure_mono hKℱ).trans
      (le_iSup₂_of_le ℱ' hℱ'sub (measure_mono fun x hx ↦ by simpa [ℱ'] using hx)))
  · exact iSup₂_le fun ℱ hℱ ↦ measure_mono (biUnion_finset_subset_sUnion hℱ)

/-- Every inner regular measure on a space with measurable open sets is $\tau$-additive. -/
theorem IsTauAdditive.of_innerRegular {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [μ.InnerRegular] : IsTauAdditive μ :=
  IsTauAdditive.of_innerRegularWRT_isCompact_isOpen fun _ hU r hr ↦
    Measure.InnerRegular.innerRegular hU.measurableSet r hr

/-- A measure on a pseudo-metric space is boundedly finite if it assigns finite measure to every
bounded measurable set. -/
def IsBoundedFiniteMeasure {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) : Prop :=
  ∀ s : Set X, MeasurableSet s → Bornology.IsBounded s → μ s < ∞

/-- Explicit unfolding of `IsBoundedFiniteMeasure`. -/
theorem isBoundedFiniteMeasure_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) :
    IsBoundedFiniteMeasure μ ↔ ∀ s : Set X, MeasurableSet s → Bornology.IsBounded s → μ s < ∞ :=
  Iff.rfl

/-- Characterization of `IsBoundedFiniteMeasure` by open balls on Borel spaces. -/
theorem isBoundedFiniteMeasure_iff_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} :
    IsBoundedFiniteMeasure μ ↔ ∀ (x : X) (r : ℝ), μ (Metric.ball x r) < ∞ := by
  refine ⟨fun h x r ↦ h _ Metric.isOpen_ball.measurableSet Metric.isBounded_ball,
    fun h s _ hs ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · refine (measure_mono (t := Metric.ball x (Metric.diam s + 1)) fun y hy ↦ ?_).trans_lt
      (h x (Metric.diam s + 1))
    rw [Metric.mem_ball, dist_comm]
    exact (Metric.dist_le_diam_of_mem hs hx hy).trans_lt (lt_add_one _)

/-- Characterization of `IsBoundedFiniteMeasure` by closed balls on Borel spaces. -/
theorem isBoundedFiniteMeasure_iff_closedBall {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} :
    IsBoundedFiniteMeasure μ ↔ ∀ (x : X) (r : ℝ), μ (Metric.closedBall x r) < ∞ := by
  rw [isBoundedFiniteMeasure_iff_ball]
  refine ⟨fun h x r ↦ (measure_mono (Metric.closedBall_subset_ball (lt_add_one r))).trans_lt
    (h x (r + 1)), fun h x r ↦ (measure_mono Metric.ball_subset_closedBall).trans_lt (h x r)⟩

/-- On a Borel pseudo-metric space, bounded finiteness on measurable bounded sets is equivalent to
finiteness of outer measure on all bounded subsets. -/
theorem isBoundedFiniteMeasure_iff_forall_isBounded {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} :
    IsBoundedFiniteMeasure μ ↔ ∀ s : Set X, Bornology.IsBounded s → μ s < ∞ := by
  refine ⟨fun h s hs ↦ ?_, fun h s _ hs ↦ h s hs⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · refine (measure_mono (t := Metric.ball x (Metric.diam s + 1)) fun y hy ↦ ?_).trans_lt
      (isBoundedFiniteMeasure_iff_ball.mp h x (Metric.diam s + 1))
    rw [Metric.mem_ball, dist_comm]
    exact (Metric.dist_le_diam_of_mem hs hx hy).trans_lt (lt_add_one _)

/-- Every boundedly finite Borel measure on a pseudo-metric space is locally finite. -/
theorem IsBoundedFiniteMeasure.isLocallyFiniteMeasure {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : IsBoundedFiniteMeasure μ) :
    IsLocallyFiniteMeasure μ :=
  ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
    isBoundedFiniteMeasure_iff_ball.mp hμ x 1⟩⟩

/-- Every finite measure on a pseudo-metric space is boundedly finite. -/
theorem IsBoundedFiniteMeasure.of_isFiniteMeasure {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] : IsBoundedFiniteMeasure μ :=
  fun s _ _ ↦ measure_lt_top μ s

/-- A measure $\mu$ on a metric measurable space $(X, d)$ makes $(X, d, \mu)$ a metric measure
space if the measurable space is the Borel $\sigma$-algebra, $\mu$ is $\tau$-additive, and $\mu$
assigns finite measure to bounded Borel sets. -/
def IsMetricMeasure {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) : Prop :=
  BorelSpace X ∧ IsTauAdditive μ ∧ IsBoundedFiniteMeasure μ

/-- Explicit unfolding of `IsMetricMeasure`. -/
theorem isMetricMeasure_def {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) :
    IsMetricMeasure μ ↔ BorelSpace X ∧ IsTauAdditive μ ∧ IsBoundedFiniteMeasure μ :=
  Iff.rfl

/-- Projection from `IsMetricMeasure` to `BorelSpace`. -/
theorem IsMetricMeasure.borelSpace {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) : BorelSpace X := hμ.1

/-- Projection from `IsMetricMeasure` to `IsTauAdditive`. -/
theorem IsMetricMeasure.isTauAdditive {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) : IsTauAdditive μ := hμ.2.1

/-- Projection from `IsMetricMeasure` to `IsBoundedFiniteMeasure`. -/
theorem IsMetricMeasure.isBoundedFiniteMeasure {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) : IsBoundedFiniteMeasure μ := hμ.2.2

/-- Every metric measure has full support. -/
theorem IsMetricMeasure.hasFullSupport {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) : HasFullSupport μ :=
  hμ.isTauAdditive.hasFullSupport

/-- Every metric measure is locally finite. -/
theorem IsMetricMeasure.isLocallyFiniteMeasure {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) : IsLocallyFiniteMeasure μ := by
  have _ : BorelSpace X := hμ.borelSpace
  exact hμ.isBoundedFiniteMeasure.isLocallyFiniteMeasure

/-- Open balls of positive radius centered in $\mathrm{supp}\,\mu$ have strictly positive
measure. -/
theorem measure_ball_pos_of_mem_support {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {x : X} (hx : x ∈ μ.support) {r : ℝ} (hr : 0 < r) :
    0 < μ (Metric.ball x r) :=
  (Measure.mem_support_iff_forall x).mp hx (Metric.ball x r) (Metric.ball_mem_nhds x hr)

/-- Closed balls of positive radius centered in $\mathrm{supp}\,\mu$ have strictly positive
measure. -/
theorem measure_closedBall_pos_of_mem_support {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {x : X} (hx : x ∈ μ.support) {r : ℝ} (hr : 0 < r) :
    0 < μ (Metric.closedBall x r) :=
  (measure_ball_pos_of_mem_support hx hr).trans_le (measure_mono Metric.ball_subset_closedBall)

/-- For a metric measure $\mu$ and $x \in \mathrm{supp}\,\mu$, every open ball $B^o(x, r)$ with
$r > 0$ has finite nonzero real measure. -/
theorem IsMetricMeasure.measureReal_ball_pos {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {x : X} (hx : x ∈ μ.support)
    {r : ℝ} (hr : 0 < r) : 0 < μ.real (Metric.ball x r) := by
  have _ : BorelSpace X := hμ.borelSpace
  exact ENNReal.toReal_pos (measure_ball_pos_of_mem_support hx hr).ne'
    (isBoundedFiniteMeasure_iff_ball.mp hμ.isBoundedFiniteMeasure x r).ne

/-- For a metric measure $\mu$ and $x \in \mathrm{supp}\,\mu$, every closed ball $B^{cl}(x, r)$
with $r > 0$ has finite nonzero real measure. -/
theorem IsMetricMeasure.measureReal_closedBall_pos {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {x : X} (hx : x ∈ μ.support)
    {r : ℝ} (hr : 0 < r) : 0 < μ.real (Metric.closedBall x r) := by
  have _ : BorelSpace X := hμ.borelSpace
  exact ENNReal.toReal_pos (measure_closedBall_pos_of_mem_support hx hr).ne'
    (isBoundedFiniteMeasure_iff_closedBall.mp hμ.isBoundedFiniteMeasure x r).ne

/-- Every finite Borel measure on a separable metric space is a metric measure. -/
theorem IsMetricMeasure.of_isFiniteMeasure_of_separableSpace {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    IsMetricMeasure μ :=
  ⟨‹BorelSpace X›, IsTauAdditive.of_separableSpace μ, IsBoundedFiniteMeasure.of_isFiniteMeasure μ⟩

/-- On a proper metric space (such as $\mathbb{R}^d$), every locally finite Borel measure is a
metric measure. -/
theorem IsMetricMeasure.of_properSpace {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    IsMetricMeasure μ :=
  ⟨‹BorelSpace X›, IsTauAdditive.of_separableSpace μ, fun _ _ hs ↦
    (measure_mono subset_closure).trans_lt hs.isCompact_closure.measure_lt_top⟩

/-- Lebesgue volume on $\mathrm{Fin}\,d \to \mathbb{R}$ is a metric measure. -/
theorem isMetricMeasure_volume_pi_fin (d : ℕ) :
    IsMetricMeasure (volume : Measure (Fin d → ℝ)) := IsMetricMeasure.of_properSpace volume

/-- Lebesgue volume on $\mathbb{R}$ is a metric measure. -/
theorem isMetricMeasure_volume_real : IsMetricMeasure (volume : Measure ℝ) :=
  IsMetricMeasure.of_properSpace volume

private lemma countable_of_pairwiseDisjoint_pos_measure {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : Set ι} {B : ι → Set X} {U : Set X} (hU : μ U < ∞)
    (hmeas : ∀ i ∈ S, MeasurableSet (B i)) (hsub : ∀ i ∈ S, B i ⊆ U)
    (hdisj : S.PairwiseDisjoint B) (hpos : ∀ i ∈ S, 0 < μ (B i)) : S.Countable := by
  classical
  have hfin_level : ∀ n : ℕ, {i ∈ S | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ (B i)}.Finite := by
    intro n
    by_contra hinf
    obtain ⟨K, hK⟩ := exists_nat_gt (μ U * (n + 1 : ℕ)).toReal
    obtain ⟨t, htsub, htcard⟩ := Set.Infinite.exists_subset_card_eq hinf (K + 1)
    have hsum : ((K + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ U := by
      calc
        ((K + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
          = ∑ _i ∈ t, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by simp [htcard]
        _ ≤ ∑ i ∈ t, μ (B i) := Finset.sum_le_sum fun i hi ↦ (htsub hi).2
        _ = μ (⋃ i ∈ t, B i) := (measure_biUnion_finset
              (hdisj.subset fun i hi ↦ (htsub hi).1) fun i hi ↦ hmeas i (htsub hi).1).symm
        _ ≤ μ U := measure_mono (iUnion₂_subset fun i hi ↦ hsub i (htsub hi).1)
    have h1 : ((K + 1 : ℕ) : ℝ≥0∞) ≤ μ U * (n + 1 : ℕ) := by
      have hne0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
      have hnetop : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top (n + 1)
      calc
        ((K + 1 : ℕ) : ℝ≥0∞)
          = ((K + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (n + 1 : ℕ) := by
              rw [mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, mul_one]
        _ ≤ μ U * (n + 1 : ℕ) := by gcongr
    have hprod_ne_top : μ U * (n + 1 : ℕ) ≠ ∞ :=
      ENNReal.mul_ne_top hU.ne (ENNReal.natCast_ne_top _)
    have hto := ENNReal.toReal_mono hprod_ne_top h1
    rw [ENNReal.toReal_natCast] at hto
    have hK' : (μ U * (n + 1 : ℕ)).toReal < ((K + 1 : ℕ) : ℝ) :=
      hK.trans (by exact_mod_cast Nat.lt_succ_self K)
    linarith
  have hS_eq : S = ⋃ n : ℕ, {i ∈ S | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ (B i)} := by
    ext i
    simp only [mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun hi ↦ ?_, fun ⟨_, hi, _⟩ ↦ hi⟩
    have hpos_i := hpos i hi
    rcases eq_or_ne (μ (B i)) ∞ with htop | hntop
    · exact ⟨0, hi, by simp [htop]⟩
    · have hreal_pos : 0 < (μ (B i)).toReal := ENNReal.toReal_pos hpos_i.ne' hntop
      obtain ⟨n, hn⟩ := exists_nat_gt (μ (B i)).toReal⁻¹
      refine ⟨n, hi, ?_⟩
      have hinv : ((n + 1 : ℝ))⁻¹ ≤ (μ (B i)).toReal :=
        (inv_le_comm₀ hreal_pos (by positivity)).mp (by linarith : (μ (B i)).toReal⁻¹ < n + 1).le
      rw [← ENNReal.ofReal_toReal hntop]
      calc
        ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
          rw [ENNReal.ofReal_inv_of_pos (by positivity)]; norm_cast
        _ ≤ ENNReal.ofReal (μ (B i)).toReal := ENNReal.ofReal_le_ofReal hinv
  rw [hS_eq]
  exact countable_iUnion fun n ↦ (hfin_level n).countable

/-- The topological support of any boundedly finite Borel measure on a metric space is separable. -/
theorem separableSpace_support_of_isBoundedFiniteMeasure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : IsBoundedFiniteMeasure μ) :
    SeparableSpace ↥μ.support := by
  rcases μ.support.eq_empty_or_nonempty with hemp | ⟨x₀, _⟩
  · have _ : IsEmpty ↥μ.support := ⟨fun x ↦ notMem_empty x.1 (hemp ▸ x.2)⟩
    infer_instance
  · let A : ℕ → ℕ → Set X := fun k m ↦ μ.support ∩ Metric.ball x₀ ((k : ℝ) + 1)
    have hex : ∀ (k m : ℕ), ∃ S : Set X, S ⊆ A k m ∧
        (S.Pairwise fun x y ↦ (1 : ℝ) / ((m : ℝ) + 1) ≤ dist x y) ∧
        ∀ y ∈ A k m, ∃ x ∈ S, dist y x < (1 : ℝ) / ((m : ℝ) + 1) := by
      intro k m
      let δ : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      let P : Set (Set X) := {S | S ⊆ A k m ∧ S.Pairwise fun x y ↦ δ ≤ dist x y}
      obtain ⟨S, hSmax⟩ := zorn_subset P fun C hCP hCchain ↦ by
        refine ⟨⋃₀ C, ⟨sUnion_subset fun T hT ↦ (hCP hT).1, ?_⟩, fun T hT ↦ subset_sUnion_of_mem hT⟩
        intro x ⟨Tx, hTx, hxT⟩ y ⟨Ty, hTy, hyT⟩ hxy
        rcases hCchain.total hTx hTy with hsub | hsub
        · exact (hCP hTy).2 (hsub hxT) hyT hxy
        · exact (hCP hTx).2 hxT (hsub hyT) hxy
      have hSP : S ∈ P := hSmax.prop
      refine ⟨S, hSP.1, hSP.2, fun y hy ↦ ?_⟩
      by_contra! hfar
      by_cases hyS : y ∈ S
      · have h0 := hfar y hyS; rw [dist_self] at h0; linarith
      · have hinsert : insert y S ∈ P := ⟨insert_subset hy hSP.1, hSP.2.insert fun x hx _ ↦
          ⟨hfar x hx, by rw [dist_comm]; exact hfar x hx⟩⟩
        exact hyS (hSmax.le_of_ge hinsert (subset_insert y S) (mem_insert y S))
    choose S hSsub hSsep hScov using hex
    have hScnt : ∀ k m, (S k m).Countable := by
      intro k m
      let δ : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      refine countable_of_pairwiseDisjoint_pos_measure
        (U := Metric.ball x₀ ((k : ℝ) + 1 + δ)) (B := fun x ↦ Metric.ball x (δ / 2))
        (isBoundedFiniteMeasure_iff_ball.mp hμ x₀ _)
        (fun _ _ ↦ Metric.isOpen_ball.measurableSet) (fun x hx z hz ↦ ?_)
        (fun x hx y hy hxy ↦ Metric.ball_disjoint_ball (by linarith [hSsep k m hx hy hxy]))
        (fun x hx ↦ measure_ball_pos_of_mem_support (hSsub k m hx).1 (half_pos hδ))
      have hxball : dist x x₀ < (k : ℝ) + 1 := Metric.mem_ball.mp (hSsub k m hx).2
      rw [Metric.mem_ball] at hz ⊢
      linarith [hxball, dist_triangle z x x₀]
    refine ⟨⟨Subtype.val ⁻¹' (⋃ (k : ℕ) (m : ℕ), S k m),
      (countable_iUnion fun k ↦ countable_iUnion fun m ↦ hScnt k m).preimage Subtype.val_injective,
      ?_⟩⟩
    rw [dense_iff_inter_open]
    rintro U hU ⟨⟨y, hy⟩, hyU⟩
    rw [Metric.isOpen_iff] at hU
    obtain ⟨ε, hε, hballU⟩ := hU ⟨y, hy⟩ hyU
    obtain ⟨k, hk⟩ := exists_nat_gt (dist y x₀)
    obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
    have hδlt : (1 : ℝ) / ((m : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [(inv_lt_iff_one_lt_mul₀ hε).mp hm]
    obtain ⟨z, hzS, hyz⟩ := hScov k m y ⟨hy, by rw [Metric.mem_ball]; linarith⟩
    refine ⟨⟨z, (hSsub k m hzS).1⟩, hballU ?_, mem_iUnion₂.mpr ⟨k, m, hzS⟩⟩
    rw [Metric.mem_ball, Subtype.dist_eq, dist_comm]
    exact hyz.trans hδlt

/-- Second-countability of $\mathrm{supp}\,\mu$ for any boundedly finite Borel measure $\mu$ on a
metric space. -/
theorem secondCountableTopology_support_of_isBoundedFiniteMeasure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : IsBoundedFiniteMeasure μ) :
    SecondCountableTopology ↥μ.support := by
  have _ : SeparableSpace ↥μ.support := separableSpace_support_of_isBoundedFiniteMeasure hμ
  exact UniformSpace.secondCountable_of_separable ↥μ.support

/-- The restriction of a boundedly finite Borel measure $\mu$ on a metric space to its topological
support is $\sigma$-finite. -/
theorem sigmaFinite_restrict_support_of_isBoundedFiniteMeasure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : IsBoundedFiniteMeasure μ) :
    SigmaFinite (μ.restrict μ.support) := by
  rcases μ.support.eq_empty_or_nonempty with hemp | ⟨x₀, _⟩
  · rw [hemp, Measure.restrict_empty]; infer_instance
  · refine ⟨⟨{
      set := fun n ↦ Metric.ball x₀ (n + 1)
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ by
        rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
        exact (measure_mono inter_subset_left).trans_lt
          (isBoundedFiniteMeasure_iff_ball.mp hμ x₀ (n + 1))
      spanning := by
        ext x; simp only [mem_iUnion, Metric.mem_ball, mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_gt (dist x x₀); exact ⟨n, by linarith⟩ }⟩⟩

/-- For a Borel measure $\mu$ on a metric space assigning finite measure to bounded Borel sets,
$\mu$ is $\tau$-additive if and only if $\mu$ has full support. -/
theorem isTauAdditive_iff_hasFullSupport_of_isBoundedFiniteMeasure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : IsBoundedFiniteMeasure μ) :
    IsTauAdditive μ ↔ HasFullSupport μ := by
  refine ⟨fun h ↦ h.hasFullSupport, fun hfull 𝒞 h𝒞 ↦ ?_⟩
  have _ : SecondCountableTopology ↥μ.support :=
    secondCountableTopology_support_of_isBoundedFiniteMeasure hμ
  refine measure_sUnion_eq_iSup_of_countable_subcover μ (A := μ.support)
    (measure_mono_null (fun _ hx ↦ hx.2) hfull) ?_
  let V : 𝒞 → Set ↥μ.support := fun U ↦ Subtype.val ⁻¹' U.1
  obtain ⟨t, htc, htu⟩ := eq_open_union_countable V fun U ↦
    (h𝒞 U.1 U.2).preimage continuous_subtype_val
  refine ⟨Subtype.val '' t, image_subset_iff.mpr fun U _ ↦ U.2, htc.image Subtype.val, ?_⟩
  rintro x ⟨hxsupp, U, hU𝒞, hxU⟩
  have hxV : (⟨x, hxsupp⟩ : ↥μ.support) ∈ ⋃ W : 𝒞, V W := mem_iUnion.mpr ⟨⟨U, hU𝒞⟩, hxU⟩
  rw [← htu] at hxV
  rcases mem_iUnion₂.mp hxV with ⟨W, hWt, hxW⟩
  exact ⟨W.1, mem_image_of_mem Subtype.val hWt, hxW⟩

/-- Every metric measure is $\sigma$-finite. -/
theorem IsMetricMeasure.sigmaFinite {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) : SigmaFinite μ := by
  have _ : BorelSpace X := hμ.borelSpace
  have hsf := sigmaFinite_restrict_support_of_isBoundedFiniteMeasure hμ.isBoundedFiniteMeasure
  have hae : ∀ᵐ x ∂μ, x ∈ μ.support := hasFullSupport_iff_ae.mp hμ.hasFullSupport
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at hsf

/-! ### Bounded local integrability, metric convolutions, signed filters, and averaging operators -/

/-- A function $g : X \to \mathbb{R}$ is boundedly locally integrable with respect to $\mu$ if it
is integrable on every bounded subset of $X$. -/
def IsBoundedLocallyIntegrable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (g : X → ℝ) (μ : Measure X) : Prop :=
  ∀ s : Set X, Bornology.IsBounded s → IntegrableOn g s μ

/-- Explicit unfolding of `IsBoundedLocallyIntegrable`. -/
theorem isBoundedLocallyIntegrable_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (g : X → ℝ) (μ : Measure X) :
    IsBoundedLocallyIntegrable g μ ↔ ∀ s : Set X, Bornology.IsBounded s → IntegrableOn g s μ :=
  Iff.rfl

/-- Characterization of `IsBoundedLocallyIntegrable` via integrability on all open balls. -/
theorem isBoundedLocallyIntegrable_iff_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {g : X → ℝ} {μ : Measure X} :
    IsBoundedLocallyIntegrable g μ ↔ ∀ (x : X) (r : ℝ), IntegrableOn g (Metric.ball x r) μ := by
  refine ⟨fun h x r ↦ h _ Metric.isBounded_ball, fun h s hs ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact integrableOn_empty
  · refine (h x (Metric.diam s + 1)).mono_set fun y hy ↦ ?_
    rw [Metric.mem_ball, dist_comm]
    exact (Metric.dist_le_diam_of_mem hs hx hy).trans_lt (lt_add_one _)

/-- Characterization of `IsBoundedLocallyIntegrable` via integrability on all closed balls. -/
theorem isBoundedLocallyIntegrable_iff_closedBall {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {g : X → ℝ} {μ : Measure X} :
    IsBoundedLocallyIntegrable g μ ↔
      ∀ (x : X) (r : ℝ), IntegrableOn g (Metric.closedBall x r) μ := by
  rw [isBoundedLocallyIntegrable_iff_ball]
  exact ⟨fun h x r ↦ (h x (r + 1)).mono_set (Metric.closedBall_subset_ball (lt_add_one r)),
    fun h x r ↦ (h x r).mono_set Metric.ball_subset_closedBall⟩

/-- Every boundedly locally integrable function on a pseudo-metric space is a.e. strongly
measurable. -/
theorem IsBoundedLocallyIntegrable.aestronglyMeasurable {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {g : X → ℝ} {μ : Measure X} (hg : IsBoundedLocallyIntegrable g μ) :
    AEStronglyMeasurable g μ := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    have huniv : (Set.univ : Set X) = ⋃ n : ℕ, Metric.ball x₀ (n + 1) := by
      ext x; simp only [mem_univ, mem_iUnion, Metric.mem_ball, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_gt (dist x x₀); exact ⟨n, by linarith⟩
    rw [← Measure.restrict_univ (μ := μ), huniv, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ (hg _ Metric.isBounded_ball).aestronglyMeasurable
  · have _ : IsEmpty X := not_nonempty_iff.mp hX
    rw [Measure.eq_zero_of_isEmpty μ]
    exact aestronglyMeasurable_zero_measure g

/-- Every boundedly locally integrable function is locally integrable in the topological sense. -/
theorem IsBoundedLocallyIntegrable.locallyIntegrable {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {g : X → ℝ} {μ : Measure X} (hg : IsBoundedLocallyIntegrable g μ) :
    LocallyIntegrable g μ :=
  fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, hg _ Metric.isBounded_ball⟩

/-- On a proper pseudo-metric space, bounded local integrability agrees with topological local
integrability. -/
theorem isBoundedLocallyIntegrable_iff_locallyIntegrable {X : Type*} [PseudoMetricSpace X]
    [ProperSpace X] [MeasurableSpace X] {g : X → ℝ} {μ : Measure X} :
    IsBoundedLocallyIntegrable g μ ↔ LocallyIntegrable g μ :=
  ⟨IsBoundedLocallyIntegrable.locallyIntegrable,
    fun hg _ hs ↦ (hg.integrableOn_isCompact hs.isCompact_closure).mono_set subset_closure⟩

/-- Stability of `IsBoundedLocallyIntegrable` under pointwise absolute value. -/
theorem IsBoundedLocallyIntegrable.abs {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {g : X → ℝ} {μ : Measure X} (hg : IsBoundedLocallyIntegrable g μ) :
    IsBoundedLocallyIntegrable (fun x ↦ |g x|) μ := fun s hs ↦ (hg s hs).norm

/-- Stability of `IsBoundedLocallyIntegrable` under pointwise norm. -/
theorem IsBoundedLocallyIntegrable.norm {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {g : X → ℝ} {μ : Measure X} (hg : IsBoundedLocallyIntegrable g μ) :
    IsBoundedLocallyIntegrable (fun x ↦ ‖g x‖) μ := fun s hs ↦ (hg s hs).norm

/-- Every $L^p(\mu)$ function ($1 \le p \le \infty$) on a space with boundedly finite Borel measure
is boundedly locally integrable. -/
theorem MemLp.isBoundedLocallyIntegrable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} {g : X → ℝ} {p : ℝ≥0∞}
    (hμ : IsBoundedFiniteMeasure μ) (hp : 1 ≤ p) (hg : MemLp g p μ) :
    IsBoundedLocallyIntegrable g μ := by
  rw [isBoundedLocallyIntegrable_iff_ball]
  intro x r
  have _ : Fact (μ (Metric.ball x r) < ∞) := ⟨isBoundedFiniteMeasure_iff_ball.mp hμ x r⟩
  rw [IntegrableOn, ← memLp_one_iff_integrable]
  exact (hg.restrict (Metric.ball x r)).mono_exponent hp

/-- Metric convolution of $g : X \to \mathbb{R}$ against indicator functions of open balls
$B^o(x, r)$: $(g * \mathbf{1}_{B^o(\cdot, r)})(x) = \int_{B^o(x, r)} g(y)\,d\mu(y)$. -/
noncomputable def openMetricConv {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) (x : X) : ℝ := ∫ y in Metric.ball x r, g y ∂μ

/-- Metric convolution of $g : X \to \mathbb{R}$ against indicator functions of closed balls
$B^{cl}(x, r)$: $(g * \mathbf{1}_{B^{cl}(\cdot, r)})(x) = \int_{B^{cl}(x, r)} g(y)\,d\mu(y)$. -/
noncomputable def closedMetricConv {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) (x : X) : ℝ := ∫ y in Metric.closedBall x r, g y ∂μ

/-- Function-level unfolding of `openMetricConv`. -/
theorem openMetricConv_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) :
    openMetricConv μ g r = fun x ↦ ∫ y in Metric.ball x r, g y ∂μ := rfl

/-- Pointwise unfolding of `openMetricConv`. -/
@[simp, grind =]
theorem openMetricConv_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) (x : X) :
    openMetricConv μ g r x = ∫ y in Metric.ball x r, g y ∂μ := rfl

/-- Function-level unfolding of `closedMetricConv`. -/
theorem closedMetricConv_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) :
    closedMetricConv μ g r = fun x ↦ ∫ y in Metric.closedBall x r, g y ∂μ := rfl

/-- Pointwise unfolding of `closedMetricConv`. -/
@[simp, grind =]
theorem closedMetricConv_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) (x : X) :
    closedMetricConv μ g r x = ∫ y in Metric.closedBall x r, g y ∂μ := rfl

/-- Open metric convolution of the zero function is zero. -/
@[simp]
theorem openMetricConv_zero {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) : openMetricConv μ (0 : X → ℝ) r = 0 := by ext x; simp

/-- Closed metric convolution of the zero function is zero. -/
@[simp]
theorem closedMetricConv_zero {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) : closedMetricConv μ (0 : X → ℝ) r = 0 := by ext x; simp

/-- Triangle inequality for open metric convolution. -/
theorem abs_openMetricConv_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) (x : X) :
    |openMetricConv μ g r x| ≤ openMetricConv μ (fun y ↦ |g y|) r x := by
  simpa [openMetricConv_apply, Real.norm_eq_abs] using
    norm_integral_le_integral_norm (f := g) (μ := μ.restrict (Metric.ball x r))

/-- Triangle inequality for closed metric convolution. -/
theorem abs_closedMetricConv_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) (x : X) :
    |closedMetricConv μ g r x| ≤ closedMetricConv μ (fun y ↦ |g y|) r x := by
  simpa [closedMetricConv_apply, Real.norm_eq_abs] using
    norm_integral_le_integral_norm (f := g) (μ := μ.restrict (Metric.closedBall x r))

/-- Nonnegativity of open metric convolution on nonnegative integrands. -/
theorem openMetricConv_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {g : X → ℝ} (hg : 0 ≤ g) (r : ℝ) (x : X) : 0 ≤ openMetricConv μ g r x :=
  integral_nonneg hg

/-- Nonnegativity of closed metric convolution on nonnegative integrands. -/
theorem closedMetricConv_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {g : X → ℝ} (hg : 0 ≤ g) (r : ℝ) (x : X) : 0 ≤ closedMetricConv μ g r x :=
  integral_nonneg hg

/-- A signed measure $\nu$ on a topological measurable space is $\tau$-additive if its total
variation $|\nu|$ is $\tau$-additive. -/
def IsTauAdditiveSigned {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ν : SignedMeasure Y) : Prop := IsTauAdditive ν.totalVariation

/-- Explicit unfolding of `IsTauAdditiveSigned`. -/
theorem isTauAdditiveSigned_def {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ν : SignedMeasure Y) : IsTauAdditiveSigned ν ↔ IsTauAdditive ν.totalVariation := Iff.rfl

private lemma isTauAdditive_of_add_right {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (μ₁ μ₂ : Measure Y) [IsFiniteMeasure μ₂] (h : IsTauAdditive (μ₁ + μ₂)) :
    IsTauAdditive μ₁ := by
  intro 𝒞 h𝒞
  apply le_antisymm
  · have hsum := h 𝒞 h𝒞
    rw [add_apply] at hsum
    have hle : μ₁ (⋃₀ 𝒞) + μ₂ (⋃₀ 𝒞) ≤
        (⨆ (ℱ : Finset (Set Y)) (_ : (↑ℱ : Set (Set Y)) ⊆ 𝒞), μ₁ (⋃ U ∈ ℱ, U)) +
          μ₂ (⋃₀ 𝒞) := by
      rw [hsum]
      refine iSup₂_le fun ℱ hℱ ↦ ?_
      rw [add_apply]
      exact add_le_add (le_iSup₂_of_le ℱ hℱ le_rfl) (measure_mono (biUnion_finset_subset_sUnion hℱ))
    exact (ENNReal.add_le_add_iff_right (measure_ne_top μ₂ _)).mp hle
  · exact iSup₂_le fun ℱ hℱ ↦ measure_mono (biUnion_finset_subset_sUnion hℱ)

/-- Jordan decomposition characterization of $\tau$-additivity for signed measures: $|\nu|$ is
$\tau$-additive if and only if both $\nu^+$ and $\nu^-$ are $\tau$-additive. -/
theorem isTauAdditiveSigned_iff_jordan {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ν : SignedMeasure Y) :
    IsTauAdditiveSigned ν ↔ IsTauAdditive ν.toJordanDecomposition.posPart ∧
      IsTauAdditive ν.toJordanDecomposition.negPart := by
  let νp := ν.toJordanDecomposition.posPart
  let νn := ν.toJordanDecomposition.negPart
  have htv : ν.totalVariation = νp + νn := rfl
  refine ⟨fun h ↦ ⟨isTauAdditive_of_add_right νp νn h,
    isTauAdditive_of_add_right νn νp (add_comm νp νn ▸ h)⟩, fun ⟨hp, hn⟩ 𝒞 h𝒞 ↦ ?_⟩
  classical
  apply le_antisymm
  · rw [htv, add_apply]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
      ENNReal.div_pos (by exact_mod_cast hε.ne') (by simp)
    have hex : ∀ μ : Measure Y, [IsFiniteMeasure μ] → IsTauAdditive μ →
        ∃ ℱ : Finset (Set Y), (↑ℱ : Set (Set Y)) ⊆ 𝒞 ∧
          μ (⋃₀ 𝒞) ≤ μ (⋃ U ∈ ℱ, U) + (ε : ℝ≥0∞) / 2 := by
      intro μ _ hμ
      by_cases h0 : μ (⋃₀ 𝒞) ≤ (ε : ℝ≥0∞) / 2
      · exact ⟨∅, by simp, h0.trans le_add_self⟩
      · have hpos : 0 < μ (⋃₀ 𝒞) := lt_of_le_of_lt zero_le (not_le.mp h0)
        have hlt : μ (⋃₀ 𝒞) - (ε : ℝ≥0∞) / 2 <
            ⨆ (ℱ : Finset (Set Y)) (_ : (↑ℱ : Set (Set Y)) ⊆ 𝒞), μ (⋃ U ∈ ℱ, U) := by
          rw [← hμ 𝒞 h𝒞]
          exact ENNReal.sub_lt_self (measure_ne_top μ _) hpos.ne' hε2.ne'
        rcases lt_iSup_iff.mp hlt with ⟨ℱ, hlt'⟩
        rcases lt_iSup_iff.mp hlt' with ⟨hℱ, hlt''⟩
        exact ⟨ℱ, hℱ, tsub_le_iff_right.mp hlt''.le⟩
    obtain ⟨ℱ₁, hℱ₁, h₁⟩ := hex νp hp
    obtain ⟨ℱ₂, hℱ₂, h₂⟩ := hex νn hn
    let ℱ := ℱ₁ ∪ ℱ₂
    have hℱ : (↑ℱ : Set (Set Y)) ⊆ 𝒞 := by rw [Finset.coe_union]; exact union_subset hℱ₁ hℱ₂
    have hsub₁ : (⋃ U ∈ ℱ₁, U) ⊆ ⋃ U ∈ ℱ, U :=
      iUnion₂_mono' fun U hU ↦ ⟨U, Finset.mem_union_left ℱ₂ hU, Subset.rfl⟩
    have hsub₂ : (⋃ U ∈ ℱ₂, U) ⊆ ⋃ U ∈ ℱ, U :=
      iUnion₂_mono' fun U hU ↦ ⟨U, Finset.mem_union_right ℱ₁ hU, Subset.rfl⟩
    have hgoal : ν.totalVariation (⋃ U ∈ ℱ, U) ≤
        ⨆ (𝒢 : Finset (Set Y)) (_ : (↑𝒢 : Set (Set Y)) ⊆ 𝒞), ν.totalVariation (⋃ U ∈ 𝒢, U) :=
      le_iSup₂_of_le ℱ hℱ le_rfl
    calc
      νp (⋃₀ 𝒞) + νn (⋃₀ 𝒞)
        ≤ (νp (⋃ U ∈ ℱ, U) + (ε : ℝ≥0∞) / 2) + (νn (⋃ U ∈ ℱ, U) + (ε : ℝ≥0∞) / 2) :=
          add_le_add (h₁.trans (by gcongr)) (h₂.trans (by gcongr))
      _ = (νp (⋃ U ∈ ℱ, U) + νn (⋃ U ∈ ℱ, U)) + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ac_rfl
      _ = ν.totalVariation (⋃ U ∈ ℱ, U) + ε := by rw [htv, add_apply, ENNReal.add_halves]
      _ ≤ (⨆ (𝒢 : Finset (Set Y)) (_ : (↑𝒢 : Set (Set Y)) ⊆ 𝒞),
            ν.totalVariation (⋃ U ∈ 𝒢, U)) + ε := by gcongr
  · exact iSup₂_le fun ℱ hℱ ↦ measure_mono (biUnion_finset_subset_sUnion hℱ)

/-- Metric convolution with an open-ball signed filter $\{\mu_{x, r}\}_{x \in X}$:
$(g * \mu_{\cdot, r})(x) = \int_{B^o(x, r)} g(y)\,d\mu_{x, r}(y)$. -/
noncomputable def openFilterConv {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (g : X → ℝ) {r : ℝ} (ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)) (x : X) : ℝ :=
  ∫ᵛ y : ↥(Metric.ball x r), g y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x]

/-- Metric convolution with a closed-ball signed filter $\{\mu_{x, r}\}_{x \in X}$:
$(g * \mu_{\cdot, r})(x) = \int_{B^{cl}(x, r)} g(y)\,d\mu_{x, r}(y)$. -/
noncomputable def closedFilterConv {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (g : X → ℝ) {r : ℝ} (ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)) (x : X) : ℝ :=
  ∫ᵛ y : ↥(Metric.closedBall x r), g y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x]

/-- Function-level unfolding of `openFilterConv`. -/
theorem openFilterConv_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (g : X → ℝ) {r : ℝ} (ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)) :
    openFilterConv g ν = fun x ↦
      ∫ᵛ y : ↥(Metric.ball x r), g y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x] := rfl

/-- Pointwise unfolding of `openFilterConv`. -/
@[simp, grind =]
theorem openFilterConv_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (g : X → ℝ) {r : ℝ} (ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)) (x : X) :
    openFilterConv g ν x =
      ∫ᵛ y : ↥(Metric.ball x r), g y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x] := rfl

/-- Function-level unfolding of `closedFilterConv`. -/
theorem closedFilterConv_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (g : X → ℝ) {r : ℝ} (ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)) :
    closedFilterConv g ν = fun x ↦
      ∫ᵛ y : ↥(Metric.closedBall x r), g y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x] := rfl

/-- Pointwise unfolding of `closedFilterConv`. -/
@[simp, grind =]
theorem closedFilterConv_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (g : X → ℝ) {r : ℝ} (ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)) (x : X) :
    closedFilterConv g ν x =
      ∫ᵛ y : ↥(Metric.closedBall x r), g y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x] := rfl

/-- Jordan decomposition formula for `openFilterConv` when $g|_{B^o(x, r)}$ is integrable against
the total variation $|\nu_x|$. -/
theorem openFilterConv_eq_sub {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {g : X → ℝ} {r : ℝ} (ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)) (x : X)
    (hg : Integrable (fun y : ↥(Metric.ball x r) ↦ g y.1) (ν x).totalVariation) :
    openFilterConv g ν x =
      ∫ y : ↥(Metric.ball x r), g y.1 ∂(ν x).toJordanDecomposition.posPart -
        ∫ y : ↥(Metric.ball x r), g y.1 ∂(ν x).toJordanDecomposition.negPart := by
  have hg' : (ν x).Integrable (fun y : ↥(Metric.ball x r) ↦ g y.1) := by
    rwa [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
  exact VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart (ν x) hg'

/-- Jordan decomposition formula for `closedFilterConv` when $g|_{B^{cl}(x, r)}$ is integrable
against the total variation $|\nu_x|$. -/
theorem closedFilterConv_eq_sub {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {g : X → ℝ} {r : ℝ} (ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)) (x : X)
    (hg : Integrable (fun y : ↥(Metric.closedBall x r) ↦ g y.1) (ν x).totalVariation) :
    closedFilterConv g ν x =
      ∫ y : ↥(Metric.closedBall x r), g y.1 ∂(ν x).toJordanDecomposition.posPart -
        ∫ y : ↥(Metric.closedBall x r), g y.1 ∂(ν x).toJordanDecomposition.negPart := by
  have hg' : (ν x).Integrable (fun y : ↥(Metric.closedBall x r) ↦ g y.1) := by
    rwa [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
  exact VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart (ν x) hg'

private lemma norm_signed_mul_integral_le {Y : Type*} [MeasurableSpace Y]
    (σ : SignedMeasure Y) (f : Y → ℝ) :
    |∫ᵛ y : Y, f y ∂[ContinuousLinearMap.mul ℝ ℝ; σ]| ≤ ∫ y : Y, |f y| ∂σ.totalVariation := by
  have hnorm : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b ↦ by simp [norm_mul]
  have h1 := VectorMeasure.norm_integral_le_integral_norm
    (μ := σ) (B := ContinuousLinearMap.mul ℝ ℝ) (f := f)
  rw [← SignedMeasure.totalVariation_eq_variation] at h1
  simp only [Real.norm_eq_abs] at h1
  exact (h1.trans (mul_le_mul_of_nonneg_right hnorm
    (integral_nonneg fun _ ↦ abs_nonneg _))).trans_eq (one_mul _)

/-- Pointwise total-variation bound for open-ball filter convolution. -/
theorem abs_openFilterConv_le_integral_totalVariation {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (g : X → ℝ) {r : ℝ}
    (ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)) (x : X) :
    |openFilterConv g ν x| ≤ ∫ y : ↥(Metric.ball x r), |g y.1| ∂(ν x).totalVariation :=
  norm_signed_mul_integral_le (ν x) (fun y ↦ g y.1)

/-- Pointwise total-variation bound for closed-ball filter convolution. -/
theorem abs_closedFilterConv_le_integral_totalVariation {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (g : X → ℝ) {r : ℝ}
    (ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)) (x : X) :
    |closedFilterConv g ν x| ≤ ∫ y : ↥(Metric.closedBall x r), |g y.1| ∂(ν x).totalVariation :=
  norm_signed_mul_integral_le (ν x) (fun y ↦ g y.1)

/-- Open-ball averaging operator $A_{r, \mu} g(x) = \mu(B^o(x, r))^{-1} \int_{B^o(x, r)} g\,d\mu$.
Outside $\mathrm{supp}\,\mu$, Mathlib's `average` assigns $0$, matching the a.e. specification. -/
noncomputable def openAveragingOp {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) (x : X) : ℝ := ⨍ y in Metric.ball x r, g y ∂μ

/-- Closed-ball averaging operator
$A_{r, \mu} g(x) = \mu(B^{cl}(x, r))^{-1} \int_{B^{cl}(x, r)} g\,d\mu$. -/
noncomputable def closedAveragingOp {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) (x : X) : ℝ := ⨍ y in Metric.closedBall x r, g y ∂μ

/-- Function-level unfolding of `openAveragingOp`. -/
theorem openAveragingOp_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) :
    openAveragingOp μ g r = fun x ↦ ⨍ y in Metric.ball x r, g y ∂μ := rfl

/-- Pointwise unfolding of `openAveragingOp`. -/
@[simp, grind =]
theorem openAveragingOp_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) (x : X) :
    openAveragingOp μ g r x = ⨍ y in Metric.ball x r, g y ∂μ := rfl

/-- Function-level unfolding of `closedAveragingOp`. -/
theorem closedAveragingOp_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) :
    closedAveragingOp μ g r = fun x ↦ ⨍ y in Metric.closedBall x r, g y ∂μ := rfl

/-- Pointwise unfolding of `closedAveragingOp`. -/
@[simp, grind =]
theorem closedAveragingOp_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) (x : X) :
    closedAveragingOp μ g r x = ⨍ y in Metric.closedBall x r, g y ∂μ := rfl

/-- Ratio formula relating `openAveragingOp` and `openMetricConv`. -/
theorem openAveragingOp_eq_div {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) (x : X) :
    openAveragingOp μ g r x = (μ.real (Metric.ball x r))⁻¹ * openMetricConv μ g r x := by
  rw [openAveragingOp_apply, setAverage_eq, smul_eq_mul, openMetricConv_apply]

/-- Ratio formula relating `closedAveragingOp` and `closedMetricConv`. -/
theorem closedAveragingOp_eq_div {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) (x : X) :
    closedAveragingOp μ g r x = (μ.real (Metric.closedBall x r))⁻¹ * closedMetricConv μ g r x := by
  rw [closedAveragingOp_apply, setAverage_eq, smul_eq_mul, closedMetricConv_apply]

/-- Triangle inequality for `openAveragingOp`. -/
theorem abs_openAveragingOp_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) (x : X) :
    |openAveragingOp μ g r x| ≤ openAveragingOp μ (fun y ↦ |g y|) r x := by
  rw [openAveragingOp_eq_div, openAveragingOp_eq_div, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (abs_openMetricConv_le μ g r x)
    (inv_nonneg.mpr measureReal_nonneg)

/-- Triangle inequality for `closedAveragingOp`. -/
theorem abs_closedAveragingOp_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ) (r : ℝ) (x : X) :
    |closedAveragingOp μ g r x| ≤ closedAveragingOp μ (fun y ↦ |g y|) r x := by
  rw [closedAveragingOp_eq_div, closedAveragingOp_eq_div, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (abs_closedMetricConv_le μ g r x)
    (inv_nonneg.mpr measureReal_nonneg)

/-! ### Ball covers, Besicovitch families, and equal-radius Besicovitch constants -/

/-- A collection $\mathcal{C}$ of open balls in $(X, d)$ is uniformly bounded if there exists
$R > 0$ such that every $B \in \mathcal{C}$ can be written as $B^o(x, r)$ with $0 < r \le R$. -/
def IsUniformlyBoundedOpenBallCover {X : Type*} [MetricSpace X] (𝒞 : Set (Set X)) : Prop :=
  ∃ R > 0, ∀ B ∈ 𝒞, ∃ (x : X) (r : ℝ), 0 < r ∧ r ≤ R ∧ B = Metric.ball x r

/-- Closed-ball counterpart of `IsUniformlyBoundedOpenBallCover`. -/
def IsUniformlyBoundedClosedBallCover {X : Type*} [MetricSpace X] (𝒞 : Set (Set X)) : Prop :=
  ∃ R > 0, ∀ B ∈ 𝒞, ∃ (x : X) (r : ℝ), 0 < r ∧ r ≤ R ∧ B = Metric.closedBall x r

/-- A collection $\mathcal{C}$ is a centered open-ball cover of $A \subseteq X$ if every $x \in A$
is a center of some open ball $B^o(x, r) \in \mathcal{C}$ of positive radius. -/
def IsCenteredOpenBallCover {X : Type*} [MetricSpace X] (𝒞 : Set (Set X)) (A : Set X) : Prop :=
  ∀ x ∈ A, ∃ B ∈ 𝒞, ∃ r > 0, B = Metric.ball x r

/-- Closed-ball counterpart of `IsCenteredOpenBallCover`. -/
def IsCenteredClosedBallCover {X : Type*} [MetricSpace X] (𝒞 : Set (Set X)) (A : Set X) : Prop :=
  ∀ x ∈ A, ∃ B ∈ 𝒞, ∃ r > 0, B = Metric.closedBall x r

private lemma ball_one_eq_univ_Ioo (x : Set.Ioo (0 : ℝ) 1) :
    Metric.ball x (1 : ℝ) = Set.univ := by
  ext y
  simp only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, mem_univ, iff_true]
  exact abs_lt.mpr ⟨by linarith [x.2.1, x.2.2, y.2.1, y.2.2],
    by linarith [x.2.1, x.2.2, y.2.1, y.2.2]⟩

/-- On $X = (0, 1)$, the singleton collection $\{X\}$ is a uniformly bounded open-ball cover (with
uniform radius bound $R = 1$). -/
theorem isUniformlyBoundedOpenBallCover_singleton_univ_Ioo :
    IsUniformlyBoundedOpenBallCover ({Set.univ} : Set (Set (Set.Ioo (0 : ℝ) 1))) := by
  refine ⟨1, zero_lt_one, fun B hB ↦ ?_⟩
  let x₀ : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  exact ⟨x₀, 1, zero_lt_one, le_rfl, (mem_singleton_iff.mp hB).trans (ball_one_eq_univ_Ioo x₀).symm⟩

/-- On $X = (0, 1)$, the singleton collection $\{X\}$ is a centered open-ball cover of $X$. -/
theorem isCenteredOpenBallCover_singleton_univ_Ioo :
    IsCenteredOpenBallCover ({Set.univ} : Set (Set (Set.Ioo (0 : ℝ) 1))) Set.univ :=
  fun x _ ↦ ⟨Set.univ, mem_singleton _, 1, zero_lt_one, (ball_one_eq_univ_Ioo x).symm⟩

/-- On $X = (0, 1)$, the singleton collection $\{X\}$ also admits the unbounded-radius
representation $\{B^o(x, 1 / x) : x \in (0, 1)\}$. -/
theorem singleton_univ_eq_range_ball_inv_Ioo :
    ({Set.univ} : Set (Set (Set.Ioo (0 : ℝ) 1))) =
      Set.range (fun x : Set.Ioo (0 : ℝ) 1 ↦ Metric.ball x (1 / x.1)) := by
  have hball : ∀ x : Set.Ioo (0 : ℝ) 1, Metric.ball x (1 / x.1) = Set.univ := fun x ↦
    univ_subset_iff.mp ((ball_one_eq_univ_Ioo x).symm.subset.trans
      (Metric.ball_subset_ball (one_lt_one_div x.2.1 x.2.2).le))
  ext B
  simp only [mem_singleton_iff, mem_range, hball]
  exact ⟨fun h ↦ ⟨⟨1 / 2, by norm_num, by norm_num⟩, h.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩

/-- A collection $\mathcal{C}$ of subsets of $(X, d)$ is an open Besicovitch family if each
$B \in \mathcal{C}$ admits a chosen center $c(B)$ and radius $r(B) > 0$ with
$B = B^o(c(B), r(B))$ such that distinct balls do not contain each other's chosen centers. -/
def IsOpenBesicovitchFamily {X : Type*} [MetricSpace X] (𝒞 : Set (Set X)) : Prop :=
  ∃ (c : 𝒞 → X) (r : 𝒞 → ℝ), (∀ B : 𝒞, 0 < r B ∧ B.1 = Metric.ball (c B) (r B)) ∧
    Pairwise (fun B₁ B₂ : 𝒞 ↦ c B₁ ∉ B₂.1 ∧ c B₂ ∉ B₁.1)

/-- Closed-ball counterpart of `IsOpenBesicovitchFamily`. -/
def IsClosedBesicovitchFamily {X : Type*} [MetricSpace X] (𝒞 : Set (Set X)) : Prop :=
  ∃ (c : 𝒞 → X) (r : 𝒞 → ℝ), (∀ B : 𝒞, 0 < r B ∧ B.1 = Metric.closedBall (c B) (r B)) ∧
    Pairwise (fun B₁ B₂ : 𝒞 ↦ c B₁ ∉ B₂.1 ∧ c B₂ ∉ B₁.1)

/-- A collection $\mathcal{C}$ is an open equal-radius Besicovitch family if there exist $r > 0$
and centers $c : \mathcal{C} \to X$ with $B = B^o(c(B), r)$ such that distinct balls in
$\mathcal{C}$ do not contain each other's chosen centers. -/
def IsOpenEqualRadiusBesicovitchFamily {X : Type*} [MetricSpace X] (𝒞 : Set (Set X)) : Prop :=
  ∃ (r : ℝ) (c : 𝒞 → X), 0 < r ∧ (∀ B : 𝒞, B.1 = Metric.ball (c B) r) ∧
    Pairwise (fun B₁ B₂ : 𝒞 ↦ c B₁ ∉ B₂.1 ∧ c B₂ ∉ B₁.1)

/-- Closed-ball counterpart of `IsOpenEqualRadiusBesicovitchFamily`. -/
def IsClosedEqualRadiusBesicovitchFamily {X : Type*} [MetricSpace X] (𝒞 : Set (Set X)) : Prop :=
  ∃ (r : ℝ) (c : 𝒞 → X), 0 < r ∧ (∀ B : 𝒞, B.1 = Metric.closedBall (c B) r) ∧
    Pairwise (fun B₁ B₂ : 𝒞 ↦ c B₁ ∉ B₂.1 ∧ c B₂ ∉ B₁.1)

/-- Every open equal-radius Besicovitch family is an open Besicovitch family. -/
theorem IsOpenEqualRadiusBesicovitchFamily.isOpenBesicovitchFamily {X : Type*} [MetricSpace X]
    {𝒞 : Set (Set X)} (h𝒞 : IsOpenEqualRadiusBesicovitchFamily 𝒞) :
    IsOpenBesicovitchFamily 𝒞 := by
  rcases h𝒞 with ⟨r, c, hr, hB, hsep⟩; exact ⟨c, fun _ ↦ r, fun B ↦ ⟨hr, hB B⟩, hsep⟩

/-- Every closed equal-radius Besicovitch family is a closed Besicovitch family. -/
theorem IsClosedEqualRadiusBesicovitchFamily.isClosedBesicovitchFamily {X : Type*} [MetricSpace X]
    {𝒞 : Set (Set X)} (h𝒞 : IsClosedEqualRadiusBesicovitchFamily 𝒞) :
    IsClosedBesicovitchFamily 𝒞 := by
  rcases h𝒞 with ⟨r, c, hr, hB, hsep⟩; exact ⟨c, fun _ ↦ r, fun B ↦ ⟨hr, hB B⟩, hsep⟩

/-- Open-ball equal-radius Besicovitch constant $E^o(X, d) \in [0, \infty]$. -/
noncomputable def openEqualRadiusBesicovitchConst (X : Type*) [MetricSpace X] : ℝ≥0∞ :=
  ⨆ (y : X) (𝒞 : Set (Set X)) (_ : IsOpenEqualRadiusBesicovitchFamily 𝒞),
    ∑' B : 𝒞, B.1.indicator (1 : X → ℝ≥0∞) y

/-- Closed-ball equal-radius Besicovitch constant $E^{cl}(X, d) \in [0, \infty]$. -/
noncomputable def closedEqualRadiusBesicovitchConst (X : Type*) [MetricSpace X] : ℝ≥0∞ :=
  ⨆ (y : X) (𝒞 : Set (Set X)) (_ : IsClosedEqualRadiusBesicovitchFamily 𝒞),
    ∑' B : 𝒞, B.1.indicator (1 : X → ℝ≥0∞) y

private lemma equalRadiusFamily_iSup_eq_nat {X : Type*}
    (ballFn : X → ℝ → Set X) (hself : ∀ (x : X) {r : ℝ}, 0 < r → x ∈ ballFn x r) :
    (⨆ (y : X) (𝒞 : Set (Set X))
      (_ : ∃ (r : ℝ) (c : 𝒞 → X), 0 < r ∧ (∀ B : 𝒞, B.1 = ballFn (c B) r) ∧
        Pairwise (fun B₁ B₂ : 𝒞 ↦ c B₁ ∉ B₂.1 ∧ c B₂ ∉ B₁.1)),
      ∑' B : 𝒞, B.1.indicator (1 : X → ℝ≥0∞) y) =
      ⨆ (y : X) (k : ℕ)
        (_ : ∃ (r : ℝ) (c : Fin k → X), 0 < r ∧ (∀ i, y ∈ ballFn (c i) r) ∧
          Pairwise (fun i j : Fin k ↦ c i ∉ ballFn (c j) r)), (k : ℝ≥0∞) := by
  classical
  apply le_antisymm
  · refine iSup_le fun y ↦ iSup₂_le fun 𝒞 ⟨r, c, hr, hB, hsep⟩ ↦ ?_
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let s' : Finset 𝒞 := s.filter fun B ↦ y ∈ B.1
    have hsum : ∑ B ∈ s, B.1.indicator (1 : X → ℝ≥0∞) y = (s'.card : ℝ≥0∞) := by
      calc
        ∑ B ∈ s, B.1.indicator (1 : X → ℝ≥0∞) y = ∑ _B ∈ s', (1 : ℝ≥0∞) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          by_cases hy : y ∈ B.1 <;> simp [hy]
        _ = (s'.card : ℝ≥0∞) := by simp
    rw [hsum]
    let e : Fin s'.card ≃ ↥s' := s'.equivFin.symm
    refine le_iSup_of_le y <| le_iSup_of_le s'.card <| le_iSup_of_le ?_ le_rfl
    refine ⟨r, fun i ↦ c (e i).1, hr, ?_, ?_⟩
    · intro i
      have hyB : y ∈ ((e i).1 : Set X) := (Finset.mem_filter.mp (e i).2).2
      rwa [hB (e i).1] at hyB
    · intro i j hij
      have hne : (e i).1 ≠ (e j).1 := fun h' ↦ hij (e.injective (Subtype.ext h'))
      have hnot := (hsep hne).1
      rwa [hB (e j).1] at hnot
  · refine iSup_le fun y ↦ iSup_le fun k ↦ iSup_le fun ⟨r, c, hr, hyc, hsep⟩ ↦ ?_
    let f : Fin k → Set X := fun i ↦ ballFn (c i) r
    have hfinj : Function.Injective f := fun i j hij ↦ by
      by_contra hne
      have hci : c i ∈ f i := hself (c i) hr
      rw [hij] at hci
      exact hsep hne hci
    let 𝒞 : Set (Set X) := Set.range f
    let g : 𝒞 → Fin k := fun B ↦ B.2.choose
    have hg : ∀ B : 𝒞, f (g B) = B.1 := fun B ↦ B.2.choose_spec
    have h𝒞 : ∃ (r' : ℝ) (c' : 𝒞 → X), 0 < r' ∧ (∀ B : 𝒞, B.1 = ballFn (c' B) r') ∧
        Pairwise (fun B₁ B₂ : 𝒞 ↦ c' B₁ ∉ B₂.1 ∧ c' B₂ ∉ B₁.1) := by
      refine ⟨r, fun B ↦ c (g B), hr, fun B ↦ (hg B).symm, fun B₁ B₂ hne ↦ ?_⟩
      have hgne : g B₁ ≠ g B₂ := fun h' ↦ hne (Subtype.ext (by rw [← hg B₁, ← hg B₂, h']))
      change c (g B₁) ∉ B₂.1 ∧ c (g B₂) ∉ B₁.1
      rw [← hg B₁, ← hg B₂]
      exact ⟨hsep hgne, hsep hgne.symm⟩
    refine le_iSup_of_le y <| le_iSup₂_of_le 𝒞 h𝒞 ?_
    let emb : Fin k ↪ 𝒞 :=
      ⟨fun i ↦ ⟨f i, mem_range_self i⟩, fun i j h' ↦ hfinj (congrArg Subtype.val h')⟩
    let s : Finset 𝒞 := Finset.univ.map emb
    calc
      (k : ℝ≥0∞) = ∑ i : Fin k, (emb i).1.indicator (1 : X → ℝ≥0∞) y := by
        have h1 : ∀ i : Fin k, (emb i).1.indicator (1 : X → ℝ≥0∞) y = 1 :=
          fun i ↦ indicator_of_mem (hyc i) _
        simp [h1]
      _ = ∑ B ∈ s, B.1.indicator (1 : X → ℝ≥0∞) y :=
        (Finset.sum_map Finset.univ emb (fun B : 𝒞 ↦ B.1.indicator (1 : X → ℝ≥0∞) y)).symm
      _ ≤ ∑' B : 𝒞, B.1.indicator (1 : X → ℝ≥0∞) y := sum_le_tsum s

private lemma openEqualRadiusBesicovitchConst_eq_iSup_nat (X : Type*) [MetricSpace X] :
    openEqualRadiusBesicovitchConst X =
      ⨆ (y : X) (k : ℕ)
        (_ : ∃ (r : ℝ) (c : Fin k → X), 0 < r ∧ (∀ i, dist y (c i) < r) ∧
          Pairwise (fun i j : Fin k ↦ r ≤ dist (c i) (c j))), (k : ℝ≥0∞) := by
  have heq := equalRadiusFamily_iSup_eq_nat (X := X) Metric.ball
    (fun _ _ hr ↦ Metric.mem_ball_self hr)
  refine (rfl : openEqualRadiusBesicovitchConst X = _).trans (heq.trans ?_)
  congr! with y k
  simp [Metric.mem_ball]

private lemma closedEqualRadiusBesicovitchConst_eq_iSup_nat (X : Type*) [MetricSpace X] :
    closedEqualRadiusBesicovitchConst X =
      ⨆ (y : X) (k : ℕ)
        (_ : ∃ (r : ℝ) (c : Fin k → X), 0 < r ∧ (∀ i, dist y (c i) ≤ r) ∧
          Pairwise (fun i j : Fin k ↦ r < dist (c i) (c j))), (k : ℝ≥0∞) := by
  have heq := equalRadiusFamily_iSup_eq_nat (X := X) Metric.closedBall
    (fun _ _ hr ↦ Metric.mem_closedBall_self hr.le)
  refine (rfl : closedEqualRadiusBesicovitchConst X = _).trans (heq.trans ?_)
  congr! with y k
  simp [Metric.mem_closedBall]

/-- The open-ball and closed-ball equal-radius Besicovitch constants of any metric space $(X, d)$
coincide. -/
theorem openEqualRadiusBesicovitchConst_eq_closedEqualRadiusBesicovitchConst
    (X : Type*) [MetricSpace X] :
    openEqualRadiusBesicovitchConst X = closedEqualRadiusBesicovitchConst X := by
  classical
  rw [openEqualRadiusBesicovitchConst_eq_iSup_nat, closedEqualRadiusBesicovitchConst_eq_iSup_nat]
  apply le_antisymm
  · refine iSup_le fun y ↦ iSup_le fun k ↦ iSup_le fun ⟨r, c, _, hyc, hsep⟩ ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hk0)
      let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ dist y (c i)
      have hMr : M < r := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hyc i
      have hM0 : 0 ≤ M := by
        obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
        exact dist_nonneg.trans (Finset.le_sup' (fun i ↦ dist y (c i)) (Finset.mem_univ i₀))
      let s : ℝ := (M + r) / 2
      refine le_iSup_of_le y <| le_iSup_of_le k <| le_iSup_of_le ?_ le_rfl
      refine ⟨s, c, by dsimp [s]; linarith, fun i ↦ (Finset.le_sup' (fun j ↦ dist y (c j))
        (Finset.mem_univ i)).trans (by dsimp [s]; linarith),
        fun i j hij ↦ (by dsimp [s]; linarith : s < r).trans_le (hsep hij)⟩
  · refine iSup_le fun y ↦ iSup_le fun k ↦ iSup_le fun ⟨r, c, hr, hyc, hsep⟩ ↦ ?_
    let P : Finset (Fin k × Fin k) := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2
    rcases P.eq_empty_or_nonempty with hPemp | hPne
    · refine le_iSup_of_le y <| le_iSup_of_le k <| le_iSup_of_le ?_ le_rfl
      refine ⟨r + 1, c, by linarith, fun i ↦ (hyc i).trans_lt (lt_add_one r), fun i j hij ↦ ?_⟩
      have hmem : (i, j) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      rw [hPemp] at hmem
      exact False.elim (Finset.notMem_empty _ hmem)
    · let m : ℝ := P.inf' hPne fun p ↦ dist (c p.1) (c p.2)
      have hrm : r < m := (Finset.lt_inf'_iff hPne).mpr fun p hp ↦
        hsep (Finset.mem_filter.mp hp).2
      let s : ℝ := (r + m) / 2
      refine le_iSup_of_le y <| le_iSup_of_le k <| le_iSup_of_le ?_ le_rfl
      refine ⟨s, c, by dsimp [s]; linarith,
        fun i ↦ (hyc i).trans_lt (by dsimp [s]; linarith), fun i j hij ↦ ?_⟩
      have hmem : (i, j) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      exact (by dsimp [s]; linarith : s ≤ m).trans
        (Finset.inf'_le (fun p ↦ dist (c p.1) (c p.2)) hmem)

/-- Canonical equal-radius Besicovitch constant $E(X, d)$ of a metric space $(X, d)$. -/
noncomputable def equalRadiusBesicovitchConst (X : Type*) [MetricSpace X] : ℝ≥0∞ :=
  openEqualRadiusBesicovitchConst X

/-- `equalRadiusBesicovitchConst` agrees with `openEqualRadiusBesicovitchConst`. -/
theorem equalRadiusBesicovitchConst_eq_open (X : Type*) [MetricSpace X] :
    equalRadiusBesicovitchConst X = openEqualRadiusBesicovitchConst X := rfl

/-- `equalRadiusBesicovitchConst` agrees with `closedEqualRadiusBesicovitchConst`. -/
theorem equalRadiusBesicovitchConst_eq_closed (X : Type*) [MetricSpace X] :
    equalRadiusBesicovitchConst X = closedEqualRadiusBesicovitchConst X :=
  openEqualRadiusBesicovitchConst_eq_closedEqualRadiusBesicovitchConst X

/-- A metric space $(X, d)$ has the equal-radius Besicovitch intersection property with real
constant $E < \infty$ if $0 \le E$ and $E(X, d) \le E$. -/
def HasEqualRadiusBesicovitch (X : Type*) [MetricSpace X] (E : ℝ) : Prop :=
  0 ≤ E ∧ equalRadiusBesicovitchConst X ≤ ENNReal.ofReal E

/-- Explicit unfolding of `HasEqualRadiusBesicovitch`. -/
theorem hasEqualRadiusBesicovitch_def (X : Type*) [MetricSpace X] (E : ℝ) :
    HasEqualRadiusBesicovitch X E ↔ 0 ≤ E ∧ equalRadiusBesicovitchConst X ≤ ENNReal.ofReal E :=
  Iff.rfl

/-- On any nonempty metric space, $1 \le E(X, d)$. -/
theorem one_le_equalRadiusBesicovitchConst (X : Type*) [MetricSpace X] [Nonempty X] :
    1 ≤ equalRadiusBesicovitchConst X := by
  obtain ⟨y⟩ := ‹Nonempty X›
  rw [equalRadiusBesicovitchConst_eq_open, openEqualRadiusBesicovitchConst_eq_iSup_nat]
  refine le_iSup_of_le y <| le_iSup_of_le 1 <| le_iSup_of_le ?_ (by simp)
  exact ⟨1, fun _ ↦ y, zero_lt_one, fun _ ↦ by simp,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩

/-- On a nonempty metric space, any equal-radius Besicovitch bound $E$ satisfies $1 \le E$. -/
theorem HasEqualRadiusBesicovitch.one_le {X : Type*} [MetricSpace X] [Nonempty X] {E : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) : 1 ≤ E := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal E := (one_le_equalRadiusBesicovitchConst X).trans hE.2
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hE.1] at h1

/-- Pointwise multiplicity bound for open equal-radius Besicovitch families under
`HasEqualRadiusBesicovitch X E`. -/
theorem HasEqualRadiusBesicovitch.tsum_open_le {X : Type*} [MetricSpace X] {E : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) {𝒞 : Set (Set X)}
    (h𝒞 : IsOpenEqualRadiusBesicovitchFamily 𝒞) (y : X) :
    ∑' B : 𝒞, B.1.indicator (1 : X → ℝ≥0∞) y ≤ ENNReal.ofReal E := by
  refine le_trans ?_ hE.2
  rw [equalRadiusBesicovitchConst_eq_open, openEqualRadiusBesicovitchConst]
  exact le_iSup_of_le y (le_iSup₂_of_le 𝒞 h𝒞 le_rfl)

/-- Pointwise multiplicity bound for closed equal-radius Besicovitch families under
`HasEqualRadiusBesicovitch X E`. -/
theorem HasEqualRadiusBesicovitch.tsum_closed_le {X : Type*} [MetricSpace X] {E : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) {𝒞 : Set (Set X)}
    (h𝒞 : IsClosedEqualRadiusBesicovitchFamily 𝒞) (y : X) :
    ∑' B : 𝒞, B.1.indicator (1 : X → ℝ≥0∞) y ≤ ENNReal.ofReal E := by
  refine le_trans ?_ hE.2
  rw [equalRadiusBesicovitchConst_eq_closed, closedEqualRadiusBesicovitchConst]
  exact le_iSup_of_le y (le_iSup₂_of_le 𝒞 h𝒞 le_rfl)

private lemma finite_and_ncard_le_of_tsum_indicator_le {X : Type*} {E : ℝ} (hE : 0 ≤ E)
    {𝒞 : Set (Set X)} {y : X}
    (htsum : ∑' B : 𝒞, B.1.indicator (1 : X → ℝ≥0∞) y ≤ ENNReal.ofReal E) :
    {B : 𝒞 | y ∈ B.1}.Finite ∧ {B : 𝒞 | y ∈ B.1}.ncard ≤ ⌊E⌋₊ := by
  classical
  have hsum_eq : ∀ s : Finset 𝒞, (↑s : Set 𝒞) ⊆ {B : 𝒞 | y ∈ B.1} →
      (s.card : ℝ≥0∞) ≤ ENNReal.ofReal E := by
    intro s hs
    calc
      (s.card : ℝ≥0∞) = ∑ _B ∈ s, (1 : ℝ≥0∞) := by simp
      _ = ∑ B ∈ s, B.1.indicator (1 : X → ℝ≥0∞) y := Finset.sum_congr rfl fun B hB ↦ by
          have hyB : y ∈ B.1 := hs hB
          simp [hyB]
      _ ≤ ∑' B : 𝒞, B.1.indicator (1 : X → ℝ≥0∞) y := sum_le_tsum s
      _ ≤ ENNReal.ofReal E := htsum
  have hfin : {B : 𝒞 | y ∈ B.1}.Finite := by
    by_contra hinf
    obtain ⟨s, hssub, hscard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊E⌋₊ + 1)
    have hle := hsum_eq s hssub
    rw [hscard, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hE] at hle
    have hlt : E < ((⌊E⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one E
    exact not_lt_of_ge hle hlt
  refine ⟨hfin, ?_⟩
  have hle := hsum_eq hfin.toFinset (by simp)
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hE] at hle
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact Nat.le_floor hle

/-- Finite-fiber consequence of `HasEqualRadiusBesicovitch` for open equal-radius Besicovitch
families: at most $\lfloor E \rfloor$ balls in $\mathcal{C}$ can contain any given point $y$. -/
theorem HasEqualRadiusBesicovitch.finite_mem_open {X : Type*} [MetricSpace X] {E : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) {𝒞 : Set (Set X)}
    (h𝒞 : IsOpenEqualRadiusBesicovitchFamily 𝒞) (y : X) :
    {B : 𝒞 | y ∈ B.1}.Finite ∧ {B : 𝒞 | y ∈ B.1}.ncard ≤ ⌊E⌋₊ :=
  finite_and_ncard_le_of_tsum_indicator_le hE.1 (hE.tsum_open_le h𝒞 y)

/-- Finite-fiber consequence of `HasEqualRadiusBesicovitch` for closed equal-radius Besicovitch
families. -/
theorem HasEqualRadiusBesicovitch.finite_mem_closed {X : Type*} [MetricSpace X] {E : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) {𝒞 : Set (Set X)}
    (h𝒞 : IsClosedEqualRadiusBesicovitchFamily 𝒞) (y : X) :
    {B : 𝒞 | y ∈ B.1}.Finite ∧ {B : 𝒞 | y ∈ B.1}.ncard ≤ ⌊E⌋₊ :=
  finite_and_ncard_le_of_tsum_indicator_le hE.1 (hE.tsum_closed_le h𝒞 y)

/-- Monotonicity of the equal-radius Besicovitch constant under passing to any metric subspace. -/
theorem equalRadiusBesicovitchConst_subtype_le {X : Type*} [MetricSpace X] (s : Set X) :
    equalRadiusBesicovitchConst ↥s ≤ equalRadiusBesicovitchConst X := by
  rw [equalRadiusBesicovitchConst_eq_open, equalRadiusBesicovitchConst_eq_open,
    openEqualRadiusBesicovitchConst_eq_iSup_nat, openEqualRadiusBesicovitchConst_eq_iSup_nat]
  refine iSup_le fun y ↦ iSup_le fun k ↦ iSup_le fun ⟨r, c, hr, hyc, hsep⟩ ↦ ?_
  refine le_iSup_of_le y.1 <| le_iSup_of_le k <| le_iSup_of_le ?_ le_rfl
  exact ⟨r, fun i ↦ (c i).1, hr, hyc, hsep⟩

/-- Any subspace of a metric space with the equal-radius Besicovitch intersection property
inherits the property with the same constant $E$. -/
theorem HasEqualRadiusBesicovitch.subtype {X : Type*} [MetricSpace X] {E : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (s : Set X) : HasEqualRadiusBesicovitch ↥s E :=
  ⟨hE.1, (equalRadiusBesicovitchConst_subtype_le s).trans hE.2⟩

private lemma abs_sub_lt_of_same_sign {y a b r : ℝ} (ha : |a - y| < r) (hb : |b - y| < r)
    (hsgn : decide (y ≤ a) = decide (y ≤ b)) : |a - b| < r := by
  by_cases hle : y ≤ a
  · have hleb : y ≤ b := of_decide_eq_true (by simpa [hle] using hsgn.symm)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at ha
    rw [abs_of_nonneg (sub_nonneg.mpr hleb)] at hb
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have hlta : a < y := not_le.mp hle
    have hltb : b < y := not_le.mp fun hleb ↦ by simp [hle, hleb] at hsgn
    rw [abs_of_neg (sub_neg.mpr hlta)] at ha
    rw [abs_of_neg (sub_neg.mpr hltb)] at hb
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- On $\mathbb{R}^d$ equipped with the $\ell_\infty$ sup-metric (`Fin d → ℝ`), the equal-radius
Besicovitch constant is $2^d$. -/
theorem equalRadiusBesicovitchConst_pi_fin (d : ℕ) :
    equalRadiusBesicovitchConst (Fin d → ℝ) = (2 : ℝ≥0∞) ^ d := by
  classical
  apply le_antisymm
  · rw [equalRadiusBesicovitchConst_eq_open, openEqualRadiusBesicovitchConst_eq_iSup_nat]
    refine iSup_le fun y ↦ iSup_le fun k ↦ iSup_le fun ⟨r, c, hr, hyc, hsep⟩ ↦ ?_
    let sgn : Fin k → (Fin d → Bool) := fun i m ↦ decide (y m ≤ c i m)
    have hinj : Function.Injective sgn := fun i j hij ↦ by
      by_contra hne
      refine not_lt_of_ge (hsep hne) ((dist_pi_lt_iff hr).mpr fun m ↦ ?_)
      exact abs_sub_lt_of_same_sign
        (by simpa [Real.dist_eq, abs_sub_comm] using (dist_pi_lt_iff hr).mp (hyc i) m)
        (by simpa [Real.dist_eq, abs_sub_comm] using (dist_pi_lt_iff hr).mp (hyc j) m)
        (congrFun hij m)
    have hcard : k ≤ 2 ^ d := by
      simpa [Fintype.card_fin, Fintype.card_pi, Fintype.card_bool] using
        Fintype.card_le_of_injective sgn hinj
    exact_mod_cast hcard
  · rw [equalRadiusBesicovitchConst_eq_closed, closedEqualRadiusBesicovitchConst_eq_iSup_nat]
    let e : Fin (2 ^ d) ≃ (Fin d → Bool) :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_bool])).symm
    let c : Fin (2 ^ d) → (Fin d → ℝ) := fun i m ↦ if e i m then (1 : ℝ) else -1
    refine le_iSup_of_le 0 <| le_iSup_of_le (2 ^ d) <| le_iSup_of_le ?_ (by norm_cast)
    refine ⟨1, c, zero_lt_one, fun i ↦ (dist_pi_le_iff zero_le_one).mpr fun m ↦ ?_,
      fun i j hij ↦ ?_⟩
    · simp only [Pi.zero_apply, c, Real.dist_eq, zero_sub, abs_neg]; split_ifs <;> norm_num
    · obtain ⟨m, hm⟩ := Function.ne_iff.mp (fun h' ↦ hij (e.injective h'))
      have h2 : (2 : ℝ) ≤ dist (c i) (c j) := by
        refine le_trans ?_ (dist_le_pi_dist (c i) (c j) m)
        simp only [c, Real.dist_eq]
        cases h1 : e i m <;> cases h2' : e j m <;>
          first | exact absurd (h1.trans h2'.symm) hm | norm_num
      linarith

/-- On $(\mathbb{R}^2, \|\cdot\|_\infty)$ (`Fin 2 → ℝ`), $E(\mathbb{R}^2, \|\cdot\|_\infty) = 4$. -/
theorem equalRadiusBesicovitchConst_plane_linf : equalRadiusBesicovitchConst (Fin 2 → ℝ) = 4 := by
  rw [equalRadiusBesicovitchConst_pi_fin]; norm_num

/-- $(\mathbb{R}^d, \|\cdot\|_\infty)$ satisfies the equal-radius Besicovitch intersection
property with constant $2^d$. -/
theorem hasEqualRadiusBesicovitch_pi_fin (d : ℕ) :
    HasEqualRadiusBesicovitch (Fin d → ℝ) ((2 : ℝ) ^ d) := by
  refine ⟨by positivity, ?_⟩
  rw [equalRadiusBesicovitchConst_pi_fin, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

/-- $(\mathbb{R}^2, \|\cdot\|_\infty)$ satisfies the equal-radius Besicovitch intersection
property with constant $4$. -/
theorem hasEqualRadiusBesicovitch_plane_linf : HasEqualRadiusBesicovitch (Fin 2 → ℝ) 4 := by
  convert hasEqualRadiusBesicovitch_pi_fin 2 using 1; norm_num

/-- $\mathbb{R}$ with the standard metric satisfies the equal-radius Besicovitch intersection
property with constant $2$. -/
theorem hasEqualRadiusBesicovitch_real : HasEqualRadiusBesicovitch ℝ 2 := by
  refine ⟨by norm_num, ?_⟩
  rw [equalRadiusBesicovitchConst_eq_open, openEqualRadiusBesicovitchConst_eq_iSup_nat]
  refine iSup_le fun y ↦ iSup_le fun k ↦ iSup_le fun ⟨r, c, _, hyc, hsep⟩ ↦ ?_
  let sgn : Fin k → Bool := fun i ↦ decide (y ≤ c i)
  have hinj : Function.Injective sgn := fun i j hij ↦ by
    by_contra hne
    refine not_lt_of_ge (hsep hne) ?_
    rw [Real.dist_eq]
    exact abs_sub_lt_of_same_sign
      (by simpa [Real.dist_eq, abs_sub_comm] using hyc i)
      (by simpa [Real.dist_eq, abs_sub_comm] using hyc j) hij
  have hcard : k ≤ 2 := by
    simpa [Fintype.card_fin, Fintype.card_bool] using Fintype.card_le_of_injective sgn hinj
  rw [ENNReal.ofReal_ofNat]; exact_mod_cast hcard

/-! ### Adapted signed filters and support inclusion -/

/-- An open-ball filter $\{\mu_{x, r}\}_{x \in X}$ is adapted to $\mu$ with constant $M$ if
$0 \le M$ and $|\mu_{x, r}|(B^o(y, s) \cap B^o(x, r)) \le M\,\mu(B^o(y, s) \cap B^o(x, r))$ for
all $x, y \in X$ and $0 < s \le r$. -/
def IsOpenAdaptedFilter {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ (x y : X) (s : ℝ), 0 < s → s ≤ r →
    (ν x).totalVariation ((Subtype.val : ↥(Metric.ball x r) → X) ⁻¹' Metric.ball y s) ≤
      ENNReal.ofReal M * μ (Metric.ball y s ∩ Metric.ball x r)

/-- Closed-ball counterpart of `IsOpenAdaptedFilter`. -/
def IsClosedAdaptedFilter {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ (x y : X) (s : ℝ), 0 < s → s ≤ r →
    (ν x).totalVariation ((Subtype.val : ↥(Metric.closedBall x r) → X) ⁻¹' Metric.closedBall y s) ≤
      ENNReal.ofReal M * μ (Metric.closedBall y s ∩ Metric.closedBall x r)

/-- Explicit unfolding of `IsOpenAdaptedFilter`. -/
theorem isOpenAdaptedFilter_def {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)) (M : ℝ) :
    IsOpenAdaptedFilter μ r ν M ↔ 0 ≤ M ∧ ∀ (x y : X) (s : ℝ), 0 < s → s ≤ r →
      (ν x).totalVariation ((Subtype.val : ↥(Metric.ball x r) → X) ⁻¹' Metric.ball y s) ≤
        ENNReal.ofReal M * μ (Metric.ball y s ∩ Metric.ball x r) := Iff.rfl

/-- Explicit unfolding of `IsClosedAdaptedFilter`. -/
theorem isClosedAdaptedFilter_def {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (r : ℝ) (ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)) (M : ℝ) :
    IsClosedAdaptedFilter μ r ν M ↔ 0 ≤ M ∧ ∀ (x y : X) (s : ℝ), 0 < s → s ≤ r →
      (ν x).totalVariation
          ((Subtype.val : ↥(Metric.closedBall x r) → X) ⁻¹' Metric.closedBall y s) ≤
        ENNReal.ofReal M * μ (Metric.closedBall y s ∩ Metric.closedBall x r) := Iff.rfl

private lemma tv_le_mul_iff_div_le {a b : ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M) (ha : a ≠ ∞) (hb : b ≠ ∞) :
    a ≤ ENNReal.ofReal M * b ↔ (b = 0 → a = 0) ∧ (0 < b → a.toReal / b.toReal ≤ M) := by
  refine ⟨fun h ↦ ⟨fun hb0 ↦ nonpos_iff_eq_zero.mp (by simpa [hb0] using h), fun hbpos ↦ ?_⟩,
    fun ⟨hz, hdiv⟩ ↦ ?_⟩
  · rw [div_le_iff₀ (ENNReal.toReal_pos hbpos.ne' hb)]
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hto
  · rcases eq_or_ne b 0 with rfl | hb0
    · simp [hz rfl]
    · have hmul := (div_le_iff₀ (ENNReal.toReal_pos hb0 hb)).mp (hdiv (pos_iff_ne_zero.mpr hb0))
      rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_mul hM]
      exact ENNReal.ofReal_le_ofReal hmul

/-- Guarded ratio-form equivalence for `IsOpenAdaptedFilter` when $\mu$ is boundedly finite. -/
theorem isOpenAdaptedFilter_iff_div_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} (hμ : IsBoundedFiniteMeasure μ) (r : ℝ)
    (ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)) (M : ℝ) :
    IsOpenAdaptedFilter μ r ν M ↔ 0 ≤ M ∧ ∀ (x y : X) (s : ℝ), 0 < s → s ≤ r →
      (μ (Metric.ball y s ∩ Metric.ball x r) = 0 →
        (ν x).totalVariation ((Subtype.val : ↥(Metric.ball x r) → X) ⁻¹' Metric.ball y s) = 0) ∧
      (0 < μ (Metric.ball y s ∩ Metric.ball x r) →
        ((ν x).totalVariation.real
          ((Subtype.val : ↥(Metric.ball x r) → X) ⁻¹' Metric.ball y s)) /
            μ.real (Metric.ball y s ∩ Metric.ball x r) ≤ M) := by
  refine and_congr_right fun hM ↦ forall_congr' fun x ↦ forall_congr' fun y ↦
    forall_congr' fun s ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hfin : μ (Metric.ball y s ∩ Metric.ball x r) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt (isBoundedFiniteMeasure_iff_ball.mp hμ x r)).ne
  simpa [Measure.real] using tv_le_mul_iff_div_le hM (measure_ne_top _ _) hfin

/-- Guarded ratio-form equivalence for `IsClosedAdaptedFilter` when $\mu$ is boundedly finite. -/
theorem isClosedAdaptedFilter_iff_div_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} (hμ : IsBoundedFiniteMeasure μ) (r : ℝ)
    (ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)) (M : ℝ) :
    IsClosedAdaptedFilter μ r ν M ↔ 0 ≤ M ∧ ∀ (x y : X) (s : ℝ), 0 < s → s ≤ r →
      (μ (Metric.closedBall y s ∩ Metric.closedBall x r) = 0 →
        (ν x).totalVariation
          ((Subtype.val : ↥(Metric.closedBall x r) → X) ⁻¹' Metric.closedBall y s) = 0) ∧
      (0 < μ (Metric.closedBall y s ∩ Metric.closedBall x r) →
        ((ν x).totalVariation.real
          ((Subtype.val : ↥(Metric.closedBall x r) → X) ⁻¹' Metric.closedBall y s)) /
            μ.real (Metric.closedBall y s ∩ Metric.closedBall x r) ≤ M) := by
  refine and_congr_right fun hM ↦ forall_congr' fun x ↦ forall_congr' fun y ↦
    forall_congr' fun s ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hfin : μ (Metric.closedBall y s ∩ Metric.closedBall x r) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt
      (isBoundedFiniteMeasure_iff_closedBall.mp hμ x r)).ne
  simpa [Measure.real] using tv_le_mul_iff_div_le hM (measure_ne_top _ _) hfin

/-- If an open-ball filter $\{\mu_{x, r}\}_{x \in X}$ ($r > 0$) is adapted to $\mu$, then for every
$x \in X$ the support of $|\mu_{x, r}|$ inside $B^o(x, r)$ maps into $\mathrm{supp}\,\mu$. -/
theorem IsOpenAdaptedFilter.image_support_subset {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r : ℝ} {ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)} {M : ℝ}
    (hadapt : IsOpenAdaptedFilter μ r ν M) (hr : 0 < r) (x : X) :
    (Subtype.val : ↥(Metric.ball x r) → X) '' (ν x).totalVariation.support ⊆ μ.support := by
  rintro _ ⟨y, hy, rfl⟩
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨ε, hε, hballU⟩ := Metric.mem_nhds_iff.mp hU
  let s : ℝ := min (ε / 2) r
  have hs : 0 < s := lt_min (half_pos hε) hr
  have hsU : Metric.ball y.1 s ⊆ U :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hε.le))).trans hballU
  have hpre_nhds : (Subtype.val : ↥(Metric.ball x r) → X) ⁻¹' Metric.ball y.1 s ∈ 𝓝 y :=
    (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds (Metric.mem_ball_self hs)
  have hpos_tv := (Measure.mem_support_iff_forall y).mp hy _ hpre_nhds
  have hpos_prod := hpos_tv.trans_le (hadapt.2 x y.1 s hs (min_le_right _ _))
  exact (ENNReal.mul_pos_iff.mp hpos_prod).2.trans_le (measure_mono (inter_subset_left.trans hsU))

/-- Closed-ball counterpart of `IsOpenAdaptedFilter.image_support_subset`. -/
theorem IsClosedAdaptedFilter.image_support_subset {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r : ℝ} {ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)} {M : ℝ}
    (hadapt : IsClosedAdaptedFilter μ r ν M) (hr : 0 < r) (x : X) :
    (Subtype.val : ↥(Metric.closedBall x r) → X) '' (ν x).totalVariation.support ⊆ μ.support := by
  rintro _ ⟨y, hy, rfl⟩
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨ε, hε, hballU⟩ := Metric.mem_nhds_iff.mp hU
  let s : ℝ := min (ε / 2) r
  have hs : 0 < s := lt_min (half_pos hε) hr
  have hsU : Metric.closedBall y.1 s ⊆ U :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε))).trans hballU
  have hpre_nhds : (Subtype.val : ↥(Metric.closedBall x r) → X) ⁻¹' Metric.closedBall y.1 s ∈ 𝓝 y :=
    Filter.mem_of_superset
      ((Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds (Metric.mem_ball_self hs))
      (preimage_mono Metric.ball_subset_closedBall)
  have hpos_tv := (Measure.mem_support_iff_forall y).mp hy _ hpre_nhds
  have hpos_prod := hpos_tv.trans_le (hadapt.2 x y.1 s hs (min_le_right _ _))
  exact (ENNReal.mul_pos_iff.mp hpos_prod).2.trans_le (measure_mono (inter_subset_left.trans hsU))

end Papers.arxiv_2403_10437
