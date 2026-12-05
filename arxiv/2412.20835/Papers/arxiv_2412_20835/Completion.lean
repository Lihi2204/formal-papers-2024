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

public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Separation.Hausdorff
public import Papers.arxiv_2412_20835.Category
public import Papers.arxiv_2412_20835.Filters

/-!
# Separated Cover Spaces, Complete Cover Spaces, and Completion

This module formalizes point equivalence, separated cover spaces, complete cover spaces, lifting
and extension along dense cover embeddings, the regular Cauchy filter completion $C(X)$,
reflectiveness of complete cover spaces in $\mathbf{Cov}$, products of complete cover spaces, and
the characterization of separated cover spaces via injectivity of cover embeddings under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.20835».PointsEquiv`, `Papers.«arxiv-2412.20835».separated_char_tfae`:
  point equivalence in a cover space and its seven equivalent characterizations.
- `Papers.«arxiv-2412.20835».IsSeparatedCover`,
  `Papers.«arxiv-2412.20835».isSeparatedCover_iff_t2Space_coverTop`: separated cover spaces,
  discrete and metric instances, and equivalence with Hausdorffness of `CoverTop X`.
- `Papers.«arxiv-2412.20835».IsCoverDenseRange`, `Papers.«arxiv-2412.20835».eq_of_eqOn_dense`,
  `Papers.«arxiv-2412.20835».IsCompleteCover`, `Papers.«arxiv-2412.20835».cauchyFilterLim`:
  dense maps, Hausdorff uniqueness on dense subsets, complete cover spaces, and limit points
  $F^\vee$ of Cauchy filters.
- `Papers.«arxiv-2412.20835».IsDenseCoverEmbedding`,
  `Papers.«arxiv-2412.20835».liftCauchyFilter`,
  `Papers.«arxiv-2412.20835».isCompleteCover_iff_of_isDenseCoverEmbedding`,
  `Papers.«arxiv-2412.20835».denseLift`: lifting Cauchy filters along dense cover embeddings,
  completeness from a dense embedding, and unique extension of Cauchy and cover maps.
- `Papers.«arxiv-2412.20835».CoverCompletion`, `Papers.«arxiv-2412.20835».completionUnit`,
  `Papers.«arxiv-2412.20835».CoverEquiv`, `Papers.«arxiv-2412.20835».ComplCovCat`,
  `Papers.«arxiv-2412.20835».completionFunctor`, `Papers.«arxiv-2412.20835».completionAdjunction`,
  `Papers.«arxiv-2412.20835».embedding_injective_tfae`: completion $C(X)$, uniqueness up to cover
  equivalence, reflectiveness of $\mathbf{ComplCov}$ in $\mathbf{Cov}$, products of complete cover
  spaces, and injectivity of cover embeddings on separated cover spaces.

## Source correspondence

Corresponds to Section 5 (`\label{sec:completion}`, lines 772–1093 of `cover-spaces.tex` in
`arXiv:2412.20835v1`):
- Point equivalence and seven-way characterization (`\label{lem:separated-char}`): lines 780–813.
- Separated cover spaces, discrete and metric examples, and Hausdorffness: lines 815–832.
- Uniqueness on dense subsets (`\label{prop:dense-unique}`), complete cover spaces, $F^\vee$, and
  neighborhood characterization (`\label{lem:filter-point-char}`): lines 833–874.
- Lifting Cauchy filters (`\label{lem:filter-lift}`), dense-part completeness
  (`\label{lem:complete-part}`), and unique extension (`\label{thm:dense-lift}`): lines 876–967.
- Completion $C(X)$ (`\label{thm:completion}`), reflectiveness
  (`\label{cor:complete-reflective}`), and injectivity of embeddings
  (`\label{prop:embedding-injective}`): lines 969–1093.
-/

@[expose] public section

namespace Papers.arxiv_2412_20835

open CategoryTheory Filter Set Topology

universe u v w

/-! ### Point equivalence and `\label{lem:separated-char}` -/

section PrecoverPointsEquiv

variable {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]

/-- Every cover map between precover spaces is a Cauchy map. -/
theorem IsCoverMap.isCauchyMap {f : X → Y} (hf : IsCoverMap f) : IsCauchyMap f :=
  isCauchyMap_of_preimage_cauchyCover hf

/-- Every bundled `CoverMap` is a Cauchy map. -/
theorem CoverMap.isCauchyMap (f : CoverMap X Y) : IsCauchyMap f := f.isCoverMap.isCauchyMap

/-- Every cover embedding is a Cauchy map. -/
theorem IsCoverEmbedding.isCauchyMap {f : X → Y} (hf : IsCoverEmbedding f) : IsCauchyMap f :=
  hf.isCoverMap.isCauchyMap

/-- Two points `x` and `y` in a precover space `X` are equivalent if every Cauchy cover of `X`
contains a member containing both `x` and `y`. -/
def PointsEquiv (x y : X) : Prop :=
  ∀ ⦃C : Set (Set X)⦄, IsCauchyCover C → ∃ U ∈ C, x ∈ U ∧ y ∈ U

/-- Definitional equality for `PointsEquiv`. -/
theorem pointsEquiv_def (x y : X) :
    PointsEquiv x y = (∀ ⦃C : Set (Set X)⦄, IsCauchyCover C → ∃ U ∈ C, x ∈ U ∧ y ∈ U) := rfl

/-- Unfolding equivalence for `PointsEquiv`. -/
@[simp, grind =]
theorem pointsEquiv_iff {x y : X} :
    PointsEquiv x y ↔ ∀ C : Set (Set X), IsCauchyCover C → ∃ U ∈ C, x ∈ U ∧ y ∈ U := Iff.rfl

/-- `PointsEquiv` is reflexive on any precover space. -/
theorem PointsEquiv.refl (x : X) : PointsEquiv x x := fun _ hC ↦
  let ⟨U, hUC, hxU⟩ := hC.exists_mem x; ⟨U, hUC, hxU, hxU⟩

/-- `PointsEquiv` is symmetric on any precover space. -/
theorem PointsEquiv.symm {x y : X} (h : PointsEquiv x y) : PointsEquiv y x := fun _ hC ↦
  let ⟨U, hUC, hxU, hyU⟩ := h hC; ⟨U, hUC, hyU, hxU⟩

/-- Symmetry equivalence for `PointsEquiv`. -/
theorem pointsEquiv_comm {x y : X} : PointsEquiv x y ↔ PointsEquiv y x :=
  ⟨PointsEquiv.symm, PointsEquiv.symm⟩

end PrecoverPointsEquiv

section CoverPointsEquiv

variable {X : Type u} [CoverSpace X]

private theorem coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv_nhds {x y : X} :
    (coverNhdsFilter x).sets ⊆ (coverNhdsFilter y).sets ↔
      CauchyFilterEquiv (coverNhdsFilter x) (coverNhdsFilter y) :=
  ⟨cauchyFilterEquiv_of_sets_subset_left (isCauchyFilter_coverNhdsFilter x),
    (isRegularCauchyFilter_coverNhdsFilter x).sets_subset_of_cauchyFilterEquiv⟩

private theorem cauchyFilterEquiv_nhds_iff_eq {x y : X} :
    CauchyFilterEquiv (coverNhdsFilter x) (coverNhdsFilter y) ↔
      coverNhdsFilter x = coverNhdsFilter y :=
  ⟨(isRegularCauchyFilter_coverNhdsFilter x).eq_of_cauchyFilterEquiv
      (isRegularCauchyFilter_coverNhdsFilter y),
    fun h ↦ h ▸ (isCauchyFilter_coverNhdsFilter x).cauchyFilterEquiv_refl⟩

/-- In a cover space, two points are equivalent iff every Cauchy cover contains a common cover
neighborhood of both points. -/
theorem pointsEquiv_iff_forall_isCauchyCover_exists_isCoverNhds {x y : X} :
    PointsEquiv x y ↔
      ∀ C : Set (Set X), IsCauchyCover C → ∃ U ∈ C, IsCoverNhds x U ∧ IsCoverNhds y U := by
  refine ⟨fun h C hC ↦ ?_, fun h C hC ↦ ?_⟩
  · obtain ⟨V, ⟨U, hUC, hVU⟩, hxV, hyV⟩ := h hC.ratherBelow
    exact ⟨U, hUC, hVU.mono_left (singleton_subset_iff.mpr hxV),
      hVU.mono_left (singleton_subset_iff.mpr hyV)⟩
  · obtain ⟨U, hUC, hxU, hyU⟩ := h C hC
    exact ⟨U, hUC, hxU.mem, hyU.mem⟩

/-- In a cover space, `PointsEquiv x y` holds iff `(coverNhdsFilter x).sets` is contained in
`(coverNhdsFilter y).sets`. -/
theorem pointsEquiv_iff_coverNhdsFilter_sets_subset {x y : X} :
    PointsEquiv x y ↔ (coverNhdsFilter x).sets ⊆ (coverNhdsFilter y).sets := by
  rw [pointsEquiv_iff_forall_isCauchyCover_exists_isCoverNhds]
  refine ⟨fun h U hUx ↦ ?_, fun hsub C hC ↦ ?_⟩
  · obtain ⟨V, hVU, hxV, hyV⟩ := h {V : Set X | x ∈ V → V ⊆ U} (isCoverNhds_iff.mp hUx)
    exact hyV.mono (hVU hxV.mem)
  · obtain ⟨U, hUC, hUx⟩ := hC.exists_isCoverNhds x
    exact ⟨U, hUC, hUx, hsub hUx⟩

/-- In a cover space, `PointsEquiv x y` holds iff `coverNhdsFilter x` and `coverNhdsFilter y` are
equivalent as Cauchy filters. -/
theorem pointsEquiv_iff_cauchyFilterEquiv_coverNhdsFilter {x y : X} :
    PointsEquiv x y ↔ CauchyFilterEquiv (coverNhdsFilter x) (coverNhdsFilter y) :=
  pointsEquiv_iff_coverNhdsFilter_sets_subset.trans
    coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv_nhds

/-- In a cover space, `PointsEquiv x y` holds iff `coverNhdsFilter x = coverNhdsFilter y`. -/
theorem pointsEquiv_iff_coverNhdsFilter_eq {x y : X} :
    PointsEquiv x y ↔ coverNhdsFilter x = coverNhdsFilter y :=
  pointsEquiv_iff_cauchyFilterEquiv_coverNhdsFilter.trans cauchyFilterEquiv_nhds_iff_eq

/-- In a cover space, `PointsEquiv x y` holds iff every cover neighborhood of `x` contains `y`. -/
theorem pointsEquiv_iff_forall_isCoverNhds_mem {x y : X} :
    PointsEquiv x y ↔ ∀ U : Set X, IsCoverNhds x U → y ∈ U := by
  refine ⟨fun h U hU ↦ (pointsEquiv_iff_coverNhdsFilter_sets_subset.mp h hU).mem, fun h ↦ ?_⟩
  rw [pointsEquiv_iff_forall_isCauchyCover_exists_isCoverNhds]
  intro C hC
  obtain ⟨U, ⟨W, hWC, hUW⟩, hUx⟩ := hC.ratherBelow.exists_isCoverNhds x
  obtain ⟨V, hVimp, hVy⟩ := (coverRatherBelow_iff.mp hUW).exists_isCoverNhds y
  exact ⟨W, hWC, hUx.mono hUW.subset,
    hVy.mono (hVimp (setsOverlap_iff.mpr ⟨y, hVy.mem, h U hUx⟩))⟩

/-- In a cover space, `PointsEquiv x y` holds iff every cover neighborhood of `x` overlaps every
cover neighborhood of `y`. -/
theorem pointsEquiv_iff_forall_isCoverNhds_setsOverlap {x y : X} :
    PointsEquiv x y ↔ ∀ U V : Set X, IsCoverNhds x U → IsCoverNhds y V → SetsOverlap U V := by
  refine ⟨fun h U V hUx hVy ↦ setsOverlap_iff.mpr
    ⟨y, pointsEquiv_iff_forall_isCoverNhds_mem.mp h U hUx, hVy.mem⟩, fun h ↦ ?_⟩
  rw [pointsEquiv_iff_forall_isCauchyCover_exists_isCoverNhds]
  intro C hC
  obtain ⟨U, ⟨W, hWC, hUW⟩, hUx⟩ := hC.ratherBelow.exists_isCoverNhds x
  obtain ⟨V, hVimp, hVy⟩ := (coverRatherBelow_iff.mp hUW).exists_isCoverNhds y
  exact ⟨W, hWC, hUx.mono hUW.subset, hVy.mono (hVimp (h U V hUx hVy).symm)⟩

/-- Seven-way equivalence characterizing point equivalence for `x y : X` in a cover space `X`. -/
theorem separated_char_tfae (x y : X) :
    List.TFAE
      [(coverNhdsFilter x).sets ⊆ (coverNhdsFilter y).sets,
        CauchyFilterEquiv (coverNhdsFilter x) (coverNhdsFilter y),
        coverNhdsFilter x = coverNhdsFilter y,
        ∀ U : Set X, IsCoverNhds x U → y ∈ U,
        ∀ U V : Set X, IsCoverNhds x U → IsCoverNhds y V → SetsOverlap U V,
        ∀ C : Set (Set X), IsCauchyCover C → ∃ U ∈ C, IsCoverNhds x U ∧ IsCoverNhds y U,
        PointsEquiv x y] := by
  refine List.tfae_of_forall (b := PointsEquiv x y) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pointsEquiv_iff_coverNhdsFilter_sets_subset.symm
  · exact pointsEquiv_iff_cauchyFilterEquiv_coverNhdsFilter.symm
  · exact pointsEquiv_iff_coverNhdsFilter_eq.symm
  · exact pointsEquiv_iff_forall_isCoverNhds_mem.symm
  · exact pointsEquiv_iff_forall_isCoverNhds_setsOverlap.symm
  · exact pointsEquiv_iff_forall_isCauchyCover_exists_isCoverNhds.symm
  · exact Iff.rfl

/-- `PointsEquiv` is transitive in any cover space. -/
theorem PointsEquiv.trans {x y z : X} (hxy : PointsEquiv x y) (hyz : PointsEquiv y z) :
    PointsEquiv x z :=
  pointsEquiv_iff_coverNhdsFilter_eq.mpr <|
    (pointsEquiv_iff_coverNhdsFilter_eq.mp hxy).trans (pointsEquiv_iff_coverNhdsFilter_eq.mp hyz)

/-- Every Cauchy map between cover spaces pulls back cover neighborhoods. -/
theorem IsCauchyMap.isCoverNhds_preimage {Y : Type v} [CoverSpace Y] {f : X → Y}
    (hf : IsCauchyMap f) {x : X} {V : Set Y} (hV : IsCoverNhds (f x) V) :
    IsCoverNhds x (f ⁻¹' V) := by
  obtain ⟨W, hWV, hWmap⟩ :=
    (hf (isCauchyFilter_coverNhdsFilter x)).exists_mem_of_isCauchyCover (isCoverNhds_iff.mp hV)
  have hxW : IsCoverNhds x (f ⁻¹' W) := mem_coverNhdsFilter_iff.mp (mem_map.mp hWmap)
  exact hxW.mono (preimage_mono (hWV hxW.mem))

/-- Every Cauchy map between cover spaces preserves `PointsEquiv`. -/
theorem IsCauchyMap.pointsEquiv {Y : Type v} [CoverSpace Y] {f : X → Y} (hf : IsCauchyMap f)
    {x y : X} (hxy : PointsEquiv x y) : PointsEquiv (f x) (f y) := by
  rw [pointsEquiv_iff_forall_isCoverNhds_mem] at hxy ⊢
  exact fun V hV ↦ hxy (f ⁻¹' V) (hf.isCoverNhds_preimage hV)

end CoverPointsEquiv

/-- `PointsEquiv` forms a `Setoid` on any cover space `X`. -/
def pointsEquivSetoid (X : Type u) [CoverSpace X] : Setoid X where
  r := PointsEquiv
  iseqv := ⟨PointsEquiv.refl, PointsEquiv.symm, PointsEquiv.trans⟩

/-! ### Separated cover spaces, examples, and Hausdorffness -/

/-- A cover space `X` is separated if any two equivalent points of `X` are equal. -/
class IsSeparatedCover (X : Type u) [CoverSpace X] : Prop where
  /-- Equivalent points in a separated cover space coincide. -/
  eq_of_pointsEquiv : ∀ ⦃x y : X⦄, PointsEquiv x y → x = y

section SeparatedCover

variable {X : Type u} [CoverSpace X]

/-- In a separated cover space, equivalent points are equal. -/
theorem PointsEquiv.eq [IsSeparatedCover X] {x y : X} (h : PointsEquiv x y) : x = y :=
  IsSeparatedCover.eq_of_pointsEquiv h

/-- Unfolding characterization of `IsSeparatedCover`. -/
theorem isSeparatedCover_iff : IsSeparatedCover X ↔ ∀ x y : X, PointsEquiv x y → x = y :=
  ⟨fun h _ _ hxy ↦ h.eq_of_pointsEquiv hxy, fun h ↦ ⟨fun {_ _} hxy ↦ h _ _ hxy⟩⟩

/-- In a separated cover space, `PointsEquiv x y` is equivalent to `x = y`. -/
theorem pointsEquiv_iff_eq [IsSeparatedCover X] {x y : X} : PointsEquiv x y ↔ x = y :=
  ⟨PointsEquiv.eq, fun h ↦ h ▸ PointsEquiv.refl x⟩

/-- Characterization of `IsSeparatedCover` via inclusion of neighborhood filters. -/
theorem isSeparatedCover_iff_coverNhdsFilter_sets_subset :
    IsSeparatedCover X ↔
      ∀ x y : X, (coverNhdsFilter x).sets ⊆ (coverNhdsFilter y).sets → x = y := by
  simp_rw [isSeparatedCover_iff, ← pointsEquiv_iff_coverNhdsFilter_sets_subset]

/-- Characterization of `IsSeparatedCover` via Cauchy equivalence of neighborhood filters. -/
theorem isSeparatedCover_iff_cauchyFilterEquiv_coverNhdsFilter :
    IsSeparatedCover X ↔
      ∀ x y : X, CauchyFilterEquiv (coverNhdsFilter x) (coverNhdsFilter y) → x = y := by
  simp_rw [isSeparatedCover_iff, ← pointsEquiv_iff_cauchyFilterEquiv_coverNhdsFilter]

/-- Characterization of `IsSeparatedCover` via injectivity of `coverNhdsFilter`. -/
theorem isSeparatedCover_iff_coverNhdsFilter_injective :
    IsSeparatedCover X ↔ Function.Injective (coverNhdsFilter (X := X)) := by
  simp_rw [isSeparatedCover_iff, Function.Injective, ← pointsEquiv_iff_coverNhdsFilter_eq]

/-- Characterization of `IsSeparatedCover` via membership in cover neighborhoods. -/
theorem isSeparatedCover_iff_forall_isCoverNhds_mem :
    IsSeparatedCover X ↔ ∀ x y : X, (∀ U : Set X, IsCoverNhds x U → y ∈ U) → x = y := by
  simp_rw [isSeparatedCover_iff, ← pointsEquiv_iff_forall_isCoverNhds_mem]

/-- Characterization of `IsSeparatedCover` via overlap of cover neighborhoods. -/
theorem isSeparatedCover_iff_forall_isCoverNhds_setsOverlap :
    IsSeparatedCover X ↔ ∀ x y : X,
      (∀ U V : Set X, IsCoverNhds x U → IsCoverNhds y V → SetsOverlap U V) → x = y := by
  simp_rw [isSeparatedCover_iff, ← pointsEquiv_iff_forall_isCoverNhds_setsOverlap]

/-- Characterization of `IsSeparatedCover` via shared Cauchy-cover neighborhoods. -/
theorem isSeparatedCover_iff_forall_isCauchyCover_exists_isCoverNhds :
    IsSeparatedCover X ↔
      ∀ x y : X, (∀ C : Set (Set X), IsCauchyCover C →
        ∃ U ∈ C, IsCoverNhds x U ∧ IsCoverNhds y U) → x = y := by
  simp_rw [isSeparatedCover_iff, ← pointsEquiv_iff_forall_isCauchyCover_exists_isCoverNhds]

/-- A cover space `X` is separated iff its induced topological space `CoverTop X` is Hausdorff. -/
theorem isSeparatedCover_iff_t2Space_coverTop : IsSeparatedCover X ↔ T2Space (CoverTop X) := by
  rw [isSeparatedCover_iff_forall_isCoverNhds_setsOverlap, t2_iff_nhds]
  refine ⟨fun hsep x y hne ↦ hsep x y fun U V hUx hVy ↦ ?_, fun ht2 x y hover ↦ ?_⟩
  · have hmem : U ∩ V ∈ 𝓝 x ⊓ 𝓝 y :=
      inter_mem_inf (CoverTop.mem_nhds_iff.mpr hUx) (CoverTop.mem_nhds_iff.mpr hVy)
    exact (setsOverlap_def U V).symm ▸ hne.nonempty_of_mem hmem
  · refine ht2 (isProperFilter_iff_neBot.mp (isProperFilter_iff.mpr fun W hW ↦ ?_))
    obtain ⟨U, hUx, V, hVy, rfl⟩ := mem_inf_iff.mp hW
    obtain ⟨z, hzU, hzV⟩ := setsOverlap_iff.mp
      (hover U V (CoverTop.mem_nhds_iff.mp hUx) (CoverTop.mem_nhds_iff.mp hVy))
    exact ⟨z, hzU, hzV⟩

/-- The induced topological space `CoverTop X` of a separated cover space is Hausdorff. -/
instance [IsSeparatedCover X] : T2Space (CoverTop X) :=
  isSeparatedCover_iff_t2Space_coverTop.mp ‹_›

end SeparatedCover

/-- Every discrete cover space `CoverSpace.discrete X` is separated. -/
theorem isSeparatedCover_discrete (X : Type u) : @IsSeparatedCover X (CoverSpace.discrete X) := by
  refine @IsSeparatedCover.mk X (CoverSpace.discrete X) fun x y hxy ↦ ?_
  have hcov : @IsCauchyCover X (PrecoverSpace.discrete X)
      (Set.range fun z : X ↦ ({z} : Set X)) :=
    isSetCover_iff.mpr fun z ↦ ⟨{z}, mem_range_self z, mem_singleton z⟩
  obtain ⟨_, ⟨z, rfl⟩, hxz, hyz⟩ := hxy hcov
  exact (mem_singleton_iff.mp hxz).trans (mem_singleton_iff.mp hyz).symm

instance (X : Type u) : IsSeparatedCover (DiscreteCover X) := isSeparatedCover_discrete X

/-- The cover space induced by any metric space `X` is separated. -/
theorem isSeparatedCover_of_metricSpace (X : Type u) [MetricSpace X] :
    @IsSeparatedCover X (CoverSpace.ofPseudoMetric X) := by
  refine @IsSeparatedCover.mk X (CoverSpace.ofPseudoMetric X) fun x y hxy ↦ ?_
  refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  let C : Set (Set X) := Set.range fun z : X ↦ Metric.ball z (ε / 2)
  have hC : @IsCauchyCover X (CoverSpace.ofPseudoMetric X).toPrecoverSpace C :=
    PrecoverClosure.of_mem ⟨ε / 2, half_pos hε, Refines.refl C⟩
  obtain ⟨_, ⟨z, rfl⟩, hxz, hyz⟩ := hxy hC
  exact (calc
    dist x y ≤ dist x z + dist z y := dist_triangle x z y
    _ = dist x z + dist y z := by rw [dist_comm z y]
    _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.mp hxz) (Metric.mem_ball.mp hyz)
    _ = ε := add_halves ε).le

instance (X : Type u) [MetricSpace X] : IsSeparatedCover (MetricCover X) :=
  isSeparatedCover_of_metricSpace X

instance : IsSeparatedCover ℚ := isSeparatedCover_of_metricSpace ℚ

instance : IsSeparatedCover ℝ := isSeparatedCover_of_metricSpace ℝ

instance (n : ℕ) : IsSeparatedCover (EuclideanSpace ℝ (Fin n)) :=
  isSeparatedCover_of_metricSpace (EuclideanSpace ℝ (Fin n))

/-! ### Dense maps, `\label{prop:dense-unique}`, complete cover spaces, and
`\label{lem:filter-point-char}` -/

/-- A function `f : X → Y` into a precover space `Y` has cover-dense range if `Set.range f` is
cover-dense in `Y`. -/
def IsCoverDenseRange {X : Type u} {Y : Type v} [PrecoverSpace Y] (f : X → Y) : Prop :=
  IsCoverDense (Set.range f)

/-- Definitional equality for `IsCoverDenseRange`. -/
theorem isCoverDenseRange_def {X : Type u} {Y : Type v} [PrecoverSpace Y] (f : X → Y) :
    IsCoverDenseRange f = IsCoverDense (Set.range f) := rfl

/-- Unfolding equivalence for `IsCoverDenseRange`. -/
@[simp, grind =]
theorem isCoverDenseRange_iff {X : Type u} {Y : Type v} [PrecoverSpace Y] {f : X → Y} :
    IsCoverDenseRange f ↔ IsCoverDense (Set.range f) := Iff.rfl

/-- When `Y` is a cover space, `IsCoverDenseRange f` is equivalent to `DenseRange` into
`CoverTop Y`. -/
theorem isCoverDenseRange_iff_denseRange_coverTop {X : Type u} {Y : Type v} [CoverSpace Y]
    {f : X → Y} :
    IsCoverDenseRange f ↔ @DenseRange (CoverTop Y) _ X (CoverTop.of Y ∘ f) :=
  isCoverDense_iff_dense

/-- The identity function on any precover space has cover-dense range. -/
theorem isCoverDenseRange_id (X : Type u) [PrecoverSpace X] : IsCoverDenseRange (id : X → X) :=
  fun x _ hV ↦ setsOverlap_iff.mpr ⟨x, hV.mem, x, rfl⟩

/-- Composition of maps with cover-dense range when the outer map is a cover map into a cover
space. -/
theorem IsCoverDenseRange.comp {X : Type u} {Y : Type v} {Z : Type w}
    [PrecoverSpace Y] [CoverSpace Z] {g : Y → Z} {f : X → Y}
    (hg : IsCoverDenseRange g) (hg_map : IsCoverMap g) (hf : IsCoverDenseRange f) :
    IsCoverDenseRange (g ∘ f) := by
  intro z W hW
  obtain ⟨W', hW'z, hW'W⟩ := hW.exists_coverRatherBelow
  obtain ⟨_, hzW', y, rfl⟩ := setsOverlap_iff.mp (hg z W' hW'z)
  have hyW : IsCoverNhds y (g ⁻¹' W) :=
    hg_map.isCoverNhds_preimage (hW'W.mono_left (singleton_subset_iff.mpr hzW'))
  obtain ⟨_, hypre, x, rfl⟩ := setsOverlap_iff.mp (hf y (g ⁻¹' W) hyW)
  exact setsOverlap_iff.mpr ⟨g (f x), hypre, x, rfl⟩

/-- Two continuous maps from a topological space `X` into a Hausdorff space `Y` that agree on a
dense subset `S` of `X` are equal. -/
theorem eq_of_eqOn_dense {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {S : Set X} (hS : Dense S) {f g : X → Y}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x ∈ S, f x = g x) : f = g := by
  funext x
  refine eq_of_nhds_neBot (isProperFilter_iff_neBot.mp (isProperFilter_iff.mpr fun W hW ↦ ?_))
  obtain ⟨U, hU, V, hV, rfl⟩ := mem_inf_iff.mp hW
  have hpre : f ⁻¹' U ∩ g ⁻¹' V ∈ 𝓝 x := inter_mem (hf.continuousAt hU) (hg.continuousAt hV)
  obtain ⟨x', hx'S, hx'pre⟩ := hS.inter_nhds_nonempty hpre
  exact ⟨f x', hx'pre.1, hfg x' hx'S ▸ hx'pre.2⟩

/-- Two Cauchy maps from a cover space `X` into a separated cover space `Y` that agree on a
cover-dense subset `S` of `X` are equal. -/
theorem IsCauchyMap.eq_of_eqOn_isCoverDense {X : Type u} {Y : Type v}
    [CoverSpace X] [CoverSpace Y] [IsSeparatedCover Y]
    {S : Set X} (hS : IsCoverDense S) {f g : X → Y}
    (hf : IsCauchyMap f) (hg : IsCauchyMap g) (hfg : ∀ x ∈ S, f x = g x) : f = g :=
  @eq_of_eqOn_dense (CoverTop X) (CoverTop Y) _ _ inferInstance S
    (isCoverDense_iff_dense.mp hS) f g hf.continuous_coverTop hg.continuous_coverTop hfg

/-- Two Cauchy maps out of a cover space `Y` into a separated cover space `Z` that agree after
precomposition with a cover-dense map `e : X → Y` are equal. -/
theorem IsCauchyMap.eq_of_comp_isCoverDenseRange {X : Type u} {Y : Type v} {Z : Type w}
    [CoverSpace Y] [CoverSpace Z] [IsSeparatedCover Z]
    {e : X → Y} (he : IsCoverDenseRange e) {f g : Y → Z}
    (hf : IsCauchyMap f) (hg : IsCauchyMap g) (hfg : f ∘ e = g ∘ e) : f = g := by
  refine hf.eq_of_eqOn_isCoverDense he hg ?_
  rintro _ ⟨x, rfl⟩
  exact congrFun hfg x

/-- A cover space `X` is complete if it is separated and every Cauchy filter on `X` is equivalent
to `coverNhdsFilter x` for some point `x : X`. -/
class IsCompleteCover (X : Type u) [CoverSpace X] : Prop extends IsSeparatedCover X where
  /-- Every Cauchy filter on `X` is Cauchy-equivalent to `coverNhdsFilter x` for some `x : X`. -/
  exists_cauchyFilterEquiv_coverNhdsFilter :
    ∀ ⦃F : Filter X⦄, IsCauchyFilter F → ∃ x : X, CauchyFilterEquiv F (coverNhdsFilter x)

/-- Every discrete cover space `DiscreteCover X` is complete. -/
instance (X : Type u) : IsCompleteCover (DiscreteCover X) where
  exists_cauchyFilterEquiv_coverNhdsFilter {F} hF := by
    obtain ⟨x, rfl⟩ := DiscreteCover.isCauchyFilter_iff.mp hF
    refine ⟨x, cauchyFilterEquiv_of_sets_subset_right (isCauchyFilter_coverNhdsFilter x) ?_⟩
    exact fun _ hU ↦ mem_pure.mpr (DiscreteCover.isCoverNhds_iff.mp hU)

section CompleteCover

variable {X : Type u} [CoverSpace X]

/-- Unfolding characterization of `IsCompleteCover`. -/
theorem isCompleteCover_iff :
    IsCompleteCover X ↔
      IsSeparatedCover X ∧
        ∀ F : Filter X, IsCauchyFilter F → ∃ x : X, CauchyFilterEquiv F (coverNhdsFilter x) :=
  ⟨fun h ↦ ⟨h.toIsSeparatedCover, fun _ hF ↦ h.exists_cauchyFilterEquiv_coverNhdsFilter hF⟩,
    fun ⟨hsep, hex⟩ ↦ @IsCompleteCover.mk X _ hsep fun {_} hF ↦ hex _ hF⟩

/-- A cover space `X` is separated iff `RegularCauchyFilter.ofPoint` is injective. -/
theorem isSeparatedCover_iff_injective_ofPoint :
    IsSeparatedCover X ↔ Function.Injective (RegularCauchyFilter.ofPoint (X := X)) := by
  rw [isSeparatedCover_iff_coverNhdsFilter_injective]
  exact ⟨fun h _ _ hxy ↦ h (congrArg RegularCauchyFilter.toFilter hxy),
    fun h _ _ hxy ↦ h (RegularCauchyFilter.ext hxy)⟩

/-- A cover space `X` is complete iff `RegularCauchyFilter.ofPoint` is bijective. -/
theorem isCompleteCover_iff_bijective_ofPoint :
    IsCompleteCover X ↔ Function.Bijective (RegularCauchyFilter.ofPoint (X := X)) := by
  rw [isCompleteCover_iff, isSeparatedCover_iff_injective_ofPoint, Function.Bijective]
  refine and_congr_right fun _ ↦ ⟨fun hex R ↦ ?_, fun hsurj F hF ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hex R.toFilter R.isCauchyFilter
    exact ⟨x, RegularCauchyFilter.ext <|
      (isRegularCauchyFilter_coverNhdsFilter x).eq_of_cauchyFilterEquiv
        R.isRegularCauchyFilter hx.symm⟩
  · obtain ⟨x, hx⟩ := hsurj
      ⟨regularizeCauchyFilter F, isRegularCauchyFilter_regularizeCauchyFilter hF⟩
    have hreg : coverNhdsFilter x = regularizeCauchyFilter F :=
      congrArg RegularCauchyFilter.toFilter hx
    exact ⟨x, hreg ▸ (cauchyFilterEquiv_regularizeCauchyFilter hF).symm⟩

/-- For any filter `F` in a cover space `X`, `(coverNhdsFilter x).sets ⊆ F.sets` holds iff `F` and
`coverNhdsFilter x` are Cauchy-equivalent. -/
theorem coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv {F : Filter X} {x : X} :
    (coverNhdsFilter x).sets ⊆ F.sets ↔ CauchyFilterEquiv F (coverNhdsFilter x) :=
  ⟨cauchyFilterEquiv_of_sets_subset_right (isCauchyFilter_coverNhdsFilter x),
    fun h ↦ (isRegularCauchyFilter_coverNhdsFilter x).sets_subset_of_cauchyFilterEquiv h.symm⟩

variable [IsCompleteCover X]

/-- In a complete cover space `X`, every Cauchy filter `F` admits a unique point `x : X` with
`(coverNhdsFilter x).sets ⊆ F.sets`. -/
theorem existsUnique_coverNhdsFilter_sets_subset {F : Filter X} (hF : IsCauchyFilter F) :
    ∃! x : X, (coverNhdsFilter x).sets ⊆ F.sets := by
  obtain ⟨x, hx⟩ := IsCompleteCover.exists_cauchyFilterEquiv_coverNhdsFilter hF
  refine ⟨x, coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv.mpr hx, fun y hy ↦ ?_⟩
  have hy' := coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv.mp hy
  exact PointsEquiv.eq <| pointsEquiv_iff_cauchyFilterEquiv_coverNhdsFilter.mpr <|
    hy'.symm.trans hF.isProperFilter hx

/-- In a complete cover space `X`, every Cauchy filter `F` is Cauchy-equivalent to
`coverNhdsFilter x` for a unique point `x : X`. -/
theorem existsUnique_cauchyFilterEquiv_coverNhdsFilter {F : Filter X} (hF : IsCauchyFilter F) :
    ∃! x : X, CauchyFilterEquiv F (coverNhdsFilter x) := by
  simp_rw [← coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv]
  exact existsUnique_coverNhdsFilter_sets_subset hF

/-- The limit point $F^\vee$ of a Cauchy filter `F` in a complete cover space `X`, defined as the
unique point `x` with `(coverNhdsFilter x).sets ⊆ F.sets`. -/
noncomputable def cauchyFilterLim {F : Filter X} (hF : IsCauchyFilter F) : X :=
  (existsUnique_coverNhdsFilter_sets_subset hF).choose

/-- The neighborhood filter of `cauchyFilterLim hF` is contained (as a set of subsets) in `F`. -/
theorem coverNhdsFilter_cauchyFilterLim_sets_subset {F : Filter X} (hF : IsCauchyFilter F) :
    (coverNhdsFilter (cauchyFilterLim hF)).sets ⊆ F.sets :=
  (existsUnique_coverNhdsFilter_sets_subset hF).choose_spec.1

/-- Every Cauchy filter `F` in a complete cover space is Cauchy-equivalent to
`coverNhdsFilter (cauchyFilterLim hF)`. -/
theorem cauchyFilterEquiv_cauchyFilterLim {F : Filter X} (hF : IsCauchyFilter F) :
    CauchyFilterEquiv F (coverNhdsFilter (cauchyFilterLim hF)) :=
  coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv.mp
    (coverNhdsFilter_cauchyFilterLim_sets_subset hF)

/-- Uniqueness of `cauchyFilterLim` via neighborhood-filter inclusion. -/
theorem eq_cauchyFilterLim_of_sets_subset {F : Filter X} (hF : IsCauchyFilter F) {x : X}
    (hx : (coverNhdsFilter x).sets ⊆ F.sets) : x = cauchyFilterLim hF :=
  (existsUnique_coverNhdsFilter_sets_subset hF).choose_spec.2 x hx

/-- Uniqueness of `cauchyFilterLim` via `CauchyFilterEquiv`. -/
theorem eq_cauchyFilterLim_of_cauchyFilterEquiv {F : Filter X} (hF : IsCauchyFilter F) {x : X}
    (hx : CauchyFilterEquiv F (coverNhdsFilter x)) : x = cauchyFilterLim hF :=
  eq_cauchyFilterLim_of_sets_subset hF (coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv.mpr hx)

/-- The limit of a point neighborhood filter `coverNhdsFilter x` is `x` itself. -/
@[simp]
theorem cauchyFilterLim_coverNhdsFilter (x : X) :
    cauchyFilterLim (isCauchyFilter_coverNhdsFilter x) = x :=
  (eq_cauchyFilterLim_of_sets_subset (isCauchyFilter_coverNhdsFilter x) Subset.rfl).symm

/-- Equivalent Cauchy filters in a complete cover space determine the same limit point. -/
theorem cauchyFilterLim_congr {F G : Filter X} (hF : IsCauchyFilter F) (hG : IsCauchyFilter G)
    (hFG : CauchyFilterEquiv F G) : cauchyFilterLim hF = cauchyFilterLim hG :=
  eq_cauchyFilterLim_of_cauchyFilterEquiv hG <|
    hFG.symm.trans hF.isProperFilter (cauchyFilterEquiv_cauchyFilterLim hF)

/-- Characterization of `(coverNhdsFilter (cauchyFilterLim hF)).sets` via `CoverRatherBelow`. -/
theorem coverNhdsFilter_cauchyFilterLim_sets {F : Filter X} (hF : IsCauchyFilter F) :
    (coverNhdsFilter (cauchyFilterLim hF)).sets =
      {U : Set X | ∃ V ∈ F, CoverRatherBelow V U} := by
  ext U
  refine ⟨fun hU ↦ ?_, fun ⟨V, hVF, hVU⟩ ↦ ?_⟩
  · obtain ⟨V, hVnhds, hVU⟩ := hU.exists_coverRatherBelow
    exact ⟨V, coverNhdsFilter_cauchyFilterLim_sets_subset hF hVnhds, hVU⟩
  · exact (cauchyFilterEquiv_cauchyFilterLim hF).mem_of_coverRatherBelow hF.isProperFilter hVU hVF

/-- Characterization of cover neighborhoods of `cauchyFilterLim hF` in a complete cover space. -/
@[simp, grind =]
theorem isCoverNhds_cauchyFilterLim_iff {F : Filter X} (hF : IsCauchyFilter F) {U : Set X} :
    IsCoverNhds (cauchyFilterLim hF) U ↔ ∃ V ∈ F, CoverRatherBelow V U :=
  Set.ext_iff.mp (coverNhdsFilter_cauchyFilterLim_sets hF) U

/-- Filter-membership form of `coverNhdsFilter_cauchyFilterLim_sets`. -/
theorem mem_coverNhdsFilter_cauchyFilterLim_iff {F : Filter X} (hF : IsCauchyFilter F)
    {U : Set X} :
    U ∈ coverNhdsFilter (cauchyFilterLim hF) ↔ ∃ V ∈ F, CoverRatherBelow V U :=
  isCoverNhds_cauchyFilterLim_iff hF

/-- The neighborhood filter of `cauchyFilterLim hF` equals `regularizeCauchyFilter F`. -/
theorem coverNhdsFilter_cauchyFilterLim_eq_regularizeCauchyFilter
    {F : Filter X} (hF : IsCauchyFilter F) :
    coverNhdsFilter (cauchyFilterLim hF) = regularizeCauchyFilter F :=
  Filter.ext fun _ ↦
    (mem_coverNhdsFilter_cauchyFilterLim_iff hF).trans
      (mem_regularizeCauchyFilter_iff_exists_coverRatherBelow hF).symm

end CompleteCover

/-! ### Dense embeddings, `\label{lem:filter-lift}`, `\label{lem:complete-part}`, and
`\label{thm:dense-lift}` -/

/-- A function `f : X → Y` between precover spaces is a dense cover embedding if it is a cover
embedding and its range is cover-dense in `Y`. -/
def IsDenseCoverEmbedding {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    (f : X → Y) : Prop :=
  IsCoverEmbedding f ∧ IsCoverDense (Set.range f)

section DenseEmbeddingPrecover

variable {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]

/-- Definitional equality for `IsDenseCoverEmbedding`. -/
theorem isDenseCoverEmbedding_def (f : X → Y) :
    IsDenseCoverEmbedding f = (IsCoverEmbedding f ∧ IsCoverDense (Set.range f)) := rfl

/-- Unfolding equivalence for `IsDenseCoverEmbedding`. -/
theorem isDenseCoverEmbedding_iff {f : X → Y} :
    IsDenseCoverEmbedding f ↔ IsCoverEmbedding f ∧ IsCoverDense (Set.range f) := Iff.rfl

/-- Every dense cover embedding is a cover embedding. -/
theorem IsDenseCoverEmbedding.isCoverEmbedding {f : X → Y} (hf : IsDenseCoverEmbedding f) :
    IsCoverEmbedding f := hf.1

/-- Every dense cover embedding is a cover map. -/
theorem IsDenseCoverEmbedding.isCoverMap {f : X → Y} (hf : IsDenseCoverEmbedding f) :
    IsCoverMap f := hf.1.isCoverMap

/-- Every dense cover embedding is a Cauchy map. -/
theorem IsDenseCoverEmbedding.isCauchyMap {f : X → Y} (hf : IsDenseCoverEmbedding f) :
    IsCauchyMap f := hf.1.isCauchyMap

/-- The range of a dense cover embedding is cover-dense. -/
theorem IsDenseCoverEmbedding.isCoverDense_range {f : X → Y} (hf : IsDenseCoverEmbedding f) :
    IsCoverDense (Set.range f) := hf.2

/-- Every dense cover embedding has cover-dense range. -/
theorem IsDenseCoverEmbedding.isCoverDenseRange {f : X → Y} (hf : IsDenseCoverEmbedding f) :
    IsCoverDenseRange f := hf.2

/-- Dense cover embeddings compose when the final codomain is a cover space. -/
theorem IsDenseCoverEmbedding.comp {Z : Type w} [CoverSpace Z] {g : Y → Z} {f : X → Y}
    (hg : IsDenseCoverEmbedding g) (hf : IsDenseCoverEmbedding f) :
    IsDenseCoverEmbedding (g ∘ f) :=
  ⟨hg.isCoverEmbedding.comp hf.isCoverEmbedding,
    hg.isCoverDenseRange.comp hg.isCoverMap hf.isCoverDenseRange⟩

end DenseEmbeddingPrecover

/-- The identity map on any precover space `X` is a dense cover embedding. -/
@[simp]
theorem isDenseCoverEmbedding_id (X : Type u) [PrecoverSpace X] :
    IsDenseCoverEmbedding (id : X → X) :=
  ⟨isCoverEmbedding_id X, isCoverDenseRange_id X⟩

/-- The lifted filter on `X` associated to `f : X → Y` and `F : Filter Y`, with members
`{U : Set X | ∃ V V' : Set Y, f ⁻¹' V ⊆ U ∧ CoverRatherBelow V' V ∧ V' ∈ F}`. -/
def liftCauchyFilter {X : Type u} {Y : Type v} [PrecoverSpace Y]
    (f : X → Y) (F : Filter Y) : Filter X where
  sets := {U : Set X | ∃ V V' : Set Y, f ⁻¹' V ⊆ U ∧ CoverRatherBelow V' V ∧ V' ∈ F}
  univ_sets := ⟨Set.univ, Set.univ, subset_univ _, CoverRatherBelow.univ_right _, univ_mem⟩
  sets_of_superset := by
    rintro U U' ⟨V, V', hVU, hV'V, hV'F⟩ hUU'
    exact ⟨V, V', hVU.trans hUU', hV'V, hV'F⟩
  inter_sets := by
    rintro U₁ U₂ ⟨V₁, V₁', hV₁, hrb₁, hF₁⟩ ⟨V₂, V₂', hV₂, hrb₂, hF₂⟩
    exact ⟨V₁ ∩ V₂, V₁' ∩ V₂', inter_subset_inter hV₁ hV₂, hrb₁.inter hrb₂, inter_mem hF₁ hF₂⟩

/-- Carrier sets of `liftCauchyFilter f F`. -/
theorem liftCauchyFilter_sets {X : Type u} {Y : Type v} [PrecoverSpace Y]
    (f : X → Y) (F : Filter Y) :
    (liftCauchyFilter f F).sets =
      {U : Set X | ∃ V V' : Set Y, f ⁻¹' V ⊆ U ∧ CoverRatherBelow V' V ∧ V' ∈ F} := rfl

/-- Membership characterization for `liftCauchyFilter f F`. -/
@[simp, grind =]
theorem mem_liftCauchyFilter_iff {X : Type u} {Y : Type v} [PrecoverSpace Y]
    {f : X → Y} {F : Filter Y} {U : Set X} :
    U ∈ liftCauchyFilter f F ↔
      ∃ V V' : Set Y, f ⁻¹' V ⊆ U ∧ CoverRatherBelow V' V ∧ V' ∈ F := Iff.rfl

/-- Lifting a proper filter along a map with cover-dense range yields a proper filter. -/
theorem isProperFilter_liftCauchyFilter {X : Type u} {Y : Type v} [PrecoverSpace Y]
    {f : X → Y} (hf : IsCoverDenseRange f) {F : Filter Y} (hF : IsProperFilter F) :
    IsProperFilter (liftCauchyFilter f F) := by
  rintro U ⟨V, V', hVU, hV'V, hV'F⟩
  obtain ⟨y, hyV'⟩ := hF hV'F
  have hyV : IsCoverNhds y V := hV'V.mono_left (singleton_subset_iff.mpr hyV')
  obtain ⟨_, hy, x, rfl⟩ := setsOverlap_iff.mp (hf y V hyV)
  exact ⟨x, hVU hy⟩

/-- Lifting any Cauchy filter `F` on `Y` along a dense cover embedding `f : X → Y` into a cover
space `Y` yields a Cauchy filter on `X`. -/
theorem isCauchyFilter_liftCauchyFilter {X : Type u} {Y : Type v}
    [PrecoverSpace X] [CoverSpace Y] {f : X → Y} (hf : IsDenseCoverEmbedding f)
    {F : Filter Y} (hF : IsCauchyFilter F) :
    IsCauchyFilter (liftCauchyFilter f F) := by
  refine ⟨isProperFilter_liftCauchyFilter hf.isCoverDenseRange hF.isProperFilter, fun C hC ↦ ?_⟩
  obtain ⟨V', ⟨V, ⟨U, hUC, hVU⟩, hV'V⟩, hV'F⟩ :=
    hF.exists_mem_of_isCauchyCover (hf.isCoverEmbedding.isCauchyCover_induced hC).ratherBelow
  exact ⟨U, hUC, V, V', hVU, hV'V, hV'F⟩

/-- Pushing `liftCauchyFilter f F` forward along `f` gives a filter Cauchy-equivalent to `F`. -/
theorem cauchyFilterEquiv_map_liftCauchyFilter {X : Type u} {Y : Type v}
    [CoverSpace Y] (f : X → Y) {F : Filter Y} (hF : IsCauchyFilter F) :
    CauchyFilterEquiv (Filter.map f (liftCauchyFilter f F)) F := by
  intro C hC
  obtain ⟨V', ⟨V, hVC, hV'V⟩, hV'F⟩ := hF.exists_mem_of_isCauchyCover hC.ratherBelow
  exact ⟨V, hVC, mem_map.mpr ⟨V, V', Subset.rfl, hV'V, hV'F⟩, mem_of_superset hV'F hV'V.subset⟩

section DenseLift

variable {X : Type u} {Y : Type v} {Z : Type w} [CoverSpace X] [CoverSpace Y]

/-- Given a dense cover embedding `f : X → Y` into a separated cover space `Y`, `Y` is complete
iff every regular Cauchy filter on `X` pushes forward along `f` to a filter Cauchy-equivalent to
`coverNhdsFilter y` for some `y : Y`. -/
theorem isCompleteCover_iff_of_isDenseCoverEmbedding [IsSeparatedCover Y]
    {f : X → Y} (hf : IsDenseCoverEmbedding f) :
    IsCompleteCover Y ↔
      ∀ F : Filter X, IsRegularCauchyFilter F →
        ∃ y : Y, CauchyFilterEquiv (Filter.map f F) (coverNhdsFilter y) := by
  rw [isCompleteCover_iff]
  refine ⟨fun ⟨_, hex⟩ F hF ↦ hex _ (hf.isCauchyMap hF.isCauchyFilter), fun h ↦ ⟨‹_›, ?_⟩⟩
  intro F hF
  let G : Filter X := liftCauchyFilter f F
  have hG : IsCauchyFilter G := isCauchyFilter_liftCauchyFilter hf hF
  have hGF : CauchyFilterEquiv (Filter.map f G) F := cauchyFilterEquiv_map_liftCauchyFilter f hF
  obtain ⟨y, hy⟩ := h (regularizeCauchyFilter G) (isRegularCauchyFilter_regularizeCauchyFilter hG)
  have hmap : CauchyFilterEquiv (Filter.map f (regularizeCauchyFilter G)) (Filter.map f G) :=
    hf.isCauchyMap.cauchyFilterEquiv (isCauchyFilter_regularizeCauchyFilter hG)
      (cauchyFilterEquiv_regularizeCauchyFilter hG)
  exact ⟨y, hGF.symm.trans (hG.isProperFilter.map f)
    (hmap.symm.trans ((isProperFilter_regularizeCauchyFilter hG).map f) hy)⟩

variable [CoverSpace Z] [IsCompleteCover Z]

/-- Canonical extension $\widetilde{g} : Y \to Z$ of a Cauchy map `g : X → Z` into a complete
cover space `Z` along a dense cover embedding `f : X → Y`. -/
noncomputable def denseLift {f : X → Y} (hf : IsDenseCoverEmbedding f) {g : X → Z}
    (hg : IsCauchyMap g) (y : Y) : Z :=
  cauchyFilterLim (hg (isCauchyFilter_liftCauchyFilter hf (isCauchyFilter_coverNhdsFilter y)))

/-- Pointwise formula for `denseLift`. -/
theorem denseLift_apply {f : X → Y} (hf : IsDenseCoverEmbedding f) {g : X → Z}
    (hg : IsCauchyMap g) (y : Y) :
    denseLift hf hg y =
      cauchyFilterLim
        (hg (isCauchyFilter_liftCauchyFilter hf (isCauchyFilter_coverNhdsFilter y))) := rfl

/-- If `f ⁻¹' V ⊆ g ⁻¹' U'`, `CoverRatherBelow V' V`, `CoverRatherBelow U' U`, and `y ∈ V'`, then
`denseLift hf hg y ∈ U`. -/
theorem denseLift_apply_of_mem {f : X → Y} (hf : IsDenseCoverEmbedding f)
    {g : X → Z} (hg : IsCauchyMap g) {V V' : Set Y} {U' U : Set Z}
    (hfg : f ⁻¹' V ⊆ g ⁻¹' U') (hV'V : CoverRatherBelow V' V) (hU'U : CoverRatherBelow U' U)
    {y : Y} (hy : y ∈ V') : denseLift hf hg y ∈ U := by
  have hyV : IsCoverNhds y V := hV'V.mono_left (singleton_subset_iff.mpr hy)
  obtain ⟨V'', hyV'', hV''V⟩ := hyV.exists_coverRatherBelow
  have hnhds : IsCoverNhds (denseLift hf hg y) U :=
    (isCoverNhds_cauchyFilterLim_iff _).mpr ⟨U', mem_map.mpr ⟨V, V'', hfg, hV''V, hyV''⟩, hU'U⟩
  exact hnhds.mem

/-- The extension `denseLift hf hg : Y → Z` is a Cauchy map. -/
theorem isCauchyMap_denseLift {f : X → Y} (hf : IsDenseCoverEmbedding f)
    {g : X → Z} (hg : IsCauchyMap g) : IsCauchyMap (denseLift hf hg) := by
  intro F hF
  refine ⟨hF.isProperFilter.map _, fun C hC ↦ ?_⟩
  obtain ⟨U', ⟨U, hUC, hU'U⟩, hU'map⟩ :=
    (hg (isCauchyFilter_liftCauchyFilter hf hF)).exists_mem_of_isCauchyCover hC.ratherBelow
  obtain ⟨V, V', hfg, hV'V, hV'F⟩ := mem_liftCauchyFilter_iff.mp (mem_map.mp hU'map)
  exact ⟨U, hUC, mem_map.mpr (mem_of_superset hV'F fun y hy ↦
    denseLift_apply_of_mem hf hg hfg hV'V hU'U hy)⟩

/-- Pointwise agreement of `denseLift hf hg` with `g` on the image of `f`. -/
@[simp]
theorem denseLift_comp_apply {f : X → Y} (hf : IsDenseCoverEmbedding f)
    {g : X → Z} (hg : IsCauchyMap g) (x : X) : denseLift hf hg (f x) = g x := by
  refine isSeparatedCover_iff_forall_isCoverNhds_mem.mp inferInstance _ _ fun W hW ↦ ?_
  obtain ⟨W', hW'map, hW'W⟩ := (isCoverNhds_cauchyFilterLim_iff _).mp hW
  obtain ⟨V, V', hfg, hV'V, hfxV'⟩ := mem_liftCauchyFilter_iff.mp (mem_map.mp hW'map)
  exact hW'W.subset (hfg (hV'V.subset hfxV'.mem))

/-- `denseLift hf hg` extends `g` along `f`. -/
theorem denseLift_comp {f : X → Y} (hf : IsDenseCoverEmbedding f)
    {g : X → Z} (hg : IsCauchyMap g) : denseLift hf hg ∘ f = g :=
  funext (denseLift_comp_apply hf hg)

/-- Combined Cauchy-map and extension specification for `denseLift`. -/
theorem denseLift_spec {f : X → Y} (hf : IsDenseCoverEmbedding f)
    {g : X → Z} (hg : IsCauchyMap g) :
    IsCauchyMap (denseLift hf hg) ∧ denseLift hf hg ∘ f = g :=
  ⟨isCauchyMap_denseLift hf hg, denseLift_comp hf hg⟩

/-- Uniqueness of Cauchy-map extensions along a dense cover embedding into a complete cover
space. -/
theorem denseLift_unique {f : X → Y} (hf : IsDenseCoverEmbedding f)
    {g : X → Z} (hg : IsCauchyMap g) {g' : Y → Z} (hg' : IsCauchyMap g') (hg'f : g' ∘ f = g) :
    g' = denseLift hf hg :=
  hg'.eq_of_comp_isCoverDenseRange hf.isCoverDenseRange (isCauchyMap_denseLift hf hg)
    (hg'f.trans (denseLift_comp hf hg).symm)

/-- Every Cauchy map `g : X → Z` into a complete cover space `Z` extends uniquely along any dense
cover embedding `f : X → Y` between cover spaces to a Cauchy map `Y → Z`. -/
theorem existsUnique_cauchyMap_comp_eq {f : X → Y} (hf : IsDenseCoverEmbedding f)
    {g : X → Z} (hg : IsCauchyMap g) :
    ∃! g' : Y → Z, IsCauchyMap g' ∧ g' ∘ f = g :=
  ⟨denseLift hf hg, denseLift_spec hf hg, fun _ ⟨hg', hg'f⟩ ↦ denseLift_unique hf hg hg' hg'f⟩

/-- If `g : X → Z` is a cover map into a complete cover space `Z`, then its extension
`denseLift hf hg.isCauchyMap : Y → Z` is also a cover map. -/
theorem IsCoverMap.denseLift {f : X → Y} (hf : IsDenseCoverEmbedding f)
    {g : X → Z} (hg : IsCoverMap g) :
    IsCoverMap (Papers.arxiv_2412_20835.denseLift hf hg.isCauchyMap) := by
  intro D hD
  have hCX := hg hD.ratherBelow
  have hCY := hf.isCoverEmbedding.isCauchyCover_induced hCX
  refine hCY.ratherBelow.ratherBelow.of_refines ?_
  rintro V'' ⟨V', ⟨V, ⟨_, ⟨W', ⟨W, hWD, hW'W⟩, rfl⟩, hfg⟩, hV'V⟩, hV''V'⟩
  refine ⟨Papers.arxiv_2412_20835.denseLift hf hg.isCauchyMap ⁻¹' W,
    mem_image_of_mem _ hWD, fun y hy ↦ ?_⟩
  exact denseLift_apply_of_mem hf hg.isCauchyMap hfg hV'V hW'W (hV''V'.subset hy)

/-- Every cover map `g : X → Z` into a complete cover space `Z` extends uniquely along any dense
cover embedding `f : X → Y` between cover spaces to a cover map `Y → Z`. -/
theorem existsUnique_coverMap_comp_eq {f : X → Y} (hf : IsDenseCoverEmbedding f)
    {g : X → Z} (hg : IsCoverMap g) :
    ∃! g' : Y → Z, IsCoverMap g' ∧ g' ∘ f = g :=
  ⟨denseLift hf hg.isCauchyMap, ⟨hg.denseLift hf, denseLift_comp hf hg.isCauchyMap⟩,
    fun _ ⟨hg', hg'f⟩ ↦ denseLift_unique hf hg.isCauchyMap hg'.isCauchyMap hg'f⟩

/-- Bundled `CoverMap` extension along a dense cover embedding into a complete cover space. -/
noncomputable def denseLiftCoverMap {f : X → Y} (hf : IsDenseCoverEmbedding f)
    (g : CoverMap X Z) : CoverMap Y Z :=
  ⟨denseLift hf g.isCauchyMap, g.isCoverMap.denseLift hf⟩

/-- Pointwise agreement of `denseLiftCoverMap hf g` with `g` on `f x`. -/
@[simp]
theorem denseLiftCoverMap_apply_comp {f : X → Y} (hf : IsDenseCoverEmbedding f)
    (g : CoverMap X Z) (x : X) : denseLiftCoverMap hf g (f x) = g x :=
  denseLift_comp_apply hf g.isCauchyMap x

end DenseLift

/-! ### Completion $C(X)$ (`\label{thm:completion}`), reflectiveness
(`\label{cor:complete-reflective}`), products, and `\label{prop:embedding-injective}` -/

/-- The completion $C(X)$ of a cover space `X`, whose points are the regular Cauchy filters on
`X`. -/
def CoverCompletion (X : Type u) [CoverSpace X] : Type u := RegularCauchyFilter X

/-- Canonical equivalence between `RegularCauchyFilter X` and `CoverCompletion X`. -/
def CoverCompletion.ofRegularCauchyFilter (X : Type u) [CoverSpace X] :
    RegularCauchyFilter X ≃ CoverCompletion X := Equiv.refl _

/-- Underlying filter of a point in `CoverCompletion X`. -/
def CoverCompletion.toFilter {X : Type u} [CoverSpace X] (F : CoverCompletion X) : Filter X :=
  RegularCauchyFilter.toFilter F

instance (X : Type u) [CoverSpace X] : SetLike (CoverCompletion X) (Set X) where
  coe F := F.toFilter.sets
  coe_injective _ _ h := RegularCauchyFilter.ext (Filter.sets_injective h)

section CoverCompletionSpace

variable {X : Type u} [CoverSpace X]

/-- Extensionality for points of `CoverCompletion X` via filter membership. -/
@[ext]
theorem CoverCompletion.ext {F G : CoverCompletion X} (h : ∀ U : Set X, U ∈ F ↔ U ∈ G) : F = G :=
  SetLike.ext h

/-- Membership in `F.toFilter` coincides with `SetLike` membership in `F : CoverCompletion X`. -/
@[simp]
theorem CoverCompletion.mem_toFilter_iff {F : CoverCompletion X} {U : Set X} :
    U ∈ F.toFilter ↔ U ∈ F := Iff.rfl

/-- Every element of `CoverCompletion X` is a regular Cauchy filter on `X`. -/
theorem CoverCompletion.isRegularCauchyFilter (F : CoverCompletion X) :
    IsRegularCauchyFilter F.toFilter := RegularCauchyFilter.isRegularCauchyFilter F

/-- Every element of `CoverCompletion X` is a Cauchy filter on `X`. -/
theorem CoverCompletion.isCauchyFilter (F : CoverCompletion X) : IsCauchyFilter F.toFilter :=
  RegularCauchyFilter.isCauchyFilter F

/-- Every element of `CoverCompletion X` is a proper filter on `X`. -/
theorem CoverCompletion.isProperFilter (F : CoverCompletion X) : IsProperFilter F.toFilter :=
  RegularCauchyFilter.isProperFilter F

/-- For `U : Set X`, `coverCompletionBasicOpen U` ($\widetilde{U}$) is `{F | U ∈ F}`. -/
def coverCompletionBasicOpen (U : Set X) : Set (CoverCompletion X) :=
  {F : CoverCompletion X | U ∈ F}

/-- Definitional equality for `coverCompletionBasicOpen`. -/
theorem coverCompletionBasicOpen_def (U : Set X) :
    coverCompletionBasicOpen U = {F : CoverCompletion X | U ∈ F} := rfl

/-- Membership characterization for `coverCompletionBasicOpen U`. -/
@[simp, grind =]
theorem mem_coverCompletionBasicOpen_iff {F : CoverCompletion X} {U : Set X} :
    F ∈ coverCompletionBasicOpen U ↔ U ∈ F := Iff.rfl

/-- `coverCompletionBasicOpen Set.univ` is the whole completion `Set.univ`. -/
@[simp]
theorem coverCompletionBasicOpen_univ : coverCompletionBasicOpen (Set.univ : Set X) = Set.univ :=
  Set.ext fun F ↦ iff_of_true F.toFilter.univ_sets trivial

/-- `coverCompletionBasicOpen` is monotone under subset inclusion. -/
theorem coverCompletionBasicOpen_mono {U V : Set X} (hUV : U ⊆ V) :
    coverCompletionBasicOpen U ⊆ coverCompletionBasicOpen V :=
  fun F hF ↦ F.toFilter.sets_of_superset hF hUV

/-- `coverCompletionBasicOpen` preserves binary intersections. -/
@[simp]
theorem coverCompletionBasicOpen_inter (U V : Set X) :
    coverCompletionBasicOpen (U ∩ V) =
      coverCompletionBasicOpen U ∩ coverCompletionBasicOpen V :=
  Set.ext fun F ↦ ⟨fun h ↦ ⟨coverCompletionBasicOpen_mono inter_subset_left h,
      coverCompletionBasicOpen_mono inter_subset_right h⟩,
    fun ⟨hU, hV⟩ ↦ F.toFilter.inter_sets hU hV⟩

/-- Overlap of `coverCompletionBasicOpen W` and `coverCompletionBasicOpen V` implies overlap of
`W` and `V`. -/
theorem setsOverlap_of_coverCompletionBasicOpen {W V : Set X}
    (h : SetsOverlap (coverCompletionBasicOpen W) (coverCompletionBasicOpen V)) :
    SetsOverlap W V := by
  obtain ⟨F, hFW, hFV⟩ := setsOverlap_iff.mp h
  exact (setsOverlap_def W V).symm ▸ F.isProperFilter (F.toFilter.inter_sets hFW hFV)

end CoverCompletionSpace

/-- Canonical `PrecoverSpace` structure on `CoverCompletion X`: `C` is a Cauchy cover iff refined
by `coverCompletionBasicOpen '' C'` for some Cauchy cover `C'` of `X`. -/
instance (X : Type u) [CoverSpace X] : PrecoverSpace (CoverCompletion X) where
  cauchyCovers :=
    {C | ∃ C' : Set (Set X), IsCauchyCover C' ∧ Refines (coverCompletionBasicOpen '' C') C}
  isSetCover_of_mem := by
    rintro C ⟨C', hC', href⟩
    refine isSetCover_iff.mpr fun F ↦ ?_
    obtain ⟨U', hU'C', hU'F⟩ := F.isCauchyFilter.exists_mem_of_isCauchyCover hC'
    obtain ⟨V, hVC, hsub⟩ := href (mem_image_of_mem _ hU'C')
    exact ⟨V, hVC, hsub hU'F⟩
  univ_singleton_mem := ⟨{Set.univ}, isCauchyCover_singleton_univ X, refines_singleton_univ _⟩
  mem_of_refines := by rintro C D ⟨C', hC', href⟩ hCD; exact ⟨C', hC', href.trans hCD⟩
  inter_mem := by
    rintro C D ⟨C', hC', hrefC⟩ hD
    let D' : Set X → Set (Set X) := fun U' ↦
      {V' : Set X | ∃ U ∈ C, ∃ V ∈ D U,
        coverCompletionBasicOpen U' ⊆ U ∧ coverCompletionBasicOpen V' ⊆ V}
    have hD' : ∀ U' ∈ C', IsCauchyCover (D' U') := by
      intro U' hU'C'
      obtain ⟨U₀, hU₀C, hU'U₀⟩ := hrefC (mem_image_of_mem _ hU'C')
      obtain ⟨D₀, hD₀, hrefD₀⟩ := hD U₀ hU₀C
      refine hD₀.mono fun V' hV'D₀ ↦ ?_
      obtain ⟨V₀, hV₀D, hV'V₀⟩ := hrefD₀ (mem_image_of_mem _ hV'D₀)
      exact ⟨U₀, hU₀C, V₀, hV₀D, hU'U₀, hV'V₀⟩
    refine ⟨_, hC'.inter_dep hD', ?_⟩
    rintro _ ⟨W', ⟨U', _, V', ⟨U, hUC, V, hVD, hU', hV'⟩, rfl⟩, rfl⟩
    exact ⟨U ∩ V, ⟨U, hUC, V, hVD, rfl⟩,
      (coverCompletionBasicOpen_inter U' V').symm ▸ inter_subset_inter hU' hV'⟩

section CoverCompletionAPI

variable {X : Type u} [CoverSpace X]

/-- Unfolding characterization of `IsCauchyCover` on `CoverCompletion X`. -/
theorem isCauchyCover_coverCompletion_iff {C : Set (Set (CoverCompletion X))} :
    IsCauchyCover C ↔
      ∃ C' : Set (Set X), IsCauchyCover C' ∧ Refines (coverCompletionBasicOpen '' C') C :=
  Iff.rfl

/-- For every Cauchy cover `C'` of `X`, `coverCompletionBasicOpen '' C'` is Cauchy on
`CoverCompletion X`. -/
theorem IsCauchyCover.image_coverCompletionBasicOpen {C' : Set (Set X)} (hC' : IsCauchyCover C') :
    IsCauchyCover (coverCompletionBasicOpen '' C') :=
  ⟨C', hC', Refines.refl _⟩

/-- `coverCompletionBasicOpen` preserves `CoverRatherBelow` from `X` to `CoverCompletion X`. -/
theorem CoverRatherBelow.coverCompletionBasicOpen {V U : Set X} (hVU : CoverRatherBelow V U) :
    CoverRatherBelow (Papers.arxiv_2412_20835.coverCompletionBasicOpen V)
      (Papers.arxiv_2412_20835.coverCompletionBasicOpen U) := by
  rw [coverRatherBelow_iff]
  refine ⟨{W : Set X | SetsOverlap W V → W ⊆ U}, coverRatherBelow_iff.mp hVU, ?_⟩
  rintro _ ⟨W, hW, rfl⟩
  exact ⟨Papers.arxiv_2412_20835.coverCompletionBasicOpen W, fun hover ↦
    coverCompletionBasicOpen_mono (hW (setsOverlap_of_coverCompletionBasicOpen hover)),
    Subset.rfl⟩

end CoverCompletionAPI

/-- Canonical `CoverSpace` structure on `CoverCompletion X`. -/
instance (X : Type u) [CoverSpace X] : CoverSpace (CoverCompletion X) where
  ratherBelow_mem := by
    rintro C ⟨C', hC', hrefC⟩
    refine ⟨_, hC'.ratherBelow, ?_⟩
    rintro _ ⟨V', ⟨U', hU'C', hV'U'⟩, rfl⟩
    obtain ⟨U, hUC, hsub⟩ := hrefC (mem_image_of_mem _ hU'C')
    exact ⟨coverCompletionBasicOpen V',
      ⟨U, hUC, hV'U'.coverCompletionBasicOpen.mono_right hsub⟩, Subset.rfl⟩

/-- The canonical unit map $\eta_X : X \to C(X)$ sending `x` to
`RegularCauchyFilter.ofPoint x`. -/
def completionUnit {X : Type u} [CoverSpace X] (x : X) : CoverCompletion X :=
  RegularCauchyFilter.ofPoint x

section CompletionUnit

variable {X : Type u} [CoverSpace X]

/-- Definitional equality for `completionUnit`. -/
theorem completionUnit_def :
    (completionUnit : X → CoverCompletion X) = RegularCauchyFilter.ofPoint := rfl

/-- Underlying filter of `completionUnit x`. -/
@[simp]
theorem toFilter_completionUnit (x : X) : (completionUnit x).toFilter = coverNhdsFilter x := rfl

/-- Membership characterization for `completionUnit x`. -/
@[simp, grind =]
theorem mem_completionUnit_iff {x : X} {U : Set X} :
    U ∈ completionUnit x ↔ IsCoverNhds x U := Iff.rfl

/-- Preimage of `coverCompletionBasicOpen U` under `completionUnit` equals `coverInterior U`. -/
@[simp]
theorem preimage_completionUnit_coverCompletionBasicOpen (U : Set X) :
    completionUnit ⁻¹' coverCompletionBasicOpen U = coverInterior U :=
  Set.ext fun _ ↦ mem_coverInterior_iff.symm

/-- `completionUnit : X → CoverCompletion X` is a cover map. -/
theorem isCoverMap_completionUnit : IsCoverMap (completionUnit : X → CoverCompletion X) := by
  rintro D ⟨C', hC', href⟩
  refine hC'.ratherBelow.of_refines ?_
  rintro V' ⟨U', hU'C', hV'U'⟩
  obtain ⟨W, hWD, hUW⟩ := href (mem_image_of_mem _ hU'C')
  exact ⟨completionUnit ⁻¹' W, mem_image_of_mem _ hWD,
    fun _ hx ↦ hUW (hV'U'.mono_left (singleton_subset_iff.mpr hx))⟩

/-- `completionUnit : X → CoverCompletion X` is a cover embedding. -/
theorem isCoverEmbedding_completionUnit :
    IsCoverEmbedding (completionUnit : X → CoverCompletion X) := by
  refine ⟨isCoverMap_completionUnit, fun C hC ↦ ⟨C, hC, ?_⟩⟩
  rintro _ ⟨U, hUC, rfl⟩
  exact ⟨coverCompletionBasicOpen U, ⟨U, hUC, fun _ hx ↦ hx.mem⟩, Subset.rfl⟩

/-- For every `F : CoverCompletion X` and cover neighborhood `V` of `F`, `completionUnit ⁻¹' V`
belongs to `F`. -/
theorem preimage_completionUnit_mem_of_isCoverNhds {F : CoverCompletion X}
    {V : Set (CoverCompletion X)} (hV : IsCoverNhds F V) : completionUnit ⁻¹' V ∈ F := by
  obtain ⟨C', hC', href⟩ := isCauchyCover_coverCompletion_iff.mp (isCoverNhds_iff.mp hV)
  obtain ⟨V', ⟨U', hU'C', hV'U'⟩, hV'F⟩ :=
    F.isCauchyFilter.exists_mem_of_isCauchyCover hC'.ratherBelow
  have hFU' : F ∈ coverCompletionBasicOpen U' := F.toFilter.sets_of_superset hV'F hV'U'.subset
  obtain ⟨W, hWFV, hU'W⟩ := href (mem_image_of_mem _ hU'C')
  have hU'V : coverCompletionBasicOpen U' ⊆ V := Subset.trans hU'W (hWFV (hU'W hFU'))
  exact F.toFilter.sets_of_superset hV'F fun _ hx ↦
    hU'V (hV'U'.mono_left (singleton_subset_iff.mpr hx))

/-- `completionUnit : X → CoverCompletion X` has cover-dense range. -/
theorem isCoverDenseRange_completionUnit :
    IsCoverDenseRange (completionUnit : X → CoverCompletion X) := by
  intro F V hV
  obtain ⟨x, hx⟩ := F.isProperFilter (preimage_completionUnit_mem_of_isCoverNhds hV)
  exact setsOverlap_iff.mpr ⟨completionUnit x, hx, x, rfl⟩

/-- `completionUnit : X → CoverCompletion X` is a dense cover embedding. -/
theorem isDenseCoverEmbedding_completionUnit :
    IsDenseCoverEmbedding (completionUnit : X → CoverCompletion X) :=
  ⟨isCoverEmbedding_completionUnit, isCoverDenseRange_completionUnit⟩

end CompletionUnit

instance (X : Type u) [CoverSpace X] : IsSeparatedCover (CoverCompletion X) where
  eq_of_pointsEquiv {F G} hFG := by
    have hequiv : CauchyFilterEquiv F.toFilter G.toFilter := fun C' hC' ↦
      let ⟨_, ⟨U', hU'C', rfl⟩, hFU', hGU'⟩ := hFG hC'.image_coverCompletionBasicOpen
      ⟨U', hU'C', hFU', hGU'⟩
    exact RegularCauchyFilter.ext <|
      F.isRegularCauchyFilter.eq_of_cauchyFilterEquiv G.isRegularCauchyFilter hequiv

instance (X : Type u) [CoverSpace X] : IsCompleteCover (CoverCompletion X) := by
  refine (isCompleteCover_iff_of_isDenseCoverEmbedding isDenseCoverEmbedding_completionUnit).mpr
    fun F hF ↦ ?_
  let y : CoverCompletion X := CoverCompletion.ofRegularCauchyFilter X ⟨F, hF⟩
  exact ⟨y, cauchyFilterEquiv_of_sets_subset_right (isCauchyFilter_coverNhdsFilter y)
    fun _ hV ↦ mem_map.mpr (preimage_completionUnit_mem_of_isCoverNhds hV)⟩

/-- Bundled isomorphism of precover spaces: a bijection whose forward and inverse maps are both
cover maps. -/
structure CoverEquiv (X : Type u) (Y : Type v) [PrecoverSpace X] [PrecoverSpace Y]
    extends X ≃ Y where
  /-- The forward function is a cover map. -/
  isCoverMap_toFun : IsCoverMap toFun
  /-- The inverse function is a cover map. -/
  isCoverMap_invFun : IsCoverMap invFun

instance {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y] :
    EquivLike (CoverEquiv X Y) X Y where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h

/-- Pointwise extensionality for `CoverEquiv`. -/
@[ext]
theorem CoverEquiv.ext {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    {e₁ e₂ : CoverEquiv X Y} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Forward bundled `CoverMap` of a `CoverEquiv`. -/
def CoverEquiv.toCoverMap {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    (e : CoverEquiv X Y) : CoverMap X Y := ⟨e, e.isCoverMap_toFun⟩

/-- Identity `CoverEquiv` on a precover space `X`. -/
def CoverEquiv.refl (X : Type u) [PrecoverSpace X] : CoverEquiv X X :=
  ⟨Equiv.refl X, isCoverMap_id X, isCoverMap_id X⟩

/-- Inverse `CoverEquiv` of a `CoverEquiv`. -/
def CoverEquiv.symm {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    (e : CoverEquiv X Y) : CoverEquiv Y X :=
  ⟨e.toEquiv.symm, e.isCoverMap_invFun, e.isCoverMap_toFun⟩

/-- Composition of `CoverEquiv`s. -/
def CoverEquiv.trans {X : Type u} {Y : Type v} {Z : Type w}
    [PrecoverSpace X] [PrecoverSpace Y] [PrecoverSpace Z]
    (e₁ : CoverEquiv X Y) (e₂ : CoverEquiv Y Z) : CoverEquiv X Z :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, e₂.isCoverMap_toFun.comp e₁.isCoverMap_toFun,
    e₁.isCoverMap_invFun.comp e₂.isCoverMap_invFun⟩

/-- Left-inverse simplification for `CoverEquiv`. -/
@[simp]
theorem CoverEquiv.symm_apply_apply {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    (e : CoverEquiv X Y) (x : X) : e.symm (e x) = x := e.left_inv x

/-- Right-inverse simplification for `CoverEquiv`. -/
@[simp]
theorem CoverEquiv.apply_symm_apply {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    (e : CoverEquiv X Y) (y : Y) : e (e.symm y) = y := e.right_inv y

/-- Convert a `CoverEquiv` between cover spaces in the same universe to an isomorphism in
`CovCat`. -/
def CoverEquiv.toCovCatIso {X Y : Type u} [CoverSpace X] [CoverSpace Y] (e : CoverEquiv X Y) :
    CovCat.of X ≅ CovCat.of Y where
  hom := CovCat.ofHom e.toCoverMap
  inv := CovCat.ofHom e.symm.toCoverMap
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

/-- Uniqueness of completions up to `CoverEquiv`: any two dense cover embeddings `f : X → Y` and
`g : X → Z` into complete cover spaces induce a canonical `CoverEquiv Y Z` commuting with `f` and
`g`. -/
noncomputable def completionCoverEquivOfDenseEmbedding {X : Type u} {Y : Type v} {Z : Type w}
    [CoverSpace X] [CoverSpace Y] [IsCompleteCover Y] [CoverSpace Z] [IsCompleteCover Z]
    {f : X → Y} (hf : IsDenseCoverEmbedding f) {g : X → Z} (hg : IsDenseCoverEmbedding g) :
    CoverEquiv Y Z where
  toFun := denseLift hf hg.isCauchyMap
  invFun := denseLift hg hf.isCauchyMap
  left_inv y := congrFun
    (((isCauchyMap_denseLift hg hf.isCauchyMap).comp
      (isCauchyMap_denseLift hf hg.isCauchyMap)).eq_of_comp_isCoverDenseRange
      hf.isCoverDenseRange (isCauchyMap_id Y) (by ext x; simp)) y
  right_inv z := congrFun
    (((isCauchyMap_denseLift hf hg.isCauchyMap).comp
      (isCauchyMap_denseLift hg hf.isCauchyMap)).eq_of_comp_isCoverDenseRange
      hg.isCoverDenseRange (isCauchyMap_id Z) (by ext x; simp)) z
  isCoverMap_toFun := hg.isCoverMap.denseLift hf
  isCoverMap_invFun := hf.isCoverMap.denseLift hg

/-- Action of `completionCoverEquivOfDenseEmbedding` on `f x`. -/
@[simp]
theorem completionCoverEquivOfDenseEmbedding_comp_apply {X : Type u} {Y : Type v} {Z : Type w}
    [CoverSpace X] [CoverSpace Y] [IsCompleteCover Y] [CoverSpace Z] [IsCompleteCover Z]
    {f : X → Y} (hf : IsDenseCoverEmbedding f) {g : X → Z} (hg : IsDenseCoverEmbedding g)
    (x : X) : completionCoverEquivOfDenseEmbedding hf hg (f x) = g x :=
  denseLift_comp_apply hf hg.isCauchyMap x

/-- Canonical `CoverEquiv` between `CoverCompletion X` and any complete cover space `Y` equipped
with a dense cover embedding `f : X → Y`. -/
noncomputable def completionCoverEquiv {X : Type u} {Y : Type v}
    [CoverSpace X] [CoverSpace Y] [IsCompleteCover Y] {f : X → Y} (hf : IsDenseCoverEmbedding f) :
    CoverEquiv (CoverCompletion X) Y :=
  completionCoverEquivOfDenseEmbedding isDenseCoverEmbedding_completionUnit hf

/-- Action of `completionCoverEquiv hf` on `completionUnit x`. -/
@[simp]
theorem completionCoverEquiv_completionUnit {X : Type u} {Y : Type v}
    [CoverSpace X] [CoverSpace Y] [IsCompleteCover Y]
    {f : X → Y} (hf : IsDenseCoverEmbedding f) (x : X) :
    completionCoverEquiv hf (completionUnit x) = f x :=
  denseLift_comp_apply isDenseCoverEmbedding_completionUnit hf.isCauchyMap x

/-- `completionCoverEquiv hf` is the unique `CoverEquiv (CoverCompletion X) Y` commuting with
`completionUnit` and `f`. -/
theorem completionCoverEquiv_unique {X : Type u} {Y : Type v}
    [CoverSpace X] [CoverSpace Y] [IsCompleteCover Y] {f : X → Y} (hf : IsDenseCoverEmbedding f)
    (e : CoverEquiv (CoverCompletion X) Y) (he : ∀ x : X, e (completionUnit x) = f x) :
    e = completionCoverEquiv hf :=
  CoverEquiv.ext <| congrFun <| denseLift_unique isDenseCoverEmbedding_completionUnit
    hf.isCauchyMap e.isCoverMap_toFun.isCauchyMap (funext he)

/-- Categorical isomorphism `CovCat.of (CoverCompletion X) ≅ CovCat.of Y` induced by any dense
cover embedding `f : X → Y` into a complete cover space `Y`. -/
noncomputable def completionCovCatIso {X Y : Type u} [CoverSpace X] [CoverSpace Y]
    [IsCompleteCover Y] {f : X → Y} (hf : IsDenseCoverEmbedding f) :
    CovCat.of (CoverCompletion X) ≅ CovCat.of Y :=
  (completionCoverEquiv hf).toCovCatIso

/-- Functorial action $C(f) : C(X) \to C(Y)$ of `CoverCompletion` on a Cauchy map `f : X → Y`. -/
noncomputable def completionMap {X : Type u} {Y : Type v} [CoverSpace X] [CoverSpace Y]
    {f : X → Y} (hf : IsCauchyMap f) : CoverCompletion X → CoverCompletion Y :=
  denseLift isDenseCoverEmbedding_completionUnit (isCoverMap_completionUnit.isCauchyMap.comp hf)

/-- `completionMap hf` is a Cauchy map whenever `hf : IsCauchyMap f`. -/
theorem isCauchyMap_completionMap {X : Type u} {Y : Type v} [CoverSpace X] [CoverSpace Y]
    {f : X → Y} (hf : IsCauchyMap f) : IsCauchyMap (completionMap hf) :=
  isCauchyMap_denseLift isDenseCoverEmbedding_completionUnit
    (isCoverMap_completionUnit.isCauchyMap.comp hf)

/-- If `f : X → Y` is a cover map, then `completionMap hf.isCauchyMap` is a cover map. -/
theorem IsCoverMap.completionMap {X : Type u} {Y : Type v} [CoverSpace X] [CoverSpace Y]
    {f : X → Y} (hf : IsCoverMap f) :
    IsCoverMap (Papers.arxiv_2412_20835.completionMap hf.isCauchyMap) :=
  (isCoverMap_completionUnit.comp hf).denseLift isDenseCoverEmbedding_completionUnit

/-- Action of `completionMap hf` on `completionUnit x`. -/
@[simp]
theorem completionMap_completionUnit {X : Type u} {Y : Type v} [CoverSpace X] [CoverSpace Y]
    {f : X → Y} (hf : IsCauchyMap f) (x : X) :
    completionMap hf (completionUnit x) = completionUnit (f x) :=
  denseLift_comp_apply isDenseCoverEmbedding_completionUnit
    (isCoverMap_completionUnit.isCauchyMap.comp hf) x

/-- Naturality of `completionUnit` with respect to any Cauchy map `f : X → Y`. -/
theorem completionMap_comp_completionUnit {X : Type u} {Y : Type v} [CoverSpace X] [CoverSpace Y]
    {f : X → Y} (hf : IsCauchyMap f) :
    completionMap hf ∘ completionUnit = completionUnit ∘ f :=
  funext (completionMap_completionUnit hf)

/-- `completionMap` sends the identity map on `X` to the identity map on `CoverCompletion X`. -/
@[simp]
theorem completionMap_id (X : Type u) [CoverSpace X] : completionMap (isCauchyMap_id X) = id :=
  (isCauchyMap_completionMap (isCauchyMap_id X)).eq_of_comp_isCoverDenseRange
    isCoverDenseRange_completionUnit (isCauchyMap_id _) (by ext x; simp)

/-- `completionMap` preserves composition of Cauchy maps. -/
theorem completionMap_comp {X : Type u} {Y : Type v} {Z : Type w}
    [CoverSpace X] [CoverSpace Y] [CoverSpace Z]
    {g : Y → Z} {f : X → Y} (hg : IsCauchyMap g) (hf : IsCauchyMap f) :
    completionMap (hg.comp hf) = completionMap hg ∘ completionMap hf :=
  (isCauchyMap_completionMap (hg.comp hf)).eq_of_comp_isCoverDenseRange
    isCoverDenseRange_completionUnit
    ((isCauchyMap_completionMap hg).comp (isCauchyMap_completionMap hf)) (by ext x; simp)

/-- The full subcategory of `CovCat` consisting of complete cover spaces. -/
abbrev ComplCovCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun X : CovCat.{u} ↦ IsCompleteCover X)

instance (X : ComplCovCat.{u}) : IsCompleteCover X.obj := X.property

/-- Construct an object of `ComplCovCat` from a complete cover space. -/
def ComplCovCat.of (X : Type u) [CoverSpace X] [IsCompleteCover X] : ComplCovCat.{u} :=
  ⟨CovCat.of X, inferInstance⟩

/-- Full subcategory inclusion functor $\mathbf{ComplCov} \hookrightarrow \mathbf{Cov}$. -/
def complCovToCov : ComplCovCat.{u} ⥤ CovCat.{u} := ObjectProperty.ι _

/-- Fully faithful witness for `complCovToCov`. -/
def complCovToCovFullyFaithful : complCovToCov.{u}.FullyFaithful :=
  ObjectProperty.fullyFaithfulι _

instance : complCovToCov.{u}.Full := complCovToCovFullyFaithful.full

instance : complCovToCov.{u}.Faithful := complCovToCovFullyFaithful.faithful

/-- The completion functor $C : \mathbf{Cov} \to \mathbf{ComplCov}$ sending `X` to
`CoverCompletion X`. -/
noncomputable def completionFunctor : CovCat.{u} ⥤ ComplCovCat.{u} where
  obj X := ComplCovCat.of (CoverCompletion X)
  map f := ObjectProperty.homMk
    (CovCat.ofHom ⟨completionMap f.hom.isCauchyMap, f.hom.isCoverMap.completionMap⟩)
  map_id X := by apply ObjectProperty.hom_ext; ext F; exact congrFun (completionMap_id X) F
  map_comp f g := by
    apply ObjectProperty.hom_ext; ext F
    exact congrFun (completionMap_comp g.hom.isCauchyMap f.hom.isCauchyMap) F

/-- Unit natural transformation of `completionAdjunction`. -/
noncomputable def completionUnitNatTrans :
    𝟭 CovCat.{u} ⟶ completionFunctor.{u} ⋙ complCovToCov.{u} where
  app X := CovCat.ofHom ⟨completionUnit, isCoverMap_completionUnit⟩
  naturality _ _ f := by ext x; exact (completionMap_completionUnit f.hom.isCauchyMap x).symm

/-- Counit natural transformation of `completionAdjunction`. -/
noncomputable def completionCounitNatTrans :
    complCovToCov.{u} ⋙ completionFunctor.{u} ⟶ 𝟭 ComplCovCat.{u} where
  app Y := ObjectProperty.homMk <| CovCat.ofHom <|
    denseLiftCoverMap isDenseCoverEmbedding_completionUnit (CoverMap.id Y.obj)
  naturality Y₁ Y₂ g := by
    apply ObjectProperty.hom_ext
    apply CovCat.ext
    intro F
    have heq : (denseLift isDenseCoverEmbedding_completionUnit (isCauchyMap_id Y₂.obj) ∘
        completionMap g.hom.hom.isCauchyMap) =
        (g.hom.hom ∘ denseLift isDenseCoverEmbedding_completionUnit (isCauchyMap_id Y₁.obj)) :=
      ((isCauchyMap_denseLift isDenseCoverEmbedding_completionUnit
        (isCauchyMap_id Y₂.obj)).comp (isCauchyMap_completionMap g.hom.hom.isCauchyMap))
        |>.eq_of_comp_isCoverDenseRange isCoverDenseRange_completionUnit
          (g.hom.hom.isCauchyMap.comp (isCauchyMap_denseLift isDenseCoverEmbedding_completionUnit
            (isCauchyMap_id Y₁.obj))) (by ext y; simp)
    exact congrFun heq F

/-- The adjunction `completionFunctor ⊣ complCovToCov` exhibiting complete cover spaces as a
reflective subcategory of `CovCat`. -/
noncomputable def completionAdjunction : completionFunctor.{u} ⊣ complCovToCov.{u} where
  unit := completionUnitNatTrans
  counit := completionCounitNatTrans
  left_triangle_components X := by
    apply ObjectProperty.hom_ext
    apply CovCat.ext
    intro F
    have heq : (denseLift isDenseCoverEmbedding_completionUnit
        (isCauchyMap_id (CoverCompletion X)) ∘
        completionMap isCoverMap_completionUnit.isCauchyMap) = id :=
      ((isCauchyMap_denseLift isDenseCoverEmbedding_completionUnit
        (isCauchyMap_id (CoverCompletion X))).comp
        (isCauchyMap_completionMap isCoverMap_completionUnit.isCauchyMap))
        |>.eq_of_comp_isCoverDenseRange isCoverDenseRange_completionUnit
          (isCauchyMap_id (CoverCompletion X)) (by ext x; simp)
    exact congrFun heq F
  right_triangle_components Y := by
    apply CovCat.ext
    intro y
    exact denseLift_comp_apply isDenseCoverEmbedding_completionUnit (isCauchyMap_id Y.obj) y

noncomputable instance : Reflective complCovToCov.{u} where
  L := completionFunctor.{u}
  adj := completionAdjunction.{u}

instance {ι : Type u} {X : ι → Type v} [∀ i, CoverSpace (X i)] [∀ i, IsSeparatedCover (X i)] :
    IsSeparatedCover (∀ i, X i) where
  eq_of_pointsEquiv {_ _} hfg :=
    funext fun i ↦ ((isCoverMap_eval i).isCauchyMap.pointsEquiv hfg).eq

instance {X : Type u} {Y : Type v} [CoverSpace X] [CoverSpace Y]
    [IsSeparatedCover X] [IsSeparatedCover Y] : IsSeparatedCover (X × Y) where
  eq_of_pointsEquiv {_ _} hpq :=
    Prod.ext (isCoverMap_fst.isCauchyMap.pointsEquiv hpq).eq
      (isCoverMap_snd.isCauchyMap.pointsEquiv hpq).eq

instance {ι : Type u} {X : ι → Type v} [∀ i, CoverSpace (X i)] [∀ i, IsCompleteCover (X i)] :
    IsCompleteCover (∀ i, X i) where
  exists_cauchyFilterEquiv_coverNhdsFilter {F} hF := by
    let x : ∀ i, X i := fun i ↦ cauchyFilterLim ((isCoverMap_eval i).isCauchyMap hF)
    refine ⟨x, ?_⟩
    rw [cauchyFilterEquiv_iff_satisfiesCauchyCondition_sup,
      satisfiesCauchyCondition_iff_inter_nonempty]
    intro C hC
    have hC' : C ∈ precoverClosure (piSubbase X) := by
      rwa [← cauchyCovers_pi_eq_precoverClosure, mem_cauchyCovers_iff]
    refine precoverClosure_filter_nonempty (fun E hE ↦ ?_) C hC'
    rcases mem_iUnion.mp hE with ⟨i, D, hD, rfl⟩
    obtain ⟨U, hUD, hUF, hUx⟩ :=
      cauchyFilterEquiv_cauchyFilterLim ((isCoverMap_eval i).isCauchyMap hF) hD
    exact ⟨(fun y : ∀ j, X j ↦ y i) ⁻¹' U,
      ⟨mem_map.mp hUF, (isCoverMap_eval i).isCoverNhds_preimage hUx⟩, mem_image_of_mem _ hUD⟩

instance {X : Type u} {Y : Type v} [CoverSpace X] [CoverSpace Y]
    [IsCompleteCover X] [IsCompleteCover Y] : IsCompleteCover (X × Y) where
  exists_cauchyFilterEquiv_coverNhdsFilter {F} hF := by
    let p : X × Y :=
      (cauchyFilterLim (isCoverMap_fst.isCauchyMap hF),
        cauchyFilterLim (isCoverMap_snd.isCauchyMap hF))
    refine ⟨p, ?_⟩
    rw [cauchyFilterEquiv_iff_satisfiesCauchyCondition_sup,
      satisfiesCauchyCondition_iff_inter_nonempty]
    intro C hC
    have hC' : C ∈ precoverClosure (prodSubbase X Y) := by
      rwa [← cauchyCovers_prod_eq_precoverClosure, mem_cauchyCovers_iff]
    refine precoverClosure_filter_nonempty (fun E hE ↦ ?_) C hC'
    rcases hE with ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩
    · obtain ⟨U, hUD, hUF, hUp⟩ :=
        cauchyFilterEquiv_cauchyFilterLim (isCoverMap_fst.isCauchyMap hF) hD
      exact ⟨Prod.fst ⁻¹' U, ⟨mem_map.mp hUF, isCoverMap_fst.isCoverNhds_preimage hUp⟩,
        mem_image_of_mem _ hUD⟩
    · obtain ⟨V, hVD, hVF, hVp⟩ :=
        cauchyFilterEquiv_cauchyFilterLim (isCoverMap_snd.isCauchyMap hF) hD
      exact ⟨Prod.snd ⁻¹' V, ⟨mem_map.mp hVF, isCoverMap_snd.isCoverNhds_preimage hVp⟩,
        mem_image_of_mem _ hVD⟩

/-- A cover space `X` is separated iff `completionUnit : X → CoverCompletion X` is injective. -/
theorem isSeparatedCover_iff_injective_completionUnit {X : Type u} [CoverSpace X] :
    IsSeparatedCover X ↔ Function.Injective (completionUnit : X → CoverCompletion X) :=
  isSeparatedCover_iff_injective_ofPoint

/-- Every cover embedding out of a separated cover space into any cover space is injective. -/
theorem IsCoverEmbedding.injective_of_isSeparatedCover {X : Type u} {Y : Type v}
    [CoverSpace X] [IsSeparatedCover X] [CoverSpace Y]
    {f : X → Y} (hf : IsCoverEmbedding f) : Function.Injective f := by
  intro x x' hfx
  refine isSeparatedCover_iff_forall_isCoverNhds_mem.mp inferInstance x x' fun U hU ↦ ?_
  have hcov : IsCauchyCover {V : Set Y | ∃ W : Set X, (x ∈ W → W ⊆ U) ∧ f ⁻¹' V ⊆ W} :=
    hf.isCauchyCover_induced (isCoverNhds_iff.mp hU)
  obtain ⟨V, ⟨W, hWU, hVW⟩, hfxV⟩ := hcov.exists_mem (f x)
  have hfx'V : f x' ∈ V := hfx ▸ hfxV
  exact hWU (hVW hfxV) (hVW hfx'V)

/-- If `f : X → Y` is an injective Cauchy map from a cover space `X` into a separated cover space
`Y`, then `completionUnit : X → CoverCompletion X` is injective. -/
theorem injective_completionUnit_of_injective_isCauchyMap {X : Type u} {Y : Type v}
    [CoverSpace X] [CoverSpace Y] [IsSeparatedCover Y]
    {f : X → Y} (hinj : Function.Injective f) (hf : IsCauchyMap f) :
    Function.Injective (completionUnit : X → CoverCompletion X) := by
  have hY : Function.Injective (completionUnit : Y → CoverCompletion Y) :=
    isSeparatedCover_iff_injective_completionUnit.mp inferInstance
  have hcomp :
      Function.Injective (completionMap hf ∘ (completionUnit : X → CoverCompletion X)) := by
    rw [completionMap_comp_completionUnit hf]
    exact hY.comp hinj
  exact Function.Injective.of_comp hcomp

/-- Any cover space admitting an injective Cauchy map into a separated cover space is
separated. -/
theorem isSeparatedCover_of_injective_isCauchyMap {X : Type u} {Y : Type v}
    [CoverSpace X] [CoverSpace Y] [IsSeparatedCover Y]
    {f : X → Y} (hinj : Function.Injective f) (hf : IsCauchyMap f) : IsSeparatedCover X :=
  isSeparatedCover_iff_injective_completionUnit.mpr
    (injective_completionUnit_of_injective_isCauchyMap hinj hf)

/-- A cover space `X` is separated iff every cover embedding `X → Y` in the same universe is
injective. -/
theorem isSeparatedCover_iff_forall_isCoverEmbedding_injective {X : Type u} [CoverSpace X] :
    IsSeparatedCover X ↔
      ∀ (Y : Type u) [CoverSpace Y] (f : X → Y), IsCoverEmbedding f → Function.Injective f :=
  ⟨fun _ _ _ _ hf ↦ hf.injective_of_isSeparatedCover,
    fun h ↦ isSeparatedCover_iff_injective_completionUnit.mpr
      (h (CoverCompletion X) completionUnit isCoverEmbedding_completionUnit)⟩

/-- A cover space `X` is separated iff it admits an injective Cauchy map into a separated cover
space in the same universe. -/
theorem isSeparatedCover_iff_exists_injective_isCauchyMap {X : Type u} [CoverSpace X] :
    IsSeparatedCover X ↔
      ∃ (Y : Type u) (_ : CoverSpace Y) (_ : IsSeparatedCover Y) (f : X → Y),
        Function.Injective f ∧ IsCauchyMap f :=
  ⟨fun h ↦ ⟨CoverCompletion X, inferInstance, inferInstance, completionUnit,
      isSeparatedCover_iff_injective_completionUnit.mp h, isCoverMap_completionUnit.isCauchyMap⟩,
    fun ⟨Y, instY, hsepY, _, hinj, hf⟩ ↦
      @isSeparatedCover_of_injective_isCauchyMap X Y _ instY hsepY _ hinj hf⟩

/-- Four-way equivalence characterizing separated cover spaces via injectivity of cover
embeddings, injectivity of `completionUnit`, and injective Cauchy maps into separated cover
spaces. -/
theorem embedding_injective_tfae (X : Type u) [CoverSpace X] :
    List.TFAE
      [IsSeparatedCover X,
        ∀ (Y : Type u) [CoverSpace Y] (f : X → Y), IsCoverEmbedding f → Function.Injective f,
        Function.Injective (completionUnit : X → CoverCompletion X),
        ∃ (Y : Type u) (_ : CoverSpace Y) (_ : IsSeparatedCover Y) (f : X → Y),
          Function.Injective f ∧ IsCauchyMap f] := by
  refine List.tfae_of_forall (b := IsSeparatedCover X) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact isSeparatedCover_iff_forall_isCoverEmbedding_injective.symm
  · exact isSeparatedCover_iff_injective_completionUnit.symm
  · exact isSeparatedCover_iff_exists_injective_isCauchyMap.symm

end Papers.arxiv_2412_20835
