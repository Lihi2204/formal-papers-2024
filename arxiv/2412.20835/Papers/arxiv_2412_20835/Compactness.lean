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

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.UniformSpace.Cauchy
public import Papers.arxiv_2412_20835.StrongCompletion
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Totally Bounded and Compact Cover Spaces, Tychonoff's Theorem, and Heine–Borel

This module formalizes totally bounded precover and cover spaces, compact cover spaces, finite
basic subcovers for strongly proper regular bases and proper strongly regular bases, coincidence
of Cauchy covers and basic covers in totally bounded spaces, subbase characterizations of total
boundedness, uniform and metric total boundedness, Tychonoff's theorem for arbitrary products of
totally bounded and compact cover spaces, local characterizations of Cauchy covers and cover maps
via locally uniform functions, completeness of closed subspaces of complete cover spaces, and the
constructive Heine–Borel theorem on $\mathbb{R}^n$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.20835».IsTotallyBoundedCover`,
  `Papers.«arxiv-2412.20835».IsCompactCover`: totally bounded precover spaces and compact cover
  spaces, with finite-set, `Fin`-indexed, `CompactSpace`, `TotallyBounded`, and metric `ε`-net
  characterizations.
- `Papers.«arxiv-2412.20835».isTotallyBoundedCover_iff_finset_mem_of_isStronglyProper`,
  `Papers.«arxiv-2412.20835».PrecoverBase.IsProper`,
  `Papers.«arxiv-2412.20835».isTotallyBoundedCover_iff_finset_mem_of_isStronglyRegular`:
  constructive finite basic subcover characterizations for strongly proper regular bases and
  proper strongly regular bases.
- `Papers.«arxiv-2412.20835».cauchyCovers_eq_of_isTotallyBoundedCover`,
  `Papers.«arxiv-2412.20835».MetricCover.isCauchyCover_iff_mem_uniformCovers`: coincidence of
  Cauchy covers with basic covers and with uniform covers in totally bounded metric and uniform
  spaces.
- `Papers.«arxiv-2412.20835».isTotallyBoundedCover_iff_of_subbase`,
  `Papers.«arxiv-2412.20835».isTotallyBoundedCover_euclideanSpace_subtype_iff_isBounded`: subbase
  criterion for total boundedness and equivalence with boundedness for subsets of
  `EuclideanSpace ℝ (Fin n)`.
- `Papers.«arxiv-2412.20835».instIsTotallyBoundedCoverPi`,
  `Papers.«arxiv-2412.20835».instIsCompactCoverPi`: Tychonoff's theorem for indexed and binary
  products of totally bounded and compact cover spaces.
- `Papers.«arxiv-2412.20835».PrecoverBase.induced`,
  `Papers.«arxiv-2412.20835».isCauchyCover_iff_forall_inter_mem_base`,
  `Papers.«arxiv-2412.20835».isCoverMap_iff_isLocallyUniform_of_totallyBounded_mem_base`,
  `Papers.«arxiv-2412.20835».isCoverMap_euclideanSpace_iff_isLocallyUniform`: transferred bases,
  local characterization of Cauchy covers over covers by totally bounded inhabited sets, and
  equivalence between cover maps and locally uniform functions on boundedly totally bounded metric
  spaces and $\mathbb{R}^n$.
- `Papers.«arxiv-2412.20835».isCompleteCover_subtype_iff_isCoverClosed`,
  `Papers.«arxiv-2412.20835».isCompactCover_subtype_iff`,
  `Papers.«arxiv-2412.20835».isCompactCover_euclideanSpace_subtype_iff_isClosed_and_isBounded`:
  completeness of closed subspaces, characterization of compact subspaces, and the constructive
  Heine–Borel theorem on $\mathbb{R}^n$.

## Source correspondence

Corresponds to Section 9 (`\label{sec:compact}`, lines 2216–2437 of `cover-spaces.tex` in
`arXiv:2412.20835v1`):
- Totally bounded and compact cover spaces and `\label{prop:cauchy-fin}`: lines 2221–2245.
- Proper bases and `\label{prop:cauchy-ws-fin}`: lines 2250–2284.
- Coincidence of Cauchy covers with basic and uniform covers (`\label{cor:tb-cauchy-uni}`):
  lines 2288–2295.
- Subbase criterion (`\label{prop:tb-aux}`), uniform and metric total boundedness
  (`\label{cor:tb-metric}`), and bounded subsets of $\mathbb{R}^n$: lines 2299–2321.
- Products of totally bounded spaces and Tychonoff's theorem: lines 2327–2345.
- Local characterization of Cauchy covers and locally uniform maps: lines 2349–2381.
- Closed subspaces, compact subspaces (`\label{cor:closed-compact}`), and Heine–Borel:
  lines 2383–2437.
-/

public section

namespace Papers.arxiv_2412_20835

open Filter Set Topology
open scoped BoundedContinuousFunction Uniformity

universe u v w

/-! ### Totally bounded and compact cover spaces (Section 9, lines 2221–2224) -/

/-- A precover space `X` is totally bounded if every Cauchy cover admits a finite subcover. -/
class IsTotallyBoundedCover (X : Type u) [PrecoverSpace X] : Prop where
  /-- Every Cauchy cover `C` of `X` has a `Finset` subcover covering `X`. -/
  exists_finset_subcover : ∀ ⦃C : Set (Set X)⦄, IsCauchyCover C →
    ∃ F : Finset (Set X), (F : Set (Set X)) ⊆ C ∧ IsSetCover (F : Set (Set X))

/-- Unfolding equivalence for `IsTotallyBoundedCover`. -/
@[simp, grind =]
theorem isTotallyBoundedCover_iff {X : Type u} [PrecoverSpace X] :
    IsTotallyBoundedCover X ↔ ∀ C : Set (Set X), IsCauchyCover C →
      ∃ F : Finset (Set X), (F : Set (Set X)) ⊆ C ∧ IsSetCover (F : Set (Set X)) :=
  ⟨fun h _ hC ↦ h.exists_finset_subcover hC, fun h ↦ ⟨fun {_} hC ↦ h _ hC⟩⟩

/-- In a totally bounded precover space, every Cauchy cover admits a `Finset` subcover. -/
theorem IsCauchyCover.exists_finset_subcover {X : Type u} [PrecoverSpace X]
    [IsTotallyBoundedCover X] {C : Set (Set X)} (hC : IsCauchyCover C) :
    ∃ F : Finset (Set X), (F : Set (Set X)) ⊆ C ∧ IsSetCover (F : Set (Set X)) :=
  IsTotallyBoundedCover.exists_finset_subcover hC

private theorem isTotallyBoundedCover_congr {X : Type u} {p₁ p₂ : PrecoverSpace X}
    (h : p₁ = p₂) : @IsTotallyBoundedCover X p₁ ↔ @IsTotallyBoundedCover X p₂ := by subst h; rfl

private theorem isTotallyBoundedCover_cover_congr {X : Type u} {c₁ c₂ : CoverSpace X}
    (h : c₁ = c₂) :
    @IsTotallyBoundedCover X c₁.toPrecoverSpace ↔
      @IsTotallyBoundedCover X c₂.toPrecoverSpace := by subst h; rfl

/-- Characterization of `IsTotallyBoundedCover` using `Set.Finite` subcovers. -/
theorem isTotallyBoundedCover_iff_exists_finite_subcover {X : Type u} [PrecoverSpace X] :
    IsTotallyBoundedCover X ↔ ∀ C : Set (Set X), IsCauchyCover C →
      ∃ D : Set (Set X), D ⊆ C ∧ D.Finite ∧ IsSetCover D := by
  rw [isTotallyBoundedCover_iff]
  refine forall₂_congr fun C _ ↦ ⟨fun ⟨F, hFC, hFcov⟩ ↦ ⟨F, hFC, F.finite_toSet, hFcov⟩, ?_⟩
  rintro ⟨D, hDC, hDfin, hDcov⟩
  exact ⟨hDfin.toFinset, by simpa only [Finite.coe_toFinset] using hDC,
    by simpa only [Finite.coe_toFinset] using hDcov⟩

/-- Explicit indexed `Fin n` characterization of `IsTotallyBoundedCover`: every Cauchy cover `C`
contains sets `U₁, …, Uₙ ∈ C` whose union equals `Set.univ`. -/
theorem isTotallyBoundedCover_iff_exists_fin_subcover {X : Type u} [PrecoverSpace X] :
    IsTotallyBoundedCover X ↔ ∀ C : Set (Set X), IsCauchyCover C →
      ∃ (n : ℕ) (U : Fin n → Set X), (∀ i, U i ∈ C) ∧ (⋃ i, U i) = Set.univ := by
  classical
  rw [isTotallyBoundedCover_iff]
  refine forall₂_congr fun C _ ↦ ⟨?_, ?_⟩
  · rintro ⟨F, hFC, hFcov⟩
    let e : Fin F.card ≃ F := F.equivFin.symm
    refine ⟨F.card, fun i ↦ (e i).1, fun i ↦ hFC (e i).2, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    obtain ⟨V, hVF, hxV⟩ := isSetCover_iff.mp hFcov x
    exact mem_iUnion.mpr ⟨e.symm ⟨V, hVF⟩, by simpa only [Equiv.apply_symm_apply] using hxV⟩
  · rintro ⟨n, U, hUC, hUuniv⟩
    refine ⟨Finset.univ.image U, ?_, isSetCover_iff.mpr fun x ↦ ?_⟩
    · rw [Finset.coe_image]; rintro _ ⟨i, -, rfl⟩; exact hUC i
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hUuniv.symm ▸ mem_univ x)
      exact ⟨U i, Finset.mem_coe.mpr (Finset.mem_image_of_mem U (Finset.mem_univ i)), hxi⟩

/-- Every surjective cover map preserves total boundedness. -/
theorem IsTotallyBoundedCover.of_surjective_isCoverMap {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] [IsTotallyBoundedCover X] {f : X → Y}
    (hsurj : Function.Surjective f) (hf : IsCoverMap f) : IsTotallyBoundedCover Y := by
  classical
  refine isTotallyBoundedCover_iff.mpr fun D hD ↦ ?_
  obtain ⟨FX, hFX, hFXcov⟩ := (hf hD).exists_finset_subcover
  choose V_of hV_mem hV_eq using fun u : FX ↦ hFX u.2
  refine ⟨(Finset.univ : Finset FX).image V_of, ?_, isSetCover_iff.mpr fun y ↦ ?_⟩
  · rw [Finset.coe_image]; rintro _ ⟨u, -, rfl⟩; exact hV_mem u
  · obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨U, hUFX, hxU⟩ := isSetCover_iff.mp hFXcov x
    let u : FX := ⟨U, hUFX⟩
    exact ⟨V_of u, Finset.mem_coe.mpr (Finset.mem_image_of_mem V_of (Finset.mem_univ u)),
      (hV_eq u).symm.subset hxU⟩

/-- Cover equivalences preserve and reflect total boundedness. -/
theorem CoverEquiv.isTotallyBoundedCover_iff {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] (e : CoverEquiv X Y) :
    IsTotallyBoundedCover X ↔ IsTotallyBoundedCover Y :=
  ⟨fun _ ↦ IsTotallyBoundedCover.of_surjective_isCoverMap e.surjective e.isCoverMap_toFun,
    fun _ ↦ IsTotallyBoundedCover.of_surjective_isCoverMap e.symm.surjective e.isCoverMap_invFun⟩

/-- Every indiscrete cover space is totally bounded. -/
instance (X : Type u) : IsTotallyBoundedCover (IndiscreteCover X) where
  exists_finset_subcover _ hC :=
    ⟨{Set.univ}, by simpa using IndiscreteCover.isCauchyCover_iff.mp hC, by simp⟩

/-- Every precover space over a finite carrier is totally bounded. -/
instance {X : Type u} [Finite X] [PrecoverSpace X] : IsTotallyBoundedCover X := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  refine isTotallyBoundedCover_iff.mpr fun C hC ↦ ?_
  choose U_of hU_mem hx_mem using fun x : X ↦ hC.exists_mem x
  refine ⟨Finset.univ.image U_of, ?_, isSetCover_iff.mpr fun x ↦ ?_⟩
  · rw [Finset.coe_image]; rintro _ ⟨x, -, rfl⟩; exact hU_mem x
  · exact ⟨U_of x, Finset.mem_coe.mpr (Finset.mem_image_of_mem U_of (Finset.mem_univ x)),
      hx_mem x⟩

/-- A discrete cover space is totally bounded if and only if its underlying type is finite. -/
theorem DiscreteCover.isTotallyBoundedCover_iff_finite {X : Type u} :
    IsTotallyBoundedCover (DiscreteCover X) ↔ Finite X := by
  refine ⟨fun _ ↦ ?_, fun h ↦ by have _ : Finite (DiscreteCover X) := h; infer_instance⟩
  have hsing :
      IsCauchyCover (Set.range fun x : DiscreteCover X ↦ ({x} : Set (DiscreteCover X))) :=
    DiscreteCover.isCauchyCover_iff.mpr <|
      isSetCover_iff.mpr fun x ↦ ⟨{x}, mem_range_self x, mem_singleton x⟩
  obtain ⟨F, hFC, hFcov⟩ := hsing.exists_finset_subcover
  have hsub : (Set.univ : Set (DiscreteCover X)) ⊆ ⋃₀ (F : Set (Set (DiscreteCover X))) := by
    rw [isSetCover_def] at hFcov; exact hFcov.symm.subset
  have hfin : (⋃₀ (F : Set (Set (DiscreteCover X)))).Finite :=
    F.finite_toSet.sUnion fun U hUF ↦ by obtain ⟨x, rfl⟩ := hFC hUF; exact finite_singleton x
  have _ : Finite (Set.univ : Set (DiscreteCover X)) := (hfin.subset hsub).to_subtype
  exact Finite.of_equiv (Set.univ : Set (DiscreteCover X)) (Equiv.Set.univ (DiscreteCover X))

/-- A cover space `X` is compact if it is both complete and totally bounded. -/
class IsCompactCover (X : Type u) [CoverSpace X] : Prop extends
  IsCompleteCover X, IsTotallyBoundedCover X

/-- Unfolding equivalence for `IsCompactCover`. -/
@[simp, grind =]
theorem isCompactCover_iff {X : Type u} [CoverSpace X] :
    IsCompactCover X ↔ IsCompleteCover X ∧ IsTotallyBoundedCover X :=
  ⟨fun h ↦ ⟨h.toIsCompleteCover, h.toIsTotallyBoundedCover⟩,
    fun ⟨hc, htb⟩ ↦ @IsCompactCover.mk X _ hc htb⟩

/-- Every cover space on an empty type is separated. -/
instance {X : Type u} [IsEmpty X] [CoverSpace X] : IsSeparatedCover X :=
  isSeparatedCover_iff.mpr fun x ↦ isEmptyElim x

/-- Every cover space on an empty type is complete. -/
instance {X : Type u} [IsEmpty X] [CoverSpace X] : IsCompleteCover X where
  exists_cauchyFilterEquiv_coverNhdsFilter {_} hF :=
    let ⟨x, _⟩ := hF.isProperFilter.nonempty_of_mem univ_mem; isEmptyElim x

/-- Every cover space on an empty type is compact. -/
instance {X : Type u} [IsEmpty X] [CoverSpace X] : IsCompactCover X where

/-- A discrete cover space is compact if and only if its underlying type is finite. -/
theorem DiscreteCover.isCompactCover_iff_finite {X : Type u} :
    IsCompactCover (DiscreteCover X) ↔ Finite X := by
  rw [isCompactCover_iff, DiscreteCover.isTotallyBoundedCover_iff_finite]
  exact ⟨And.right, fun h ↦ ⟨inferInstance, h⟩⟩

/-- Every finite discrete cover space is compact. -/
instance {X : Type u} [h : Finite X] : IsCompactCover (DiscreteCover X) :=
  DiscreteCover.isCompactCover_iff_finite.mpr h

/-- Cover equivalences preserve completeness. -/
theorem CoverEquiv.isCompleteCover {X : Type u} {Y : Type v}
    [CoverSpace X] [CoverSpace Y] [IsCompleteCover X] (e : CoverEquiv X Y) :
    IsCompleteCover Y := by
  have hsep : IsSeparatedCover Y :=
    isSeparatedCover_of_injective_isCauchyMap e.symm.injective e.isCoverMap_invFun.isCauchyMap
  refine isCompleteCover_iff.mpr ⟨hsep, fun F hF ↦ ?_⟩
  obtain ⟨a, ha⟩ := IsCompleteCover.exists_cauchyFilterEquiv_coverNhdsFilter
    (e.isCoverMap_invFun.isCauchyMap.map hF)
  refine ⟨e a, coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv.mp fun V hV ↦ ?_⟩
  have hpre : e ⁻¹' V ∈ coverNhdsFilter a :=
    mem_coverNhdsFilter_iff.mpr (e.isCoverMap_toFun.isCoverNhds_preimage
      (mem_coverNhdsFilter_iff.mp hV))
  have hmem : e ⁻¹' V ∈ Filter.map e.symm F :=
    (coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv.mpr ha) hpre
  refine mem_of_superset (mem_map.mp hmem) fun y hy ↦ ?_
  simpa only [mem_preimage, CoverEquiv.apply_symm_apply] using hy

/-- Cover equivalences preserve and reflect completeness. -/
theorem CoverEquiv.isCompleteCover_iff {X : Type u} {Y : Type v}
    [CoverSpace X] [CoverSpace Y] (e : CoverEquiv X Y) :
    IsCompleteCover X ↔ IsCompleteCover Y :=
  ⟨fun _ ↦ e.isCompleteCover, fun _ ↦ e.symm.isCompleteCover⟩

/-- Cover equivalences preserve and reflect compactness. -/
theorem CoverEquiv.isCompactCover_iff {X : Type u} {Y : Type v}
    [CoverSpace X] [CoverSpace Y] (e : CoverEquiv X Y) :
    IsCompactCover X ↔ IsCompactCover Y := by
  rw [Papers.arxiv_2412_20835.isCompactCover_iff (X := X),
    Papers.arxiv_2412_20835.isCompactCover_iff (X := Y),
    e.isCompleteCover_iff, e.isTotallyBoundedCover_iff]

/-! ### Finite basic subcovers for strongly proper regular bases (`\label{prop:cauchy-fin}`) -/

/-- Finite indexed intersection closure `(BT)` + `(BI)` of a `PrecoverBase`: given a `Finset` `I`
and covers `D i ∈ B` for all `i ∈ I`, the cover of `I`-indexed intersections `⋂ i ∈ I, W i` with
`W i ∈ D i` belongs to `B`. -/
theorem PrecoverBase.biInter_finset_mem {X : Type u} {α : Type v} (B : PrecoverBase X)
    (I : Finset α) {D : α → Set (Set X)} (hD : ∀ i ∈ I, D i ∈ B) :
    {S : Set X | ∃ W : α → Set X, (∀ i ∈ I, W i ∈ D i) ∧ S = ⋂ i ∈ I, W i} ∈ B := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine B.mem_of_refines B.univ_singleton_mem ?_
    rintro _ rfl
    exact ⟨Set.univ, ⟨fun _ ↦ Set.univ, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi),
      by simp⟩, Subset.rfl⟩
  | insert a s ha ih =>
    have hDa : D a ∈ B := hD a (Finset.mem_insert_self a s)
    have hs : {S : Set X | ∃ W : α → Set X, (∀ i ∈ s, W i ∈ D i) ∧ S = ⋂ i ∈ s, W i} ∈ B :=
      ih fun i hi ↦ hD i (Finset.mem_insert_of_mem hi)
    refine B.mem_of_refines (B.inter_mem_of_mem hDa hs) ?_
    rintro _ ⟨Wa, hWa, _, ⟨W', hW', rfl⟩, rfl⟩
    let W : α → Set X := fun i ↦ if i = a then Wa else W' i
    refine ⟨Wa ∩ ⋂ i ∈ s, W' i, ⟨W, ?_, ?_⟩, Subset.rfl⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simpa only [W, ↓reduceIte] using hWa
      · have hw : W i = W' i := ite_eq_right_iff.mpr fun hia ↦ False.elim (ha (hia ▸ his))
        exact hw ▸ hW' i his
    · rw [Finset.set_biInter_insert]
      have hcongr : (⋂ i ∈ s, W i) = ⋂ i ∈ s, W' i :=
        iInter₂_congr fun i his ↦ ite_eq_right_iff.mpr fun hia ↦ False.elim (ha (hia ▸ his))
      simp only [W, ↓reduceIte, hcongr]

/-- Constructive characterization of total boundedness for a cover space `X` with a strongly
proper regular base `B`: `X` is totally bounded if and only if every Cauchy cover of `X` admits a
finite subcover belonging to `B`. -/
theorem isTotallyBoundedCover_iff_finset_mem_of_isStronglyProper {X : Type u} [CoverSpace X]
    {B : PrecoverBase X} (hB_eq : PrecoverSpace.cauchyCovers (X := X) = precoverClosure B.covers)
    (hB_sp : B.IsStronglyProper) (hB_reg : B.IsRegular) :
    IsTotallyBoundedCover X ↔ ∀ C : Set (Set X), IsCauchyCover C →
      ∃ F : Finset (Set X), (F : Set (Set X)) ⊆ C ∧ (F : Set (Set X)) ∈ B := by
  classical
  refine ⟨fun _ C hC ↦ ?_, fun h ↦ isTotallyBoundedCover_iff.mpr fun C hC ↦ ?_⟩
  · have hC_cl : C ∈ precoverClosure B.covers := by rwa [← hB_eq, mem_cauchyCovers_iff]
    have hshr_cov : IsCauchyCover {V : Set X | ∃ U ∈ C, B.RatherBelow V U} := by
      rw [← mem_cauchyCovers_iff, hB_eq]; exact hB_reg.ratherBelow_mem_precoverClosure hC_cl
    obtain ⟨FV, hFV_sub, hFV_cov⟩ := hshr_cov.exists_finset_subcover
    choose U_of hU_mem hVU using fun v : FV ↦ hFV_sub v.2
    let I : Finset FV := Finset.univ
    let D : FV → Set (Set X) := fun v ↦ {W : Set X | SetsOverlap W v.1 → W ⊆ U_of v}
    have hD : ∀ v ∈ I, D v ∈ B := fun v _ ↦ (PrecoverBase.ratherBelow_def B v.1 (U_of v)) ▸ hVU v
    let E₀ : Set (Set X) :=
      {S : Set X | ∃ W : FV → Set X, (∀ v ∈ I, W v ∈ D v) ∧ S = ⋂ v ∈ I, W v}
    have hE : {S ∈ E₀ | S.Nonempty} ∈ B :=
      PrecoverBase.isStronglyProper_iff.mp hB_sp E₀ (B.biInter_finset_mem I hD)
    refine ⟨I.image U_of, ?_, B.mem_of_refines hE ?_⟩
    · rw [Finset.coe_image]; rintro _ ⟨v, -, rfl⟩; exact hU_mem v
    · rintro S ⟨⟨W, hW, rfl⟩, ⟨x, hxS⟩⟩
      obtain ⟨V₀, hV₀FV, hxV₀⟩ := isSetCover_iff.mp hFV_cov x
      let v₀ : FV := ⟨V₀, hV₀FV⟩
      have hxW : x ∈ W v₀ := (mem_iInter₂.mp hxS) v₀ (Finset.mem_univ v₀)
      have hsub : W v₀ ⊆ U_of v₀ :=
        hW v₀ (Finset.mem_univ v₀) (setsOverlap_iff.mpr ⟨x, hxW, hxV₀⟩)
      exact ⟨U_of v₀, Finset.mem_coe.mpr (Finset.mem_image_of_mem U_of (Finset.mem_univ v₀)),
        (biInter_subset_of_mem (Finset.mem_univ v₀)).trans hsub⟩
  · obtain ⟨F, hFC, hFB⟩ := h C hC; exact ⟨F, hFC, B.isSetCover_of_mem hFB⟩

/-- Forward projection of `isTotallyBoundedCover_iff_finset_mem_of_isStronglyProper`. -/
theorem IsCauchyCover.exists_finset_mem_of_isStronglyProper_isRegular {X : Type u}
    [CoverSpace X] [IsTotallyBoundedCover X] {B : PrecoverBase X}
    (hB_eq : PrecoverSpace.cauchyCovers (X := X) = precoverClosure B.covers)
    (hB_sp : B.IsStronglyProper) (hB_reg : B.IsRegular) {C : Set (Set X)} (hC : IsCauchyCover C) :
    ∃ F : Finset (Set X), (F : Set (Set X)) ⊆ C ∧ (F : Set (Set X)) ∈ B :=
  (isTotallyBoundedCover_iff_finset_mem_of_isStronglyProper hB_eq hB_sp hB_reg).mp ‹_› C hC

/-! ### Proper bases and finite basic subcovers (`\label{prop:cauchy-ws-fin}`) -/

/-- A `PrecoverBase` `B` on `X` is proper if `C ∪ {∅} ∈ B` implies `C ∈ B`. -/
@[expose] def PrecoverBase.IsProper {X : Type u} (B : PrecoverBase X) : Prop :=
  ∀ ⦃C : Set (Set X)⦄, C ∪ {∅} ∈ B → C ∈ B

/-- Definitional equality for `PrecoverBase.IsProper`. -/
theorem PrecoverBase.isProper_def {X : Type u} (B : PrecoverBase X) :
    B.IsProper = (∀ ⦃C : Set (Set X)⦄, C ∪ {∅} ∈ B → C ∈ B) := rfl

/-- Unfolding equivalence for `PrecoverBase.IsProper`. -/
@[simp, grind =]
theorem PrecoverBase.isProper_iff {X : Type u} {B : PrecoverBase X} :
    B.IsProper ↔ ∀ C : Set (Set X), C ∪ {∅} ∈ B → C ∈ B := Iff.rfl

/-- Removing `{∅}` from a cover in a proper `PrecoverBase` yields a cover in the base. -/
theorem PrecoverBase.IsProper.mem_of_union_singleton_empty {X : Type u} {B : PrecoverBase X}
    (hB : B.IsProper) {C : Set (Set X)} (hC : C ∪ {∅} ∈ B) : C ∈ B := hB hC

/-- `insert ∅ C` form of `PrecoverBase.IsProper.mem_of_union_singleton_empty`. -/
theorem PrecoverBase.IsProper.mem_of_insert_empty {X : Type u} {B : PrecoverBase X}
    (hB : B.IsProper) {C : Set (Set X)} (hC : insert ∅ C ∈ B) : C ∈ B :=
  hB (union_singleton (s := C) (a := (∅ : Set X)) ▸ hC)

/-- Equivalence between quantifying over all collections `C` and quantifying over covers
`IsSetCover C` in the definition of `PrecoverBase.IsProper`. -/
theorem PrecoverBase.isProper_iff_forall_isSetCover {X : Type u} {B : PrecoverBase X} :
    B.IsProper ↔ ∀ C : Set (Set X), IsSetCover C → C ∪ {∅} ∈ B → C ∈ B := by
  rw [PrecoverBase.isProper_iff]
  refine ⟨fun h C _ hC ↦ h C hC, fun h C hC ↦ h C (isSetCover_iff.mpr fun x ↦ ?_) hC⟩
  obtain ⟨U, hU, hxU⟩ := isSetCover_iff.mp (B.isSetCover_of_mem hC) x
  exact ⟨U, hU.elim id fun hUe ↦ False.elim (by rw [mem_singleton_iff.mp hUe] at hxU; exact hxU),
    hxU⟩

/-- Every strongly proper `PrecoverBase` is proper. -/
theorem PrecoverBase.IsStronglyProper.isProper {X : Type u} {B : PrecoverBase X}
    (hB : B.IsStronglyProper) : B.IsProper := by
  intro C hC
  refine B.mem_of_refines (PrecoverBase.isStronglyProper_iff.mp hB (C ∪ {∅}) hC) ?_
  rintro U ⟨hUC, hUne⟩
  exact ⟨U, hUC.elim id fun hUe ↦
    False.elim (not_nonempty_empty (mem_singleton_iff.mp hUe ▸ hUne)), Subset.rfl⟩

/-- A cover space `X` is proper if and only if the base of all Cauchy covers of `X` is proper. -/
theorem CoverSpace.isProper_toPrecoverBase_iff (X : Type u) [CoverSpace X] :
    (CoverSpace.toPrecoverBase X).IsProper ↔ IsProperPrecover X := by
  rw [PrecoverBase.isProper_iff, isProperPrecover_iff]; rfl

/-- Symmetric form of `CoverSpace.isProper_toPrecoverBase_iff`. -/
theorem isProperPrecover_iff_isProper_toPrecoverBase {X : Type u} [CoverSpace X] :
    IsProperPrecover X ↔ (CoverSpace.toPrecoverBase X).IsProper :=
  (CoverSpace.isProper_toPrecoverBase_iff X).symm

/-- Every `PrecoverBase` on an inhabited type is proper. -/
theorem PrecoverBase.isProper_of_nonempty {X : Type u} [Nonempty X] (B : PrecoverBase X) :
    B.IsProper := by
  intro C hC
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨U₀, hU₀, hx₀⟩ := isSetCover_iff.mp (B.isSetCover_of_mem hC) x₀
  have hU₀C : U₀ ∈ C := hU₀.elim id fun hU₀e ↦
    False.elim (by rw [mem_singleton_iff.mp hU₀e] at hx₀; exact hx₀)
  exact B.mem_of_refines hC fun U hU ↦
    hU.elim (fun hUC ↦ ⟨U, hUC, Subset.rfl⟩)
      fun hUe ↦ ⟨U₀, hU₀C, mem_singleton_iff.mp hUe ▸ empty_subset U₀⟩

private theorem finset_forall_or_exists {α : Type*} (s : Finset α) {P Q : α → Prop}
    (h : ∀ x ∈ s, P x ∨ Q x) : (∀ x ∈ s, P x) ∨ ∃ x ∈ s, Q x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)
  | insert a t _ ih =>
    rcases h a (Finset.mem_insert_self a t) with hPa | hQa
    · rcases ih (fun x hx ↦ h x (Finset.mem_insert_of_mem hx)) with hPt | ⟨x, hxt, hQx⟩
      · exact Or.inl fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun hxa ↦ hxa ▸ hPa) (hPt x)
      · exact Or.inr ⟨x, Finset.mem_insert_of_mem hxt, hQx⟩
    · exact Or.inr ⟨a, Finset.mem_insert_self a t, hQa⟩

/-- Constructive characterization of total boundedness for a cover space `X` with a proper
strongly regular base `B`: `X` is totally bounded if and only if every Cauchy cover of `X` admits
a finite subcover belonging to `B`. -/
theorem isTotallyBoundedCover_iff_finset_mem_of_isStronglyRegular {X : Type u} [CoverSpace X]
    {B : PrecoverBase X} (hB_eq : PrecoverSpace.cauchyCovers (X := X) = precoverClosure B.covers)
    (hB_prop : B.IsProper) (hB_sreg : B.IsStronglyRegular) :
    IsTotallyBoundedCover X ↔ ∀ C : Set (Set X), IsCauchyCover C →
      ∃ F : Finset (Set X), (F : Set (Set X)) ⊆ C ∧ (F : Set (Set X)) ∈ B := by
  classical
  refine ⟨fun _ C hC ↦ ?_, fun h ↦ isTotallyBoundedCover_iff.mpr fun C hC ↦ ?_⟩
  · have hC_cl : C ∈ precoverClosure B.covers := by rwa [← hB_eq, mem_cauchyCovers_iff]
    have hshr_cov : IsCauchyCover {V : Set X | ∃ U ∈ C, B.StronglyRatherBelow V U} := by
      rw [← mem_cauchyCovers_iff, hB_eq]
      exact hB_sreg.stronglyRatherBelow_mem_precoverClosure hC_cl
    obtain ⟨FV, hFV_sub, hFV_cov⟩ := hshr_cov.exists_finset_subcover
    choose U_of hU_mem hVU using fun v : FV ↦ hFV_sub v.2
    let I : Finset FV := Finset.univ
    let D : FV → Set (Set X) := fun v ↦ ({(v.1)ᶜ, U_of v} : Set (Set X))
    have hD : ∀ v ∈ I, D v ∈ B := fun v _ ↦ PrecoverBase.stronglyRatherBelow_iff.mp (hVU v)
    let E : Set (Set X) := {S : Set X | ∃ W : FV → Set X, (∀ v ∈ I, W v ∈ D v) ∧ S = ⋂ v ∈ I, W v}
    have hE : E ∈ B := B.biInter_finset_mem I hD
    refine ⟨I.image U_of, ?_, hB_prop.mem_of_union_singleton_empty (B.mem_of_refines hE ?_)⟩
    · rw [Finset.coe_image]; rintro _ ⟨v, -, rfl⟩; exact hU_mem v
    · rintro S ⟨W, hW, rfl⟩
      have hdisj : ∀ v ∈ I, W v = (v.1)ᶜ ∨ W v = U_of v := fun v hv ↦
        (hW v hv).elim Or.inl (fun hWU ↦ Or.inr (mem_singleton_iff.mp hWU))
      rcases finset_forall_or_exists I hdisj with hall | ⟨v₀, hv₀, hWv₀⟩
      · refine ⟨∅, Or.inr rfl, fun x hx ↦ ?_⟩
        obtain ⟨V₀, hV₀FV, hxV₀⟩ := isSetCover_iff.mp hFV_cov x
        let v₀ : FV := ⟨V₀, hV₀FV⟩
        have hxW : x ∈ W v₀ := (mem_iInter₂.mp hx) v₀ (Finset.mem_univ v₀)
        rw [hall v₀ (Finset.mem_univ v₀)] at hxW; exact hxW hxV₀
      · exact ⟨U_of v₀, Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem U_of hv₀)),
          (biInter_subset_of_mem hv₀).trans hWv₀.le⟩
  · obtain ⟨F, hFC, hFB⟩ := h C hC; exact ⟨F, hFC, B.isSetCover_of_mem hFB⟩

/-- Forward projection of `isTotallyBoundedCover_iff_finset_mem_of_isStronglyRegular`. -/
theorem IsCauchyCover.exists_finset_mem_of_isProper_isStronglyRegular {X : Type u}
    [CoverSpace X] [IsTotallyBoundedCover X] {B : PrecoverBase X}
    (hB_eq : PrecoverSpace.cauchyCovers (X := X) = precoverClosure B.covers)
    (hB_prop : B.IsProper) (hB_sreg : B.IsStronglyRegular) {C : Set (Set X)}
    (hC : IsCauchyCover C) :
    ∃ F : Finset (Set X), (F : Set (Set X)) ⊆ C ∧ (F : Set (Set X)) ∈ B :=
  (isTotallyBoundedCover_iff_finset_mem_of_isStronglyRegular hB_eq hB_prop hB_sreg).mp ‹_› C hC

/-! ### Coincidence of Cauchy covers with basic and uniform covers (`\label{cor:tb-cauchy-uni}`)
-/

/-- In a totally bounded cover space `X`, any base `B` that is either strongly proper and regular
or proper and strongly regular coincides with the full collection of Cauchy covers of `X`. -/
theorem cauchyCovers_eq_of_isTotallyBoundedCover {X : Type u}
    [CoverSpace X] [IsTotallyBoundedCover X] {B : PrecoverBase X}
    (hB_eq : PrecoverSpace.cauchyCovers (X := X) = precoverClosure B.covers)
    (hB : (B.IsStronglyProper ∧ B.IsRegular) ∨ (B.IsProper ∧ B.IsStronglyRegular)) :
    PrecoverSpace.cauchyCovers (X := X) = B.covers := by
  refine Subset.antisymm (fun C hC ↦ ?_) (hB_eq ▸ subset_precoverClosure B.covers)
  rcases hB with ⟨hsp, hreg⟩ | ⟨hprop, hsreg⟩
  · obtain ⟨F, hFC, hFB⟩ :=
      (mem_cauchyCovers_iff.mp hC).exists_finset_mem_of_isStronglyProper_isRegular hB_eq hsp hreg
    exact B.mem_of_refines hFB (Refines.of_subset hFC)
  · obtain ⟨F, hFC, hFB⟩ :=
      (mem_cauchyCovers_iff.mp hC).exists_finset_mem_of_isProper_isStronglyRegular
        hB_eq hprop hsreg
    exact B.mem_of_refines hFB (Refines.of_subset hFC)

/-- Pointwise membership form of `cauchyCovers_eq_of_isTotallyBoundedCover`. -/
theorem isCauchyCover_iff_mem_of_isTotallyBoundedCover {X : Type u}
    [CoverSpace X] [IsTotallyBoundedCover X] {B : PrecoverBase X}
    (hB_eq : PrecoverSpace.cauchyCovers (X := X) = precoverClosure B.covers)
    (hB : (B.IsStronglyProper ∧ B.IsRegular) ∨ (B.IsProper ∧ B.IsStronglyRegular))
    {C : Set (Set X)} : IsCauchyCover C ↔ C ∈ B := by
  rw [← mem_cauchyCovers_iff, cauchyCovers_eq_of_isTotallyBoundedCover hB_eq hB,
    PrecoverBase.mem_iff]

/-- Specialization of `cauchyCovers_eq_of_isTotallyBoundedCover` to a strongly proper regular
base. -/
theorem cauchyCovers_eq_of_isStronglyProper_isRegular {X : Type u}
    [CoverSpace X] [IsTotallyBoundedCover X] {B : PrecoverBase X}
    (hB_eq : PrecoverSpace.cauchyCovers (X := X) = precoverClosure B.covers)
    (hB_sp : B.IsStronglyProper) (hB_reg : B.IsRegular) :
    PrecoverSpace.cauchyCovers (X := X) = B.covers :=
  cauchyCovers_eq_of_isTotallyBoundedCover hB_eq (Or.inl ⟨hB_sp, hB_reg⟩)

/-- Specialization of `cauchyCovers_eq_of_isTotallyBoundedCover` to a proper strongly regular
base. -/
theorem cauchyCovers_eq_of_isProper_isStronglyRegular {X : Type u}
    [CoverSpace X] [IsTotallyBoundedCover X] {B : PrecoverBase X}
    (hB_eq : PrecoverSpace.cauchyCovers (X := X) = precoverClosure B.covers)
    (hB_prop : B.IsProper) (hB_sreg : B.IsStronglyRegular) :
    PrecoverSpace.cauchyCovers (X := X) = B.covers :=
  cauchyCovers_eq_of_isTotallyBoundedCover hB_eq (Or.inr ⟨hB_prop, hB_sreg⟩)

/-- In a totally bounded uniform space, Cauchy covers coincide with uniform covers. -/
theorem UniformCover.cauchyCovers_eq_uniformCovers (X : Type u) [UniformSpace X]
    [IsTotallyBoundedCover (UniformCover X)] :
    PrecoverSpace.cauchyCovers (X := UniformCover X) =
      (UniformCoverStructure.ofUniformSpace (UniformCover X)).uniformCovers :=
  cauchyCovers_eq_of_isStronglyProper_isRegular (X := UniformCover X)
    (B := (UniformCoverStructure.ofUniformSpace (UniformCover X)).toPrecoverBase) rfl
    (UniformCoverStructure.isStronglyProper_toPrecoverBase_ofUniformSpace _)
    (UniformCoverStructure.ofUniformSpace _).isRegular_toPrecoverBase

/-- Pointwise equivalence between Cauchy covers and uniform covers on a totally bounded
`UniformSpace`. -/
theorem UniformCover.isCauchyCover_iff_mem_uniformCovers {X : Type u} [UniformSpace X]
    (hX : IsTotallyBoundedCover (UniformCover X)) {C : Set (Set (UniformCover X))} :
    IsCauchyCover C ↔ C ∈ UniformCoverStructure.ofUniformSpace X := by
  rw [← mem_cauchyCovers_iff, @UniformCover.cauchyCovers_eq_uniformCovers X _ hX,
    ← UniformCoverStructure.mem_iff]; rfl

/-- In a totally bounded (pseudo)metric space, Cauchy covers coincide with uniform covers. -/
theorem MetricCover.cauchyCovers_eq_uniformCovers (X : Type u) [PseudoMetricSpace X]
    [IsTotallyBoundedCover (MetricCover X)] :
    PrecoverSpace.cauchyCovers (X := MetricCover X) =
      (UniformCoverStructure.ofPseudoMetricSpace (MetricCover X)).uniformCovers :=
  cauchyCovers_eq_of_isStronglyProper_isRegular (X := MetricCover X)
    (B := (UniformCoverStructure.ofPseudoMetricSpace (MetricCover X)).toPrecoverBase) rfl
    (UniformCoverStructure.isStronglyProper_toPrecoverBase_ofPseudoMetricSpace _)
    (UniformCoverStructure.ofPseudoMetricSpace _).isRegular_toPrecoverBase

/-- Pointwise equivalence between Cauchy covers and uniform covers on a totally bounded
(pseudo)metric space. -/
theorem MetricCover.isCauchyCover_iff_mem_uniformCovers {X : Type u} [PseudoMetricSpace X]
    (hX : IsTotallyBoundedCover (MetricCover X)) {C : Set (Set (MetricCover X))} :
    IsCauchyCover C ↔ C ∈ UniformCoverStructure.ofPseudoMetricSpace X := by
  rw [← mem_cauchyCovers_iff, @MetricCover.cauchyCovers_eq_uniformCovers X _ hX,
    ← UniformCoverStructure.mem_iff]; rfl

/-- When the target (pseudo)metric space `Y` is totally bounded, `IsLocallyUniform` relative to
the uniform covers of `X` coincides with the `ε`-`δ₁`-`δ₂` condition `IsMetricLocallyUniform`. -/
theorem isLocallyUniform_iff_isMetricLocallyUniform_of_isTotallyBoundedCover
    {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hY : IsTotallyBoundedCover (MetricCover Y)) {f : MetricCover X → MetricCover Y} :
    IsLocallyUniform
        (UniformCoverStructure.ofPseudoMetricSpace (MetricCover X)).uniformCovers f ↔
      IsMetricLocallyUniform f :=
  isLocallyUniform_iff_isMetricLocallyUniform_of_cauchyCovers_eq
    (@MetricCover.cauchyCovers_eq_uniformCovers Y _ hY)

/-! ### Subbase criterion, uniform and metric total boundedness (`\label{prop:tb-aux}`) -/

/-- Subbase criterion for total boundedness: if `BX` generates the Cauchy covers of `X`, then `X`
is totally bounded if and only if every cover in `BX` admits a finite subcover. -/
theorem isTotallyBoundedCover_iff_of_subbase {X : Type u} [PrecoverSpace X]
    {BX : Set (Set (Set X))} (hBX : PrecoverSpace.cauchyCovers (X := X) = precoverClosure BX) :
    IsTotallyBoundedCover X ↔
      ∀ C ∈ BX, ∃ F : Finset (Set X), (F : Set (Set X)) ⊆ C ∧ IsSetCover (F : Set (Set X)) := by
  classical
  rw [isTotallyBoundedCover_iff]
  refine ⟨fun h C hCB ↦ h C (mem_cauchyCovers_iff.mp (hBX ▸ subset_precoverClosure BX hCB)),
    fun h C hC ↦ ?_⟩
  have hC' : C ∈ precoverClosure BX := by rwa [← hBX, mem_cauchyCovers_iff]
  clear hC
  induction hC' with
  | of_mem hCB => exact h _ hCB
  | univ_singleton => exact ⟨{Set.univ}, by simp, by simp⟩
  | of_refines _ hCD ih =>
    obtain ⟨FC, hFC_sub, hFC_cov⟩ := ih
    choose V_of hV_mem hU_sub using fun u : FC ↦ refines_iff.mp hCD u.1 (hFC_sub u.2)
    refine ⟨(Finset.univ : Finset FC).image V_of, ?_,
      hFC_cov.of_refines (refines_iff.mpr fun U hUFC ↦ ?_)⟩
    · rw [Finset.coe_image]; rintro _ ⟨u, -, rfl⟩; exact hV_mem u
    · let u : FC := ⟨U, hUFC⟩
      exact ⟨V_of u, Finset.mem_coe.mpr (Finset.mem_image_of_mem V_of (Finset.mem_univ u)),
        hU_sub u⟩
  | inter D _ _ ihC ihD =>
    obtain ⟨FC, hFC_sub, hFC_cov⟩ := ihC
    choose FD hFD_sub hFD_cov using fun u : FC ↦ ihD u.1 (hFC_sub u.2)
    let FE : Finset (Set X) :=
      (Finset.univ : Finset FC).biUnion fun u ↦ (FD u).image fun V ↦ u.1 ∩ V
    refine ⟨FE, ?_, isSetCover_iff.mpr fun x ↦ ?_⟩
    · rintro W hW
      obtain ⟨u, -, hWu⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hW)
      obtain ⟨V, hVFD, rfl⟩ := Finset.mem_image.mp hWu
      exact ⟨u.1, hFC_sub u.2, V, hFD_sub u (Finset.mem_coe.mpr hVFD), rfl⟩
    · obtain ⟨U, hUFC, hxU⟩ := isSetCover_iff.mp hFC_cov x
      let u : FC := ⟨U, hUFC⟩
      obtain ⟨V, hVFD, hxV⟩ := isSetCover_iff.mp (hFD_cov u) x
      exact ⟨u.1 ∩ V, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
        Finset.mem_image_of_mem _ (Finset.mem_coe.mp hVFD)⟩), hxU, hxV⟩

/-- A uniform space is totally bounded as a cover space if and only if every uniform cover has a
finite subcover. -/
theorem UniformCover.isTotallyBoundedCover_iff_uniformCovers {X : Type u} [UniformSpace X] :
    IsTotallyBoundedCover (UniformCover X) ↔
      ∀ C ∈ UniformCoverStructure.ofUniformSpace X,
        ∃ F : Finset (Set X), (F : Set (Set X)) ⊆ C ∧ IsSetCover (F : Set (Set X)) :=
  isTotallyBoundedCover_iff_of_subbase (X := UniformCover X)
    (BX := (UniformCoverStructure.ofUniformSpace (UniformCover X)).uniformCovers) rfl

/-- Equivalence between cover-space total boundedness on `UniformCover X` and Mathlib's
`TotallyBounded (Set.univ : Set X)`. -/
theorem UniformCover.isTotallyBoundedCover_iff_totallyBounded_univ {X : Type u}
    [UniformSpace X] :
    IsTotallyBoundedCover (UniformCover X) ↔ TotallyBounded (Set.univ : Set X) := by
  classical
  rw [UniformCover.isTotallyBoundedCover_iff_uniformCovers, totallyBounded_iff_subset]
  constructor
  · intro h d hd
    let C : Set (Set X) := Set.range fun y : X ↦ {x : X | (x, y) ∈ d}
    have hC : C ∈ UniformCoverStructure.ofUniformSpace X :=
      ⟨Prod.swap ⁻¹' d, symm_le_uniformity hd,
        refines_iff.mpr fun _ ⟨y, hy⟩ ↦ ⟨{x : X | (x, y) ∈ d}, mem_range_self y, hy.symm.subset⟩⟩
    obtain ⟨F, hFC, hFcov⟩ := h C hC
    choose y_of hy_eq using fun u : F ↦ hFC u.2
    refine ⟨Set.range y_of, subset_univ _, finite_range y_of, fun x _ ↦ ?_⟩
    obtain ⟨U, hUF, hxU⟩ := isSetCover_iff.mp hFcov x
    let u : F := ⟨U, hUF⟩
    have hm : x ∈ {z : X | (z, y_of u) ∈ d} := by
      have hx' : x ∈ u.1 := hxU; rw [← hy_eq u] at hx'; exact hx'
    exact mem_iUnion₂.mpr ⟨y_of u, mem_range_self u, hm⟩
  · rintro h C ⟨s, hs, href⟩
    obtain ⟨t, -, htfin, htcov⟩ := h (Prod.swap ⁻¹' s) (symm_le_uniformity hs)
    have _ : Fintype t := htfin.fintype
    choose U_of hU_mem hU_sub using fun y : t ↦ refines_iff.mp href _ (mem_range_self y.1)
    refine ⟨(Finset.univ : Finset t).image U_of, ?_, isSetCover_iff.mpr fun x ↦ ?_⟩
    · rw [Finset.coe_image]; rintro _ ⟨y, -, rfl⟩; exact hU_mem y
    · obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (htcov (mem_univ x))
      let y' : t := ⟨y, hyt⟩
      exact ⟨U_of y',
        Finset.mem_coe.mpr (Finset.mem_image_of_mem U_of (Finset.mem_univ y')),
        hU_sub y' hxy⟩

/-- Metric `ε`-net characterization of total boundedness: a (pseudo)metric space `X` is totally
bounded as a cover space if and only if for every `ε > 0` there exists a finite set `t : Finset X`
such that every point of `X` lies within `ε` of some point of `t`. -/
theorem MetricCover.isTotallyBoundedCover_iff {X : Type u} [PseudoMetricSpace X] :
    IsTotallyBoundedCover (MetricCover X) ↔
      ∀ ε > (0 : ℝ), ∃ t : Finset X, ∀ x : X, ∃ y ∈ t, dist x y < ε := by
  classical
  rw [isTotallyBoundedCover_iff_of_subbase (X := MetricCover X)
    (BX := (UniformCoverStructure.ofPseudoMetricSpace (MetricCover X)).uniformCovers) rfl]
  constructor
  · intro h ε hε
    let C : Set (Set (MetricCover X)) := Set.range fun y : X ↦ Metric.ball y ε
    obtain ⟨F, hFC, hFcov⟩ := h C ⟨ε, hε, Refines.refl C⟩
    choose y_of hy_eq using fun u : F ↦ hFC u.2
    refine ⟨(Finset.univ : Finset F).image y_of, fun x ↦ ?_⟩
    obtain ⟨U, hUF, hxU⟩ := isSetCover_iff.mp hFcov x
    let u : F := ⟨U, hUF⟩
    have hm : x ∈ Metric.ball (y_of u) ε := by
      have hx' : x ∈ u.1 := hxU; rw [← hy_eq u] at hx'; exact hx'
    exact ⟨y_of u, Finset.mem_image_of_mem y_of (Finset.mem_univ u), Metric.mem_ball.mp hm⟩
  · rintro h C ⟨ε, hε, href⟩
    obtain ⟨t, ht⟩ := h ε hε
    choose U_of hU_mem hU_sub using fun y : t ↦ refines_iff.mp href _ (mem_range_self y.1)
    refine ⟨(Finset.univ : Finset t).image U_of, ?_, isSetCover_iff.mpr fun x ↦ ?_⟩
    · rw [Finset.coe_image]; rintro _ ⟨y, -, rfl⟩; exact hU_mem y
    · obtain ⟨y, hyt, hxy⟩ := ht x
      let y' : t := ⟨y, hyt⟩
      exact ⟨U_of y',
        Finset.mem_coe.mpr (Finset.mem_image_of_mem U_of (Finset.mem_univ y')),
        hU_sub y' (Metric.mem_ball.mpr hxy)⟩

/-- Equivalence between `IsTotallyBoundedCover (MetricCover X)` and Mathlib's
`TotallyBounded (Set.univ : Set X)`. -/
theorem MetricCover.isTotallyBoundedCover_iff_totallyBounded_univ {X : Type u}
    [PseudoMetricSpace X] :
    IsTotallyBoundedCover (MetricCover X) ↔ TotallyBounded (Set.univ : Set X) :=
  (isTotallyBoundedCover_cover_congr (CoverSpace.ofPseudoMetric_eq_ofUniformSpace X)).trans
    (UniformCover.isTotallyBoundedCover_iff_totallyBounded_univ (X := X))

/-- For any nonempty subset `S` of a uniform space `X`, the subspace cover structure induced from
`CoverSpace.ofUniformSpace X` coincides with `CoverSpace.ofUniformSpace S`. -/
theorem CoverSpace.induced_subtypeVal_ofUniformSpace_eq {X : Type u} [UniformSpace X]
    {S : Set X} (hS : S.Nonempty) :
    CoverSpace.induced (Subtype.val : S → X) (CoverSpace.ofUniformSpace X) =
      CoverSpace.ofUniformSpace S := by
  have _ : Nonempty S := hS.to_subtype
  symm
  refine (@isCoverEmbedding_iff_eq_coverSpace_induced S X
    (CoverSpace.ofUniformSpace S) (CoverSpace.ofUniformSpace X) Subtype.val).mp ?_
  let pS := (CoverSpace.ofUniformSpace S).toPrecoverSpace
  let pX := (CoverSpace.ofUniformSpace X).toPrecoverSpace
  have hf_map : @IsCoverMap S X pS pX Subtype.val := by
    refine @isCoverMap_of_subbase S X pS pX
      (UniformCoverStructure.ofUniformSpace X).uniformCovers rfl Subtype.val ?_
    rintro D ⟨d, hd, href⟩
    have hd_sub : (fun q : S × S ↦ (q.1.1, q.2.1)) ⁻¹' d ∈ 𝓤 S := by
      rw [uniformity_subtype]; exact mem_comap.mpr ⟨d, hd, Subset.rfl⟩
    refine PrecoverClosure.of_mem ⟨_, hd_sub, refines_iff.mpr ?_⟩
    rintro _ ⟨y, rfl⟩
    obtain ⟨V, hVD, hVsub⟩ := refines_iff.mp href _ (mem_range_self y.1)
    exact ⟨Subtype.val ⁻¹' V, mem_image_of_mem _ hVD, fun _ hz ↦ hVsub hz⟩
  refine @isCoverEmbedding_of_subbase S X pS pX
    (UniformCoverStructure.ofUniformSpace S).uniformCovers rfl Subtype.val hf_map ?_
  rintro C ⟨s', hs', href⟩
  rw [uniformity_subtype] at hs'
  obtain ⟨d, hd, hds'⟩ := mem_comap.mp hs'
  obtain ⟨t, ht, htsymm, htt⟩ := comp_symm_mem_uniformity_sets hd
  refine PrecoverClosure.of_mem ⟨t, ht, refines_iff.mpr ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hne : ((Subtype.val : S → X) ⁻¹' {z : X | (x, z) ∈ t}).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨U, hUC, hUsub⟩ := refines_iff.mp href _ (mem_range_self y₀)
    exact ⟨{z : X | (x, z) ∈ t},
      ⟨U, hUC, fun y hy ↦ hUsub (hds' (htt ⟨x, htsymm.symm x y₀ hy₀, hy⟩))⟩, Subset.rfl⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    obtain ⟨y₀⟩ := ‹Nonempty S›
    obtain ⟨U, hUC, -⟩ := refines_iff.mp href _ (mem_range_self y₀)
    exact ⟨{z : X | (x, z) ∈ t}, ⟨U, hUC, hne ▸ empty_subset U⟩, Subset.rfl⟩

/-- For any nonempty subset `S` of a (pseudo)metric space `X`, the subspace cover structure
induced from `CoverSpace.ofPseudoMetric X` coincides with `CoverSpace.ofPseudoMetric S`. -/
theorem CoverSpace.induced_subtypeVal_ofPseudoMetric_eq {X : Type u} [PseudoMetricSpace X]
    {S : Set X} (hS : S.Nonempty) :
    CoverSpace.induced (Subtype.val : S → X) (CoverSpace.ofPseudoMetric X) =
      CoverSpace.ofPseudoMetric S := by
  rw [CoverSpace.ofPseudoMetric_eq_ofUniformSpace X,
    CoverSpace.ofPseudoMetric_eq_ofUniformSpace S]
  exact CoverSpace.induced_subtypeVal_ofUniformSpace_eq hS

private theorem isUniformInducing_subtypeVal {X : Type u} [UniformSpace X] (S : Set X) :
    IsUniformInducing (Subtype.val : S → X) := ⟨uniformity_subtype.symm⟩

/-- For any subset `S` of `UniformCover X`, the subspace `S` is a totally bounded cover space if
and only if `S` is `TotallyBounded`. -/
theorem UniformCover.isTotallyBoundedCover_subtype_iff_totallyBounded {X : Type u}
    [UniformSpace X] {S : Set (UniformCover X)} : IsTotallyBoundedCover S ↔ TotallyBounded S := by
  rcases eq_empty_or_nonempty S with rfl | hS
  · exact ⟨fun _ ↦ totallyBounded_empty, fun _ ↦ inferInstance⟩
  · refine (isTotallyBoundedCover_cover_congr
      (CoverSpace.induced_subtypeVal_ofUniformSpace_eq hS)).trans ?_
    refine (UniformCover.isTotallyBoundedCover_iff_totallyBounded_univ (X := S)).trans ?_
    simpa only [image_univ, Subtype.range_coe_subtype, ofPred_mem_eq] using
      (totallyBounded_image_iff (isUniformInducing_subtypeVal S) (s := Set.univ)).symm

/-- For any subset `S` of a (pseudo)metric space `X`, `MetricCover S` is totally bounded if and
only if `S` is `TotallyBounded` in `X`. -/
theorem MetricCover.isTotallyBoundedCover_set_iff_totallyBounded {X : Type u}
    [PseudoMetricSpace X] {S : Set X} :
    IsTotallyBoundedCover (MetricCover S) ↔ TotallyBounded S := by
  rw [MetricCover.isTotallyBoundedCover_iff_totallyBounded_univ]
  simpa only [image_univ, Subtype.range_coe_subtype, ofPred_mem_eq] using
    (totallyBounded_image_iff (isUniformInducing_subtypeVal S) (s := Set.univ)).symm

/-- For any subset `S` of `MetricCover X`, the induced subspace `S` is totally bounded if and only
if `S` is `TotallyBounded`. -/
theorem MetricCover.isTotallyBoundedCover_subtype_iff_totallyBounded {X : Type u}
    [PseudoMetricSpace X] {S : Set (MetricCover X)} :
    IsTotallyBoundedCover S ↔ TotallyBounded S := by
  rcases eq_empty_or_nonempty S with rfl | hS
  · exact ⟨fun _ ↦ totallyBounded_empty, fun _ ↦ inferInstance⟩
  · exact (isTotallyBoundedCover_cover_congr
      (CoverSpace.induced_subtypeVal_ofPseudoMetric_eq hS)).trans
      (MetricCover.isTotallyBoundedCover_set_iff_totallyBounded (X := MetricCover X) (S := S))

/-- Equivalence between total boundedness of the subspace `S : Set (MetricCover X)` and total
boundedness of `MetricCover S`. -/
theorem MetricCover.isTotallyBoundedCover_subtype_iff_metricCover {X : Type u}
    [PseudoMetricSpace X] {S : Set (MetricCover X)} :
    IsTotallyBoundedCover S ↔ IsTotallyBoundedCover (MetricCover S) := by
  rw [MetricCover.isTotallyBoundedCover_subtype_iff_totallyBounded,
    MetricCover.isTotallyBoundedCover_set_iff_totallyBounded]

instance (X : Type u) [PseudoMetricSpace X] [p : ProperSpace X] : ProperSpace (MetricCover X) := p

/-- In a proper (pseudo)metric space, a subset `S` is totally bounded as a cover subspace if and
only if it is metric-bounded. -/
theorem MetricCover.isTotallyBoundedCover_subtype_iff_isBounded {X : Type u}
    [PseudoMetricSpace X] [ProperSpace X] {S : Set (MetricCover X)} :
    IsTotallyBoundedCover S ↔ Bornology.IsBounded S := by
  rw [MetricCover.isTotallyBoundedCover_subtype_iff_totallyBounded]
  exact ⟨TotallyBounded.isBounded, fun hS ↦ hS.isCompact_closure.totallyBounded.subset
    subset_closure⟩

/-- `MetricCover S` form of `MetricCover.isTotallyBoundedCover_subtype_iff_isBounded` in a proper
(pseudo)metric space. -/
theorem MetricCover.isTotallyBoundedCover_set_iff_isBounded {X : Type u}
    [PseudoMetricSpace X] [ProperSpace X] {S : Set X} :
    IsTotallyBoundedCover (MetricCover S) ↔ Bornology.IsBounded S :=
  (MetricCover.isTotallyBoundedCover_subtype_iff_metricCover (X := X) (S := S)).symm.trans
    (MetricCover.isTotallyBoundedCover_subtype_iff_isBounded (X := X) (S := S))

/-- A subset of `EuclideanSpace ℝ (Fin n)` is totally bounded as a cover space if and only if it
is bounded. -/
theorem isTotallyBoundedCover_euclideanSpace_subtype_iff_isBounded {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} : IsTotallyBoundedCover S ↔ Bornology.IsBounded S :=
  MetricCover.isTotallyBoundedCover_subtype_iff_isBounded (X := EuclideanSpace ℝ (Fin n)) (S := S)

/-- A subset of `ℝ` is totally bounded as a cover space if and only if it is bounded. -/
theorem isTotallyBoundedCover_real_subtype_iff_isBounded {S : Set ℝ} :
    IsTotallyBoundedCover S ↔ Bornology.IsBounded S :=
  MetricCover.isTotallyBoundedCover_subtype_iff_isBounded (X := ℝ) (S := S)

/-! ### Tychonoff's theorem and topological compactness bridge (lines 2327–2345) -/

/-- Arbitrary indexed products of totally bounded precover spaces are totally bounded. -/
theorem isTotallyBoundedCover_pi {ι : Type u} {X : ι → Type v} [∀ i, PrecoverSpace (X i)]
    [∀ i, IsTotallyBoundedCover (X i)] : IsTotallyBoundedCover (∀ i, X i) := by
  classical
  refine (isTotallyBoundedCover_iff_of_subbase (cauchyCovers_pi_eq_precoverClosure X)).mpr ?_
  rintro E ⟨_, ⟨i, rfl⟩, C, hC, rfl⟩
  obtain ⟨F, hFC, hFcov⟩ := hC.exists_finset_subcover
  let pre : Set (X i) → Set (∀ j, X j) := fun U ↦ (fun x : ∀ j, X j ↦ x i) ⁻¹' U
  refine ⟨F.image pre, ?_, isSetCover_iff.mpr fun x ↦ ?_⟩
  · rw [Finset.coe_image]; rintro _ ⟨U, hUF, rfl⟩; exact mem_image_of_mem pre (hFC hUF)
  · obtain ⟨U, hUF, hxi⟩ := isSetCover_iff.mp hFcov (x i)
    exact ⟨pre U, Finset.mem_coe.mpr (Finset.mem_image_of_mem pre (Finset.mem_coe.mp hUF)), hxi⟩

instance instIsTotallyBoundedCoverPiPrecover {ι : Type u} {X : ι → Type v}
    [∀ i, PrecoverSpace (X i)] [∀ i, IsTotallyBoundedCover (X i)] :
    IsTotallyBoundedCover (∀ i, X i) := isTotallyBoundedCover_pi

instance instIsTotallyBoundedCoverPi {ι : Type u} {X : ι → Type v}
    [∀ i, CoverSpace (X i)] [∀ i, IsTotallyBoundedCover (X i)] :
    IsTotallyBoundedCover (∀ i, X i) := isTotallyBoundedCover_pi

/-- Binary products of totally bounded precover spaces are totally bounded. -/
theorem isTotallyBoundedCover_prod {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] [IsTotallyBoundedCover X] [IsTotallyBoundedCover Y] :
    IsTotallyBoundedCover (X × Y) := by
  classical
  refine (isTotallyBoundedCover_iff_of_subbase (cauchyCovers_prod_eq_precoverClosure X Y)).mpr ?_
  rintro E (⟨C, hC, rfl⟩ | ⟨D, hD, rfl⟩)
  · obtain ⟨F, hFC, hFcov⟩ := hC.exists_finset_subcover
    let pre : Set X → Set (X × Y) := fun U ↦ Prod.fst ⁻¹' U
    refine ⟨F.image pre, ?_, isSetCover_iff.mpr fun p ↦ ?_⟩
    · rw [Finset.coe_image]; rintro _ ⟨U, hUF, rfl⟩; exact mem_image_of_mem pre (hFC hUF)
    · obtain ⟨U, hUF, hp₁⟩ := isSetCover_iff.mp hFcov p.1
      exact ⟨pre U, Finset.mem_coe.mpr (Finset.mem_image_of_mem pre (Finset.mem_coe.mp hUF)), hp₁⟩
  · obtain ⟨F, hFD, hFcov⟩ := hD.exists_finset_subcover
    let pre : Set Y → Set (X × Y) := fun V ↦ Prod.snd ⁻¹' V
    refine ⟨F.image pre, ?_, isSetCover_iff.mpr fun p ↦ ?_⟩
    · rw [Finset.coe_image]; rintro _ ⟨V, hVF, rfl⟩; exact mem_image_of_mem pre (hFD hVF)
    · obtain ⟨V, hVF, hp₂⟩ := isSetCover_iff.mp hFcov p.2
      exact ⟨pre V, Finset.mem_coe.mpr (Finset.mem_image_of_mem pre (Finset.mem_coe.mp hVF)), hp₂⟩

instance instIsTotallyBoundedCoverProd {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] [IsTotallyBoundedCover X] [IsTotallyBoundedCover Y] :
    IsTotallyBoundedCover (X × Y) := isTotallyBoundedCover_prod

/-- Tychonoff's theorem for cover spaces: an arbitrary product of compact cover spaces is
compact. -/
instance instIsCompactCoverPi {ι : Type u} {X : ι → Type v}
    [∀ i, CoverSpace (X i)] [∀ i, IsCompactCover (X i)] : IsCompactCover (∀ i, X i) where

/-- Binary products of compact cover spaces are compact. -/
instance instIsCompactCoverProd {X : Type u} {Y : Type v}
    [CoverSpace X] [CoverSpace Y] [IsCompactCover X] [IsCompactCover Y] :
    IsCompactCover (X × Y) where

/-- Every ultrafilter on a totally bounded precover space is a Cauchy filter. -/
theorem Ultrafilter.isCauchyFilter_of_isTotallyBoundedCover {X : Type u} [PrecoverSpace X]
    [IsTotallyBoundedCover X] (U : Ultrafilter X) : IsCauchyFilter (U : Filter X) := by
  refine isCauchyFilter_iff.mpr ⟨isProperFilter_iff_neBot.mpr U.neBot, fun C hC ↦ ?_⟩
  obtain ⟨F, hFC, hFcov⟩ := hC.exists_finset_subcover
  rw [isSetCover_def, sUnion_eq_biUnion] at hFcov
  have huniv : (⋃ s ∈ (F : Set (Set X)), s) ∈ (U : Filter X) := hFcov.symm ▸ univ_mem
  obtain ⟨s, hsF, hsU⟩ := (Ultrafilter.finite_biUnion_mem_iff F.finite_toSet).mp huniv
  exact ⟨s, hFC hsF, hsU⟩

/-- The induced topological space `CoverTop X` of any compact cover space `X` is compact. -/
theorem IsCompactCover.compactSpace_coverTop {X : Type u} [CoverSpace X] [IsCompactCover X] :
    CompactSpace (CoverTop X) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds'.mpr fun U _ ↦ ?_⟩
  let U' : Ultrafilter X := U
  have hU : IsCauchyFilter (U' : Filter X) :=
    Ultrafilter.isCauchyFilter_of_isTotallyBoundedCover U'
  let x : X := cauchyFilterLim hU
  refine ⟨x, mem_univ x, fun V hV ↦ ?_⟩
  exact coverNhdsFilter_cauchyFilterLim_sets_subset hU
    (mem_coverNhdsFilter_iff.mpr (CoverTop.mem_nhds_iff.mp hV))

instance {X : Type u} [CoverSpace X] [IsCompactCover X] : CompactSpace (CoverTop X) :=
  IsCompactCover.compactSpace_coverTop

/-- Any cover space whose induced topological space `CoverTop X` is compact is totally bounded. -/
theorem isTotallyBoundedCover_of_compactSpace_coverTop {X : Type u} [CoverSpace X]
    (hcomp : CompactSpace (CoverTop X)) : IsTotallyBoundedCover X := by
  classical
  refine isTotallyBoundedCover_iff.mpr fun C hC ↦ ?_
  have hopen : ∀ U : C, @IsOpen (CoverTop X) _ (coverInterior U.1) :=
    fun U ↦ @isOpen_interior (CoverTop X) _ U.1
  have hcov : (Set.univ : Set (CoverTop X)) ⊆ ⋃ U : C, coverInterior U.1 := fun x _ ↦ by
    obtain ⟨O, ⟨U, hUC, rfl⟩, hxO⟩ := hC.coverInterior_image.exists_mem x
    exact mem_iUnion.mpr ⟨⟨U, hUC⟩, hxO⟩
  obtain ⟨t, htcov⟩ :=
    (@isCompact_univ (CoverTop X) _ hcomp).elim_finite_subcover (fun U : C ↦ coverInterior U.1)
      hopen hcov
  refine ⟨t.image Subtype.val, ?_, isSetCover_iff.mpr fun x ↦ ?_⟩
  · rw [Finset.coe_image]; rintro _ ⟨u, -, rfl⟩; exact u.2
  · obtain ⟨u, hxO'⟩ := mem_iUnion.mp (htcov (mem_univ x))
    obtain ⟨hu, hxO⟩ := mem_iUnion.mp hxO'
    exact ⟨u.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hu),
      (mem_coverInterior_iff.mp hxO).mem⟩

/-- A cover space `X` is compact if and only if its induced topological space `CoverTop X` is
compact and Hausdorff. -/
theorem isCompactCover_iff_compactSpace_and_t2Space_coverTop {X : Type u} [CoverSpace X] :
    IsCompactCover X ↔ CompactSpace (CoverTop X) ∧ T2Space (CoverTop X) := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨hcomp, ht2⟩ ↦ ?_⟩
  have hsep : IsSeparatedCover X := isSeparatedCover_iff_t2Space_coverTop.mpr ht2
  have htb : IsTotallyBoundedCover X := isTotallyBoundedCover_of_compactSpace_coverTop hcomp
  refine isCompactCover_iff.mpr ⟨isCompleteCover_iff.mpr ⟨hsep, fun F hF ↦ ?_⟩, htb⟩
  let FT : Filter (CoverTop X) := F
  have _ : FT.NeBot := hF.neBot
  obtain ⟨x, -, hxcl⟩ := (@isCompact_univ (CoverTop X) _ hcomp).exists_clusterPt
    (le_principal_iff.mpr univ_mem : FT ≤ 𝓟 Set.univ)
  refine ⟨x, cauchyFilterEquiv_iff.mpr fun C hC ↦ ?_⟩
  obtain ⟨W, ⟨U, hUC, hWU⟩, hWF⟩ := hF.exists_mem_of_isCauchyCover hC.ratherBelow
  have hlim : IsCoverLimitPt W x := fun N hNx ↦ by
    have hmem : N ∩ W ∈ @nhds (CoverTop X) _ x ⊓ FT :=
      inter_mem_inf (CoverTop.mem_nhds_iff.mpr hNx) hWF
    exact (setsOverlap_def N W).symm ▸ hxcl.neBot.nonempty_of_mem hmem
  exact ⟨U, hUC, mem_of_superset hWF hWU.subset,
    mem_coverNhdsFilter_iff.mpr (hWU.isCoverNhds_of_isCoverLimitPt hlim)⟩

/-- In a separated cover space `X`, cover compactness coincides with topological compactness of
`CoverTop X`. -/
theorem isCompactCover_iff_compactSpace_coverTop_of_isSeparatedCover {X : Type u}
    [CoverSpace X] [IsSeparatedCover X] : IsCompactCover X ↔ CompactSpace (CoverTop X) := by
  rw [isCompactCover_iff_compactSpace_and_t2Space_coverTop]
  exact ⟨And.left, fun h ↦ ⟨h, inferInstance⟩⟩

/-- In a complete cover space `X`, cover compactness coincides with topological compactness of
`CoverTop X`. -/
theorem isCompactCover_iff_compactSpace_coverTop {X : Type u} [CoverSpace X] [IsCompleteCover X] :
    IsCompactCover X ↔ CompactSpace (CoverTop X) :=
  isCompactCover_iff_compactSpace_coverTop_of_isSeparatedCover

/-! ### Transferred bases, local characterization of Cauchy covers, and locally uniform maps -/

/-- Transfer (pullback) of a `PrecoverBase` `B` on `X` along a function `f : Z → X`. -/
@[expose] def PrecoverBase.induced {Z : Type v} {X : Type u} (f : Z → X) (B : PrecoverBase X) :
    PrecoverBase Z where
  covers := {D : Set (Set Z) | {V : Set X | ∃ W ∈ D, f ⁻¹' V ⊆ W} ∈ B}
  isSetCover_of_mem D hD := isSetCover_iff.mpr fun z ↦ by
    obtain ⟨V, ⟨W, hWD, hVW⟩, hfz⟩ := isSetCover_iff.mp (B.isSetCover_of_mem hD) (f z)
    exact ⟨W, hWD, hVW hfz⟩
  univ_singleton_mem :=
    B.mem_of_refines B.univ_singleton_mem fun _ hU ↦
      ⟨Set.univ, ⟨Set.univ, rfl, subset_univ _⟩, (mem_singleton_iff.mp hU).le⟩
  mem_of_refines D₁ D₂ hD₁ h₁₂ :=
    B.mem_of_refines hD₁ fun V ⟨W₁, hW₁, hVW₁⟩ ↦
      let ⟨W₂, hW₂, hW₁₂⟩ := refines_iff.mp h₁₂ W₁ hW₁
      ⟨V, ⟨W₂, hW₂, hVW₁.trans hW₁₂⟩, Subset.rfl⟩
  inter_mem_of_mem D₁ D₂ hD₁ hD₂ := by
    refine B.mem_of_refines (B.inter_mem_of_mem hD₁ hD₂) ?_
    rintro _ ⟨V₁, ⟨W₁, hW₁, hVW₁⟩, V₂, ⟨W₂, hW₂, hVW₂⟩, rfl⟩
    exact ⟨V₁ ∩ V₂, ⟨W₁ ∩ W₂, ⟨W₁, hW₁, W₂, hW₂, rfl⟩,
      inter_subset_inter hVW₁ hVW₂⟩, Subset.rfl⟩

/-- Membership characterization for `PrecoverBase.induced`. -/
theorem PrecoverBase.mem_induced_iff {Z : Type v} {X : Type u} {f : Z → X}
    {B : PrecoverBase X} {D : Set (Set Z)} :
    D ∈ B.induced f ↔ {V : Set X | ∃ W ∈ D, f ⁻¹' V ⊆ W} ∈ B := Iff.rfl

/-- `covers`-set membership characterization for `PrecoverBase.induced`. -/
@[simp, grind =]
theorem PrecoverBase.mem_induced_covers_iff {Z : Type v} {X : Type u} {f : Z → X}
    {B : PrecoverBase X} {D : Set (Set Z)} :
    D ∈ (B.induced f).covers ↔ {V : Set X | ∃ W ∈ D, f ⁻¹' V ⊆ W} ∈ B.covers := Iff.rfl

private theorem preimage_image_mem_precoverClosure_induced {Z : Type v} {X : Type u}
    (f : Z → X) (B : PrecoverBase X) {C : Set (Set X)} (hC : C ∈ precoverClosure B.covers) :
    ((fun V : Set X ↦ f ⁻¹' V) '' C) ∈ precoverClosure (B.induced f).covers := by
  rw [mem_precoverClosure_iff] at hC ⊢
  induction hC with
  | @of_mem C' hCB =>
    exact PrecoverClosure.of_mem <| B.mem_of_refines hCB fun V hVC ↦
      ⟨V, ⟨f ⁻¹' V, mem_image_of_mem _ hVC, Subset.rfl⟩, Subset.rfl⟩
  | univ_singleton =>
    simpa only [image_singleton, preimage_univ] using PrecoverClosure.univ_singleton
  | of_refines _ h₁₂ ih =>
    refine PrecoverClosure.of_refines ih (refines_iff.mpr ?_)
    rintro _ ⟨V₁, hV₁, rfl⟩
    obtain ⟨V₂, hV₂, hsub⟩ := refines_iff.mp h₁₂ V₁ hV₁
    exact ⟨f ⁻¹' V₂, mem_image_of_mem _ hV₂, preimage_mono hsub⟩
  | @inter C₁ E _ _ ihC₁ ihE =>
    let E' : Set Z → Set (Set Z) := fun W₁ ↦
      {W : Set Z | ∃ V₁ ∈ C₁, ∃ V₂ ∈ E V₁, W₁ ⊆ f ⁻¹' V₁ ∧ W = f ⁻¹' V₂}
    have hE' : ∀ W₁ ∈ (fun V : Set X ↦ f ⁻¹' V) '' C₁,
        PrecoverClosure (B.induced f).covers (E' W₁) := by
      rintro _ ⟨V₁, hV₁, rfl⟩
      refine PrecoverClosure.of_refines (ihE V₁ hV₁) (refines_iff.mpr ?_)
      rintro _ ⟨V₂, hV₂, rfl⟩
      exact ⟨f ⁻¹' V₂, ⟨V₁, hV₁, V₂, hV₂, Subset.rfl, rfl⟩, Subset.rfl⟩
    refine PrecoverClosure.of_refines (PrecoverClosure.inter E' ihC₁ hE') (refines_iff.mpr ?_)
    rintro _ ⟨W₁, -, _, ⟨V₁, hV₁, V₂, hV₂, hW₁V₁, rfl⟩, rfl⟩
    exact ⟨f ⁻¹' (V₁ ∩ V₂), mem_image_of_mem _ ⟨V₁, hV₁, V₂, hV₂, rfl⟩,
      inter_subset_inter_left (f ⁻¹' V₂) hW₁V₁⟩

/-- If `B` is a base generating the Cauchy covers of `X`, then `B.induced f` generates the Cauchy
covers of `PrecoverSpace.induced f`. -/
theorem PrecoverBase.induced_cauchyCovers_eq {Z : Type v} {X : Type u} [instX : PrecoverSpace X]
    (f : Z → X) {B : PrecoverBase X} (hB_eq : instX.cauchyCovers = precoverClosure B.covers) :
    (PrecoverSpace.induced f instX).cauchyCovers = precoverClosure (B.induced f).covers := by
  apply Subset.antisymm
  · intro D hD
    have hC : {V : Set X | ∃ W ∈ D, f ⁻¹' V ⊆ W} ∈ precoverClosure B.covers := by
      rw [← hB_eq, mem_cauchyCovers_iff]
      exact (PrecoverSpace.mem_induced_cauchyCovers_iff f instX).mp hD
    refine PrecoverClosure.of_refines (preimage_image_mem_precoverClosure_induced f B hC)
      (refines_iff.mpr ?_)
    rintro _ ⟨V, ⟨W, hWD, hVW⟩, rfl⟩
    exact ⟨W, hWD, hVW⟩
  · refine precoverClosure_subset_cauchyCovers (PrecoverSpace.induced f instX) fun D hD ↦ ?_
    rw [PrecoverSpace.mem_induced_cauchyCovers_iff, ← mem_cauchyCovers_iff, hB_eq]
    exact subset_precoverClosure B.covers (PrecoverBase.mem_iff.mp hD)

/-- Transferring a strongly regular `PrecoverBase` along any function yields a strongly regular
`PrecoverBase`. -/
theorem PrecoverBase.IsStronglyRegular.induced {Z : Type v} {X : Type u} (f : Z → X)
    {B : PrecoverBase X} (hB : B.IsStronglyRegular) : (B.induced f).IsStronglyRegular := by
  rw [PrecoverBase.isStronglyRegular_iff]
  intro D hD
  have hshr := PrecoverBase.isStronglyRegular_iff.mp hB _ (PrecoverBase.mem_induced_iff.mp hD)
  refine PrecoverClosure.of_refines (preimage_image_mem_precoverClosure_induced f B hshr)
    (refines_iff.mpr ?_)
  rintro _ ⟨V', ⟨V, ⟨W, hWD, hVW⟩, hV'V⟩, rfl⟩
  refine ⟨f ⁻¹' V', ⟨W, hWD, ?_⟩, Subset.rfl⟩
  rw [PrecoverBase.stronglyRatherBelow_iff, PrecoverBase.mem_induced_iff]
  refine B.mem_of_refines (PrecoverBase.stronglyRatherBelow_iff.mp hV'V) (refines_iff.mpr ?_)
  rintro A (rfl | hAV)
  · exact ⟨V'ᶜ, ⟨(f ⁻¹' V')ᶜ, Or.inl rfl, Subset.rfl⟩, Subset.rfl⟩
  · rw [mem_singleton_iff.mp hAV]; exact ⟨V, ⟨W, Or.inr rfl, hVW⟩, Subset.rfl⟩

/-- Local characterization of Cauchy covers over a Cauchy cover by totally bounded inhabited sets:
if `X` has a strongly regular base `B` and `C` is a Cauchy cover of `X` whose members are nonempty
and totally bounded, then `E` is a Cauchy cover of `X` if and only if
`{V : Set X | ∃ W ∈ E, U ∩ V ⊆ W} ∈ B` for every `U ∈ C`. -/
theorem isCauchyCover_iff_forall_inter_mem_base {X : Type u} [CoverSpace X] {B : PrecoverBase X}
    (hB_eq : PrecoverSpace.cauchyCovers (X := X) = precoverClosure B.covers)
    (hB_sreg : B.IsStronglyRegular) {C : Set (Set X)} (hC : IsCauchyCover C)
    (hC_tb : ∀ U ∈ C, U.Nonempty ∧ IsTotallyBoundedCover U) {E : Set (Set X)} :
    IsCauchyCover E ↔ ∀ U ∈ C, {V : Set X | ∃ W ∈ E, U ∩ V ⊆ W} ∈ B := by
  constructor
  · intro hE U hUC
    obtain ⟨hUne, hUtb⟩ := hC_tb U hUC
    have _ : Nonempty U := hUne.to_subtype
    have _ : IsTotallyBoundedCover U := hUtb
    let BU : PrecoverBase U := B.induced (Subtype.val : U → X)
    have hEU_mem : ((fun W : Set X ↦ (Subtype.val : U → X) ⁻¹' W) '' E) ∈ BU :=
      (isCauchyCover_iff_mem_of_isTotallyBoundedCover
        (PrecoverBase.induced_cauchyCovers_eq (Subtype.val : U → X) hB_eq)
        (Or.inr ⟨PrecoverBase.isProper_of_nonempty BU,
          hB_sreg.induced (Subtype.val : U → X)⟩)).mp (isCoverMap_subtypeVal hE)
    refine B.mem_of_refines (PrecoverBase.mem_induced_iff.mp hEU_mem) (refines_iff.mpr ?_)
    rintro V ⟨_, ⟨W, hWE, rfl⟩, hsub⟩
    exact ⟨V, ⟨W, hWE, fun x ⟨hxU, hxV⟩ ↦
      hsub (show (⟨x, hxU⟩ : U) ∈ (Subtype.val : U → X) ⁻¹' V from hxV)⟩, Subset.rfl⟩
  · intro h
    have hD : ∀ U ∈ C, IsCauchyCover {V : Set X | ∃ W ∈ E, U ∩ V ⊆ W} := fun U hUC ↦ by
      rw [← mem_cauchyCovers_iff, hB_eq]; exact subset_precoverClosure B.covers (h U hUC)
    refine (hC.inter_dep hD).of_refines (refines_iff.mpr ?_)
    rintro _ ⟨U, -, V, ⟨W, hWE, hUVW⟩, rfl⟩
    exact ⟨W, hWE, hUVW⟩

/-- Ball-intersection characterization of Cauchy covers on a (pseudo)metric space in which bounded
sets are totally bounded: for any `δ₁ > 0`, a collection `E` is a Cauchy cover of `MetricCover X`
if and only if for every `x₁ : X` there exists `δ₂ > 0` such that for every `x₂ : X` there exists
`W ∈ E` with `Metric.ball x₁ δ₁ ∩ Metric.ball x₂ δ₂ ⊆ W`. -/
theorem MetricCover.isCauchyCover_iff_ball_inter {X : Type u} [PseudoMetricSpace X]
    (hbdd : ∀ s : Set X, Bornology.IsBounded s → IsTotallyBoundedCover (MetricCover s))
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) {E : Set (Set (MetricCover X))} :
    IsCauchyCover E ↔ ∀ x₁ : X, ∃ δ₂ > (0 : ℝ), ∀ x₂ : X, ∃ W ∈ E,
      Metric.ball x₁ δ₁ ∩ Metric.ball x₂ δ₂ ⊆ W := by
  let B : PrecoverBase (MetricCover X) :=
    (UniformCoverStructure.ofPseudoMetricSpace (MetricCover X)).toPrecoverBase
  let C : Set (Set (MetricCover X)) := Set.range fun x₁ : X ↦ Metric.ball x₁ δ₁
  have hC : IsCauchyCover C := PrecoverClosure.of_mem ⟨δ₁, hδ₁, Refines.refl C⟩
  have hC_tb : ∀ U ∈ C, U.Nonempty ∧ IsTotallyBoundedCover U := by
    rintro _ ⟨x₁, rfl⟩
    exact ⟨⟨x₁, Metric.mem_ball_self hδ₁⟩,
      (MetricCover.isTotallyBoundedCover_subtype_iff_metricCover (X := X)
        (S := Metric.ball x₁ δ₁)).mpr (hbdd _ Metric.isBounded_ball)⟩
  rw [isCauchyCover_iff_forall_inter_mem_base (X := MetricCover X) (B := B) rfl
    (UniformCoverStructure.isStronglyRegular_toPrecoverBase_ofPseudoMetricSpace _) hC hC_tb]
  constructor
  · intro h x₁
    obtain ⟨δ₂, hδ₂, href⟩ := h (Metric.ball x₁ δ₁) (mem_range_self x₁)
    refine ⟨δ₂, hδ₂, fun x₂ ↦ ?_⟩
    obtain ⟨V, ⟨W, hWE, hVW⟩, hball⟩ := refines_iff.mp href _ (mem_range_self x₂)
    exact ⟨W, hWE, (inter_subset_inter_right _ hball).trans hVW⟩
  · rintro h _ ⟨x₁, rfl⟩
    obtain ⟨δ₂, hδ₂, hx₁⟩ := h x₁
    refine ⟨δ₂, hδ₂, refines_iff.mpr fun _ ⟨x₂, hx₂⟩ ↦ ?_⟩
    obtain ⟨W, hWE, hsub⟩ := hx₁ x₂
    exact ⟨Metric.ball x₂ δ₂, ⟨W, hWE, hsub⟩, hx₂.symm.subset⟩

/-- `ProperSpace` specialization of `MetricCover.isCauchyCover_iff_ball_inter`. -/
theorem MetricCover.isCauchyCover_iff_ball_inter_of_properSpace {X : Type u}
    [PseudoMetricSpace X] [ProperSpace X] {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    {E : Set (Set (MetricCover X))} :
    IsCauchyCover E ↔ ∀ x₁ : X, ∃ δ₂ > (0 : ℝ), ∀ x₂ : X, ∃ W ∈ E,
      Metric.ball x₁ δ₁ ∩ Metric.ball x₂ δ₂ ⊆ W :=
  MetricCover.isCauchyCover_iff_ball_inter
    (fun _ hs ↦ MetricCover.isTotallyBoundedCover_set_iff_isBounded.mpr hs) hδ₁

/-- If a cover space `X` admits a strongly regular base `B` such that the collection of nonempty
totally bounded subsets of `X` belongs to `B`, then a function `f : X → Y` into a precover space
`Y` is a cover map if and only if it is locally uniform relative to `B`. -/
theorem isCoverMap_iff_isLocallyUniform_of_totallyBounded_mem_base {X : Type u} {Y : Type v}
    [CoverSpace X] [PrecoverSpace Y] {B : PrecoverBase X}
    (hB_eq : PrecoverSpace.cauchyCovers (X := X) = precoverClosure B.covers)
    (hB_sreg : B.IsStronglyRegular)
    (hB_tb : {U : Set X | U.Nonempty ∧ IsTotallyBoundedCover U} ∈ B) {f : X → Y} :
    IsCoverMap f ↔ IsLocallyUniform B.covers f := by
  refine ⟨fun hf ↦ isLocallyUniform_iff.mpr fun E hE ↦ ?_,
    fun hf ↦ hf.isCoverMap_of_subbase hB_eq⟩
  let C : Set (Set X) := {U : Set X | U.Nonempty ∧ IsTotallyBoundedCover U}
  have hC : IsCauchyCover C := by
    rw [← mem_cauchyCovers_iff, hB_eq]; exact subset_precoverClosure B.covers hB_tb
  have hpre : ∀ U ∈ C, {V : Set X | ∃ W' ∈ (fun W : Set Y ↦ f ⁻¹' W) '' E, U ∩ V ⊆ W'} ∈ B :=
    (isCauchyCover_iff_forall_inter_mem_base hB_eq hB_sreg hC fun _ hU ↦ hU).mp (hf hE)
  refine ⟨C, hB_tb, fun U hUC ↦ B.mem_of_refines (hpre U hUC) (refines_iff.mpr ?_)⟩
  rintro V ⟨_, ⟨W, hWE, rfl⟩, hsub⟩; exact ⟨V, ⟨W, hWE, hsub⟩, Subset.rfl⟩

/-- On any (pseudo)metric space `X` in which every bounded nonempty subset is totally bounded, a
function `f : MetricCover X → Y` into a precover space `Y` is a cover map if and only if it is
locally uniform relative to the uniform covers of `X`. -/
theorem MetricCover.isCoverMap_iff_isLocallyUniform_of_isBounded_totallyBounded
    {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PrecoverSpace Y]
    (hbdd :
      ∀ s : Set X, Bornology.IsBounded s → s.Nonempty → IsTotallyBoundedCover (MetricCover s))
    {f : MetricCover X → Y} :
    IsCoverMap f ↔
      IsLocallyUniform (UniformCoverStructure.ofPseudoMetricSpace X).uniformCovers f := by
  let B : PrecoverBase (MetricCover X) :=
    (UniformCoverStructure.ofPseudoMetricSpace (MetricCover X)).toPrecoverBase
  have hB_tb : {U : Set (MetricCover X) | U.Nonempty ∧ IsTotallyBoundedCover U} ∈ B := by
    refine ⟨1, zero_lt_one, refines_iff.mpr fun _ ⟨x, hx⟩ ↦ ?_⟩
    have hne : (Metric.ball x (1 : ℝ)).Nonempty := ⟨x, Metric.mem_ball_self zero_lt_one⟩
    have htb : IsTotallyBoundedCover (Metric.ball x (1 : ℝ) : Set (MetricCover X)) :=
      (MetricCover.isTotallyBoundedCover_subtype_iff_metricCover (X := X)
        (S := Metric.ball x 1)).mpr (hbdd _ Metric.isBounded_ball hne)
    exact ⟨Metric.ball x 1, ⟨hne, htb⟩, hx.symm.subset⟩
  exact isCoverMap_iff_isLocallyUniform_of_totallyBounded_mem_base (X := MetricCover X) (Y := Y)
    (B := B) rfl (UniformCoverStructure.isStronglyRegular_toPrecoverBase_ofPseudoMetricSpace _)
    hB_tb

/-- In a proper (pseudo)metric space `X`, `f : MetricCover X → Y` is a cover map if and only if it
is locally uniform relative to the uniform covers of `X`. -/
theorem MetricCover.isCoverMap_iff_isLocallyUniform_of_properSpace
    {X : Type u} {Y : Type v} [PseudoMetricSpace X] [ProperSpace X] [PrecoverSpace Y]
    {f : MetricCover X → Y} :
    IsCoverMap f ↔
      IsLocallyUniform (UniformCoverStructure.ofPseudoMetricSpace X).uniformCovers f :=
  MetricCover.isCoverMap_iff_isLocallyUniform_of_isBounded_totallyBounded
    fun _ hs _ ↦ MetricCover.isTotallyBoundedCover_set_iff_isBounded.mpr hs

/-- When `X` is a (pseudo)metric space with bounded sets totally bounded and `Y` is a totally
bounded (pseudo)metric space, `f : MetricCover X → MetricCover Y` is a cover map if and only if it
satisfies the metric `ε`-`δ₁`-`δ₂` condition `IsMetricLocallyUniform f`. -/
theorem MetricCover.isCoverMap_iff_isMetricLocallyUniform
    {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hbdd :
      ∀ s : Set X, Bornology.IsBounded s → s.Nonempty → IsTotallyBoundedCover (MetricCover s))
    (hY : IsTotallyBoundedCover (MetricCover Y)) {f : MetricCover X → MetricCover Y} :
    IsCoverMap f ↔ IsMetricLocallyUniform f :=
  (MetricCover.isCoverMap_iff_isLocallyUniform_of_isBounded_totallyBounded hbdd).trans
    (isLocallyUniform_iff_isMetricLocallyUniform_of_isTotallyBoundedCover hY)

/-- A function `f : EuclideanSpace ℝ (Fin n) → Y` into a precover space `Y` is a cover map if and
only if it is locally uniform relative to the uniform covers of `EuclideanSpace ℝ (Fin n)`. -/
theorem isCoverMap_euclideanSpace_iff_isLocallyUniform {n : ℕ} {Y : Type v} [PrecoverSpace Y]
    {f : EuclideanSpace ℝ (Fin n) → Y} :
    IsCoverMap f ↔ IsLocallyUniform
      (UniformCoverStructure.ofPseudoMetricSpace (EuclideanSpace ℝ (Fin n))).uniformCovers f :=
  MetricCover.isCoverMap_iff_isLocallyUniform_of_properSpace (X := EuclideanSpace ℝ (Fin n))

/-- A function `f : ℝ → Y` into a precover space `Y` is a cover map if and only if it is locally
uniform relative to the uniform covers of `ℝ`. -/
theorem isCoverMap_real_iff_isLocallyUniform {Y : Type v} [PrecoverSpace Y] {f : ℝ → Y} :
    IsCoverMap f ↔
      IsLocallyUniform (UniformCoverStructure.ofPseudoMetricSpace ℝ).uniformCovers f :=
  MetricCover.isCoverMap_iff_isLocallyUniform_of_properSpace (X := ℝ)

private theorem isometry_ratCast : Isometry (Rat.cast : ℚ → ℝ) :=
  Isometry.of_dist_eq fun q₁ q₂ ↦ (Real.dist_eq (q₁ : ℝ) (q₂ : ℝ)).trans (Rat.dist_eq q₁ q₂).symm

/-- Every bounded subset of `ℚ` is totally bounded (via the isometric embedding into `ℝ`), so a
function `f : ℚ → Y` into a precover space `Y` is also a cover map if and only if it is locally
uniform relative to the uniform covers of `ℚ`. -/
theorem isCoverMap_rat_iff_isLocallyUniform {Y : Type v} [PrecoverSpace Y] {f : ℚ → Y} :
    IsCoverMap f ↔
      IsLocallyUniform (UniformCoverStructure.ofPseudoMetricSpace ℚ).uniformCovers f := by
  refine MetricCover.isCoverMap_iff_isLocallyUniform_of_isBounded_totallyBounded (X := ℚ)
    fun s hs _ ↦ MetricCover.isTotallyBoundedCover_set_iff_totallyBounded.mpr ?_
  have himg : Bornology.IsBounded ((Rat.cast : ℚ → ℝ) '' s) := by
    obtain ⟨r, hr⟩ := Metric.isBounded_iff.mp hs
    refine Metric.isBounded_iff.mpr ⟨r, ?_⟩
    rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
    exact (isometry_ratCast.dist_eq q₁ q₂).le.trans (hr hq₁ hq₂)
  exact (totallyBounded_image_iff isometry_ratCast.isUniformInducing).mp
    (himg.isCompact_closure.totallyBounded.subset subset_closure)

/-- Sharpness of the bounded-sets-totally-bounded hypothesis: on `MetricCover (ℕ →ᵇ ℝ)`, the
identity map is a cover map that is not locally uniform relative to the uniform covers. -/
theorem exists_metricSpace_isCoverMap_and_not_isLocallyUniform :
    IsCoverMap (id : MetricCover (ℕ →ᵇ ℝ) → MetricCover (ℕ →ᵇ ℝ)) ∧
      ¬ IsLocallyUniform
        (UniformCoverStructure.ofPseudoMetricSpace (MetricCover (ℕ →ᵇ ℝ))).uniformCovers
        (id : MetricCover (ℕ →ᵇ ℝ) → MetricCover (ℕ →ᵇ ℝ)) :=
  ⟨isCoverMap_id _, not_isLocallyUniform_id_metricCover_boundedContinuousFunction_nat_real⟩

/-! ### Closed subspaces, compact subspaces, and Heine–Borel (`\label{cor:closed-compact}`) -/

/-- Every subspace of a separated cover space is separated. -/
instance {X : Type u} [CoverSpace X] [IsSeparatedCover X] (S : Set X) : IsSeparatedCover S :=
  isSeparatedCover_of_injective_isCauchyMap Subtype.val_injective
    isCoverMap_subtypeVal.isCauchyMap

/-- A subspace `S` of a complete cover space `X` is complete if and only if it is closed in
`X`. -/
theorem isCompleteCover_subtype_iff_isCoverClosed {X : Type u} [CoverSpace X] [IsCompleteCover X]
    {S : Set X} : IsCompleteCover S ↔ IsCoverClosed S := by
  constructor
  · intro _
    rw [isCoverClosed_def]; intro x hx
    let F : Filter S := Filter.comap (Subtype.val : S → X) (coverNhdsFilter x)
    have hF_prop : IsProperFilter F := isProperFilter_iff.mpr fun V hV ↦ by
      obtain ⟨W, hWx, hWV⟩ := mem_comap.mp hV
      obtain ⟨y, hyW, hyS⟩ := setsOverlap_iff.mp (hx W (mem_coverNhdsFilter_iff.mp hWx))
      exact ⟨⟨y, hyS⟩, hWV hyW⟩
    have hF_cauchy : IsCauchyFilter F := isCauchyFilter_iff.mpr ⟨hF_prop, fun C hC ↦ by
      obtain ⟨W, ⟨V, hVC, hWV⟩, hWx⟩ := (isCauchyCover_subtype_iff.mp hC).exists_isCoverNhds x
      exact ⟨V, hVC, mem_comap.mpr ⟨W, mem_coverNhdsFilter_iff.mpr hWx, hWV⟩⟩⟩
    let s₀ : S := cauchyFilterLim hF_cauchy
    have hxs₀ : x = s₀.1 := by
      refine (isSeparatedCover_iff_forall_isCoverNhds_setsOverlap.mp
        (inferInstance : IsSeparatedCover X)) x s₀.1 fun U V hUx hVs₀ ↦ ?_
      have hVpre_F : (Subtype.val : S → X) ⁻¹' V ∈ F :=
        coverNhdsFilter_cauchyFilterLim_sets_subset hF_cauchy
          (mem_coverNhdsFilter_iff.mpr (isCoverMap_subtypeVal.isCoverNhds_preimage hVs₀))
      obtain ⟨W, hWx, hWV⟩ := mem_comap.mp hVpre_F
      obtain ⟨y, ⟨hyU, hyW⟩, hyS⟩ :=
        setsOverlap_iff.mp (hx (U ∩ W) (hUx.inter (mem_coverNhdsFilter_iff.mp hWx)))
      exact setsOverlap_iff.mpr ⟨y, hyU, hWV (show (⟨y, hyS⟩ : S) ∈ Subtype.val ⁻¹' W from hyW)⟩
    exact hxs₀ ▸ s₀.2
  · intro hS_closed
    rw [isCoverClosed_def] at hS_closed
    refine isCompleteCover_iff.mpr ⟨inferInstance, fun F hF ↦ ?_⟩
    let G : Filter X := Filter.map (Subtype.val : S → X) F
    have hG : IsCauchyFilter G := isCoverMap_subtypeVal.isCauchyMap.map hF
    let x₀ : X := cauchyFilterLim hG
    have hx₀_lim : IsCoverLimitPt S x₀ := fun U hUx₀ ↦ by
      obtain ⟨V, hVG, hVU⟩ := (isCoverNhds_cauchyFilterLim_iff hG).mp hUx₀
      obtain ⟨y, hyV⟩ := hF.isProperFilter.nonempty_of_mem (mem_map.mp hVG)
      exact setsOverlap_iff.mpr ⟨y.1, hVU.subset hyV, y.2⟩
    let s₀ : S := ⟨x₀, hS_closed x₀ hx₀_lim⟩
    refine ⟨s₀, coverNhdsFilter_sets_subset_iff_cauchyFilterEquiv.mp fun V hVs₀ ↦ ?_⟩
    have hCX : IsCauchyCover
        {W : Set X | ∃ W' : Set S, (s₀ ∈ W' → W' ⊆ V) ∧ (Subtype.val : S → X) ⁻¹' W ⊆ W'} :=
      isCauchyCover_subtype_iff.mp (isCoverNhds_iff.mp (mem_coverNhdsFilter_iff.mp hVs₀))
    obtain ⟨W, ⟨W', hW'V, hWW'⟩, hWx₀⟩ := hCX.exists_isCoverNhds x₀
    have hWG : W ∈ G :=
      coverNhdsFilter_cauchyFilterLim_sets_subset hG (mem_coverNhdsFilter_iff.mpr hWx₀)
    exact mem_of_superset (mem_map.mp hWG) (hWW'.trans (hW'V (hWW' (show x₀ ∈ W from hWx₀.mem))))

/-- Topological `IsClosed` form of `isCompleteCover_subtype_iff_isCoverClosed`. -/
theorem isCompleteCover_subtype_iff_isClosed {X : Type u} [CoverSpace X] [IsCompleteCover X]
    {S : Set X} : IsCompleteCover S ↔ @IsClosed X (CoverSpace.toTopologicalSpace X) S :=
  isCompleteCover_subtype_iff_isCoverClosed.trans isCoverClosed_iff_isClosed

/-- Every cover-closed subspace of a complete cover space is complete. -/
theorem IsCoverClosed.isCompleteCover {X : Type u} [CoverSpace X] [IsCompleteCover X]
    {S : Set X} (hS : IsCoverClosed S) : IsCompleteCover S :=
  isCompleteCover_subtype_iff_isCoverClosed.mpr hS

/-- A subspace `S` of a complete cover space `X` is compact if and only if it is closed and
totally bounded. -/
theorem isCompactCover_subtype_iff {X : Type u} [CoverSpace X] [IsCompleteCover X] {S : Set X} :
    IsCompactCover S ↔ IsCoverClosed S ∧ IsTotallyBoundedCover S := by
  rw [isCompactCover_iff, isCompleteCover_subtype_iff_isCoverClosed]

/-- Topological `IsClosed` form of `isCompactCover_subtype_iff`. -/
theorem isCompactCover_subtype_iff_isClosed {X : Type u} [CoverSpace X] [IsCompleteCover X]
    {S : Set X} :
    IsCompactCover S ↔
      @IsClosed X (CoverSpace.toTopologicalSpace X) S ∧ IsTotallyBoundedCover S := by
  rw [isCompactCover_subtype_iff, isCoverClosed_iff_isClosed]

/-- Every finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)` is a complete cover
space. -/
instance (n : ℕ) : IsCompleteCover (EuclideanSpace ℝ (Fin n)) :=
  (MetricCover.isCompleteCover_iff_completeSpace (EuclideanSpace ℝ (Fin n))).mpr inferInstance

/-- Constructive Heine–Borel theorem (cover-closed form): a subset `S` of
`EuclideanSpace ℝ (Fin n)` is a compact cover space if and only if it is cover-closed and
bounded. -/
theorem isCompactCover_euclideanSpace_subtype_iff_isCoverClosed_and_isBounded {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsCompactCover S ↔ IsCoverClosed S ∧ Bornology.IsBounded S := by
  rw [isCompactCover_subtype_iff, isTotallyBoundedCover_euclideanSpace_subtype_iff_isBounded]

/-- Constructive Heine–Borel theorem: a subset `S` of `EuclideanSpace ℝ (Fin n)` is a compact
cover space if and only if it is closed and bounded. -/
theorem isCompactCover_euclideanSpace_subtype_iff_isClosed_and_isBounded {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsCompactCover S ↔ IsClosed S ∧ Bornology.IsBounded S := by
  rw [isCompactCover_subtype_iff_isClosed,
    isTotallyBoundedCover_euclideanSpace_subtype_iff_isBounded,
    CoverSpace.toTopologicalSpace_ofPseudoMetric (EuclideanSpace ℝ (Fin n))]

/-- Equivalence between `IsCompactCover S` and Mathlib's `IsCompact S` for subsets of
`EuclideanSpace ℝ (Fin n)`. -/
theorem isCompactCover_euclideanSpace_subtype_iff_isCompact {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} : IsCompactCover S ↔ IsCompact S := by
  rw [isCompactCover_euclideanSpace_subtype_iff_isClosed_and_isBounded,
    Metric.isCompact_iff_isClosed_bounded]

/-- Constructive Heine–Borel specialization to `ℝ`: a subset `S : Set ℝ` is a compact cover space
if and only if it is closed and bounded. -/
theorem isCompactCover_real_subtype_iff_isClosed_and_isBounded {S : Set ℝ} :
    IsCompactCover S ↔ IsClosed S ∧ Bornology.IsBounded S := by
  rw [isCompactCover_subtype_iff_isClosed, isTotallyBoundedCover_real_subtype_iff_isBounded,
    coverToTopologicalSpace_real]

/-- Equivalence between `IsCompactCover S` and Mathlib's `IsCompact S` for subsets of `ℝ`. -/
theorem isCompactCover_real_subtype_iff_isCompact {S : Set ℝ} :
    IsCompactCover S ↔ IsCompact S := by
  rw [isCompactCover_real_subtype_iff_isClosed_and_isBounded,
    Metric.isCompact_iff_isClosed_bounded]

private noncomputable def coverEquivRangeOfInjectiveEmbedding {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] {f : X → Y}
    (hinj : Function.Injective f) (hemb : IsCoverEmbedding f) : CoverEquiv X (Set.range f) := by
  let e : X ≃ Set.range f := Equiv.ofInjective f hinj
  refine { toEquiv := e, isCoverMap_toFun := ?_, isCoverMap_invFun := ?_ }
  · exact (isCoverMap_subtypeMk_iff fun x ↦ mem_range_self x).mpr hemb.isCoverMap
  · refine (hemb.isCoverMap_comp_iff (g := e.invFun)).mpr ?_
    have hcomp : f ∘ e.invFun = (Subtype.val : Set.range f → Y) := by
      funext y
      exact (congrArg Subtype.val (Equiv.ofInjective_apply f hinj (e.symm y))).symm.trans
        (congrArg Subtype.val (e.apply_symm_apply y))
    rw [hcomp]; exact isCoverMap_subtypeVal

/-- The rational cover space `ℚ` is not complete. -/
theorem not_isCompleteCover_rat : ¬ IsCompleteCover ℚ := by
  intro hcompl
  have heq := coverEquivRangeOfInjectiveEmbedding Rat.cast_injective isCoverEmbedding_ratCast
  have hcl : IsCoverClosed (Set.range (Rat.cast : ℚ → ℝ)) :=
    isCompleteCover_subtype_iff_isCoverClosed.mp (heq.isCompleteCover_iff.mp hcompl)
  have hd := isCoverDense_range_ratCast
  rw [isCoverClosed_def] at hcl; rw [isCoverDense_def] at hd
  exact irrational_sqrt_two (hcl (Real.sqrt 2) (hd (Real.sqrt 2)))

/-- Sharpness of ambient completeness in the Heine–Borel theorem: the closed bounded rational
interval `[0, 2] ∩ ℚ` is cover-closed, bounded, and totally bounded in `ℚ`, yet is not a compact
cover space. -/
theorem not_isCompactCover_rat_Icc_zero_two :
    IsCoverClosed (Set.Icc (0 : ℚ) 2) ∧ Bornology.IsBounded (Set.Icc (0 : ℚ) 2) ∧
      IsTotallyBoundedCover (Set.Icc (0 : ℚ) 2) ∧ ¬ IsCompactCover (Set.Icc (0 : ℚ) 2) := by
  let S : Set ℚ := Set.Icc 0 2
  let g : S → ℝ := (Rat.cast : ℚ → ℝ) ∘ Subtype.val
  have heq : CoverEquiv S (Set.range g) := coverEquivRangeOfInjectiveEmbedding
    (Rat.cast_injective.comp Subtype.val_injective)
    (isCoverEmbedding_ratCast.comp (isCoverEmbedding_subtypeVal _))
  have hclosed : IsCoverClosed S := by
    rw [isCoverClosed_iff_isClosed, coverToTopologicalSpace_rat]; exact isClosed_Icc
  have hbdd : Bornology.IsBounded S := by
    refine Metric.isBounded_iff.mpr ⟨2, fun x ⟨hx0, hx2⟩ y ⟨hy0, hy2⟩ ↦ ?_⟩
    have hx0' : (0 : ℝ) ≤ (x : ℝ) := Rat.cast_nonneg.mpr hx0
    have hx2' : (x : ℝ) ≤ 2 := by exact_mod_cast hx2
    have hy0' : (0 : ℝ) ≤ (y : ℝ) := Rat.cast_nonneg.mpr hy0
    have hy2' : (y : ℝ) ≤ 2 := by exact_mod_cast hy2
    rw [Rat.dist_eq]; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have htb : IsTotallyBoundedCover S := by
    refine heq.isTotallyBoundedCover_iff.mpr (isTotallyBoundedCover_real_subtype_iff_isBounded.mpr
      (Metric.isBounded_Icc (0 : ℝ) 2 |>.subset ?_))
    rintro _ ⟨⟨q, hq0, hq2⟩, rfl⟩
    dsimp only [g, Function.comp]
    exact ⟨Rat.cast_nonneg.mpr hq0, by exact_mod_cast hq2⟩
  refine ⟨hclosed, hbdd, htb, fun hcomp ↦ ?_⟩
  have hrange : IsCompleteCover (Set.range g) :=
    heq.isCompleteCover_iff.mp hcomp.toIsCompleteCover
  have hcl : IsClosed (Set.range g) := by
    have hc := isCompleteCover_subtype_iff_isClosed.mp hrange
    rwa [coverToTopologicalSpace_real] at hc
  have hmem : Real.sqrt 2 ∈ closure (Set.range g) := by
    rw [mem_closure_iff_nhds]; intro V hV
    have hr0 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hr2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    obtain ⟨_, ⟨⟨q, rfl⟩, hqV, hq0, hq2⟩⟩ := Rat.denseRange_cast.inter_nhds_nonempty
      (inter_mem hV (Ioo_mem_nhds hr0 hr2))
    exact ⟨(q : ℝ), hqV, ⟨⟨q, Rat.cast_nonneg.mp hq0.le, Rat.cast_le.mp hq2.le⟩, rfl⟩⟩
  obtain ⟨x, hx⟩ := hcl.closure_subset hmem
  exact irrational_sqrt_two ⟨x.1, hx⟩

end Papers.arxiv_2412_20835
