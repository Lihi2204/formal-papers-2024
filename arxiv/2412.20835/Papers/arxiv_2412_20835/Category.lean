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

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Topology.Category.TopCat.Basic
public import Papers.arxiv_2412_20835.Basic

/-!
# Categorical Properties of Precover and Cover Spaces

This module formalizes cover maps, the concrete categories $\mathbf{Precov}$ and $\mathbf{Cov}$ of
precover spaces and cover spaces, the adjunction $T \dashv S$ with regular topological spaces
$\mathbf{Top}_{\mathrm{reg}}$, the complete lattice and topological-category initial-lift
structures on $\mathbf{Precov}$ and $\mathbf{Cov}$ (including products, indexed products, and
subspaces), the reflectiveness of $\mathbf{Cov}$ in $\mathbf{Precov}$, and cover embeddings and
regular monomorphisms under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.20835».IsCoverMap`, `Papers.«arxiv-2412.20835».CoverMap`,
  `Papers.«arxiv-2412.20835».PrecovCat`, `Papers.«arxiv-2412.20835».CovCat`,
  `Papers.«arxiv-2412.20835».covToPrecov`: cover maps, bundled cover maps, the concrete categories
  $\mathbf{Precov}$ and $\mathbf{Cov}$, and the fully faithful inclusion functor
  $\mathbf{Cov} \hookrightarrow \mathbf{Precov}$.
- `Papers.«arxiv-2412.20835».IsCoverMap.coverRatherBelow_preimage`,
  `Papers.«arxiv-2412.20835».IsCoverMap.continuous`,
  `Papers.«arxiv-2412.20835».TopRegCat`, `Papers.«arxiv-2412.20835».covToTopReg`,
  `Papers.«arxiv-2412.20835».topRegToCov`, `Papers.«arxiv-2412.20835».topRegToCovAdjunction`,
  `Papers.«arxiv-2412.20835».topRegEquivEssImage`: pullback of `CoverRatherBelow` along cover maps,
  continuity of cover maps for $S(X)$, functors $S : \mathbf{Cov} \to \mathbf{Top}_{\mathrm{reg}}$
  and $T : \mathbf{Top}_{\mathrm{reg}} \to \mathbf{Cov}$, the adjunction $T \dashv S$, and
  coreflectiveness of $\mathbf{Top}_{\mathrm{reg}}$ in $\mathbf{Cov}$.
- `Papers.«arxiv-2412.20835».PrecoverSpace.induced`,
  `Papers.«arxiv-2412.20835».PrecoverSpace.initialLift`,
  `Papers.«arxiv-2412.20835».CoverSpace.induced`,
  `Papers.«arxiv-2412.20835».cauchyCovers_prod_eq_precoverClosure`,
  `Papers.«arxiv-2412.20835».cauchyCovers_pi_eq_precoverClosure`: complete lattice structure on
  `PrecoverSpace X`, transferred and initial structures, closure of `CoverSpace` under joins and
  pullbacks, and canonical product, Pi, and subspace instances.
- `Papers.«arxiv-2412.20835».PrecoverSpace.reflect`,
  `Papers.«arxiv-2412.20835».precovReflector`,
  `Papers.«arxiv-2412.20835».precovReflectorAdjunction`,
  `Papers.«arxiv-2412.20835».CoverSpace.initialLift`: reflector $R : \mathbf{Precov} \to
  \mathbf{Cov}$, `Reflective covToPrecov`, and initial lifts in $\mathbf{Cov}$.
- `Papers.«arxiv-2412.20835».IsCoverEmbedding`,
  `Papers.«arxiv-2412.20835».PrecovCat.isRegularMono_iff`,
  `Papers.«arxiv-2412.20835».CovCat.isRegularMono_iff`,
  `Papers.«arxiv-2412.20835».isCoverEmbedding_of_subbase`,
  `Papers.«arxiv-2412.20835».IsCoverEmbedding.prodMap`: cover embeddings, characterization of
  regular monomorphisms in $\mathbf{Precov}$ and $\mathbf{Cov}$ as injective embeddings, subbase
  criterion for embeddings, and stability of embeddings under binary products.

## Source correspondence

Corresponds to Section 3 (`\label{sec:cat}`, lines 425–567 of `cover-spaces.tex` in
`arXiv:2412.20835v1`):
- Cover maps and the categories $\mathbf{Precov}$ and $\mathbf{Cov}$: lines 433–440.
- Pullback of rather-below (`\label{lem:cover-map-rb}`), functoriality of $S$ and $T$, fullness
  and faithfulness, and the adjunction $T \dashv S$: lines 444–475.
- Complete lattice on `PrecoverSpace X`, transferred structures, topological category structure of
  $\mathbf{Precov}$, and closure of cover spaces under joins and pullbacks: lines 476–492.
- Reflectiveness of $\mathbf{Cov}$ in $\mathbf{Precov}$ (`\label{prop:regular-reflective}`) and
  topological category structure of $\mathbf{Cov}$: lines 493–506.
- Cover embeddings, regular monomorphisms in $\mathbf{Precov}$ and $\mathbf{Cov}$, subbase
  criterion for embeddings, and products of embeddings (`\label{lem:prod-embedding}`):
  lines 508–566.
-/

@[expose] public section

namespace Papers.arxiv_2412_20835

open CategoryTheory CategoryTheory.Limits Filter Set Topology

universe u v w u'

/-! ### Cover maps and the categories $\mathbf{Precov}$ and $\mathbf{Cov}$ -/

/-- A function `f : X → Y` between precover spaces is a cover map if the preimage of every Cauchy
cover of `Y` is a Cauchy cover of `X`. -/
def IsCoverMap {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y] (f : X → Y) : Prop :=
  ∀ ⦃D : Set (Set Y)⦄, IsCauchyCover D → IsCauchyCover ((fun V ↦ f ⁻¹' V) '' D)

theorem isCoverMap_def {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y] (f : X → Y) :
    IsCoverMap f =
      (∀ ⦃D : Set (Set Y)⦄, IsCauchyCover D → IsCauchyCover ((fun V ↦ f ⁻¹' V) '' D)) :=
  rfl

/-- Unfolding characterization of `IsCoverMap`. -/
theorem isCoverMap_iff {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y] {f : X → Y} :
    IsCoverMap f ↔ ∀ D : Set (Set Y), IsCauchyCover D → IsCauchyCover ((fun V ↦ f ⁻¹' V) '' D) :=
  Iff.rfl

private theorem image_preimage_id {X : Type u} (C : Set (Set X)) :
    (fun V : Set X ↦ id ⁻¹' V) '' C = C := by
  ext U; simp

/-- The identity function on any precover space is a cover map. -/
@[simp]
theorem isCoverMap_id (X : Type u) [PrecoverSpace X] : IsCoverMap (id : X → X) := by
  intro D hD; rwa [image_preimage_id]

/-- Lambda form of `isCoverMap_id`. -/
theorem isCoverMap_id' (X : Type u) [PrecoverSpace X] : IsCoverMap (fun x : X ↦ x) :=
  isCoverMap_id X

/-- Cover maps are closed under function composition. -/
theorem IsCoverMap.comp {X : Type u} {Y : Type v} {Z : Type w}
    [PrecoverSpace X] [PrecoverSpace Y] [PrecoverSpace Z]
    {g : Y → Z} {f : X → Y} (hg : IsCoverMap g) (hf : IsCoverMap f) :
    IsCoverMap (g ∘ f) := by
  intro E hE
  have h1 : IsCauchyCover ((fun V ↦ f ⁻¹' V) '' ((fun W ↦ g ⁻¹' W) '' E)) := hf (hg hE)
  rwa [image_image] at h1

/-- Constant functions between precover spaces are cover maps. -/
@[simp]
theorem isCoverMap_const {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y] (y : Y) :
    IsCoverMap (fun _ : X ↦ y) := by
  intro D hD
  obtain ⟨V, hVD, hyV⟩ := hD.exists_mem y
  refine isCauchyCover_of_univ_mem ⟨V, hVD, ?_⟩
  ext _; simp [hyV]

/-- Every function into `IndiscreteCover Y` is a cover map. -/
theorem isCoverMap_to_indiscrete {X : Type u} {Y : Type v} [PrecoverSpace X]
    (f : X → IndiscreteCover Y) : IsCoverMap f := by
  intro D hD
  rw [IndiscreteCover.isCauchyCover_iff] at hD
  exact isCauchyCover_of_univ_mem ⟨Set.univ, hD, preimage_univ⟩

/-- Every function out of `DiscreteCover X` is a cover map. -/
theorem isCoverMap_of_discrete {X : Type u} {Y : Type v} [PrecoverSpace Y]
    (f : DiscreteCover X → Y) : IsCoverMap f := by
  intro D hD
  rw [DiscreteCover.isCauchyCover_iff, isSetCover_iff]
  intro x
  obtain ⟨V, hVD, hfx⟩ := hD.exists_mem (f x)
  exact ⟨f ⁻¹' V, mem_image_of_mem _ hVD, hfx⟩

/-- Subbase criterion for cover maps: if `B` generates the Cauchy covers of `Y` and `f` pulls back
every cover in `B` to a Cauchy cover of `X`, then `f` is a cover map. -/
theorem isCoverMap_of_subbase {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    {B : Set (Set (Set Y))} (hB : PrecoverSpace.cauchyCovers (X := Y) = precoverClosure B)
    {f : X → Y} (hf : ∀ D ∈ B, IsCauchyCover ((fun V ↦ f ⁻¹' V) '' D)) :
    IsCoverMap f := by
  intro D hD
  have hD' : D ∈ precoverClosure B := hB ▸ hD
  clear hD
  induction hD' with
  | of_mem hDB => exact hf _ hDB
  | univ_singleton => exact isCauchyCover_of_univ_mem ⟨Set.univ, rfl, preimage_univ⟩
  | of_refines _ hDE ih =>
    refine ih.of_refines fun _ ⟨U, hUC, hUeq⟩ ↦ ?_
    obtain ⟨V, hVE, hUV⟩ := hDE hUC
    exact ⟨f ⁻¹' V, mem_image_of_mem _ hVE, hUeq ▸ preimage_mono hUV⟩
  | @inter C E _ _ ihC ihE =>
    let E' : Set X → Set (Set X) := fun U' ↦
      {V' : Set X | ∃ U ∈ C, ∃ V ∈ E U, U' ⊆ f ⁻¹' U ∧ V' = f ⁻¹' V}
    have hE' : ∀ U' ∈ (fun U ↦ f ⁻¹' U) '' C, IsCauchyCover (E' U') := by
      rintro _ ⟨U, hUC, rfl⟩
      exact (ihE U hUC).mono fun _ ⟨V, hVE, hVeq⟩ ↦ ⟨U, hUC, V, hVE, Subset.rfl, hVeq.symm⟩
    refine (ihC.inter_dep hE').of_refines ?_
    rintro _ ⟨U', _, _, ⟨U, hUC, V, hVE, hsub, rfl⟩, rfl⟩
    exact ⟨f ⁻¹' (U ∩ V), mem_image_of_mem _ ⟨U, hUC, V, hVE, rfl⟩,
      fun _ ⟨hx₁, hxV⟩ ↦ ⟨hsub hx₁, hxV⟩⟩

/-- Bundled cover map between precover spaces `X` and `Y`. -/
structure CoverMap (X : Type u) (Y : Type v) [PrecoverSpace X] [PrecoverSpace Y] where
  /-- The underlying function of a cover map. -/
  toFun : X → Y
  /-- Proof that `toFun` pulls back Cauchy covers to Cauchy covers. -/
  isCoverMap_toFun : IsCoverMap toFun

instance {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y] :
    FunLike (CoverMap X Y) X Y where
  coe := CoverMap.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for bundled `CoverMap`s. -/
@[ext]
theorem CoverMap.ext {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    {f g : CoverMap X Y} (h : ∀ x : X, f x = g x) : f = g := DFunLike.ext f g h

@[simp]
theorem CoverMap.coe_mk {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    (f : X → Y) (hf : IsCoverMap f) : ⇑(CoverMap.mk f hf) = f := rfl

/-- Every bundled `CoverMap` satisfies `IsCoverMap`. -/
theorem CoverMap.isCoverMap {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    (f : CoverMap X Y) : IsCoverMap f := f.isCoverMap_toFun

/-- The identity bundled cover map on `X`. -/
def CoverMap.id (X : Type u) [PrecoverSpace X] : CoverMap X X := ⟨_root_.id, isCoverMap_id X⟩

@[simp]
theorem CoverMap.coe_id (X : Type u) [PrecoverSpace X] : ⇑(CoverMap.id X) = _root_.id := rfl

/-- Composition of bundled cover maps. -/
def CoverMap.comp {X : Type u} {Y : Type v} {Z : Type w}
    [PrecoverSpace X] [PrecoverSpace Y] [PrecoverSpace Z]
    (g : CoverMap Y Z) (f : CoverMap X Y) : CoverMap X Z :=
  ⟨g ∘ f, g.isCoverMap.comp f.isCoverMap⟩

@[simp]
theorem CoverMap.coe_comp {X : Type u} {Y : Type v} {Z : Type w}
    [PrecoverSpace X] [PrecoverSpace Y] [PrecoverSpace Z]
    (g : CoverMap Y Z) (f : CoverMap X Y) : ⇑(g.comp f) = g ∘ f := rfl

@[simp]
theorem CoverMap.comp_id {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    (f : CoverMap X Y) : f.comp (CoverMap.id X) = f := rfl

@[simp]
theorem CoverMap.id_comp {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    (f : CoverMap X Y) : (CoverMap.id Y).comp f = f := rfl

theorem CoverMap.comp_assoc {X : Type u} {Y : Type v} {Z : Type w} {W : Type u'}
    [PrecoverSpace X] [PrecoverSpace Y] [PrecoverSpace Z] [PrecoverSpace W]
    (h : CoverMap Z W) (g : CoverMap Y Z) (f : CoverMap X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Constant bundled cover map sending every element of `X` to `y`. -/
def CoverMap.const (X : Type u) {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y] (y : Y) :
    CoverMap X Y := ⟨fun _ ↦ y, isCoverMap_const y⟩

@[simp]
theorem CoverMap.coe_const (X : Type u) {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y] (y : Y) :
    ⇑(CoverMap.const X y) = fun _ : X ↦ y := rfl

/-- Bundled object of the category $\mathbf{Precov}$ of precover spaces and cover maps. -/
structure PrecovCat where
  /-- Construct a `PrecovCat` object from a type equipped with `PrecoverSpace`. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The precover space structure on `carrier`. -/
  [str : PrecoverSpace carrier]

instance (X : PrecovCat.{u}) : PrecoverSpace X.carrier := X.str

instance : CoeSort PrecovCat.{u} (Type u) :=
  ⟨PrecovCat.carrier⟩

theorem PrecovCat.coe_of (X : Type u) [PrecoverSpace X] : (PrecovCat.of X : Type u) = X :=
  rfl

/-- Morphisms in `PrecovCat` wrapping bundled `CoverMap`s. -/
@[ext]
structure PrecovCat.Hom (X Y : PrecovCat.{u}) where
  /-- The underlying `CoverMap`. -/
  hom' : CoverMap X Y

instance : LargeCategory PrecovCat.{u} where
  Hom X Y := PrecovCat.Hom X Y
  id X := ⟨CoverMap.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory.{u} PrecovCat.{u} (fun X Y ↦ CoverMap X Y) where
  hom := PrecovCat.Hom.hom'
  ofHom f := ⟨f⟩
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

/-- Extract the underlying `CoverMap` from a morphism in `PrecovCat`. -/
abbrev PrecovCat.Hom.hom {X Y : PrecovCat.{u}} (f : PrecovCat.Hom X Y) : CoverMap X Y :=
  ConcreteCategory.hom (C := PrecovCat.{u}) f

/-- Bundle a `CoverMap` as a morphism in `PrecovCat`. -/
abbrev PrecovCat.ofHom {X Y : Type u} [PrecoverSpace X] [PrecoverSpace Y] (f : CoverMap X Y) :
    PrecovCat.of X ⟶ PrecovCat.of Y :=
  ConcreteCategory.ofHom (C := PrecovCat.{u}) f

@[ext]
theorem PrecovCat.ext {X Y : PrecovCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext f g h

/-- Bundled object of the category $\mathbf{Cov}$ of cover spaces and cover maps. -/
structure CovCat where
  /-- Construct a `CovCat` object from a type equipped with `CoverSpace`. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The cover space structure on `carrier`. -/
  [str : CoverSpace carrier]

instance (X : CovCat.{u}) : CoverSpace X.carrier := X.str

instance : CoeSort CovCat.{u} (Type u) :=
  ⟨CovCat.carrier⟩

theorem CovCat.coe_of (X : Type u) [CoverSpace X] : (CovCat.of X : Type u) = X :=
  rfl

/-- Morphisms in `CovCat` wrapping bundled `CoverMap`s. -/
@[ext]
structure CovCat.Hom (X Y : CovCat.{u}) where
  /-- The underlying `CoverMap`. -/
  hom' : CoverMap X Y

instance : LargeCategory CovCat.{u} where
  Hom X Y := CovCat.Hom X Y
  id X := ⟨CoverMap.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory.{u} CovCat.{u} (fun X Y ↦ CoverMap X Y) where
  hom := CovCat.Hom.hom'
  ofHom f := ⟨f⟩
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

/-- Extract the underlying `CoverMap` from a morphism in `CovCat`. -/
abbrev CovCat.Hom.hom {X Y : CovCat.{u}} (f : CovCat.Hom X Y) : CoverMap X Y :=
  ConcreteCategory.hom (C := CovCat.{u}) f

/-- Bundle a `CoverMap` as a morphism in `CovCat`. -/
abbrev CovCat.ofHom {X Y : Type u} [CoverSpace X] [CoverSpace Y] (f : CoverMap X Y) :
    CovCat.of X ⟶ CovCat.of Y :=
  ConcreteCategory.ofHom (C := CovCat.{u}) f

@[ext]
theorem CovCat.ext {X Y : CovCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext f g h

/-- The full subcategory inclusion functor $\mathbf{Cov} \hookrightarrow \mathbf{Precov}$. -/
def covToPrecov : CovCat.{u} ⥤ PrecovCat.{u} where
  obj X := PrecovCat.of X
  map f := PrecovCat.ofHom f.hom

/-- `covToPrecov` is fully faithful. -/
def covToPrecovFullyFaithful : covToPrecov.{u}.FullyFaithful where
  preimage f := CovCat.ofHom f.hom

instance : covToPrecov.{u}.Full := covToPrecovFullyFaithful.full

instance : covToPrecov.{u}.Faithful := covToPrecovFullyFaithful.faithful

instance : HasForget₂ CovCat.{u} PrecovCat.{u} where
  forget₂ := covToPrecov.{u}
  forget_comp := rfl

/-- Object property on `PrecovCat` cutting out precover spaces arising from a `CoverSpace`. -/
def isCoverSpaceObj : ObjectProperty PrecovCat.{u} :=
  fun X ↦ ∃ c : CoverSpace X, c.toPrecoverSpace = X.str

/-- Equivalence between `CovCat` and the full subcategory of `PrecovCat` cut out by
`isCoverSpaceObj`. -/
def covCatEquivFullSubcategory : CovCat.{u} ≌ isCoverSpaceObj.{u}.FullSubcategory where
  functor :=
    { obj := fun X ↦ ⟨covToPrecov.obj X, ⟨X.str, rfl⟩⟩
      map := fun f ↦ ObjectProperty.homMk (covToPrecov.map f) }
  inverse :=
    { obj := fun X ↦
        let hreg : ∀ ⦃C : Set (Set X.obj)⦄, C ∈ X.obj.str.cauchyCovers →
            {V : Set X.obj | ∃ U ∈ C, CoverRatherBelow V U} ∈ X.obj.str.cauchyCovers := by
          obtain ⟨c, hc⟩ := X.property
          intro C hC
          have hcrb := c.ratherBelow_mem (hc ▸ hC)
          rwa [hc] at hcrb
        @CovCat.of X.obj { __ := X.obj.str, ratherBelow_mem := hreg }
      map := fun f ↦ ⟨f.hom.hom⟩ }
  unitIso := NatIso.ofComponents (fun X ↦
    { hom := ⟨CoverMap.id X⟩
      inv := ⟨CoverMap.id X⟩ })
  counitIso := NatIso.ofComponents (fun X ↦
    isCoverSpaceObj.{u}.isoMk
      { hom := ⟨CoverMap.id X.obj⟩
        inv := ⟨CoverMap.id X.obj⟩ })

/-! ### Pullback of rather-below and the adjunction $T \dashv S$ -/

/-- Lemma `cover-map-rb`: if `f : X → Y` is a cover map and `V` is rather below `U` in `Y`, then
`f ⁻¹' V` is rather below `f ⁻¹' U` in `X`. -/
theorem IsCoverMap.coverRatherBelow_preimage {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] {f : X → Y} (hf : IsCoverMap f)
    {V U : Set Y} (hVU : CoverRatherBelow V U) :
    CoverRatherBelow (f ⁻¹' V) (f ⁻¹' U) := by
  refine (hf hVU).mono ?_
  rintro _ ⟨W, hW, rfl⟩ ⟨x, hxW, hxV⟩
  exact preimage_mono (hW ⟨f x, hxW, hxV⟩)

/-- Cover maps pull back cover neighborhoods: if `U` is a cover neighborhood of `f x`, then
`f ⁻¹' U` is a cover neighborhood of `x`. -/
theorem IsCoverMap.isCoverNhds_preimage {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] {f : X → Y} (hf : IsCoverMap f)
    {x : X} {U : Set Y} (hU : IsCoverNhds (f x) U) :
    IsCoverNhds x (f ⁻¹' U) :=
  (hf.coverRatherBelow_preimage hU).mono_left (singleton_subset_iff.mpr rfl)

/-- Every cover map is continuous with respect to the induced cover topologies $S(X)$ and $S(Y)$. -/
theorem IsCoverMap.continuous {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    {f : X → Y} (hf : IsCoverMap f) :
    @Continuous X Y (CoverSpace.toTopologicalSpace X) (CoverSpace.toTopologicalSpace Y) f := by
  rw [@continuous_def X Y (CoverSpace.toTopologicalSpace X) (CoverSpace.toTopologicalSpace Y)]
  intro U hU x hx
  exact (hf.coverRatherBelow_preimage (hU (f x) hx)).mono_left (singleton_subset_iff.mpr rfl)

/-- Wrapper form of `IsCoverMap.continuous` on `CoverTop`. -/
theorem IsCoverMap.continuous_coverTop {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] {f : X → Y} (hf : IsCoverMap f) :
    @Continuous (CoverTop X) (CoverTop Y) _ _ f :=
  hf.continuous

/-- Every continuous map `f : X → Y` between topological spaces is a cover map from `TopCover X` to
`TopCover Y`. -/
theorem IsCoverMap.of_continuous_ofTop {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) :
    IsCoverMap (X := TopCover X) (Y := TopCover Y) f := by
  intro D hD x
  obtain ⟨V, hVD, hVnhds⟩ := hD (f x)
  exact ⟨f ⁻¹' V, mem_image_of_mem _ hVD, hf.continuousAt hVnhds⟩

/-- Every Cauchy cover of a cover space contains a cover neighborhood of each point. -/
theorem IsCauchyCover.exists_isCoverNhds {X : Type u} [CoverSpace X] {C : Set (Set X)}
    (hC : IsCauchyCover C) (x : X) : ∃ U ∈ C, IsCoverNhds x U := by
  obtain ⟨V, ⟨U, hUC, hVU⟩, hxV⟩ := hC.ratherBelow.exists_mem x
  exact ⟨U, hUC, hVU.mono_left (singleton_subset_iff.mpr hxV)⟩

/-- For any cover space `X`, the identity map `TopCover (CoverTop X) → X` ($T(S(X)) \to X$) is a
cover map. -/
theorem isCoverMap_id_topCover_coverTop (X : Type u) [instX : CoverSpace X] :
    @IsCoverMap (TopCover (CoverTop X)) X
      (PrecoverSpace.ofTop (CoverTop X)) instX.toPrecoverSpace id := by
  intro D hD x
  obtain ⟨U, hUD, hUnhds⟩ := @IsCauchyCover.exists_isCoverNhds X instX D hD x
  exact ⟨U, mem_image_of_mem _ hUD, CoverTop.mem_nhds_iff.mpr hUnhds⟩

/-- The category $\mathbf{Top}_{\mathrm{reg}}$ of regular topological spaces and continuous maps,
realized as the full subcategory of `TopCat` satisfying `RegularSpace`. -/
abbrev TopRegCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun X : TopCat.{u} ↦ RegularSpace X)

/-- Underlying `RegularSpace` instance for an object of `TopRegCat`. -/
scoped instance instRegularSpaceTopRegCatObj (X : TopRegCat.{u}) : RegularSpace X.obj :=
  X.property

/-- Construct an object of `TopRegCat` from a regular topological space. -/
def TopRegCat.of (X : Type u) [TopologicalSpace X] [RegularSpace X] : TopRegCat.{u} :=
  ⟨TopCat.of X, inferInstance⟩

/-- The functor $S : \mathbf{Cov} \to \mathbf{Top}_{\mathrm{reg}}$ sending each cover space `X` to
its induced regular topological space $S(X)$. -/
def covToTopReg : CovCat.{u} ⥤ TopRegCat.{u} where
  obj X := ⟨TopCat.of (CoverTop X), inferInstance⟩
  map f := ObjectProperty.homMk (TopCat.ofHom ⟨f, f.hom.isCoverMap.continuous⟩)

/-- The functor $T : \mathbf{Top}_{\mathrm{reg}} \to \mathbf{Cov}$ equipping each regular
topological space `X` with its neighborhood cover structure $T(X)$. -/
noncomputable def topRegToCov : TopRegCat.{u} ⥤ CovCat.{u} where
  obj X := CovCat.of (TopCover X.obj)
  map f := CovCat.ofHom ⟨f.hom.hom, IsCoverMap.of_continuous_ofTop f.hom.hom.continuous⟩

/-- $S : \mathbf{Cov} \to \mathbf{Top}_{\mathrm{reg}}$ is faithful. -/
instance : covToTopReg.{u}.Faithful where
  map_injective {_ _ _ _} hfg := by
    ext x; exact ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom hfg) x

/-- $T : \mathbf{Top}_{\mathrm{reg}} \to \mathbf{Cov}$ is faithful. -/
instance : topRegToCov.{u}.Faithful where
  map_injective {_ _ _ _} hfg := by ext x; exact ConcreteCategory.congr_hom hfg x

/-- For every object `X` of `TopRegCat`, $S(T(X)) = X$. -/
theorem covToTopReg_obj_topRegToCov_obj (X : TopRegCat.{u}) :
    covToTopReg.obj (topRegToCov.obj X) = X := by
  cases X with
  | mk Xobj hreg =>
    cases Xobj with
    | @of carrier t =>
      exact ObjectProperty.FullSubcategory.ext
        (congrArg (@TopCat.of carrier) (@CoverSpace.toTopologicalSpace_ofTop carrier t hreg))

/-- Natural isomorphism $S \circ T \cong \mathbf{1}_{\mathbf{Top}_{\mathrm{reg}}}$ acting as the
identity on underlying points. -/
noncomputable def topRegToCovCompCovToTopRegIso :
    topRegToCov.{u} ⋙ covToTopReg.{u} ≅ 𝟭 TopRegCat.{u} :=
  NatIso.ofComponents
    (fun X ↦
      have hX : @CoverSpace.toTopologicalSpace X.obj
          (@PrecoverSpace.ofTop X.obj X.obj.str) = X.obj.str :=
        @CoverSpace.toTopologicalSpace_ofTop X.obj X.obj.str X.property
      { hom := ObjectProperty.homMk <| TopCat.ofHom
          { toFun := fun x ↦ (x : X.obj)
            continuous_toFun := Continuous.mk fun U hU ↦ by
              change @IsOpen X.obj
                (@CoverSpace.toTopologicalSpace X.obj (@PrecoverSpace.ofTop X.obj X.obj.str)) U
              rwa [hX] }
        inv := ObjectProperty.homMk <| TopCat.ofHom
          { toFun := fun x ↦ (x : CoverTop (TopCover X.obj))
            continuous_toFun := Continuous.mk fun U hU ↦ by
              change @IsOpen X.obj
                (@CoverSpace.toTopologicalSpace X.obj (@PrecoverSpace.ofTop X.obj X.obj.str)) U
                at hU
              rwa [hX] at hU } })
    (fun _ ↦ by ext; rfl)

/-- $T : \mathbf{Top}_{\mathrm{reg}} \to \mathbf{Cov}$ is fully faithful: since $S(T(X)) = X$, every
cover map $T(X) \to T(Y)$ induces a continuous map $S(f) : X \to Y$ with $T(S(f)) = f$. -/
noncomputable def topRegToCovFullyFaithful : topRegToCov.{u}.FullyFaithful where
  preimage {X Y} f :=
    topRegToCovCompCovToTopRegIso.inv.app X ≫
      covToTopReg.map f ≫ topRegToCovCompCovToTopRegIso.hom.app Y
  map_preimage _ := by ext; rfl
  preimage_map _ := by ext; rfl

instance : topRegToCov.{u}.Full := topRegToCovFullyFaithful.full

/-- The adjunction $T \dashv S$ (`topRegToCov ⊣ covToTopReg`) whose unit and counit act as the
identity function on underlying points. -/
noncomputable def topRegToCovAdjunction : topRegToCov.{u} ⊣ covToTopReg.{u} where
  unit := topRegToCovCompCovToTopRegIso.inv
  counit :=
    { app := fun X ↦
        ⟨@CoverMap.mk (TopCover (CoverTop X)) X
          (PrecoverSpace.ofTop (CoverTop X)) X.str.toPrecoverSpace
          id (@isCoverMap_id_topCover_coverTop X X.str)⟩
      naturality := fun _ _ _ ↦ by ext; rfl }
  left_triangle_components _ := by ext; rfl
  right_triangle_components _ := by ext; rfl

/-- The unit of `topRegToCovAdjunction` acts as the identity on underlying points. -/
theorem topRegToCovAdjunction_unit_apply (X : TopRegCat.{u}) (x : X.obj) :
    (topRegToCovAdjunction.unit.app X).hom x = (x : CoverTop (TopCover X.obj)) :=
  rfl

/-- The counit of `topRegToCovAdjunction` acts as the identity on underlying points. -/
theorem topRegToCovAdjunction_counit_apply (X : CovCat.{u}) (x : TopCover (CoverTop X)) :
    topRegToCovAdjunction.counit.app X x = (x : X) :=
  rfl

/-- The unit of `topRegToCovAdjunction` is a natural isomorphism. -/
instance : IsIso topRegToCovAdjunction.{u}.unit :=
  inferInstance

/-- $T : \mathbf{Top}_{\mathrm{reg}} \to \mathbf{Cov}$ exhibits $\mathbf{Top}_{\mathrm{reg}}$ as a
coreflective subcategory of $\mathbf{Cov}$. -/
noncomputable instance : Coreflective topRegToCov.{u} where
  R := covToTopReg.{u}
  adj := topRegToCovAdjunction.{u}

/-- Equivalence between `TopRegCat` and the full coreflective subcategory of `CovCat` given by the
essential image of `topRegToCov`. -/
noncomputable def topRegEquivEssImage :
    TopRegCat.{u} ≌ topRegToCov.{u}.EssImageSubcategory where
  functor := topRegToCov.{u}.toEssImage
  inverse := topRegToCov.{u}.essImage.ι ⋙ covToTopReg.{u}
  unitIso := asIso topRegToCovAdjunction.{u}.unit
  counitIso := NatIso.ofComponents (fun Y ↦
    let _ : IsIso (topRegToCovAdjunction.{u}.counit.app Y.obj) :=
      Functor.essImage.counit_isIso (j := topRegToCov.{u}) Y.property
    topRegToCov.{u}.essImage.isoMk (asIso (topRegToCovAdjunction.{u}.counit.app Y.obj)))
  functor_unitIso_comp _ := by
    apply ObjectProperty.hom_ext
    ext _
    rfl

/-! ### Complete lattice on `PrecoverSpace X`, transferred structures, products, and subspaces -/

instance (X : Type u) : PartialOrder (PrecoverSpace X) where
  le c₁ c₂ := c₁.cauchyCovers ⊆ c₂.cauchyCovers
  le_refl _ := Subset.rfl
  le_trans _ _ _ h₁₂ h₂₃ := h₁₂.trans h₂₃
  le_antisymm _ _ h₁₂ h₂₁ := PrecoverSpace.ext (Subset.antisymm h₁₂ h₂₁)

/-- Order characterization on `PrecoverSpace X`: `c₁ ≤ c₂` iff every Cauchy cover of `c₁` is a
Cauchy cover of `c₂`. -/
@[simp]
theorem PrecoverSpace.le_def {X : Type u} {c₁ c₂ : PrecoverSpace X} :
    c₁ ≤ c₂ ↔ c₁.cauchyCovers ⊆ c₂.cauchyCovers :=
  Iff.rfl

/-- Join of a set `S` of precover space structures on `X`, generated as a precover space by the
union of their Cauchy covers. -/
@[instance_reducible]
def PrecoverSpace.sSupDef {X : Type u} (S : Set (PrecoverSpace X)) : PrecoverSpace X :=
  PrecoverSpace.ofSubbase (⋃ c ∈ S, c.cauchyCovers) (by
    rintro C ⟨_, ⟨c, rfl⟩, _, ⟨_, rfl⟩, hC⟩
    exact c.isSetCover_of_mem hC)

/-- Meet of a set `S` of precover space structures on `X`, given by set covers belonging to every
member of `S`. -/
@[instance_reducible]
def PrecoverSpace.sInfDef {X : Type u} (S : Set (PrecoverSpace X)) : PrecoverSpace X where
  cauchyCovers := {C : Set (Set X) | IsSetCover C ∧ ∀ c ∈ S, C ∈ c.cauchyCovers}
  isSetCover_of_mem _ hC := hC.1
  univ_singleton_mem := ⟨isSetCover_singleton_univ X, fun c _ ↦ c.univ_singleton_mem⟩
  mem_of_refines _ _ hC hCD :=
    ⟨hC.1.of_refines hCD, fun c hc ↦ c.mem_of_refines (hC.2 c hc) hCD⟩
  inter_mem _ D hC hD :=
    ⟨(PrecoverSpace.discrete X).inter_mem D hC.1 (fun U hU ↦ (hD U hU).1),
      fun c hc ↦ c.inter_mem D (hC.2 c hc) (fun U hU ↦ (hD U hU).2 c hc)⟩

/-- Binary join of two precover space structures on `X`. -/
@[instance_reducible]
def PrecoverSpace.supDef {X : Type u} (c₁ c₂ : PrecoverSpace X) : PrecoverSpace X :=
  PrecoverSpace.ofSubbase (c₁.cauchyCovers ∪ c₂.cauchyCovers) (by
    rintro C (hC | hC)
    · exact c₁.isSetCover_of_mem hC
    · exact c₂.isSetCover_of_mem hC)

/-- Binary meet of two precover space structures on `X`. -/
@[instance_reducible]
def PrecoverSpace.infDef {X : Type u} (c₁ c₂ : PrecoverSpace X) : PrecoverSpace X where
  cauchyCovers := c₁.cauchyCovers ∩ c₂.cauchyCovers
  isSetCover_of_mem _ hC := c₁.isSetCover_of_mem hC.1
  univ_singleton_mem := ⟨c₁.univ_singleton_mem, c₂.univ_singleton_mem⟩
  mem_of_refines _ _ hC hCD := ⟨c₁.mem_of_refines hC.1 hCD, c₂.mem_of_refines hC.2 hCD⟩
  inter_mem _ D hC hD :=
    ⟨c₁.inter_mem D hC.1 (fun U hU ↦ (hD U hU).1),
      c₂.inter_mem D hC.2 (fun U hU ↦ (hD U hU).2)⟩

instance (X : Type u) : CompleteLattice (PrecoverSpace X) where
  sup := PrecoverSpace.supDef
  le_sup_left _ _ _ hC := PrecoverClosure.of_mem (Or.inl hC)
  le_sup_right _ _ _ hC := PrecoverClosure.of_mem (Or.inr hC)
  sup_le _ _ d h₁ h₂ := precoverClosure_subset_cauchyCovers d (union_subset h₁ h₂)
  inf := PrecoverSpace.infDef
  inf_le_left _ _ _ hC := hC.1
  inf_le_right _ _ _ hC := hC.2
  le_inf _ _ _ h₁ h₂ _ hC := ⟨h₁ hC, h₂ hC⟩
  sSup := PrecoverSpace.sSupDef
  isLUB_sSup _ :=
    ⟨fun _ hc _ hC ↦ PrecoverClosure.of_mem (mem_biUnion hc hC),
      fun d hd ↦ precoverClosure_subset_cauchyCovers d (iUnion₂_subset hd)⟩
  sInf := PrecoverSpace.sInfDef
  isGLB_sInf _ :=
    ⟨fun c hc _ hC ↦ hC.2 c hc,
      fun d hd _ hC ↦ ⟨d.isSetCover_of_mem hC, fun _ hc ↦ hd hc hC⟩⟩
  top := PrecoverSpace.discrete X
  le_top c := PrecoverSpace.le_discrete X c
  bot := PrecoverSpace.indiscrete X
  bot_le c := PrecoverSpace.indiscrete_le X c

theorem PrecoverSpace.bot_eq_indiscrete (X : Type u) :
    (⊥ : PrecoverSpace X) = PrecoverSpace.indiscrete X := rfl

theorem PrecoverSpace.top_eq_discrete (X : Type u) :
    (⊤ : PrecoverSpace X) = PrecoverSpace.discrete X := rfl

@[simp]
theorem PrecoverSpace.bot_cauchyCovers (X : Type u) :
    (⊥ : PrecoverSpace X).cauchyCovers = {C : Set (Set X) | Set.univ ∈ C} := rfl

@[simp]
theorem PrecoverSpace.top_cauchyCovers (X : Type u) :
    (⊤ : PrecoverSpace X).cauchyCovers = {C : Set (Set X) | IsSetCover C} := rfl

/-- Cauchy covers of the binary join `c₁ ⊔ c₂` of precover structures. -/
theorem PrecoverSpace.sup_cauchyCovers {X : Type u} (c₁ c₂ : PrecoverSpace X) :
    (c₁ ⊔ c₂).cauchyCovers = precoverClosure (c₁.cauchyCovers ∪ c₂.cauchyCovers) := rfl

/-- Cauchy covers of the binary meet `c₁ ⊓ c₂` of precover structures. -/
theorem PrecoverSpace.inf_cauchyCovers {X : Type u} (c₁ c₂ : PrecoverSpace X) :
    (c₁ ⊓ c₂).cauchyCovers = c₁.cauchyCovers ∩ c₂.cauchyCovers := rfl

@[simp]
theorem PrecoverSpace.sSup_cauchyCovers {X : Type u} (S : Set (PrecoverSpace X)) :
    (sSup S).cauchyCovers = precoverClosure (⋃ c ∈ S, c.cauchyCovers) := rfl

@[simp]
theorem PrecoverSpace.sInf_cauchyCovers {X : Type u} (S : Set (PrecoverSpace X)) :
    (sInf S).cauchyCovers = {C : Set (Set X) | IsSetCover C ∧ ∀ c ∈ S, C ∈ c.cauchyCovers} := rfl

@[simp]
theorem PrecoverSpace.iSup_cauchyCovers {ι : Sort*} {X : Type u} (f : ι → PrecoverSpace X) :
    (⨆ i, f i).cauchyCovers = precoverClosure (⋃ i, (f i).cauchyCovers) := by
  change (sSup (Set.range f)).cauchyCovers = _
  rw [PrecoverSpace.sSup_cauchyCovers, biUnion_range]

/-- Characterization of cover maps into a `sSup` of precover space structures. -/
theorem isCoverMap_sSup_iff {Z : Type u} {X : Type v} [instZ : PrecoverSpace Z]
    {S : Set (PrecoverSpace X)} {g : Z → X} :
    @IsCoverMap Z X instZ (sSup S) g ↔ ∀ c ∈ S, @IsCoverMap Z X instZ c g := by
  constructor
  · intro hg c hc D hD; exact hg (PrecoverClosure.of_mem (mem_biUnion hc hD))
  · intro hg
    refine @isCoverMap_of_subbase Z X instZ (sSup S) (⋃ c ∈ S, c.cauchyCovers) rfl g ?_
    rintro D ⟨_, ⟨c, rfl⟩, _, ⟨hc, rfl⟩, hD⟩
    exact hg c hc hD

/-- Characterization of cover maps into an `iSup` of precover space structures. -/
theorem isCoverMap_iSup_iff {ι : Sort*} {Z : Type u} {X : Type v} [instZ : PrecoverSpace Z]
    {c : ι → PrecoverSpace X} {g : Z → X} :
    @IsCoverMap Z X instZ (⨆ i, c i) g ↔ ∀ i, @IsCoverMap Z X instZ (c i) g := by
  change @IsCoverMap Z X instZ (sSup (Set.range c)) g ↔ _
  rw [isCoverMap_sSup_iff, forall_mem_range]

/-- Characterization of cover maps into a binary join `c₁ ⊔ c₂`. -/
theorem isCoverMap_sup_iff {Z : Type u} {X : Type v} [instZ : PrecoverSpace Z]
    {c₁ c₂ : PrecoverSpace X} {g : Z → X} :
    @IsCoverMap Z X instZ (c₁ ⊔ c₂) g ↔
      @IsCoverMap Z X instZ c₁ g ∧ @IsCoverMap Z X instZ c₂ g := by
  rw [← sSup_pair, isCoverMap_sSup_iff, forall_mem_insert, forall_mem_singleton]

/-- Transferred (induced) precover space structure on `X` along `f : X → Y`, defined as the
smallest precover space structure on `X` making `f` a cover map. -/
@[instance_reducible]
def PrecoverSpace.induced {X : Type u} {Y : Type v} (f : X → Y) (instY : PrecoverSpace Y) :
    PrecoverSpace X where
  cauchyCovers := {C : Set (Set X) | @IsCauchyCover Y instY {V : Set Y | ∃ U ∈ C, f ⁻¹' V ⊆ U}}
  isSetCover_of_mem C hC := by
    rw [isSetCover_iff]; intro x
    obtain ⟨V, ⟨U, hUC, hVU⟩, hfx⟩ := @IsCauchyCover.exists_mem Y instY _ hC (f x)
    exact ⟨U, hUC, hVU hfx⟩
  univ_singleton_mem := @isCauchyCover_of_univ_mem Y instY _ ⟨Set.univ, rfl, subset_univ _⟩
  mem_of_refines C D hC hCD :=
    @IsCauchyCover.mono Y instY _ _ hC fun V ⟨U, hUC, hVU⟩ ↦
      let ⟨U', hU'D, hUU'⟩ := hCD hUC; ⟨U', hU'D, hVU.trans hUU'⟩
  inter_mem C D hC hD := by
    let D' : Set Y → Set (Set Y) := fun U' ↦
      {V' : Set Y | ∃ U ∈ C, ∃ V ∈ D U, f ⁻¹' U' ⊆ U ∧ f ⁻¹' V' ⊆ V}
    have hD' : ∀ U' ∈ {U' : Set Y | ∃ U ∈ C, f ⁻¹' U' ⊆ U}, @IsCauchyCover Y instY (D' U') := by
      rintro U' ⟨U, hUC, hU'U⟩
      exact @IsCauchyCover.mono Y instY _ _ (hD U hUC)
        fun V' ⟨V, hVD, hV'V⟩ ↦ ⟨U, hUC, V, hVD, hU'U, hV'V⟩
    refine @IsCauchyCover.of_refines Y instY _ _ (@IsCauchyCover.inter_dep Y instY _ D' hC hD') ?_
    rintro _ ⟨U', _, V', ⟨U, hUC, V, hVD, hU'U, hV'V⟩, rfl⟩
    exact ⟨U' ∩ V', ⟨U ∩ V, ⟨U, hUC, V, hVD, rfl⟩, inter_subset_inter hU'U hV'V⟩, Subset.rfl⟩

/-- Membership characterization of `cauchyCovers` in `PrecoverSpace.induced f instY`. -/
theorem PrecoverSpace.mem_induced_cauchyCovers_iff {X : Type u} {Y : Type v}
    (f : X → Y) (instY : PrecoverSpace Y) {C : Set (Set X)} :
    C ∈ (PrecoverSpace.induced f instY).cauchyCovers ↔
      @IsCauchyCover Y instY {V : Set Y | ∃ U ∈ C, f ⁻¹' V ⊆ U} := Iff.rfl

@[simp]
theorem isCauchyCover_induced_iff {X : Type u} {Y : Type v}
    (f : X → Y) (instY : PrecoverSpace Y) {C : Set (Set X)} :
    @IsCauchyCover X (PrecoverSpace.induced f instY) C ↔
      @IsCauchyCover Y instY {V : Set Y | ∃ U ∈ C, f ⁻¹' V ⊆ U} := Iff.rfl

/-- `f : X → Y` is a cover map with respect to `PrecoverSpace.induced f instY`. -/
theorem isCoverMap_induced {X : Type u} {Y : Type v} (f : X → Y) (instY : PrecoverSpace Y) :
    @IsCoverMap X Y (PrecoverSpace.induced f instY) instY f := by
  intro D hD
  exact @IsCauchyCover.mono Y instY _ _ hD fun V hVD ↦ ⟨f ⁻¹' V, mem_image_of_mem _ hVD, Subset.rfl⟩

/-- Universal property of `PrecoverSpace.induced`: `f : X → Y` is a cover map from `instX` to
`instY` if and only if `PrecoverSpace.induced f instY ≤ instX`. -/
theorem isCoverMap_iff_induced_le {X : Type u} {Y : Type v}
    (instX : PrecoverSpace X) (instY : PrecoverSpace Y) {f : X → Y} :
    @IsCoverMap X Y instX instY f ↔ PrecoverSpace.induced f instY ≤ instX := by
  constructor
  · intro hf C hC
    refine @IsCauchyCover.of_refines X instX _ _ (hf hC) ?_
    rintro _ ⟨V, ⟨U, hUC, hVU⟩, rfl⟩; exact ⟨U, hUC, hVU⟩
  · intro hle D hD; exact hle (isCoverMap_induced f instY hD)

/-- Contravariant functoriality of `PrecoverSpace.induced` under composition. -/
theorem PrecoverSpace.induced_comp {X : Type u} {Y : Type v} {Z : Type w}
    (g : X → Y) (f : Y → Z) (instZ : PrecoverSpace Z) :
    PrecoverSpace.induced g (PrecoverSpace.induced f instZ) =
      PrecoverSpace.induced (f ∘ g) instZ := by
  ext C
  change @IsCauchyCover Z instZ
      {V : Set Z | ∃ U ∈ {U : Set Y | ∃ W ∈ C, g ⁻¹' U ⊆ W}, f ⁻¹' V ⊆ U} ↔
    @IsCauchyCover Z instZ {V : Set Z | ∃ W ∈ C, (f ∘ g) ⁻¹' V ⊆ W}
  have hset : {V : Set Z | ∃ U ∈ {U : Set Y | ∃ W ∈ C, g ⁻¹' U ⊆ W}, f ⁻¹' V ⊆ U} =
      {V : Set Z | ∃ W ∈ C, (f ∘ g) ⁻¹' V ⊆ W} := by
    ext V; constructor
    · rintro ⟨U, ⟨W, hWC, hUW⟩, hVU⟩; exact ⟨W, hWC, (preimage_mono hVU).trans hUW⟩
    · rintro ⟨W, hWC, hVW⟩; exact ⟨f ⁻¹' V, ⟨W, hWC, hVW⟩, Subset.rfl⟩
  rw [hset]

/-- Universal property for maps into a transferred precover space structure. -/
theorem isCoverMap_into_induced_iff {Z : Type u} {X : Type v} {Y : Type w}
    [instZ : PrecoverSpace Z] (f : X → Y) (instY : PrecoverSpace Y) {g : Z → X} :
    @IsCoverMap Z X instZ (PrecoverSpace.induced f instY) g ↔
      @IsCoverMap Z Y instZ instY (f ∘ g) := by
  rw [isCoverMap_iff_induced_le, isCoverMap_iff_induced_le, PrecoverSpace.induced_comp]

/-- Initial precover space structure on `X` induced by a family of maps `(f i : X → Y i)`. -/
@[instance_reducible]
def PrecoverSpace.initialLift {ι : Sort*} {X : Type u} {Y : ι → Type v}
    (f : ∀ i, X → Y i) (instY : ∀ i, PrecoverSpace (Y i)) : PrecoverSpace X :=
  ⨆ i, PrecoverSpace.induced (f i) (instY i)

/-- Each structural map `f i` out of `PrecoverSpace.initialLift f instY` is a cover map. -/
theorem isCoverMap_initialLift_proj {ι : Sort*} {X : Type u} {Y : ι → Type v}
    (f : ∀ i, X → Y i) (instY : ∀ i, PrecoverSpace (Y i)) (i : ι) :
    @IsCoverMap X (Y i) (PrecoverSpace.initialLift f instY) (instY i) (f i) :=
  (isCoverMap_iff_induced_le _ _).mpr (le_iSup (fun j ↦ PrecoverSpace.induced (f j) (instY j)) i)

/-- Topological-category initial-lift universal property for `PrecoverSpace.initialLift`: a map
`g : Z → X` is a cover map if and only if `f i ∘ g` is a cover map for every `i`. -/
theorem isCoverMap_initialLift_iff {ι : Sort*} {Z : Type w} {X : Type u} {Y : ι → Type v}
    [instZ : PrecoverSpace Z] (f : ∀ i, X → Y i) (instY : ∀ i, PrecoverSpace (Y i)) {g : Z → X} :
    @IsCoverMap Z X instZ (PrecoverSpace.initialLift f instY) g ↔
      ∀ i, @IsCoverMap Z (Y i) instZ (instY i) (f i ∘ g) := by
  simp only [isCoverMap_iSup_iff, isCoverMap_into_induced_iff]

/-- Uniqueness of the initial precover structure for any family `(f i : X → Y i)`. -/
theorem PrecoverSpace.eq_initialLift_of_forall_isCoverMap_iff {ι : Sort*} {X : Type u}
    {Y : ι → Type v} (f : ∀ i, X → Y i) (instY : ∀ i, PrecoverSpace (Y i)) (c : PrecoverSpace X)
    (hc : ∀ (Z : Type u) (instZ : PrecoverSpace Z) (g : Z → X),
      @IsCoverMap Z X instZ c g ↔ ∀ i, @IsCoverMap Z (Y i) instZ (instY i) (f i ∘ g)) :
    c = PrecoverSpace.initialLift f instY := by
  apply le_antisymm
  · have h1 := (hc X (PrecoverSpace.initialLift f instY) id).mpr
      (fun i ↦ isCoverMap_initialLift_proj f instY i)
    intro C hC; have h1' := h1 hC; rwa [image_preimage_id] at h1'
  · have h2 := (@isCoverMap_initialLift_iff _ X X Y c f instY id).mpr
      ((hc X c id).mp (@isCoverMap_id X c))
    intro C hC; have h2' := h2 hC; rwa [image_preimage_id] at h2'

/-- Predicate asserting that a `PrecoverSpace` structure satisfies the `CoverSpace` regularity
axiom `(CR)`. -/
def PrecoverSpace.IsRegular {X : Type u} (c : PrecoverSpace X) : Prop :=
  ∀ ⦃C : Set (Set X)⦄, C ∈ c.cauchyCovers →
    {V : Set X | ∃ U ∈ C, @CoverRatherBelow X c V U} ∈ c.cauchyCovers

/-- Upgrade a regular `PrecoverSpace` structure to a `CoverSpace`. -/
@[instance_reducible]
def PrecoverSpace.IsRegular.toCoverSpace {X : Type u} {c : PrecoverSpace X}
    (hc : c.IsRegular) : CoverSpace X where
  __ := c
  ratherBelow_mem := hc

/-- Every `CoverSpace` has a regular underlying `PrecoverSpace`. -/
theorem CoverSpace.isRegular_toPrecoverSpace {X : Type u} (c : CoverSpace X) :
    c.toPrecoverSpace.IsRegular :=
  c.ratherBelow_mem

/-- `PrecoverSpace.IsRegular` holds iff `c` is the underlying precover space of a `CoverSpace`. -/
theorem PrecoverSpace.isRegular_iff_exists_coverSpace {X : Type u} {c : PrecoverSpace X} :
    c.IsRegular ↔ ∃ d : CoverSpace X, d.toPrecoverSpace = c :=
  ⟨fun hc ↦ ⟨hc.toCoverSpace, rfl⟩, fun ⟨d, hd⟩ ↦ hd ▸ d.ratherBelow_mem⟩

/-- Cover spaces are closed under arbitrary joins `sSup` in `PrecoverSpace X`
(proved via `precoverClosure_regular_of_subbase`). -/
theorem PrecoverSpace.isRegular_sSup {X : Type u} {S : Set (PrecoverSpace X)}
    (hS : ∀ c ∈ S, c.IsRegular) : (sSup S).IsRegular := by
  let s := sSup S
  refine precoverClosure_regular_of_subbase (r := @CoverRatherBelow X s)
    (@CoverRatherBelow.univ_right X s Set.univ)
    (fun _ _ _ hWV hVU ↦ @CoverRatherBelow.mono_right X s _ _ _ hWV hVU)
    (fun _ _ _ _ h₁ h₂ ↦ @CoverRatherBelow.inter X s _ _ _ _ h₁ h₂) ?_
  rintro C ⟨_, ⟨c, rfl⟩, _, ⟨hcS, rfl⟩, hCc⟩
  have hcle : c ≤ s := le_sSup hcS
  refine PrecoverClosure.of_refines (PrecoverClosure.of_mem (mem_biUnion hcS (hS c hcS hCc))) ?_
  rintro V ⟨U, hUC, hVU⟩
  exact ⟨V, ⟨U, hUC, hcle hVU⟩, Subset.rfl⟩

/-- Cover spaces are closed under indexed joins `iSup` in `PrecoverSpace X`. -/
theorem PrecoverSpace.isRegular_iSup {ι : Sort*} {X : Type u} {c : ι → PrecoverSpace X}
    (hc : ∀ i, (c i).IsRegular) : (⨆ i, c i).IsRegular := by
  change (sSup (Set.range c)).IsRegular
  exact PrecoverSpace.isRegular_sSup (forall_mem_range.mpr hc)

/-- Cover spaces are closed under binary joins `c₁ ⊔ c₂` in `PrecoverSpace X`. -/
theorem PrecoverSpace.isRegular_sup {X : Type u} {c₁ c₂ : PrecoverSpace X}
    (hc₁ : c₁.IsRegular) (hc₂ : c₂.IsRegular) : (c₁ ⊔ c₂).IsRegular := by
  rw [← sSup_pair]
  exact PrecoverSpace.isRegular_sSup (forall_mem_insert.mpr ⟨hc₁, forall_eq.mpr hc₂⟩)

/-- Transferred (induced) cover space structure on `X` along `f : X → Y` when `Y` is a
`CoverSpace`. -/
@[instance_reducible]
def CoverSpace.induced {X : Type u} {Y : Type v} (f : X → Y) (instY : CoverSpace Y) :
    CoverSpace X where
  __ := PrecoverSpace.induced f instY.toPrecoverSpace
  ratherBelow_mem C hC := by
    let cX := PrecoverSpace.induced f instY.toPrecoverSpace
    have hf : @IsCoverMap X Y cX instY.toPrecoverSpace f :=
      isCoverMap_induced f instY.toPrecoverSpace
    refine @IsCauchyCover.mono Y instY.toPrecoverSpace _ _
      (@IsCauchyCover.ratherBelow Y instY _ hC) ?_
    rintro V₁ ⟨V, ⟨U, hUC, hVU⟩, hV₁V⟩
    refine ⟨f ⁻¹' V₁, ⟨U, hUC, ?_⟩, Subset.rfl⟩
    exact @CoverRatherBelow.mono_right X cX _ _ _
      (@IsCoverMap.coverRatherBelow_preimage X Y cX instY.toPrecoverSpace f hf _ _ hV₁V) hVU

@[simp]
theorem CoverSpace.induced_toPrecoverSpace {X : Type u} {Y : Type v}
    (f : X → Y) (instY : CoverSpace Y) :
    (CoverSpace.induced f instY).toPrecoverSpace =
      PrecoverSpace.induced f instY.toPrecoverSpace :=
  rfl

/-- Canonical initial `PrecoverSpace` structure on a binary product `X × Y`. -/
instance {X : Type u} {Y : Type v} [instX : PrecoverSpace X] [instY : PrecoverSpace Y] :
    PrecoverSpace (X × Y) :=
  PrecoverSpace.induced Prod.fst instX ⊔ PrecoverSpace.induced Prod.snd instY

/-- Canonical initial `CoverSpace` structure on a binary product `X × Y`. -/
instance {X : Type u} {Y : Type v} [instX : CoverSpace X] [instY : CoverSpace Y] :
    CoverSpace (X × Y) where
  __ := (inferInstance : PrecoverSpace (X × Y))
  ratherBelow_mem :=
    PrecoverSpace.isRegular_sup
      (CoverSpace.induced Prod.fst instX).isRegular_toPrecoverSpace
      (CoverSpace.induced Prod.snd instY).isRegular_toPrecoverSpace

/-- The first projection `Prod.fst : X × Y → X` is a cover map. -/
@[simp]
theorem isCoverMap_fst {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y] :
    IsCoverMap (Prod.fst : X × Y → X) :=
  (isCoverMap_iff_induced_le _ _).mpr le_sup_left

/-- The second projection `Prod.snd : X × Y → Y` is a cover map. -/
@[simp]
theorem isCoverMap_snd {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y] :
    IsCoverMap (Prod.snd : X × Y → Y) :=
  (isCoverMap_iff_induced_le _ _).mpr le_sup_right

/-- Universal property of the binary product precover space: `x ↦ (f x, g x)` is a cover map iff
both `f` and `g` are cover maps. -/
@[simp]
theorem isCoverMap_prodMk_iff {Z : Type u} {X : Type v} {Y : Type w}
    [PrecoverSpace Z] [instX : PrecoverSpace X] [instY : PrecoverSpace Y]
    {f : Z → X} {g : Z → Y} :
    IsCoverMap (fun z ↦ (f z, g z)) ↔ IsCoverMap f ∧ IsCoverMap g :=
  (isCoverMap_sup_iff
    (c₁ := PrecoverSpace.induced Prod.fst instX)
    (c₂ := PrecoverSpace.induced Prod.snd instY)).trans
    (and_congr (isCoverMap_into_induced_iff Prod.fst instX)
      (isCoverMap_into_induced_iff Prod.snd instY))

/-- Pairing two cover maps `f : Z → X` and `g : Z → Y` yields a cover map `Z → X × Y`. -/
theorem IsCoverMap.prodMk {Z : Type u} {X : Type v} {Y : Type w}
    [PrecoverSpace Z] [PrecoverSpace X] [PrecoverSpace Y]
    {f : Z → X} {g : Z → Y} (hf : IsCoverMap f) (hg : IsCoverMap g) :
    IsCoverMap (fun z ↦ (f z, g z)) :=
  isCoverMap_prodMk_iff.mpr ⟨hf, hg⟩

/-- Product of two cover maps `Prod.map f g : X × X' → Y × Y'` is a cover map. -/
theorem IsCoverMap.prodMap {X : Type u} {Y : Type v} {X' : Type w} {Y' : Type u'}
    [PrecoverSpace X] [PrecoverSpace Y] [PrecoverSpace X'] [PrecoverSpace Y']
    {f : X → Y} {g : X' → Y'} (hf : IsCoverMap f) (hg : IsCoverMap g) :
    IsCoverMap (Prod.map f g) :=
  (hf.comp isCoverMap_fst).prodMk (hg.comp isCoverMap_snd)

/-- Subbase of preimages of Cauchy covers along `Prod.fst` and `Prod.snd` on `X × Y`. -/
def prodSubbase (X : Type u) (Y : Type v) [PrecoverSpace X] [PrecoverSpace Y] :
    Set (Set (Set (X × Y))) :=
  {E | ∃ C : Set (Set X), IsCauchyCover C ∧ E = (fun U ↦ Prod.fst ⁻¹' U) '' C} ∪
    {E | ∃ D : Set (Set Y), IsCauchyCover D ∧ E = (fun V ↦ Prod.snd ⁻¹' V) '' D}

/-- Every member of `prodSubbase X Y` is a cover of `X × Y`. -/
theorem isPrecoverSubbase_prodSubbase (X : Type u) (Y : Type v)
    [PrecoverSpace X] [PrecoverSpace Y] : IsPrecoverSubbase (prodSubbase X Y) := by
  rintro E (⟨C, hC, rfl⟩ | ⟨D, hD, rfl⟩)
  · exact (isCoverMap_fst hC).isSetCover
  · exact (isCoverMap_snd hD).isSetCover

/-- The Cauchy covers of `X × Y` are generated by preimages of Cauchy covers along `Prod.fst` and
`Prod.snd`. -/
theorem cauchyCovers_prod_eq_precoverClosure (X : Type u) (Y : Type v)
    [instX : PrecoverSpace X] [instY : PrecoverSpace Y] :
    PrecoverSpace.cauchyCovers (X := X × Y) = precoverClosure (prodSubbase X Y) := by
  apply Subset.antisymm
  · let cSub := PrecoverSpace.ofSubbase (prodSubbase X Y) (isPrecoverSubbase_prodSubbase X Y)
    have hfst : PrecoverSpace.induced Prod.fst instX ≤ cSub :=
      (isCoverMap_iff_induced_le cSub instX).mp fun C hC ↦
        PrecoverClosure.of_mem (Or.inl ⟨C, hC, rfl⟩)
    have hsnd : PrecoverSpace.induced Prod.snd instY ≤ cSub :=
      (isCoverMap_iff_induced_le cSub instY).mp fun D hD ↦
        PrecoverClosure.of_mem (Or.inr ⟨D, hD, rfl⟩)
    exact sup_le hfst hsnd
  · refine precoverClosure_subset_cauchyCovers inferInstance ?_
    rintro E (⟨C, hC, rfl⟩ | ⟨D, hD, rfl⟩)
    · exact isCoverMap_fst hC
    · exact isCoverMap_snd hD

/-- Canonical initial `PrecoverSpace` structure on an indexed product `∀ i : ι, X i`. -/
instance {ι : Type u} {X : ι → Type v} [inst : ∀ i, PrecoverSpace (X i)] :
    PrecoverSpace (∀ i, X i) :=
  ⨆ i, PrecoverSpace.induced (fun x ↦ x i) (inst i)

/-- Canonical initial `CoverSpace` structure on an indexed product `∀ i : ι, X i`. -/
instance {ι : Type u} {X : ι → Type v} [inst : ∀ i, CoverSpace (X i)] :
    CoverSpace (∀ i, X i) where
  __ := (inferInstance : PrecoverSpace (∀ i, X i))
  ratherBelow_mem :=
    PrecoverSpace.isRegular_iSup fun i ↦
      (CoverSpace.induced (fun x : ∀ j, X j ↦ x i) (inst i)).isRegular_toPrecoverSpace

/-- Coordinate evaluation `(fun x ↦ x i) : (∀ j, X j) → X i` is a cover map. -/
@[simp]
theorem isCoverMap_eval {ι : Type u} {X : ι → Type v} [inst : ∀ i, PrecoverSpace (X i)] (i : ι) :
    IsCoverMap (fun x : ∀ j, X j ↦ x i) :=
  (isCoverMap_iff_induced_le _ _).mpr
    (le_iSup (fun j ↦ PrecoverSpace.induced (fun x : ∀ k, X k ↦ x j) (inst j)) i)

/-- Universal property of the Pi precover space: `z ↦ fun i ↦ f i z` is a cover map iff each
component `f i` is a cover map. -/
@[simp]
theorem isCoverMap_pi_iff {ι : Type u} {Z : Type w} {X : ι → Type v}
    [PrecoverSpace Z] [∀ i, PrecoverSpace (X i)] {f : ∀ i, Z → X i} :
    IsCoverMap (fun z i ↦ f i z) ↔ ∀ i, IsCoverMap (f i) :=
  isCoverMap_initialLift_iff (fun (i : ι) (x : ∀ j, X j) ↦ x i) _

/-- Subbase of coordinate preimages of Cauchy covers on `∀ i : ι, X i`. -/
def piSubbase {ι : Type u} (X : ι → Type v) [∀ i, PrecoverSpace (X i)] :
    Set (Set (Set (∀ i, X i))) :=
  ⋃ i : ι, {E | ∃ C : Set (Set (X i)),
    IsCauchyCover C ∧ E = (fun U ↦ (fun x : ∀ j, X j ↦ x i) ⁻¹' U) '' C}

/-- Every member of `piSubbase X` is a cover of `∀ i, X i`. -/
theorem isPrecoverSubbase_piSubbase {ι : Type u} (X : ι → Type v) [∀ i, PrecoverSpace (X i)] :
    IsPrecoverSubbase (piSubbase X) := by
  rintro E ⟨_, ⟨i, rfl⟩, C, hC, rfl⟩
  exact (isCoverMap_eval i hC).isSetCover

/-- The Cauchy covers of `∀ i, X i` are generated by coordinate preimages of Cauchy covers. -/
theorem cauchyCovers_pi_eq_precoverClosure {ι : Type u} (X : ι → Type v)
    [inst : ∀ i, PrecoverSpace (X i)] :
    PrecoverSpace.cauchyCovers (X := ∀ i, X i) = precoverClosure (piSubbase X) := by
  apply Subset.antisymm
  · let cSub := PrecoverSpace.ofSubbase (piSubbase X) (isPrecoverSubbase_piSubbase X)
    refine iSup_le fun i ↦ (isCoverMap_iff_induced_le cSub (inst i)).mp fun C hC ↦ ?_
    exact PrecoverClosure.of_mem (mem_iUnion.mpr ⟨i, C, hC, rfl⟩)
  · refine precoverClosure_subset_cauchyCovers inferInstance ?_
    rintro E ⟨_, ⟨i, rfl⟩, C, hC, rfl⟩
    exact isCoverMap_eval i hC

/-- Canonical subspace `PrecoverSpace` structure on a subset `s : Set X`. -/
instance {X : Type u} [inst : PrecoverSpace X] (s : Set X) : PrecoverSpace s :=
  PrecoverSpace.induced (Subtype.val : s → X) inst

/-- Canonical subspace `CoverSpace` structure on a subset `s : Set X`. -/
instance {X : Type u} [inst : CoverSpace X] (s : Set X) : CoverSpace s :=
  CoverSpace.induced (Subtype.val : s → X) inst

/-- The subspace inclusion `Subtype.val : s → X` is a cover map. -/
@[simp]
theorem isCoverMap_subtypeVal {X : Type u} [PrecoverSpace X] {s : Set X} :
    IsCoverMap (Subtype.val : s → X) :=
  isCoverMap_induced Subtype.val ‹_›

/-- Universal property of the subspace precover structure on `s : Set X`. -/
@[simp]
theorem isCoverMap_subtypeMk_iff {Z : Type u} {X : Type v} [PrecoverSpace Z] [PrecoverSpace X]
    {s : Set X} {f : Z → X} (hf : ∀ z, f z ∈ s) :
    IsCoverMap (fun z ↦ (⟨f z, hf z⟩ : s)) ↔ IsCoverMap f :=
  isCoverMap_into_induced_iff Subtype.val ‹_›

/-- Characterization of Cauchy covers in a subspace `s : Set X`. -/
theorem isCauchyCover_subtype_iff {X : Type u} [PrecoverSpace X] {s : Set X} {C : Set (Set s)} :
    IsCauchyCover C ↔ IsCauchyCover {V : Set X | ∃ U ∈ C, (Subtype.val : s → X) ⁻¹' V ⊆ U} :=
  Iff.rfl

/-! ### Reflectiveness of $\mathbf{Cov}$ in $\mathbf{Precov}$ -/

/-- Reflection $R(X)$ of a precover space structure `c` on `X` into a `CoverSpace X`, defined as
the join in `PrecoverSpace X` of all cover space structures `d` on `X` with
`d.toPrecoverSpace ≤ c`. -/
@[instance_reducible]
def PrecoverSpace.reflect {X : Type u} (c : PrecoverSpace X) : CoverSpace X :=
  (PrecoverSpace.isRegular_sSup
    (S := (fun d : CoverSpace X ↦ d.toPrecoverSpace) '' {d : CoverSpace X | d.toPrecoverSpace ≤ c})
    (by
      rintro _ ⟨d, _, rfl⟩
      exact d.isRegular_toPrecoverSpace)).toCoverSpace

/-- The reflected cover space structure is contained in `c`. -/
theorem PrecoverSpace.reflect_toPrecoverSpace_le {X : Type u} (c : PrecoverSpace X) :
    (c.reflect).toPrecoverSpace ≤ c := by
  change sSup ((fun d : CoverSpace X ↦ d.toPrecoverSpace) ''
    {d : CoverSpace X | d.toPrecoverSpace ≤ c}) ≤ c
  exact sSup_le (by rintro _ ⟨d, hd, rfl⟩; exact hd)

/-- Universal order property of `PrecoverSpace.reflect`: a cover space structure `d` satisfies
`d.toPrecoverSpace ≤ (c.reflect).toPrecoverSpace` if and only if `d.toPrecoverSpace ≤ c`. -/
theorem PrecoverSpace.le_reflect_iff {X : Type u} {c : PrecoverSpace X} {d : CoverSpace X} :
    d.toPrecoverSpace ≤ (c.reflect).toPrecoverSpace ↔ d.toPrecoverSpace ≤ c := by
  refine ⟨fun h ↦ h.trans c.reflect_toPrecoverSpace_le, fun h ↦ ?_⟩
  change d.toPrecoverSpace ≤ sSup ((fun d' : CoverSpace X ↦ d'.toPrecoverSpace) ''
    {d' : CoverSpace X | d'.toPrecoverSpace ≤ c})
  exact le_sSup ⟨d, h, rfl⟩

/-- When `c` already satisfies `(CR)`, its reflection coincides with `c`. -/
theorem PrecoverSpace.reflect_eq_self {X : Type u} {c : PrecoverSpace X} (hc : c.IsRegular) :
    (c.reflect).toPrecoverSpace = c :=
  le_antisymm c.reflect_toPrecoverSpace_le
    (PrecoverSpace.le_reflect_iff (d := hc.toCoverSpace).mpr le_rfl)

/-- Reflecting the underlying precover space of a `CoverSpace` returns the same `CoverSpace`. -/
@[simp]
theorem CoverSpace.reflect_toPrecoverSpace {X : Type u} (d : CoverSpace X) :
    d.toPrecoverSpace.reflect = d :=
  CoverSpace.ext (congrArg (fun p : PrecoverSpace X ↦ p.cauchyCovers)
    (PrecoverSpace.reflect_eq_self d.isRegular_toPrecoverSpace))

/-- The identity function `X → X` is a cover map from `c` to `(c.reflect).toPrecoverSpace`. -/
theorem isCoverMap_id_reflect {X : Type u} (c : PrecoverSpace X) :
    @IsCoverMap X X c (c.reflect).toPrecoverSpace id := by
  intro D hD
  rw [image_preimage_id]
  exact c.reflect_toPrecoverSpace_le hD

/-- Universal property of `PrecoverSpace.reflect`: for any cover space `Y`, `f : X → Y` is a cover
map out of `c.reflect` if and only if `f` is a cover map out of `c`. -/
@[simp]
theorem isCoverMap_reflect_iff {X : Type u} {Y : Type v} (c : PrecoverSpace X)
    [instY : CoverSpace Y] {f : X → Y} :
    @IsCoverMap X Y (c.reflect).toPrecoverSpace instY.toPrecoverSpace f ↔
      @IsCoverMap X Y c instY.toPrecoverSpace f := by
  rw [isCoverMap_iff_induced_le, isCoverMap_iff_induced_le,
    ← CoverSpace.induced_toPrecoverSpace f instY, PrecoverSpace.le_reflect_iff]

/-- The reflector functor $R : \mathbf{Precov} \to \mathbf{Cov}$. -/
def precovReflector : PrecovCat.{u} ⥤ CovCat.{u} where
  obj X := @CovCat.of X X.str.reflect
  map {X Y} f :=
    let hf : @IsCoverMap X Y X.str (Y.str.reflect).toPrecoverSpace f :=
      @IsCoverMap.comp X Y Y X.str Y.str (Y.str.reflect).toPrecoverSpace
        id f (isCoverMap_id_reflect Y.str) f.hom.isCoverMap
    ⟨@CoverMap.mk X Y (X.str.reflect).toPrecoverSpace (Y.str.reflect).toPrecoverSpace
      f ((@isCoverMap_reflect_iff X Y X.str Y.str.reflect f).mpr hf)⟩

/-- Adjunction `precovReflector ⊣ covToPrecov` with identity underlying unit and counit maps. -/
def precovReflectorAdjunction : precovReflector.{u} ⊣ covToPrecov.{u} where
  unit :=
    { app := fun X ↦
        ⟨@CoverMap.mk X X X.str (X.str.reflect).toPrecoverSpace id (isCoverMap_id_reflect X.str)⟩
      naturality := fun _ _ _ ↦ by ext; rfl }
  counit :=
    { app := fun Y ↦
        ⟨@CoverMap.mk Y Y (Y.str.toPrecoverSpace.reflect).toPrecoverSpace Y.str.toPrecoverSpace id
          ((@isCoverMap_reflect_iff Y Y Y.str.toPrecoverSpace Y.str id).mpr
            (@isCoverMap_id Y Y.str.toPrecoverSpace))⟩
      naturality := fun _ _ _ ↦ by ext; rfl }
  left_triangle_components _ := by ext; rfl
  right_triangle_components _ := by ext; rfl

/-- The unit of `precovReflectorAdjunction` acts as the identity on underlying points. -/
theorem precovReflectorAdjunction_unit_apply (X : PrecovCat.{u}) (x : X) :
    precovReflectorAdjunction.unit.app X x = (x : covToPrecov.obj (precovReflector.obj X)) := rfl

/-- The counit of `precovReflectorAdjunction` acts as the identity on underlying points. -/
theorem precovReflectorAdjunction_counit_apply (Y : CovCat.{u})
    (y : precovReflector.obj (covToPrecov.obj Y)) :
    precovReflectorAdjunction.counit.app Y y = (y : Y) := rfl

/-- Proposition `regular-reflective`: the category $\mathbf{Cov}$ of cover spaces is reflective in
$\mathbf{Precov}$. -/
instance : Reflective covToPrecov.{u} where
  L := precovReflector.{u}
  adj := precovReflectorAdjunction.{u}

/-- Initial `CoverSpace` structure on `X` induced by any family `(f i : X → Y i)` into cover
spaces, establishing that $\mathbf{Cov}$ is a topological category. -/
@[instance_reducible]
def CoverSpace.initialLift {ι : Sort*} {X : Type u} {Y : ι → Type v}
    (f : ∀ i, X → Y i) (instY : ∀ i, CoverSpace (Y i)) : CoverSpace X where
  __ := PrecoverSpace.initialLift f (fun i ↦ (instY i).toPrecoverSpace)
  ratherBelow_mem :=
    PrecoverSpace.isRegular_iSup fun i ↦
      (CoverSpace.induced (f i) (instY i)).isRegular_toPrecoverSpace

@[simp]
theorem CoverSpace.initialLift_toPrecoverSpace {ι : Sort*} {X : Type u} {Y : ι → Type v}
    (f : ∀ i, X → Y i) (instY : ∀ i, CoverSpace (Y i)) :
    (CoverSpace.initialLift f instY).toPrecoverSpace =
      PrecoverSpace.initialLift f (fun i ↦ (instY i).toPrecoverSpace) := rfl

/-- Initial-lift universal property in $\mathbf{Cov}$: a function `g : Z → X` is a cover map into
`CoverSpace.initialLift f instY` if and only if `f i ∘ g` is a cover map for every `i`. -/
theorem CoverSpace.isCoverMap_initialLift_iff {ι : Sort*} {Z : Type w} {X : Type u}
    {Y : ι → Type v} [instZ : PrecoverSpace Z] (f : ∀ i, X → Y i)
    (instY : ∀ i, CoverSpace (Y i)) {g : Z → X} :
    @IsCoverMap Z X instZ (CoverSpace.initialLift f instY).toPrecoverSpace g ↔
      ∀ i, @IsCoverMap Z (Y i) instZ (instY i).toPrecoverSpace (f i ∘ g) :=
  Papers.arxiv_2412_20835.isCoverMap_initialLift_iff f (fun i ↦ (instY i).toPrecoverSpace)

/-- Uniqueness of the initial `CoverSpace` structure for any structured source `(f i : X → Y i)`
into cover spaces. -/
theorem CoverSpace.eq_initialLift_of_forall_isCoverMap_iff {ι : Sort*} {X : Type u}
    {Y : ι → Type v} (f : ∀ i, X → Y i) (instY : ∀ i, CoverSpace (Y i)) (c : CoverSpace X)
    (hc : ∀ (Z : Type u) (instZ : CoverSpace Z) (g : Z → X),
      @IsCoverMap Z X instZ.toPrecoverSpace c.toPrecoverSpace g ↔
        ∀ i, @IsCoverMap Z (Y i) instZ.toPrecoverSpace (instY i).toPrecoverSpace (f i ∘ g)) :
    c = CoverSpace.initialLift f instY := by
  have heq : c.toPrecoverSpace = (CoverSpace.initialLift f instY).toPrecoverSpace := by
    apply le_antisymm
    · have h1 := (hc X (CoverSpace.initialLift f instY) id).mpr
        (fun i ↦ isCoverMap_initialLift_proj f (fun j ↦ (instY j).toPrecoverSpace) i)
      intro C hC; have h1' := h1 hC; rwa [image_preimage_id] at h1'
    · have h2 := (@CoverSpace.isCoverMap_initialLift_iff _ X X Y c.toPrecoverSpace f instY id).mpr
        ((hc X c id).mp (@isCoverMap_id X c.toPrecoverSpace))
      intro C hC; have h2' := h2 hC; rwa [image_preimage_id] at h2'
  exact CoverSpace.ext (congrArg (fun p : PrecoverSpace X ↦ p.cauchyCovers) heq)

/-! ### Cover embeddings, regular monomorphisms, and products of embeddings -/

/-- A function `f : X → Y` between precover spaces is a cover embedding if `f` is a cover map and
every Cauchy cover `C` of `X` pushes forward to a Cauchy cover
`{V : Set Y | ∃ U ∈ C, f ⁻¹' V ⊆ U}` of `Y`. -/
def IsCoverEmbedding {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    (f : X → Y) : Prop :=
  IsCoverMap f ∧
    ∀ ⦃C : Set (Set X)⦄, IsCauchyCover C → IsCauchyCover {V : Set Y | ∃ U ∈ C, f ⁻¹' V ⊆ U}

theorem isCoverEmbedding_def {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    (f : X → Y) :
    IsCoverEmbedding f = (IsCoverMap f ∧
      ∀ ⦃C : Set (Set X)⦄, IsCauchyCover C → IsCauchyCover {V : Set Y | ∃ U ∈ C, f ⁻¹' V ⊆ U}) :=
  rfl

/-- Unfolding equivalence for `IsCoverEmbedding`. -/
theorem isCoverEmbedding_iff {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    {f : X → Y} :
    IsCoverEmbedding f ↔ IsCoverMap f ∧
      ∀ C : Set (Set X), IsCauchyCover C → IsCauchyCover {V : Set Y | ∃ U ∈ C, f ⁻¹' V ⊆ U} :=
  Iff.rfl

/-- Every cover embedding is a cover map. -/
theorem IsCoverEmbedding.isCoverMap {X : Type u} {Y : Type v} [PrecoverSpace X] [PrecoverSpace Y]
    {f : X → Y} (hf : IsCoverEmbedding f) : IsCoverMap f := hf.1

/-- Pushforward of Cauchy covers along a cover embedding. -/
theorem IsCoverEmbedding.isCauchyCover_induced {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] {f : X → Y} (hf : IsCoverEmbedding f)
    {C : Set (Set X)} (hC : IsCauchyCover C) :
    IsCauchyCover {V : Set Y | ∃ U ∈ C, f ⁻¹' V ⊆ U} := hf.2 hC

/-- `f : X → Y` is a cover embedding if and only if the precover space structure on `X` coincides
with the transferred structure `PrecoverSpace.induced f instY`. -/
theorem isCoverEmbedding_iff_eq_induced {X : Type u} {Y : Type v}
    [instX : PrecoverSpace X] [instY : PrecoverSpace Y] {f : X → Y} :
    IsCoverEmbedding f ↔ instX = PrecoverSpace.induced f instY := by
  rw [isCoverEmbedding_iff, isCoverMap_iff_induced_le]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm (fun C hC ↦ h₂ C hC) h₁, ?_⟩
  rintro rfl
  exact ⟨le_rfl, fun _ hC ↦ hC⟩

/-- Cover-space form of `isCoverEmbedding_iff_eq_induced`. -/
theorem isCoverEmbedding_iff_eq_coverSpace_induced {X : Type u} {Y : Type v}
    [instX : CoverSpace X] [instY : CoverSpace Y] {f : X → Y} :
    IsCoverEmbedding f ↔ instX = CoverSpace.induced f instY := by
  rw [CoverSpace.ext_iff, isCoverEmbedding_iff_eq_induced, PrecoverSpace.ext_iff]

/-- Universal property of cover embeddings: `g : Z → X` is a cover map iff `f ∘ g` is a cover
map. -/
theorem IsCoverEmbedding.isCoverMap_comp_iff {Z : Type u} {X : Type v} {Y : Type w}
    [PrecoverSpace Z] [instX : PrecoverSpace X] [instY : PrecoverSpace Y]
    {f : X → Y} (hf : IsCoverEmbedding f) {g : Z → X} :
    IsCoverMap g ↔ IsCoverMap (f ∘ g) := by
  rw [isCoverEmbedding_iff_eq_induced.mp hf]
  exact isCoverMap_into_induced_iff f instY

/-- The identity function on any precover space is a cover embedding. -/
@[simp]
theorem isCoverEmbedding_id (X : Type u) [PrecoverSpace X] : IsCoverEmbedding (id : X → X) :=
  ⟨isCoverMap_id X, fun _ hC ↦ hC.mono fun U hU ↦ ⟨U, hU, Subset.rfl⟩⟩

/-- Cover embeddings are closed under composition. -/
theorem IsCoverEmbedding.comp {X : Type u} {Y : Type v} {Z : Type w}
    [instX : PrecoverSpace X] [instY : PrecoverSpace Y] [instZ : PrecoverSpace Z]
    {g : Y → Z} {f : X → Y} (hg : IsCoverEmbedding g) (hf : IsCoverEmbedding f) :
    IsCoverEmbedding (g ∘ f) := by
  rw [isCoverEmbedding_iff_eq_induced] at hf hg ⊢
  rw [hf, hg, PrecoverSpace.induced_comp]

/-- The subspace inclusion `Subtype.val : s → X` is a cover embedding. -/
@[simp]
theorem isCoverEmbedding_subtypeVal {X : Type u} [PrecoverSpace X] (s : Set X) :
    IsCoverEmbedding (Subtype.val : s → X) :=
  isCoverEmbedding_iff_eq_induced.mpr rfl

/-- In `PrecovCat`, a morphism is a regular monomorphism if and only if it is an injective cover
embedding. -/
theorem PrecovCat.isRegularMono_iff {X Y : PrecovCat.{u}} (f : X ⟶ Y) :
    IsRegularMono f ↔ Function.Injective f ∧ IsCoverEmbedding f := by
  constructor
  · intro _
    have hinj : Function.Injective f := by
      intro x₁ x₂ hx
      let W : PrecovCat.{u} := PrecovCat.of (DiscreteCover (ULift.{u} Unit))
      let m₁ : W ⟶ X := PrecovCat.ofHom (CoverMap.const W x₁)
      let m₂ : W ⟶ X := PrecovCat.ofHom (CoverMap.const W x₂)
      have hm : m₁ ≫ f = m₂ ≫ f := by ext _; exact hx
      have heq : m₁ = m₂ := (IsRegularMono.getStruct f).mono.right_cancellation m₁ m₂ hm
      exact ConcreteCategory.congr_hom heq (ULift.up ())
    refine ⟨hinj, isCoverEmbedding_iff_eq_induced.mpr (le_antisymm ?_
      ((isCoverMap_iff_induced_le X.str Y.str).mp f.hom.isCoverMap))⟩
    let X' : PrecovCat.{u} := @PrecovCat.of X (PrecoverSpace.induced f Y.str)
    let k : X' ⟶ Y := ⟨@CoverMap.mk X Y (PrecoverSpace.induced f Y.str) Y.str
      f (isCoverMap_induced f Y.str)⟩
    have hk : k ≫ IsRegularMono.left f = k ≫ IsRegularMono.right f := by
      ext x; exact ConcreteCategory.congr_hom (IsRegularMono.w f) x
    let l : X' ⟶ X := IsRegularMono.lift f k hk
    have hl_eq : ∀ x : X, l x = x := fun x ↦
      hinj (ConcreteCategory.congr_hom (IsRegularMono.fac f k hk) x)
    intro C hC
    have hl_id : (l : X → X) = id := funext hl_eq
    have hpre : (fun U ↦ l ⁻¹' U) '' C = C := by rw [hl_id, image_preimage_id]
    exact hpre ▸ l.hom.isCoverMap hC
  · rintro ⟨hinj, hemb⟩
    let Z : PrecovCat.{u} := PrecovCat.of (IndiscreteCover (ULift.{u} Prop))
    let g : Y ⟶ Z := PrecovCat.ofHom
      ⟨fun y ↦ ULift.up (y ∈ Set.range f), isCoverMap_to_indiscrete _⟩
    let h : Y ⟶ Z := PrecovCat.ofHom
      ⟨fun _ ↦ ULift.up True, isCoverMap_to_indiscrete _⟩
    have hw : f ≫ g = f ≫ h := by
      ext x; exact congrArg ULift.up (propext ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩)
    have hmem : ∀ (s : Fork g h) (w : s.pt), ∃ x : X, f x = s.ι w := fun s w ↦ by
      have hgw : ULift.up (s.ι w ∈ Set.range f) = ULift.up True :=
        ConcreteCategory.congr_hom s.condition w
      exact of_eq_true (congrArg ULift.down hgw)
    refine ⟨⟨{
      Z := Z, left := g, right := h, w := hw
      isLimit := Fork.IsLimit.mk (Fork.ofι f hw)
        (fun s ↦
          let lFun : s.pt → X := fun w ↦ (hmem s w).choose
          have hlFun : f ∘ lFun = s.ι := funext fun w ↦ (hmem s w).choose_spec
          PrecovCat.ofHom ⟨lFun, hemb.isCoverMap_comp_iff.mpr (hlFun.symm ▸ s.ι.hom.isCoverMap)⟩)
        (fun s ↦ by ext w; exact (hmem s w).choose_spec)
        (fun s m hm ↦ by
          ext w
          exact hinj ((ConcreteCategory.congr_hom hm w).trans (hmem s w).choose_spec.symm)) }⟩⟩

/-- In `CovCat`, a morphism is a regular monomorphism if and only if it is an injective cover
embedding. -/
theorem CovCat.isRegularMono_iff {X Y : CovCat.{u}} (f : X ⟶ Y) :
    IsRegularMono f ↔ Function.Injective f ∧ IsCoverEmbedding f := by
  constructor
  · intro _
    have hinj : Function.Injective f := by
      intro x₁ x₂ hx
      let W : CovCat.{u} := CovCat.of (DiscreteCover (ULift.{u} Unit))
      let m₁ : W ⟶ X := CovCat.ofHom (CoverMap.const W x₁)
      let m₂ : W ⟶ X := CovCat.ofHom (CoverMap.const W x₂)
      have hm : m₁ ≫ f = m₂ ≫ f := by ext _; exact hx
      have heq : m₁ = m₂ := (IsRegularMono.getStruct f).mono.right_cancellation m₁ m₂ hm
      exact ConcreteCategory.congr_hom heq (ULift.up ())
    refine ⟨hinj, isCoverEmbedding_iff_eq_induced.mpr (le_antisymm ?_
      ((isCoverMap_iff_induced_le X.str.toPrecoverSpace Y.str.toPrecoverSpace).mp
        f.hom.isCoverMap))⟩
    let X' : CovCat.{u} := @CovCat.of X (CoverSpace.induced f Y.str)
    let k : X' ⟶ Y := ⟨@CoverMap.mk X Y (PrecoverSpace.induced f Y.str.toPrecoverSpace)
      Y.str.toPrecoverSpace f (isCoverMap_induced f Y.str.toPrecoverSpace)⟩
    have hk : k ≫ IsRegularMono.left f = k ≫ IsRegularMono.right f := by
      ext x; exact ConcreteCategory.congr_hom (IsRegularMono.w f) x
    let l : X' ⟶ X := IsRegularMono.lift f k hk
    have hl_eq : ∀ x : X, l x = x := fun x ↦
      hinj (ConcreteCategory.congr_hom (IsRegularMono.fac f k hk) x)
    intro C hC
    have hl_id : (l : X → X) = id := funext hl_eq
    have hpre : (fun U ↦ l ⁻¹' U) '' C = C := by rw [hl_id, image_preimage_id]
    exact hpre ▸ l.hom.isCoverMap hC
  · rintro ⟨hinj, hemb⟩
    let Z : CovCat.{u} := CovCat.of (IndiscreteCover (ULift.{u} Prop))
    let g : Y ⟶ Z := CovCat.ofHom
      ⟨fun y ↦ ULift.up (y ∈ Set.range f), isCoverMap_to_indiscrete _⟩
    let h : Y ⟶ Z := CovCat.ofHom
      ⟨fun _ ↦ ULift.up True, isCoverMap_to_indiscrete _⟩
    have hw : f ≫ g = f ≫ h := by
      ext x; exact congrArg ULift.up (propext ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩)
    have hmem : ∀ (s : Fork g h) (w : s.pt), ∃ x : X, f x = s.ι w := fun s w ↦ by
      have hgw : ULift.up (s.ι w ∈ Set.range f) = ULift.up True :=
        ConcreteCategory.congr_hom s.condition w
      exact of_eq_true (congrArg ULift.down hgw)
    refine ⟨⟨{
      Z := Z, left := g, right := h, w := hw
      isLimit := Fork.IsLimit.mk (Fork.ofι f hw)
        (fun s ↦
          let lFun : s.pt → X := fun w ↦ (hmem s w).choose
          have hlFun : f ∘ lFun = s.ι := funext fun w ↦ (hmem s w).choose_spec
          CovCat.ofHom ⟨lFun, hemb.isCoverMap_comp_iff.mpr (hlFun.symm ▸ s.ι.hom.isCoverMap)⟩)
        (fun s ↦ by ext w; exact (hmem s w).choose_spec)
        (fun s m hm ↦ by
          ext w
          exact hinj ((ConcreteCategory.congr_hom hm w).trans (hmem s w).choose_spec.symm)) }⟩⟩

/-- Subbase criterion for cover embeddings: if `B` is a subbase generating the Cauchy covers of `X`
and `f : X → Y` is a cover map such that `{V : Set Y | ∃ U ∈ C, f ⁻¹' V ⊆ U}` is a Cauchy cover of
`Y` for every `C ∈ B`, then `f` is a cover embedding. -/
theorem isCoverEmbedding_of_subbase {X : Type u} {Y : Type v}
    [PrecoverSpace X] [PrecoverSpace Y] {B : Set (Set (Set X))}
    (hB : PrecoverSpace.cauchyCovers (X := X) = precoverClosure B)
    {f : X → Y} (hf : IsCoverMap f)
    (hemb : ∀ C ∈ B, IsCauchyCover {V : Set Y | ∃ U ∈ C, f ⁻¹' V ⊆ U}) :
    IsCoverEmbedding f := by
  refine ⟨hf, fun E hE ↦ ?_⟩
  have hE' : E ∈ precoverClosure B := hB ▸ hE
  clear hE
  induction hE' with
  | of_mem hEB => exact hemb _ hEB
  | univ_singleton =>
    exact isCauchyCover_of_univ_mem ⟨Set.univ, rfl, subset_univ _⟩
  | of_refines _ hCD ih =>
    exact ih.mono fun V ⟨U, hUC, hVU⟩ ↦
      let ⟨U', hU'D, hUU'⟩ := hCD hUC
      ⟨U', hU'D, hVU.trans hUU'⟩
  | @inter C D _ _ ihC ihD =>
    let D' : Set Y → Set (Set Y) := fun U' ↦
      {V' : Set Y | ∃ U ∈ C, ∃ V ∈ D U, f ⁻¹' U' ⊆ U ∧ f ⁻¹' V' ⊆ V}
    have hD' : ∀ U' ∈ {U' : Set Y | ∃ U ∈ C, f ⁻¹' U' ⊆ U}, IsCauchyCover (D' U') := by
      rintro U' ⟨U, hUC, hU'U⟩
      exact (ihD U hUC).mono fun V' ⟨V, hVD, hV'V⟩ ↦ ⟨U, hUC, V, hVD, hU'U, hV'V⟩
    refine (ihC.inter_dep hD').of_refines ?_
    rintro _ ⟨U', _, V', ⟨U, hUC, V, hVD, hU'U, hV'V⟩, rfl⟩
    exact ⟨U' ∩ V', ⟨U ∩ V, ⟨U, hUC, V, hVD, rfl⟩, inter_subset_inter hU'U hV'V⟩, Subset.rfl⟩

/-- Lemma `prod-embedding`: binary products of cover embeddings are cover embeddings. -/
theorem IsCoverEmbedding.prodMap {X : Type u} {Y : Type v} {X' : Type w} {Y' : Type u'}
    [PrecoverSpace X] [PrecoverSpace Y] [PrecoverSpace X'] [PrecoverSpace Y']
    {f : X → Y} {g : X' → Y'} (hf : IsCoverEmbedding f) (hg : IsCoverEmbedding g) :
    IsCoverEmbedding (Prod.map f g) := by
  refine isCoverEmbedding_of_subbase (cauchyCovers_prod_eq_precoverClosure X X')
    (hf.isCoverMap.prodMap hg.isCoverMap) ?_
  rintro E (⟨C, hC, rfl⟩ | ⟨C', hC', rfl⟩)
  · refine (isCoverMap_fst (Y := Y') (hf.isCauchyCover_induced hC)).of_refines ?_
    rintro _ ⟨V, ⟨U, hUC, hVU⟩, rfl⟩
    refine ⟨Prod.fst ⁻¹' V, ⟨Prod.fst ⁻¹' U, mem_image_of_mem _ hUC, ?_⟩, Subset.rfl⟩
    intro p hp
    exact hVU hp
  · refine (isCoverMap_snd (X := Y) (hg.isCauchyCover_induced hC')).of_refines ?_
    rintro _ ⟨V', ⟨U', hU'C', hV'U'⟩, rfl⟩
    refine ⟨Prod.snd ⁻¹' V', ⟨Prod.snd ⁻¹' U', mem_image_of_mem _ hU'C', ?_⟩, Subset.rfl⟩
    intro p hp
    exact hV'U' hp

end Papers.arxiv_2412_20835
