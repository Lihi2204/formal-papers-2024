module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Santos Monteiro, "Algebraic
   Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces",
   arXiv:2412.11011 (v1), https://arxiv.org/abs/2412.11011v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.Compactness.MooreSmithNet
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Core Filter, Net, and Preconvergence Definitions

Foundational set-theoretic filter, preorder-net, and preconvergence-space definitions, convergence
axioms, and bundled continuous maps for Chapters 1--3 of `arXiv:2412.11011v1` ("Algebraic Topology
Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces" by Rodrigo Santos Monteiro).

## Main declarations

- `Papers.arxiv_2412_11011.Filter.IsFilterSets`, `upwardClosure`, `IsFilterBasisSets`,
  `seqTailFilter`, `HasFiniteIntersectionProperty`, `Meshes`: set-theoretic filters, upward
  closures, filter bases, sequence tail filters, the finite intersection property, and meshing.
- `Papers.arxiv_2412_11011.Topology.inducedNetFilter`, `Net`, `IsAASubnet`, `IsNetMixing`:
  induced filters of preorder-indexed nets, bundled directed nets, Aarnes--Andenaes subnets, and
  pointwise mixings of nets.
- `Papers.arxiv_2412_11011.Preconvergence`, `NetOperator`, `Preconvergence.ConvergesFilter`,
  `Preconvergence.ConvergesNet`, `Preconvergence.IsCentered`, `Preconvergence.IsIsotone`,
  `Preconvergence.IsStable`, `Preconvergence.IsConvergence`, `Preconvergence.IsLimit`,
  `Preconvergence.IsKent`, `Preconvergence.IsPseudotopological`, `Preconvergence.IsPretopological`,
  `Preconvergence.IsContinuous`, `Preconvergence.IsContinuousAt`, `Preconvergence.ContinuousMap`:
  preconvergence operators, net limit operators, convergence axioms, and continuous maps.

## Source correspondence

- Preprint: Rodrigo Santos Monteiro, `arXiv:2412.11011v1` (`TCC-Arxiv.tex`):
  Chapter 1 and Section 2.1.

## Formalization Notes

None.
-/

@[expose] public section

section ConvergenceSpaceCore

universe u v w u'

open scoped Topology

/-- A convergence space (limit space) on `X`, assigning to each point `x : X` the filters
converging to `x`, closed under principal filters, finer filters, and binary joins. -/
class ConvergenceSpace (X : Type u) where
  /-- Set of pairs `(𝔵, x)` such that the filter `𝔵` converges to `x`. -/
  converges : Set (Filter X × X)
  /-- Every principal filter `pure x` converges to `x`. -/
  pure_converges : ∀ x : X, (pure x, x) ∈ converges
  /-- Finer filters preserve convergence. -/
  converges_of_le : ∀ {𝔵 𝔶 : Filter X} {x : X},
    (𝔵, x) ∈ converges → 𝔶 ≤ 𝔵 → (𝔶, x) ∈ converges
  /-- Binary joins of convergent filters converge to the same limit. -/
  sup_converges : ∀ {𝔵 𝔶 : Filter X} {x : X},
    (𝔵, x) ∈ converges → (𝔶, x) ∈ converges → (𝔵 ⊔ 𝔶, x) ∈ converges

namespace ConvergenceSpace

/-- Predicate asserting that a filter `𝔵 : Filter X` converges to `x : X`. -/
def Converges {X : Type u} [ConvergenceSpace X] (𝔵 : Filter X) (x : X) : Prop :=
  (𝔵, x) ∈ converges

/-- Extensionality for `ConvergenceSpace` structures via `Converges`. -/
@[ext]
theorem ext {X : Type u} {c₁ c₂ : ConvergenceSpace X}
    (h : ∀ (𝔵 : Filter X) (x : X), @Converges X c₁ 𝔵 x ↔ @Converges X c₂ 𝔵 x) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; ext ⟨𝔵, x⟩; exact h 𝔵 x

/-- Every principal filter `pure x` converges to `x`. -/
theorem converges_pure {X : Type u} [ConvergenceSpace X] (x : X) : Converges (pure x) x :=
  pure_converges x

/-- Finer filters preserve convergence. -/
theorem Converges.of_le {X : Type u} [ConvergenceSpace X] {𝔵 𝔶 : Filter X} {x : X}
    (h : Converges 𝔵 x) (hle : 𝔶 ≤ 𝔵) : Converges 𝔶 x :=
  converges_of_le h hle

/-- Binary joins of convergent filters converge to the same limit. -/
theorem Converges.sup {X : Type u} [ConvergenceSpace X] {𝔵 𝔶 : Filter X} {x : X}
    (h𝔵 : Converges 𝔵 x) (h𝔶 : Converges 𝔶 x) : Converges (𝔵 ⊔ 𝔶) x :=
  sup_converges h𝔵 h𝔶

/-- The bottom filter `⊥` converges to every point `x : X`. -/
theorem converges_bot {X : Type u} [ConvergenceSpace X] (x : X) : Converges (⊥ : Filter X) x :=
  (converges_pure x).of_le bot_le

/-- Continuity of `f : X → Y` between convergence spaces. -/
def IsContinuous {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y]
    (f : X → Y) : Prop :=
  ∀ (𝔵 : Filter X) (x : X), Converges 𝔵 x → Converges (Filter.map f 𝔵) (f x)

/-- Characterization of `ConvergenceSpace.IsContinuous`. -/
theorem isContinuous_iff {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y]
    {f : X → Y} :
    IsContinuous f ↔ ∀ (𝔵 : Filter X) (x : X), Converges 𝔵 x → Converges (Filter.map f 𝔵) (f x) :=
  Iff.rfl

/-- The identity function on a convergence space is continuous. -/
theorem IsContinuous.id {X : Type u} [ConvergenceSpace X] : IsContinuous (_root_.id : X → X) :=
  fun _ _ h ↦ by rw [Filter.map_id]; exact h

/-- Composition of continuous functions between convergence spaces is continuous. -/
theorem IsContinuous.comp {X : Type u} {Y : Type v} {Z : Type w}
    [ConvergenceSpace X] [ConvergenceSpace Y] [ConvergenceSpace Z]
    {g : Y → Z} {f : X → Y} (hg : IsContinuous g) (hf : IsContinuous f) :
    IsContinuous (g ∘ f) :=
  fun 𝔵 x h ↦ by rw [← Filter.map_map]; exact hg (Filter.map f 𝔵) (f x) (hf 𝔵 x h)

/-- Constant maps between convergence spaces are continuous. -/
theorem isContinuous_const {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y]
    (y : Y) : IsContinuous (fun _ : X ↦ y) :=
  fun _ _ _ ↦ (converges_pure y).of_le fun _ hs ↦ Filter.mem_map.mpr (Filter.univ_mem' fun _ ↦ hs)

/-- The convergence space associated to a topological space (`𝔵 ≤ 𝓝 x`). -/
@[instance_reducible]
def ofTopologicalSpace (X : Type u) [TopologicalSpace X] : ConvergenceSpace X where
  converges := {p : Filter X × X | p.1 ≤ 𝓝 p.2}
  pure_converges x := pure_le_nhds x
  converges_of_le h hle := Set.mem_ofPred.mpr (hle.trans (Set.mem_ofPred.mp h))
  sup_converges h₁ h₂ := Set.mem_ofPred.mpr (sup_le (Set.mem_ofPred.mp h₁) (Set.mem_ofPred.mp h₂))

/-- Filter convergence in `ofTopologicalSpace X` is `𝔵 ≤ 𝓝 x`. -/
@[simp]
theorem converges_ofTopologicalSpace_iff {X : Type u} [TopologicalSpace X]
    (𝔵 : Filter X) (x : X) :
    @Converges X (ofTopologicalSpace X) 𝔵 x ↔ 𝔵 ≤ 𝓝 x := Iff.rfl

/-- Continuity between `ofTopologicalSpace` convergence spaces agrees with topological
continuity. -/
theorem isContinuous_ofTopologicalSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    @IsContinuous X Y (ofTopologicalSpace X) (ofTopologicalSpace Y) f ↔ Continuous f := by
  rw [continuous_iff_continuousAt]
  exact ⟨fun hf x ↦ hf (𝓝 x) x ((converges_ofTopologicalSpace_iff (𝓝 x) x).mpr le_rfl),
    fun hf 𝔵 x h𝔵 ↦ (Filter.map_mono h𝔵).trans (hf x)⟩

/-- Initial convergence space on `X` induced by a family of maps `f : ∀ i, X → Y i`. -/
@[instance_reducible]
def induced {X : Type u} {ι : Type v} {Y : ι → Type w}
    [∀ i, ConvergenceSpace (Y i)] (f : ∀ i, X → Y i) : ConvergenceSpace X where
  converges := {p : Filter X × X | ∀ i, Converges (Filter.map (f i) p.1) (f i p.2)}
  pure_converges x i := by rw [Filter.map_pure]; exact converges_pure (f i x)
  converges_of_le h hle i := (h i).of_le (Filter.map_mono hle)
  sup_converges h₁ h₂ i := by rw [Filter.map_sup]; exact (h₁ i).sup (h₂ i)

/-- Filter convergence in `induced f` is pointwise convergence along each `f i`. -/
theorem converges_induced_iff {X : Type u} {ι : Type v} {Y : ι → Type w}
    [∀ i, ConvergenceSpace (Y i)] (f : ∀ i, X → Y i) (𝔵 : Filter X) (x : X) :
    @Converges X (induced f) 𝔵 x ↔ ∀ i, Converges (Filter.map (f i) 𝔵) (f i x) := Iff.rfl

/-- Each map `f i` is continuous out of `induced f`. -/
theorem isContinuous_induced_apply {X : Type u} {ι : Type v} {Y : ι → Type w}
    [∀ i, ConvergenceSpace (Y i)] (f : ∀ i, X → Y i) (i : ι) :
    @IsContinuous X (Y i) (induced f) _ (f i) :=
  fun _ _ h ↦ h i

/-- Universal property of `induced f` for continuity into `X`. -/
theorem isContinuous_induced_iff {X : Type u} {Z : Type u'} {ι : Type v} {Y : ι → Type w}
    [ConvergenceSpace Z] [∀ i, ConvergenceSpace (Y i)] (f : ∀ i, X → Y i) (g : Z → X) :
    @IsContinuous Z X _ (induced f) g ↔ ∀ i, IsContinuous (f i ∘ g) := by
  let _ : ConvergenceSpace X := induced f
  exact ⟨fun hg i ↦ (isContinuous_induced_apply f i).comp hg,
    fun hg 𝔷 z h𝔷 i ↦ by rw [Filter.map_map]; exact hg i 𝔷 z h𝔷⟩

/-- Binary product convergence space on `X × Y`. -/
instance instConvergenceSpaceProd {X : Type u} {Y : Type v}
    [ConvergenceSpace X] [ConvergenceSpace Y] : ConvergenceSpace (X × Y) where
  converges := {p : Filter (X × Y) × (X × Y) |
    Converges (Filter.map Prod.fst p.1) p.2.1 ∧ Converges (Filter.map Prod.snd p.1) p.2.2}
  pure_converges p :=
    ⟨by rw [Filter.map_pure]; exact converges_pure p.1,
     by rw [Filter.map_pure]; exact converges_pure p.2⟩
  converges_of_le h hle :=
    ⟨h.1.of_le (Filter.map_mono hle), h.2.of_le (Filter.map_mono hle)⟩
  sup_converges h₁ h₂ :=
    ⟨by rw [Filter.map_sup]; exact h₁.1.sup h₂.1,
     by rw [Filter.map_sup]; exact h₁.2.sup h₂.2⟩

/-- Filter convergence in `X × Y` is componentwise convergence. -/
@[simp]
theorem converges_prod_iff {X : Type u} {Y : Type v}
    [ConvergenceSpace X] [ConvergenceSpace Y] (𝔴 : Filter (X × Y)) (p : X × Y) :
    Converges 𝔴 p ↔
      Converges (Filter.map Prod.fst 𝔴) p.1 ∧ Converges (Filter.map Prod.snd 𝔴) p.2 := Iff.rfl

/-- First projection `Prod.fst : X × Y → X` is continuous. -/
theorem isContinuous_fst {X : Type u} {Y : Type v}
    [ConvergenceSpace X] [ConvergenceSpace Y] : IsContinuous (Prod.fst : X × Y → X) :=
  fun _ _ h ↦ h.1

/-- Second projection `Prod.snd : X × Y → Y` is continuous. -/
theorem isContinuous_snd {X : Type u} {Y : Type v}
    [ConvergenceSpace X] [ConvergenceSpace Y] : IsContinuous (Prod.snd : X × Y → Y) :=
  fun _ _ h ↦ h.2

/-- Pairing of continuous maps into a product convergence space is continuous. -/
theorem IsContinuous.prodMk {X : Type u} {Y : Type v} {Z : Type w}
    [ConvergenceSpace X] [ConvergenceSpace Y] [ConvergenceSpace Z]
    {f : X → Y} {g : X → Z} (hf : IsContinuous f) (hg : IsContinuous g) :
    IsContinuous (fun x ↦ (f x, g x)) :=
  fun 𝔵 x h ↦ ⟨hf 𝔵 x h, hg 𝔵 x h⟩

/-- Bundled continuous map between convergence spaces `X` and `Y`. -/
@[ext]
structure ContinuousMap (X : Type u) (Y : Type v) [ConvergenceSpace X] [ConvergenceSpace Y] where
  /-- Underlying function of the bundled continuous map. -/
  toFun : X → Y
  /-- Continuity of `toFun` between convergence spaces. -/
  isContinuous_toFun : IsContinuous toFun

namespace ContinuousMap

/-- Coercion of a `ConvergenceSpace.ContinuousMap` to its underlying function. -/
instance instFunLike {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y] :
    FunLike (ContinuousMap X Y) X Y where
  coe := ContinuousMap.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- The underlying function of a bundled `ContinuousMap` is continuous. -/
theorem isContinuous {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y]
    (f : ContinuousMap X Y) : IsContinuous ⇑f :=
  f.isContinuous_toFun

/-- Identity bundled continuous map on `X`. -/
def id (X : Type u) [ConvergenceSpace X] : ContinuousMap X X :=
  ⟨_root_.id, IsContinuous.id⟩

/-- Composition of bundled continuous maps between convergence spaces. -/
def comp {X : Type u} {Y : Type v} {Z : Type w}
    [ConvergenceSpace X] [ConvergenceSpace Y] [ConvergenceSpace Z]
    (g : ContinuousMap Y Z) (f : ContinuousMap X Y) : ContinuousMap X Z :=
  ⟨g.toFun ∘ f.toFun, g.isContinuous_toFun.comp f.isContinuous_toFun⟩

/-- Coercion of `ContinuousMap.toFun` agrees with `DFunLike.coe`. -/
@[simp] theorem toFun_eq_coe {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y]
    (f : ContinuousMap X Y) : f.toFun = ⇑f := rfl

/-- Coercion of `ContinuousMap.mk` yields the underlying function. -/
@[simp] theorem coe_mk {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y]
    (f : X → Y) (hf : IsContinuous f) : ⇑(⟨f, hf⟩ : ContinuousMap X Y) = f := rfl

/-- Coercion of `ContinuousMap.id` is the identity function. -/
@[simp] theorem coe_id (X : Type u) [ConvergenceSpace X] : ⇑(ContinuousMap.id X) = _root_.id := rfl

/-- Coercion of `ContinuousMap.comp` is function composition. -/
@[simp] theorem coe_comp {X : Type u} {Y : Type v} {Z : Type w}
    [ConvergenceSpace X] [ConvergenceSpace Y] [ConvergenceSpace Z]
    (g : ContinuousMap Y Z) (f : ContinuousMap X Y) : ⇑(g.comp f) = ⇑g ∘ ⇑f := rfl

end ContinuousMap

/-- Continuous convergence structure on `ContinuousMap X Y`. -/
instance instConvergenceSpaceContinuousMap {X : Type u} {Y : Type v}
    [ConvergenceSpace X] [ConvergenceSpace Y] : ConvergenceSpace (ContinuousMap X Y) where
  converges := {p : Filter (ContinuousMap X Y) × ContinuousMap X Y |
    ∀ (𝔵 : Filter X) (x : X), Converges 𝔵 x →
      Converges (Filter.map (fun q : ContinuousMap X Y × X ↦ q.1 q.2) (p.1 ×ˢ 𝔵)) (p.2 x)}
  pure_converges f 𝔵 x h𝔵 := by
    rw [Filter.pure_prod, Filter.map_map]; exact f.isContinuous 𝔵 x h𝔵
  converges_of_le h hle 𝔵 x h𝔵 :=
    (h 𝔵 x h𝔵).of_le (Filter.map_mono (Filter.prod_mono_left 𝔵 hle))
  sup_converges h₁ h₂ 𝔵 x h𝔵 := by
    rw [Filter.sup_prod, Filter.map_sup]; exact (h₁ 𝔵 x h𝔵).sup (h₂ 𝔵 x h𝔵)

/-- Filter convergence in `ContinuousMap X Y` is continuous convergence. -/
theorem converges_continuousMap_iff {X : Type u} {Y : Type v}
    [ConvergenceSpace X] [ConvergenceSpace Y]
    (𝔉 : Filter (ContinuousMap X Y)) (f : ContinuousMap X Y) :
    Converges 𝔉 f ↔ ∀ (𝔵 : Filter X) (x : X), Converges 𝔵 x →
      Converges (Filter.map (fun q : ContinuousMap X Y × X ↦ q.1 q.2) (𝔉 ×ˢ 𝔵)) (f x) := Iff.rfl

/-- Evaluation `(x, f) ↦ f x` is continuous on `X × ContinuousMap X Y`. -/
theorem isContinuous_eval {X : Type u} {Y : Type v}
    [ConvergenceSpace X] [ConvergenceSpace Y] :
    IsContinuous (fun p : X × ContinuousMap X Y ↦ p.2 p.1) :=
  fun 𝔴 ⟨x, _⟩ ⟨h₁, h₂⟩ ↦
    (h₂ (Filter.map Prod.fst 𝔴) x h₁).of_le
      (Filter.map_mono (Filter.tendsto_map.prodMk Filter.tendsto_map))

/-- Currying a continuous map `X × Z → Y` yields a continuous map `Z → ContinuousMap X Y`. -/
theorem isContinuous_curry {X : Type u} {Z : Type v} {Y : Type w}
    [ConvergenceSpace X] [ConvergenceSpace Z] [ConvergenceSpace Y]
    {f : X × Z → Y} (hf : IsContinuous f) :
    IsContinuous (fun z : Z ↦
      (⟨fun x : X ↦ f (x, z), hf.comp (IsContinuous.id.prodMk (isContinuous_const z))⟩ :
        ContinuousMap X Y)) := by
  intro 𝔷 z h𝔷 𝔵 x h𝔵
  have hprod : Converges (𝔵 ×ˢ 𝔷) (x, z) :=
    ⟨h𝔵.of_le Filter.tendsto_fst, h𝔷.of_le Filter.tendsto_snd⟩
  have heq : Filter.map (fun q : ContinuousMap X Y × X ↦ q.1 q.2)
      (Filter.map (fun z' : Z ↦ (⟨fun x' : X ↦ f (x', z'),
        hf.comp (IsContinuous.id.prodMk (isContinuous_const z'))⟩ : ContinuousMap X Y)) 𝔷 ×ˢ 𝔵) =
      Filter.map f (Filter.map Prod.swap (𝔷 ×ˢ 𝔵)) := by
    rw [Filter.prod_map_left, Filter.map_map, Filter.map_map]; rfl
  have hswap : Filter.map Prod.swap (𝔷 ×ˢ 𝔵) ≤ 𝔵 ×ˢ 𝔷 :=
    Filter.tendsto_snd.prodMk Filter.tendsto_fst
  rw [heq]
  exact (hf (𝔵 ×ˢ 𝔷) (x, z) hprod).of_le (Filter.map_mono hswap)

/-- Uncurrying a continuous map `Z → ContinuousMap X Y` yields a continuous map `X × Z → Y`. -/
theorem isContinuous_uncurry {X : Type u} {Z : Type v} {Y : Type w}
    [ConvergenceSpace X] [ConvergenceSpace Z] [ConvergenceSpace Y]
    {g : Z → ContinuousMap X Y} (hg : IsContinuous g) :
    IsContinuous (fun p : X × Z ↦ g p.2 p.1) :=
  isContinuous_eval.comp (isContinuous_fst.prodMk (hg.comp isContinuous_snd))

end ConvergenceSpace

namespace CategoryTheory

/-- Bundled category `ConvCat` of convergence (limit) spaces and continuous maps. -/
structure ConvCat where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Convergence space structure on `carrier`. -/
  [str : ConvergenceSpace carrier]

namespace ConvCat

attribute [instance] ConvCat.str

/-- Coercion of an object of `CategoryTheory.ConvCat` to its underlying carrier type. -/
instance : CoeSort ConvCat.{u} (Type u) := ⟨ConvCat.carrier⟩

/-- Construct an object of `CategoryTheory.ConvCat` from a type with a `ConvergenceSpace`. -/
abbrev of (X : Type u) [ConvergenceSpace X] : ConvCat.{u} := ⟨X⟩

/-- Category structure on `CategoryTheory.ConvCat` with `ConvergenceSpace.ContinuousMap` homs. -/
instance category : Category.{u} ConvCat.{u} where
  Hom X Y := ConvergenceSpace.ContinuousMap X Y
  id X := ConvergenceSpace.ContinuousMap.id X
  comp f g := g.comp f

/-- Morphisms in `CategoryTheory.ConvCat` coerce to functions between carrier types. -/
instance (X Y : ConvCat.{u}) : FunLike (X ⟶ Y) X Y :=
  inferInstanceAs (FunLike (ConvergenceSpace.ContinuousMap X Y) X Y)

/-- Identity morphism in `ConvCat` coerces to `_root_.id`. -/
@[simp] theorem coe_id (X : ConvCat.{u}) : ⇑(𝟙 X : X ⟶ X) = _root_.id := rfl

/-- Composition in `ConvCat` coerces to function composition. -/
@[simp] theorem coe_comp {X Y Z : ConvCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ⇑(f ≫ g) = ⇑g ∘ ⇑f := rfl

/-- Extensionality for morphisms in `CategoryTheory.ConvCat`. -/
@[ext]
theorem hom_ext {X Y : ConvCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Canonical embedding functor `TopCat.{u} ⥤ ConvCat.{u}`. -/
def fromTopCat : TopCat.{u} ⥤ ConvCat.{u} where
  obj T := @ConvCat.of T (ConvergenceSpace.ofTopologicalSpace T)
  map {T₁ T₂} f :=
    @ConvergenceSpace.ContinuousMap.mk T₁ T₂
      (ConvergenceSpace.ofTopologicalSpace T₁) (ConvergenceSpace.ofTopologicalSpace T₂)
      f.hom ((ConvergenceSpace.isContinuous_ofTopologicalSpace_iff f.hom).mpr f.hom.continuous)
  map_id _ := rfl
  map_comp _ _ := rfl

end ConvCat

end CategoryTheory

end ConvergenceSpaceCore

namespace Papers.arxiv_2412_11011

open _root_.Filter _root_.Set _root_.Topology

/-! ### Chapter 1: Set-Theoretic Filters, Bases, Meshing, and Preorder Nets -/

namespace Filter

section FilterSets

variable {X : Type*}

/-- Canonical `NeBot` instance on the underlying filter of `G : {G : Filter X // G.NeBot}`. -/
scoped instance instNeBotSubtypeVal (G : {G : Filter X // G.NeBot}) : G.1.NeBot := G.2

/-- A family `Φ : Set (Set X)` is a set-theoretic filter on `X` (possibly improper) if it is
nonempty, closed under binary intersections, and upward closed under inclusion. -/
def IsFilterSets (Φ : Set (Set X)) : Prop :=
  Φ.Nonempty ∧ (∀ ⦃A B : Set X⦄, A ∈ Φ → B ∈ Φ → A ∩ B ∈ Φ) ∧
    (∀ ⦃A C : Set X⦄, A ∈ Φ → A ⊆ C → C ∈ Φ)
@[grind =] theorem isFilterSets_iff {Φ : Set (Set X)} :
    IsFilterSets Φ ↔ Φ.Nonempty ∧ (∀ ⦃A B : Set X⦄, A ∈ Φ → B ∈ Φ → A ∩ B ∈ Φ) ∧
      (∀ ⦃A C : Set X⦄, A ∈ Φ → A ⊆ C → C ∈ Φ) := Iff.rfl

/-- `IsProperFilterSets Φ` holds iff `Φ` satisfies `IsFilterSets` and excludes `∅`. -/
theorem isProperFilterSets_iff_isFilterSets {Φ : Set (Set X)} :
    IsProperFilterSets Φ ↔ IsFilterSets Φ ∧ ∅ ∉ Φ := by
  rw [isProperFilterSets_iff, isFilterSets_iff]; tauto

/-- The upward closure `ℬ^↑` of `ℬ : Set (Set X)`, consisting of supersets of members of `ℬ`. -/
def upwardClosure (ℬ : Set (Set X)) : Set (Set X) := {A : Set X | ∃ B ∈ ℬ, B ⊆ A}
theorem upwardClosure_def (ℬ : Set (Set X)) :
    upwardClosure ℬ = {A : Set X | ∃ B ∈ ℬ, B ⊆ A} := rfl
@[simp, grind =] theorem mem_upwardClosure_iff {ℬ : Set (Set X)} {A : Set X} :
    A ∈ upwardClosure ℬ ↔ ∃ B ∈ ℬ, B ⊆ A := Iff.rfl
/-- Every family of subsets is contained in its upward closure. -/
theorem subset_upwardClosure (ℬ : Set (Set X)) : ℬ ⊆ upwardClosure ℬ :=
  fun A hA ↦ ⟨A, hA, Subset.rfl⟩

/-- `ℬ` is a filter basis of `Φ` if `ℬ ⊆ Φ` and every member of `Φ` contains a member of `ℬ`. -/
def IsFilterBasisSets (ℬ Φ : Set (Set X)) : Prop :=
  ℬ ⊆ Φ ∧ ∀ ⦃B : Set X⦄, B ∈ Φ → ∃ A ∈ ℬ, A ⊆ B
@[grind =] theorem isFilterBasisSets_iff {ℬ Φ : Set (Set X)} :
    IsFilterBasisSets ℬ Φ ↔ ℬ ⊆ Φ ∧ ∀ ⦃B : Set X⦄, B ∈ Φ → ∃ A ∈ ℬ, A ⊆ B := Iff.rfl

/-- The tail filter `⟨x_n⟩_n^↑` generated by a sequence `s : ℕ → X`. -/
def seqTailFilter (s : ℕ → X) : Filter X := Filter.map s Filter.atTop
theorem seqTailFilter_def (s : ℕ → X) : seqTailFilter s = Filter.map s Filter.atTop := rfl
@[simp, grind =] theorem mem_seqTailFilter_iff {s : ℕ → X} {A : Set X} :
    A ∈ seqTailFilter s ↔ ∃ n₀ : ℕ, ∀ n ≥ n₀, s n ∈ A := by
  rw [seqTailFilter, Filter.mem_map, Filter.mem_atTop_sets]; rfl
/-- The tail filter of any sequence `s : ℕ → X` is proper (`NeBot`). -/
instance instNeBotSeqTailFilter (s : ℕ → X) : (seqTailFilter s).NeBot := Filter.map_neBot

/-- A family `𝒜 : Set (Set X)` has the finite intersection property if every finite subfamily
(including `∅`, whose intersection in `Set X` is `Set.univ`) has nonempty intersection. -/
def HasFiniteIntersectionProperty (𝒜 : Set (Set X)) : Prop :=
  ∀ F : Finset (Set X), (↑F : Set (Set X)) ⊆ 𝒜 → (⋂ A ∈ F, A).Nonempty
@[grind =] theorem hasFiniteIntersectionProperty_iff {𝒜 : Set (Set X)} :
    HasFiniteIntersectionProperty 𝒜 ↔
      ∀ F : Finset (Set X), (↑F : Set (Set X)) ⊆ 𝒜 → (⋂ A ∈ F, A).Nonempty := Iff.rfl

/-- A filter `F` meshes with `S : Set X` (`F # S`) if `A ∩ S` is nonempty for all `A ∈ F`. -/
def Meshes (F : Filter X) (S : Set X) : Prop := ∀ ⦃A : Set X⦄, A ∈ F → (A ∩ S).Nonempty
@[grind =] theorem meshes_iff {F : Filter X} {S : Set X} :
    Filter.Meshes F S ↔ ∀ ⦃A : Set X⦄, A ∈ F → (A ∩ S).Nonempty := Iff.rfl
/-- A filter `F` meshes with `S` if and only if `F ⊓ 𝓟 S` is proper (`NeBot`). -/
theorem meshes_iff_inf_principal_neBot {F : Filter X} {S : Set X} :
    Filter.Meshes F S ↔ (F ⊓ 𝓟 S).NeBot := Filter.inf_principal_neBot_iff.symm

end FilterSets

end Filter

open scoped Filter

namespace Topology

section PreorderNets

variable {D X Y : Type*} [Preorder D]

/-- The filter `φ^↑` induced by `φ : D → X` on a preordered index type `D`. -/
def inducedNetFilter (φ : D → X) : Filter X := Filter.map φ Filter.atTop
theorem inducedNetFilter_def (φ : D → X) : inducedNetFilter φ = Filter.map φ Filter.atTop := rfl

/-- Composing a net `φ : D → X` with `f : X → Y` pushes `inducedNetFilter φ` forward along `f`. -/
@[simp, grind =] theorem inducedNetFilter_comp (f : X → Y) (φ : D → X) :
    inducedNetFilter (f ∘ φ) = Filter.map f (inducedNetFilter φ) := Filter.map_map.symm

section Directed
variable [IsDirected D (· ≤ ·)] [Nonempty D]

/-- For a nonempty upward-directed preorder `D`, `inducedNetFilter φ` is proper (`NeBot`). -/
instance instNeBotInducedNetFilter (φ : D → X) : (inducedNetFilter φ).NeBot := Filter.map_neBot

@[simp, grind =] theorem mem_inducedNetFilter_iff {φ : D → X} {A : Set X} :
    A ∈ inducedNetFilter φ ↔ ∃ d' : D, ∀ d, d' ≤ d → φ d ∈ A := by
  rw [inducedNetFilter, Filter.mem_map, Filter.mem_atTop_sets]; rfl

/-- The induced filter of a constant net on a nonempty directed preorder equals `pure x`. -/
@[simp] theorem inducedNetFilter_const (x : X) :
    inducedNetFilter (fun _ : D ↦ x) = pure x := by rw [inducedNetFilter, Filter.map_const]

end Directed

end PreorderNets

section BundledNets

universe u

/-- A bundled net in `X : Type u`, carrying a nonempty upward-directed preordered domain
`Dom : Type u` and an underlying function `toFun : Dom → X`. -/
structure Net (X : Type u) where
  /-- Directed index domain of the net. -/
  Dom : Type u
  /-- Preorder structure on `Dom`. -/
  [instPreorder : Preorder Dom]
  /-- Upward directedness of `Dom`. -/
  [instIsDirected : IsDirected Dom (· ≤ ·)]
  /-- Nonemptiness of `Dom`. -/
  [instNonempty : Nonempty Dom]
  /-- Underlying map `Dom → X` of the net. -/
  toFun : Dom → X

attribute [instance] Net.instPreorder Net.instIsDirected Net.instNonempty

namespace Net

variable {X Y : Type u}

/-- The proper filter `φ^↑` on `X` induced by a bundled net `φ : Net X`. -/
def inducedFilter (φ : Net X) : Filter X := inducedNetFilter φ.toFun
theorem inducedFilter_def (φ : Net X) : φ.inducedFilter = inducedNetFilter φ.toFun := rfl
/-- The filter induced by a bundled net is always proper (`NeBot`). -/
instance instNeBotInducedFilter (φ : Net X) : φ.inducedFilter.NeBot :=
  instNeBotInducedNetFilter φ.toFun
@[simp, grind =] theorem mem_inducedFilter_iff (φ : Net X) {A : Set X} :
    A ∈ φ.inducedFilter ↔ ∃ d' : φ.Dom, ∀ d, d' ≤ d → φ.toFun d ∈ A := mem_inducedNetFilter_iff

/-- Constant bundled net in `X` at `x : X`, indexed by `PUnit.{u + 1}`. -/
def const (x : X) : Net X := { Dom := PUnit.{u + 1}, toFun := fun _ ↦ x }
theorem const_def (x : X) : Net.const x = { Dom := PUnit.{u + 1}, toFun := fun _ ↦ x } := rfl
@[simp, grind =] theorem const_dom (x : X) : (Net.const x).Dom = PUnit.{u + 1} := rfl
@[simp, grind =] theorem const_toFun (x : X) : (Net.const x).toFun = fun _ ↦ x := rfl
@[simp, grind =] theorem inducedFilter_const (x : X) : (Net.const x).inducedFilter = pure x :=
  inducedNetFilter_const x

/-- Pushforward of a bundled net `φ : Net X` along `f : X → Y` in the same universe. -/
def map (f : X → Y) (φ : Net X) : Net Y := { Dom := φ.Dom, toFun := f ∘ φ.toFun }
theorem map_def (f : X → Y) (φ : Net X) : φ.map f = { Dom := φ.Dom, toFun := f ∘ φ.toFun } := rfl
@[simp, grind =] theorem map_dom (f : X → Y) (φ : Net X) : (φ.map f).Dom = φ.Dom := rfl
@[simp, grind =] theorem map_toFun (f : X → Y) (φ : Net X) : (φ.map f).toFun = f ∘ φ.toFun := rfl
@[simp, grind =] theorem inducedFilter_map (f : X → Y) (φ : Net X) :
    (φ.map f).inducedFilter = Filter.map f φ.inducedFilter := inducedNetFilter_comp f φ.toFun

end Net

end BundledNets

section SubnetsAndMixings

variable {D D₁ D₂ D₃ X Y : Type*} [Preorder D] [Preorder D₁] [Preorder D₂] [Preorder D₃]

/-- `IsAASubnet φ ψ` asserts that `ψ : D₂ → X` is an Aarnes--Andenaes subnet of `φ : D₁ → X`,
meaning `(inducedNetFilter φ).sets ⊆ (inducedNetFilter ψ).sets`. -/
def IsAASubnet (φ : D₁ → X) (ψ : D₂ → X) : Prop :=
  (inducedNetFilter φ).sets ⊆ (inducedNetFilter ψ).sets
@[grind =] theorem isAASubnet_iff {φ : D₁ → X} {ψ : D₂ → X} :
    IsAASubnet φ ψ ↔ (inducedNetFilter φ).sets ⊆ (inducedNetFilter ψ).sets := Iff.rfl
/-- `IsAASubnet φ ψ` holds iff `inducedNetFilter ψ ≤ inducedNetFilter φ` in `Filter X`. -/
theorem isAASubnet_iff_le {φ : D₁ → X} {ψ : D₂ → X} :
    IsAASubnet φ ψ ↔ inducedNetFilter ψ ≤ inducedNetFilter φ := Iff.rfl
/-- Every net is an Aarnes--Andenaes subnet of itself. -/
theorem IsAASubnet.refl (φ : D → X) : IsAASubnet φ φ := Subset.rfl
/-- Transitivity of the Aarnes--Andenaes subnet relation. -/
theorem IsAASubnet.trans {φ : D₁ → X} {ψ : D₂ → X} {ξ : D₃ → X}
    (h₁ : IsAASubnet φ ψ) (h₂ : IsAASubnet ψ ξ) : IsAASubnet φ ξ := Set.Subset.trans h₁ h₂

end SubnetsAndMixings

section NetMixing

variable {D X Y : Type*}

/-- `IsNetMixing φ ψ ρ` asserts that `ρ d = φ d ∨ ρ d = ψ d` for every `d : D`. -/
def IsNetMixing (φ ψ ρ : D → X) : Prop := ∀ d : D, ρ d = φ d ∨ ρ d = ψ d
@[grind =] theorem isNetMixing_iff {φ ψ ρ : D → X} :
    IsNetMixing φ ψ ρ ↔ ∀ d : D, ρ d = φ d ∨ ρ d = ψ d := Iff.rfl
/-- Symmetry of net mixing in `φ` and `ψ`. -/
theorem IsNetMixing.symm {φ ψ ρ : D → X} (h : IsNetMixing φ ψ ρ) : IsNetMixing ψ φ ρ :=
  fun d ↦ (h d).symm
/-- Postcomposition with `f : X → Y` preserves net mixings. -/
theorem IsNetMixing.comp {φ ψ ρ : D → X} (f : X → Y) (h : IsNetMixing φ ψ ρ) :
    IsNetMixing (f ∘ φ) (f ∘ ψ) (f ∘ ρ) := fun d ↦ (h d).imp (congrArg f) (congrArg f)

end NetMixing

end Topology

open Topology

/-! ### Chapter 2: Preconvergences, Categories, Lattice Operations, and Modifications -/

section PreconvergenceCore

universe u v w

/-- A preconvergence `L` on `X`, assigning to each proper filter `F` its set of limits. -/
@[ext]
structure Preconvergence (X : Type u) where
  /-- Set of limit points assigned to each proper filter on `X`. -/
  lim : ∀ (F : Filter X), F.NeBot → Set X

/-- A filter-invariant net limit operator on `X`. -/
@[ext]
structure NetOperator (X : Type u) where
  /-- Set of limit points assigned to each bundled net on `X`. -/
  lim : Net X → Set X
  /-- Invariance of `lim` under equality of induced filters. -/
  invariant : ∀ ⦃φ ψ : Net X⦄, φ.inducedFilter = ψ.inducedFilter → lim φ = lim ψ

namespace Preconvergence

section ConvergencePredicates

variable {X : Type u}

/-- Predicate asserting that a proper filter `F : Filter X` `L`-converges to `x : X`. -/
def ConvergesFilter (L : Preconvergence X) (F : Filter X) [hF : F.NeBot] (x : X) : Prop :=
  x ∈ L.lim F hF
theorem convergesFilter_iff (L : Preconvergence X) (F : Filter X) [hF : F.NeBot] (x : X) :
    L.ConvergesFilter F x ↔ x ∈ L.lim F hF := Iff.rfl
@[simp, grind =] theorem mem_lim_iff (L : Preconvergence X) (F : Filter X) (hF : F.NeBot)
    (x : X) : x ∈ L.lim F hF ↔ @ConvergesFilter X L F hF x := Iff.rfl

/-- Equality of proper filters transfers `Preconvergence.ConvergesFilter`. -/
theorem convergesFilter_congr (L : Preconvergence X) {F₁ F₂ : Filter X}
    [h₁ : F₁.NeBot] [h₂ : F₂.NeBot] (h : F₁ = F₂) {x : X} :
    L.ConvergesFilter F₁ x ↔ L.ConvergesFilter F₂ x := by
  subst h; obtain rfl : h₁ = h₂ := Subsingleton.elim h₁ h₂; rfl

/-- Extensionality of preconvergences via `Preconvergence.ConvergesFilter`. -/
theorem ext_convergesFilter {L₁ L₂ : Preconvergence X}
    (h : ∀ (F : Filter X) [F.NeBot] (x : X),
      L₁.ConvergesFilter F x ↔ L₂.ConvergesFilter F x) : L₁ = L₂ := by
  apply Preconvergence.ext; funext F hF; ext x; exact h F x

/-- Predicate asserting that a net `φ : D → X` `L`-converges to `x : X` (`φ →_L x`). -/
def ConvergesNet (L : Preconvergence X) {D : Type*}
    [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D] (φ : D → X) (x : X) : Prop :=
  L.ConvergesFilter (inducedNetFilter φ) x
@[grind =] theorem convergesNet_iff (L : Preconvergence X) {D : Type*}
    [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D] (φ : D → X) (x : X) :
    L.ConvergesNet φ x ↔ L.ConvergesFilter (inducedNetFilter φ) x := Iff.rfl

/-- Two nets inducing the same filter have identical `L`-limits. -/
theorem convergesNet_congr_filter (L : Preconvergence X)
    {D₁ D₂ : Type*} [Preorder D₁] [IsDirected D₁ (· ≤ ·)] [Nonempty D₁]
    [Preorder D₂] [IsDirected D₂ (· ≤ ·)] [Nonempty D₂]
    {φ : D₁ → X} {ψ : D₂ → X} (h : inducedNetFilter φ = inducedNetFilter ψ) {x : X} :
    L.ConvergesNet φ x ↔ L.ConvergesNet ψ x := L.convergesFilter_congr h

end ConvergencePredicates

section StandardPreconvergences

variable {X : Type u} {D : Type*} [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D]

/-- The empty preconvergence on `X`, in which no proper filter or net converges to any point. -/
def empty (X : Type u) : Preconvergence X where lim _ _ := ∅
theorem empty_def (X : Type u) : empty X = { lim := fun _ _ ↦ ∅ } := rfl
@[simp, grind =] theorem convergesFilter_empty_iff (F : Filter X) [F.NeBot] (x : X) :
    (empty X).ConvergesFilter F x ↔ False := Iff.rfl
@[simp, grind =] theorem convergesNet_empty_iff (φ : D → X) (x : X) :
    (empty X).ConvergesNet φ x ↔ False := Iff.rfl

/-- The chaotic preconvergence `c_X` on `X`, in which every proper filter converges to all `X`. -/
def chaotic (X : Type u) : Preconvergence X where lim _ _ := Set.univ
theorem chaotic_def (X : Type u) : chaotic X = { lim := fun _ _ ↦ Set.univ } := rfl
@[simp, grind =] theorem convergesFilter_chaotic_iff (F : Filter X) [F.NeBot] (x : X) :
    (chaotic X).ConvergesFilter F x ↔ True := Iff.rfl
@[simp, grind =] theorem convergesNet_chaotic_iff (φ : D → X) (x : X) :
    (chaotic X).ConvergesNet φ x ↔ True := Iff.rfl

/-- The canonical preconvergence `lim_τ` associated to a `TopologicalSpace X` (`F ≤ 𝓝 x`). -/
def ofTopologicalSpace (X : Type u) [TopologicalSpace X] : Preconvergence X where
  lim F _ := {x : X | F ≤ 𝓝 x}
theorem ofTopologicalSpace_def (X : Type u) [TopologicalSpace X] :
    ofTopologicalSpace X = { lim := fun F _ ↦ {x : X | F ≤ 𝓝 x} } := rfl
@[simp, grind =] theorem convergesFilter_ofTopologicalSpace_iff [TopologicalSpace X]
    (F : Filter X) [F.NeBot] (x : X) :
    (ofTopologicalSpace X).ConvergesFilter F x ↔ F ≤ 𝓝 x := Iff.rfl
@[simp, grind =] theorem convergesNet_ofTopologicalSpace_iff [TopologicalSpace X]
    (φ : D → X) (x : X) :
    (ofTopologicalSpace X).ConvergesNet φ x ↔ Filter.Tendsto φ Filter.atTop (𝓝 x) := Iff.rfl

/-- The canonical preconvergence associated to a `ConvergenceSpace X`. -/
def ofConvergenceSpace (X : Type u) [ConvergenceSpace X] : Preconvergence X where
  lim F _ := {x : X | ConvergenceSpace.Converges F x}
theorem ofConvergenceSpace_def (X : Type u) [ConvergenceSpace X] :
    ofConvergenceSpace X = { lim := fun F _ ↦ {x : X | ConvergenceSpace.Converges F x} } := rfl
@[simp, grind =] theorem convergesFilter_ofConvergenceSpace_iff [ConvergenceSpace X]
    (F : Filter X) [F.NeBot] (x : X) :
    (ofConvergenceSpace X).ConvergesFilter F x ↔ ConvergenceSpace.Converges F x := Iff.rfl
@[simp, grind =] theorem convergesNet_ofConvergenceSpace_iff [ConvergenceSpace X]
    (φ : D → X) (x : X) : (ofConvergenceSpace X).ConvergesNet φ x ↔
      ConvergenceSpace.Converges (inducedNetFilter φ) x := Iff.rfl

end StandardPreconvergences

section Axioms

variable {X : Type u}

/-- `L` is centered if every constant net indexed in `Type u` converges to its value. -/
def IsCentered (L : Preconvergence X) : Prop :=
  ∀ (D : Type u) [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D] (x : X),
    L.ConvergesNet (fun _ : D ↦ x) x
@[grind =] theorem isCentered_iff {L : Preconvergence X} :
    L.IsCentered ↔ ∀ (D : Type u) [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D] (x : X),
      L.ConvergesNet (fun _ : D ↦ x) x := Iff.rfl

/-- `L` is isotone if Aarnes--Andenaes subnets indexed in `Type u` preserve `L`-limits. -/
def IsIsotone (L : Preconvergence X) : Prop :=
  ∀ ⦃D₁ D₂ : Type u⦄ [Preorder D₁] [IsDirected D₁ (· ≤ ·)] [Nonempty D₁]
    [Preorder D₂] [IsDirected D₂ (· ≤ ·)] [Nonempty D₂] ⦃φ : D₁ → X⦄ ⦃ψ : D₂ → X⦄ ⦃x : X⦄,
    IsAASubnet φ ψ → L.ConvergesNet φ x → L.ConvergesNet ψ x
@[grind =] theorem isIsotone_iff {L : Preconvergence X} :
    L.IsIsotone ↔ ∀ ⦃D₁ D₂ : Type u⦄ [Preorder D₁] [IsDirected D₁ (· ≤ ·)] [Nonempty D₁]
      [Preorder D₂] [IsDirected D₂ (· ≤ ·)] [Nonempty D₂] ⦃φ : D₁ → X⦄ ⦃ψ : D₂ → X⦄ ⦃x : X⦄,
      IsAASubnet φ ψ → L.ConvergesNet φ x → L.ConvergesNet ψ x := Iff.rfl

/-- `L` is stable if mixings of nets with the same domain converging to `x` also converge to `x`. -/
def IsStable (L : Preconvergence X) : Prop :=
  ∀ ⦃D : Type u⦄ [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D] ⦃φ ψ ρ : D → X⦄ ⦃x : X⦄,
    L.ConvergesNet φ x → L.ConvergesNet ψ x → IsNetMixing φ ψ ρ → L.ConvergesNet ρ x
@[grind =] theorem isStable_iff {L : Preconvergence X} :
    L.IsStable ↔ ∀ ⦃D : Type u⦄ [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D]
      ⦃φ ψ ρ : D → X⦄ ⦃x : X⦄,
      L.ConvergesNet φ x → L.ConvergesNet ψ x → IsNetMixing φ ψ ρ → L.ConvergesNet ρ x := Iff.rfl

/-- `L` is a convergence if it is centered and isotone. -/
def IsConvergence (L : Preconvergence X) : Prop := L.IsCentered ∧ L.IsIsotone
@[grind =] theorem isConvergence_iff {L : Preconvergence X} :
    L.IsConvergence ↔ L.IsCentered ∧ L.IsIsotone := Iff.rfl

/-- `L` is a limit convergence if it is centered, isotone, and stable. -/
def IsLimit (L : Preconvergence X) : Prop := L.IsConvergence ∧ L.IsStable
@[grind =] theorem isLimit_iff {L : Preconvergence X} :
    L.IsLimit ↔ L.IsConvergence ∧ L.IsStable := Iff.rfl

/-- `L` defines a Kent space if it is a convergence and mixing any net converging to `x` with the
constant net `x` still converges to `x`. -/
def IsKent (L : Preconvergence X) : Prop :=
  L.IsConvergence ∧ ∀ ⦃D : Type u⦄ [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D]
    ⦃φ ρ : D → X⦄ ⦃x : X⦄,
    L.ConvergesNet φ x → IsNetMixing φ (fun _ : D ↦ x) ρ → L.ConvergesNet ρ x
@[grind =] theorem isKent_iff {L : Preconvergence X} :
    L.IsKent ↔ L.IsConvergence ∧ ∀ ⦃D : Type u⦄ [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D]
      ⦃φ ρ : D → X⦄ ⦃x : X⦄,
      L.ConvergesNet φ x → IsNetMixing φ (fun _ : D ↦ x) ρ → L.ConvergesNet ρ x := Iff.rfl

/-- `L` is pseudotopological if it is a convergence and `F →_L x` holds iff every ultrafilter
refining `F` (`(U : Filter X) ≤ F`) `L`-converges to `x`. -/
def IsPseudotopological (L : Preconvergence X) : Prop :=
  L.IsConvergence ∧ ∀ (F : Filter X) [F.NeBot] (x : X),
    (L.ConvergesFilter F x ↔
      ∀ U : Ultrafilter X, (U : Filter X) ≤ F → L.ConvergesFilter (U : Filter X) x)
@[grind =] theorem isPseudotopological_iff {L : Preconvergence X} :
    L.IsPseudotopological ↔ L.IsConvergence ∧ ∀ (F : Filter X) [F.NeBot] (x : X),
      (L.ConvergesFilter F x ↔
        ∀ U : Ultrafilter X, (U : Filter X) ≤ F → L.ConvergesFilter (U : Filter X) x) := Iff.rfl

/-- `L` is pretopological if it is a convergence and each `x : X` admits a coarsest proper filter
`V` `L`-converging to `x`. -/
def IsPretopological (L : Preconvergence X) : Prop :=
  L.IsConvergence ∧ ∀ x : X, ∃ (V : Filter X) (hV : V.NeBot),
    @ConvergesFilter X L V hV x ∧ ∀ (F : Filter X) [F.NeBot], L.ConvergesFilter F x → F ≤ V
@[grind =] theorem isPretopological_iff {L : Preconvergence X} :
    L.IsPretopological ↔ L.IsConvergence ∧ ∀ x : X, ∃ (V : Filter X) (hV : V.NeBot),
      @ConvergesFilter X L V hV x ∧
        ∀ (F : Filter X) [F.NeBot], L.ConvergesFilter F x → F ≤ V := Iff.rfl

end Axioms

section Morphisms

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Continuity of `f : X → Y` between preconvergence spaces `(X, L)` and `(Y, L')`. -/
def IsContinuous (L : Preconvergence X) (L' : Preconvergence Y) (f : X → Y) : Prop :=
  ∀ ⦃F : Filter X⦄ [F.NeBot] ⦃x : X⦄,
    L.ConvergesFilter F x → L'.ConvergesFilter (Filter.map f F) (f x)
@[grind =] theorem isContinuous_iff {L : Preconvergence X} {L' : Preconvergence Y} {f : X → Y} :
    IsContinuous L L' f ↔ ∀ ⦃F : Filter X⦄ [F.NeBot] ⦃x : X⦄,
      L.ConvergesFilter F x → L'.ConvergesFilter (Filter.map f F) (f x) := Iff.rfl

/-- Pointwise continuity of `f : X → Y` at `x : X` between preconvergence spaces `(X, L)` and
`(Y, L')`. -/
def IsContinuousAt (L : Preconvergence X) (L' : Preconvergence Y) (f : X → Y) (x : X) : Prop :=
  ∀ ⦃F : Filter X⦄ [F.NeBot], L.ConvergesFilter F x → L'.ConvergesFilter (Filter.map f F) (f x)
@[grind =] theorem isContinuousAt_iff {L : Preconvergence X} {L' : Preconvergence Y}
    {f : X → Y} {x : X} :
    IsContinuousAt L L' f x ↔ ∀ ⦃F : Filter X⦄ [F.NeBot],
      L.ConvergesFilter F x → L'.ConvergesFilter (Filter.map f F) (f x) := Iff.rfl
/-- Global continuity holds iff `f` is continuous at every `x : X`. -/
theorem isContinuous_iff_forall_isContinuousAt {L : Preconvergence X} {L' : Preconvergence Y}
    {f : X → Y} : IsContinuous L L' f ↔ ∀ x : X, IsContinuousAt L L' f x :=
  ⟨fun hf _ _ _ hFx ↦ hf hFx, fun hf _ _ x hFx ↦ hf x hFx⟩

/-- A continuous map between preconvergence spaces preserves net convergence. -/
theorem IsContinuous.convergesNet {L : Preconvergence X} {L' : Preconvergence Y} {f : X → Y}
    (hf : IsContinuous L L' f) {D : Type*} [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D]
    {φ : D → X} {x : X} (hφ : L.ConvergesNet φ x) : L'.ConvergesNet (f ∘ φ) (f x) := by
  rw [convergesNet_iff] at hφ ⊢
  exact (L'.convergesFilter_congr (inducedNetFilter_comp f φ)).mpr (hf hφ)

/-- Identity map on `(X, L)` is continuous. -/
theorem IsContinuous.id (L : Preconvergence X) : IsContinuous L L _root_.id :=
  fun _ _ _ hFx ↦ (L.convergesFilter_congr Filter.map_id.symm).mp hFx

/-- Composition of continuous maps between preconvergence spaces is continuous. -/
theorem IsContinuous.comp {L : Preconvergence X} {L' : Preconvergence Y} {L'' : Preconvergence Z}
    {g : Y → Z} {f : X → Y} (hg : IsContinuous L' L'' g) (hf : IsContinuous L L' f) :
    IsContinuous L L'' (g ∘ f) :=
  fun _ _ _ hFx ↦ (L''.convergesFilter_congr Filter.map_map).mp (hg (hf hFx))

/-- Bundled continuous map between preconvergence spaces `(X, L)` and `(Y, L')`. -/
@[ext]
structure ContinuousMap (L : Preconvergence X) (L' : Preconvergence Y) where
  /-- Underlying function of the bundled continuous map. -/
  toFun : X → Y
  /-- Continuity of `toFun` with respect to `L` and `L'`. -/
  isContinuous_toFun : IsContinuous L L' toFun

namespace ContinuousMap

variable {L : Preconvergence X} {L' : Preconvergence Y} {L'' : Preconvergence Z}

/-- Coercion of a bundled preconvergence continuous map to its underlying function. -/
instance instFunLike : FunLike (ContinuousMap L L') X Y where
  coe := ContinuousMap.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] theorem toFun_eq_coe (f : ContinuousMap L L') : f.toFun = ⇑f := rfl
@[simp, grind =] theorem coe_mk (f : X → Y) (hf : IsContinuous L L' f) :
    ⇑(⟨f, hf⟩ : ContinuousMap L L') = f := rfl
theorem mk_apply (f : X → Y) (hf : IsContinuous L L' f) (x : X) :
    (⟨f, hf⟩ : ContinuousMap L L') x = f x := rfl
/-- Underlying function of `f : ContinuousMap L L'` satisfies `Preconvergence.IsContinuous`. -/
theorem isContinuous (f : ContinuousMap L L') : IsContinuous L L' ⇑f := f.isContinuous_toFun

variable (L) in
/-- Identity bundled continuous map on `(X, L)`. -/
def id : ContinuousMap L L := ⟨_root_.id, IsContinuous.id L⟩
theorem id_def (L : Preconvergence X) : ContinuousMap.id L = ⟨_root_.id, IsContinuous.id L⟩ := rfl
@[simp, grind =] theorem coe_id (L : Preconvergence X) : ⇑(ContinuousMap.id L) = _root_.id := rfl
theorem id_apply (L : Preconvergence X) (x : X) : ContinuousMap.id L x = x := rfl

/-- Composition of bundled continuous maps between preconvergence spaces. -/
def comp (g : ContinuousMap L' L'') (f : ContinuousMap L L') : ContinuousMap L L'' :=
  ⟨g.toFun ∘ f.toFun, g.isContinuous_toFun.comp f.isContinuous_toFun⟩
theorem comp_def (g : ContinuousMap L' L'') (f : ContinuousMap L L') :
    g.comp f = ⟨g.toFun ∘ f.toFun, g.isContinuous_toFun.comp f.isContinuous_toFun⟩ := rfl
@[simp, grind =] theorem coe_comp (g : ContinuousMap L' L'') (f : ContinuousMap L L') :
    ⇑(g.comp f) = ⇑g ∘ ⇑f := rfl
theorem comp_apply (g : ContinuousMap L' L'') (f : ContinuousMap L L') (x : X) :
    g.comp f x = g (f x) := rfl
@[simp, grind =] theorem comp_id (f : ContinuousMap L L') : f.comp (ContinuousMap.id L) = f := rfl
@[simp, grind =] theorem id_comp (f : ContinuousMap L L') : (ContinuousMap.id L').comp f = f := rfl
theorem comp_assoc {W : Type*} {L''' : Preconvergence W}
    (h : ContinuousMap L'' L''') (g : ContinuousMap L' L'') (f : ContinuousMap L L') :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end ContinuousMap

end Morphisms


end Preconvergence

end PreconvergenceCore

end Papers.arxiv_2412_11011
