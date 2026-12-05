module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier García-Martínez, Andrea Montoli,
   Diana Rodelo, Tim Van der Linden, "A comparison between weakly protomodular and protomodular
   objects in unital categories", arXiv:2409.19076, https://arxiv.org/abs/2409.19076. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Exact.Unital.ProtomodularObject
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Papers.arxiv_2409_19076.FreeUnitalMagma

import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# The Variety of Unital Magmas Has No Nontrivial (Weakly) Protomodular Objects (`arXiv:2409.19076`)

Formalization of the category `UnitalMagmaCat` of unital magmas (`MulOneClass`) using Mathlib
`Submonoid`, the categorical binary coproduct certification `coprodFreeOne_isColimit`, and
Theorem `\label{Theorem Unital Magmas}` (`arXiv:2409.19076`, L120–125).

## Main declarations

- `Papers.arxiv_2409_19076.UnitalMagmaCat`: concrete pointed complete category of unital
  magmas (`MulOneClass`), with explicit kernels (`UnitalMagmaCat.kernelIsLimit`), monomorphisms
  (`UnitalMagmaCat.mono_iff_injective`), and jointly strongly epimorphic pairs
  (`UnitalMagmaCat.isJointlyStronglyEpi_iff_closure_eq_top`).
- `Papers.arxiv_2409_19076.coprodFreeOne_isColimit`: `CoprodFreeOne M` realizes the categorical
  coproduct `FreeUM (ULift PUnit) ⨿ M` in `UnitalMagmaCat`.
- `Papers.arxiv_2409_19076.unitalMagma_subsingleton_of_isWeaklyProtomodularObj`,
  `Papers.arxiv_2409_19076.unitalMagma_isWeaklyProtomodularObj_iff_subsingleton`,
  `Papers.arxiv_2409_19076.unitalMagma_isProtomodularObj_iff_subsingleton`,
  `Papers.arxiv_2409_19076.unitalMagma_not_isProtomodular`: Theorem
  `\label{Theorem Unital Magmas}` characterizing (weakly) protomodular objects in `UnitalMagmaCat`.

## Source correspondence

`Weakly_protomodular.tex` (`arXiv:2409.19076`):
- `\label{Theorem Unital Magmas}` (L120–125):
  `unitalMagma_subsingleton_of_isWeaklyProtomodularObj`,
  `unitalMagma_isWeaklyProtomodularObj_iff_subsingleton`,
  `unitalMagma_isProtomodularObj_iff_subsingleton`, `unitalMagma_not_isProtomodular`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_19076

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open PaperLib.CategoryTheory

universe u

/-! ### Category of Unital Magmas -/

/-- The category of unital magmas (`MulOneClass`) and identity-preserving magma homomorphisms. -/
structure UnitalMagmaCat : Type (u + 1) where
  /-- The underlying unital magma type. -/
  carrier : Type u
  [str : MulOneClass carrier]

attribute [instance] UnitalMagmaCat.str

namespace UnitalMagmaCat

instance : CoeSort UnitalMagmaCat (Type u) :=
  ⟨UnitalMagmaCat.carrier⟩

attribute [coe] UnitalMagmaCat.carrier

/-- Construct a bundled `UnitalMagmaCat` from a type equipped with `MulOneClass`. -/
abbrev of (M : Type u) [MulOneClass M] : UnitalMagmaCat := ⟨M⟩

/-- The type of morphisms in `UnitalMagmaCat`. -/
@[ext]
structure Hom (A B : UnitalMagmaCat.{u}) where
  _mkInternal ::
  /-- The underlying `MulOneClass` homomorphism. -/
  hom' : A →* B

instance : Category UnitalMagmaCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨MonoidHom.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory UnitalMagmaCat.{u} (fun X Y ↦ X →* Y) where
  hom := Hom.hom'
  ofHom := Hom._mkInternal

/-- Turn a morphism in `UnitalMagmaCat` back into a `MonoidHom`. -/
abbrev Hom.hom {X Y : UnitalMagmaCat.{u}} (f : Hom X Y) :=
  ConcreteCategory.hom (C := UnitalMagmaCat) f

/-- Typecheck a `MonoidHom` as a morphism in `UnitalMagmaCat`. -/
abbrev ofHom {X Y : Type u} [MulOneClass X] [MulOneClass Y] (f : X →* Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := UnitalMagmaCat) f

/-- Underlying homomorphism of `UnitalMagmaCat.ofHom f`. -/
@[simp] lemma hom_ofHom {X Y : Type u} [MulOneClass X] [MulOneClass Y] (f : X →* Y) :
    (ofHom f).hom = f := rfl

/-- Wrapping `f.hom` via `UnitalMagmaCat.ofHom` recovers `f`. -/
@[simp] lemma ofHom_hom {X Y : UnitalMagmaCat.{u}} (f : X ⟶ Y) :
    ofHom (Hom.hom f) = f := rfl

/-- Underlying homomorphism of the identity morphism in `UnitalMagmaCat`. -/
@[simp] lemma hom_id {X : UnitalMagmaCat.{u}} : (𝟙 X : X ⟶ X).hom = MonoidHom.id X := rfl

/-- Underlying homomorphism of composition in `UnitalMagmaCat`. -/
@[simp] lemma hom_comp {X Y Z : UnitalMagmaCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Two morphisms in `UnitalMagmaCat` are equal iff they agree on all elements. -/
@[ext] lemma hom_ext {X Y : UnitalMagmaCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) :
    f = g :=
  ConcreteCategory.hom_ext _ _ h

/-- Default `Inhabited` instance on `UnitalMagmaCat.{u}`, given by `PUnit`. -/
instance : Inhabited UnitalMagmaCat.{u} :=
  ⟨of PUnit.{u + 1}⟩

/-- A morphism in `UnitalMagmaCat` is an isomorphism iff its underlying function is bijective. -/
theorem isIso_iff_bijective {X Y : UnitalMagmaCat.{u}} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f := by
  constructor
  · intro _
    exact (CategoryTheory.isIso_iff_bijective ((forget UnitalMagmaCat.{u}).map f)).mp
      inferInstance
  · intro hbij
    let e : X ≃* Y := { f.hom, Equiv.ofBijective f hbij with }
    exact ⟨⟨ofHom e.symm.toMonoidHom, hom_ext fun x ↦ e.left_inv x,
      hom_ext fun y ↦ e.right_inv y⟩⟩

/-- `UnitalMagmaCat` has zero morphisms given by the trivial homomorphism sending everything to
`1`. -/
instance hasZeroMorphisms : HasZeroMorphisms UnitalMagmaCat.{u} where
  zero X Y := ⟨ofHom (1 : X →* Y)⟩
  zero_comp _ _ _ f := hom_ext fun _ ↦ f.hom.map_one
  comp_zero _ _ := rfl

/-- Applying the zero morphism in `UnitalMagmaCat` yields `1`. -/
@[simp, grind =] lemma zero_apply {X Y : UnitalMagmaCat.{u}} (x : X) :
    (0 : X ⟶ Y) x = 1 := rfl

/-- Every subsingleton object in `UnitalMagmaCat` is a zero object. -/
theorem isZero_of_subsingleton (M : UnitalMagmaCat.{u}) [Subsingleton M] : IsZero M := by
  refine ⟨fun X ↦ ⟨{ default := 0, uniq := fun f ↦ hom_ext fun x ↦ ?_ }⟩,
    fun X ↦ ⟨{ default := 0, uniq := fun f ↦ hom_ext fun _ ↦ Subsingleton.elim _ _ }⟩⟩
  have hx : x = 1 := Subsingleton.elim x 1
  rw [hx, map_one f.hom, zero_apply]

/-- `UnitalMagmaCat` has a zero object given by `PUnit`. -/
instance hasZeroObject : HasZeroObject UnitalMagmaCat.{u} :=
  ⟨⟨of PUnit.{u + 1}, isZero_of_subsingleton _⟩⟩

/-- Canonical product fan over a family `F : J → UnitalMagmaCat.{u}`. -/
def productFan {J : Type u} (F : J → UnitalMagmaCat.{u}) : Fan F :=
  Fan.mk (of (∀ j, F j)) fun j ↦ ofHom (Pi.evalMonoidHom (fun j ↦ (F j : Type u)) j)

/-- The canonical product fan in `UnitalMagmaCat` is a limit cone. -/
def productIsLimit {J : Type u} (F : J → UnitalMagmaCat.{u}) : IsLimit (productFan F) :=
  Fan.IsLimit.mk _
    (fun s ↦ ofHom (MonoidHom.pi fun j ↦ (s.proj j).hom))
    (fun _ _ ↦ rfl)
    (fun _ _ hm ↦ hom_ext fun x ↦ funext fun j ↦ ConcreteCategory.congr_hom (hm j) x)

/-- `UnitalMagmaCat.{u}` has all `u`-small products. -/
instance hasProducts : HasProducts.{u} UnitalMagmaCat.{u} :=
  hasProducts_of_limit_fans productFan productIsLimit

/-- Canonical equalizer fork for parallel morphisms `f, g : X ⟶ Y` in `UnitalMagmaCat`. -/
def equalizerFork {X Y : UnitalMagmaCat.{u}} (f g : X ⟶ Y) : Fork f g :=
  Fork.ofι (ofHom (f.hom.eqLocusM g.hom).subtype) (hom_ext fun x ↦ x.2)

/-- The canonical equalizer fork in `UnitalMagmaCat` is a limit cone. -/
def equalizerIsLimit {X Y : UnitalMagmaCat.{u}} (f g : X ⟶ Y) :
    IsLimit (equalizerFork f g) :=
  Fork.IsLimit.mk _
    (fun s ↦ ofHom
      { toFun := fun w ↦ ⟨s.ι w, ConcreteCategory.congr_hom s.condition w⟩
        map_one' := Subtype.ext (map_one s.ι.hom)
        map_mul' := fun x y ↦ Subtype.ext (map_mul s.ι.hom x y) })
    (fun _ ↦ rfl)
    (fun _ _ hm ↦ hom_ext fun w ↦ Subtype.ext (ConcreteCategory.congr_hom hm w))

/-- `UnitalMagmaCat.{u}` has all equalizers. -/
instance hasEqualizers : HasEqualizers UnitalMagmaCat.{u} :=
  @hasEqualizers_of_hasLimit_parallelPair UnitalMagmaCat.{u} _
    (fun {_ _} f g ↦ HasLimit.mk ⟨equalizerFork f g, equalizerIsLimit f g⟩)

/-- `UnitalMagmaCat.{u}` has all `u`-small limits. -/
instance hasLimitsOfSize : HasLimitsOfSize.{u, u} UnitalMagmaCat.{u} :=
  has_limits_of_hasEqualizers_and_products.{u}

/-- Canonical kernel inclusion `MonoidHom.mker f.hom ⟶ X` in `UnitalMagmaCat`. -/
def kernelι {X Y : UnitalMagmaCat.{u}} (f : X ⟶ Y) : of (MonoidHom.mker f.hom) ⟶ X :=
  ofHom (MonoidHom.mker f.hom).subtype

/-- Composing `UnitalMagmaCat.kernelι f` with `f` yields `0`. -/
lemma kernelι_comp {X Y : UnitalMagmaCat.{u}} (f : X ⟶ Y) : kernelι f ≫ f = 0 :=
  hom_ext fun x ↦ (MonoidHom.mem_mker.mp x.2).trans (zero_apply x).symm

/-- Explicit limit kernel fork on `MonoidHom.mker f.hom` for `f : X ⟶ Y` in `UnitalMagmaCat`. -/
def kernelIsLimit {X Y : UnitalMagmaCat.{u}} (f : X ⟶ Y) :
    IsLimit (KernelFork.ofι (kernelι f) (kernelι_comp f)) :=
  KernelFork.IsLimit.ofι _ _
    (fun {_} g hg ↦ ofHom
      { toFun := fun w ↦
          ⟨g w, (ConcreteCategory.congr_hom hg w).trans (zero_apply w)⟩
        map_one' := Subtype.ext (map_one g.hom)
        map_mul' := fun x y ↦ Subtype.ext (map_mul g.hom x y) })
    (fun _ _ ↦ rfl)
    (fun {_} _ _ _ hm ↦ hom_ext fun w ↦ Subtype.ext (ConcreteCategory.congr_hom hm w))

end UnitalMagmaCat

/-- `CoprodFreeOne M` is the categorical coproduct `FreeUM (ULift PUnit) ⨿ M` in
`UnitalMagmaCat.{u}`. -/
noncomputable def coprodFreeOne_isColimit (M : Type u) [MulOneClass M] :
    IsColimit (BinaryCofan.mk
      (UnitalMagmaCat.ofHom (FreeUM.lift fun _ : ULift.{u} PUnit ↦
        (CoprodFreeOne.gen : CoprodFreeOne M)))
      (UnitalMagmaCat.ofHom (CoprodFreeOne.inrHom (M := M)))) :=
  BinaryCofan.isColimitMk
    (fun s ↦ UnitalMagmaCat.ofHom
      (CoprodFreeOne.desc s.inr.hom (s.inl.hom (FreeUM.of (ULift.up PUnit.unit)))))
    (fun s ↦ by
      apply UnitalMagmaCat.hom_ext
      refine DFunLike.congr_fun (FreeUM.hom_ext fun a ↦ ?_)
      rcases a with ⟨⟨⟩⟩
      simp only [UnitalMagmaCat.hom_comp, UnitalMagmaCat.hom_ofHom, MonoidHom.comp_apply,
        FreeUM.lift_of, CoprodFreeOne.desc_gen])
    (fun s ↦ UnitalMagmaCat.hom_ext fun x ↦ CoprodFreeOne.desc_inrHom _ _ x)
    (fun s m h1 h2 ↦ UnitalMagmaCat.hom_ext fun q ↦ by
      have hm : m.hom =
          CoprodFreeOne.desc s.inr.hom (s.inl.hom (FreeUM.of (ULift.up PUnit.unit))) := by
        refine CoprodFreeOne.coprodHom_ext ?_ (fun x ↦ ?_)
        · have hm1 := ConcreteCategory.congr_hom h1 (FreeUM.of (ULift.up PUnit.unit))
          simpa only [UnitalMagmaCat.hom_comp, UnitalMagmaCat.hom_ofHom, MonoidHom.comp_apply,
            FreeUM.lift_of, CoprodFreeOne.desc_gen] using hm1
        · have hm2 := ConcreteCategory.congr_hom h2 x
          simpa only [UnitalMagmaCat.hom_comp, UnitalMagmaCat.hom_ofHom, MonoidHom.comp_apply,
            CoprodFreeOne.desc_inrHom] using hm2
      exact DFunLike.congr_fun hm q)

namespace UnitalMagmaCat

/-- A morphism in `UnitalMagmaCat` is a monomorphism iff its underlying map is injective. -/
theorem mono_iff_injective {X Y : UnitalMagmaCat.{u}} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f := by
  refine ⟨fun _ x₁ x₂ hx ↦ ?_, fun hf ↦
    ⟨fun g₁ g₂ hg ↦ hom_ext fun z ↦ hf (ConcreteCategory.congr_hom hg z)⟩⟩
  let g₁ : of (FreeUM (ULift.{u} PUnit)) ⟶ X := ofHom (FreeUM.lift fun _ ↦ x₁)
  let g₂ : of (FreeUM (ULift.{u} PUnit)) ⟶ X := ofHom (FreeUM.lift fun _ ↦ x₂)
  have hcomp : g₁ ≫ f = g₂ ≫ f :=
    Hom.ext (FreeUM.hom_ext fun _ ↦ hx)
  have heq : g₁ = g₂ := (cancel_mono f).mp hcomp
  exact ConcreteCategory.congr_hom heq (FreeUM.of (ULift.up PUnit.unit))

/-- Two morphisms `f : X ⟶ Z` and `g : Y ⟶ Z` in `UnitalMagmaCat` are jointly strongly
epimorphic iff the submonoid generated by `Set.range f ∪ Set.range g` is `⊤`. -/
theorem isJointlyStronglyEpi_iff_closure_eq_top {X Y Z : UnitalMagmaCat.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsJointlyStronglyEpi f g ↔ Submonoid.closure (Set.range f ∪ Set.range g) = ⊤ := by
  constructor
  · intro h
    let S : Submonoid Z := Submonoid.closure (Set.range f ∪ Set.range g)
    let m : of S ⟶ Z := ofHom S.subtype
    have hm : Mono m := (mono_iff_injective m).mpr Subtype.val_injective
    let u : X ⟶ of S := ofHom
      { toFun := fun x ↦ ⟨f x, Submonoid.subset_closure (Or.inl ⟨x, rfl⟩)⟩
        map_one' := Subtype.ext (map_one f.hom)
        map_mul' := fun a b ↦ Subtype.ext (map_mul f.hom a b) }
    let v : Y ⟶ of S := ofHom
      { toFun := fun y ↦ ⟨g y, Submonoid.subset_closure (Or.inr ⟨y, rfl⟩)⟩
        map_one' := Subtype.ext (map_one g.hom)
        map_mul' := fun a b ↦ Subtype.ext (map_mul g.hom a b) }
    have hIso : IsIso m := h m ⟨u, rfl⟩ ⟨v, rfl⟩
    have hsurj : Function.Surjective m := ((isIso_iff_bijective m).mp hIso).2
    ext z
    simp only [Submonoid.mem_top, iff_true]
    obtain ⟨⟨w, hw⟩, rfl⟩ := hsurj z
    exact hw
  · intro hclosure M m _ ⟨u, hu⟩ ⟨v, hv⟩
    have hinj : Function.Injective m := (mono_iff_injective m).mp inferInstance
    have hle : Submonoid.closure (Set.range f ∪ Set.range g) ≤ MonoidHom.mrange m.hom := by
      refine Submonoid.closure_le.mpr (Set.union_subset ?_ ?_)
      · rintro _ ⟨x, rfl⟩
        exact ⟨u x, ConcreteCategory.congr_hom hu x⟩
      · rintro _ ⟨y, rfl⟩
        exact ⟨v y, ConcreteCategory.congr_hom hv y⟩
    have hsurj : Function.Surjective m := fun z ↦
      hle (hclosure ▸ Submonoid.mem_top z)
    exact (isIso_iff_bijective m).mpr ⟨hinj, hsurj⟩

end UnitalMagmaCat

/-! ### Unital Magmas Admit No Nontrivial (Weakly) Protomodular Objects -/

private def umPullbackSubmonoid {X Y Z : UnitalMagmaCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    Submonoid (X × Y) where
  carrier := {p : X × Y | f p.1 = g p.2}
  one_mem' := (map_one f.hom).trans (map_one g.hom).symm
  mul_mem' := fun {_ _} (hp : f _ = g _) (hq : f _ = g _) ↦ by
    change f (_ * _) = g (_ * _)
    rw [map_mul, map_mul, hp, hq]

private def umPullbackFst {X Y Z : UnitalMagmaCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    UnitalMagmaCat.of (umPullbackSubmonoid f g) ⟶ X :=
  UnitalMagmaCat.ofHom
    { toFun := fun p ↦ p.1.1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

private def umPullbackSnd {X Y Z : UnitalMagmaCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    UnitalMagmaCat.of (umPullbackSubmonoid f g) ⟶ Y :=
  UnitalMagmaCat.ofHom
    { toFun := fun p ↦ p.1.2
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

private lemma umPullback_condition {X Y Z : UnitalMagmaCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    umPullbackFst f g ≫ f = umPullbackSnd f g ≫ g :=
  UnitalMagmaCat.hom_ext fun p ↦ p.2

private def umPullbackIsLimit {X Y Z : UnitalMagmaCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsLimit (PullbackCone.mk (umPullbackFst f g) (umPullbackSnd f g)
      (umPullback_condition f g)) :=
  PullbackCone.IsLimit.mk (umPullback_condition f g)
    (fun s ↦ UnitalMagmaCat.ofHom
      { toFun := fun w ↦ ⟨(s.fst w, s.snd w), ConcreteCategory.congr_hom s.condition w⟩
        map_one' := Subtype.ext (Prod.ext (map_one s.fst.hom) (map_one s.snd.hom))
        map_mul' := fun a b ↦
          Subtype.ext (Prod.ext (map_mul s.fst.hom a b) (map_mul s.snd.hom a b)) })
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun _ _ hfst hsnd ↦ UnitalMagmaCat.hom_ext fun w ↦ Subtype.ext (Prod.ext
      (ConcreteCategory.congr_hom hfst w) (ConcreteCategory.congr_hom hsnd w)))

private noncomputable def umExplicitPullbackPt {X E : UnitalMagmaCat.{u}}
    (P : PtCat X) (g : E ⟶ X) : PtCat E where
  obj := UnitalMagmaCat.of (umPullbackSubmonoid P.p g)
  p := umPullbackSnd P.p g
  s := UnitalMagmaCat.ofHom
    { toFun := fun y ↦ ⟨(P.s (g y), y), show P.p (P.s (g y)) = g y by
        rw [← comp_apply, P.sec, id_apply]⟩
      map_one' := by
        apply Subtype.ext; apply Prod.ext
        · change P.s (g 1) = 1
          rw [map_one g.hom, map_one P.s.hom]
        · rfl
      map_mul' := fun a b ↦ by
        apply Subtype.ext; apply Prod.ext
        · change P.s (g (a * b)) = P.s (g a) * P.s (g b)
          rw [map_mul g.hom, map_mul P.s.hom]
        · rfl }
  sec := UnitalMagmaCat.hom_ext fun _ ↦ rfl

private noncomputable def umExplicitPullbackIso {X E : UnitalMagmaCat.{u}}
    (P : PtCat X) (g : E ⟶ X) :
    (PtCat.pullback g).obj P ≅ umExplicitPullbackPt P g := by
  let Q := (PtCat.pullback g).obj P
  let Q₀ := umExplicitPullbackPt P g
  let eCone := IsLimit.conePointUniqueUpToIso (limit.isLimit _) (umPullbackIsLimit P.p g)
  let eObj : Q.obj ≅ Q₀.obj := eqToIso (PtCat.pullback_obj_obj g P) ≪≫ eCone
  have hCompL : eCone.hom ≫ umPullbackFst P.p g = pullback.fst P.p g := by
    have h := IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
      (umPullbackIsLimit P.p g) WalkingCospan.left
    simp only [PullbackCone.mk_pt, PullbackCone.mk_π_app_left] at h
    exact h
  have hCompR : eCone.hom ≫ umPullbackSnd P.p g = pullback.snd P.p g := by
    have h := IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
      (umPullbackIsLimit P.p g) WalkingCospan.right
    simp only [PullbackCone.mk_pt, PullbackCone.mk_π_app_right] at h
    exact h
  have hHomP : eObj.hom ≫ Q₀.p = Q.p := by
    have h : eObj.hom ≫ Q₀.p =
        eqToHom (PtCat.pullback_obj_obj g P) ≫ eCone.hom ≫ umPullbackSnd P.p g := rfl
    rw [h, hCompR]
    exact eq_of_heq ((eqToHom_comp_heq (pullback.snd P.p g) (PtCat.pullback_obj_obj g P)).trans
      (heq_of_eq (PtCat.pullback_obj_p g P).symm))
  have hsQ : Q.s ≫ eqToHom (PtCat.pullback_obj_obj g P) =
      pullback.lift (g ≫ P.s) (𝟙 E) (by simp) :=
    eq_of_heq ((comp_eqToHom_heq Q.s (PtCat.pullback_obj_obj g P)).trans
      (heq_of_eq (PtCat.pullback_obj_s g P).symm))
  have hHomS : Q.s ≫ eObj.hom = Q₀.s := by
    refine PullbackCone.IsLimit.hom_ext (umPullbackIsLimit P.p g) ?_ ?_
    · change (Q.s ≫ eObj.hom) ≫ umPullbackFst P.p g = Q₀.s ≫ umPullbackFst P.p g
      have h1 : (Q.s ≫ eObj.hom) ≫ umPullbackFst P.p g =
          ((Q.s ≫ eqToHom (PtCat.pullback_obj_obj g P)) ≫ eCone.hom) ≫
            umPullbackFst P.p g := rfl
      rw [h1, assoc _ eCone.hom, hCompL, hsQ, pullback.lift_fst]
      exact UnitalMagmaCat.hom_ext fun _ ↦ rfl
    · change (Q.s ≫ eObj.hom) ≫ umPullbackSnd P.p g = Q₀.s ≫ umPullbackSnd P.p g
      have h2 : (Q.s ≫ eObj.hom) ≫ umPullbackSnd P.p g =
          ((Q.s ≫ eqToHom (PtCat.pullback_obj_obj g P)) ≫ eCone.hom) ≫
            umPullbackSnd P.p g := rfl
      rw [h2, assoc _ eCone.hom, hCompR, hsQ, pullback.lift_snd]
      exact UnitalMagmaCat.hom_ext fun _ ↦ rfl
  exact PtCat.isoMk eObj hHomP hHomS

/-- Every weakly protomodular object in `UnitalMagmaCat` is subsingleton (trivial). -/
theorem unitalMagma_subsingleton_of_isWeaklyProtomodularObj {M : Type u} [MulOneClass M]
    (hM : IsWeaklyProtomodularObj (UnitalMagmaCat.of M)) : Subsingleton M := by
  refine ⟨fun a b ↦ ?_⟩
  suffices htriv : ∀ m : M, m = 1 from (htriv a).trans (htriv b).symm
  intro m
  let P : PtCat (UnitalMagmaCat.of M) :=
    { obj := UnitalMagmaCat.of (CoprodFreeOne M)
      p := UnitalMagmaCat.ofHom (CoprodFreeOne.fold m)
      s := UnitalMagmaCat.ofHom CoprodFreeOne.inrHom
      sec := UnitalMagmaCat.Hom.ext (CoprodFreeOne.fold_inrHom m) }
  have hJSE : IsJointlyStronglyEpi (UnitalMagmaCat.kernelι P.p) P.s :=
    (isStrongPoint_iff_of_isKernel P (UnitalMagmaCat.kernelIsLimit P.p)).mp (hM P)
  have hcl : Submonoid.closure (Set.range (UnitalMagmaCat.kernelι P.p) ∪ Set.range P.s) = ⊤ :=
    (UnitalMagmaCat.isJointlyStronglyEpi_iff_closure_eq_top
      (UnitalMagmaCat.kernelι P.p) P.s).mp hJSE
  let sub : Submonoid (CoprodFreeOne M) :=
    { carrier := {t : CoprodFreeOne M | t ≠ CoprodFreeOne.gen ∨ CoprodFreeOne.fold m t = 1}
      one_mem' := Or.inl CoprodFreeOne.one_ne_gen
      mul_mem' := fun {u v} hu hv ↦ by
        by_cases huv : u * v = CoprodFreeOne.gen
        · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (CoprodFreeOne.mul_eq_gen_iff u v).mp huv
          · rcases hv with hne | h1
            · exact absurd rfl hne
            · refine Or.inr ?_
              rw [map_mul (CoprodFreeOne.fold m), map_one, h1, one_mul]
          · rcases hu with hne | h1
            · exact absurd rfl hne
            · refine Or.inr ?_
              rw [map_mul (CoprodFreeOne.fold m), map_one, h1, mul_one]
        · exact Or.inl huv }
  have hle : Submonoid.closure (Set.range (UnitalMagmaCat.kernelι P.p) ∪ Set.range P.s) ≤
      sub := by
    refine Submonoid.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨⟨t, ht⟩, rfl⟩
      exact Or.inr ht
    · rintro _ ⟨x, rfl⟩
      exact Or.inl (CoprodFreeOne.inrHom_ne_gen x)
  have hgen : (CoprodFreeOne.gen : CoprodFreeOne M) ∈ sub :=
    hle (hcl ▸ Submonoid.mem_top _)
  rcases hgen with hne | h1
  · exact absurd rfl hne
  · simpa only [CoprodFreeOne.fold_gen] using h1

/-- An object in `UnitalMagmaCat` is weakly protomodular if and only if it is subsingleton. -/
theorem unitalMagma_isWeaklyProtomodularObj_iff_subsingleton {M : Type u} [MulOneClass M] :
    IsWeaklyProtomodularObj (UnitalMagmaCat.of M) ↔ Subsingleton M :=
  ⟨unitalMagma_subsingleton_of_isWeaklyProtomodularObj, fun _ ↦
    isWeaklyProtomodularObj_of_isZero (UnitalMagmaCat.isZero_of_subsingleton (UnitalMagmaCat.of M))⟩

/-- An object in `UnitalMagmaCat` is protomodular if and only if it is subsingleton. -/
theorem unitalMagma_isProtomodularObj_iff_subsingleton {M : Type u} [MulOneClass M] :
    IsProtomodularObj (UnitalMagmaCat.of M) ↔ Subsingleton M := by
  refine ⟨fun h ↦
    unitalMagma_subsingleton_of_isWeaklyProtomodularObj h.isWeaklyProtomodularObj, fun _ ↦ ?_⟩
  intro P E g
  let Q₀ := umExplicitPullbackPt P g
  refine IsStrongPoint.of_iso (umExplicitPullbackIso P g).symm ?_
  refine (isStrongPoint_iff_of_isKernel Q₀ (UnitalMagmaCat.kernelIsLimit Q₀.p)).mpr ?_
  rw [UnitalMagmaCat.isJointlyStronglyEpi_iff_closure_eq_top]
  ext w
  simp only [Submonoid.mem_top, iff_true]
  rcases w with ⟨⟨a, y⟩, hy⟩
  have haKer : P.p a = 1 := Subsingleton.elim (P.p a) 1
  let wk : Q₀.obj := ⟨(a, 1), haKer.trans (map_one g.hom).symm⟩
  have hwk_mem :
      wk ∈ Submonoid.closure (Set.range (UnitalMagmaCat.kernelι Q₀.p) ∪ Set.range Q₀.s) :=
    Submonoid.subset_closure (Or.inl ⟨⟨wk, rfl⟩, rfl⟩)
  have hws_mem :
      Q₀.s y ∈ Submonoid.closure (Set.range (UnitalMagmaCat.kernelι Q₀.p) ∪ Set.range Q₀.s) :=
    Submonoid.subset_closure (Or.inr ⟨y, rfl⟩)
  have hdecomp : Q₀.s y * wk = ⟨(a, y), hy⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · change P.s (g y) * a = a
      rw [Subsingleton.elim (g y) 1, map_one P.s.hom, one_mul]
    · exact mul_one y
  rw [← hdecomp]
  exact mul_mem hws_mem hwk_mem

/-- The variety `UnitalMagmaCat` of unital magmas is not protomodular in any universe. -/
theorem unitalMagma_not_isProtomodular : ¬ IsProtomodular UnitalMagmaCat.{u} := by
  intro hC
  have hW : IsWeaklyProtomodularObj (UnitalMagmaCat.of (FreeUM (ULift.{u} Bool))) :=
    isProtomodular_iff_forall_isWeaklyProtomodularObj.mp hC
      (UnitalMagmaCat.of (FreeUM (ULift.{u} Bool)))
  exact @false_of_nontrivial_of_subsingleton (FreeUM (ULift.{u} Bool)) _
    (unitalMagma_subsingleton_of_isWeaklyProtomodularObj hW)

/-- Concrete positive witness: the trivial unital magma `PUnit` is protomodular in
`UnitalMagmaCat`. -/
theorem unitalMagma_isProtomodularObj_punit :
    IsProtomodularObj (UnitalMagmaCat.of PUnit.{u + 1}) :=
  unitalMagma_isProtomodularObj_iff_subsingleton.mpr inferInstance

/-- Concrete non-abelian group witness (paper §1, L105): `Equiv.Perm (Fin 3)` is not even weakly
protomodular in `UnitalMagmaCat`. -/
theorem unitalMagma_not_isWeaklyProtomodularObj_perm3 :
    ¬ IsWeaklyProtomodularObj (UnitalMagmaCat.of (Equiv.Perm (Fin 3))) := by
  intro hW
  exact @false_of_nontrivial_of_subsingleton (Equiv.Perm (Fin 3)) _
    (unitalMagma_subsingleton_of_isWeaklyProtomodularObj hW)

end Papers.arxiv_2409_19076
