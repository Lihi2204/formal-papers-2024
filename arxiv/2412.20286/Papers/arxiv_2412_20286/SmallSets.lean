module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Menni, Walter Tholen, "Revisiting
   Hugo Volger's paper Uber die Existenz der freien Algebren", arXiv:2412.20286 (v2),
   https://arxiv.org/abs/2412.20286v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monad.Endofunctor.BarrLifting
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.CategoryTheory.Limits.Creates
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Skeletal
import Mathlib.CategoryTheory.Yoneda
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Skeleton of Small Sets, Algebraic Theories, and Trivial-Theory Algebras

Formalizes the foundational setup of Section 3 (`Volger_March_2026.tex`, lines 470–488 and 633)
of Matías Menni and Walter Tholen, *Revisiting Hugo Volger's paper Über die Existenz der freien
Algebren* (`arXiv:2412.20286v2`):

- **Skeleton `S_r`**: `SmallSetsSkeleton r` is a skeletal small category of sets of cardinality
  strictly less than an infinite regular cardinal `r : Cardinal.{w}`, equipped with its fully
  faithful canonical inclusion `smallSetsIncl r : SmallSetsSkeleton r ⥤ Type w`, an equivalence
  onto the full subcategory of `Type w` on `{X : Type w | #X < r}`, and canonical objects
  `smallSetsZero`, `smallSetsOne`, and `smallSetsNat`.
- **Limits and colimits**: `SmallSetsSkeleton r` has `< r`-ary coproducts and pushouts preserved
  by `smallSetsIncl r`; dually `(SmallSetsSkeleton r)ᵒᵖ` has `< r`-ary products and pullbacks
  preserved by `(smallSetsIncl r).op`, which therefore also preserves weak pullbacks.
- **Algebraic theories and algebras**: `AlgebraicTheory r`, `AlgIn E A`, `Alg A`, the forgetful
  functor `forgetfulAlgFunctor`, the restricted hom algebra `restrictedHom r X`, and the
  equivalence `trivialTheoryAlgEquiv : Alg (trivialAlgebraicTheory r hr) ≌ Type w`.

## Source correspondence

- `Volger_March_2026.tex`, lines 470–477 (Section 3: `S_r`, `AlgebraicTheory`, `Alg`, `U`):
  `SmallSetsSkeleton`, `smallSetsSkeleton_skeletal`, `smallSetsIncl`,
  `smallSetsEquivFullSubcategory`, `PreservesCardProducts`, `AlgebraicTheory`, `AlgIn`, `Alg`,
  `forgetfulAlgInFunctor`, `forgetfulAlgFunctor`.
- `Volger_March_2026.tex`, lines 479–488 (Section 3: `S_rᵒᵖ`, `X^{(-)}`, trivial theory equiv):
  `trivialAlgebraicTheory`, `restrictedHom`, `restrictedHom_preservesCardProducts`,
  `restrictedHomAlg`, `trivialTheoryAlgEquiv`.
- `Volger_March_2026.tex`, lines 472, 633 (Section 3: `< r`-ary products and pullbacks in
  `S_rᵒᵖ`): `hasColimitsOfShape_discrete_smallSetsSkeleton`,
  `preservesColimitsOfShape_discrete_smallSetsIncl`, `hasProductsOfShape_smallSetsSkeletonOp`,
  `preservesLimitsOfShape_discrete_smallSetsInclOp`, `hasPushouts_smallSetsSkeleton`,
  `hasPullbacks_smallSetsSkeletonOp`, `preservesLimitsOfShape_walkingCospan_smallSetsInclOp`,
  `preservesWeakPullbacks_smallSetsInclOp`.
-/

public section

namespace CategoryTheory.Functor
export PaperLib.CategoryTheory.Functor (PreservesWeakPullbacks)
end CategoryTheory.Functor

namespace Papers.arxiv_2412_20286

open CategoryTheory Category Limits Opposite ConcreteCategory Functor
open scoped Cardinal

section Skeleton

universe w

/-- A skeletal small category `S_r` representing sets of cardinality strictly less than `r`,
parametrized by initial ordinals below `r.ord`. -/
@[expose]
def SmallSetsSkeleton (r : Cardinal.{w}) : Type w :=
  { x : r.ord.ToType // x.toOrd.1 = x.toOrd.1.card.ord }

/-- Definitional characterization of `SmallSetsSkeleton`. -/
theorem smallSetsSkeleton_def (r : Cardinal.{w}) :
    SmallSetsSkeleton r = { x : r.ord.ToType // x.toOrd.1 = x.toOrd.1.card.ord } :=
  rfl

@[implicit_reducible]
noncomputable instance instSmallCategorySmallSetsSkeleton (r : Cardinal.{w}) :
    SmallCategory (SmallSetsSkeleton r) where
  Hom x y := x.1.toOrd.1.ToType ⟶ y.1.toOrd.1.ToType
  id x := 𝟙 x.1.toOrd.1.ToType
  comp f g := f ≫ g

/-- Canonical full inclusion functor `I : S_r ⥤ Type w` sending an initial-ordinal object to
its underlying type. -/
@[implicit_reducible, expose]
noncomputable def smallSetsIncl (r : Cardinal.{w}) : SmallSetsSkeleton r ⥤ Type w where
  obj x := x.1.toOrd.1.ToType
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Witness that `smallSetsIncl r` is fully faithful. -/
noncomputable def smallSetsInclFullyFaithful (r : Cardinal.{w}) :
    (smallSetsIncl r).FullyFaithful where
  preimage f := f
  map_preimage _ := rfl
  preimage_map _ := rfl

noncomputable instance instFullSmallSetsIncl (r : Cardinal.{w}) : (smallSetsIncl r).Full :=
  (smallSetsInclFullyFaithful r).full

noncomputable instance instFaithfulSmallSetsIncl (r : Cardinal.{w}) :
    (smallSetsIncl r).Faithful :=
  (smallSetsInclFullyFaithful r).faithful

/-- Preimage cancellation for `smallSetsIncl r`. -/
theorem smallSetsIncl_map_preimage {r : Cardinal.{w}} {x y : SmallSetsSkeleton r}
    (f : (smallSetsIncl r).obj x ⟶ (smallSetsIncl r).obj y) :
    (smallSetsIncl r).map ((smallSetsIncl r).preimage f) = f :=
  Functor.map_preimage _ f

/-- Every object in the image of `smallSetsIncl r` has cardinality strictly less than `r`. -/
theorem card_smallSetsIncl_obj_lt (r : Cardinal.{w}) (x : SmallSetsSkeleton r) :
    #((smallSetsIncl r).obj x) < r := by
  change #(x.1.toOrd.1.ToType) < r
  rw [Cardinal.mk_toType, ← Cardinal.lt_ord]
  exact x.1.toOrd.2

/-- The category `SmallSetsSkeleton r` is skeletal: isomorphic objects are equal. -/
theorem smallSetsSkeleton_skeletal (r : Cardinal.{w}) : Skeletal (SmallSetsSkeleton r) := by
  rintro x y ⟨e⟩
  have hEquiv : ((smallSetsIncl r).obj x) ≃ ((smallSetsIncl r).obj y) :=
    ((smallSetsIncl r).mapIso e).toEquiv
  have hMk : #((smallSetsIncl r).obj x) = #((smallSetsIncl r).obj y) :=
    Cardinal.mk_congr hEquiv
  have hCard : x.1.toOrd.1.card = y.1.toOrd.1.card := by
    simpa [smallSetsIncl, Cardinal.mk_toType] using hMk
  have hOrd : x.1.toOrd.1 = y.1.toOrd.1 := by
    rw [x.2, y.2, hCard]
  exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext hOrd))

/-- Construct an object of `SmallSetsSkeleton r` representing a type `X : Type w` of cardinality
strictly less than `r`. -/
noncomputable def smallSetsOfType (r : Cardinal.{w}) (X : Type w) (hX : #X < r) :
    SmallSetsSkeleton r :=
  let x₀ : r.ord.ToType :=
    Ordinal.ToType.mk ⟨(#X).ord, Cardinal.lt_ord.mpr (by simpa using hX)⟩
  ⟨x₀, by simp [x₀, Ordinal.ToType.toOrd, Cardinal.card_ord]⟩

/-- Canonical isomorphism between `(smallSetsIncl r).obj (smallSetsOfType r X hX)` and `X`. -/
noncomputable def smallSetsOfTypeIso (r : Cardinal.{w}) (X : Type w) (hX : #X < r) :
    (smallSetsIncl r).obj (smallSetsOfType r X hX) ≅ X :=
  have hmk : #((smallSetsIncl r).obj (smallSetsOfType r X hX)) = #X := by
    change #((smallSetsOfType r X hX).1.toOrd.1.ToType) = #X
    simp [smallSetsOfType, Cardinal.mk_toType, Ordinal.ToType.toOrd, Cardinal.card_ord]
  (Classical.choice (Cardinal.eq.mp hmk)).toIso

/-- Lifting `smallSetsIncl r` into the full subcategory of `Type w` on `{X | #X < r}`. -/
@[implicit_reducible, expose]
noncomputable def smallSetsToFullSubcategory (r : Cardinal.{w}) :
    SmallSetsSkeleton r ⥤ ObjectProperty.FullSubcategory (fun X : Type w ↦ #X < r) :=
  ObjectProperty.lift (fun X : Type w ↦ #X < r) (smallSetsIncl r) (card_smallSetsIncl_obj_lt r)

noncomputable instance instFaithfulSmallSetsToFullSubcategory (r : Cardinal.{w}) :
    (smallSetsToFullSubcategory r).Faithful :=
  Functor.Faithful.of_comp_iso
    (ObjectProperty.liftCompιIso (fun X : Type w ↦ #X < r) (smallSetsIncl r)
      (card_smallSetsIncl_obj_lt r))

noncomputable instance instFullSmallSetsToFullSubcategory (r : Cardinal.{w}) :
    (smallSetsToFullSubcategory r).Full :=
  Functor.Full.of_comp_faithful_iso
    (ObjectProperty.liftCompιIso (fun X : Type w ↦ #X < r) (smallSetsIncl r)
      (card_smallSetsIncl_obj_lt r))

noncomputable instance instEssSurjSmallSetsToFullSubcategory (r : Cardinal.{w}) :
    (smallSetsToFullSubcategory r).EssSurj where
  mem_essImage X :=
    ⟨smallSetsOfType r X.obj X.property,
      ⟨ObjectProperty.isoMk _
        (X := (smallSetsToFullSubcategory r).obj (smallSetsOfType r X.obj X.property))
        (Y := X) (smallSetsOfTypeIso r X.obj X.property)⟩⟩

noncomputable instance instIsEquivalenceSmallSetsToFullSubcategory (r : Cardinal.{w}) :
    (smallSetsToFullSubcategory r).IsEquivalence where

/-- Equivalence between `SmallSetsSkeleton r` and the full subcategory of `Type w` spanned by
types of cardinality strictly less than `r`. -/
noncomputable def smallSetsEquivFullSubcategory (r : Cardinal.{w}) :
    SmallSetsSkeleton r ≌ ObjectProperty.FullSubcategory (fun X : Type w ↦ #X < r) :=
  (smallSetsToFullSubcategory r).asEquivalence

/-- The canonical empty object `0` in `SmallSetsSkeleton r` for regular `r`. -/
noncomputable def smallSetsZero (r : Cardinal.{w}) (hr : r.IsRegular) :
    SmallSetsSkeleton r :=
  smallSetsOfType r (PEmpty : Type w) (by simpa using hr.pos)

/-- Isomorphism `(smallSetsIncl r).obj (smallSetsZero r hr) ≅ PEmpty`. -/
noncomputable def smallSetsZeroIsoPEmpty (r : Cardinal.{w}) (hr : r.IsRegular) :
    (smallSetsIncl r).obj (smallSetsZero r hr) ≅ (PEmpty : Type w) :=
  smallSetsOfTypeIso r (PEmpty : Type w) (by simpa using hr.pos)

instance instIsEmptySmallSetsZero (r : Cardinal.{w}) (hr : r.IsRegular) :
    IsEmpty ((smallSetsIncl r).obj (smallSetsZero r hr)) :=
  (smallSetsZeroIsoPEmpty r hr).toEquiv.isEmpty

/-- The canonical singleton object `1` in `SmallSetsSkeleton r` for regular `r`. -/
noncomputable def smallSetsOne (r : Cardinal.{w}) (hr : r.IsRegular) :
    SmallSetsSkeleton r :=
  smallSetsOfType r (PUnit : Type w) (by simpa using hr.nat_lt 1)

/-- Isomorphism `(smallSetsIncl r).obj (smallSetsOne r hr) ≅ PUnit`. -/
noncomputable def smallSetsOneIsoPUnit (r : Cardinal.{w}) (hr : r.IsRegular) :
    (smallSetsIncl r).obj (smallSetsOne r hr) ≅ (PUnit : Type w) :=
  smallSetsOfTypeIso r (PUnit : Type w) (by simpa using hr.nat_lt 1)

noncomputable instance instUniqueSmallSetsOne (r : Cardinal.{w}) (hr : r.IsRegular) :
    Unique ((smallSetsIncl r).obj (smallSetsOne r hr)) :=
  (smallSetsOneIsoPUnit r hr).toEquiv.unique

/-- The canonical `n`-element object in `SmallSetsSkeleton r` for an infinite regular cardinal `r`
and `n : ℕ`. -/
noncomputable def smallSetsNat (r : Cardinal.{w}) (hr : r.IsRegular) (n : ℕ) :
    SmallSetsSkeleton r :=
  smallSetsOfType r (ULift.{w} (Fin n)) (by simpa using hr.nat_lt n)

/-- Isomorphism `(smallSetsIncl r).obj (smallSetsNat r hr n) ≅ ULift.{w} (Fin n)`. -/
noncomputable def smallSetsNatIso (r : Cardinal.{w}) (hr : r.IsRegular) (n : ℕ) :
    (smallSetsIncl r).obj (smallSetsNat r hr n) ≅ ULift.{w} (Fin n) :=
  smallSetsOfTypeIso r (ULift.{w} (Fin n)) (by simpa using hr.nat_lt n)

/-- Equivalence `(smallSetsIncl r).obj (smallSetsNat r hr n) ≃ ULift.{w} (Fin n)`. -/
noncomputable def smallSetsNatEquiv (r : Cardinal.{w}) (hr : r.IsRegular) (n : ℕ) :
    (smallSetsIncl r).obj (smallSetsNat r hr n) ≃ ULift.{w} (Fin n) :=
  (smallSetsNatIso r hr n).toEquiv

end Skeleton

section LimitsAndColimits

universe w

private theorem card_colimit_discrete_lt (r : Cardinal.{w}) (hr : r.IsRegular) (I : Type w)
    (hI : #I < r) (K : Discrete I ⥤ SmallSetsSkeleton r) :
    #(colimit (K ⋙ smallSetsIncl r) : Type w) < r := by
  let F := K ⋙ smallSetsIncl r
  have hsurj :
      Function.Surjective (fun p : (Σ i : I, F.obj ⟨i⟩) ↦ colimit.ι F ⟨p.1⟩ p.2) := by
    intro z
    obtain ⟨⟨i⟩, y, rfl⟩ := Types.jointly_surjective' z
    exact ⟨⟨i, y⟩, rfl⟩
  have hle : #(colimit F : Type w) ≤ #(Σ i : I, F.obj ⟨i⟩) :=
    Cardinal.mk_le_of_surjective hsurj
  rw [Cardinal.mk_sigma] at hle
  exact hle.trans_lt (Cardinal.sum_lt_of_isRegular hr hI fun i ↦
    card_smallSetsIncl_obj_lt r (K.obj ⟨i⟩))

/-- `SmallSetsSkeleton r` admits `I`-indexed coproducts for every `I : Type w` with `#I < r`. -/
theorem hasColimitsOfShape_discrete_smallSetsSkeleton (r : Cardinal.{w}) (hr : r.IsRegular)
    (I : Type w) (hI : #I < r) :
    Limits.HasColimitsOfShape (Discrete I) (SmallSetsSkeleton r) where
  has_colimit K :=
    let hlt := card_colimit_discrete_lt r hr I hI K
    have : CreatesColimit K (smallSetsIncl r) :=
      createsColimitOfFullyFaithfulOfIso (smallSetsOfType r _ hlt) (smallSetsOfTypeIso r _ hlt)
    hasColimit_of_created K (smallSetsIncl r)

/-- The canonical inclusion `smallSetsIncl r` preserves `I`-indexed coproducts for `#I < r`. -/
theorem preservesColimitsOfShape_discrete_smallSetsIncl (r : Cardinal.{w}) (hr : r.IsRegular)
    (I : Type w) (hI : #I < r) :
    Limits.PreservesColimitsOfShape (Discrete I) (smallSetsIncl r) where
  preservesColimit {K} :=
    let hlt := card_colimit_discrete_lt r hr I hI K
    have : CreatesColimit K (smallSetsIncl r) :=
      createsColimitOfFullyFaithfulOfIso (smallSetsOfType r _ hlt) (smallSetsOfTypeIso r _ hlt)
    preservesColimit_of_createsColimit_and_hasColimit K (smallSetsIncl r)

/-- `(SmallSetsSkeleton r)ᵒᵖ` admits `I`-indexed products for every `I : Type w` with `#I < r`. -/
theorem hasProductsOfShape_smallSetsSkeletonOp (r : Cardinal.{w}) (hr : r.IsRegular)
    (I : Type w) (hI : #I < r) :
    Limits.HasProductsOfShape I (SmallSetsSkeleton r)ᵒᵖ :=
  have := hasColimitsOfShape_discrete_smallSetsSkeleton r hr I hI
  Limits.hasProductsOfShape_opposite I

/-- `(smallSetsIncl r).op` preserves `I`-indexed products for `#I < r`. -/
theorem preservesLimitsOfShape_discrete_smallSetsInclOp (r : Cardinal.{w}) (hr : r.IsRegular)
    (I : Type w) (hI : #I < r) :
    Limits.PreservesLimitsOfShape (Discrete I) (smallSetsIncl r).op :=
  have := preservesColimitsOfShape_discrete_smallSetsIncl r hr I hI
  Limits.preservesLimitsOfShape_op (Discrete I) (smallSetsIncl r)

private theorem card_colimit_walkingSpan_lt (r : Cardinal.{w}) (hr : r.IsRegular)
    (K : Limits.WalkingSpan ⥤ SmallSetsSkeleton r) :
    #(colimit (K ⋙ smallSetsIncl r) : Type w) < r := by
  let F := K ⋙ smallSetsIncl r
  have hsurj : Function.Surjective
      (Sum.elim (colimit.ι F .left) (colimit.ι F .right) :
        F.obj .left ⊕ F.obj .right → (colimit F : Type w)) := by
    intro z
    obtain ⟨j, y, rfl⟩ := Types.jointly_surjective' z
    rcases j with _ | (_ | _)
    · refine ⟨Sum.inl (F.map Limits.WalkingSpan.Hom.fst y), ?_⟩
      simp
    · exact ⟨Sum.inl y, rfl⟩
    · exact ⟨Sum.inr y, rfl⟩
  have hle : #(colimit F : Type w) ≤ #(F.obj .left ⊕ F.obj .right) :=
    Cardinal.mk_le_of_surjective hsurj
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id] at hle
  exact hle.trans_lt (Cardinal.add_lt_of_lt hr.aleph0_le
    (card_smallSetsIncl_obj_lt r (K.obj .left))
    (card_smallSetsIncl_obj_lt r (K.obj .right)))

/-- `SmallSetsSkeleton r` admits pushouts for any infinite regular cardinal `r`. -/
theorem hasPushouts_smallSetsSkeleton (r : Cardinal.{w}) (hr : r.IsRegular) :
    Limits.HasPushouts (SmallSetsSkeleton r) where
  has_colimit K :=
    let hlt := card_colimit_walkingSpan_lt r hr K
    have : CreatesColimit K (smallSetsIncl r) :=
      createsColimitOfFullyFaithfulOfIso (smallSetsOfType r _ hlt) (smallSetsOfTypeIso r _ hlt)
    hasColimit_of_created K (smallSetsIncl r)

/-- `smallSetsIncl r` preserves pushouts for any infinite regular cardinal `r`. -/
theorem preservesColimitsOfShape_walkingSpan_smallSetsIncl (r : Cardinal.{w})
    (hr : r.IsRegular) :
    Limits.PreservesColimitsOfShape Limits.WalkingSpan (smallSetsIncl r) where
  preservesColimit {K} :=
    let hlt := card_colimit_walkingSpan_lt r hr K
    have : CreatesColimit K (smallSetsIncl r) :=
      createsColimitOfFullyFaithfulOfIso (smallSetsOfType r _ hlt) (smallSetsOfTypeIso r _ hlt)
    preservesColimit_of_createsColimit_and_hasColimit K (smallSetsIncl r)

/-- `(SmallSetsSkeleton r)ᵒᵖ` admits pullbacks for any infinite regular cardinal `r`. -/
theorem hasPullbacks_smallSetsSkeletonOp (r : Cardinal.{w}) (hr : r.IsRegular) :
    Limits.HasPullbacks (SmallSetsSkeleton r)ᵒᵖ :=
  have := hasPushouts_smallSetsSkeleton r hr
  Limits.hasPullbacks_opposite

/-- `(smallSetsIncl r).op` preserves pullbacks for any infinite regular cardinal `r`. -/
theorem preservesLimitsOfShape_walkingCospan_smallSetsInclOp (r : Cardinal.{w})
    (hr : r.IsRegular) :
    Limits.PreservesLimitsOfShape Limits.WalkingCospan (smallSetsIncl r).op :=
  have := preservesColimitsOfShape_walkingSpan_smallSetsIncl r hr
  have := Limits.preservesColimitsOfShape_of_equiv Limits.walkingCospanOpEquiv.symm
    (smallSetsIncl r)
  Limits.preservesLimitsOfShape_op Limits.WalkingCospan (smallSetsIncl r)

/-- `(smallSetsIncl r).op` preserves weak pullbacks for any infinite regular cardinal `r`. -/
theorem preservesWeakPullbacks_smallSetsInclOp (r : Cardinal.{w}) (hr : r.IsRegular) :
    (smallSetsIncl r).op.PreservesWeakPullbacks :=
  have := preservesLimitsOfShape_walkingCospan_smallSetsInclOp r hr
  inferInstance

end LimitsAndColimits

section AlgebraicTheories

universe v₁ v₂ v₃ u₁ u₂ u₃ w

/-- Preservation of all products indexed by types `I : Type w` of cardinality `#I < r`. -/
def PreservesCardProducts {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C]
    (F : B ⥤ C) (r : Cardinal.{w}) : Prop :=
  ∀ (I : Type w), #I < r → Limits.PreservesLimitsOfShape (Discrete I) F

/-- Definitional unfolding of `PreservesCardProducts`. -/
theorem preservesCardProducts_def {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C]
    (F : B ⥤ C) (r : Cardinal.{w}) :
    PreservesCardProducts F r =
      (∀ (I : Type w), #I < r → Limits.PreservesLimitsOfShape (Discrete I) F) := by exact rfl

/-- Characterization of `PreservesCardProducts`. -/
theorem preservesCardProducts_iff {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C]
    (F : B ⥤ C) (r : Cardinal.{w}) :
    PreservesCardProducts F r ↔
      ∀ (I : Type w), #I < r → Limits.PreservesLimitsOfShape (Discrete I) F :=
  Iff.rfl

/-- An algebraic theory of presentation rank `r` consists of a small category `Cat` together with
a bijective-on-objects functor `functor : (SmallSetsSkeleton r)ᵒᵖ ⥤ Cat` preserving `< r`-ary
products (`Volger_March_2026.tex`, lines 472–473). -/
structure AlgebraicTheory (r : Cardinal.{w}) where
  /-- The underlying small category of the algebraic theory. -/
  Cat : Type w
  /-- Small category instance on `Cat`. -/
  [catInst : SmallCategory Cat]
  /-- The canonical bijective-on-objects `< r`-product-preserving functor from `S_rᵒᵖ`. -/
  functor : (SmallSetsSkeleton r)ᵒᵖ ⥤ Cat
  /-- `functor` is bijective on objects. -/
  bijective_obj : Function.Bijective functor.obj
  /-- `functor` preserves all products indexed by `< r`-small types. -/
  preserves_products : PreservesCardProducts functor r

scoped[Papers.arxiv_2412_20286] attribute [instance] AlgebraicTheory.catInst

/-- The trivial algebraic theory `(SmallSetsSkeleton r)ᵒᵖ` equipped with its identity functor
(`Volger_March_2026.tex`, lines 479–481). -/
@[implicit_reducible, expose]
noncomputable def trivialAlgebraicTheory (r : Cardinal.{w}) (_hr : r.IsRegular) :
    AlgebraicTheory r where
  Cat := (SmallSetsSkeleton r)ᵒᵖ
  functor := 𝟭 (SmallSetsSkeleton r)ᵒᵖ
  bijective_obj := Function.bijective_id
  preserves_products := by intro I _; infer_instance

@[simp]
theorem trivialAlgebraicTheory_Cat (r : Cardinal.{w}) (hr : r.IsRegular) :
    (trivialAlgebraicTheory r hr).Cat = (SmallSetsSkeleton r)ᵒᵖ :=
  rfl

@[simp]
theorem trivialAlgebraicTheory_functor (r : Cardinal.{w}) (hr : r.IsRegular) :
    (trivialAlgebraicTheory r hr).functor = 𝟭 (SmallSetsSkeleton r)ᵒᵖ :=
  rfl

/-- Any algebraic theory `A : AlgebraicTheory r` admits all products of cardinality `< r`. -/
theorem hasProductsOfShape_of_algebraicTheory {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) (I : Type w) (hI : #I < r) :
    Limits.HasProductsOfShape I A.Cat where
  has_limit K := by
    have := hasProductsOfShape_smallSetsSkeletonOp r hr I hI
    have := A.preserves_products I hI
    let s : I → (SmallSetsSkeleton r)ᵒᵖ := fun i ↦
      Classical.choose (A.bijective_obj.surjective (K.obj ⟨i⟩))
    have hs : ∀ i, A.functor.obj (s i) = K.obj ⟨i⟩ := fun i ↦
      Classical.choose_spec (A.bijective_obj.surjective (K.obj ⟨i⟩))
    let K₀ : Discrete I ⥤ (SmallSetsSkeleton r)ᵒᵖ := Discrete.functor s
    have hIso : K₀ ⋙ A.functor ≅ K := Discrete.natIso fun ⟨i⟩ ↦ eqToIso (hs i)
    have : HasLimit (K₀ ⋙ A.functor) :=
      ⟨⟨_, isLimitOfPreserves A.functor (limit.isLimit K₀)⟩⟩
    exact hasLimit_of_iso hIso

/-- The category `AlgIn E A` of `E`-valued `A`-algebras, i.e., `< r`-product-preserving
functors `A.Cat ⥤ E` (`Volger_March_2026.tex`, lines 473–475). -/
abbrev AlgIn {r : Cardinal.{w}} (E : Type u₃) [Category.{v₃} E]
    (A : AlgebraicTheory r) : Type (max w v₃ u₃) :=
  ObjectProperty.FullSubcategory (fun X : A.Cat ⥤ E ↦ PreservesCardProducts X r)

/-- Definitional unfolding of `AlgIn`. -/
theorem algIn_def {r : Cardinal.{w}} (E : Type u₃) [Category.{v₃} E] (A : AlgebraicTheory r) :
    AlgIn E A =
      ObjectProperty.FullSubcategory (fun X : A.Cat ⥤ E ↦ PreservesCardProducts X r) :=
  rfl

/-- The category `Alg A` of `Set`-valued `A`-algebras (`Volger_March_2026.tex`, lines 473–475). -/
abbrev Alg {r : Cardinal.{w}} (A : AlgebraicTheory r) :=
  AlgIn (Type w) A

/-- Forgetful evaluation functor `U : AlgIn E A ⥤ E` evaluating an algebra at `A¹`
(`Volger_March_2026.tex`, lines 475–476). -/
@[implicit_reducible, expose]
noncomputable def forgetfulAlgInFunctor {r : Cardinal.{w}}
    (E : Type u₃) [Category.{v₃} E] (hr : r.IsRegular) (A : AlgebraicTheory r) :
    AlgIn E A ⥤ E where
  obj X := X.obj.obj (A.functor.obj (op (smallSetsOne r hr)))
  map f := f.hom.app (A.functor.obj (op (smallSetsOne r hr)))

@[simp]
theorem forgetfulAlgInFunctor_obj {r : Cardinal.{w}} (E : Type u₃) [Category.{v₃} E]
    (hr : r.IsRegular) (A : AlgebraicTheory r) (X : AlgIn E A) :
    (forgetfulAlgInFunctor E hr A).obj X =
      X.obj.obj (A.functor.obj (op (smallSetsOne r hr))) :=
  rfl

@[simp]
theorem forgetfulAlgInFunctor_map {r : Cardinal.{w}} (E : Type u₃) [Category.{v₃} E]
    (hr : r.IsRegular) (A : AlgebraicTheory r) {X Y : AlgIn E A} (f : X ⟶ Y) :
    (forgetfulAlgInFunctor E hr A).map f =
      f.hom.app (A.functor.obj (op (smallSetsOne r hr))) :=
  rfl

/-- Forgetful evaluation functor `U : Alg A ⥤ Type w` (`Volger_March_2026.tex`, lines 475–476). -/
noncomputable abbrev forgetfulAlgFunctor {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) : Alg A ⥤ Type w :=
  forgetfulAlgInFunctor (Type w) hr A

/-- The restricted hom functor `X^{(-)} = Set(I^op(-), X) : S_rᵒᵖ ⥤ Type w`
(`Volger_March_2026.tex`, lines 479–481). -/
@[implicit_reducible, expose]
noncomputable def restrictedHom (r : Cardinal.{w}) (X : Type w) :
    (SmallSetsSkeleton r)ᵒᵖ ⥤ Type w :=
  (smallSetsIncl r).op ⋙ yoneda.obj X

/-- Definitional characterization of `restrictedHom`. -/
theorem restrictedHom_def (r : Cardinal.{w}) (X : Type w) :
    restrictedHom r X = (smallSetsIncl r).op ⋙ yoneda.obj X :=
  rfl

/-- Object evaluation formula for `restrictedHom`. -/
theorem restrictedHom_obj (r : Cardinal.{w}) (X : Type w) (s : (SmallSetsSkeleton r)ᵒᵖ) :
    (restrictedHom r X).obj s = ((smallSetsIncl r).obj s.unop ⟶ X) :=
  rfl

@[simp]
theorem restrictedHom_map_apply (r : Cardinal.{w}) (X : Type w) {s t : (SmallSetsSkeleton r)ᵒᵖ}
    (f : s ⟶ t) (g : (smallSetsIncl r).obj s.unop ⟶ X) :
    (restrictedHom r X).map f g = (smallSetsIncl r).map f.unop ≫ g :=
  rfl

/-- Explicit bijection `((restrictedHom r X).obj (op s)) ≃ ((smallSetsIncl r).obj s → X)`. -/
@[expose]
noncomputable def restrictedHom_obj_equiv (r : Cardinal.{w}) (X : Type w)
    (s : SmallSetsSkeleton r) :
    ((restrictedHom r X).obj (op s)) ≃ ((smallSetsIncl r).obj s → X) :=
  TypeCat.homEquiv

@[simp]
theorem restrictedHom_obj_equiv_apply (r : Cardinal.{w}) (X : Type w) (s : SmallSetsSkeleton r)
    (g : (smallSetsIncl r).obj s ⟶ X) (a : (smallSetsIncl r).obj s) :
    restrictedHom_obj_equiv r X s g a = g a :=
  rfl

@[simp]
theorem restrictedHom_obj_equiv_symm_apply (r : Cardinal.{w}) (X : Type w)
    (s : SmallSetsSkeleton r) (g : (smallSetsIncl r).obj s → X) :
    (restrictedHom_obj_equiv r X s).symm g = ↾g :=
  rfl

/-- Natural isomorphism `restrictedHom r X ≅ (smallSetsIncl r).op ⋙ coyoneda.obj (op (op X))`. -/
noncomputable def restrictedHomIsoCoyoneda (r : Cardinal.{w}) (X : Type w) :
    restrictedHom r X ≅ (smallSetsIncl r).op ⋙ coyoneda.obj (op (op X)) :=
  Functor.isoWhiskerLeft (smallSetsIncl r).op (Coyoneda.objOpOp X).symm

/-- For regular `r`, `restrictedHom r X` preserves all `< r`-ary products. -/
theorem restrictedHom_preservesCardProducts (r : Cardinal.{w}) (hr : r.IsRegular)
    (X : Type w) : PreservesCardProducts (restrictedHom r X) r := by
  intro I hI
  have := preservesLimitsOfShape_discrete_smallSetsInclOp r hr I hI
  have := yoneda_preservesLimitsOfShape (Discrete I) X
  exact Limits.comp_preservesLimitsOfShape (smallSetsIncl r).op (yoneda.obj X)

/-- `restrictedHom r X` viewed as an algebra over `trivialAlgebraicTheory r hr`. -/
@[implicit_reducible, expose]
noncomputable def restrictedHomAlg (r : Cardinal.{w}) (hr : r.IsRegular) (X : Type w) :
    Alg (trivialAlgebraicTheory r hr) :=
  ⟨restrictedHom r X, restrictedHom_preservesCardProducts r hr X⟩

/-- Functor `Type w ⥤ Alg (S_rᵒᵖ)` sending `X` to `restrictedHomAlg r hr X`. -/
@[implicit_reducible, expose]
noncomputable def restrictedHomAlgFunctor (r : Cardinal.{w}) (hr : r.IsRegular) :
    Type w ⥤ Alg (trivialAlgebraicTheory r hr) where
  obj X := restrictedHomAlg r hr X
  map f := ObjectProperty.homMk (Functor.whiskerLeft (smallSetsIncl r).op (yoneda.map f))
  map_id _ := by apply ObjectProperty.hom_ext; ext s g; rfl
  map_comp _ _ := by apply ObjectProperty.hom_ext; ext s g; rfl

@[simp]
theorem restrictedHomAlg_obj (r : Cardinal.{w}) (hr : r.IsRegular) (X : Type w) :
    (restrictedHomAlg r hr X).obj = restrictedHom r X :=
  rfl

@[simp]
theorem restrictedHomAlgFunctor_obj (r : Cardinal.{w}) (hr : r.IsRegular) (X : Type w) :
    (restrictedHomAlgFunctor r hr).obj X = restrictedHomAlg r hr X :=
  rfl

private noncomputable def skeletonPt (r : Cardinal.{w}) (hr : r.IsRegular)
    (s : SmallSetsSkeleton r) (i : (smallSetsIncl r).obj s) :
    smallSetsOne r hr ⟶ s :=
  (smallSetsIncl r).preimage (↾fun _ ↦ i)

private theorem skeletonPt_natural {r : Cardinal.{w}} (hr : r.IsRegular)
    {s s' : SmallSetsSkeleton r} (f : s' ⟶ s) (i' : (smallSetsIncl r).obj s') :
    skeletonPt r hr s ((smallSetsIncl r).map f i') = skeletonPt r hr s' i' ≫ f := by
  apply (smallSetsIncl r).map_injective
  apply ConcreteCategory.hom_ext
  intro u; simp [skeletonPt]

private theorem skeletonPt_one_eq_id (r : Cardinal.{w}) (hr : r.IsRegular)
    (u : (smallSetsIncl r).obj (smallSetsOne r hr)) :
    skeletonPt r hr (smallSetsOne r hr) u = 𝟙 (smallSetsOne r hr) := by
  apply (smallSetsIncl r).map_injective
  apply ConcreteCategory.hom_ext
  intro v; simp [skeletonPt, Unique.eq_default u, Unique.eq_default v]

private noncomputable def skeletonCofanIsColimit (r : Cardinal.{w}) (hr : r.IsRegular)
    (s : SmallSetsSkeleton r) :
    IsColimit (Cofan.mk s (skeletonPt r hr s)) := by
  apply isColimitOfReflects (smallSetsIncl r)
  refine (isColimitMapCoconeCofanMkEquiv (smallSetsIncl r) _ _).symm ?_
  refine Cofan.IsColimit.mk _ (fun t ↦ ↾fun i ↦ t.inj i default) ?_ ?_
  · intro t i; apply ConcreteCategory.hom_ext
    intro u; simp [skeletonPt, Unique.eq_default u]
  · intro t m hm; apply ConcreteCategory.hom_ext
    intro i; simpa [skeletonPt] using ConcreteCategory.congr_hom (hm i) default

private noncomputable def trivialAlgUnitNatTrans (r : Cardinal.{w}) (hr : r.IsRegular)
    (Y : Alg (trivialAlgebraicTheory r hr)) :
    Y.obj ⟶ restrictedHom r (Y.obj.obj (op (smallSetsOne r hr))) where
  app s := ↾fun y ↦ ↾fun i ↦ Y.obj.map (skeletonPt r hr s.unop i).op y
  naturality s s' f := by
    apply ConcreteCategory.hom_ext; intro y
    apply ConcreteCategory.hom_ext; intro i'
    simp only [types_comp_apply, restrictedHom_map_apply]
    change Y.obj.map (skeletonPt r hr s'.unop i').op (Y.obj.map f y) =
      Y.obj.map (skeletonPt r hr s.unop ((smallSetsIncl r).map f.unop i')).op y
    rw [skeletonPt_natural hr f.unop i', op_comp, Quiver.Hom.op_unop, Y.obj.map_comp,
      types_comp_apply]

private theorem trivialAlgUnitNatTrans_isIso (r : Cardinal.{w}) (hr : r.IsRegular)
    (Y : Alg (trivialAlgebraicTheory r hr)) :
    IsIso (trivialAlgUnitNatTrans r hr Y) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro s
  let I := (smallSetsIncl r).obj s.unop
  have : Limits.PreservesLimitsOfShape (Discrete I) Y.obj :=
    Y.property I (card_smallSetsIncl_obj_lt r s.unop)
  have hl : IsLimit (Cofan.mk s.unop (skeletonPt r hr s.unop)).op :=
    Cofan.IsColimit.op (skeletonCofanIsColimit r hr s.unop)
  have hFan : IsLimit (Fan.mk (Y.obj.obj (op s.unop))
      (fun i : I ↦ Y.obj.map (skeletonPt r hr s.unop i).op) :
      Fan fun _ : I ↦ Y.obj.obj (op (smallSetsOne r hr))) :=
    isLimitFanMkObjOfIsLimit Y.obj _ _ hl
  let tCone := Types.productLimitCone (fun _ : I ↦ Y.obj.obj (op (smallSetsOne r hr)))
  let iso₁ : Y.obj.obj (op s.unop) ≅ (I → Y.obj.obj (op (smallSetsOne r hr))) :=
    hFan.conePointUniqueUpToIso tCone.isLimit
  let iso₂ : (I → Y.obj.obj (op (smallSetsOne r hr))) ≅
      (I ⟶ Y.obj.obj (op (smallSetsOne r hr))) :=
    TypeCat.homEquiv.symm.toIso
  have heq : (trivialAlgUnitNatTrans r hr Y).app s = iso₁.hom ≫ iso₂.hom := by
    apply ConcreteCategory.hom_ext; intro y
    apply ConcreteCategory.hom_ext; intro i
    have hcomp := types_congr_hom
      (IsLimit.conePointUniqueUpToIso_hom_comp hFan tCone.isLimit ⟨i⟩) y
    dsimp [iso₁, iso₂, trivialAlgUnitNatTrans]
    exact hcomp.symm
  rw [heq]; infer_instance

private noncomputable def trivialAlgUnitApp (r : Cardinal.{w}) (hr : r.IsRegular)
    (Y : Alg (trivialAlgebraicTheory r hr)) :
    Y ≅ restrictedHomAlg r hr (Y.obj.obj (op (smallSetsOne r hr))) :=
  have := trivialAlgUnitNatTrans_isIso r hr Y
  ObjectProperty.isoMk _ (asIso (trivialAlgUnitNatTrans r hr Y))

/-- **Equivalence for the trivial algebraic theory** (`Volger_March_2026.tex`, lines 479–488):
for any regular cardinal `r`, the forgetful functor `Alg (S_rᵒᵖ) ⥤ Type w` is an equivalence
of categories with inverse `X ↦ X^{(-)}`. -/
noncomputable def trivialTheoryAlgEquiv (r : Cardinal.{w}) (hr : r.IsRegular) :
    Alg (trivialAlgebraicTheory r hr) ≌ Type w where
  functor := forgetfulAlgFunctor hr (trivialAlgebraicTheory r hr)
  inverse := restrictedHomAlgFunctor r hr
  unitIso := NatIso.ofComponents (trivialAlgUnitApp r hr) fun {Y₁ Y₂} α ↦ by
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext s
    apply ConcreteCategory.hom_ext; intro y
    apply ConcreteCategory.hom_ext; intro i
    dsimp [trivialAlgUnitApp, trivialAlgUnitNatTrans, restrictedHomAlgFunctor]
    exact (α.hom.naturality_apply (skeletonPt r hr s.unop i).op y).symm
  counitIso := NatIso.ofComponents
    (fun X ↦
      { hom := ↾fun (g : (smallSetsIncl r).obj (smallSetsOne r hr) ⟶ X) ↦ g default
        inv := ↾fun x ↦ (↾fun _ ↦ x : (smallSetsIncl r).obj (smallSetsOne r hr) ⟶ X)
        hom_inv_id := by
          apply ConcreteCategory.hom_ext
          intro (g : (smallSetsIncl r).obj (smallSetsOne r hr) ⟶ X)
          apply ConcreteCategory.hom_ext
          intro (u : (smallSetsIncl r).obj (smallSetsOne r hr))
          simp [Unique.eq_default u]
        inv_hom_id := rfl })
    fun f ↦ by
      apply ConcreteCategory.hom_ext
      intro (g : (smallSetsIncl r).obj (smallSetsOne r hr) ⟶ _); rfl
  functor_unitIso_comp Y := by
    apply ConcreteCategory.hom_ext; intro y
    change Y.obj.map (skeletonPt r hr (smallSetsOne r hr) default).op y = y
    rw [skeletonPt_one_eq_id, op_id, Y.obj.map_id, types_id_apply]

@[simp]
theorem trivialTheoryAlgEquiv_functor (r : Cardinal.{w}) (hr : r.IsRegular) :
    (trivialTheoryAlgEquiv r hr).functor =
      forgetfulAlgFunctor hr (trivialAlgebraicTheory r hr) := by exact rfl

@[simp]
theorem trivialTheoryAlgEquiv_inverse (r : Cardinal.{w}) (hr : r.IsRegular) :
    (trivialTheoryAlgEquiv r hr).inverse = restrictedHomAlgFunctor r hr := by exact rfl

/-- Non-vacuity check: `trivialAlgebraicTheory r hr` inhabits `AlgebraicTheory r`. -/
theorem exists_algebraicTheory (r : Cardinal.{w}) (hr : r.IsRegular) :
    Nonempty (AlgebraicTheory r) := ⟨trivialAlgebraicTheory r hr⟩

/-- Non-vacuity check: `restrictedHomAlg r hr X` inhabits `Alg (trivialAlgebraicTheory r hr)`
for any type `X : Type w`. -/
theorem exists_alg_trivialTheory (r : Cardinal.{w}) (hr : r.IsRegular) (X : Type w) :
    Nonempty (Alg (trivialAlgebraicTheory r hr)) := ⟨restrictedHomAlg r hr X⟩

end AlgebraicTheories

end Papers.arxiv_2412_20286
