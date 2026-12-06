module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaplin, Heather A. Harrington,
   Ulrike Tillmann, "A notion of homotopy for directed graphs and their flag complexes",
   arXiv:2411.04572 (v1), https://arxiv.org/abs/2411.04572v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Papers.arxiv_2411_04572.PathComplexes

/-!
# Categories of Path Complexes and Ordered Simplicial Complexes

Formalization of the seven bundled categories of path complexes, regular path complexes, and
ordered simplicial complexes (`WkPathC`, `StPathC`, `WkRPC`, `StRPC`, `WkOSC`, `TcOSC`, `StOSC`),
their wide and full subcategory inclusion functors, `k`-skeleton endofunctors, and regularisation
functors under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_04572.WkPathC`, `Papers.arxiv_2411_04572.StPathC`,
  `Papers.arxiv_2411_04572.WkRPC`, `Papers.arxiv_2411_04572.StRPC`,
  `Papers.arxiv_2411_04572.WkOSC`, `Papers.arxiv_2411_04572.TcOSC`,
  `Papers.arxiv_2411_04572.StOSC`: bundled large categories of combinatorial path and ordered
  simplicial complexes.
- `Papers.arxiv_2411_04572.stPathCToWkPathC`, `Papers.arxiv_2411_04572.wkRPCToWkPathC`,
  `Papers.arxiv_2411_04572.stRPCToStPathC`, `Papers.arxiv_2411_04572.stRPCToWkRPC`,
  `Papers.arxiv_2411_04572.stOSCToTcOSC`, `Papers.arxiv_2411_04572.tcOSCToWkOSC`,
  `Papers.arxiv_2411_04572.stOSCToStRPC`, `Papers.arxiv_2411_04572.tcOSCToWkRPC`: wide and
  full-and-faithful subcategory inclusion functors.
- `Papers.arxiv_2411_04572.wkPathCSkeleton`, `Papers.arxiv_2411_04572.stPathCSkeleton`,
  `Papers.arxiv_2411_04572.wkRPCSkeleton`, `Papers.arxiv_2411_04572.stRPCSkeleton`,
  `Papers.arxiv_2411_04572.wkOSCSkeleton`, `Papers.arxiv_2411_04572.tcOSCSkeleton`,
  `Papers.arxiv_2411_04572.stOSCSkeleton`: `k`-skeleton endofunctors on all seven categories.
- `Papers.arxiv_2411_04572.wkRegularizeFunctor`,
  `Papers.arxiv_2411_04572.stRegularizeFunctor`,
  `Papers.arxiv_2411_04572.not_exists_stPathC_to_stRPC_regularize_functor`: categorical
  regularisation functors into `WkRPC` and non-existence of a regularisation functor
  `StPathC ⥤ StRPC`.

## Source correspondence

- `arXiv:2411.04572v1`, Section 2.1 (`sec:path_comp`), including `def:rpc`, `def:osc`, and
  `lem:osc_weak_path_iff_tc`.

## Formalization Notes

- In `arXiv:2411.04572v1`, Section 2.1 (regularisation definition, line 302), regularisation is
  stated to form both a functor `WkPathC → WkRPC` and a functor `StPathC → StRPC`. While
  `wkRegularizeFunctor : WkPathC ⥤ WkRPC` holds unconditionally, no functor `StPathC ⥤ StRPC` can
  act as regularisation on objects (`not_exists_stPathC_to_stRPC_regularize_functor`), because a
  strong path morphism into a complex with irregular paths need not preserve regularity. Composing
  with `stPathCToWkPathC` yields `stRegularizeFunctor : StPathC ⥤ WkRPC`.
-/

public section

namespace Papers.arxiv_2411_04572

open CategoryTheory

universe u

/-! ### Bundled categories -/

/-- Bundled object of `WkPathC`: a path complex with weak path morphisms. -/
structure WkPathC : Type (u + 1) where
  /-- Base vertex type. -/
  V : Type u
  /-- Underlying path complex on `V`. -/
  complex : PathComplex V

namespace WkPathC

/-- Morphisms in `WkPathC` are weak path morphisms. -/
@[ext]
structure Hom (X Y : WkPathC.{u}) : Type u where
  /-- Underlying vertex map. -/
  toFun : X.V → Y.V
  /-- Weak path morphism property. -/
  isWeakPathMorphism : IsWeakPathMorphism X.complex Y.complex toFun

/-- Coercion of a `WkPathC` morphism to its vertex map. -/
instance instCoeFunHom {X Y : WkPathC.{u}} : CoeFun (Hom X Y) (fun _ ↦ X.V → Y.V) :=
  ⟨Hom.toFun⟩

/-- Large category of path complexes with weak path morphisms. -/
instance instLargeCategory : LargeCategory WkPathC.{u} where
  Hom := Hom
  id X := ⟨id, isWeakPathMorphism_id X.complex⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isWeakPathMorphism.comp f.isWeakPathMorphism⟩

@[simp, grind =]
lemma id_toFun (X : WkPathC.{u}) : Hom.toFun (𝟙 X) = id := rfl

@[simp, grind =]
lemma comp_toFun {X Y Z : WkPathC.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.toFun (f ≫ g) = g.toFun ∘ f.toFun := rfl

end WkPathC

/-- Bundled object of `StPathC`: a path complex with strong path morphisms. -/
structure StPathC : Type (u + 1) where
  /-- Base vertex type. -/
  V : Type u
  /-- Underlying path complex on `V`. -/
  complex : PathComplex V

namespace StPathC

/-- Morphisms in `StPathC` are strong path morphisms. -/
@[ext]
structure Hom (X Y : StPathC.{u}) : Type u where
  /-- Underlying vertex map. -/
  toFun : X.V → Y.V
  /-- Strong path morphism property. -/
  isStrongPathMorphism : IsStrongPathMorphism X.complex Y.complex toFun

/-- Coercion of a `StPathC` morphism to its vertex map. -/
instance instCoeFunHom {X Y : StPathC.{u}} : CoeFun (Hom X Y) (fun _ ↦ X.V → Y.V) :=
  ⟨Hom.toFun⟩

/-- Large category of path complexes with strong path morphisms. -/
instance instLargeCategory : LargeCategory StPathC.{u} where
  Hom := Hom
  id X := ⟨id, isStrongPathMorphism_id X.complex⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isStrongPathMorphism.comp f.isStrongPathMorphism⟩

@[simp, grind =]
lemma id_toFun (X : StPathC.{u}) : Hom.toFun (𝟙 X) = id := rfl

@[simp, grind =]
lemma comp_toFun {X Y Z : StPathC.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.toFun (f ≫ g) = g.toFun ∘ f.toFun := rfl

end StPathC

/-- Bundled object of `WkRPC`: a regular path complex with weak path morphisms. -/
structure WkRPC : Type (u + 1) where
  /-- Base vertex type. -/
  V : Type u
  /-- Underlying path complex on `V`. -/
  complex : PathComplex V
  /-- Regularity of all constituent paths. -/
  isRegular : complex.IsRegular

namespace WkRPC

/-- Morphisms in `WkRPC` are weak path morphisms. -/
@[ext]
structure Hom (X Y : WkRPC.{u}) : Type u where
  /-- Underlying vertex map. -/
  toFun : X.V → Y.V
  /-- Weak path morphism property. -/
  isWeakPathMorphism : IsWeakPathMorphism X.complex Y.complex toFun

/-- Coercion of a `WkRPC` morphism to its vertex map. -/
instance instCoeFunHom {X Y : WkRPC.{u}} : CoeFun (Hom X Y) (fun _ ↦ X.V → Y.V) :=
  ⟨Hom.toFun⟩

/-- Large category of regular path complexes with weak path morphisms. -/
instance instLargeCategory : LargeCategory WkRPC.{u} where
  Hom := Hom
  id X := ⟨id, isWeakPathMorphism_id X.complex⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isWeakPathMorphism.comp f.isWeakPathMorphism⟩

@[simp, grind =]
lemma id_toFun (X : WkRPC.{u}) : Hom.toFun (𝟙 X) = id := rfl

@[simp, grind =]
lemma comp_toFun {X Y Z : WkRPC.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.toFun (f ≫ g) = g.toFun ∘ f.toFun := rfl

end WkRPC

/-- Bundled object of `StRPC`: a regular path complex with strong path morphisms. -/
structure StRPC : Type (u + 1) where
  /-- Base vertex type. -/
  V : Type u
  /-- Underlying path complex on `V`. -/
  complex : PathComplex V
  /-- Regularity of all constituent paths. -/
  isRegular : complex.IsRegular

namespace StRPC

/-- Morphisms in `StRPC` are strong path morphisms. -/
@[ext]
structure Hom (X Y : StRPC.{u}) : Type u where
  /-- Underlying vertex map. -/
  toFun : X.V → Y.V
  /-- Strong path morphism property. -/
  isStrongPathMorphism : IsStrongPathMorphism X.complex Y.complex toFun

/-- Coercion of a `StRPC` morphism to its vertex map. -/
instance instCoeFunHom {X Y : StRPC.{u}} : CoeFun (Hom X Y) (fun _ ↦ X.V → Y.V) :=
  ⟨Hom.toFun⟩

/-- Large category of regular path complexes with strong path morphisms. -/
instance instLargeCategory : LargeCategory StRPC.{u} where
  Hom := Hom
  id X := ⟨id, isStrongPathMorphism_id X.complex⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isStrongPathMorphism.comp f.isStrongPathMorphism⟩

@[simp, grind =]
lemma id_toFun (X : StRPC.{u}) : Hom.toFun (𝟙 X) = id := rfl

@[simp, grind =]
lemma comp_toFun {X Y Z : StRPC.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.toFun (f ≫ g) = g.toFun ∘ f.toFun := rfl

end StRPC

/-- Bundled object of `WkOSC`: an ordered simplicial complex with weak simplicial morphisms. -/
structure WkOSC : Type (u + 1) where
  /-- Base vertex type. -/
  V : Type u
  /-- Underlying ordered simplicial complex on `V`. -/
  complex : OrderedSimplicialComplex V

namespace WkOSC

/-- Morphisms in `WkOSC` are weak simplicial morphisms. -/
@[ext]
structure Hom (X Y : WkOSC.{u}) : Type u where
  /-- Underlying vertex map. -/
  toFun : X.V → Y.V
  /-- Weak simplicial morphism property. -/
  isWeakSimplicialMorphism : IsWeakSimplicialMorphism X.complex Y.complex toFun

/-- Coercion of a `WkOSC` morphism to its vertex map. -/
instance instCoeFunHom {X Y : WkOSC.{u}} : CoeFun (Hom X Y) (fun _ ↦ X.V → Y.V) :=
  ⟨Hom.toFun⟩

/-- Large category of ordered simplicial complexes with weak simplicial morphisms. -/
instance instLargeCategory : LargeCategory WkOSC.{u} where
  Hom := Hom
  id X := ⟨id, isWeakSimplicialMorphism_id X.complex⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isWeakSimplicialMorphism.comp f.isWeakSimplicialMorphism⟩

@[simp, grind =]
lemma id_toFun (X : WkOSC.{u}) : Hom.toFun (𝟙 X) = id := rfl

@[simp, grind =]
lemma comp_toFun {X Y Z : WkOSC.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.toFun (f ≫ g) = g.toFun ∘ f.toFun := rfl

end WkOSC

/-- Bundled object of `TcOSC`: an ordered simplicial complex with triangle-collapsing
morphisms. -/
structure TcOSC : Type (u + 1) where
  /-- Base vertex type. -/
  V : Type u
  /-- Underlying ordered simplicial complex on `V`. -/
  complex : OrderedSimplicialComplex V

namespace TcOSC

/-- Morphisms in `TcOSC` are triangle-collapsing simplicial morphisms. -/
@[ext]
structure Hom (X Y : TcOSC.{u}) : Type u where
  /-- Underlying vertex map. -/
  toFun : X.V → Y.V
  /-- Triangle-collapsing simplicial morphism property. -/
  isTriangleCollapsingSimplicialMorphism :
    IsTriangleCollapsingSimplicialMorphism X.complex Y.complex toFun

/-- Coercion of a `TcOSC` morphism to its vertex map. -/
instance instCoeFunHom {X Y : TcOSC.{u}} : CoeFun (Hom X Y) (fun _ ↦ X.V → Y.V) :=
  ⟨Hom.toFun⟩

/-- Large category of ordered simplicial complexes with triangle-collapsing morphisms. -/
instance instLargeCategory : LargeCategory TcOSC.{u} where
  Hom := Hom
  id X := ⟨id, isTriangleCollapsingSimplicialMorphism_id X.complex⟩
  comp f g :=
    ⟨g.toFun ∘ f.toFun,
      g.isTriangleCollapsingSimplicialMorphism.comp f.isTriangleCollapsingSimplicialMorphism⟩

@[simp, grind =]
lemma id_toFun (X : TcOSC.{u}) : Hom.toFun (𝟙 X) = id := rfl

@[simp, grind =]
lemma comp_toFun {X Y Z : TcOSC.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.toFun (f ≫ g) = g.toFun ∘ f.toFun := rfl

end TcOSC

/-- Bundled object of `StOSC`: an ordered simplicial complex with strong simplicial morphisms. -/
structure StOSC : Type (u + 1) where
  /-- Base vertex type. -/
  V : Type u
  /-- Underlying ordered simplicial complex on `V`. -/
  complex : OrderedSimplicialComplex V

namespace StOSC

/-- Morphisms in `StOSC` are strong simplicial morphisms. -/
@[ext]
structure Hom (X Y : StOSC.{u}) : Type u where
  /-- Underlying vertex map. -/
  toFun : X.V → Y.V
  /-- Strong simplicial morphism property. -/
  isStrongSimplicialMorphism : IsStrongSimplicialMorphism X.complex Y.complex toFun

/-- Coercion of a `StOSC` morphism to its vertex map. -/
instance instCoeFunHom {X Y : StOSC.{u}} : CoeFun (Hom X Y) (fun _ ↦ X.V → Y.V) :=
  ⟨Hom.toFun⟩

/-- Large category of ordered simplicial complexes with strong simplicial morphisms. -/
instance instLargeCategory : LargeCategory StOSC.{u} where
  Hom := Hom
  id X := ⟨id, isStrongSimplicialMorphism_id X.complex⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isStrongSimplicialMorphism.comp f.isStrongSimplicialMorphism⟩

@[simp, grind =]
lemma id_toFun (X : StOSC.{u}) : Hom.toFun (𝟙 X) = id := rfl

@[simp, grind =]
lemma comp_toFun {X Y Z : StOSC.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.toFun (f ≫ g) = g.toFun ∘ f.toFun := rfl

end StOSC

/-! ### Inclusion functors -/

/-- Wide subcategory inclusion `StPathC ⥤ WkPathC`. -/
@[expose] def stPathCToWkPathC : StPathC.{u} ⥤ WkPathC.{u} where
  obj X := ⟨X.V, X.complex⟩
  map f := ⟨f.toFun, f.isStrongPathMorphism.isWeakPathMorphism⟩

/-- Faithfulness of `stPathCToWkPathC`. -/
instance instFaithfulStPathCToWkPathC : stPathCToWkPathC.{u}.Faithful where
  map_injective h := StPathC.Hom.ext (congrArg WkPathC.Hom.toFun h)

/-- Full subcategory inclusion `WkRPC ⥤ WkPathC`. -/
@[expose] def wkRPCToWkPathC : WkRPC.{u} ⥤ WkPathC.{u} where
  obj X := ⟨X.V, X.complex⟩
  map f := ⟨f.toFun, f.isWeakPathMorphism⟩

/-- Faithfulness of `wkRPCToWkPathC`. -/
instance instFaithfulWkRPCToWkPathC : wkRPCToWkPathC.{u}.Faithful where
  map_injective h := WkRPC.Hom.ext (congrArg WkPathC.Hom.toFun h)

/-- Fullness of `wkRPCToWkPathC`. -/
instance instFullWkRPCToWkPathC : wkRPCToWkPathC.{u}.Full where
  map_surjective f := ⟨⟨f.toFun, f.isWeakPathMorphism⟩, rfl⟩

/-- Full subcategory inclusion `StRPC ⥤ StPathC`. -/
@[expose] def stRPCToStPathC : StRPC.{u} ⥤ StPathC.{u} where
  obj X := ⟨X.V, X.complex⟩
  map f := ⟨f.toFun, f.isStrongPathMorphism⟩

/-- Faithfulness of `stRPCToStPathC`. -/
instance instFaithfulStRPCToStPathC : stRPCToStPathC.{u}.Faithful where
  map_injective h := StRPC.Hom.ext (congrArg StPathC.Hom.toFun h)

/-- Fullness of `stRPCToStPathC`. -/
instance instFullStRPCToStPathC : stRPCToStPathC.{u}.Full where
  map_surjective f := ⟨⟨f.toFun, f.isStrongPathMorphism⟩, rfl⟩

/-- Wide subcategory inclusion `StRPC ⥤ WkRPC`. -/
@[expose] def stRPCToWkRPC : StRPC.{u} ⥤ WkRPC.{u} where
  obj X := ⟨X.V, X.complex, X.isRegular⟩
  map f := ⟨f.toFun, f.isStrongPathMorphism.isWeakPathMorphism⟩

/-- Faithfulness of `stRPCToWkRPC`. -/
instance instFaithfulStRPCToWkRPC : stRPCToWkRPC.{u}.Faithful where
  map_injective h := StRPC.Hom.ext (congrArg WkRPC.Hom.toFun h)

/-- Wide subcategory inclusion `StOSC ⥤ TcOSC`. -/
@[expose] def stOSCToTcOSC : StOSC.{u} ⥤ TcOSC.{u} where
  obj X := ⟨X.V, X.complex⟩
  map f := ⟨f.toFun, f.isStrongSimplicialMorphism.isTriangleCollapsingSimplicialMorphism⟩

/-- Faithfulness of `stOSCToTcOSC`. -/
instance instFaithfulStOSCToTcOSC : stOSCToTcOSC.{u}.Faithful where
  map_injective h := StOSC.Hom.ext (congrArg TcOSC.Hom.toFun h)

/-- Wide subcategory inclusion `TcOSC ⥤ WkOSC`. -/
@[expose] def tcOSCToWkOSC : TcOSC.{u} ⥤ WkOSC.{u} where
  obj X := ⟨X.V, X.complex⟩
  map f := ⟨f.toFun, f.isTriangleCollapsingSimplicialMorphism.isWeakSimplicialMorphism⟩

/-- Faithfulness of `tcOSCToWkOSC`. -/
instance instFaithfulTcOSCToWkOSC : tcOSCToWkOSC.{u}.Faithful where
  map_injective h := TcOSC.Hom.ext (congrArg WkOSC.Hom.toFun h)

/-- Full and faithful subcategory inclusion `StOSC ⥤ StRPC`. -/
@[expose] def stOSCToStRPC : StOSC.{u} ⥤ StRPC.{u} where
  obj X := ⟨X.V, X.complex.toPathComplex, X.complex.isRegular_toPathComplex⟩
  map f := ⟨f.toFun, isStrongSimplicialMorphism_iff_isStrongPathMorphism.mp
    f.isStrongSimplicialMorphism⟩

/-- Faithfulness of `stOSCToStRPC`. -/
instance instFaithfulStOSCToStRPC : stOSCToStRPC.{u}.Faithful where
  map_injective h := StOSC.Hom.ext (congrArg StRPC.Hom.toFun h)

/-- Fullness of `stOSCToStRPC`. -/
instance instFullStOSCToStRPC : stOSCToStRPC.{u}.Full where
  map_surjective f :=
    ⟨⟨f.toFun, isStrongSimplicialMorphism_iff_isStrongPathMorphism.mpr f.isStrongPathMorphism⟩,
      rfl⟩

/-- Full and faithful subcategory inclusion `TcOSC ⥤ WkRPC`. -/
@[expose] def tcOSCToWkRPC : TcOSC.{u} ⥤ WkRPC.{u} where
  obj X := ⟨X.V, X.complex.toPathComplex, X.complex.isRegular_toPathComplex⟩
  map f := ⟨f.toFun,
    isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mpr
      f.isTriangleCollapsingSimplicialMorphism⟩

/-- Faithfulness of `tcOSCToWkRPC`. -/
instance instFaithfulTcOSCToWkRPC : tcOSCToWkRPC.{u}.Faithful where
  map_injective h := TcOSC.Hom.ext (congrArg WkRPC.Hom.toFun h)

/-- Fullness of `tcOSCToWkRPC`. -/
instance instFullTcOSCToWkRPC : tcOSCToWkRPC.{u}.Full where
  map_surjective f :=
    ⟨⟨f.toFun,
      isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mp
        f.isWeakPathMorphism⟩, rfl⟩

/-! ### `k`-skeleton and regularisation functors -/

/-- The `k`-skeleton endofunctor on `WkPathC`. -/
@[expose] def wkPathCSkeleton (k : ℕ) : WkPathC.{u} ⥤ WkPathC.{u} where
  obj X := ⟨X.V, X.complex.skeleton k⟩
  map f := ⟨f.toFun, f.isWeakPathMorphism.skeleton k⟩

/-- The `k`-skeleton endofunctor on `StPathC`. -/
@[expose] def stPathCSkeleton (k : ℕ) : StPathC.{u} ⥤ StPathC.{u} where
  obj X := ⟨X.V, X.complex.skeleton k⟩
  map f := ⟨f.toFun, f.isStrongPathMorphism.skeleton k⟩

/-- The `k`-skeleton endofunctor on `WkRPC`. -/
@[expose] def wkRPCSkeleton (k : ℕ) : WkRPC.{u} ⥤ WkRPC.{u} where
  obj X := ⟨X.V, X.complex.skeleton k, X.isRegular.skeleton k⟩
  map f := ⟨f.toFun, f.isWeakPathMorphism.skeleton k⟩

/-- The `k`-skeleton endofunctor on `StRPC`. -/
@[expose] def stRPCSkeleton (k : ℕ) : StRPC.{u} ⥤ StRPC.{u} where
  obj X := ⟨X.V, X.complex.skeleton k, X.isRegular.skeleton k⟩
  map f := ⟨f.toFun, f.isStrongPathMorphism.skeleton k⟩

/-- The `k`-skeleton endofunctor on `WkOSC`. -/
@[expose] def wkOSCSkeleton (k : ℕ) : WkOSC.{u} ⥤ WkOSC.{u} where
  obj X := ⟨X.V, X.complex.skeleton k⟩
  map f := ⟨f.toFun, f.isWeakSimplicialMorphism.skeleton k⟩

/-- The `k`-skeleton endofunctor on `TcOSC`. -/
@[expose] def tcOSCSkeleton (k : ℕ) : TcOSC.{u} ⥤ TcOSC.{u} where
  obj X := ⟨X.V, X.complex.skeleton k⟩
  map f := ⟨f.toFun, f.isTriangleCollapsingSimplicialMorphism.skeleton k⟩

/-- The `k`-skeleton endofunctor on `StOSC`. -/
@[expose] def stOSCSkeleton (k : ℕ) : StOSC.{u} ⥤ StOSC.{u} where
  obj X := ⟨X.V, X.complex.skeleton k⟩
  map f := ⟨f.toFun, f.isStrongSimplicialMorphism.skeleton k⟩

/-- Regularisation functor `reg : WkPathC ⥤ WkRPC`. -/
@[expose] def wkRegularizeFunctor : WkPathC.{u} ⥤ WkRPC.{u} where
  obj X := ⟨X.V, X.complex.regularize, X.complex.isRegular_regularize⟩
  map f := ⟨f.toFun, f.isWeakPathMorphism.regularize⟩

/-- Regularisation functor `StPathC ⥤ WkRPC` obtained via `StPathC ⥤ WkPathC ⥤ WkRPC`. -/
@[expose] def stRegularizeFunctor : StPathC.{u} ⥤ WkRPC.{u} :=
  stPathCToWkPathC ⋙ wkRegularizeFunctor

/-- No functor `F : StPathC.{u} ⥤ StRPC.{u}` can act on objects as regularisation
`X ↦ ⟨X.V, X.complex.regularize, _⟩`. -/
theorem not_exists_stPathC_to_stRPC_regularize_functor :
    ¬ ∃ F : StPathC.{u} ⥤ StRPC.{u},
      ∀ X : StPathC.{u},
        F.obj X = ⟨X.V, X.complex.regularize, X.complex.isRegular_regularize⟩ := by
  rintro ⟨F, hF⟩
  let X : StPathC.{u} :=
    { V := ULift.{u} Bool
      complex :=
        { paths := fun k ↦ match k with
            | 0 => Set.univ
            | 1 => {ElementaryPath.pair ⟨false⟩ ⟨true⟩}
            | _ + 2 => ∅
          singleton_mem := fun _ ↦ Set.mem_univ _
          dropFirst_mem := fun {k} _ hp ↦
            match k with | 0 => Set.mem_univ _ | _ + 1 => False.elim hp
          dropLast_mem := fun {k} _ hp ↦
            match k with | 0 => Set.mem_univ _ | _ + 1 => False.elim hp } }
  let Y : StPathC.{u} :=
    { V := ULift.{u} PUnit
      complex :=
        { paths := fun _ ↦ Set.univ
          singleton_mem := fun _ ↦ Set.mem_univ _
          dropFirst_mem := fun _ ↦ Set.mem_univ _
          dropLast_mem := fun _ ↦ Set.mem_univ _ } }
  let f : X ⟶ Y := ⟨fun _ ↦ ⟨PUnit.unit⟩, fun _ _ _ ↦ Set.mem_univ _⟩
  let Xr : StRPC.{u} := ⟨X.V, X.complex.regularize, X.complex.isRegular_regularize⟩
  let Yr : StRPC.{u} := ⟨Y.V, Y.complex.regularize, Y.complex.isRegular_regularize⟩
  have g : Xr ⟶ Yr := Eq.mp (by rw [hF X, hF Y]) (F.map f)
  have hp : ElementaryPath.pair (ULift.up false) (ULift.up true) ∈ Xr.complex.paths 1 :=
    ⟨rfl, ElementaryPath.isRegular_pair_iff.mpr fun h ↦ Bool.noConfusion (ULift.up.inj h)⟩
  have hreg := (g.isStrongPathMorphism 1 _ hp).2
  rw [ElementaryPath.map_pair, ElementaryPath.isRegular_pair_iff] at hreg
  exact hreg (by cases g.toFun ⟨false⟩; cases g.toFun ⟨true⟩; rfl)

end Papers.arxiv_2411_04572
