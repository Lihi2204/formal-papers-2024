module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Paré, "Taut functors and the
   difference operator", arXiv:2407.21129, https://arxiv.org/abs/2407.21129, DOI:
   https://doi.org/10.70930/tac/6c9naj3e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monad.Cartesian
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Whiskering

import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Taut Functors, Taut Natural Transformations, and Limits of Taut Functors

Formalization of Sections 1.1 and 1.2 of Robert Paré,
*Taut functors and the difference operator* (`arXiv:2407.21129`,
`Section1.tex`).

## Main declarations
- **Definitions & `Type` characterizations**: `IsTaut`, `isTaut_def`,
  `isTaut_iff`, `isTaut_iff_mono_left`, `isTaut_iff_mono_or`,
  `IsTautNatTrans`, `isTautNatTrans_def`, `isTautNatTrans_iff`, `IsTautNatTrans.isPullback`,
  `IsTautNatTrans.of_isCartesianNatTrans`, `IsTautNatTrans.of_isIso`, `isTautNatTrans_id`,
  `isTaut_types_iff`, `isTautNatTrans_types_iff`,
  `isTautNatTrans_types_iff_of_preservesMonomorphisms`.
- **Functorial properties & subcategories**: `IsTaut.preservesMonomorphisms`,
  `IsTaut.comp`, `IsTautNatTrans.whiskerRight`, `IsTautNatTrans.whiskerLeft`,
  `IsTautNatTrans.comp`, `IsTautNatTrans.hcomp`, `IsTaut.of_natTrans`,
  `TautFunctorCat`, `TautFunctorCat.forget`, `TautFunctorFull`, `TautEndo`,
  `TautFunctorCat.isIso_iff`, `nonemptySubsetFunctor`,
  `exists_not_isTaut_whiskerRight_of_isTaut`.
- **Limits, pullbacks, cones, and connected limits**: `isTaut_of_isLimit_evaluation`,
  `isTaut_limMap_of_isLimit_evaluation`, `isTaut_limit`, `isTaut_limMap`,
  `IsTautNatTrans.pullback_fst`, `IsTautNatTrans.pullback_snd`, `not_isTaut_prod_fst`,
  `not_isTaut_toTerminal`, `isTaut_diag_const_limit`, `isTaut_limit_lift_of_cone`,
  `not_isCartesianNatTrans_diag`, `isTaut_limit_π_of_isConnected`,
  `instCreatesLimitsOfShapeTautFunctorCatForget`, `instHasLimitsOfShapeTautFunctorCat`,
  `preservesLimitsOfShape_tautFunctorCat_forget`.

## Source correspondence (`Section1.tex`, lines 1–460)
- `\label{Def-Taut}` ↔ `IsTaut`, `IsTautNatTrans`, `isTaut_types_iff`,
  `isTautNatTrans_types_iff`, `isTautNatTrans_types_iff_of_preservesMonomorphisms`.
- `\label{Prop-Taut}` ↔ `IsTaut.preservesMonomorphisms`, `IsTaut.comp`,
  `IsTautNatTrans.whiskerRight`, `IsTautNatTrans.whiskerLeft`, `IsTautNatTrans.comp`,
  `IsTautNatTrans.hcomp`, `IsTaut.of_natTrans`.
- `\label{Cor-Taut}` ↔ `TautFunctorCat`, `TautFunctorCat.forget`, `TautFunctorFull`, `TautEndo`,
  `TautFunctorCat.isIso_iff`.
- `\label{Prop-LimTaut}` & `\label{Rem-LimTaut}` ↔ `isTaut_of_isLimit_evaluation`,
  `isTaut_limMap_of_isLimit_evaluation`, `isTaut_limit`, `isTaut_limMap`.
- `\label{Cor-TautPB}` & lines 232–253 ↔ `IsTautNatTrans.pullback_fst`,
  `IsTautNatTrans.pullback_snd`, `not_isTaut_prod_fst`, `not_isTaut_toTerminal`.
- `\label{Prop-TautCone}` & line 349 ↔ `isTaut_diag_const_limit`, `isTaut_limit_lift_of_cone`,
  `not_isCartesianNatTrans_diag`.
- `\label{Prop-ConnLim}` ↔ `isTaut_limit_π_of_isConnected`,
  `instCreatesLimitsOfShapeTautFunctorCatForget`, `instHasLimitsOfShapeTautFunctorCat`,
  `preservesLimitsOfShape_tautFunctorCat_forget`.

## Formalization Notes
- **Statement discrepancy in `\label{Prop-Taut}`(3) (`arXiv:2407.21129`, `Section1.tex`,
  line 37)**: Item (3) states that if $t \colon F \to G$ is a taut natural transformation and $H$ is
  a taut functor, then $H t \colon H F \to H G$ is taut, without requiring $G$ to preserve
  monomorphisms (or $t$ to have monic components). Because a taut functor only preserves pullback
  squares with a monic leg, `Functor.whiskerRight t H` can fail when `G` does not preserve
  monomorphisms (`exists_not_isTaut_whiskerRight_of_isTaut` on `Bool` and
  `nonemptySubsetFunctor : Type 0 ⥤ Type 0`). The sharp repaired statement
  `IsTautNatTrans.whiskerRight` includes `[G.PreservesMonomorphisms]` (or
  `[∀ X, Mono (t.app X)]` in `whiskerRight_of_mono_app`), satisfied automatically when `IsTaut G`.
- **Note on `\label{Prop-TautCone}` (`Section1.tex`, lines 280–294)**: `isTaut_limit_lift_of_cone`
  requires only `F.PreservesMonomorphisms` (from `[IsTaut F]`) and
  `(∀ i, IsTautNatTrans (c.π.app i))`,
  without requiring each `Φ.obj i` to be taut.
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits

section TautDefs

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A functor `F : C ⥤ D` is taut if it preserves pullback squares with a monic leg. -/
class IsTaut (F : C ⥤ D) : Prop where
  /-- A taut functor maps any pullback square with a monic right leg to a pullback square. -/
  map_isPullback :
    ∀ {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [Mono g],
      IsPullback fst snd f g → IsPullback (F.map fst) (F.map snd) (F.map f) (F.map g)

/-- Characterization of `IsTaut`. -/
@[simp, grind =] theorem isTaut_iff (F : C ⥤ D) :
    IsTaut F ↔ ∀ {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [Mono g],
      IsPullback fst snd f g → IsPullback (F.map fst) (F.map snd) (F.map f) (F.map g) :=
  ⟨fun h ↦ h.map_isPullback, fun h ↦ ⟨h⟩⟩

/-- Definitional unfolding of `IsTaut`. -/
theorem isTaut_def (F : C ⥤ D) :
    IsTaut F = (∀ {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [Mono g],
      IsPullback fst snd f g → IsPullback (F.map fst) (F.map snd) (F.map f) (F.map g)) :=
  propext (isTaut_iff F)

/-- A taut functor preserves pullback squares whose left cospan leg `f` is a monomorphism. -/
lemma IsTaut.map_isPullback_of_mono_left {F : C ⥤ D} [IsTaut F]
    {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [Mono f]
    (h : IsPullback fst snd f g) : IsPullback (F.map fst) (F.map snd) (F.map f) (F.map g) :=
  (IsTaut.map_isPullback h.flip).flip

/-- Equivalent characterization of `IsTaut` requiring the left cospan leg to be monic. -/
theorem isTaut_iff_mono_left (F : C ⥤ D) :
    IsTaut F ↔ ∀ {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [Mono f],
      IsPullback fst snd f g → IsPullback (F.map fst) (F.map snd) (F.map f) (F.map g) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ h ↦ IsTaut.map_isPullback_of_mono_left h,
    fun h ↦ ⟨fun hpb ↦ (h hpb.flip).flip⟩⟩

/-- Equivalent characterization of `IsTaut` requiring either cospan leg to be monic. -/
theorem isTaut_iff_mono_or (F : C ⥤ D) :
    IsTaut F ↔ ∀ {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z},
      (Mono f ∨ Mono g) → IsPullback fst snd f g →
        IsPullback (F.map fst) (F.map snd) (F.map f) (F.map g) := by
  refine ⟨fun h _ _ _ _ _ _ _ _ hfg hpb ↦ ?_, fun h ↦ ⟨fun {P X Y Z fst snd f g} _ hpb ↦ ?_⟩⟩
  · rcases hfg with hf | hg
    · exact IsTaut.map_isPullback_of_mono_left hpb
    · exact IsTaut.map_isPullback hpb
  · exact h (Or.inr inferInstance) hpb

/-- A natural transformation `α : F ⟶ G` is taut if every naturality square at a monomorphism is
a pullback square. -/
def IsTautNatTrans {F G : C ⥤ D} (α : F ⟶ G) : Prop :=
  ∀ ⦃X Y : C⦄ (m : X ⟶ Y) [Mono m], IsPullback (α.app X) (F.map m) (G.map m) (α.app Y)

/-- Definitional unfolding of `IsTautNatTrans`. -/
theorem isTautNatTrans_def {F G : C ⥤ D} (α : F ⟶ G) :
    IsTautNatTrans α = (∀ ⦃X Y : C⦄ (m : X ⟶ Y) [Mono m],
      IsPullback (α.app X) (F.map m) (G.map m) (α.app Y)) := rfl

/-- Characterization of `IsTautNatTrans`. -/
@[simp, grind =] theorem isTautNatTrans_iff {F G : C ⥤ D} (α : F ⟶ G) :
    IsTautNatTrans α ↔ ∀ ⦃X Y : C⦄ (m : X ⟶ Y) [Mono m],
      IsPullback (α.app X) (F.map m) (G.map m) (α.app Y) := Iff.rfl

/-- Extract the pullback naturality square of a taut natural transformation at a monomorphism. -/
lemma IsTautNatTrans.isPullback {F G : C ⥤ D} {α : F ⟶ G} (hα : IsTautNatTrans α)
    {X Y : C} (m : X ⟶ Y) [Mono m] : IsPullback (α.app X) (F.map m) (G.map m) (α.app Y) := hα m

/-- Every cartesian natural transformation is taut. -/
theorem IsTautNatTrans.of_isCartesianNatTrans {F G : C ⥤ D} {α : F ⟶ G}
    (hα : IsCartesianNatTrans α) : IsTautNatTrans α := fun _ _ m _ ↦ hα.isPullback m

/-- Every natural isomorphism is taut. -/
theorem IsTautNatTrans.of_isIso {F G : C ⥤ D} (α : F ⟶ G) [IsIso α] : IsTautNatTrans α :=
  fun _ _ m _ ↦ IsPullback.of_horiz_isIso ⟨(α.naturality m).symm⟩

/-- The identity natural transformation on any functor is taut. -/
theorem isTautNatTrans_id (F : C ⥤ D) : IsTautNatTrans (𝟙 F) := IsTautNatTrans.of_isIso (𝟙 F)

/-- Tautness of a natural transformation transfers along conjugate natural isomorphisms. -/
lemma IsTautNatTrans.of_iso {F₁ F₂ G₁ G₂ : C ⥤ D} {α₁ : F₁ ⟶ G₁} {α₂ : F₂ ⟶ G₂}
    (eF : F₁ ≅ F₂) (eG : G₁ ≅ G₂) (hw : α₁ ≫ eG.hom = eF.hom ≫ α₂)
    (hα₁ : IsTautNatTrans α₁) : IsTautNatTrans α₂ := fun X Y m _ ↦
  (hα₁.isPullback m).of_iso (eF.app X) (eG.app X) (eF.app Y) (eG.app Y)
    (NatTrans.congr_app hw X) (eF.hom.naturality m) (eG.hom.naturality m)
    (NatTrans.congr_app hw Y)

end TautDefs

section FunctorialProperties

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- Every taut functor preserves monomorphisms. -/
instance IsTaut.preservesMonomorphisms (F : C ⥤ D) [IsTaut F] :
    F.PreservesMonomorphisms where
  preserves {X _} m _ := by
    have hpb : IsPullback (𝟙 X) (𝟙 X) m m := IsPullback.of_isLimit (PullbackCone.isLimitMkIdId m)
    have hFpb0 := IsTaut.map_isPullback (F := F) hpb
    have hFpb : IsPullback (𝟙 (F.obj X)) (𝟙 (F.obj X)) (F.map m) (F.map m) := by
      rwa [F.map_id] at hFpb0
    refine PullbackCone.mono_of_isLimitMkIdId (F.map m)
      (PullbackCone.IsLimit.mk _ (fun s ↦ hFpb.lift s.fst s.snd s.condition)
        (fun s ↦ hFpb.lift_fst _ _ _) (fun s ↦ hFpb.lift_snd _ _ _) fun s k hk₁ hk₂ ↦
          hFpb.hom_ext (by simpa using hk₁.trans (hFpb.lift_fst _ _ _).symm)
            (by simpa using hk₂.trans (hFpb.lift_snd _ _ _).symm))

/-- The identity functor is taut. -/
instance isTaut_id (C : Type u₁) [Category.{v₁} C] : IsTaut (𝟭 C) where
  map_isPullback h := h

/-- The composite of two taut functors is taut. -/
instance IsTaut.comp (F : C ⥤ D) (G : D ⥤ E) [IsTaut F] [IsTaut G] :
    IsTaut (F ⋙ G) where
  map_isPullback {_ _ _ _ _ _ _ _} _ h :=
    IsTaut.map_isPullback (F := G) (IsTaut.map_isPullback (F := F) h)

/-- Left-whiskering a taut natural transformation `t : F ⟶ G` by a taut functor `H` yields a taut
transformation `H t` provided `G` preserves monomorphisms. -/
theorem IsTautNatTrans.whiskerRight {F G : C ⥤ D} {t : F ⟶ G} (ht : IsTautNatTrans t)
    (H : D ⥤ E) [IsTaut H] [G.PreservesMonomorphisms] : IsTautNatTrans (Functor.whiskerRight t H) :=
  fun _ _ m _ ↦ IsTaut.map_isPullback_of_mono_left (ht.isPullback m)

/-- Variant of `IsTautNatTrans.whiskerRight` where `t` has monic components. -/
theorem IsTautNatTrans.whiskerRight_of_mono_app {F G : C ⥤ D} {t : F ⟶ G} (ht : IsTautNatTrans t)
    (H : D ⥤ E) [IsTaut H] [∀ X, Mono (t.app X)] : IsTautNatTrans (Functor.whiskerRight t H) :=
  fun _ _ m _ ↦ IsTaut.map_isPullback (ht.isPullback m)

/-- Right-whiskering a taut natural transformation `t : F ⟶ G` by a
monomorphism-preserving functor `K` yields a taut natural transformation `t K`. -/
theorem IsTautNatTrans.whiskerLeft {F G : D ⥤ E} {t : F ⟶ G} (ht : IsTautNatTrans t)
    (K : C ⥤ D) [K.PreservesMonomorphisms] : IsTautNatTrans (Functor.whiskerLeft K t) :=
  fun _ _ m _ ↦ ht.isPullback (K.map m)

/-- The vertical composite of taut natural transformations is taut. -/
theorem IsTautNatTrans.comp {F G H : C ⥤ D} {t : F ⟶ G} {u : G ⟶ H}
    (ht : IsTautNatTrans t) (hu : IsTautNatTrans u) : IsTautNatTrans (t ≫ u) :=
  fun _ _ m _ ↦ (ht.isPullback m).paste_horiz (hu.isPullback m)

/-- Horizontal composition of taut natural transformations `t : F ⟶ G` and `u : H ⟶ K` is taut
when `H` is taut and `G` preserves monomorphisms. -/
theorem IsTautNatTrans.hcomp {F G : C ⥤ D} {H K : D ⥤ E} {t : F ⟶ G} {u : H ⟶ K}
    (ht : IsTautNatTrans t) (hu : IsTautNatTrans u) [IsTaut H] [G.PreservesMonomorphisms] :
    IsTautNatTrans (t ◫ u) := by
  rw [NatTrans.hcomp_eq_whiskerRight_comp_whiskerLeft]
  exact (ht.whiskerRight H).comp (hu.whiskerLeft G)

/-- Horizontal composition of taut natural transformations `t : F ⟶ G` and `u : H ⟶ K` is taut
when `K` is taut and both `F` and `G` preserve monomorphisms. -/
theorem IsTautNatTrans.hcomp' {F G : C ⥤ D} {H K : D ⥤ E} {t : F ⟶ G} {u : H ⟶ K}
    (ht : IsTautNatTrans t) (hu : IsTautNatTrans u) [IsTaut K]
    [F.PreservesMonomorphisms] [G.PreservesMonomorphisms] : IsTautNatTrans (t ◫ u) := by
  rw [NatTrans.hcomp_eq_whiskerLeft_comp_whiskerRight]
  exact (hu.whiskerLeft F).comp (ht.whiskerRight K)

/-- If `t : F ⟶ G` is taut and `G` is taut, then `F` is taut. -/
theorem IsTaut.of_natTrans {F G : C ⥤ D} (t : F ⟶ G) (ht : IsTautNatTrans t) [IsTaut G] :
    IsTaut F where
  map_isPullback {A B C' D' m f g n} _ h := by
    have hm : Mono m := h.mono_fst_of_mono
    have h2 := (ht.isPullback n).flip
    have h3 := (ht.isPullback m).flip
    have h34 := h3.paste_vert (IsTaut.map_isPullback (F := G) h)
    rw [← t.naturality f, ← t.naturality g] at h34
    exact h34.of_bot (by rw [← F.map_comp, ← F.map_comp, h.w]) h2

/-- A functor naturally isomorphic to a taut functor is taut. -/
theorem IsTaut.of_iso {F G : C ⥤ D} (e : F ≅ G) [IsTaut G] : IsTaut F :=
  IsTaut.of_natTrans e.hom (IsTautNatTrans.of_isIso e.hom)

/-- Being taut is invariant under natural isomorphism. -/
theorem isTaut_iff_of_iso {F G : C ⥤ D} (e : F ≅ G) : IsTaut F ↔ IsTaut G :=
  ⟨fun _ ↦ IsTaut.of_iso e.symm, fun _ ↦ IsTaut.of_iso e⟩

end FunctorialProperties

section TypeCharacterization

universe u v

private noncomputable def rangeIsoOfInjective {X Y : Type u} (f : X ⟶ Y)
    (hf : Function.Injective f) : X ≅ ↥(Set.range f) := by
  classical
  exact Equiv.toIso
    ⟨fun x ↦ ⟨f x, x, rfl⟩, fun y ↦ y.2.choose,
      fun x ↦ hf (⟨f x, x, rfl⟩ : Set.range f).2.choose_spec,
      fun y ↦ Subtype.ext y.2.choose_spec⟩

/-- A functor `F : Type u ⥤ Type v` is taut if and only if it preserves injective maps and
commutes with preimages of subsets. -/
theorem isTaut_types_iff (F : Type u ⥤ Type v) :
    IsTaut F ↔
      (∀ ⦃X Y : Type u⦄ (f : X → Y), Function.Injective f → Function.Injective (F.map (↾f))) ∧
      (∀ ⦃X Z : Type u⦄ (f : X → Z) (s : Set Z),
        Set.range (F.map (↾(Subtype.val : f ⁻¹' s → X))) =
          F.map (↾f) ⁻¹' Set.range (F.map (↾(Subtype.val : s → Z)))) := by
  classical
  constructor
  · intro _
    refine ⟨fun X Y f hf ↦ ?_, fun X Z f s ↦ ?_⟩
    · have : Mono (↾f) := (ofHom_mono_iff_injective f).2 hf
      exact injective_of_mono (F.map (↾f))
    · let ιP : ↥(f ⁻¹' s) ⟶ X := ↾(Subtype.val : f ⁻¹' s → X)
      let f' : ↥(f ⁻¹' s) ⟶ ↥s := ↾(fun x ↦ ⟨f x.1, x.2⟩)
      let ιZ : ↥s ⟶ Z := ↾(Subtype.val : s → Z)
      have : Mono ιZ := (ofHom_mono_iff_injective Subtype.val).2 Subtype.val_injective
      have hpb : IsPullback ιP f' (↾f) ιZ := (Types.isPullback_iff _ _ _ _).2
        ⟨by ext x; rfl, fun _ _ ⟨h₁, _⟩ ↦ Subtype.ext h₁, fun x y hxy ↦
          ⟨⟨x, Set.mem_preimage.2 (by rw [← TypeCat.ofHom_apply f x, hxy]; exact y.2)⟩, rfl,
            Subtype.ext hxy⟩⟩
      exact Types.range_fst_of_isPullback (IsTaut.map_isPullback hpb)
  · rintro ⟨hmono, hrange⟩
    refine ⟨fun {P X Y Z fst snd f g} _ hp ↦ ?_⟩
    have hg_inj : Function.Injective g := injective_of_mono g
    have hfst_inj : Function.Injective fst := fun p₁ p₂ h ↦ by
      have h1 := ConcreteCategory.congr_hom hp.w p₁
      have h2 := ConcreteCategory.congr_hom hp.w p₂
      simp only [comp_apply] at h1 h2
      exact Types.ext_of_isPullback hp h (hg_inj (h1.symm.trans ((congrArg f h).trans h2)))
    let s : Set Z := Set.range g
    have hfst_range : Set.range fst = f ⁻¹' s := Types.range_fst_of_isPullback hp
    let eY : Y ≅ ↥s := rangeIsoOfInjective g hg_inj
    let eP : P ≅ ↥(f ⁻¹' s) := Equiv.toIso
      { toFun := fun p ↦ ⟨fst p, hfst_range.le ⟨p, rfl⟩⟩
        invFun := fun x ↦ (hfst_range.ge x.2).choose
        left_inv := fun p ↦ hfst_inj (hfst_range.ge (hfst_range.le ⟨p, rfl⟩)).choose_spec
        right_inv := fun x ↦ Subtype.ext (hfst_range.ge x.2).choose_spec }
    let ιP : ↥(f ⁻¹' s) ⟶ X := ↾(Subtype.val : f ⁻¹' s → X)
    let fRestr : ↥(f ⁻¹' s) ⟶ ↥s := ↾(fun x ↦ ⟨f x.1, x.2⟩)
    let ιZ : ↥s ⟶ Z := ↾(Subtype.val : s → Z)
    have hιP_inj : Function.Injective (F.map ιP) := hmono _ Subtype.val_injective
    have hιZ_inj : Function.Injective (F.map ιZ) := hmono _ Subtype.val_injective
    have hpbImg : IsPullback (F.map ιP) (F.map fRestr) (F.map (↾(f : X → Z))) (F.map ιZ) := by
      refine (Types.isPullback_iff _ _ _ _).2 ⟨by rw [← F.map_comp, ← F.map_comp]; rfl,
        fun _ _ ⟨h₁, _⟩ ↦ hιP_inj h₁, fun u v huv ↦ ?_⟩
      have hu : u ∈ F.map (↾(f : X → Z)) ⁻¹' Set.range (F.map ιZ) := ⟨v, huv.symm⟩
      rw [← hrange (f : X → Z) s] at hu; obtain ⟨w, rfl⟩ := hu
      refine ⟨w, rfl, hιZ_inj ?_⟩
      have hNat : F.map ιZ (F.map fRestr w) = F.map (↾(f : X → Z)) (F.map ιP w) := by
        simpa only [comp_apply] using ConcreteCategory.congr_hom
          (by rw [← F.map_comp, ← F.map_comp]; rfl : F.map fRestr ≫ F.map ιZ =
            F.map ιP ≫ F.map (↾(f : X → Z))) w
      exact hNat.trans huv
    have heP_fst : eP.inv ≫ fst = ιP := by ext x; exact (hfst_range.ge x.2).choose_spec
    have heY_g : eY.inv ≫ g = ιZ := by ext z; exact z.2.choose_spec
    have hePY : eP.inv ≫ snd = fRestr ≫ eY.inv := by
      ext x; apply hg_inj
      have h1 := (ConcreteCategory.congr_hom hp.w (eP.inv x)).symm
      have h2 := ConcreteCategory.congr_hom heP_fst x
      have h3 := ConcreteCategory.congr_hom heY_g ⟨f x.1, x.2⟩
      simp only [comp_apply, ιP, ιZ] at h1 h2 h3 ⊢
      exact h1.trans ((congrArg f h2).trans h3.symm)
    refine hpbImg.of_iso (F.mapIso eP.symm) (Iso.refl _) (F.mapIso eY.symm) (Iso.refl _)
      ?_ ?_ (by simp) ?_
    · rw [Iso.refl_hom, comp_id, Functor.mapIso_hom, Iso.symm_hom, ← F.map_comp, heP_fst]
    · rw [Functor.mapIso_hom, Iso.symm_hom, ← F.map_comp, ← hePY, F.map_comp]; rfl
    · rw [Iso.refl_hom, comp_id, Functor.mapIso_hom, Iso.symm_hom, ← F.map_comp, heY_g]

/-- Characterization of tautness for natural transformations between `Type`-valued functors in
terms of subsets `s : Set Y`. -/
theorem isTautNatTrans_types_iff {F G : Type u ⥤ Type v} (α : F ⟶ G) :
    IsTautNatTrans α ↔ ∀ ⦃Y : Type u⦄ (s : Set Y),
      (∀ x₁ x₂ : F.obj ↥s, α.app ↥s x₁ = α.app ↥s x₂ →
        F.map (↾(Subtype.val : s → Y)) x₁ = F.map (↾(Subtype.val : s → Y)) x₂ → x₁ = x₂) ∧
      ∀ (gx : G.obj ↥s) (fy : F.obj Y), G.map (↾(Subtype.val : s → Y)) gx = α.app Y fy →
        ∃ fx : F.obj ↥s, α.app ↥s fx = gx ∧ F.map (↾(Subtype.val : s → Y)) fx = fy := by
  constructor
  · intro hα Y s
    have : Mono (↾(Subtype.val : s → Y)) :=
      (ofHom_mono_iff_injective Subtype.val).2 Subtype.val_injective
    have hpb := (Types.isPullback_iff _ _ _ _).1 (hα.isPullback (↾(Subtype.val : s → Y)))
    exact ⟨fun x₁ x₂ h₁ h₂ ↦ hpb.2.1 x₁ x₂ ⟨h₁, h₂⟩, hpb.2.2⟩
  · intro h X Y m _
    let e := rangeIsoOfInjective m (injective_of_mono m)
    let ι : ↥(Set.range m) ⟶ Y := ↾(Subtype.val : Set.range m → Y)
    have he_inv : ι = e.inv ≫ m := (Iso.eq_inv_comp e).2 rfl
    have hpbSub : IsPullback (α.app ↥(Set.range m)) (F.map ι) (G.map ι) (α.app Y) :=
      (Types.isPullback_iff _ _ _ _).2 ⟨(α.naturality ι).symm,
        fun _ _ ⟨h₁, h₂⟩ ↦ (h (Set.range m)).1 _ _ h₁ h₂, (h (Set.range m)).2⟩
    refine hpbSub.of_iso (F.mapIso e.symm) (G.mapIso e.symm) (Iso.refl _) (Iso.refl _)
      (by simp) ?_ ?_ (by simp)
    · rw [Iso.refl_hom, comp_id, Functor.mapIso_hom, Iso.symm_hom, ← F.map_comp, ← he_inv]
    · rw [Iso.refl_hom, comp_id, Functor.mapIso_hom, Iso.symm_hom, ← G.map_comp, ← he_inv]

/-- Equivalent characterization of tautness for natural transformations between `Type`-valued
functors in terms of arbitrary injective maps. -/
theorem isTautNatTrans_types_iff_of_injective {F G : Type u ⥤ Type v} (α : F ⟶ G) :
    IsTautNatTrans α ↔ ∀ ⦃X Y : Type u⦄ (m : X → Y), Function.Injective m →
      (∀ x₁ x₂ : F.obj X, α.app X x₁ = α.app X x₂ → F.map (↾m) x₁ = F.map (↾m) x₂ → x₁ = x₂) ∧
      ∀ (gx : G.obj X) (fy : F.obj Y), G.map (↾m) gx = α.app Y fy →
        ∃ fx : F.obj X, α.app X fx = gx ∧ F.map (↾m) fx = fy := by
  refine ⟨fun hα X Y m hm ↦ ?_, fun h ↦ (isTautNatTrans_types_iff α).2 fun Y s ↦ ?_⟩
  · have : Mono (↾m) := (ofHom_mono_iff_injective m).2 hm
    have hpb := (Types.isPullback_iff _ _ _ _).1 (hα.isPullback (↾m))
    exact ⟨fun x₁ x₂ h₁ h₂ ↦ hpb.2.1 x₁ x₂ ⟨h₁, h₂⟩, hpb.2.2⟩
  · exact h Subtype.val Subtype.val_injective

/-- Simplified characterization of tautness for natural transformations between `Type`-valued
functors that preserve monomorphisms. -/
theorem isTautNatTrans_types_iff_of_preservesMonomorphisms {F G : Type u ⥤ Type v}
    [F.PreservesMonomorphisms] [G.PreservesMonomorphisms] (α : F ⟶ G) :
    IsTautNatTrans α ↔ ∀ ⦃Y : Type u⦄ (s : Set Y),
      Set.range (F.map (↾(Subtype.val : s → Y))) =
        α.app Y ⁻¹' Set.range (G.map (↾(Subtype.val : s → Y))) := by
  constructor
  · intro hα Y s
    have : Mono (↾(Subtype.val : s → Y)) :=
      (ofHom_mono_iff_injective Subtype.val).2 Subtype.val_injective
    exact Types.range_snd_of_isPullback (hα.isPullback (↾(Subtype.val : s → Y)))
  · intro h; refine (isTautNatTrans_types_iff α).2 fun Y s ↦ ?_
    let ι : ↥s ⟶ Y := ↾(Subtype.val : s → Y)
    have : Mono ι := (ofHom_mono_iff_injective Subtype.val).2 Subtype.val_injective
    have hF_inj : Function.Injective (F.map ι) := injective_of_mono (F.map ι)
    have hG_inj : Function.Injective (G.map ι) := injective_of_mono (G.map ι)
    refine ⟨fun x₁ x₂ _ h₂ ↦ hF_inj h₂, fun gx fy hEq ↦ ?_⟩
    have hfy : fy ∈ α.app Y ⁻¹' Set.range (G.map ι) := ⟨gx, hEq⟩
    rw [← h s] at hfy; obtain ⟨fx, hfx⟩ := hfy
    refine ⟨fx, hG_inj ?_, hfx⟩
    have hNat : α.app Y (F.map ι fx) = G.map ι (α.app ↥s fx) := by simp
    rw [← hNat, hfx, hEq]

end TypeCharacterization

section WhiskerCounterexample

/-- The nonempty-subset endofunctor `X ↦ {s : Set X // s.Nonempty}` on `Type 0`. -/
def nonemptySubsetFunctor : Type 0 ⥤ Type 0 where
  obj X := { s : Set X // s.Nonempty }
  map f := ↾(fun s ↦ ⟨f '' s.1, s.2.image f⟩)
  map_id X := by ext s; simp
  map_comp f g := by ext s; simp [Set.image_image]

/-- `nonemptySubsetFunctor` is taut on `Type 0`. -/
theorem isTaut_nonemptySubsetFunctor : IsTaut nonemptySubsetFunctor := by
  refine (isTaut_types_iff nonemptySubsetFunctor).2 ⟨?_, ?_⟩
  · intro X Y f hf s₁ s₂ h
    exact Subtype.ext (Set.image_injective.mpr hf (congrArg Subtype.val h))
  · intro X Z f s
    have hmem (A : Type 0) (u : Set A) (a : { x : Set A // x.Nonempty }) :
        a ∈ Set.range (nonemptySubsetFunctor.map (↾(Subtype.val : u → A))) ↔ a.1 ⊆ u := by
      refine ⟨fun ⟨_, hab⟩ ↦ hab ▸ Set.image_subset_iff.2 fun x _ ↦ x.2, fun hau ↦ ?_⟩
      obtain ⟨x, hx⟩ := a.2
      exact ⟨⟨Subtype.val ⁻¹' a.1, ⟨⟨x, hau hx⟩, hx⟩⟩,
        Subtype.ext (Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hau))⟩
    refine Set.ext fun ⟨t, ht⟩ ↦ ?_
    have hlhs : (⟨t, ht⟩ : nonemptySubsetFunctor.obj X) ∈
        Set.range (nonemptySubsetFunctor.map (↾(Subtype.val : f ⁻¹' s → X))) ↔ t ⊆ f ⁻¹' s :=
      hmem X (f ⁻¹' s) ⟨t, ht⟩
    have hrhs : (⟨t, ht⟩ : nonemptySubsetFunctor.obj X) ∈
        nonemptySubsetFunctor.map (↾f) ⁻¹'
          Set.range (nonemptySubsetFunctor.map (↾(Subtype.val : s → Z))) ↔ f '' t ⊆ s :=
      hmem Z s (nonemptySubsetFunctor.map (↾f) ⟨t, ht⟩)
    exact hlhs.trans (Set.image_subset_iff.symm.trans hrhs.symm)

/-- Counterexample showing whiskering on the right by a taut functor fails without `G` preserving
monomorphisms:
there exist a poset category `Bool` (having all limits and colimits), functors
`F G : Bool ⥤ Type 0`, a taut natural transformation `t : F ⟶ G`, and a taut functor
`H : Type 0 ⥤ Type 0` such that `Functor.whiskerRight t H` is not taut. -/
theorem exists_not_isTaut_whiskerRight_of_isTaut :
    ∃ (F G : Bool ⥤ Type 0) (t : F ⟶ G) (H : Type 0 ⥤ Type 0),
      IsTautNatTrans t ∧ IsTaut H ∧ ¬ IsTautNatTrans (Functor.whiskerRight t H) := by
  let cexDomF : Bool ⥤ Type 0 :=
    { obj := fun b ↦ Bool.casesOn b (Bool × Bool) Bool
      map := fun {a b} h ↦ match a, b with
        | false, false => 𝟙 _ | false, true => ↾_root_.Prod.snd | true, true => 𝟙 _
        | true, false => False.elim (absurd (leOfHom h) (by decide))
      map_id := fun a ↦ by cases a <;> rfl
      map_comp := fun {a b c} f g ↦ by match a, b, c with
        | false, false, false | false, false, true | false, true, true | true, true, true => rfl
        | true, false, _ => exact False.elim (absurd (leOfHom f) (by decide))
        | false, true, false => exact False.elim (absurd (leOfHom g) (by decide)) }
  let cexDomG : Bool ⥤ Type 0 :=
    { obj := fun b ↦ Bool.casesOn b Bool PUnit
      map := fun {a b} h ↦ match a, b with
        | false, false => 𝟙 _ | false, true => ↾fun _ ↦ PUnit.unit | true, true => 𝟙 _
        | true, false => False.elim (absurd (leOfHom h) (by decide))
      map_id := fun a ↦ by cases a <;> rfl
      map_comp := fun {a b c} f g ↦ by match a, b, c with
        | false, false, false | false, false, true | false, true, true | true, true, true => rfl
        | true, false, _ => exact False.elim (absurd (leOfHom f) (by decide))
        | false, true, false => exact False.elim (absurd (leOfHom g) (by decide)) }
  let cexNatTrans : cexDomF ⟶ cexDomG :=
    { app := fun b ↦ match b with | false => ↾_root_.Prod.fst | true => ↾fun _ ↦ PUnit.unit
      naturality := fun a b f ↦ by
        cases a <;> cases b <;> first | rfl | exact False.elim (absurd (leOfHom f) (by decide)) }
  refine ⟨cexDomF, cexDomG, cexNatTrans, nonemptySubsetFunctor, ?_, isTaut_nonemptySubsetFunctor,
    fun hW ↦ ?_⟩
  · intro a b m _; cases a <;> cases b
    · rw [Subsingleton.elim m (𝟙 false)]; exact IsPullback.of_vert_isIso ⟨by simp⟩
    · exact (Types.isPullback_iff _ _ _ _).2
        ⟨rfl, fun _ _ ⟨h₁, h₂⟩ ↦ Prod.ext h₁ h₂, fun x y _ ↦ ⟨(x, y), rfl, rfl⟩⟩
    · exact False.elim (absurd (leOfHom m) (by decide))
    · rw [Subsingleton.elim m (𝟙 true)]; exact IsPullback.of_vert_isIso ⟨by simp⟩
  · let m : false ⟶ true := homOfLE (by decide)
    let s₀ : nonemptySubsetFunctor.obj (Bool × Bool) :=
      ⟨{(true, true), (false, false)}, ⟨(true, true), by simp⟩⟩
    let s₁ : nonemptySubsetFunctor.obj (Bool × Bool) :=
      ⟨{(true, true), (true, false), (false, false)}, ⟨(true, true), by simp⟩⟩
    have h₁ : (Functor.whiskerRight cexNatTrans nonemptySubsetFunctor).app false s₀ =
        (Functor.whiskerRight cexNatTrans nonemptySubsetFunctor).app false s₁ := by
      refine Subtype.ext (Set.ext fun x ↦ ?_)
      change x ∈ _root_.Prod.fst '' s₀.1 ↔ x ∈ _root_.Prod.fst '' s₁.1; cases x <;> simp [s₀, s₁]
    have h₂ : (cexDomF ⋙ nonemptySubsetFunctor).map m s₀ =
        (cexDomF ⋙ nonemptySubsetFunctor).map m s₁ := by
      refine Subtype.ext (Set.ext fun x ↦ ?_)
      change x ∈ _root_.Prod.snd '' s₀.1 ↔ x ∈ _root_.Prod.snd '' s₁.1; cases x <;> simp [s₀, s₁]
    have hmem : (true, false) ∈ s₀.1 := by
      rw [Types.ext_of_isPullback (hW.isPullback m) h₁ h₂]; simp [s₁]
    simp [s₀] at hmem

end WhiskerCounterexample

section TautSubcategories

universe v₁ v₂ u₁ u₂

/-- The subcategory `Taut(C, D)` of taut functors `C ⥤ D` and taut natural transformations. -/
abbrev TautFunctorCat (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    Type (max u₁ u₂ v₁ v₂) := { F : C ⥤ D // IsTaut F }

/-- Category structure on `TautFunctorCat C D` with taut natural transformations as morphisms. -/
instance instCategoryTautFunctorCat (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] : Category.{max u₁ v₂} (TautFunctorCat C D) where
  Hom F G := { α : F.1 ⟶ G.1 // IsTautNatTrans α }
  id F := ⟨𝟙 F.1, isTautNatTrans_id F.1⟩
  comp α β := ⟨α.1 ≫ β.1, α.2.comp β.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

namespace TautFunctorCat

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Extensionality for morphisms in `TautFunctorCat C D`. -/
@[ext] lemma hom_ext {F G : TautFunctorCat C D} {α β : F ⟶ G} (h : α.1 = β.1) : α = β :=
  Subtype.ext h
/-- The underlying natural transformation of the identity morphism in `TautFunctorCat C D`. -/
@[simp] lemma id_val (F : TautFunctorCat C D) : (𝟙 F : F ⟶ F).1 = 𝟙 F.1 := rfl
/-- The underlying natural transformation of a composition in `TautFunctorCat C D`. -/
@[simp] lemma comp_val {F G H : TautFunctorCat C D} (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).1 = α.1 ≫ β.1 := rfl

/-- The faithful inclusion functor `TautFunctorCat C D ⥤ (C ⥤ D)`. -/
def forget : TautFunctorCat C D ⥤ (C ⥤ D) where obj F := F.1; map α := α.1
/-- Evaluation of `TautFunctorCat.forget` on objects. -/
@[simp] lemma forget_obj (F : TautFunctorCat C D) :
    (forget : TautFunctorCat C D ⥤ (C ⥤ D)).obj F = F.1 := rfl
/-- Evaluation of `TautFunctorCat.forget` on morphisms. -/
@[simp] lemma forget_map {F G : TautFunctorCat C D} (α : F ⟶ G) :
    (forget : TautFunctorCat C D ⥤ (C ⥤ D)).map α = α.1 := rfl
instance instFaithfulForget : (forget : TautFunctorCat C D ⥤ (C ⥤ D)).Faithful where
  map_injective h := Subtype.ext h
/-- Construct an isomorphism in `TautFunctorCat C D` from a natural isomorphism. -/
def isoMk {F G : TautFunctorCat C D} (e : F.1 ≅ G.1) : F ≅ G where
  hom := ⟨e.hom, IsTautNatTrans.of_isIso e.hom⟩; inv := ⟨e.inv, IsTautNatTrans.of_isIso e.inv⟩
  hom_inv_id := Subtype.ext e.hom_inv_id; inv_hom_id := Subtype.ext e.inv_hom_id
@[simp] lemma isoMk_hom_val {F G : TautFunctorCat C D} (e : F.1 ≅ G.1) :
    (isoMk e).hom.1 = e.hom := rfl
@[simp] lemma isoMk_inv_val {F G : TautFunctorCat C D} (e : F.1 ≅ G.1) :
    (isoMk e).inv.1 = e.inv := rfl
/-- A morphism in `TautFunctorCat C D` is an isomorphism iff its underlying map is. -/
theorem isIso_iff {F G : TautFunctorCat C D} (α : F ⟶ G) : IsIso α ↔ IsIso α.1 :=
  ⟨fun _ ↦ (forget.mapIso (asIso α)).isIso_hom, fun _ ↦
    ⟨⟨⟨inv α.1, IsTautNatTrans.of_isIso (inv α.1)⟩,
      Subtype.ext (IsIso.hom_inv_id α.1), Subtype.ext (IsIso.inv_hom_id α.1)⟩⟩⟩
instance instIsIsoOfVal {F G : TautFunctorCat C D} (α : F ⟶ G) [IsIso α.1] : IsIso α :=
  (isIso_iff α).2 inferInstance
instance instReflectsIsomorphismsForget :
    (forget : TautFunctorCat C D ⥤ (C ⥤ D)).ReflectsIsomorphisms where
  reflects α h := (isIso_iff α).2 h
end TautFunctorCat

/-- The full subcategory `Taut_full(C, D)` of taut functors `C ⥤ D` and all natural maps. -/
abbrev TautFunctorFull (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    Type (max u₁ u₂ v₁ v₂) := ObjectProperty.FullSubcategory (fun F : C ⥤ D ↦ IsTaut F)

/-- The canonical faithful inclusion `TautFunctorCat C D ⥤ TautFunctorFull C D`. -/
def TautFunctorCat.toFull (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    TautFunctorCat C D ⥤ TautFunctorFull C D where
  obj F := ⟨F.1, F.2⟩; map α := ObjectProperty.homMk α.1

/-- The category `TautEndo C` of taut endofunctors on `C` and taut natural transformations. -/
abbrev TautEndo (C : Type u₁) [Category.{v₁} C] : Type (max u₁ v₁) := TautFunctorCat C C

/-- Monoidal structure on `TautEndo C` inherited from `endofunctorMonoidalCategory C`. -/
instance instMonoidalCategoryTautEndo (C : Type u₁) [Category.{v₁} C] :
    MonoidalCategory (TautEndo C) where
  tensorObj F G :=
    have : IsTaut F.1 := F.2; have : IsTaut G.1 := G.2; ⟨F.1 ⋙ G.1, inferInstance⟩
  whiskerLeft F _ _ α :=
    have : IsTaut F.1 := F.2; ⟨Functor.whiskerLeft F.1 α.1, α.2.whiskerLeft F.1⟩
  whiskerRight {_ G} α H :=
    have : IsTaut G.1 := G.2; have : IsTaut H.1 := H.2
    ⟨Functor.whiskerRight α.1 H.1, α.2.whiskerRight H.1⟩
  tensorHom {_ G H _} α β :=
    have : IsTaut G.1 := G.2; have : IsTaut H.1 := H.2; ⟨α.1 ◫ β.1, α.2.hcomp β.2⟩
  tensorUnit := ⟨𝟭 C, isTaut_id C⟩
  associator F G H := TautFunctorCat.isoMk (Functor.associator F.1 G.1 H.1)
  leftUnitor F := TautFunctorCat.isoMk (Functor.leftUnitor F.1)
  rightUnitor F := TautFunctorCat.isoMk (Functor.rightUnitor F.1)
  tensorHom_def _ _ := Subtype.ext (NatTrans.hcomp_eq_whiskerRight_comp_whiskerLeft _ _)
  id_tensorHom_id _ _ := Subtype.ext (by ext X; simp)
  tensorHom_comp_tensorHom _ _ _ _ := Subtype.ext (by ext X; simp)
  whiskerLeft_id _ _ := Subtype.ext (by ext X; simp)
  id_whiskerRight _ _ := Subtype.ext (by ext X; simp)
  associator_naturality _ _ _ := Subtype.ext (by ext X; simp)
  leftUnitor_naturality _ := Subtype.ext (by ext X; simp)
  rightUnitor_naturality _ := Subtype.ext (by ext X; simp)
  pentagon _ _ _ _ :=
    Subtype.ext (@MonoidalCategory.pentagon _ _ (endofunctorMonoidalCategory C) _ _ _ _)
  triangle _ _ := Subtype.ext (@MonoidalCategory.triangle _ _ (endofunctorMonoidalCategory C) _ _)

namespace TautEndo
open MonoidalCategory
variable {C : Type u₁} [Category.{v₁} C]
/-- The tensor unit in `TautEndo C` has underlying functor `𝟭 C`. -/
@[simp] lemma tensorUnit_val : (𝟙_ (TautEndo C)).1 = 𝟭 C := rfl
/-- The tensor product in `TautEndo C` has underlying functor `F.1 ⋙ G.1`. -/
@[simp] lemma tensorObj_val (F G : TautEndo C) : (F ⊗ G).1 = F.1 ⋙ G.1 := rfl
/-- Left whiskering in `TautEndo C` acts on underlying natural transformations. -/
@[simp] lemma whiskerLeft_val (F : TautEndo C) {G H : TautEndo C} (α : G ⟶ H) :
    (F ◁ α).1 = Functor.whiskerLeft F.1 α.1 := rfl
/-- Right whiskering in `TautEndo C` acts on underlying natural transformations. -/
@[simp] lemma whiskerRight_val {F G : TautEndo C} (α : F ⟶ G) (H : TautEndo C) :
    (α ▷ H).1 = Functor.whiskerRight α.1 H.1 := rfl
/-- Tensoring morphisms in `TautEndo C` acts as horizontal composition of natural maps. -/
@[simp] lemma tensorHom_val {F₁ F₂ G₁ G₂ : TautEndo C} (α : F₁ ⟶ F₂) (β : G₁ ⟶ G₂) :
    (α ⊗ₘ β).1 = α.1 ◫ β.1 := rfl
end TautEndo
end TautSubcategories
section LimitsOfTautFunctors
universe w w' v₁ v₂ u₁ u₂

private lemma isPullback_of_isLimit_of_isPullback
    {I : Type w} [Category.{w'} I] {B : Type u₂} [Category.{v₂} B]
    {D₁ D₂ D₃ D₄ : I ⥤ B} {fst : D₁ ⟶ D₂} {snd : D₁ ⟶ D₃} {f : D₂ ⟶ D₄} {g : D₃ ⟶ D₄}
    (hpb : ∀ i : I, IsPullback (fst.app i) (snd.app i) (f.app i) (g.app i))
    {c₁ : Cone D₁} {c₂ : Cone D₂} {c₃ : Cone D₃} {c₄ : Cone D₄}
    (hc₁ : IsLimit c₁) (hc₂ : IsLimit c₂) (hc₃ : IsLimit c₃) (hc₄ : IsLimit c₄)
    {fst₀ : c₁.pt ⟶ c₂.pt} {snd₀ : c₁.pt ⟶ c₃.pt} {f₀ : c₂.pt ⟶ c₄.pt} {g₀ : c₃.pt ⟶ c₄.pt}
    (hfst : ∀ i, fst₀ ≫ c₂.π.app i = c₁.π.app i ≫ fst.app i)
    (hsnd : ∀ i, snd₀ ≫ c₃.π.app i = c₁.π.app i ≫ snd.app i)
    (hf : ∀ i, f₀ ≫ c₄.π.app i = c₂.π.app i ≫ f.app i)
    (hg : ∀ i, g₀ ≫ c₄.π.app i = c₃.π.app i ≫ g.app i) : IsPullback fst₀ snd₀ f₀ g₀ := by
  have hw : fst₀ ≫ f₀ = snd₀ ≫ g₀ := hc₄.hom_ext fun i ↦ by
    rw [assoc, hf, ← assoc, hfst, assoc, (hpb i).w, ← assoc, ← hsnd, assoc]; simp only [← hg, assoc]
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.isLimitAux' _ fun s ↦ ?_)
  have hl_cond (i : I) : (s.fst ≫ c₂.π.app i) ≫ f.app i = (s.snd ≫ c₃.π.app i) ≫ g.app i := by
    rw [assoc, ← hf, ← assoc, s.condition, assoc, hg, assoc]
  let l (i : I) : s.pt ⟶ D₁.obj i := (hpb i).lift _ _ (hl_cond i)
  have hl_nat {i j : I} (u : i ⟶ j) : l i ≫ D₁.map u = l j := (hpb j).hom_ext
    (by rw [assoc, fst.naturality u, ← assoc, IsPullback.lift_fst, assoc, c₂.w u,
      IsPullback.lift_fst])
    (by rw [assoc, snd.naturality u, ← assoc, IsPullback.lift_snd, assoc, c₃.w u,
      IsPullback.lift_snd])
  let sCone : Cone D₁ := ⟨s.pt, { app := l, naturality := fun _ _ u ↦ by simp [hl_nat u] }⟩
  refine ⟨hc₁.lift sCone, ?_, ?_, fun {m} hm₁ hm₂ ↦ ?_⟩
  · refine hc₂.hom_ext fun i ↦ ?_
    dsimp; rw [assoc, hfst, hc₁.fac_assoc sCone i]; exact (hpb i).lift_fst _ _ (hl_cond i)
  · refine hc₃.hom_ext fun i ↦ ?_
    dsimp; rw [assoc, hsnd, hc₁.fac_assoc sCone i]; exact (hpb i).lift_snd _ _ (hl_cond i)
  · dsimp at hm₁ hm₂; refine hc₁.hom_ext fun i ↦ (hpb i).hom_ext ?_ ?_
    · rw [assoc, ← hfst, ← assoc, hm₁, hc₁.fac sCone i]
      exact ((hpb i).lift_fst _ _ (hl_cond i)).symm
    · rw [assoc, ← hsnd, ← assoc, hm₂, hc₁.fac sCone i]
      exact ((hpb i).lift_snd _ _ (hl_cond i)).symm
variable {I : Type w} [Category.{w'} I]
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- Any cone over a diagram of taut functors that
is pointwise limiting in `B` has a taut cone point. -/
theorem isTaut_of_isLimit_evaluation {Φ : I ⥤ (A ⥤ B)} (c : Cone Φ)
    (hc : ∀ X : A, IsLimit (((evaluation A B).obj X).mapCone c))
    (hΦ : ∀ i : I, IsTaut (Φ.obj i)) : IsTaut c.pt where
  map_isPullback {P X Y Z fst snd f g} _ hp := by
    have hpb (i : I) : IsPullback ((Φ.obj i).map fst) ((Φ.obj i).map snd)
        ((Φ.obj i).map f) ((Φ.obj i).map g) :=
      have : IsTaut (Φ.obj i) := hΦ i; IsTaut.map_isPullback hp
    exact isPullback_of_isLimit_of_isPullback
      (fst := whiskerLeft Φ ((evaluation A B).map fst))
      (snd := whiskerLeft Φ ((evaluation A B).map snd))
      (f := whiskerLeft Φ ((evaluation A B).map f)) (g := whiskerLeft Φ ((evaluation A B).map g))
      hpb (hc P) (hc X) (hc Y) (hc Z)
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- A morphism between two pointwise
limiting cones induced by levelwise taut natural transformations is taut. -/
theorem isTaut_limMap_of_isLimit_evaluation {Φ Ψ : I ⥤ (A ⥤ B)} (t : Φ ⟶ Ψ)
    (cΦ : Cone Φ) (cΨ : Cone Ψ) (hcΦ : ∀ X : A, IsLimit (((evaluation A B).obj X).mapCone cΦ))
    (hcΨ : ∀ X : A, IsLimit (((evaluation A B).obj X).mapCone cΨ))
    (m : cΦ.pt ⟶ cΨ.pt) (hm : ∀ i : I, m ≫ cΨ.π.app i = cΦ.π.app i ≫ t.app i)
    (ht : ∀ i : I, IsTautNatTrans (t.app i)) : IsTautNatTrans m := fun X Y k _ ↦
  isPullback_of_isLimit_of_isPullback
    (fst := whiskerRight t ((evaluation A B).obj X)) (snd := whiskerLeft Φ ((evaluation A B).map k))
    (f := whiskerLeft Ψ ((evaluation A B).map k)) (g := whiskerRight t ((evaluation A B).obj Y))
    (fun i ↦ (ht i).isPullback k) (hcΦ X) (hcΨ X) (hcΦ Y) (hcΨ Y)
    (fun i ↦ congr_app (hm i) X) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun i ↦ congr_app (hm i) Y)

/-- If `B` has `I`-limits, the limit of a diagram of
taut functors `A ⥤ B` is taut. -/
theorem isTaut_limit [HasLimitsOfShape I B] (Φ : I ⥤ (A ⥤ B))
    (hΦ : ∀ i : I, IsTaut (Φ.obj i)) : IsTaut (limit Φ) :=
  isTaut_of_isLimit_evaluation (limit.cone Φ)
    (fun X ↦ isLimitOfPreserves ((evaluation A B).obj X) (limit.isLimit Φ)) hΦ

instance instIsClosedUnderIsomorphismsTaut :
    ObjectProperty.IsClosedUnderIsomorphisms (fun F : A ⥤ B ↦ IsTaut F) where
  of_iso {_ _} e h := by have : _ := h; exact IsTaut.of_iso e.symm

instance instIsClosedUnderLimitsOfShapeTaut [HasLimitsOfShape I B] :
    ObjectProperty.IsClosedUnderLimitsOfShape (fun F : A ⥤ B ↦ IsTaut F) I :=
  ObjectProperty.IsClosedUnderLimitsOfShape.mk' fun _ ⟨Φ, hΦ⟩ ↦ isTaut_limit Φ hΦ

/-- If `B` has `I`-limits and `t : Φ ⟶ Ψ` has taut
components `t.app i`, then `limMap t : limit Φ ⟶ limit Ψ` is taut. -/
theorem isTaut_limMap [HasLimitsOfShape I B] {Φ Ψ : I ⥤ (A ⥤ B)} (t : Φ ⟶ Ψ)
    (ht : ∀ i : I, IsTautNatTrans (t.app i)) : IsTautNatTrans (limMap t) :=
  isTaut_limMap_of_isLimit_evaluation t (limit.cone Φ) (limit.cone Ψ)
    (fun X ↦ isLimitOfPreserves ((evaluation A B).obj X) (limit.isLimit Φ))
    (fun X ↦ isLimitOfPreserves ((evaluation A B).obj X) (limit.isLimit Ψ))
    (limMap t) (fun i ↦ limMap_π t i) ht

end LimitsOfTautFunctors
section PullbackCorollaries
universe v₁ v₂ u₁ u₂
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- The left pullback leg of a taut natural transformation
along any natural transformation is taut. -/
theorem IsTautNatTrans.pullback_fst [HasPullbacks B] {F G H : A ⥤ B}
    (u : H ⟶ G) {t : F ⟶ G} (ht : IsTautNatTrans t) : IsTautNatTrans (pullback.fst u t) := by
  let α : cospan u t ⟶ cospan u (𝟙 G) := cospanHomMk (𝟙 G) (𝟙 H) t (by simp) (by simp)
  have hα : ∀ i : WalkingCospan, IsTautNatTrans (α.app i) := by
    rintro (_ | _ | _); exacts [isTautNatTrans_id G, isTautNatTrans_id H, ht]
  have hIso : IsIso (pullback.fst u (𝟙 G)) := IsPullback.isIso_fst_of_isIso (.of_hasPullback _ _)
  have hComp : limMap α ≫ pullback.fst u (𝟙 G) = pullback.fst u t := by simp [α]
  rw [← hComp]; exact (isTaut_limMap α hα).comp (IsTautNatTrans.of_isIso _)

/-- The right pullback leg of a taut natural transformation
along any natural transformation is taut. -/
theorem IsTautNatTrans.pullback_snd [HasPullbacks B] {F G H : A ⥤ B}
    {t : F ⟶ G} (ht : IsTautNatTrans t) (u : H ⟶ G) : IsTautNatTrans (pullback.snd t u) := by
  have hSym : (pullbackSymmetry t u).hom ≫ pullback.fst u t = pullback.snd t u := by simp
  rw [← hSym]; exact (IsTautNatTrans.of_isIso _).comp (ht.pullback_fst u)

/-- General pullback-square stability of taut natural transformations (left leg). -/
theorem IsTautNatTrans.of_isPullback_left [HasPullbacks B] {P F G H : A ⥤ B}
    {p₁ : P ⟶ H} {p₂ : P ⟶ F} {u : H ⟶ G} {t : F ⟶ G}
    (hpb : IsPullback p₁ p₂ u t) (ht : IsTautNatTrans t) : IsTautNatTrans p₁ := by
  rw [← hpb.isoPullback_hom_fst]; exact (IsTautNatTrans.of_isIso _).comp (ht.pullback_fst u)

/-- General pullback-square stability of taut natural transformations (right leg). -/
theorem IsTautNatTrans.of_isPullback_right [HasPullbacks B] {P F G H : A ⥤ B}
    {p₁ : P ⟶ F} {p₂ : P ⟶ H} {t : F ⟶ G} {u : H ⟶ G}
    (hpb : IsPullback p₁ p₂ t u) (ht : IsTautNatTrans t) : IsTautNatTrans p₂ := by
  rw [← hpb.isoPullback_hom_snd]; exact (IsTautNatTrans.of_isIso _).comp (ht.pullback_snd u)

/-- A product projection `F ⨯ G ⟶ F` in `A ⥤ Type v` fails to be taut whenever there is a
monomorphism `m : A₀ ⟶ A` such that `F.obj A₀` is nonempty and `G.map m` is not surjective. -/
theorem not_isTaut_prod_fst_of_exists {F G : A ⥤ Type v₂} {A₀ A : A} (m : A₀ ⟶ A) [Mono m]
    (x₀ : F.obj A₀) (y : G.obj A) (hy : ∀ z : G.obj A₀, G.map m z ≠ y) :
    ¬ IsTautNatTrans (Limits.prod.fst : F ⨯ G ⟶ F) := by
  intro ht
  let a : PUnit.{v₂ + 1} ⟶ F.obj A₀ := ↾fun _ ↦ x₀
  let b : PUnit.{v₂ + 1} ⟶ (F ⨯ G).obj A := ↾fun _ ↦ FunctorToTypes.prodMk (F.map m x₀) y
  have hw : a ≫ F.map m = b ≫ (Limits.prod.fst : F ⨯ G ⟶ F).app A := by ext ⟨⟩; simp [a, b]
  let l := (ht.isPullback m).lift a b hw
  have hSnd := ConcreteCategory.congr_hom (congrArg (· ≫ (Limits.prod.snd : F ⨯ G ⟶ G).app A)
    ((ht.isPullback m).lift_snd a b hw)) (PUnit.unit : PUnit.{v₂ + 1})
  have hNat := ConcreteCategory.congr_hom ((Limits.prod.snd : F ⨯ G ⟶ G).naturality m)
    (l (PUnit.unit : PUnit.{v₂ + 1}))
  simp only [comp_apply, b, TypeCat.ofHom_apply, FunctorToTypes.prodMk_snd] at hSnd hNat
  exact hy ((Limits.prod.snd : F ⨯ G ⟶ G).app A₀ (l PUnit.unit)) (hNat.symm.trans hSnd)

/-- Counterexample: the product projection
`Limits.prod.fst : 𝟭 (Type u) ⨯ 𝟭 (Type u) ⟶ 𝟭 (Type u)` is not taut. -/
theorem not_isTaut_prod_fst :
    ¬ IsTautNatTrans (Limits.prod.fst : 𝟭 (Type u₁) ⨯ 𝟭 (Type u₁) ⟶ 𝟭 (Type u₁)) := by
  let m : PUnit.{u₁ + 1} ⟶ ULift.{u₁} Bool := ↾fun _ ↦ ULift.up true
  have : Mono m := (ofHom_mono_iff_injective _).2 fun _ _ _ ↦ Subsingleton.elim _ _
  exact not_isTaut_prod_fst_of_exists (F := 𝟭 (Type u₁)) (G := 𝟭 (Type u₁))
    m PUnit.unit (ULift.up false) fun _ h ↦ Bool.false_ne_true (congrArg ULift.down h).symm

/-- Any natural transformation from `𝟭 (Type u)` to a functor with subsingleton values fails to
be taut. -/
theorem not_isTaut_of_subsingleton_target {T : Type u₁ ⥤ Type u₁}
    (α : 𝟭 (Type u₁) ⟶ T) (hSub : ∀ X, Subsingleton (T.obj X)) : ¬ IsTautNatTrans α := by
  intro ht
  let m : PUnit.{u₁ + 1} ⟶ ULift.{u₁} Bool := ↾fun _ ↦ ULift.up true
  have : Mono m := (ofHom_mono_iff_injective _).2 fun _ _ _ ↦ Subsingleton.elim _ _
  let a : PUnit.{u₁ + 1} ⟶ T.obj PUnit.{u₁ + 1} := ↾fun _ ↦ α.app PUnit.{u₁ + 1} PUnit.unit
  let b : PUnit.{u₁ + 1} ⟶ ULift.{u₁} Bool := ↾fun _ ↦ ULift.up false
  have hw : a ≫ T.map m = b ≫ α.app (ULift.{u₁} Bool) := by ext ⟨⟩; exact Subsingleton.elim _ _
  exact Bool.false_ne_true (congrArg ULift.down
    (ConcreteCategory.congr_hom ((ht.isPullback m).lift_snd a b hw)
      (PUnit.unit : PUnit.{u₁ + 1}))).symm

/-- Counterexample: `terminal.from (𝟭 (Type u))` is not taut. -/
theorem not_isTaut_toTerminal : ¬ IsTautNatTrans (terminal.from (𝟭 (Type u₁))) := by
  refine not_isTaut_of_subsingleton_target (terminal.from (𝟭 (Type u₁))) fun X ↦ ⟨fun a b ↦ ?_⟩
  let t := isLimitOfPreserves ((evaluation (Type u₁) (Type u₁)).obj X) terminalIsTerminal
  exact ConcreteCategory.congr_hom (t.hom_ext fun j ↦ j.as.elim :
    (↾fun _ : PUnit.{u₁ + 1} ↦ a) = (↾fun _ : PUnit.{u₁ + 1} ↦ b)) (PUnit.unit : PUnit.{u₁ + 1})

/-- Counterexample:
`𝟭 (Type u) ⟶ (Functor.const (Type u)).obj PUnit` is not taut. -/
theorem not_isTaut_toConstPUnit :
    ¬ IsTautNatTrans ({ app := fun _ ↦ ↾fun _ ↦ PUnit.unit } :
        𝟭 (Type u₁) ⟶ (Functor.const (Type u₁)).obj PUnit.{u₁ + 1}) :=
  not_isTaut_of_subsingleton_target _ fun _ ↦ ⟨fun _ _ ↦ rfl⟩

end PullbackCorollaries

section TautCones

universe w w' v₁ v₂ u₁ u₂

private lemma mono_limit_map_of_forall_mono {I : Type w} [Category.{w'} I]
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] [HasLimitsOfShape I B]
    (Φ : I ⥤ (A ⥤ B)) {X Y : A} (m : X ⟶ Y) (hm : ∀ i : I, Mono ((Φ.obj i).map m)) :
    Mono ((limit Φ).map m) where
  right_cancellation {W} u v huv := limit_obj_ext fun i ↦
    (cancel_mono ((Φ.obj i).map m)).1 (by
      rw [assoc, assoc, ← (limit.π Φ i).naturality m, ← assoc, ← assoc, huv])

/-- For a nonempty diagram shape `I` and a functor `F : A ⥤ B` preserving monomorphisms, the
canonical diagonal transformation `F ⟶ limit ((Functor.const I).obj F)` is taut. -/
theorem isTaut_diag_const_limit {I : Type w} [Category.{w'} I] [Nonempty I]
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] [HasLimitsOfShape I B]
    (F : A ⥤ B) [F.PreservesMonomorphisms] :
    IsTautNatTrans (limit.lift ((Functor.const I).obj F) ⟨F, 𝟙 _⟩) := by
  intro A₀ A' m _
  let diag := limit.lift ((Functor.const I).obj F) ⟨F, 𝟙 _⟩
  have hMono : Mono ((limit ((Functor.const I).obj F)).map m) :=
    mono_limit_map_of_forall_mono ((Functor.const I).obj F) m fun _ ↦
      inferInstanceAs (Mono (F.map m))
  refine IsPullback.of_isLimit' ⟨(diag.naturality m).symm⟩ (PullbackCone.isLimitAux' _ fun s ↦ ?_)
  let i₀ : I := Classical.arbitrary I
  let l : s.pt ⟶ F.obj A₀ := s.fst ≫ (limit.π ((Functor.const I).obj F) i₀).app A₀
  have hdiagπ (j : I) : diag ≫ limit.π ((Functor.const I).obj F) j = 𝟙 F := limit.lift_π _ j
  have hl_snd : l ≫ F.map m = s.snd := by
    dsimp [l]
    have hNat : (limit.π ((Functor.const I).obj F) i₀).app A₀ ≫ F.map m =
        (limit ((Functor.const I).obj F)).map m ≫
          (limit.π ((Functor.const I).obj F) i₀).app A' :=
      ((limit.π ((Functor.const I).obj F) i₀).naturality m).symm
    rw [assoc, hNat, ← assoc, s.condition, assoc, ← NatTrans.comp_app, hdiagπ i₀]; simp
  have hl_fst : l ≫ diag.app A₀ = s.fst := by
    refine (cancel_mono ((limit ((Functor.const I).obj F)).map m)).1 ?_
    rw [assoc, ← diag.naturality m, ← assoc, hl_snd, s.condition]
  refine ⟨l, hl_fst, hl_snd, fun {k} hk₁ _ ↦ ?_⟩
  dsimp [l] at hk₁ ⊢
  have hApp : diag.app A₀ ≫ (limit.π ((Functor.const I).obj F) i₀).app A₀ = 𝟙 (F.obj A₀) := by
    simpa using congr_app (hdiagπ i₀) A₀
  rw [← hk₁, assoc, hApp]; exact (Category.comp_id k).symm

/-- If `I` is nonempty, `B` has `I`-limits, `F : A ⥤ B`
is taut, and `c : Cone Φ` has taut legs `c.π.app i`, then `limit.lift Φ c : F ⟶ limit Φ` is
taut. -/
theorem isTaut_limit_lift_of_cone {I : Type w} [Category.{w'} I] [Nonempty I]
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] [HasLimitsOfShape I B]
    {Φ : I ⥤ (A ⥤ B)} {F : A ⥤ B} [IsTaut F] (c : Cone Φ) (hcPt : c.pt = F)
    (hc : ∀ i : I, IsTautNatTrans (c.π.app i)) : IsTautNatTrans (limit.lift Φ c) := by
  subst hcPt
  let diag := limit.lift ((Functor.const I).obj c.pt) ⟨c.pt, 𝟙 _⟩
  have hFac : diag ≫ limMap c.π = limit.lift Φ c := by
    refine limit.hom_ext fun i ↦ ?_; rw [assoc, limMap_π, limit.lift_π, ← assoc, limit.lift_π]; simp
  rw [← hFac]; exact (isTaut_diag_const_limit c.pt).comp (isTaut_limMap c.π hc)

/-- For any functor `F : A ⥤ B` preserving monomorphisms into `B` with binary products, the
diagonal natural transformation `F ⟶ F ⨯ F` is taut. -/
theorem isTaut_diag {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    [HasBinaryProducts B] (F : A ⥤ B) [F.PreservesMonomorphisms] :
    IsTautNatTrans (Limits.prod.lift (𝟙 F) (𝟙 F)) := by
  intro X Y m _
  have hMono : Mono ((F ⨯ F).map m) := ⟨fun {W} u v huv ↦ limit_obj_ext fun ⟨j⟩ ↦ by
    cases j with
    | left =>
      refine (cancel_mono (F.map m)).1 ?_
      rw [assoc, assoc, ((Limits.prod.fst : F ⨯ F ⟶ F).naturality m).symm, ← assoc, ← assoc, huv]
    | right =>
      refine (cancel_mono (F.map m)).1 ?_
      rw [assoc, assoc, ((Limits.prod.snd : F ⨯ F ⟶ F).naturality m).symm, ← assoc, ← assoc, huv]⟩
  let δ := Limits.prod.lift (𝟙 F) (𝟙 F)
  refine IsPullback.of_isLimit' ⟨(δ.naturality m).symm⟩ (PullbackCone.isLimitAux' _ fun s ↦ ?_)
  let l : s.pt ⟶ F.obj X := s.fst ≫ (Limits.prod.fst : F ⨯ F ⟶ F).app X
  have hδfst : δ.app X ≫ (Limits.prod.fst : F ⨯ F ⟶ F).app X = 𝟙 (F.obj X) :=
    congr_app (Limits.prod.lift_fst (𝟙 F) (𝟙 F)) X
  have hδfstY : δ.app Y ≫ (Limits.prod.fst : F ⨯ F ⟶ F).app Y = 𝟙 (F.obj Y) :=
    congr_app (Limits.prod.lift_fst (𝟙 F) (𝟙 F)) Y
  have hl_snd : l ≫ F.map m = s.snd := by
    dsimp [l]; rw [assoc, ← (Limits.prod.fst : F ⨯ F ⟶ F).naturality m, ← assoc, s.condition,
      assoc, hδfstY, comp_id]
  have hl_fst : l ≫ δ.app X = s.fst := by
    refine (cancel_mono ((F ⨯ F).map m)).1 ?_
    rw [assoc, ← δ.naturality m, ← assoc, hl_snd, s.condition]
  refine ⟨l, hl_fst, hl_snd, fun {k} hk₁ _ ↦ ?_⟩
  dsimp [l] at hk₁ ⊢; rw [← hk₁, assoc, hδfst]; exact (Category.comp_id k).symm

/-- On `Type u`, `prod.lift (𝟙 (𝟭 (Type u))) (𝟙 (𝟭 (Type u)))` is taut yet
is not a cartesian natural transformation. -/
theorem not_isCartesianNatTrans_diag :
    IsTautNatTrans (Limits.prod.lift (𝟙 (𝟭 (Type u₁))) (𝟙 (𝟭 (Type u₁)))) ∧
      ¬ IsCartesianNatTrans (Limits.prod.lift (𝟙 (𝟭 (Type u₁))) (𝟙 (𝟭 (Type u₁)))) := by
  refine ⟨isTaut_diag (𝟭 (Type u₁)), fun hCart ↦ ?_⟩
  let δ := Limits.prod.lift (𝟙 (𝟭 (Type u₁))) (𝟙 (𝟭 (Type u₁)))
  let f : ULift.{u₁} Bool ⟶ PUnit.{u₁ + 1} := ↾fun _ ↦ PUnit.unit
  let a : PUnit.{u₁ + 1} ⟶ (𝟭 (Type u₁) ⨯ 𝟭 (Type u₁)).obj (ULift.{u₁} Bool) :=
    ↾fun _ ↦ FunctorToTypes.prodMk (ULift.up true) (ULift.up false)
  let b : PUnit.{u₁ + 1} ⟶ PUnit.{u₁ + 1} := ↾fun _ ↦ PUnit.unit
  have hw : a ≫ (𝟭 (Type u₁) ⨯ 𝟭 (Type u₁)).map f = b ≫ δ.app PUnit.{u₁ + 1} := by
    refine limit_obj_ext fun ⟨j⟩ ↦ ?_; cases j <;> (dsimp; ext ⟨⟩)
  let l := (hCart.isPullback f).lift a b hw
  have h := ConcreteCategory.congr_hom ((hCart.isPullback f).lift_fst a b hw)
    (PUnit.unit : PUnit.{u₁ + 1})
  have hfst : l (PUnit.unit : PUnit.{u₁ + 1}) = ULift.up true := by
    have hf := congrArg ((Limits.prod.fst : 𝟭 (Type u₁) ⨯ 𝟭 (Type u₁) ⟶ 𝟭 (Type u₁)).app _) h
    have hδfst := ConcreteCategory.congr_hom (congr_app
      (Limits.prod.lift_fst (𝟙 (𝟭 (Type u₁))) (𝟙 (𝟭 (Type u₁)))) _) (l PUnit.unit)
    rw [NatTrans.comp_app, comp_apply, NatTrans.id_app, types_id_apply] at hδfst
    rw [comp_apply] at hf; dsimp [a, δ] at hf hδfst; rw [hδfst] at hf
    exact hf.trans (FunctorToTypes.prodMk_fst _ _)
  have hsnd : l (PUnit.unit : PUnit.{u₁ + 1}) = ULift.up false := by
    have hs := congrArg ((Limits.prod.snd : 𝟭 (Type u₁) ⨯ 𝟭 (Type u₁) ⟶ 𝟭 (Type u₁)).app _) h
    have hδsnd := ConcreteCategory.congr_hom (congr_app
      (Limits.prod.lift_snd (𝟙 (𝟭 (Type u₁))) (𝟙 (𝟭 (Type u₁)))) _) (l PUnit.unit)
    rw [NatTrans.comp_app, comp_apply, NatTrans.id_app, types_id_apply] at hδsnd
    rw [comp_apply] at hs; dsimp [a, δ] at hs hδsnd; rw [hδsnd] at hs
    exact hs.trans (FunctorToTypes.prodMk_snd _ _)
  exact Bool.false_ne_true (congrArg ULift.down (hfst.symm.trans hsnd)).symm
end TautCones

section ConnectedLimits
universe w w' v₁ v₂ u₁ u₂
variable {I : Type w} [Category.{w'} I] [IsConnected I]
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] [HasLimitsOfShape I B]

/-- For a connected diagram `Φ : I ⥤ (A ⥤ B)` of taut
functors and taut natural transformations, every limit projection `limit.π Φ i₀` is taut. -/
theorem isTaut_limit_π_of_isConnected (Φ : I ⥤ (A ⥤ B)) (hΦobj : ∀ i : I, IsTaut (Φ.obj i))
    (hΦmap : ∀ ⦃i j : I⦄ (f : i ⟶ j), IsTautNatTrans (Φ.map f)) (i₀ : I) :
    IsTautNatTrans (limit.π Φ i₀) := by
  intro A₀ A₁ m _
  refine IsPullback.of_isLimit' ⟨((limit.π Φ i₀).naturality m).symm⟩
    (PullbackCone.isLimitAux' _ fun s ↦ ?_)
  let b (i : I) : s.pt ⟶ (Φ.obj i).obj A₁ := s.snd ≫ (limit.π Φ i).app A₁
  have hb_nat {i j : I} (g : i ⟶ j) : b i ≫ (Φ.map g).app A₁ = b j := by
    dsimp [b]; rw [assoc, ← NatTrans.comp_app, limit.w Φ g]
  let J : Set I := { i : I | ∃ b' : s.pt ⟶ (Φ.obj i).obj A₀, b' ≫ (Φ.obj i).map m = b i }
  have hJ_step {i j : I} (g : i ⟶ j) : i ∈ J ↔ j ∈ J := by
    refine ⟨fun ⟨b', hb'⟩ ↦ ⟨b' ≫ (Φ.map g).app A₀, ?_⟩, fun ⟨b', hb'⟩ ↦ ?_⟩
    · rw [assoc, ← (Φ.map g).naturality m, ← assoc, hb', hb_nat g]
    · have hsq := (hΦmap g).isPullback m
      exact ⟨hsq.lift b' (b i) (by rw [hb', hb_nat g]), hsq.lift_snd _ _ _⟩
  have hall : ∀ i : I, i ∈ J := induct_on_objects J ⟨s.fst, s.condition⟩ hJ_step
  let b' (i : I) : s.pt ⟶ (Φ.obj i).obj A₀ := (hall i).choose
  have hb' (i : I) : b' i ≫ (Φ.obj i).map m = b i := (hall i).choose_spec
  have hMono (i : I) : Mono ((Φ.obj i).map m) := have : IsTaut (Φ.obj i) := hΦobj i; inferInstance
  have hb'_nat {i j : I} (g : i ⟶ j) : b' i ≫ (Φ.map g).app A₀ = b' j := by
    refine (cancel_mono ((Φ.obj j).map m)).1 ?_
    rw [assoc, ← (Φ.map g).naturality m, ← assoc, hb' i, hb_nat g, hb' j]
  let hcA₀ := isLimitOfPreserves ((evaluation A B).obj A₀) (limit.isLimit Φ)
  let sCone : Cone (Φ ⋙ (evaluation A B).obj A₀) :=
    ⟨s.pt, { app := b', naturality := fun _ _ g ↦ by simp [hb'_nat g] }⟩
  let l := hcA₀.lift sCone
  have hl_app (i : I) : l ≫ (limit.π Φ i).app A₀ = b' i := hcA₀.fac sCone i
  have hl_fst : l ≫ (limit.π Φ i₀).app A₀ = s.fst := by
    refine (cancel_mono ((Φ.obj i₀).map m)).1 ?_; rw [hl_app i₀, hb' i₀, s.condition]
  have hl_snd : l ≫ (limit Φ).map m = s.snd := by
    refine limit_obj_ext fun i ↦ ?_
    rw [assoc, (limit.π Φ i).naturality m, ← assoc, hl_app i, hb' i]
  have hLimMono : Mono ((limit Φ).map m) := mono_limit_map_of_forall_mono Φ m hMono
  refine ⟨l, hl_fst, hl_snd, fun {k} _ hk₂ ↦ (cancel_mono ((limit Φ).map m)).1 ?_⟩
  exact hk₂.trans hl_snd.symm

/-- Under `[HasLimitsOfShape I B]` and `[IsConnected I]`, `TautFunctorCat.forget` creates
`I`-limits. -/
noncomputable instance instCreatesLimitsOfShapeTautFunctorCatForget :
    CreatesLimitsOfShape I (TautFunctorCat.forget : TautFunctorCat A B ⥤ (A ⥤ B)) where
  CreatesLimit {D} := createsLimitOfReflectsIso' (limit.isLimit (D ⋙ TautFunctorCat.forget))
    { liftedCone :=
        { pt := ⟨limit (D ⋙ TautFunctorCat.forget),
            isTaut_limit (D ⋙ TautFunctorCat.forget) fun i ↦ (D.obj i).2⟩
          π :=
            { app := fun i ↦ ⟨limit.π (D ⋙ TautFunctorCat.forget) i,
                isTaut_limit_π_of_isConnected (D ⋙ TautFunctorCat.forget)
                  (fun j ↦ (D.obj j).2) (fun _ _ f ↦ (D.map f).2) i⟩
              naturality := fun _ _ f ↦ Subtype.ext
                ((Category.id_comp _).trans (limit.w (D ⋙ TautFunctorCat.forget) f).symm) } }
      validLift := Iso.refl _
      makesLimit :=
        { lift := fun s ↦ ⟨limit.lift (D ⋙ TautFunctorCat.forget) (TautFunctorCat.forget.mapCone s),
            @isTaut_limit_lift_of_cone I _ _ A _ B _ _ (D ⋙ TautFunctorCat.forget)
              s.pt.1 s.pt.2 (TautFunctorCat.forget.mapCone s) rfl fun i ↦ (s.π.app i).2⟩
          fac := fun s j ↦ Subtype.ext (limit.lift_π (TautFunctorCat.forget.mapCone s) j)
          uniq := fun s _ hm ↦ Subtype.ext (limit.hom_ext fun j ↦
            (congrArg Subtype.val (hm j)).trans
              (limit.lift_π (TautFunctorCat.forget.mapCone s) j).symm) } }

/-- Under `[HasLimitsOfShape I B]` and
`[IsConnected I]`, `TautFunctorCat A B` has all `I`-limits. -/
instance instHasLimitsOfShapeTautFunctorCat : HasLimitsOfShape I (TautFunctorCat A B) :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape TautFunctorCat.forget
/-- Under `[HasLimitsOfShape I B]` and
`[IsConnected I]`, `TautFunctorCat.forget` preserves `I`-limits. -/
theorem preservesLimitsOfShape_tautFunctorCat_forget :
    PreservesLimitsOfShape I (TautFunctorCat.forget : TautFunctorCat A B ⥤ (A ⥤ B)) := inferInstance
end ConnectedLimits
end Papers.arxiv_2407_21129
