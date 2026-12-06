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

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Papers.arxiv_2407_21129.TautFunctors

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.Fintype.Powerset

/-!
# Taut Monads and Examples

Formalization of Section 2.5 (`Section2.tex`, lines 1057–1173)
of Robert Paré, *Taut functors and the difference operator* (`arXiv:2407.21129v1`): taut monads
(`IsTautMonad`), Manes' characterization via taut monad morphisms into `filterMonad`, tautness of
`ultrafilterMonad`, `freeMonoidMonad`, `freeCommMonoidMonad`, and `covariantPowersetMonad`,
non-tautness of `freeAbelianGroupFunctor`, `freeGroupFunctor`, and `doubleDualizationFunctor`,
and failure of `covariantPowersetFunctor` to preserve pullbacks.

## Main declarations
- **Taut monads**: `IsTautMonad`, `isTautMonad_def`, `isTautMonad_iff`,
  `IsTautMonad.of_isCartesianMonad`, `IsTautMonad.of_iso`, `isTautMonad_iff_of_iso`,
  `isTautNatTrans_of_comp`, `IsTautMonad.of_monadHom`.
- **Filter & ultrafilter monads (Manes)**: `filterFunctor`, `filterMonad`,
  `isTautMonad_filterMonad`, `isTautMonad_iff_exists_taut_monadHom_filterMonad`,
  `ultrafilterFunctor`, `ultrafilterMonad`, `ultrafilterToFilterHom`,
  `isTautNatTrans_ultrafilterToFilter`, `isTautMonad_ultrafilterMonad`.
- **Free monoids & free groups**: `freeMonoidFunctor`, `freeMonoidMonad`,
  `isTautMonad_freeMonoidMonad`, `freeCommMonoidFunctor`, `freeCommMonoidMonad`,
  `isTautMonad_freeCommMonoidMonad`, `freeAbelianGroupFunctor`, `freeAbelianGroupMonad`,
  `not_isTaut_freeAbelianGroupFunctor`, `not_isTautMonad_freeAbelianGroupMonad`,
  `freeGroupFunctor`, `freeGroupMonad`, `not_isTaut_freeGroupFunctor`,
  `not_isTautMonad_freeGroupMonad`.
- **Covariant powerset monad**: `covariantPowersetFunctor`, `covariantPowersetMonad`,
  `isTaut_covariantPowersetFunctor`, `isTautMonad_covariantPowersetMonad`,
  `not_isPullback_covariantPowersetFunctor_prod`,
  `not_preservesPullbacks_covariantPowersetFunctor`.
- **Double dualization monad (Manes)**: `doubleDualizationFunctor`, `doubleDualizationMonad`,
  `not_isTaut_doubleDualizationFunctor`, `not_isTautMonad_doubleDualizationMonad`.

## Source correspondence (`Section2.tex`, lines 1057–1173)
- Lines 1057–1081: `IsTautMonad`, `isTautMonad_filterMonad`,
  `isTautMonad_iff_exists_taut_monadHom_filterMonad`, `isTautMonad_ultrafilterMonad`.
- Lines 1082–1130: `isTautMonad_freeMonoidMonad`, `isTautMonad_freeCommMonoidMonad`,
  `not_isTaut_freeAbelianGroupFunctor`, `not_isTaut_freeGroupFunctor`.
- Lines 1131–1133: `isTautMonad_covariantPowersetMonad`, `doubleDualizationMonad`,
  `not_isTaut_doubleDualizationFunctor`, `not_isTautMonad_doubleDualizationMonad`.
- Lines 1135–1173: `isTaut_covariantPowersetFunctor`,
  `not_isPullback_covariantPowersetFunctor_prod`,
  `not_preservesPullbacks_covariantPowersetFunctor`.

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits

section TautMonadBasics

universe v u
variable {C : Type u} [Category.{v} C]

/-- A monad `T` on `C` is taut if its underlying endofunctor is taut and both `T.η` and `T.μ`
are taut natural transformations. -/
def IsTautMonad (T : CategoryTheory.Monad C) : Prop :=
  IsTaut (T : C ⥤ C) ∧ IsTautNatTrans T.η ∧ IsTautNatTrans T.μ

theorem isTautMonad_def (T : CategoryTheory.Monad C) :
    IsTautMonad T = (IsTaut (T : C ⥤ C) ∧ IsTautNatTrans T.η ∧ IsTautNatTrans T.μ) := rfl

@[grind =] theorem isTautMonad_iff (T : CategoryTheory.Monad C) :
    IsTautMonad T ↔ IsTaut (T : C ⥤ C) ∧ IsTautNatTrans T.η ∧ IsTautNatTrans T.μ := Iff.rfl

lemma IsTautMonad.isTaut {T : CategoryTheory.Monad C} (hT : IsTautMonad T) :
    IsTaut (T : C ⥤ C) := hT.1
lemma IsTautMonad.isTaut_η {T : CategoryTheory.Monad C} (hT : IsTautMonad T) :
    IsTautNatTrans T.η := hT.2.1
lemma IsTautMonad.isTaut_μ {T : CategoryTheory.Monad C} (hT : IsTautMonad T) :
    IsTautNatTrans T.μ := hT.2.2

lemma IsTautMonad.isPullback_η {T : CategoryTheory.Monad C} (hT : IsTautMonad T)
    {X Y : C} (m : X ⟶ Y) [Mono m] :
    IsPullback (T.η.app X) m (T.map m) (T.η.app Y) := hT.isTaut_η m

lemma IsTautMonad.isPullback_μ {T : CategoryTheory.Monad C} (hT : IsTautMonad T)
    {X Y : C} (m : X ⟶ Y) [Mono m] :
    IsPullback (T.μ.app X) (T.map (T.map m)) (T.map m) (T.μ.app Y) := hT.isTaut_μ m

/-- Every cartesian monad is a taut monad. -/
theorem IsTautMonad.of_isCartesianMonad {T : CategoryTheory.Monad C} (hT : IsCartesianMonad T) :
    IsTautMonad T :=
  ⟨⟨fun {_ _ _ _ _ _ _ _} _ hpb ↦ hT.map_isPullback hpb⟩,
    IsTautNatTrans.of_isCartesianNatTrans hT.isCartesian_η,
    IsTautNatTrans.of_isCartesianNatTrans hT.isCartesian_μ⟩

/-- Being a taut monad transfers along any monad isomorphism `e : T₁ ≅ T₂`. -/
theorem IsTautMonad.of_iso {T₁ T₂ : CategoryTheory.Monad C} (hT₁ : IsTautMonad T₁)
    (e : T₁ ≅ T₂) : IsTautMonad T₂ := by
  let eF := MonadIso.toNatIso e
  let eFF := Functor.isoWhiskerLeft (T₁ : C ⥤ C) eF ≪≫ Functor.isoWhiskerRight eF (T₂ : C ⥤ C)
  have : IsTaut (T₁ : C ⥤ C) := hT₁.isTaut
  exact ⟨IsTaut.of_iso eF.symm, hT₁.isTaut_η.of_iso (Iso.refl (𝟭 C)) eF
      (by ext X; exact (e.hom.app_η X).trans (Category.id_comp (T₂.η.app X)).symm),
    hT₁.isTaut_μ.of_iso eFF eF (by ext X; simp [eFF, eF, MonadIso.toNatIso])⟩

theorem isTautMonad_iff_of_iso {T₁ T₂ : CategoryTheory.Monad C} (e : T₁ ≅ T₂) :
    IsTautMonad T₁ ↔ IsTautMonad T₂ := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Right-cancellation of tautness for natural transformations. -/
theorem isTautNatTrans_of_comp {F G H : C ⥤ C} {α : F ⟶ G} {β : G ⟶ H}
    (hαβ : IsTautNatTrans (α ≫ β)) (hβ : IsTautNatTrans β) : IsTautNatTrans α :=
  fun _ _ m _ ↦ IsPullback.of_right (hαβ.isPullback m) (α.naturality m).symm (hβ.isPullback m)

/-- If `φ : T ⟶ S` is a taut morphism of monads into a taut monad `S`, then `T` is taut. -/
theorem IsTautMonad.of_monadHom {T S : CategoryTheory.Monad C} (φ : T ⟶ S)
    (hφ : IsTautNatTrans φ.toNatTrans) (hS : IsTautMonad S) : IsTautMonad T := by
  have : IsTaut (S : C ⥤ C) := hS.isTaut
  have hT : IsTaut (T : C ⥤ C) := IsTaut.of_natTrans φ.toNatTrans hφ
  let φ₂ := Functor.whiskerRight φ.toNatTrans (T : C ⥤ C) ≫
    Functor.whiskerLeft (S : C ⥤ C) φ.toNatTrans
  have hφ₂ : IsTautNatTrans φ₂ :=
    (hφ.whiskerRight (T : C ⥤ C)).comp (hφ.whiskerLeft (S : C ⥤ C))
  exact ⟨hT, isTautNatTrans_of_comp ((by ext X; exact φ.app_η X : T.η ≫ φ.toNatTrans = S.η).symm ▸
      hS.isTaut_η) hφ, isTautNatTrans_of_comp ((by ext X; exact φ.app_μ X :
      T.μ ≫ φ.toNatTrans = φ₂ ≫ S.μ).symm ▸ hφ₂.comp hS.isTaut_μ) hφ⟩

end TautMonadBasics

universe u

section FilterAndManes

private lemma isTautNatTrans_unit_types {F : Type u ⥤ Type u} (η : 𝟭 (Type u) ⟶ F)
    (hF : IsTaut F) (hη : ∀ {Y : Type u} (s : Set Y) (x : Y),
      x ∈ s ↔ η.app Y x ∈ Set.range (F.map (↾(Subtype.val : s → Y)))) : IsTautNatTrans η := by
  have := hF
  rw [isTautNatTrans_types_iff_of_preservesMonomorphisms]; intro Y s; ext x
  change x ∈ Set.range (Subtype.val : s → Y) ↔
    η.app Y x ∈ Set.range (F.map (↾(Subtype.val : s → Y)))
  rw [Subtype.range_coe]; exact hη s x

/-- The filter endofunctor `X ↦ Filter X` on `Type u`. -/
def filterFunctor : Type u ⥤ Type u where
  obj X := Filter X
  map f := ↾(Filter.map f)
  map_id _ := rfl; map_comp _ _ := rfl

lemma filterFunctor_obj (X : Type u) : filterFunctor.obj X = Filter X := rfl

@[simp] lemma filterFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (ℱ : Filter X) :
    (filterFunctor.map f : Filter X ⟶ Filter Y) ℱ = Filter.map f ℱ := rfl

/-- The filter monad on `Type u`, with unit `pure` and multiplication `Filter.join`. -/
def filterMonad : CategoryTheory.Monad (Type u) where
  toFunctor := filterFunctor
  η := { app := fun _ ↦ ↾(fun x ↦ (pure x : Filter _)), naturality := fun _ _ _ ↦ rfl }
  μ := { app := fun _ ↦ ↾Filter.join, naturality := fun _ _ _ ↦ rfl }
  assoc _ := by ext ℱ; exact Filter.ext fun _ ↦ Iff.rfl
  left_unit _ := by ext ℱ; exact Filter.join_pure ℱ
  right_unit _ := by ext ℱ; exact Filter.ext fun _ ↦ Iff.rfl

lemma mem_range_filter_map_val_iff {X : Type u} (s : Set X) (ℱ : Filter X) :
    ℱ ∈ Set.range (filterFunctor.map (↾(Subtype.val : s → X))) ↔ s ∈ ℱ := by
  refine ⟨fun ⟨(𝒢 : Filter ↥s), h𝒢⟩ ↦ ?_, fun hs ↦ ⟨Filter.comap (Subtype.val : s → X) ℱ, ?_⟩⟩
  · have hr : Set.range (Subtype.val : s → X) ∈ Filter.map (Subtype.val : s → X) 𝒢 :=
      Filter.range_mem_map
    change Filter.map (Subtype.val : s → X) 𝒢 = ℱ at h𝒢; rwa [Subtype.range_coe, h𝒢] at hr
  · change Filter.map (Subtype.val : s → X) (Filter.comap (Subtype.val : s → X) ℱ) = ℱ
    rw [Filter.map_comap_setCoe_val, inf_of_le_left (Filter.le_principal_iff.2 hs)]

/-- The filter functor `filterFunctor` is taut. -/
theorem isTaut_filterFunctor : IsTaut (filterFunctor : Type u ⥤ Type u) := by
  refine (isTaut_types_iff filterFunctor).2 ⟨fun _ _ _ hf ↦ Filter.map_injective hf, ?_⟩
  intro X Z f s; refine Set.ext fun (ℱ : Filter X) ↦ ?_
  change (ℱ ∈ Set.range (filterFunctor.map (↾(Subtype.val : f ⁻¹' s → X)))) ↔
    Filter.map f ℱ ∈ Set.range (filterFunctor.map (↾(Subtype.val : s → Z)))
  rw [mem_range_filter_map_val_iff, mem_range_filter_map_val_iff]; rfl

instance instIsTautFilterFunctor : IsTaut (filterFunctor : Type u ⥤ Type u) :=
  isTaut_filterFunctor

theorem isTautNatTrans_filterMonad_η :
    IsTautNatTrans (filterMonad : CategoryTheory.Monad (Type u)).η := by
  exact isTautNatTrans_unit_types _ isTaut_filterFunctor fun s x ↦
    Filter.mem_pure.symm.trans (mem_range_filter_map_val_iff s (pure x)).symm

theorem isTautNatTrans_filterMonad_μ :
    IsTautNatTrans (filterMonad : CategoryTheory.Monad (Type u)).μ := by
  have : IsTaut (filterMonad : CategoryTheory.Monad (Type u)).toFunctor := isTaut_filterFunctor
  rw [isTautNatTrans_types_iff_of_preservesMonomorphisms]
  intro Y s; refine Set.ext fun (ℱ : Filter (Filter Y)) ↦ ?_
  change ℱ ∈ Set.range (Filter.map (Filter.map (Subtype.val : s → Y))) ↔
    Filter.join ℱ ∈ Set.range (filterFunctor.map (↾(Subtype.val : s → Y)))
  rw [mem_range_filter_map_val_iff, Filter.mem_join]; constructor
  · rintro ⟨𝒢, rfl⟩; change { u : Filter s | s ∈ Filter.map (Subtype.val : s → Y) u } ∈ 𝒢
    simp [Filter.univ_mem]
  · intro hs; refine ⟨Filter.comap (Filter.map (Subtype.val : s → Y)) ℱ,
      Filter.map_comap_of_mem ?_⟩
    rwa [show Set.range (Filter.map (Subtype.val : s → Y)) = { t : Filter Y | s ∈ t } from
      Set.ext fun t ↦ mem_range_filter_map_val_iff s t]

/-- The filter monad `filterMonad` is a taut monad. -/
theorem isTautMonad_filterMonad : IsTautMonad (filterMonad : CategoryTheory.Monad (Type u)) :=
  ⟨isTaut_filterFunctor, isTautNatTrans_filterMonad_η, isTautNatTrans_filterMonad_μ⟩

/-- Manes' characterization: a monad `T` on `Type u` is taut if and only if it admits a taut
morphism of monads `T ⟶ filterMonad`. -/
theorem isTautMonad_iff_exists_taut_monadHom_filterMonad (T : CategoryTheory.Monad (Type u)) :
    IsTautMonad T ↔ ∃ φ : T ⟶ filterMonad, IsTautNatTrans φ.toNatTrans := by
  constructor
  · intro hT
    have : IsTaut (T : Type u ⥤ Type u) := hT.isTaut
    have hinj : ∀ ⦃A B : Type u⦄ (m : A → B), Function.Injective m →
        Function.Injective (T.map (↾m)) := (isTaut_types_iff _).1 hT.isTaut |>.1
    let toFilter (X : Type u) (t : T.obj X) : Filter X :=
      { sets := { s : Set X | t ∈ Set.range (T.map (↾(Subtype.val : s → X))) }
        univ_sets := ⟨T.map (↾fun x ↦ ⟨x, trivial⟩) t, by
          rw [← types_comp_apply, ← T.map_comp]; exact ConcreteCategory.congr_hom (T.map_id X) t⟩
        sets_of_superset := fun {s₁ s₂} ⟨t₁, ht₁⟩ hsub ↦
          ⟨T.map (↾fun x ↦ ⟨x.1, hsub x.2⟩) t₁, by
            rw [← types_comp_apply, ← T.map_comp]; exact ht₁⟩
        inter_sets := by
          rintro s₁ s₂ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
          let ι₁ : ↥s₁ ⟶ X := ↾Subtype.val; let ι₂ : ↥s₂ ⟶ X := ↾Subtype.val
          let p₁ : ↥(s₁ ∩ s₂) ⟶ ↥s₁ := ↾(fun x ↦ ⟨x.1, x.2.1⟩)
          let p₂ : ↥(s₁ ∩ s₂) ⟶ ↥s₂ := ↾(fun x ↦ ⟨x.1, x.2.2⟩)
          have : Mono ι₂ := (ofHom_mono_iff_injective Subtype.val).2 Subtype.val_injective
          have hpb : IsPullback p₁ p₂ ι₁ ι₂ := (Types.isPullback_iff _ _ _ _).2
            ⟨rfl, fun _ _ ⟨h, _⟩ ↦ Subtype.ext (congrArg (Subtype.val : ↥s₁ → X) h),
              fun x y hxy ↦ ⟨⟨x.1, x.2, (show x.1 = y.1 from hxy) ▸ y.2⟩, rfl, Subtype.ext hxy⟩⟩
          obtain ⟨t₁₂, ht₁₂, _⟩ := Types.exists_of_isPullback (IsTaut.map_isPullback hpb)
            t₁ t₂ (ht₁.trans ht₂.symm)
          exact ⟨t₁₂, by rw [← show p₁ ≫ ι₁ = ↾(Subtype.val : ↥(s₁ ∩ s₂) → X) from rfl,
            T.map_comp, types_comp_apply, ht₁₂, ht₁]⟩ }
    let φ : T ⟶ filterMonad :=
      { app := fun X ↦ ↾(toFilter X)
        naturality := fun {X Y} f ↦ by
          ext t; apply Filter.ext; intro s; exact (Set.ext_iff.1
            (((isTaut_types_iff (T : Type u ⥤ Type u)).1 hT.isTaut).2 f s) t).symm
        app_η := fun X ↦ by
          ext x; apply Filter.ext; intro s
          have hη := (isTautNatTrans_types_iff_of_preservesMonomorphisms T.η).1 hT.isTaut_η s
          change T.η.app X x ∈ Set.range (T.map (↾(Subtype.val : s → X))) ↔ x ∈ s
          simpa using (Set.ext_iff.1 hη x).symm
        app_μ := fun X ↦ by
          ext t; apply Filter.ext; intro s
          have hμt : T.μ.app X t ∈ Set.range (T.map (↾(Subtype.val : s → X))) ↔
              t ∈ Set.range (T.map (T.map (↾(Subtype.val : s → X)))) :=
            (Set.ext_iff.1 ((isTautNatTrans_types_iff_of_preservesMonomorphisms T.μ).1
              hT.isTaut_μ s) t).symm
          let U : Set (Filter X) := { u : Filter X | s ∈ u }
          let rs : Set (T.obj X) := Set.range (T.map (↾(Subtype.val : s → X)))
          have hPre := ((isTaut_types_iff (T : Type u ⥤ Type u)).1 hT.isTaut).2 (toFilter X) U
          rw [show (toFilter X) ⁻¹' U = rs from rfl] at hPre
          have hInj := hinj (Subtype.val : s → X) Subtype.val_injective
          let e : T.obj ↥s ≅ ↥rs := Equiv.toIso ⟨fun u ↦ ⟨_, u, rfl⟩, fun y ↦ y.2.choose,
            fun u ↦ hInj (⟨_, u, rfl⟩ : rs).2.choose_spec, fun y ↦ Subtype.ext y.2.choose_spec⟩
          have hRange : Set.range (T.map (T.map (↾(Subtype.val : s → X)))) =
              Set.range (T.map (↾(Subtype.val : rs → T.obj X))) := by
            rw [show T.map (↾(Subtype.val : s → X)) = e.hom ≫ ↾Subtype.val from rfl, T.map_comp]
            exact (T.toFunctor.mapIso e).toEquiv.surjective.range_comp _
          change T.μ.app X t ∈ Set.range (T.map (↾(Subtype.val : s → X))) ↔
            T.map (↾(toFilter X)) t ∈ Set.range (T.map (↾(Subtype.val : U → Filter X)))
          rw [hμt, hRange]; exact Set.ext_iff.1 hPre t }
    refine ⟨φ, ?_⟩
    have : IsTaut (filterMonad : CategoryTheory.Monad (Type u)).toFunctor := isTaut_filterFunctor
    rw [isTautNatTrans_types_iff_of_preservesMonomorphisms]; intro X s; ext t
    exact (mem_range_filter_map_val_iff s (toFilter X t)).symm
  · rintro ⟨φ, hφ⟩; exact IsTautMonad.of_monadHom φ hφ isTautMonad_filterMonad

/-- The ultrafilter endofunctor `X ↦ Ultrafilter X` on `Type u`. -/
def ultrafilterFunctor : Type u ⥤ Type u where
  obj X := Ultrafilter X
  map f := ↾(Ultrafilter.map f)
  map_id _ := by ext u s; rfl
  map_comp _ _ := by ext u s; rfl

lemma ultrafilterFunctor_obj (X : Type u) : ultrafilterFunctor.obj X = Ultrafilter X := rfl

@[simp] lemma ultrafilterFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (u : Ultrafilter X) :
    (ultrafilterFunctor.map f : Ultrafilter X ⟶ Ultrafilter Y) u = Ultrafilter.map f u := rfl

/-- The ultrafilter monad on `Type u`. -/
def ultrafilterMonad : CategoryTheory.Monad (Type u) where
  toFunctor := ultrafilterFunctor
  η := { app := fun _ ↦ ↾(fun x ↦ (pure x : Ultrafilter _)), naturality := fun _ _ _ ↦ rfl }
  μ := { app := fun _ ↦ ↾(fun u ↦ Ultrafilter.bind u id),
         naturality := fun _ _ _ ↦ by ext u; exact Ultrafilter.coe_injective (by ext _; rfl) }
  assoc _ := by ext u; exact Ultrafilter.coe_injective (by ext _; rfl)
  left_unit _ := by ext u; exact Ultrafilter.coe_injective (by ext _; rfl)
  right_unit _ := by ext u; exact Ultrafilter.coe_injective (by ext _; rfl)

/-- The canonical inclusion `ultrafilterMonad ⟶ filterMonad`. -/
def ultrafilterToFilterHom :
    (ultrafilterMonad : CategoryTheory.Monad (Type u)) ⟶ filterMonad where
  app _ := ↾(fun u : Ultrafilter _ ↦ (u : Filter _))
  naturality _ _ _ := rfl; app_η _ := rfl
  app_μ _ := by ext u; exact Filter.ext fun _ ↦ Iff.rfl

/-- The inclusion `ultrafilterMonad ⟶ filterMonad` is a taut natural transformation. -/
theorem isTautNatTrans_ultrafilterToFilter :
    IsTautNatTrans (ultrafilterToFilterHom : ultrafilterMonad ⟶ filterMonad).toNatTrans := by
  rw [isTautNatTrans_types_iff]; intro Y s
  refine ⟨fun (u₁ u₂ : Ultrafilter ↥s) h _ ↦ Ultrafilter.coe_injective h,
    fun (ℱ : Filter ↥s) (u : Ultrafilter Y) hEq ↦ ?_⟩
  change Filter.map (Subtype.val : s → Y) ℱ = (u : Filter Y) at hEq
  have hrange : Set.range (Subtype.val : s → Y) ∈ (u : Filter Y) := hEq ▸ Filter.range_mem_map
  refine ⟨u.comap Subtype.val_injective hrange, ?_,
    Ultrafilter.coe_injective (Filter.map_comap_of_mem hrange)⟩
  change Filter.comap (Subtype.val : s → Y) (u : Filter Y) = ℱ
  rw [← hEq, Filter.comap_map Subtype.val_injective]

/-- The ultrafilter monad `ultrafilterMonad` is a taut monad. -/
theorem isTautMonad_ultrafilterMonad :
    IsTautMonad (ultrafilterMonad : CategoryTheory.Monad (Type u)) :=
  IsTautMonad.of_monadHom ultrafilterToFilterHom isTautNatTrans_ultrafilterToFilter
    isTautMonad_filterMonad

theorem isTaut_ultrafilterFunctor : IsTaut (ultrafilterFunctor : Type u ⥤ Type u) :=
  isTautMonad_ultrafilterMonad.isTaut
instance instIsTautUltrafilterFunctor : IsTaut (ultrafilterFunctor : Type u ⥤ Type u) :=
  isTaut_ultrafilterFunctor
theorem isTautNatTrans_ultrafilterMonad_η :
    IsTautNatTrans (ultrafilterMonad : CategoryTheory.Monad (Type u)).η :=
  isTautMonad_ultrafilterMonad.isTaut_η
theorem isTautNatTrans_ultrafilterMonad_μ :
    IsTautNatTrans (ultrafilterMonad : CategoryTheory.Monad (Type u)).μ :=
  isTautMonad_ultrafilterMonad.isTaut_μ

end FilterAndManes

section FreeMonoidsAndGroups

/-- The free monoid endofunctor `X ↦ FreeMonoid X` on `Type u`. -/
def freeMonoidFunctor : Type u ⥤ Type u where
  obj X := FreeMonoid X
  map f := ↾(FreeMonoid.map f)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp [FreeMonoid.toList_map, List.map_map]

lemma freeMonoidFunctor_obj (X : Type u) : freeMonoidFunctor.obj X = FreeMonoid X := rfl

@[simp] lemma freeMonoidFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (w : FreeMonoid X) :
    (freeMonoidFunctor.map f : FreeMonoid X ⟶ FreeMonoid Y) w = FreeMonoid.map f w := rfl

/-- The free monoid monad on `Type u`. -/
def freeMonoidMonad : CategoryTheory.Monad (Type u) where
  toFunctor := freeMonoidFunctor
  η := { app := fun _ ↦ ↾FreeMonoid.of, naturality := fun _ _ _ ↦ rfl }
  μ := { app := fun X ↦ ↾(FreeMonoid.lift (id : FreeMonoid X → FreeMonoid X))
         naturality := fun {X Y} f ↦ by
           apply ConcreteCategory.hom_ext; intro w; exact DFunLike.congr_fun
             (FreeMonoid.hom_eq fun _ ↦ rfl : (FreeMonoid.lift id).comp
               (FreeMonoid.map (FreeMonoid.map f)) =
                 (FreeMonoid.map f).comp (FreeMonoid.lift id)) w }
  assoc X := by
    apply ConcreteCategory.hom_ext; intro w; exact DFunLike.congr_fun
      (FreeMonoid.hom_eq fun _ ↦ rfl : (FreeMonoid.lift id).comp
        (FreeMonoid.map (FreeMonoid.lift (id : FreeMonoid X → FreeMonoid X))) =
          (FreeMonoid.lift id).comp (FreeMonoid.lift id)) w
  left_unit _ := by apply ConcreteCategory.hom_ext; intro _; rfl
  right_unit X := by
    apply ConcreteCategory.hom_ext; intro w; exact DFunLike.congr_fun
      (FreeMonoid.hom_eq fun _ ↦ rfl :
        (FreeMonoid.lift id).comp (FreeMonoid.map FreeMonoid.of) = MonoidHom.id (FreeMonoid X)) w

lemma mem_range_freeMonoid_map_val_iff {X : Type u} (s : Set X) (w : FreeMonoid X) :
    w ∈ Set.range (freeMonoidFunctor.map (↾(Subtype.val : s → X))) ↔ ∀ x ∈ w.toList, x ∈ s := by
  refine ⟨fun ⟨u, hu⟩ x hx ↦ ?_, fun h ↦
    ⟨FreeMonoid.ofList (w.toList.attach.map fun x ↦ ⟨x.1, h x.1 x.2⟩),
      FreeMonoid.ext (by simp [FreeMonoid.toList_map])⟩⟩
  rw [← hu] at hx; obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact y.2

/-- The free monoid functor `freeMonoidFunctor` is taut. -/
theorem isTaut_freeMonoidFunctor : IsTaut (freeMonoidFunctor : Type u ⥤ Type u) := by
  refine (isTaut_types_iff freeMonoidFunctor).2 ⟨fun _ _ _ hf _ _ h ↦ ?_, fun X Z f s ↦ ?_⟩
  · exact FreeMonoid.ext (List.map_injective_iff.2 hf (congrArg FreeMonoid.toList h))
  · refine Set.ext fun (w : FreeMonoid X) ↦ ?_
    change w ∈ Set.range (freeMonoidFunctor.map (↾(Subtype.val : f ⁻¹' s → X))) ↔
      FreeMonoid.map f w ∈ Set.range (freeMonoidFunctor.map (↾(Subtype.val : s → Z)))
    rw [mem_range_freeMonoid_map_val_iff, mem_range_freeMonoid_map_val_iff]; simp

instance instIsTautFreeMonoidFunctor : IsTaut (freeMonoidFunctor : Type u ⥤ Type u) :=
  isTaut_freeMonoidFunctor

theorem isTautNatTrans_freeMonoidMonad_η :
    IsTautNatTrans (freeMonoidMonad : CategoryTheory.Monad (Type u)).η := by
  exact isTautNatTrans_unit_types _ isTaut_freeMonoidFunctor fun s x ↦ by
    change x ∈ s ↔ FreeMonoid.of x ∈ Set.range (freeMonoidFunctor.map (↾(Subtype.val : s → _)))
    rw [mem_range_freeMonoid_map_val_iff]; simp

theorem isTautNatTrans_freeMonoidMonad_μ :
    IsTautNatTrans (freeMonoidMonad : CategoryTheory.Monad (Type u)).μ := by
  have : IsTaut (freeMonoidMonad : CategoryTheory.Monad (Type u)).toFunctor :=
    isTaut_freeMonoidFunctor
  rw [isTautNatTrans_types_iff_of_preservesMonomorphisms]
  intro Y s; refine Set.ext fun (w : FreeMonoid (FreeMonoid Y)) ↦ ?_
  change w ∈ Set.range (FreeMonoid.map (FreeMonoid.map (Subtype.val : s → Y))) ↔
    FreeMonoid.lift id w ∈ Set.range (freeMonoidFunctor.map (↾(Subtype.val : s → Y)))
  rw [mem_range_freeMonoid_map_val_iff]
  have hL : w ∈ Set.range (FreeMonoid.map (FreeMonoid.map (Subtype.val : s → Y))) ↔
      ∀ u ∈ w.toList, ∀ x ∈ u.toList, x ∈ s := by
    refine ⟨fun ⟨v, hv⟩ u hu x hx ↦ ?_, fun h ↦ ?_⟩
    · rw [← hv] at hu; obtain ⟨u₀, _, rfl⟩ := List.mem_map.1 hu
      obtain ⟨x₀, _, rfl⟩ := List.mem_map.1 hx; exact x₀.2
    · have hu : ∀ u ∈ w.toList, ∃ u₀ : FreeMonoid ↥s, FreeMonoid.map Subtype.val u₀ = u :=
        fun u hu ↦ (mem_range_freeMonoid_map_val_iff s u).2 (h u hu)
      refine ⟨FreeMonoid.ofList (w.toList.attach.map fun u ↦ (hu u.1 u.2).choose), ?_⟩
      apply FreeMonoid.ext; rw [FreeMonoid.toList_map, FreeMonoid.toList_ofList, List.map_map]
      exact (List.map_congr_left (f := ⇑(FreeMonoid.map (Subtype.val : s → Y)) ∘
        fun u : { u // u ∈ w.toList } ↦ (hu u.1 u.2).choose) fun u _ ↦
          (hu u.1 u.2).choose_spec).trans (by simp)
  rw [hL]; refine ⟨fun h x hx ↦ ?_, fun h u hu x hx ↦ h x ?_⟩
  · rw [FreeMonoid.lift_apply, List.map_id, FreeMonoid.toList_prod, List.mem_flatten] at hx
    obtain ⟨_, hl, hxl⟩ := hx; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl; exact h u hu x hxl
  · rw [FreeMonoid.lift_apply, List.map_id, FreeMonoid.toList_prod, List.mem_flatten]
    exact ⟨u.toList, List.mem_map.2 ⟨u, hu, rfl⟩, hx⟩

/-- The free monoid monad `freeMonoidMonad` is a taut monad. -/
theorem isTautMonad_freeMonoidMonad :
    IsTautMonad (freeMonoidMonad : CategoryTheory.Monad (Type u)) :=
  ⟨isTaut_freeMonoidFunctor, isTautNatTrans_freeMonoidMonad_η, isTautNatTrans_freeMonoidMonad_μ⟩

/-- The free commutative monoid endofunctor `X ↦ Multiset X` on `Type u`. -/
def freeCommMonoidFunctor : Type u ⥤ Type u where
  obj X := Multiset X
  map f := ↾(Multiset.map f)
  map_id _ := by ext m; exact Multiset.map_id m
  map_comp f g := by ext m; exact (Multiset.map_map g f m).symm

lemma freeCommMonoidFunctor_obj (X : Type u) : freeCommMonoidFunctor.obj X = Multiset X := rfl

@[simp] lemma freeCommMonoidFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (m : Multiset X) :
    (freeCommMonoidFunctor.map f : Multiset X ⟶ Multiset Y) m = Multiset.map f m := rfl

/-- The free commutative monoid monad on `Type u` via `Multiset`. -/
def freeCommMonoidMonad : CategoryTheory.Monad (Type u) where
  toFunctor := freeCommMonoidFunctor
  η := { app := fun _ ↦ ↾(fun x ↦ ({x} : Multiset _)), naturality := fun _ _ _ ↦ rfl }
  μ := { app := fun _ ↦ ↾Multiset.join
         naturality := fun _ _ f ↦ by ext S; exact (Multiset.map_join f S).symm }
  assoc _ := by
    apply ConcreteCategory.hom_ext; intro (S : Multiset (Multiset (Multiset _)))
    change Multiset.join (Multiset.map Multiset.join S) = Multiset.join (Multiset.join S)
    induction S using Multiset.induction with
    | empty => rfl
    | cons _ _ ih =>
      rw [Multiset.map_cons, Multiset.join_cons, Multiset.join_cons, Multiset.join_add, ih]
  left_unit _ := by ext m; exact Multiset.singleton_join m
  right_unit _ := by
    ext m; change Multiset.join (Multiset.map (fun x ↦ {x}) m) = m
    induction m using Multiset.induction with | empty => rfl | cons _ _ ih => simp [ih]

lemma mem_range_freeCommMonoid_map_val_iff {X : Type u} (s : Set X) (m : Multiset X) :
    m ∈ Set.range (freeCommMonoidFunctor.map (↾(Subtype.val : s → X))) ↔ ∀ x ∈ m, x ∈ s := by
  refine ⟨fun ⟨m₀, hm⟩ x hx ↦ ?_, fun h ↦ ⟨m.attach.map fun x ↦ ⟨x.1, h x.1 x.2⟩, ?_⟩⟩
  · rw [← hm] at hx; obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hx; exact y.2
  · change (m.attach.map fun x ↦ ⟨x.1, h x.1 x.2⟩).map Subtype.val = m
    rw [Multiset.map_map]; exact Multiset.attach_map_val m

/-- The free commutative monoid functor `freeCommMonoidFunctor` is taut. -/
theorem isTaut_freeCommMonoidFunctor : IsTaut (freeCommMonoidFunctor : Type u ⥤ Type u) := by
  refine (isTaut_types_iff freeCommMonoidFunctor).2 ⟨fun _ _ _ hf ↦ Multiset.map_injective hf,
    fun X Z f s ↦ Set.ext fun (m : Multiset X) ↦ ?_⟩
  change m ∈ Set.range (freeCommMonoidFunctor.map (↾(Subtype.val : f ⁻¹' s → X))) ↔
    Multiset.map f m ∈ Set.range (freeCommMonoidFunctor.map (↾(Subtype.val : s → Z)))
  rw [mem_range_freeCommMonoid_map_val_iff, mem_range_freeCommMonoid_map_val_iff]; simp

instance instIsTautFreeCommMonoidFunctor : IsTaut (freeCommMonoidFunctor : Type u ⥤ Type u) :=
  isTaut_freeCommMonoidFunctor

theorem isTautNatTrans_freeCommMonoidMonad_η :
    IsTautNatTrans (freeCommMonoidMonad : CategoryTheory.Monad (Type u)).η := by
  exact isTautNatTrans_unit_types _ isTaut_freeCommMonoidFunctor fun s x ↦ by
    change x ∈ s ↔
      ({x} : Multiset _) ∈ Set.range (freeCommMonoidFunctor.map (↾(Subtype.val : s → _)))
    rw [mem_range_freeCommMonoid_map_val_iff]; simp

theorem isTautNatTrans_freeCommMonoidMonad_μ :
    IsTautNatTrans (freeCommMonoidMonad : CategoryTheory.Monad (Type u)).μ := by
  have : IsTaut (freeCommMonoidMonad : CategoryTheory.Monad (Type u)).toFunctor :=
    isTaut_freeCommMonoidFunctor
  rw [isTautNatTrans_types_iff_of_preservesMonomorphisms]
  intro Y s; refine Set.ext fun (S : Multiset (Multiset Y)) ↦ ?_
  change S ∈ Set.range (Multiset.map (Multiset.map (Subtype.val : s → Y))) ↔
    Multiset.join S ∈ Set.range (freeCommMonoidFunctor.map (↾(Subtype.val : s → Y)))
  rw [mem_range_freeCommMonoid_map_val_iff]; constructor
  · rintro ⟨T, rfl⟩ x hx; obtain ⟨m, hm, hxm⟩ := Multiset.mem_join.1 hx
    obtain ⟨m₀, _, rfl⟩ := Multiset.mem_map.1 hm
    obtain ⟨x₀, _, rfl⟩ := Multiset.mem_map.1 hxm; exact x₀.2
  · intro h
    have hm : ∀ m ∈ S, ∃ m₀ : Multiset ↥s, Multiset.map Subtype.val m₀ = m :=
      fun m hm ↦ (mem_range_freeCommMonoid_map_val_iff s m).2 fun x hx ↦
        h x (Multiset.mem_join.2 ⟨m, hm, hx⟩)
    refine ⟨S.attach.map fun m ↦ (hm m.1 m.2).choose, ?_⟩
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun m _ ↦ (hm m.1 m.2).choose_spec).trans
      (Multiset.attach_map_val S)

/-- The free commutative monoid monad `freeCommMonoidMonad` is a taut monad. -/
theorem isTautMonad_freeCommMonoidMonad :
    IsTautMonad (freeCommMonoidMonad : CategoryTheory.Monad (Type u)) :=
  ⟨isTaut_freeCommMonoidFunctor, isTautNatTrans_freeCommMonoidMonad_η,
    isTautNatTrans_freeCommMonoidMonad_μ⟩

private lemma isPullback_empty_bool_punit :
    IsPullback (↾(fun x : ULift.{u} Empty ↦ x.down.elim) : ULift.{u} Empty ⟶ ULift.{u} Bool)
      (↾(fun x : ULift.{u} Empty ↦ x.down.elim) : ULift.{u} Empty ⟶ PUnit.{u + 1})
      (↾(fun _ : ULift.{u} Bool ↦ ULift.up true))
      (↾(fun _ : PUnit.{u + 1} ↦ ULift.up false)) :=
  (Types.isPullback_iff _ _ _ _).2
    ⟨by ext x; exact x.down.elim, fun x ↦ x.down.elim,
      fun _ _ h ↦ False.elim (Bool.false_ne_true (congrArg ULift.down h).symm)⟩

private lemma mono_punit_false :
    Mono (↾(fun _ : PUnit.{u + 1} ↦ ULift.up false)) :=
  (ofHom_mono_iff_injective _).2 fun _ _ _ ↦ Subsingleton.elim _ _

/-- The free abelian group endofunctor `X ↦ FreeAbelianGroup X` on `Type u`. -/
def freeAbelianGroupFunctor : Type u ⥤ Type u where
  obj X := FreeAbelianGroup X
  map f := ↾(FreeAbelianGroup.map f)
  map_id _ := by ext x; exact FreeAbelianGroup.map_id_apply x
  map_comp f g := by
    ext x; change FreeAbelianGroup.map (g ∘ f) x = _
    exact FreeAbelianGroup.map_comp_apply x

lemma freeAbelianGroupFunctor_obj (X : Type u) :
    freeAbelianGroupFunctor.obj X = FreeAbelianGroup X := rfl

@[simp] lemma freeAbelianGroupFunctor_map_apply {X Y : Type u} (f : X ⟶ Y)
    (x : FreeAbelianGroup X) :
    (freeAbelianGroupFunctor.map f : FreeAbelianGroup X ⟶ FreeAbelianGroup Y) x =
      FreeAbelianGroup.map f x := rfl

/-- The free abelian group monad on `Type u`. -/
def freeAbelianGroupMonad : CategoryTheory.Monad (Type u) where
  toFunctor := freeAbelianGroupFunctor
  η := { app := fun _ ↦ ↾FreeAbelianGroup.of, naturality := fun _ _ _ ↦ rfl }
  μ := { app := fun X ↦ ↾(FreeAbelianGroup.lift (id : FreeAbelianGroup X → FreeAbelianGroup X))
         naturality := fun {X Y} f ↦ by
           ext x; exact DFunLike.congr_fun (FreeAbelianGroup.lift_ext _ _ fun _ ↦ by simp :
             (FreeAbelianGroup.lift id).comp (FreeAbelianGroup.map (FreeAbelianGroup.map f)) =
               (FreeAbelianGroup.map f).comp (FreeAbelianGroup.lift id)) x }
  assoc X := by
    ext x; exact DFunLike.congr_fun (FreeAbelianGroup.lift_ext _ _ fun _ ↦ by simp :
      (FreeAbelianGroup.lift id).comp
        (FreeAbelianGroup.map (FreeAbelianGroup.lift (id : FreeAbelianGroup X → _))) =
          (FreeAbelianGroup.lift id).comp (FreeAbelianGroup.lift id)) x
  left_unit X := by
    ext (x : FreeAbelianGroup X)
    change FreeAbelianGroup.lift id (FreeAbelianGroup.of x) = x; simp
  right_unit X := by
    ext x; exact DFunLike.congr_fun (FreeAbelianGroup.lift_ext _ _ fun _ ↦ by simp :
      (FreeAbelianGroup.lift id).comp (FreeAbelianGroup.map FreeAbelianGroup.of) =
        AddMonoidHom.id (FreeAbelianGroup X)) x

/-- The free abelian group functor `freeAbelianGroupFunctor` is not taut. -/
theorem not_isTaut_freeAbelianGroupFunctor :
    ¬ IsTaut (freeAbelianGroupFunctor : Type u ⥤ Type u) := by
  intro ht
  have := @mono_punit_false.{u}
  have hFpb := IsTaut.map_isPullback (F := freeAbelianGroupFunctor) isPullback_empty_bool_punit
  let z : FreeAbelianGroup (ULift.{u} Bool) :=
    FreeAbelianGroup.of (ULift.up true) - FreeAbelianGroup.of (ULift.up false)
  have hz0 : FreeAbelianGroup.map (fun _ : ULift.{u} Bool ↦ ULift.up true) z =
      FreeAbelianGroup.map (fun _ ↦ ULift.up false) (0 : FreeAbelianGroup PUnit.{u + 1}) := by
    simp [z]
  obtain ⟨w, hw, _⟩ := Types.exists_of_isPullback hFpb z (0 : FreeAbelianGroup PUnit.{u + 1}) hz0
  have hEmpty : ∀ a : FreeAbelianGroup (ULift.{u} Empty), a = 0 := fun a ↦ by
    induction a using FreeAbelianGroup.induction_on with
    | zero => rfl | of x => exact x.down.elim
    | neg x _ => exact x.down.elim | add _ _ ha hb => rw [ha, hb, add_zero]
  have hzEq : z = 0 := hw.symm.trans
    (by change FreeAbelianGroup.map _ w = 0; rw [hEmpty w, map_zero])
  let φ : FreeAbelianGroup (ULift.{u} Bool) →+ ℤ :=
    FreeAbelianGroup.lift fun b ↦ if b.down then (1 : ℤ) else 0
  exact one_ne_zero ((by simp [φ, z] : φ z = 1).symm.trans (by rw [hzEq, map_zero]))

theorem not_isTautMonad_freeAbelianGroupMonad :
    ¬ IsTautMonad (freeAbelianGroupMonad : CategoryTheory.Monad (Type u)) :=
  fun h ↦ not_isTaut_freeAbelianGroupFunctor h.isTaut

/-- The free group endofunctor `X ↦ FreeGroup X` on `Type u`. -/
def freeGroupFunctor : Type u ⥤ Type u where
  obj X := FreeGroup X
  map f := ↾(FreeGroup.map f)
  map_id _ := by ext x; exact FreeGroup.map.id x
  map_comp f g := by ext x; exact (FreeGroup.map.comp f g x).symm

lemma freeGroupFunctor_obj (X : Type u) : freeGroupFunctor.obj X = FreeGroup X := rfl

@[simp] lemma freeGroupFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (x : FreeGroup X) :
    (freeGroupFunctor.map f : FreeGroup X ⟶ FreeGroup Y) x = FreeGroup.map f x := rfl

/-- The free group monad on `Type u`. -/
def freeGroupMonad : CategoryTheory.Monad (Type u) where
  toFunctor := freeGroupFunctor
  η := { app := fun _ ↦ ↾FreeGroup.of, naturality := fun _ _ _ ↦ rfl }
  μ := { app := fun X ↦ ↾(FreeGroup.lift (id : FreeGroup X → FreeGroup X))
         naturality := fun {X Y} f ↦ by
           ext x; exact DFunLike.congr_fun (FreeGroup.ext_hom
             ((FreeGroup.lift id).comp (FreeGroup.map (FreeGroup.map f)))
             ((FreeGroup.map f).comp (FreeGroup.lift id)) fun _ ↦ by simp) x }
  assoc X := by
    ext x; exact DFunLike.congr_fun (FreeGroup.ext_hom
      ((FreeGroup.lift id).comp (FreeGroup.map (FreeGroup.lift (id : FreeGroup X → _))))
      ((FreeGroup.lift id).comp (FreeGroup.lift id)) fun _ ↦ by simp) x
  left_unit X := by
    ext (x : FreeGroup X)
    change FreeGroup.lift id (FreeGroup.of x) = x; simp
  right_unit X := by
    ext x; exact DFunLike.congr_fun (FreeGroup.ext_hom
      ((FreeGroup.lift id).comp (FreeGroup.map FreeGroup.of))
      (MonoidHom.id (FreeGroup X)) fun _ ↦ by simp) x

/-- The free group functor `freeGroupFunctor` is not taut. -/
theorem not_isTaut_freeGroupFunctor : ¬ IsTaut (freeGroupFunctor : Type u ⥤ Type u) := by
  intro ht
  have := @mono_punit_false.{u}
  have hFpb := IsTaut.map_isPullback (F := freeGroupFunctor) isPullback_empty_bool_punit
  let z : FreeGroup (ULift.{u} Bool) :=
    FreeGroup.of (ULift.up true) * (FreeGroup.of (ULift.up false))⁻¹
  have hz1 : FreeGroup.map (fun _ : ULift.{u} Bool ↦ ULift.up true) z =
      FreeGroup.map (fun _ ↦ ULift.up false) (1 : FreeGroup PUnit.{u + 1}) := by simp [z]
  obtain ⟨w, hw, _⟩ := Types.exists_of_isPullback hFpb z (1 : FreeGroup PUnit.{u + 1}) hz1
  have hEmpty : ∀ a : FreeGroup (ULift.{u} Empty), a = 1 := fun a ↦ by
    induction a using FreeGroup.induction_on with
    | one => rfl | of x => exact x.down.elim
    | inv_of x _ => exact x.down.elim | mul _ _ hx hy => rw [hx, hy, mul_one]
  have hzEq : z = 1 := hw.symm.trans
    (by change FreeGroup.map _ w = 1; rw [hEmpty w, map_one])
  let φ : FreeGroup (ULift.{u} Bool) →* Multiplicative ℤ :=
    FreeGroup.lift fun b ↦ if b.down then Multiplicative.ofAdd (1 : ℤ) else 1
  have hφz : φ z = Multiplicative.ofAdd (1 : ℤ) := by simp [φ, z]
  rw [hzEq, map_one] at hφz
  exact one_ne_zero (congrArg (Multiplicative.toAdd : Multiplicative ℤ → ℤ) hφz.symm)

theorem not_isTautMonad_freeGroupMonad :
    ¬ IsTautMonad (freeGroupMonad : CategoryTheory.Monad (Type u)) :=
  fun h ↦ not_isTaut_freeGroupFunctor h.isTaut

end FreeMonoidsAndGroups

section CovariantPowerset

/-- The covariant powerset endofunctor `X ↦ Set X` on `Type u`. -/
def covariantPowersetFunctor : Type u ⥤ Type u where
  obj X := Set X
  map f := ↾(Set.image f)
  map_id _ := by ext (s : Set _) x; simp
  map_comp _ _ := by ext (s : Set _) x; simp

lemma covariantPowersetFunctor_obj (X : Type u) : covariantPowersetFunctor.obj X = Set X := rfl

@[simp] lemma covariantPowersetFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (s : Set X) :
    (covariantPowersetFunctor.map f : Set X ⟶ Set Y) s = f '' s := rfl

/-- The covariant powerset monad on `Type u`, with unit `singleton` and multiplication
`sUnion`. -/
def covariantPowersetMonad : CategoryTheory.Monad (Type u) where
  toFunctor := covariantPowersetFunctor
  η := { app := fun _ ↦ ↾(fun x ↦ ({x} : Set _)), naturality := fun _ _ f ↦ by
           ext x; change ({f x} : Set _) = f '' ({x} : Set _); simp }
  μ := { app := fun _ ↦ ↾Set.sUnion,
         naturality := fun _ _ _ ↦ by ext (S : Set (Set _)); exact Set.image_sUnion.symm }
  assoc _ := by
    ext (S : Set (Set (Set _)))
    change Set.sUnion (Set.sUnion '' S) = Set.sUnion (Set.sUnion S); ext x; simp; aesop
  left_unit _ := by ext (s : Set _); change Set.sUnion ({s} : Set (Set _)) = s; simp
  right_unit _ := by
    ext (s : Set _); change Set.sUnion ((fun x ↦ ({x} : Set _)) '' s) = s; ext x; simp

lemma mem_range_covariantPowerset_map_val_iff {X : Type u} (s u : Set X) :
    u ∈ Set.range (covariantPowersetFunctor.map (↾(Subtype.val : s → X))) ↔ u ⊆ s := by
  refine ⟨fun ⟨v, hv⟩ x hx ↦ ?_, fun hus ↦ ⟨Subtype.val ⁻¹' u, ?_⟩⟩
  · rw [← hv] at hx; obtain ⟨y, _, rfl⟩ := hx; exact y.2
  · change Subtype.val '' (Subtype.val ⁻¹' u) = u
    rwa [Set.image_preimage_eq_iff, Subtype.range_coe]

/-- The covariant powerset functor `covariantPowersetFunctor` is taut. -/
theorem isTaut_covariantPowersetFunctor :
    IsTaut (covariantPowersetFunctor : Type u ⥤ Type u) := by
  refine (isTaut_types_iff covariantPowersetFunctor).2
    ⟨fun _ _ _ hf _ _ h ↦ Set.image_injective.mpr hf h, fun X Z f s ↦ ?_⟩
  refine Set.ext fun (u : Set X) ↦ ?_
  change u ∈ Set.range (covariantPowersetFunctor.map (↾(Subtype.val : f ⁻¹' s → X))) ↔
    f '' u ∈ Set.range (covariantPowersetFunctor.map (↾(Subtype.val : s → Z)))
  rw [mem_range_covariantPowerset_map_val_iff, mem_range_covariantPowerset_map_val_iff,
    Set.image_subset_iff]

instance instIsTautCovariantPowersetFunctor :
    IsTaut (covariantPowersetFunctor : Type u ⥤ Type u) := isTaut_covariantPowersetFunctor

theorem isTautNatTrans_covariantPowersetMonad_η :
    IsTautNatTrans (covariantPowersetMonad : CategoryTheory.Monad (Type u)).η := by
  exact isTautNatTrans_unit_types _ isTaut_covariantPowersetFunctor fun s x ↦ by
    change x ∈ s ↔
      ({x} : Set _) ∈ Set.range (covariantPowersetFunctor.map (↾(Subtype.val : s → _)))
    rw [mem_range_covariantPowerset_map_val_iff]; simp

theorem isTautNatTrans_covariantPowersetMonad_μ :
    IsTautNatTrans (covariantPowersetMonad : CategoryTheory.Monad (Type u)).μ := by
  have : IsTaut (covariantPowersetMonad : CategoryTheory.Monad (Type u)).toFunctor :=
    isTaut_covariantPowersetFunctor
  rw [isTautNatTrans_types_iff_of_preservesMonomorphisms]
  intro Y s; refine Set.ext fun (S : Set (Set Y)) ↦ ?_
  change S ∈ Set.range (Set.image (Set.image (Subtype.val : s → Y))) ↔
    ⋃₀ S ∈ Set.range (covariantPowersetFunctor.map (↾(Subtype.val : s → Y)))
  rw [mem_range_covariantPowerset_map_val_iff, Set.sUnion_subset_iff]; constructor
  · rintro ⟨T, rfl⟩ u hu; obtain ⟨v, _, rfl⟩ := hu
    exact Set.image_subset_iff.2 fun x _ ↦ x.2
  · intro h; refine ⟨{ v : Set ↥s | (Subtype.val : s → Y) '' v ∈ S }, ?_⟩
    ext u; refine ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ hv, fun huS ↦ ?_⟩
    have himg : (Subtype.val : s → Y) '' ((Subtype.val : s → Y) ⁻¹' u) = u := by
      rw [Set.image_preimage_eq_iff, Subtype.range_coe]; exact h u huS
    exact ⟨(Subtype.val : s → Y) ⁻¹' u, by dsimp; rwa [himg], himg⟩

/-- The covariant powerset monad `covariantPowersetMonad` is a taut monad. -/
theorem isTautMonad_covariantPowersetMonad :
    IsTautMonad (covariantPowersetMonad : CategoryTheory.Monad (Type u)) :=
  ⟨isTaut_covariantPowersetFunctor, isTautNatTrans_covariantPowersetMonad_η,
    isTautNatTrans_covariantPowersetMonad_μ⟩

/-- For finite sets `M, N` with `2 < card M` and `2 < card N`, `covariantPowersetFunctor` does
not map the product pullback square `M × N → M, N → PUnit` to a pullback square. -/
theorem not_isPullback_covariantPowersetFunctor_prod (M N : Type u) [Fintype M] [Fintype N]
    (hM : 2 < Fintype.card M) (hN : 2 < Fintype.card N) :
    ¬ IsPullback (covariantPowersetFunctor.map (↾(Prod.fst : M × N → M)))
      (covariantPowersetFunctor.map (↾(Prod.snd : M × N → N)))
      (covariantPowersetFunctor.map (↾(fun _ : M ↦ PUnit.unit)))
      (covariantPowersetFunctor.map (↾(fun _ : N ↦ PUnit.unit))) := by
  classical
  intro hpb
  let ι : Set (M × N) → Set M × Set N := fun S ↦ (Prod.fst '' S, Prod.snd '' S)
  have hcard : Fintype.card (Set (M × N)) ≤ Fintype.card (Set M × Set N) :=
    Fintype.card_le_of_injective ι fun _ _ h ↦
      Types.ext_of_isPullback hpb (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [Fintype.card_set, Fintype.card_prod, Fintype.card_prod, Fintype.card_set,
    Fintype.card_set, ← pow_add] at hcard
  have hle := (Nat.pow_le_pow_iff_right (a := 2) (by norm_num)).1 hcard
  have h1 := Nat.mul_le_mul_right (Fintype.card N) hM
  have h2 := Nat.mul_le_mul_left (Fintype.card M) hN; omega

/-- The covariant powerset functor `covariantPowersetFunctor` does not preserve pullbacks. -/
theorem not_preservesPullbacks_covariantPowersetFunctor :
    ¬ PreservesLimitsOfShape WalkingCospan (covariantPowersetFunctor : Type u ⥤ Type u) := by
  intro _
  let M := ULift.{u} (Fin 3); let N := ULift.{u} (Fin 3)
  have hpb : IsPullback (↾(Prod.fst : M × N → M)) (↾(Prod.snd : M × N → N))
      (↾(fun _ : M ↦ PUnit.unit)) (↾(fun _ : N ↦ PUnit.unit)) :=
    (Types.isPullback_iff _ _ _ _).2
      ⟨rfl, fun _ _ ⟨h₁, h₂⟩ ↦ Prod.ext h₁ h₂, fun x y _ ↦ ⟨(x, y), rfl, rfl⟩⟩
  exact not_isPullback_covariantPowersetFunctor_prod M N
    (by simp [M]) (by simp [N]) (hpb.map (covariantPowersetFunctor : Type u ⥤ Type u))

end CovariantPowerset

section DoubleDualization

/-- The double dualization endofunctor `X ↦ ((X → ULift Bool) → ULift Bool)` on `Type u`,
mapping a function `f : X → Y` to `Φ ↦ (Q ↦ Φ (Q ∘ f))`. -/
def doubleDualizationFunctor : Type u ⥤ Type u where
  obj X := (X → ULift.{u} Bool) → ULift.{u} Bool
  map f := ↾(fun Φ Q ↦ Φ (Q ∘ f))
  map_id _ := rfl
  map_comp _ _ := rfl

lemma doubleDualizationFunctor_obj (X : Type u) :
    doubleDualizationFunctor.obj X = ((X → ULift.{u} Bool) → ULift.{u} Bool) := rfl

@[simp] lemma doubleDualizationFunctor_map_apply {X Y : Type u} (f : X ⟶ Y)
    (Φ : (X → ULift.{u} Bool) → ULift.{u} Bool) (Q : Y → ULift.{u} Bool) :
    (doubleDualizationFunctor.map f :
      ((X → ULift.{u} Bool) → ULift.{u} Bool) ⟶ ((Y → ULift.{u} Bool) → ULift.{u} Bool)) Φ Q =
      Φ (Q ∘ f) := rfl

/-- The double dualization monad on `Type u`, with unit `x ↦ (Q ↦ Q x)` and multiplication
`Ψ ↦ (Q ↦ Ψ (Φ ↦ Φ Q))`. -/
def doubleDualizationMonad : CategoryTheory.Monad (Type u) where
  toFunctor := doubleDualizationFunctor
  η := { app := fun _ ↦ ↾(fun x Q ↦ Q x), naturality := fun _ _ _ ↦ rfl }
  μ := { app := fun _ ↦ ↾(fun Ψ Q ↦ Ψ (fun Φ ↦ Φ Q)), naturality := fun _ _ _ ↦ rfl }
  assoc _ := rfl
  left_unit _ := rfl
  right_unit _ := rfl

/-- Manes' double dualization functor `doubleDualizationFunctor` is not taut: pulling back
`ULift Empty ↪ PUnit` along `ULift Bool → PUnit` does not remain a pullback after applying
`doubleDualizationFunctor`. -/
theorem not_isTaut_doubleDualizationFunctor :
    ¬ IsTaut (doubleDualizationFunctor : Type u ⥤ Type u) := by
  intro ht
  let eB : ULift.{u} Empty ⟶ ULift.{u} Bool := ↾(fun x ↦ x.down.elim)
  let i : ULift.{u} Empty ⟶ PUnit.{u + 1} := ↾(fun x ↦ x.down.elim)
  let f : ULift.{u} Bool ⟶ PUnit.{u + 1} := ↾(fun _ ↦ PUnit.unit)
  have hi : Mono i := (ofHom_mono_iff_injective _).2 fun x ↦ x.down.elim
  have hpb : IsPullback eB (𝟙 (ULift.{u} Empty)) f i :=
    (Types.isPullback_iff _ _ _ _).2
      ⟨by ext x, fun x ↦ x.down.elim, fun _ y _ ↦ y.down.elim⟩
  have hFpb := IsTaut.map_isPullback (F := doubleDualizationFunctor) hpb
  let Φ : (ULift.{u} Bool → ULift.{u} Bool) → ULift.{u} Bool :=
    fun P ↦ ULift.up ((P (ULift.up true)).down == (P (ULift.up false)).down)
  let Ψ : (ULift.{u} Empty → ULift.{u} Bool) → ULift.{u} Bool := fun _ ↦ ULift.up true
  have hEq : doubleDualizationFunctor.map f Φ = doubleDualizationFunctor.map i Ψ := by
    funext Q
    exact congrArg ULift.up (beq_self_eq_true (Q PUnit.unit).down)
  obtain ⟨Θ, hΘ, _⟩ := Types.exists_of_isPullback hFpb Φ Ψ hEq
  have hconst : (fun _ : ULift.{u} Bool ↦ ULift.up true) ∘ eB = id ∘ eB := by
    funext x; exact x.down.elim
  have hΦeq : Φ (fun _ ↦ ULift.up true) = Φ id := by
    rw [← hΘ]
    exact congrArg Θ hconst
  exact Bool.false_ne_true (congrArg ULift.down hΦeq).symm

/-- The double dualization monad `doubleDualizationMonad` is not a taut monad. -/
theorem not_isTautMonad_doubleDualizationMonad :
    ¬ IsTautMonad (doubleDualizationMonad : CategoryTheory.Monad (Type u)) :=
  fun h ↦ not_isTaut_doubleDualizationFunctor h.isTaut

end DoubleDualization

end Papers.arxiv_2407_21129
