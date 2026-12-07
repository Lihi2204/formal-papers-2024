module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dagur Asgeirsson, "A formal
   characterization of discrete condensed objects", arXiv:2410.17847 (v3),
   https://arxiv.org/abs/2410.17847. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Generalities on Adjunctions, Initial and Final Functors, and Sheafification

This module formalizes the categorical and sheaf-theoretic preliminaries from Section 2.1 and
Section 2.3 of Dagur Asgeirsson, *"A formal characterization of discrete condensed objects"*
(`arXiv:2410.17847v3`).

We establish two general criteria for adjunctions (`L ⊣ R`): first, when `L` is fully faithful,
an object `X` lies in the essential image of `L` if and only if the counit component
`L.obj (R.obj X) ⟶ X` is an isomorphism; second, when `L ⋙ R` is abstractly naturally isomorphic
to the identity functor `𝟭 C`, transporting the induced monad along this isomorphism and exploiting
commutativity of endomorphisms of `𝟭 C` shows that the unit `adj.unit : 𝟭 C ⟶ L ⋙ R` is an
isomorphism, whence `L` is fully faithful. We then record the comma-category characterizations and
duality and (co)limit invariance properties of initial and final functors, followed by the
sheafification, sheaf-composition, and sheafification-preservation preliminaries and their concrete
realizations for sets and `R`-modules on large and essentially small sites.

All proofs hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2410.17847».mem_essImage_iff_isIso_counit_app`: for `adj : L ⊣ R` with `L` full
  and faithful, `L.essImage X ↔ IsIso (adj.counit.app X)`.
* `Papers.«arxiv-2410.17847».unitIsoOfCompIsoId` and
  `Papers.«arxiv-2410.17847».isIso_unit_of_compIsoId`: explicit natural isomorphism `𝟭 C ≅ L ⋙ R`
  with forward morphism `adj.unit` obtained from an abstract isomorphism `L ⋙ R ≅ 𝟭 C` by
  transporting the adjunction monad to `𝟭 C`.
* `Papers.«arxiv-2410.17847».fullyFaithfulOfCompIsoId`: full faithfulness of `L` when `L ⋙ R ≅ 𝟭 C`.
* `Papers.«arxiv-2410.17847».initial_iff_isConnected_costructuredArrow`,
  `Papers.«arxiv-2410.17847».final_iff_isConnected_structuredArrow`,
  `Papers.«arxiv-2410.17847».initial_iff_final_op`,
  `Papers.«arxiv-2410.17847».hasLimit_iff_of_initial`,
  `Papers.«arxiv-2410.17847».hasColimit_iff_of_final`: characterizations and limit/colimit
  invariance for initial and final functors.
* `Papers.«arxiv-2410.17847».sheafCompose_faithful`,
  `Papers.«arxiv-2410.17847».sheafCompose_full`,
  `Papers.«arxiv-2410.17847».sheafCompose_reflectsIsomorphisms`: faithfulness, fullness, and
  reflection of isomorphisms for `sheafCompose J U`.
* `Papers.«arxiv-2410.17847».preservesSheafification_iff_isIso_map`: characterization of
  `J.PreservesSheafification U` under weak sheafification in terms of morphisms inverted by
  `presheafToSheaf`.
* `Papers.«arxiv-2410.17847».preservesSheafificationNatTrans`,
  `Papers.«arxiv-2410.17847».isIso_preservesSheafificationNatTrans`, and
  `Papers.«arxiv-2410.17847».preservesSheafificationNatIso`: the comparison natural transformation
  `(whiskeringRight Cᵒᵖ A B).obj U ⋙ presheafToSheaf J B ⟶ presheafToSheaf J A ⋙ sheafCompose J U`
  and proof that it is an isomorphism when `J.PreservesSheafification U`.
* `Papers.«arxiv-2410.17847».hasSheafify_largeType`,
  `Papers.«arxiv-2410.17847».hasSheafify_largeModule`,
  `Papers.«arxiv-2410.17847».hasSheafify_smallType`,
  `Papers.«arxiv-2410.17847».hasSheafify_smallModule`,
  `Papers.«arxiv-2410.17847».hasSheafCompose_forget_largeModule`,
  `Papers.«arxiv-2410.17847».hasSheafCompose_forget_smallModule`,
  `Papers.«arxiv-2410.17847».preservesSheafification_forget_largeModule`,
  `Papers.«arxiv-2410.17847».preservesSheafification_forget_smallModule`: sheafification, sheaf
  composition, and preservation of sheafification for large and small sets and `R`-modules.

## Source correspondence

* `2a-generalities-adj.tex`:
  * `prop:adjunction-generality-1` ↔ `mem_essImage_iff_isIso_counit_app`,
    `mem_essImage_iff_isIso_counit_app_of_fullyFaithful`
  * `prop:adjunction-generality-2` ↔ `unitIsoOfCompIsoId`, `isIso_unit_of_compIsoId`
  * `cor:adjunction-generality` ↔ `fullyFaithfulOfCompIsoId`, `full_of_compIsoId`,
    `faithful_of_compIsoId`
  * `subsec:initial-final`, `def:initial-final` ↔ `initial_iff_isConnected_costructuredArrow`,
    `final_iff_isConnected_structuredArrow`
  * `prop:initial-final-op` ↔ `initial_iff_final_op`, `final_iff_initial_op`
  * `prop:initial-final-limit` ↔ `hasLimit_iff_of_initial`, `limitPre_isIso_of_initial`,
    `hasColimit_iff_of_final`, `colimitPre_isIso_of_final`
* `2c-sheafification.tex`:
  * `def:HasSheafify` ↔ `hasWeakSheafify_iff`, `hasSheafify_iff`
  * `def:SheafCompose` ↔ `hasSheafCompose_iff`, `sheafCompose_obj_val`, `sheafCompose_map_val`
  * `prop:reflectsIso_etc` ↔ `sheafCompose_faithful`, `sheafCompose_full`,
    `sheafCompose_reflectsIsomorphisms`
  * `def:PreservesSheafification` (and Footnote 2) ↔ `preservesSheafification_iff_isIso_map`
  * `const:preservesSheafification_diagram` ↔ `preservesSheafificationNatTrans`,
    `preservesSheafificationNatTrans_app_fac`,
    `preservesSheafificationNatTrans_eq_sheafComposeNatTrans`
  * `prop:preservesSheafification_diagram_iso` ↔ `isIso_preservesSheafificationNatTrans`,
    `preservesSheafificationNatIso`
  * `prop:hasSheafify_concrete` ↔ `hasSheafify_largeType`, `hasSheafify_largeModule`,
    `hasSheafify_smallType`, `hasSheafify_smallModule`
  * `prop:hasSheafCompose_concrete` ↔ `hasSheafCompose_forget_largeModule`,
    `hasSheafCompose_forget_smallModule`
  * `prop:preservesSheafification_concrete` ↔ `preservesSheafification_forget_largeModule`,
    `preservesSheafification_forget_smallModule`
-/

public section

namespace Papers.arxiv_2410_17847

open CategoryTheory Limits Functor GrothendieckTopology Opposite

universe u v₁ v₂ v₃ u₁ u₂ u₃

/-! ### Generalities on adjunctions -/

/-- Auxiliary lemma: if the left adjoint `L` in `adj : L ⊣ R` is full and faithful, then every
component `adj.unit.app Y : Y ⟶ R.obj (L.obj Y)` of the unit is an isomorphism, with inverse lifted
from `adj.counit.app (L.obj Y)` via full faithfulness and the triangle identities. -/
private theorem isIso_unit_app_of_full_faithful {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [L.Full] [L.Faithful] (Y : C) :
    IsIso (adj.unit.app Y) := by
  let r : R.obj (L.obj Y) ⟶ Y := L.preimage (adj.counit.app (L.obj Y))
  refine ⟨⟨r, ?_, ?_⟩⟩
  · apply L.map_injective
    rw [L.map_comp, L.map_preimage, adj.left_triangle_components Y, L.map_id]
    rfl
  · have hnat := adj.unit.naturality r
    dsimp at hnat
    rw [hnat, L.map_preimage, adj.right_triangle_components (L.obj Y)]
    rfl

/-- Let `adj : L ⊣ R` be an adjunction whose left adjoint `L` is full and faithful, and let `X` be
an object of the target category `D`. Then `X` lies in the essential image of `L` if and only if
the counit component `adj.counit.app X : L.obj (R.obj X) ⟶ X` is an isomorphism. -/
theorem mem_essImage_iff_isIso_counit_app {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [L.Full] [L.Faithful] (X : D) :
    L.essImage X ↔ IsIso (adj.counit.app X) := by
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    have hunit : IsIso (adj.unit.app Y) := isIso_unit_app_of_full_faithful adj Y
    let uIso : L.obj Y ≅ L.obj (R.obj (L.obj Y)) := L.mapIso (asIso (adj.unit.app Y))
    have hleft : uIso.hom ≫ adj.counit.app (L.obj Y) = 𝟙 (L.obj Y) :=
      adj.left_triangle_components Y
    have hcounitY : IsIso (adj.counit.app (L.obj Y)) := by
      refine ⟨⟨uIso.hom, ?_, hleft⟩⟩
      calc
        adj.counit.app (L.obj Y) ≫ uIso.hom
            = uIso.inv ≫ (uIso.hom ≫ adj.counit.app (L.obj Y)) ≫ uIso.hom := by simp
        _ = 𝟙 (L.obj (R.obj (L.obj Y))) := by rw [hleft, Category.id_comp, uIso.inv_hom_id]
    have hnat : L.map (R.map e.hom) ≫ adj.counit.app X = adj.counit.app (L.obj Y) ≫ e.hom :=
      adj.counit.naturality e.hom
    have hfac : adj.counit.app X =
        (L.mapIso (R.mapIso e)).inv ≫ adj.counit.app (L.obj Y) ≫ e.hom := by
      rw [← cancel_epi (L.mapIso (R.mapIso e)).hom]
      simp [hnat]
    rw [hfac]
    infer_instance
  · intro hIso
    exact ⟨R.obj X, ⟨asIso (adj.counit.app X)⟩⟩

/-- Variant of `mem_essImage_iff_isIso_counit_app` accepting a bundled `L.FullyFaithful`
structure rather than separate `Full` and `Faithful` typeclass instances. -/
theorem mem_essImage_iff_isIso_counit_app_of_fullyFaithful {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (hL : L.FullyFaithful) (X : D) :
    L.essImage X ↔ IsIso (adj.counit.app X) := by
  have : L.Full := hL.full
  have : L.Faithful := hL.faithful
  exact mem_essImage_iff_isIso_counit_app adj X

/-- Eckmann–Hilton commutativity of endomorphisms of the identity functor `𝟭 C`: any two natural
transformations `α β : 𝟭 C ⟶ 𝟭 C` commute componentwise. -/
private theorem id_natTrans_app_comm {C : Type u₁} [Category.{v₁} C]
    (α β : 𝟭 C ⟶ 𝟭 C) (X : C) :
    α.app X ≫ β.app X = β.app X ≫ α.app X :=
  (α.naturality (β.app X)).symm

/-- Given an adjunction `adj : L ⊣ R` and a natural isomorphism `i : L ⋙ R ≅ 𝟭 C`, transporting
the induced monad `adj.toMonad` along `i` yields a monad `(𝟭 C, η, μ)` on the identity functor
whose multiplication `μ` provides a two-sided inverse `i.hom ≫ μ` to `adj.unit`. This packages
`adj.unit` into an explicit natural isomorphism `𝟭 C ≅ L ⋙ R`. -/
@[expose] def unitIsoOfCompIsoId {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (i : L ⋙ R ≅ 𝟭 C) :
    𝟭 C ≅ L ⋙ R where
  hom := adj.unit
  inv :=
    { app := fun X => i.hom.app X ≫ (adj.toMonad.transport i).μ.app X
      naturality := fun {X Y} f => by
        have hi : (L ⋙ R).map f ≫ i.hom.app Y = i.hom.app X ≫ f := i.hom.naturality f
        have hμ := (adj.toMonad.transport i).μ.naturality f
        dsimp [Monad.transport, Adjunction.toMonad] at hi hμ ⊢
        rw [← Category.assoc, hi, Category.assoc, hμ, ← Category.assoc] }
  hom_inv_id := by
    ext X
    have hright := (adj.toMonad.transport i).right_unit X
    dsimp [Monad.transport, Adjunction.toMonad] at hright ⊢
    rw [Category.assoc] at hright
    exact hright
  inv_hom_id := by
    ext X
    have hμnat :=
      (adj.toMonad.transport i).μ.naturality ((adj.toMonad.transport i).η.app X)
    have hright := (adj.toMonad.transport i).right_unit X
    dsimp [Monad.transport, Adjunction.toMonad] at hμnat hright ⊢
    rw [Category.assoc] at hright
    rw [← cancel_mono (i.hom.app X)]
    dsimp
    simp only [Category.id_comp, Category.assoc]
    have hcomm :
        (i.inv ◫ i.inv).app X ≫ R.map (adj.counit.app (L.obj X)) ≫
          i.hom.app X ≫ adj.unit.app X ≫ i.hom.app X =
        adj.unit.app X ≫ i.hom.app X ≫ (i.inv ◫ i.inv).app X ≫
          R.map (adj.counit.app (L.obj X)) ≫ i.hom.app X := by
      simpa only [Category.assoc] using hμnat.symm
    rw [hcomm, hright, Category.comp_id]

/-- Unapplied characterization of `unitIsoOfCompIsoId`. -/
theorem unitIsoOfCompIsoId_def {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (i : L ⋙ R ≅ 𝟭 C) :
    (unitIsoOfCompIsoId adj i).hom = adj.unit ∧
      ∀ X : C, (unitIsoOfCompIsoId adj i).inv.app X =
        i.hom.app X ≫ (adj.toMonad.transport i).μ.app X :=
  ⟨rfl, fun _ => rfl⟩

@[simp]
theorem unitIsoOfCompIsoId_hom {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (i : L ⋙ R ≅ 𝟭 C) :
    (unitIsoOfCompIsoId adj i).hom = adj.unit :=
  rfl

@[simp]
theorem unitIsoOfCompIsoId_inv_app {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (i : L ⋙ R ≅ 𝟭 C) (X : C) :
    (unitIsoOfCompIsoId adj i).inv.app X =
      i.hom.app X ≫ (adj.toMonad.transport i).μ.app X :=
  rfl

/-- If `adj : L ⊣ R` is an adjunction and there exists a natural isomorphism `L ⋙ R ≅ 𝟭 C`, then
the unit `adj.unit : 𝟭 C ⟶ L ⋙ R` is an isomorphism. -/
theorem isIso_unit_of_compIsoId {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (i : L ⋙ R ≅ 𝟭 C) :
    IsIso adj.unit := by
  rw [← unitIsoOfCompIsoId_hom adj i]
  infer_instance

/-- If `adj : L ⊣ R` is an adjunction and there exists a natural isomorphism `L ⋙ R ≅ 𝟭 C`, then
the left adjoint `L` is fully faithful. -/
@[expose] noncomputable def fullyFaithfulOfCompIsoId {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (i : L ⋙ R ≅ 𝟭 C) :
    L.FullyFaithful := by
  have : IsIso adj.unit := isIso_unit_of_compIsoId adj i
  exact adj.fullyFaithfulLOfIsIsoUnit

/-- Explicit preimage formula for `fullyFaithfulOfCompIsoId` via `adj.homEquiv` and the inverse of
`adj.unit`. -/
theorem fullyFaithfulOfCompIsoId_def {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (i : L ⋙ R ≅ 𝟭 C) :
    have : IsIso adj.unit := isIso_unit_of_compIsoId adj i
    fullyFaithfulOfCompIsoId adj i = adj.fullyFaithfulLOfIsIsoUnit :=
  rfl

/-- If `adj : L ⊣ R` is an adjunction and `L ⋙ R ≅ 𝟭 C`, then `L` is full. -/
theorem full_of_compIsoId {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (i : L ⋙ R ≅ 𝟭 C) :
    L.Full :=
  (fullyFaithfulOfCompIsoId adj i).full

/-- If `adj : L ⊣ R` is an adjunction and `L ⋙ R ≅ 𝟭 C`, then `L` is faithful. -/
theorem faithful_of_compIsoId {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (i : L ⋙ R ≅ 𝟭 C) :
    L.Faithful :=
  (fullyFaithfulOfCompIsoId adj i).faithful

/-! ### Initial and final functors -/

/-- A functor `F : C ⥤ D` is initial if and only if for every object `d : D`, the comma category
`CostructuredArrow F d` of morphisms `F.obj c ⟶ d` is connected. -/
theorem initial_iff_isConnected_costructuredArrow {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    Functor.Initial F ↔ ∀ d : D, IsConnected (CostructuredArrow F d) :=
  ⟨fun h d => h.out d, fun h => ⟨h⟩⟩

/-- A functor `F : C ⥤ D` is final if and only if for every object `d : D`, the comma category
`StructuredArrow d F` of morphisms `d ⟶ F.obj c` is connected. -/
theorem final_iff_isConnected_structuredArrow {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    Functor.Final F ↔ ∀ d : D, IsConnected (StructuredArrow d F) :=
  ⟨fun h d => h.out d, fun h => ⟨h⟩⟩

/-- A functor `F : C ⥤ D` is initial if and only if its opposite functor `F.op : Cᵒᵖ ⥤ Dᵒᵖ` is
final. -/
theorem initial_iff_final_op {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) :
    Functor.Initial F ↔ Functor.Final F.op :=
  ⟨fun _ => inferInstance, fun _ => Functor.initial_of_final_op F⟩

/-- A functor `F : C ⥤ D` is final if and only if its opposite functor `F.op : Cᵒᵖ ⥤ Dᵒᵖ` is
initial. -/
theorem final_iff_initial_op {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) :
    Functor.Final F ↔ Functor.Initial F.op :=
  ⟨fun _ => inferInstance, fun _ => Functor.final_of_initial_op F⟩

/-- If `F : C ⥤ D` is an initial functor and `G : D ⥤ E` is any functor, then `G` has a limit if
and only if the composite `F ⋙ G` has a limit. -/
theorem hasLimit_iff_of_initial {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] (F : C ⥤ D) [Functor.Initial F] (G : D ⥤ E) :
    HasLimit G ↔ HasLimit (F ⋙ G) :=
  (Functor.Initial.hasLimit_comp_iff (G := G) F).symm

/-- If `F : C ⥤ D` is an initial functor and `G : D ⥤ E` has a limit, then the canonical comparison
morphism `limit.pre G F : limit G ⟶ limit (F ⋙ G)` is an isomorphism. -/
theorem limitPre_isIso_of_initial {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] (F : C ⥤ D) [Functor.Initial F] (G : D ⥤ E) [HasLimit G] :
    IsIso (limit.pre G F) :=
  inferInstance

/-- If `F : C ⥤ D` is a final functor and `G : D ⥤ E` is any functor, then `G` has a colimit if
and only if the composite `F ⋙ G` has a colimit. -/
theorem hasColimit_iff_of_final {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] (F : C ⥤ D) [Functor.Final F] (G : D ⥤ E) :
    HasColimit G ↔ HasColimit (F ⋙ G) :=
  ⟨fun _ => inferInstance, fun _ => Functor.Final.hasColimit_of_comp F⟩

/-- If `F : C ⥤ D` is a final functor and `G : D ⥤ E` has a colimit, then the canonical comparison
morphism `colimit.pre G F : colimit (F ⋙ G) ⟶ colimit G` is an isomorphism. -/
theorem colimitPre_isIso_of_final {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] (F : C ⥤ D) [Functor.Final F] (G : D ⥤ E) [HasColimit G] :
    IsIso (colimit.pre G F) :=
  inferInstance

/-! ### Sheafification, sheaf composition, and preservation of sheafification -/

/-- A category `A` has weak sheafification with respect to a Grothendieck topology `J` on `C` if
and only if the sheaf inclusion functor `sheafToPresheaf J A : Sheaf J A ⥤ (Cᵒᵖ ⥤ A)` admits a
left adjoint. -/
theorem hasWeakSheafify_iff {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
    (A : Type u₂) [Category.{v₂} A] :
    HasWeakSheafify J A ↔ (sheafToPresheaf J A).IsRightAdjoint :=
  Iff.rfl

/-- A category `A` has sheafification with respect to `J` if and only if it has weak
sheafification and the sheafification functor `presheafToSheaf J A` preserves finite limits. -/
theorem hasSheafify_iff {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
    (A : Type u₂) [Category.{v₂} A] :
    HasSheafify J A ↔ ∃ (_ : HasWeakSheafify J A), PreservesFiniteLimits (presheafToSheaf J A) := by
  constructor
  · intro _
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨_, _⟩
    exact HasSheafify.mk' J A (sheafificationAdjunction J A)

/-- A functor `U : A ⥤ B` has sheaf composition with respect to `J` if and only if for every
`A`-valued `J`-sheaf `F`, the postcomposed presheaf `F.obj ⋙ U` is a `J`-sheaf. -/
theorem hasSheafCompose_iff {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
    {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B] (U : A ⥤ B) :
    J.HasSheafCompose U ↔ ∀ F : Sheaf J A, Presheaf.IsSheaf J (F.obj ⋙ U) :=
  ⟨fun _ F => HasSheafCompose.isSheaf F.obj F.property, fun h => ⟨fun P hP => h ⟨P, hP⟩⟩⟩

/-- Underlying presheaf of `(sheafCompose J U).obj F`. -/
theorem sheafCompose_obj_val {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
    {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B] (U : A ⥤ B)
    [J.HasSheafCompose U] (F : Sheaf J A) :
    ((sheafCompose J U).obj F).obj = F.obj ⋙ U :=
  rfl

/-- Underlying presheaf morphism of `(sheafCompose J U).map f`. -/
theorem sheafCompose_map_val {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
    {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B] (U : A ⥤ B)
    [J.HasSheafCompose U] {F G : Sheaf J A} (f : F ⟶ G) :
    ((sheafCompose J U).map f).hom = whiskerRight f.hom U :=
  rfl

/-- If `U : A ⥤ B` has sheaf composition with respect to `J` and `U` is faithful, then the
associated sheaf composition functor `sheafCompose J U : Sheaf J A ⥤ Sheaf J B` is faithful. -/
theorem sheafCompose_faithful {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
    {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B] (U : A ⥤ B)
    [J.HasSheafCompose U] [U.Faithful] :
    (sheafCompose J U).Faithful where
  map_injective {F G} {f g} h := by
    apply Sheaf.hom_ext
    ext X
    apply U.map_injective
    have happ := congrArg (fun k : (sheafCompose J U).obj F ⟶ (sheafCompose J U).obj G =>
      k.hom.app X) h
    exact happ

/-- If `U : A ⥤ B` has sheaf composition with respect to `J` and `U` is full and faithful, then
the associated sheaf composition functor `sheafCompose J U : Sheaf J A ⥤ Sheaf J B` is full. -/
theorem sheafCompose_full {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
    {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B] (U : A ⥤ B)
    [J.HasSheafCompose U] [U.Full] [U.Faithful] :
    (sheafCompose J U).Full where
  map_surjective {F G} g := by
    let gApp : ∀ Z : Cᵒᵖ, U.obj (F.obj.obj Z) ⟶ U.obj (G.obj.obj Z) :=
      fun Z => g.hom.app Z
    refine ⟨⟨{
      app := fun X => U.preimage (gApp X)
      naturality := fun {X Y} φ => by
        apply U.map_injective
        rw [U.map_comp, U.map_preimage, U.map_comp, U.map_preimage]
        exact g.hom.naturality φ }⟩, ?_⟩
    apply Sheaf.hom_ext
    ext X
    exact U.map_preimage (gApp X)

/-- If `U : A ⥤ B` has sheaf composition with respect to `J` and `U` reflects isomorphisms, then
the associated sheaf composition functor `sheafCompose J U : Sheaf J A ⥤ Sheaf J B` reflects
isomorphisms. -/
theorem sheafCompose_reflectsIsomorphisms {C : Type u₁} [Category.{v₁} C]
    (J : GrothendieckTopology C) {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]
    (U : A ⥤ B) [J.HasSheafCompose U] [U.ReflectsIsomorphisms] :
    (sheafCompose J U).ReflectsIsomorphisms where
  reflects {F G} f hf := by
    have hmap : IsIso (whiskerRight f.hom U) :=
      inferInstanceAs (IsIso ((sheafToPresheaf J B).map ((sheafCompose J U).map f)))
    have happ : ∀ X : Cᵒᵖ, IsIso (f.hom.app X) := fun X => by
      have hUX : IsIso (U.map (f.hom.app X)) :=
        inferInstanceAs (IsIso ((whiskerRight f.hom U).app X))
      exact isIso_of_reflects_iso (f.hom.app X) U
    have hfh : IsIso f.hom := NatIso.isIso_of_isIso_app f.hom
    refine ⟨⟨⟨inv f.hom⟩, ?_, ?_⟩⟩
    · apply Sheaf.hom_ext
      exact IsIso.hom_inv_id f.hom
    · apply Sheaf.hom_ext
      exact IsIso.inv_hom_id f.hom

/-- Assuming `A` and `B` have weak sheafification with respect to `J`, a functor `U : A ⥤ B`
preserves sheafification if and only if for every presheaf morphism `φ : P₁ ⟶ P₂` in `Cᵒᵖ ⥤ A`
whose image under `presheafToSheaf J A` is an isomorphism, the whiskered morphism
`whiskerRight φ U : P₁ ⋙ U ⟶ P₂ ⋙ U` also becomes an isomorphism under `presheafToSheaf J B`. -/
theorem preservesSheafification_iff_isIso_map {C : Type u₁} [Category.{v₁} C]
    (J : GrothendieckTopology C) {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]
    (U : A ⥤ B) [HasWeakSheafify J A] [HasWeakSheafify J B] :
    J.PreservesSheafification U ↔
      ∀ {P₁ P₂ : Cᵒᵖ ⥤ A} (φ : P₁ ⟶ P₂),
        IsIso ((presheafToSheaf J A).map φ) →
          IsIso ((presheafToSheaf J B).map (whiskerRight φ U)) := by
  constructor
  · intro _ P₁ P₂ φ hφ
    rw [← J.W_iff] at hφ ⊢
    exact J.W_of_preservesSheafification U φ hφ
  · intro h
    refine ⟨fun P₁ P₂ φ hφ => ?_⟩
    change J.W (whiskerRight φ U)
    rw [J.W_iff] at hφ ⊢
    exact h φ hφ

/-- The comparison natural transformation
`(whiskeringRight Cᵒᵖ A B).obj U ⋙ presheafToSheaf J B ⟶ presheafToSheaf J A ⋙ sheafCompose J U`
associated to a functor `U : A ⥤ B` with `J.HasSheafCompose U` when `A` and `B` have weak
sheafification. Its component at `P : Cᵒᵖ ⥤ A` is adjoint to `U` whiskered with the unit of the
`A`-sheafification adjunction at `P`. -/
@[expose] noncomputable def preservesSheafificationNatTrans {C : Type u₁} [Category.{v₁} C]
    (J : GrothendieckTopology C) {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]
    (U : A ⥤ B) [HasWeakSheafify J A] [HasWeakSheafify J B] [J.HasSheafCompose U] :
    (whiskeringRight Cᵒᵖ A B).obj U ⋙ presheafToSheaf J B ⟶
      presheafToSheaf J A ⋙ sheafCompose J U where
  app P :=
    let uP : P ⋙ U ⟶ (sheafToPresheaf J B).obj
        ((sheafCompose J U).obj ((presheafToSheaf J A).obj P)) :=
      whiskerRight ((sheafificationAdjunction J A).unit.app P) U
    ((sheafificationAdjunction J B).homEquiv (P ⋙ U)
      ((sheafCompose J U).obj ((presheafToSheaf J A).obj P))).symm uP
  naturality {P Q} f := by
    let adjA := sheafificationAdjunction J A
    let adjB := sheafificationAdjunction J B
    let uP : P ⋙ U ⟶ (sheafToPresheaf J B).obj
        ((sheafCompose J U).obj ((presheafToSheaf J A).obj P)) :=
      whiskerRight (adjA.unit.app P) U
    let uQ : Q ⋙ U ⟶ (sheafToPresheaf J B).obj
        ((sheafCompose J U).obj ((presheafToSheaf J A).obj Q)) :=
      whiskerRight (adjA.unit.app Q) U
    apply (adjB.homEquiv (P ⋙ U)
      ((sheafCompose J U).obj ((presheafToSheaf J A).obj Q))).injective
    rw [adjB.homEquiv_unit, adjB.homEquiv_unit]
    change adjB.unit.app (P ⋙ U) ≫ (sheafToPresheaf J B).map
        ((presheafToSheaf J B).map (whiskerRight f U) ≫
          ((adjB.homEquiv (Q ⋙ U)
            ((sheafCompose J U).obj ((presheafToSheaf J A).obj Q))).symm uQ)) =
      adjB.unit.app (P ⋙ U) ≫ (sheafToPresheaf J B).map
        (((adjB.homEquiv (P ⋙ U)
            ((sheafCompose J U).obj ((presheafToSheaf J A).obj P))).symm uP) ≫
          (sheafCompose J U).map ((presheafToSheaf J A).map f))
    rw [Functor.map_comp, ← Category.assoc]
    have hnatB := adjB.unit.naturality (whiskerRight f U)
    dsimp only [Functor.comp_map, Functor.id_map] at hnatB
    rw [← hnatB, Category.assoc]
    have hQ : adjB.unit.app (Q ⋙ U) ≫
        (sheafToPresheaf J B).map ((adjB.homEquiv (Q ⋙ U)
          ((sheafCompose J U).obj ((presheafToSheaf J A).obj Q))).symm uQ) = uQ := by
      have h := (adjB.homEquiv (Q ⋙ U)
        ((sheafCompose J U).obj ((presheafToSheaf J A).obj Q))).apply_symm_apply uQ
      rw [adjB.homEquiv_unit] at h
      exact h
    have hP : adjB.unit.app (P ⋙ U) ≫
        (sheafToPresheaf J B).map ((adjB.homEquiv (P ⋙ U)
          ((sheafCompose J U).obj ((presheafToSheaf J A).obj P))).symm uP) = uP := by
      have h := (adjB.homEquiv (P ⋙ U)
        ((sheafCompose J U).obj ((presheafToSheaf J A).obj P))).apply_symm_apply uP
      rw [adjB.homEquiv_unit] at h
      exact h
    rw [hQ, Functor.map_comp, ← Category.assoc, hP]
    dsimp [uP, uQ]
    have hnatA := adjA.unit.naturality f
    dsimp [sheafToPresheaf] at hnatA
    simp only [← whiskerRight_comp, hnatA]

/-- Componentwise formula for `preservesSheafificationNatTrans`. -/
theorem preservesSheafificationNatTrans_def {C : Type u₁} [Category.{v₁} C]
    (J : GrothendieckTopology C) {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]
    (U : A ⥤ B) [HasWeakSheafify J A] [HasWeakSheafify J B] [J.HasSheafCompose U] (P : Cᵒᵖ ⥤ A) :
    (preservesSheafificationNatTrans J U).app P =
      ((sheafificationAdjunction J B).homEquiv (P ⋙ U)
        ((sheafCompose J U).obj ((presheafToSheaf J A).obj P))).symm
        (whiskerRight ((sheafificationAdjunction J A).unit.app P) U) :=
  rfl

/-- Defining adjunction-unit factorization of `preservesSheafificationNatTrans`. -/
@[reassoc]
theorem preservesSheafificationNatTrans_app_fac {C : Type u₁} [Category.{v₁} C]
    (J : GrothendieckTopology C) {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]
    (U : A ⥤ B) [HasWeakSheafify J A] [HasWeakSheafify J B] [J.HasSheafCompose U] (P : Cᵒᵖ ⥤ A) :
    (sheafificationAdjunction J B).unit.app (P ⋙ U) ≫
      (sheafToPresheaf J B).map ((preservesSheafificationNatTrans J U).app P) =
        whiskerRight ((sheafificationAdjunction J A).unit.app P) U := by
  let adjB := sheafificationAdjunction J B
  let uP : P ⋙ U ⟶ (sheafToPresheaf J B).obj
      ((sheafCompose J U).obj ((presheafToSheaf J A).obj P)) :=
    whiskerRight ((sheafificationAdjunction J A).unit.app P) U
  have h := (adjB.homEquiv (P ⋙ U)
    ((sheafCompose J U).obj ((presheafToSheaf J A).obj P))).apply_symm_apply uP
  rw [adjB.homEquiv_unit] at h
  exact h

/-- Uniqueness of the component of `preservesSheafificationNatTrans` at `P` determined by its
factorization against the sheafification unit. -/
theorem preservesSheafificationNatTrans_app_uniq {C : Type u₁} [Category.{v₁} C]
    (J : GrothendieckTopology C) {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]
    (U : A ⥤ B) [HasWeakSheafify J A] [HasWeakSheafify J B] [J.HasSheafCompose U] (P : Cᵒᵖ ⥤ A)
    (α : (presheafToSheaf J B).obj (P ⋙ U) ⟶
      (sheafCompose J U).obj ((presheafToSheaf J A).obj P))
    (hα : (sheafificationAdjunction J B).unit.app (P ⋙ U) ≫ (sheafToPresheaf J B).map α =
      whiskerRight ((sheafificationAdjunction J A).unit.app P) U) :
    α = (preservesSheafificationNatTrans J U).app P := by
  apply ((sheafificationAdjunction J B).homEquiv (P ⋙ U)
    ((sheafCompose J U).obj ((presheafToSheaf J A).obj P))).injective
  change (sheafificationAdjunction J B).unit.app (P ⋙ U) ≫ (sheafToPresheaf J B).map α =
    (sheafificationAdjunction J B).unit.app (P ⋙ U) ≫
      (sheafToPresheaf J B).map ((preservesSheafificationNatTrans J U).app P)
  rw [hα, preservesSheafificationNatTrans_app_fac]

/-- Agreement of `preservesSheafificationNatTrans` with
`CategoryTheory.sheafComposeNatTrans` specialized to the canonical sheafification adjunctions. -/
theorem preservesSheafificationNatTrans_eq_sheafComposeNatTrans {C : Type u₁} [Category.{v₁} C]
    (J : GrothendieckTopology C) {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]
    (U : A ⥤ B) [HasWeakSheafify J A] [HasWeakSheafify J B] [J.HasSheafCompose U] :
    preservesSheafificationNatTrans J U =
      CategoryTheory.sheafComposeNatTrans J U
        (sheafificationAdjunction J A) (sheafificationAdjunction J B) := by
  ext P : 2
  exact (preservesSheafificationNatTrans_app_uniq J U P _
    (CategoryTheory.sheafComposeNatTrans_fac J U
      (sheafificationAdjunction J A) (sheafificationAdjunction J B) P)).symm

/-- Auxiliary lemma: for any category `A` with weak sheafification, the unit component
`(sheafificationAdjunction J A).unit.app P` becomes an isomorphism after applying
`presheafToSheaf J A`. -/
private theorem isIso_presheafToSheaf_map_unit_app {C : Type u₁} [Category.{v₁} C]
    (J : GrothendieckTopology C) {A : Type u₂} [Category.{v₂} A] [HasWeakSheafify J A]
    (P : Cᵒᵖ ⥤ A) :
    IsIso ((presheafToSheaf J A).map ((sheafificationAdjunction J A).unit.app P)) := by
  let adjA := sheafificationAdjunction J A
  have htri : (presheafToSheaf J A).map (adjA.unit.app P) ≫
      adjA.counit.app ((presheafToSheaf J A).obj P) =
      𝟙 ((presheafToSheaf J A).obj P) :=
    adjA.left_triangle_components P
  have hcounit : IsIso (adjA.counit.app ((presheafToSheaf J A).obj P)) := inferInstance
  have hinv : (presheafToSheaf J A).map (adjA.unit.app P) =
      inv (adjA.counit.app ((presheafToSheaf J A).obj P)) := by
    rw [← cancel_mono (adjA.counit.app ((presheafToSheaf J A).obj P)), htri, IsIso.inv_hom_id]
    rfl
  rw [hinv]
  infer_instance

/-- If `U : A ⥤ B` has sheaf composition and preserves sheafification with respect to `J`, then
`preservesSheafificationNatTrans J U` is a natural isomorphism. -/
theorem isIso_preservesSheafificationNatTrans {C : Type u₁} [Category.{v₁} C]
    (J : GrothendieckTopology C) {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]
    (U : A ⥤ B) [HasWeakSheafify J A] [HasWeakSheafify J B] [J.HasSheafCompose U]
    [J.PreservesSheafification U] :
    IsIso (preservesSheafificationNatTrans J U) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro P
  let adjA := sheafificationAdjunction J A
  let adjB := sheafificationAdjunction J B
  let α := (preservesSheafificationNatTrans J U).app P
  have hunitA : IsIso ((presheafToSheaf J A).map (adjA.unit.app P)) :=
    isIso_presheafToSheaf_map_unit_app J P
  have hwhisk : IsIso ((presheafToSheaf J B).map (whiskerRight (adjA.unit.app P) U)) :=
    (preservesSheafification_iff_isIso_map J U).mp inferInstance (adjA.unit.app P) hunitA
  have hfacB : (presheafToSheaf J B).map (adjB.unit.app (P ⋙ U)) ≫
      (presheafToSheaf J B).map ((sheafToPresheaf J B).map α) =
      (presheafToSheaf J B).map (whiskerRight (adjA.unit.app P) U) := by
    rw [← Functor.map_comp, preservesSheafificationNatTrans_app_fac]
  have hunitB : IsIso ((presheafToSheaf J B).map (adjB.unit.app (P ⋙ U))) :=
    isIso_presheafToSheaf_map_unit_app J (P ⋙ U)
  have hRLα : IsIso ((presheafToSheaf J B).map ((sheafToPresheaf J B).map α)) := by
    have hcomp : IsIso ((presheafToSheaf J B).map (adjB.unit.app (P ⋙ U)) ≫
        (presheafToSheaf J B).map ((sheafToPresheaf J B).map α)) := by
      rwa [hfacB]
    exact IsIso.of_isIso_comp_left ((presheafToSheaf J B).map (adjB.unit.app (P ⋙ U)))
      ((presheafToSheaf J B).map ((sheafToPresheaf J B).map α))
  have hcounitnat : (presheafToSheaf J B).map ((sheafToPresheaf J B).map α) ≫
      adjB.counit.app ((sheafCompose J U).obj ((presheafToSheaf J A).obj P)) =
      adjB.counit.app ((presheafToSheaf J B).obj (P ⋙ U)) ≫ α :=
    adjB.counit.naturality α
  have hαeq : α =
      inv (adjB.counit.app ((presheafToSheaf J B).obj (P ⋙ U))) ≫
        (presheafToSheaf J B).map ((sheafToPresheaf J B).map α) ≫
          adjB.counit.app ((sheafCompose J U).obj ((presheafToSheaf J A).obj P)) := by
    rw [← cancel_epi (adjB.counit.app ((presheafToSheaf J B).obj (P ⋙ U))),
      IsIso.hom_inv_id_assoc, hcounitnat]
  change IsIso α
  rw [hαeq]
  infer_instance

/-- Bundled natural isomorphism
`(whiskeringRight Cᵒᵖ A B).obj U ⋙ presheafToSheaf J B ≅ presheafToSheaf J A ⋙ sheafCompose J U`
when `U : A ⥤ B` has sheaf composition and preserves sheafification with respect to `J`. -/
@[expose] noncomputable def preservesSheafificationNatIso {C : Type u₁} [Category.{v₁} C]
    (J : GrothendieckTopology C) {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]
    (U : A ⥤ B) [HasWeakSheafify J A] [HasWeakSheafify J B] [J.HasSheafCompose U]
    [J.PreservesSheafification U] :
    (whiskeringRight Cᵒᵖ A B).obj U ⋙ presheafToSheaf J B ≅
      presheafToSheaf J A ⋙ sheafCompose J U :=
  have : IsIso (preservesSheafificationNatTrans J U) :=
    isIso_preservesSheafificationNatTrans J U
  asIso (preservesSheafificationNatTrans J U)

/-- Unapplied characterization of `preservesSheafificationNatIso`. -/
theorem preservesSheafificationNatIso_def {C : Type u₁} [Category.{v₁} C]
    (J : GrothendieckTopology C) {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]
    (U : A ⥤ B) [HasWeakSheafify J A] [HasWeakSheafify J B] [J.HasSheafCompose U]
    [J.PreservesSheafification U] :
    (preservesSheafificationNatIso J U).hom = preservesSheafificationNatTrans J U :=
  rfl

@[simp]
theorem preservesSheafificationNatIso_hom {C : Type u₁} [Category.{v₁} C]
    (J : GrothendieckTopology C) {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]
    (U : A ⥤ B) [HasWeakSheafify J A] [HasWeakSheafify J B] [J.HasSheafCompose U]
    [J.PreservesSheafification U] :
    (preservesSheafificationNatIso J U).hom = preservesSheafificationNatTrans J U :=
  rfl

@[simp]
theorem preservesSheafificationNatIso_hom_app {C : Type u₁} [Category.{v₁} C]
    (J : GrothendieckTopology C) {A : Type u₂} [Category.{v₂} A] {B : Type u₃} [Category.{v₃} B]
    (U : A ⥤ B) [HasWeakSheafify J A] [HasWeakSheafify J B] [J.HasSheafCompose U]
    [J.PreservesSheafification U] (P : Cᵒᵖ ⥤ A) :
    (preservesSheafificationNatIso J U).hom.app P =
      (preservesSheafificationNatTrans J U).app P :=
  rfl

/-! ### Concrete sheafification, sheaf composition, and preservation of sheafification -/

/-- Let `C` be a large category equipped with a Grothendieck topology `J`. Then the category
`Type (u + 1)` of large sets has sheafification with respect to `J`. -/
theorem hasSheafify_largeType {C : Type (u + 1)} [LargeCategory C]
    (J : GrothendieckTopology C) :
    HasSheafify J (Type (u + 1)) :=
  inferInstance

/-- Let `C` be a large category equipped with a Grothendieck topology `J` and let `R` be a large
ring. Then `ModuleCat.{u + 1} R` has sheafification with respect to `J`. -/
theorem hasSheafify_largeModule {C : Type (u + 1)} [LargeCategory C]
    (J : GrothendieckTopology C) (R : Type (u + 1)) [Ring R] :
    HasSheafify J (ModuleCat.{u + 1} R) :=
  inferInstance

/-- Let `C` be an essentially small large category equipped with a Grothendieck topology `J`. Then
the category `Type u` of small sets has sheafification with respect to `J`. -/
theorem hasSheafify_smallType {C : Type (u + 1)} [LargeCategory C]
    (J : GrothendieckTopology C) [EssentiallySmall.{u} C] :
    HasSheafify J (Type u) :=
  hasSheafifyEssentiallySmallSite J (Type u)

/-- Let `C` be an essentially small large category equipped with a Grothendieck topology `J` and
let `R` be a small ring. Then `ModuleCat.{u} R` has sheafification with respect to `J`. -/
theorem hasSheafify_smallModule {C : Type (u + 1)} [LargeCategory C]
    (J : GrothendieckTopology C) [EssentiallySmall.{u} C] (R : Type u) [Ring R] :
    HasSheafify J (ModuleCat.{u} R) :=
  hasSheafifyEssentiallySmallSite J (ModuleCat.{u} R)

/-- Let `C` be a large category equipped with a Grothendieck topology `J` and let `R` be a large
ring. Then the forgetful functor `forget (ModuleCat.{u + 1} R) : ModuleCat.{u + 1} R ⥤ Type (u + 1)`
has sheaf composition with respect to `J`. -/
theorem hasSheafCompose_forget_largeModule {C : Type (u + 1)} [LargeCategory C]
    (J : GrothendieckTopology C) (R : Type (u + 1)) [Ring R] :
    J.HasSheafCompose (forget (ModuleCat.{u + 1} R)) :=
  inferInstance

/-- Let `C` be a large category equipped with a Grothendieck topology `J` and let `R` be a small
ring. Then `forget (ModuleCat.{u} R) : ModuleCat.{u} R ⥤ Type u` has sheaf composition with
respect to `J` (which applies in particular when `C` is essentially small). -/
theorem hasSheafCompose_forget_smallModule {C : Type (u + 1)} [LargeCategory C]
    (J : GrothendieckTopology C) (R : Type u) [Ring R] :
    J.HasSheafCompose (forget (ModuleCat.{u} R)) :=
  inferInstance

/-- Let `C` be a large category equipped with a Grothendieck topology `J` and let `R` be a large
ring. Then `forget (ModuleCat.{u + 1} R) : ModuleCat.{u + 1} R ⥤ Type (u + 1)` preserves
sheafification with respect to `J`. -/
theorem preservesSheafification_forget_largeModule {C : Type (u + 1)} [LargeCategory C]
    (J : GrothendieckTopology C) (R : Type (u + 1)) [Ring R] :
    J.PreservesSheafification (forget (ModuleCat.{u + 1} R)) :=
  inferInstance

/-- Let `C` be an essentially small large category equipped with a Grothendieck topology `J` and
let `R` be a small ring. Then `forget (ModuleCat.{u} R) : ModuleCat.{u} R ⥤ Type u` preserves
sheafification with respect to `J`. -/
theorem preservesSheafification_forget_smallModule {C : Type (u + 1)} [LargeCategory C]
    (J : GrothendieckTopology C) [EssentiallySmall.{u} C] (R : Type u) [Ring R] :
    J.PreservesSheafification (forget (ModuleCat.{u} R)) := by
  let K : GrothendieckTopology (SmallModel.{u} C) :=
    (equivSmallModel.{u} C).inverse.inducedTopology J
  have : K.PreservesSheafification (forget (ModuleCat.{u} R)) := inferInstance
  exact GrothendieckTopology.PreservesSheafification.transport
    (A := ModuleCat.{u} R) J K (equivSmallModel.{u} C).inverse (Type u)
    (forget (ModuleCat.{u} R))

end Papers.arxiv_2410_17847
