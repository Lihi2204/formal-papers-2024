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

public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Subfunctor.Image

import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Confluent Categories, Subfunctor Colimits, and Terminal Coproduct Decomposition

Formalization of confluent categories, colimit computation in `Type u`, inverse-image preservation
by `colim`, terminal-object connected component decomposition, and coproduct cancellation for
type-valued functors (`Section1.tex`, Section 1.3, lines 461–768
and 938–1075 of Robert Paré, *Taut functors and the difference operator*, `arXiv:2407.21129`).

## Main declarations

* **Confluent categories**:
  - `IsConfluent`, `isConfluent_def`,
    `isConfluent_iff`, `IsConfluent.of_equivalence`,
    `isConfluent_iff_of_equivalence`.
  - Positive instances and lemmas: `instIsConfluentDiscrete`,
    `isConfluent_of_groupoid`, `isConfluent_of_isFilteredOrEmpty`,
    `isConfluent_of_hasTerminal`, `isConfluent_walkingCospan`.
  - Non-confluent counterexamples: `not_isConfluent_walkingParallelPair`,
    `not_isConfluent_walkingSpan`, `not_isConfluent_walkingCospan_op`.
* **Colimits of type-valued functors over confluent categories**:
  - `IsConfluent.eqvGen_colimitTypeRel_iff`,
    `IsConfluent.ιColimitType_eq_iff`,
    `IsConfluent.isColimit_eq_iff`, `IsConfluent.colimit_eq_iff`.
  - `IsConfluent.injective_colimMap_subfunctor_ι`,
    `IsConfluent.injective_colimitMap_subfunctor_ι`,
    `IsConfluent.mono_colim_map_subfunctor_ι`,
    `IsConfluent.mem_range_colimMap_subfunctor_iff`,
    `IsConfluent.colimitSubfunctorEquiv`.
* **Characterization of inverse-image preservation**:
  - `isPullback_subfunctor_preimage`,
    `IsConfluent.preserves_inverseImage_colim`,
    `isConfluent_iff_colim_preserves_inverseImage`.
* **Connected components and coproduct decomposition via a terminal object**:
  - `terminalCocone`, `isColimitTerminalCocone`,
    `colimitTypeEquivTerminal`, `colimitIsoTerminal`.
  - `IsConnectedTypes`, `isConnectedTypes_def`,
    `isConnectedTypes_iff`,
    `isConnectedTypes_iff_nonempty_unique_terminal`,
    `isConnectedTypes_iff_terminal`,
    `isConnectedTypes_iff_indecomposable`.
  - `fiberSubfunctor`, `fiberSubfunctor_obj`,
    `mem_fiberSubfunctor_iff`, `isConnectedTypes_fiberSubfunctor`,
    `isPullback_fiberSubfunctor`, `sumDecompIso`,
    `ι_sumDecompIso_inv`, `sumDecompIso_hom_app_apply`.
* **Coproduct cancellation**:
  - `natIsoCoprodCancelOfInl`,
    `natIsoCoprodCancelOfInl_hom_comp_inr`,
    `natIsoCoprodCancelOfInl_inv_comp_inr`,
    `exists_iso_coprod_not_iso`,
    `exists_iso_coprod_not_iso_endofunctor`.

## Source correspondence

* `Section1.tex` (`\label{SSec-ColimTaut}`, lines 461–768 and
  938–1075):
  - `\label{Def-Confl}`: `IsConfluent`, `isConfluent_def`,
    `isConfluent_iff`, `instIsConfluentDiscrete`,
    `isConfluent_of_groupoid`, `isConfluent_of_isFilteredOrEmpty`,
    `not_isConfluent_walkingParallelPair`,
    `not_isConfluent_walkingSpan`,
    `not_isConfluent_walkingCospan_op`.
  - `\label{Lem-Confl}`: `IsConfluent.eqvGen_colimitTypeRel_iff`,
    `IsConfluent.ιColimitType_eq_iff`,
    `IsConfluent.isColimit_eq_iff`, `IsConfluent.colimit_eq_iff`.
  - `\label{Lem-ConflSub}`: `IsConfluent.injective_colimMap_subfunctor_ι`,
    `IsConfluent.injective_colimitMap_subfunctor_ι`,
    `IsConfluent.mono_colim_map_subfunctor_ι`,
    `IsConfluent.mem_range_colimMap_subfunctor_iff`,
    `IsConfluent.colimitSubfunctorEquiv`.
  - `\label{Thm-Confl}`: `IsConfluent.preserves_inverseImage_colim`,
    `isConfluent_iff_colim_preserves_inverseImage`.
  - `\label{Prop-SumDecomp}`: `terminalCocone`,
    `isColimitTerminalCocone`, `colimitIsoTerminal`,
    `IsConnectedTypes`,
    `isConnectedTypes_iff_nonempty_unique_terminal`,
    `isConnectedTypes_iff_terminal`,
    `isConnectedTypes_iff_indecomposable`, `fiberSubfunctor`,
    `isConnectedTypes_fiberSubfunctor`,
    `isPullback_fiberSubfunctor`, `sumDecompIso`.
  - `\label{Prop-Cancellation}`: `natIsoCoprodCancelOfInl`,
    `natIsoCoprodCancelOfInl_hom_comp_inr`,
    `natIsoCoprodCancelOfInl_inv_comp_inr`,
    `exists_iso_coprod_not_iso`,
    `exists_iso_coprod_not_iso_endofunctor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory

open Limits Opposite

universe w v v₁ u u₁

section ConfluentCategories

/-- A category `I` is **confluent** if every span `i₁ ⟵ i ⟶ i₂` can be completed to a
commutative square `α₁ ≫ β₁ = α₂ ≫ β₂` for some `j : I` and morphisms `β₁ : i₁ ⟶ j`,
`β₂ : i₂ ⟶ j`. -/
class IsConfluent (I : Type u) [Category.{v} I] : Prop where
  /-- Every pair of morphisms with a common source extends to a commutative square. -/
  exists_cospan : ∀ ⦃i i₁ i₂ : I⦄ (α₁ : i ⟶ i₁) (α₂ : i ⟶ i₂),
    ∃ (j : I) (β₁ : i₁ ⟶ j) (β₂ : i₂ ⟶ j), α₁ ≫ β₁ = α₂ ≫ β₂

/-- Explicit definitional expansion of `IsConfluent`. -/
lemma isConfluent_def (I : Type u) [Category.{v} I] :
    IsConfluent I =
      ∀ ⦃i i₁ i₂ : I⦄ (α₁ : i ⟶ i₁) (α₂ : i ⟶ i₂),
        ∃ (j : I) (β₁ : i₁ ⟶ j) (β₂ : i₂ ⟶ j), α₁ ≫ β₁ = α₂ ≫ β₂ :=
  propext ⟨fun h ↦ h.exists_cospan, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `IsConfluent`. -/
@[simp, grind =]
lemma isConfluent_iff (I : Type u) [Category.{v} I] :
    IsConfluent I ↔
      ∀ ⦃i i₁ i₂ : I⦄ (α₁ : i ⟶ i₁) (α₂ : i ⟶ i₂),
        ∃ (j : I) (β₁ : i₁ ⟶ j) (β₂ : i₂ ⟶ j), α₁ ≫ β₁ = α₂ ≫ β₂ :=
  ⟨fun h ↦ h.exists_cospan, fun h ↦ ⟨h⟩⟩

/-- Confluence transfers along an equivalence of categories. -/
theorem IsConfluent.of_equivalence {I : Type u} [Category.{v} I]
    {J : Type u₁} [Category.{v₁} J] (e : I ≌ J) [IsConfluent I] : IsConfluent J where
  exists_cospan {_ _ _} α₁ α₂ := by
    obtain ⟨k, β₁, β₂, hk⟩ := IsConfluent.exists_cospan (e.inverse.map α₁) (e.inverse.map α₂)
    refine ⟨e.functor.obj k, e.counitInv.app _ ≫ e.functor.map β₁,
      e.counitInv.app _ ≫ e.functor.map β₂, ?_⟩
    calc
      α₁ ≫ e.counitInv.app _ ≫ e.functor.map β₁
          = e.counitInv.app _ ≫ e.functor.map (e.inverse.map α₁) ≫ e.functor.map β₁ := by
            rw [← Category.assoc, ← e.counitInv_naturality, Category.assoc]
      _ = e.counitInv.app _ ≫ e.functor.map (e.inverse.map α₁ ≫ β₁) := by
            rw [e.functor.map_comp]
      _ = e.counitInv.app _ ≫ e.functor.map (e.inverse.map α₂ ≫ β₂) := by rw [hk]
      _ = e.counitInv.app _ ≫ e.functor.map (e.inverse.map α₂) ≫ e.functor.map β₂ := by
            rw [e.functor.map_comp]
      _ = α₂ ≫ e.counitInv.app _ ≫ e.functor.map β₂ := by
            simp

/-- Confluence is invariant under equivalence of categories. -/
theorem isConfluent_iff_of_equivalence {I : Type u} [Category.{v} I]
    {J : Type u₁} [Category.{v₁} J] (e : I ≌ J) : IsConfluent I ↔ IsConfluent J :=
  ⟨fun _ ↦ IsConfluent.of_equivalence e, fun _ ↦ IsConfluent.of_equivalence e.symm⟩

/-- Every discrete category is confluent. -/
instance instIsConfluentDiscrete (α : Type u) : IsConfluent (Discrete α) where
  exists_cospan {i i₁ i₂} α₁ α₂ := by
    obtain ⟨h₁⟩ := α₁
    obtain ⟨h₂⟩ := α₂
    cases i
    cases i₁
    cases i₂
    dsimp at h₁ h₂
    subst h₁ h₂
    exact ⟨_, 𝟙 _, 𝟙 _, rfl⟩

/-- Every groupoid is confluent. -/
theorem isConfluent_of_groupoid (I : Type u) [Groupoid.{v} I] : IsConfluent I where
  exists_cospan {_ i₁ _} α₁ α₂ :=
    ⟨i₁, 𝟙 i₁, Groupoid.inv α₂ ≫ α₁, by
      rw [Category.comp_id, ← Category.assoc, Groupoid.comp_inv, Category.id_comp]⟩

/-- Every filtered or empty category is confluent. -/
theorem isConfluent_of_isFilteredOrEmpty (I : Type u) [Category.{v} I] [IsFilteredOrEmpty I] :
    IsConfluent I where
  exists_cospan {_ _ _} α₁ α₂ := IsFiltered.span α₁ α₂

/-- Every category with a terminal object is confluent. -/
theorem isConfluent_of_hasTerminal (I : Type u) [Category.{v} I] [HasTerminal I] :
    IsConfluent I where
  exists_cospan {_ i₁ i₂} _ _ :=
    ⟨⊤_ I, terminal.from i₁, terminal.from i₂, terminal.hom_ext _ _⟩

/-- The walking cospan category `WalkingCospan` is confluent since `WalkingCospan.one` is
terminal. -/
theorem isConfluent_walkingCospan : IsConfluent WalkingCospan where
  exists_cospan {i i₁ i₂} α₁ α₂ := by
    have toOne : ∀ x : WalkingCospan, x ⟶ WalkingCospan.one := fun x ↦
      match x with
      | .none => WalkingCospan.Hom.id .one
      | .some .left => WalkingCospan.Hom.inl
      | .some .right => WalkingCospan.Hom.inr
    exact ⟨WalkingCospan.one, toOne i₁, toOne i₂, Subsingleton.elim _ _⟩

/-- The walking parallel-pair category `WalkingParallelPair` is not confluent. -/
theorem not_isConfluent_walkingParallelPair : ¬ IsConfluent WalkingParallelPair := by
  intro h
  obtain ⟨j, β₁, β₂, hcomm⟩ :=
    h.exists_cospan WalkingParallelPairHom.left WalkingParallelPairHom.right
  cases j with
  | zero => cases β₁
  | one =>
    cases β₁
    cases β₂
    cases hcomm

/-- The walking span category `WalkingSpan` is not confluent. -/
theorem not_isConfluent_walkingSpan : ¬ IsConfluent WalkingSpan := by
  intro h
  obtain ⟨j, β₁, β₂, _⟩ := h.exists_cospan WalkingSpan.Hom.fst WalkingSpan.Hom.snd
  cases β₁
  cases β₂

/-- The opposite of the walking cospan category `WalkingCospanᵒᵖ` is not confluent. -/
theorem not_isConfluent_walkingCospan_op : ¬ IsConfluent WalkingCospanᵒᵖ := by
  intro h
  obtain ⟨j, β₁, β₂, _⟩ :=
    h.exists_cospan (WalkingCospan.Hom.inl.op) (WalkingCospan.Hom.inr.op)
  rcases j with ⟨_ | ⟨_ | _⟩⟩
  · cases β₁.unop
  · cases β₂.unop
  · cases β₁.unop

end ConfluentCategories

section ConfluentColimits

variable {I : Type v} [Category.{w} I] [IsConfluent I]

private lemma eqvGen_colimitTypeRel_iff_sigma (Γ : I ⥤ Type u) (p q : Σ j, Γ.obj j) :
    Relation.EqvGen Γ.ColimitTypeRel p q ↔
      ∃ (j : I) (β : p.1 ⟶ j) (β' : q.1 ⟶ j), Γ.map β p.2 = Γ.map β' q.2 := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
      obtain ⟨α, hα⟩ := h
      exact ⟨y.1, α, 𝟙 y.1, by simp [hα]⟩
    | refl x => exact ⟨x.1, 𝟙 x.1, 𝟙 x.1, rfl⟩
    | symm _ _ _ ih =>
      obtain ⟨j, β, β', hβ⟩ := ih
      exact ⟨j, β', β, hβ.symm⟩
    | trans x y z _ _ ih₁ ih₂ =>
      obtain ⟨j₁, β₁, γ₁, h₁⟩ := ih₁
      obtain ⟨j₂, γ₂, β₂, h₂⟩ := ih₂
      obtain ⟨j, δ₁, δ₂, hδ⟩ := IsConfluent.exists_cospan γ₁ γ₂
      refine ⟨j, β₁ ≫ δ₁, β₂ ≫ δ₂, ?_⟩
      calc
        Γ.map (β₁ ≫ δ₁) x.2 = Γ.map δ₁ (Γ.map β₁ x.2) := Functor.map_comp_apply _ _ _ _
        _ = Γ.map δ₁ (Γ.map γ₁ y.2) := by rw [h₁]
        _ = Γ.map (γ₁ ≫ δ₁) y.2 := (Functor.map_comp_apply _ _ _ _).symm
        _ = Γ.map (γ₂ ≫ δ₂) y.2 := by rw [hδ]
        _ = Γ.map δ₂ (Γ.map γ₂ y.2) := Functor.map_comp_apply _ _ _ _
        _ = Γ.map δ₂ (Γ.map β₂ z.2) := by rw [h₂]
        _ = Γ.map (β₂ ≫ δ₂) z.2 := (Functor.map_comp_apply _ _ _ _).symm
  · rintro ⟨j, β, β', hβ⟩
    exact Relation.EqvGen.trans _ ⟨j, Γ.map β' q.2⟩ _
      (.rel _ _ ⟨β, hβ.symm⟩) (.symm _ _ (.rel _ _ ⟨β', rfl⟩))

/-- Over a confluent category `I`, the equivalence relation generating the colimit of
`Γ : I ⥤ Type u` reduces to single cospans. -/
theorem IsConfluent.eqvGen_colimitTypeRel_iff {Γ : I ⥤ Type u} {i i' : I}
    (x : Γ.obj i) (x' : Γ.obj i') :
    Relation.EqvGen Γ.ColimitTypeRel ⟨i, x⟩ ⟨i', x'⟩ ↔
      ∃ (j : I) (β : i ⟶ j) (β' : i' ⟶ j), Γ.map β x = Γ.map β' x' :=
  eqvGen_colimitTypeRel_iff_sigma Γ ⟨i, x⟩ ⟨i', x'⟩

/-- Two elements `x : Γ.obj i` and `x' : Γ.obj i'` represent the same element in `Γ.ColimitType`
if and only if they have a common image under some cospan `(β : i ⟶ j, β' : i' ⟶ j)`. -/
theorem IsConfluent.ιColimitType_eq_iff {Γ : I ⥤ Type u} {i i' : I}
    (x : Γ.obj i) (x' : Γ.obj i') :
    Γ.ιColimitType i x = Γ.ιColimitType i' x' ↔
      ∃ (j : I) (β : i ⟶ j) (β' : i' ⟶ j), Γ.map β x = Γ.map β' x' := by
  rw [Functor.ιColimitType_eq_iff, IsConfluent.eqvGen_colimitTypeRel_iff]

/-- In any colimit cocone `t` over a type-valued functor `Γ` indexed by a confluent category `I`,
two elements `x : Γ.obj i` and `x' : Γ.obj i'` are identified if and only if they equalize
under some cospan `(β : i ⟶ j, β' : i' ⟶ j)`. -/
theorem IsConfluent.isColimit_eq_iff {Γ : I ⥤ Type u} {t : Cocone Γ} (ht : IsColimit t)
    {i i' : I} (x : Γ.obj i) (x' : Γ.obj i') :
    t.ι.app i x = t.ι.app i' x' ↔
      ∃ (j : I) (β : i ⟶ j) (β' : i' ⟶ j), Γ.map β x = Γ.map β' x' := by
  have hc : (Γ.coconeTypesEquiv.symm t).IsColimit :=
    (Types.isColimit_iff_coconeTypesIsColimit t).1 ⟨ht⟩
  rw [← IsConfluent.ιColimitType_eq_iff (Γ := Γ) x x',
    ← hc.equiv.symm.injective.eq_iff]
  change hc.equiv.symm ((Γ.coconeTypesEquiv.symm t).ι i x) =
    hc.equiv.symm ((Γ.coconeTypesEquiv.symm t).ι i' x') ↔ _
  rw [hc.equiv_symm_ι_apply, hc.equiv_symm_ι_apply]

/-- Over a confluent category `I`, two elements `x : Γ.obj i` and `x' : Γ.obj i'` have equal
images in `colimit Γ` if and only if there exist `β : i ⟶ j` and `β' : i' ⟶ j` with
`Γ.map β x = Γ.map β' x'`. -/
theorem IsConfluent.colimit_eq_iff {Γ : I ⥤ Type u} [HasColimit Γ]
    {i i' : I} (x : Γ.obj i) (x' : Γ.obj i') :
    colimit.ι Γ i x = colimit.ι Γ i' x' ↔
      ∃ (j : I) (β : i ⟶ j) (β' : i' ⟶ j), Γ.map β x = Γ.map β' x' :=
  IsConfluent.isColimit_eq_iff (colimit.isColimit Γ) x x'

/-- Over a confluent category `I`, the colimit map induced by the inclusion
`Γ₀.ι : Γ₀.toFunctor ⟶ Γ` of a subfunctor `Γ₀ : Subfunctor Γ` is injective. -/
theorem IsConfluent.injective_colimMap_subfunctor_ι {Γ : I ⥤ Type u} (Γ₀ : Subfunctor Γ)
    [HasColimit Γ₀.toFunctor] [HasColimit Γ] :
    Function.Injective (colimMap Γ₀.ι) := by
  intro a b hab
  obtain ⟨i, ⟨x, hx⟩, rfl⟩ := Types.jointly_surjective' a
  obtain ⟨i', ⟨x', hx'⟩, rfl⟩ := Types.jointly_surjective' b
  have hcol : colimit.ι Γ i x = colimit.ι Γ i' x' := by
    have h₁ := ConcreteCategory.congr_hom (ι_colimMap Γ₀.ι i) ⟨x, hx⟩
    have h₂ := ConcreteCategory.congr_hom (ι_colimMap Γ₀.ι i') ⟨x', hx'⟩
    simp only [types_comp_apply, Subfunctor.ι_app, TypeCat.ofHom_apply] at h₁ h₂
    rw [← h₁, ← h₂, hab]
  obtain ⟨j, β, β', hβ⟩ := (IsConfluent.colimit_eq_iff x x').1 hcol
  exact Types.colimit_sound' β β' (Subtype.ext hβ)

/-- Over a confluent category `I`, `colim.map Γ₀.ι` is injective for every subfunctor
`Γ₀ : Subfunctor Γ`. -/
theorem IsConfluent.injective_colimitMap_subfunctor_ι [HasColimitsOfShape I (Type u)]
    {Γ : I ⥤ Type u} (Γ₀ : Subfunctor Γ) :
    Function.Injective (colim.map Γ₀.ι) :=
  IsConfluent.injective_colimMap_subfunctor_ι Γ₀

/-- Over a confluent category `I`, `colim.map Γ₀.ι` is a monomorphism in `Type u` for every
subfunctor `Γ₀ : Subfunctor Γ`. -/
lemma IsConfluent.mono_colim_map_subfunctor_ι [HasColimitsOfShape I (Type u)]
    {Γ : I ⥤ Type u} (Γ₀ : Subfunctor Γ) :
    Mono (colim.map Γ₀.ι) :=
  (mono_iff_injective _).2 (IsConfluent.injective_colimitMap_subfunctor_ι Γ₀)

/-- Over a confluent category `I`, an element `colimit.ι Γ i x` belongs to the image of
`colim.map Γ₀.ι` if and only if there exists a morphism `β : i ⟶ j` sending `x` into `Γ₀.obj j`. -/
theorem IsConfluent.mem_range_colimMap_subfunctor_iff [HasColimitsOfShape I (Type u)]
    {Γ : I ⥤ Type u} (Γ₀ : Subfunctor Γ) {i : I} (x : Γ.obj i) :
    colimit.ι Γ i x ∈ Set.range (colim.map Γ₀.ι) ↔
      ∃ (j : I) (β : i ⟶ j), Γ.map β x ∈ Γ₀.obj j := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨i', ⟨x', hx'⟩, rfl⟩ := Types.jointly_surjective' a
    have hcol : colimit.ι Γ i x = colimit.ι Γ i' x' := by
      simpa using ha.symm
    obtain ⟨j, β, β', hβ⟩ := (IsConfluent.colimit_eq_iff x x').1 hcol
    exact ⟨j, β, hβ ▸ Γ₀.map β' hx'⟩
  · rintro ⟨j, β, hxj⟩
    refine ⟨colimit.ι Γ₀.toFunctor j ⟨Γ.map β x, hxj⟩, ?_⟩
    simp [colimit.w_apply]

/-- Over a confluent category `I`, `colimit Γ₀.toFunctor` identifies with the subtype of
`colimit Γ` consisting of classes with a representative mapped into `Γ₀`. -/
noncomputable def IsConfluent.colimitSubfunctorEquiv [HasColimitsOfShape I (Type u)]
    {Γ : I ⥤ Type u} (Γ₀ : Subfunctor Γ) :
    colimit Γ₀.toFunctor ≃
      { z : colimit Γ //
        ∃ (i : I) (x : Γ.obj i), colimit.ι Γ i x = z ∧
          ∃ (j : I) (β : i ⟶ j), Γ.map β x ∈ Γ₀.obj j } :=
  (Equiv.ofInjective (colim.map Γ₀.ι)
    (IsConfluent.injective_colimitMap_subfunctor_ι Γ₀)).trans
    (Equiv.subtypeEquivRight fun z ↦ by
      constructor
      · intro hz
        obtain ⟨i, x, rfl⟩ := Types.jointly_surjective' z
        exact ⟨i, x, rfl, (IsConfluent.mem_range_colimMap_subfunctor_iff Γ₀ x).1 hz⟩
      · rintro ⟨i, x, rfl, hx⟩
        exact (IsConfluent.mem_range_colimMap_subfunctor_iff Γ₀ x).2 hx)

@[simp]
lemma IsConfluent.colimitSubfunctorEquiv_apply_val [HasColimitsOfShape I (Type u)]
    {Γ : I ⥤ Type u} (Γ₀ : Subfunctor Γ) (a : colimit Γ₀.toFunctor) :
    (IsConfluent.colimitSubfunctorEquiv Γ₀ a).1 = colim.map Γ₀.ι a :=
  rfl

end ConfluentColimits

section InverseImageCharacterization

/-- For any morphism `f : X ⟶ Z` of type-valued functors and any subfunctor `Γ₀ : Subfunctor Z`,
the preimage subfunctor `Γ₀.preimage f` forms a pullback square. -/
lemma isPullback_subfunctor_preimage {I : Type v} [Category.{w} I]
    {X Z : I ⥤ Type u} (f : X ⟶ Z) (Γ₀ : Subfunctor Z) :
    IsPullback (Γ₀.preimage f).ι (Γ₀.fromPreimage f) f Γ₀.ι := by
  refine IsPullback.of_isLimit' ⟨Γ₀.fromPreimage_ι f⟩ ?_
  refine PullbackCone.IsLimit.mk _
    (fun s ↦ Subfunctor.lift s.fst fun j _ ⟨w, hw⟩ ↦ by
      have hcond := ConcreteCategory.congr_hom (congr_app s.condition j) w
      simp only [NatTrans.comp_app, types_comp_apply, Subfunctor.ι_app, TypeCat.ofHom_apply]
        at hcond
      rw [← hw, Subfunctor.preimage_obj, Set.mem_preimage, hcond]
      exact (s.snd.app j w).2)
    (fun _ ↦ rfl)
    (fun s ↦ by
      rw [← cancel_mono Γ₀.ι, Category.assoc, Γ₀.fromPreimage_ι]
      ext j w
      have hcond := ConcreteCategory.congr_hom (congr_app s.condition j) w
      simp only [NatTrans.comp_app, types_comp_apply, Subfunctor.ι_app, TypeCat.ofHom_apply]
        at hcond
      exact hcond)
    (fun s m hm _ ↦ by
      apply (cancel_mono (Γ₀.preimage f).ι).1
      ext j w
      exact ConcreteCategory.congr_hom (congr_app hm j) w)

private lemma isPullback_colim_subfunctor_preimage
    {I : Type v} [Category.{w} I] [IsConfluent I] [HasColimitsOfShape I (Type u)]
    {X Z : I ⥤ Type u} (f : X ⟶ Z) (Γ₀ : Subfunctor Z) :
    IsPullback (colim.map (Γ₀.preimage f).ι) (colim.map (Γ₀.fromPreimage f))
      (colim.map f) (colim.map Γ₀.ι) := by
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [← colim.map_comp, ← colim.map_comp, Γ₀.fromPreimage_ι]
  · intro a b ⟨ha, _⟩
    exact IsConfluent.injective_colimitMap_subfunctor_ι (Γ₀.preimage f) ha
  · intro a b hab
    obtain ⟨i, x, rfl⟩ := Types.jointly_surjective' a
    have hmem : colimit.ι Z i (f.app i x) ∈ Set.range (colim.map Γ₀.ι) := by
      refine ⟨b, ?_⟩
      simpa [colimit.ι_map_apply] using hab.symm
    obtain ⟨j, β, hj⟩ := (IsConfluent.mem_range_colimMap_subfunctor_iff Γ₀ (f.app i x)).1 hmem
    have hnat : X.map β x ∈ (Γ₀.preimage f).obj j := by
      rw [Subfunctor.preimage_obj, Set.mem_preimage, NatTrans.naturality_apply]
      exact hj
    refine ⟨colimit.ι (Γ₀.preimage f).toFunctor j ⟨X.map β x, hnat⟩, ?_, ?_⟩
    · simp [colimit.w_apply]
    · apply IsConfluent.injective_colimitMap_subfunctor_ι Γ₀
      have hι : (colim.map (Γ₀.preimage f).ι)
          (colimit.ι (Γ₀.preimage f).toFunctor j ⟨X.map β x, hnat⟩) =
          colimit.ι X j (X.map β x) := by
        simp
      calc
        (colim.map Γ₀.ι) ((colim.map (Γ₀.fromPreimage f))
            (colimit.ι (Γ₀.preimage f).toFunctor j ⟨X.map β x, hnat⟩))
            = (colim.map (Γ₀.fromPreimage f ≫ Γ₀.ι))
                (colimit.ι (Γ₀.preimage f).toFunctor j ⟨X.map β x, hnat⟩) := by
              rw [colim.map_comp, types_comp_apply]
        _ = (colim.map ((Γ₀.preimage f).ι ≫ f))
                (colimit.ι (Γ₀.preimage f).toFunctor j ⟨X.map β x, hnat⟩) := by
              rw [Γ₀.fromPreimage_ι]
        _ = (colim.map f) ((colim.map (Γ₀.preimage f).ι)
                (colimit.ι (Γ₀.preimage f).toFunctor j ⟨X.map β x, hnat⟩)) := by
              rw [colim.map_comp, types_comp_apply]
        _ = (colim.map f) (colimit.ι X j (X.map β x)) := by rw [hι]
        _ = (colim.map f) (colimit.ι X i x) := by rw [colimit.w_apply]
        _ = (colim.map Γ₀.ι) b := hab

/-- If `I` is confluent, then `colim : (I ⥤ Type u) ⥤ Type u` preserves all inverse-image
pullback squares (pullbacks in which one leg is a monomorphism). -/
theorem IsConfluent.preserves_inverseImage_colim
    {I : Type v} [Category.{w} I] [IsConfluent I] [HasColimitsOfShape I (Type u)]
    ⦃P X Y Z : I ⥤ Type u⦄ {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [Mono g] (h : IsPullback fst snd f g) :
    IsPullback (colim.map fst) (colim.map snd) (colim.map f) (colim.map g) := by
  let Γ₀ := Subfunctor.range g
  let Φ₀ := Γ₀.preimage f
  let eY : Y ≅ Γ₀.toFunctor := asIso (Subfunctor.toRange g)
  have hY : eY.hom ≫ Γ₀.ι = g := Subfunctor.toRange_ι g
  have h' : IsPullback fst (snd ≫ eY.hom) f Γ₀.ι :=
    h.of_iso (Iso.refl P) (Iso.refl X) eY (Iso.refl Z)
      (by simp) (by simp) (by simp) (by simp [hY])
  have hpb₀ : IsPullback Φ₀.ι (Γ₀.fromPreimage f) f Γ₀.ι :=
    isPullback_subfunctor_preimage f Γ₀
  let eP : P ≅ Φ₀.toFunctor := h'.isoIsPullback _ _ hpb₀
  have hP₁ : eP.hom ≫ Φ₀.ι = fst := h'.isoIsPullback_hom_fst _ _ hpb₀
  have hP₂ : eP.hom ≫ Γ₀.fromPreimage f = snd ≫ eY.hom := h'.isoIsPullback_hom_snd _ _ hpb₀
  refine (isPullback_colim_subfunctor_preimage f Γ₀).of_iso'
    (colim.mapIso eP) (Iso.refl _) (colim.mapIso eY) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Functor.mapIso_hom, Iso.refl_hom, Category.comp_id, ← colim.map_comp, hP₁]
  · rw [Functor.mapIso_hom, Functor.mapIso_hom, ← colim.map_comp, ← colim.map_comp, hP₂]
  · simp
  · rw [Functor.mapIso_hom, Iso.refl_hom, Category.comp_id, ← colim.map_comp, hY]

/-- For a small category `I`, `I` is confluent if and only if `colim : (I ⥤ Type u) ⥤ Type u`
preserves all inverse-image pullback squares. -/
theorem isConfluent_iff_colim_preserves_inverseImage (I : Type u) [SmallCategory I] :
    IsConfluent I ↔
      ∀ ⦃P X Y Z : I ⥤ Type u⦄ {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
        [Mono g], IsPullback fst snd f g →
          IsPullback (colim.map fst) (colim.map snd) (colim.map f) (colim.map g) := by
  constructor
  · intro _
    exact IsConfluent.preserves_inverseImage_colim
  · intro hcolim
    rw [isConfluent_iff]
    intro i i₁ i₂ α₁ α₂
    let f : coyoneda.obj (op i₁) ⟶ coyoneda.obj (op i) := coyoneda.map α₁.op
    let g₂ : coyoneda.obj (op i₂) ⟶ coyoneda.obj (op i) := coyoneda.map α₂.op
    let Γ₀ : Subfunctor (coyoneda.obj (op i)) := Subfunctor.range g₂
    let Φ₀ : Subfunctor (coyoneda.obj (op i₁)) := Γ₀.preimage f
    have hpb : IsPullback (colim.map Φ₀.ι) (colim.map (Γ₀.fromPreimage f))
        (colim.map f) (colim.map Γ₀.ι) :=
      hcolim (isPullback_subfunctor_preimage f Γ₀)
    let x₁ : colimit (coyoneda.obj (op i₁)) := colimit.ι (coyoneda.obj (op i₁)) i₁ (𝟙 i₁)
    let x₂ : colimit (coyoneda.obj (op i₂)) := colimit.ι (coyoneda.obj (op i₂)) i₂ (𝟙 i₂)
    let b : colimit Γ₀.toFunctor := (colim.map (Subfunctor.toRange g₂)) x₂
    have hsub : Subsingleton (colim.obj (coyoneda.obj (op i))) :=
      (Coyoneda.colimitCoyonedaIso (op i)).toEquiv.subsingleton
    obtain ⟨z, _, _⟩ := Types.exists_of_isPullback hpb x₁ b (@Subsingleton.elim _ hsub _ _)
    obtain ⟨j, ⟨β₁, hβ₁⟩, _⟩ := Types.jointly_surjective' z
    obtain ⟨β₂, hβ₂⟩ := hβ₁
    refine ⟨j, β₁, β₂, ?_⟩
    simpa [f, g₂] using hβ₂.symm

end InverseImageCharacterization

section SumDecomposition

variable {A : Type u₁} [Category.{v₁} A] [HasTerminal A]

/-- The canonical type-theoretic cocone on `F : A ⥤ Type u` with point `F.obj (⊤_ A)` and
coprojections `F.map (terminal.from j)`. -/
@[simps -fullyApplied]
noncomputable def terminalCocone (F : A ⥤ Type u) : F.CoconeTypes.{u} where
  pt := F.obj (⊤_ A)
  ι j := F.map (terminal.from j)
  ι_naturality {j j'} f := by
    ext x
    change F.map (terminal.from j') (F.map f x) = F.map (terminal.from j) x
    rw [← Functor.map_comp_apply, terminal.comp_from]

/-- For a category `A` with a terminal object, `terminalCocone F` is a colimit cocone for any
`F : A ⥤ Type u`, without requiring `A` to be small. -/
lemma isColimitTerminalCocone (F : A ⥤ Type u) : (terminalCocone F).IsColimit where
  bijective := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun y ↦ F.ιColimitType (⊤_ A) y, ?_, ?_⟩
    · intro z
      obtain ⟨j, x, rfl⟩ := F.ιColimitType_jointly_surjective z
      simp [terminalCocone]
    · intro y
      refine (F.descColimitType_ιColimitType_apply (terminalCocone F) (⊤_ A) y).trans ?_
      change F.map (terminal.from (⊤_ A)) y = y
      rw [terminal.hom_ext (terminal.from (⊤_ A)) (𝟙 (⊤_ A))]
      exact Functor.map_id_apply F (⊤_ A) y

/-- Canonical equivalence `F.ColimitType ≃ F.obj (⊤_ A)` when the domain category `A` has a
terminal object. -/
noncomputable def colimitTypeEquivTerminal (F : A ⥤ Type u) :
    F.ColimitType ≃ F.obj (⊤_ A) :=
  (isColimitTerminalCocone F).equiv

@[simp]
lemma colimitTypeEquivTerminal_ιColimitType (F : A ⥤ Type u) (j : A) (x : F.obj j) :
    colimitTypeEquivTerminal F (F.ιColimitType j x) = F.map (terminal.from j) x :=
  rfl

@[simp]
lemma colimitTypeEquivTerminal_symm_apply (F : A ⥤ Type u) (y : F.obj (⊤_ A)) :
    (colimitTypeEquivTerminal F).symm y = F.ιColimitType (⊤_ A) y := by
  apply (colimitTypeEquivTerminal F).injective
  have hterm : terminal.from (⊤_ A) = 𝟙 (⊤_ A) := terminal.hom_ext _ _
  simp [hterm]

/-- Canonical isomorphism `colimit F ≅ F.obj (⊤_ A)` whenever `A` has a terminal object and
`F : A ⥤ Type u` has a colimit. -/
noncomputable def colimitIsoTerminal (F : A ⥤ Type u) [HasColimit F] :
    colimit F ≅ F.obj (⊤_ A) :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit F)
    (colimitOfDiagramTerminal terminalIsTerminal F)

@[simp]
lemma ι_colimitIsoTerminal_hom_apply (F : A ⥤ Type u) [HasColimit F] (j : A) (x : F.obj j) :
    (colimitIsoTerminal F).hom (colimit.ι F j x) = F.map (terminal.from j) x :=
  ConcreteCategory.congr_hom
    (IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit F)
      (colimitOfDiagramTerminal terminalIsTerminal F) j) x

@[simp]
lemma colimitIsoTerminal_inv_apply (F : A ⥤ Type u) [HasColimit F] (y : F.obj (⊤_ A)) :
    (colimitIsoTerminal F).inv y = colimit.ι F (⊤_ A) y := by
  apply (colimitIsoTerminal F).toEquiv.injective
  have hterm : terminal.from (⊤_ A) = 𝟙 (⊤_ A) := terminal.hom_ext _ _
  simp [hterm]

/-- A type-valued functor `F : A ⥤ Type u` is **connected** if its type of connected components
`F.ColimitType` has a single element (i.e., is nonempty and a subsingleton). -/
def IsConnectedTypes {A : Type u₁} [Category.{v₁} A] (F : A ⥤ Type u) : Prop :=
  Nonempty F.ColimitType ∧ Subsingleton F.ColimitType

/-- Definitional expansion of `IsConnectedTypes`. -/
lemma isConnectedTypes_def {A : Type u₁} [Category.{v₁} A] (F : A ⥤ Type u) :
    IsConnectedTypes F = (Nonempty F.ColimitType ∧ Subsingleton F.ColimitType) :=
  rfl

/-- Unfolding characterization of `IsConnectedTypes`. -/
@[simp, grind =]
lemma isConnectedTypes_iff {A : Type u₁} [Category.{v₁} A] (F : A ⥤ Type u) :
    IsConnectedTypes F ↔ Nonempty F.ColimitType ∧ Subsingleton F.ColimitType :=
  Iff.rfl

/-- When `A` has a terminal object `⊤_ A`, a functor `F : A ⥤ Type u` is connected if and only if
`F.obj (⊤_ A)` is nonempty and a subsingleton. -/
theorem isConnectedTypes_iff_terminal (F : A ⥤ Type u) :
    IsConnectedTypes F ↔ Nonempty (F.obj (⊤_ A)) ∧ Subsingleton (F.obj (⊤_ A)) := by
  let e := colimitTypeEquivTerminal F
  rw [isConnectedTypes_iff]
  exact and_congr e.nonempty_congr e.subsingleton_congr

/-- When `A` has a terminal object `⊤_ A`, a functor `F : A ⥤ Type u` is connected if and only if
`F.obj (⊤_ A)` admits a `Unique` structure. -/
theorem isConnectedTypes_iff_nonempty_unique_terminal (F : A ⥤ Type u) :
    IsConnectedTypes F ↔ Nonempty (Unique (F.obj (⊤_ A))) := by
  rw [isConnectedTypes_iff_terminal]
  constructor
  · rintro ⟨⟨x⟩, hsub⟩
    exact ⟨⟨⟨x⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩
  · rintro ⟨huniq⟩
    exact ⟨⟨huniq.default⟩, inferInstance⟩

omit [HasTerminal A] in
private noncomputable def coprodAppBinaryCofanIsColimit (F₁ F₂ : A ⥤ Type u) (X : A) :
    IsColimit (BinaryCofan.mk ((coprod.inl : F₁ ⟶ F₁ ⨿ F₂).app X)
      ((coprod.inr : F₂ ⟶ F₁ ⨿ F₂).app X)) :=
  isColimitOfHasBinaryCoproductOfPreservesColimit ((evaluation A (Type u)).obj X) F₁ F₂

omit [HasTerminal A] in
private lemma fiber_split_isIso {F F₁ F₂ : A ⥤ Type u} (ι₁ : F₁ ⟶ F) (ι₂ : F₂ ⟶ F)
    (hbij : ∀ X : A, Function.Bijective (Sum.elim (ι₁.app X) (ι₂.app X))) :
    IsIso (coprod.desc ι₁ ι₂) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  have hc := coprodAppBinaryCofanIsColimit F₁ F₂ X
  let e : (F₁ ⨿ F₂).obj X ≅ F₁.obj X ⊕ F₂.obj X :=
    hc.coconePointUniqueUpToIso (Types.binaryCoproductColimit (F₁.obj X) (F₂.obj X))
  have hcomp : e.hom ≫ (↾Sum.elim (ι₁.app X) (ι₂.app X)) = (coprod.desc ι₁ ι₂).app X := by
    refine hc.hom_ext fun ⟨j⟩ ↦ ?_
    cases j
    · ext x
      have he : e.hom ((coprod.inl : F₁ ⟶ F₁ ⨿ F₂).app X x) = Sum.inl x :=
        ConcreteCategory.congr_hom (hc.comp_coconePointUniqueUpToIso_hom
          (Types.binaryCoproductColimit (F₁.obj X) (F₂.obj X)) ⟨WalkingPair.left⟩) x
      have hdesc : (coprod.desc ι₁ ι₂).app X ((coprod.inl : F₁ ⟶ F₁ ⨿ F₂).app X x) =
          ι₁.app X x :=
        ConcreteCategory.congr_hom (congr_app (coprod.inl_desc ι₁ ι₂) X) x
      exact (congrArg (Sum.elim (ι₁.app X) (ι₂.app X)) he).trans hdesc.symm
    · ext x
      have he : e.hom ((coprod.inr : F₂ ⟶ F₁ ⨿ F₂).app X x) = Sum.inr x :=
        ConcreteCategory.congr_hom (hc.comp_coconePointUniqueUpToIso_hom
          (Types.binaryCoproductColimit (F₁.obj X) (F₂.obj X)) ⟨WalkingPair.right⟩) x
      have hdesc : (coprod.desc ι₁ ι₂).app X ((coprod.inr : F₂ ⟶ F₁ ⨿ F₂).app X x) =
          ι₂.app X x :=
        ConcreteCategory.congr_hom (congr_app (coprod.inr_desc ι₁ ι₂) X) x
      exact (congrArg (Sum.elim (ι₁.app X) (ι₂.app X)) he).trans hdesc.symm
  rw [← hcomp]
  have hiso : IsIso (↾Sum.elim (ι₁.app X) (ι₂.app X)) := (isIso_iff_bijective _).2 (hbij X)
  infer_instance

/-- When `A` has a terminal object, a functor `F : A ⥤ Type u` is connected if and only if it is
nonempty somewhere and indecomposable under binary coproducts in `A ⥤ Type u`. -/
theorem isConnectedTypes_iff_indecomposable (F : A ⥤ Type u) :
    IsConnectedTypes F ↔
      (∃ X, Nonempty (F.obj X)) ∧
        ∀ F₁ F₂ : A ⥤ Type u, Nonempty (F ≅ F₁ ⨿ F₂) →
          (∀ X, IsEmpty (F₁.obj X)) ∨ (∀ X, IsEmpty (F₂.obj X)) := by
  rw [isConnectedTypes_iff_terminal]
  constructor
  · rintro ⟨⟨x₀⟩, hsub⟩
    refine ⟨⟨⊤_ A, ⟨x₀⟩⟩, fun F₁ F₂ ⟨φ⟩ ↦ ?_⟩
    have hc := coprodAppBinaryCofanIsColimit F₁ F₂ (⊤_ A)
    have hsub' : Subsingleton ((F₁ ⨿ F₂).obj (⊤_ A)) :=
      (φ.app (⊤_ A)).toEquiv.symm.subsingleton
    have hdisj := ((Types.binaryCofan_isColimit_iff _).1 ⟨hc⟩).2.2.disjoint
    obtain ⟨⟨_ | _⟩, y, -⟩ := Types.jointly_surjective _ hc (φ.hom.app (⊤_ A) x₀)
    · right
      exact fun X ↦ ⟨fun x₂ ↦ (Set.disjoint_left.1 hdisj) ⟨y, rfl⟩
        ⟨F₂.map (terminal.from X) x₂, @Subsingleton.elim _ hsub' _ _⟩⟩
    · left
      exact fun X ↦ ⟨fun x₁ ↦ (Set.disjoint_left.1 hdisj)
        ⟨F₁.map (terminal.from X) x₁, @Subsingleton.elim _ hsub' _ _⟩ ⟨y, rfl⟩⟩
  · rintro ⟨⟨X₀, ⟨x₀⟩⟩, hInd⟩
    let a : F.obj (⊤_ A) := F.map (terminal.from X₀) x₀
    refine ⟨⟨a⟩, ⟨fun b c ↦ ?_⟩⟩
    suffices ∀ z : F.obj (⊤_ A), z = a from (this b).trans (this c).symm
    intro z
    by_contra hne
    let S₁ : Subfunctor F :=
      { obj X := { x : F.obj X | F.map (terminal.from X) x = a }
        map {X Y} f x hx := by
          change F.map (terminal.from Y) (F.map f x) = a
          rw [← Functor.map_comp_apply, terminal.comp_from]
          exact hx }
    let S₂ : Subfunctor F :=
      { obj X := { x : F.obj X | F.map (terminal.from X) x ≠ a }
        map {X Y} f x hx := by
          change F.map (terminal.from Y) (F.map f x) ≠ a
          rw [← Functor.map_comp_apply, terminal.comp_from]
          exact hx }
    have hiso : IsIso (coprod.desc S₁.ι S₂.ι) := by
      refine fiber_split_isIso S₁.ι S₂.ι fun X ↦ ⟨?_, ?_⟩
      · rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩) hxy
        · simp only [Sum.elim_inl, Subfunctor.ι_app, TypeCat.ofHom_apply] at hxy
          congr 1; exact Subtype.ext hxy
        · simp only [Sum.elim_inl, Sum.elim_inr, Subfunctor.ι_app, TypeCat.ofHom_apply] at hxy
          exact absurd (hxy ▸ hx) hy
        · simp only [Sum.elim_inr, Sum.elim_inl, Subfunctor.ι_app, TypeCat.ofHom_apply] at hxy
          exact absurd (hxy.symm ▸ hy) hx
        · simp only [Sum.elim_inr, Subfunctor.ι_app, TypeCat.ofHom_apply] at hxy
          congr 1; exact Subtype.ext hxy
      · intro x
        by_cases hx : F.map (terminal.from X) x = a
        · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
        · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
    have hterm : terminal.from (⊤_ A) = 𝟙 (⊤_ A) := terminal.hom_ext _ _
    rcases hInd S₁.toFunctor S₂.toFunctor ⟨(asIso (coprod.desc S₁.ι S₂.ι)).symm⟩ with h₁ | h₂
    · exact (h₁ (⊤_ A)).false ⟨a, by simp [S₁, hterm]⟩
    · exact (h₂ (⊤_ A)).false ⟨z, by simp [S₂, hterm, hne]⟩

/-- For `F : A ⥤ Type u` and `i : F.obj (⊤_ A)`, the fiber subfunctor of elements mapped to `i`
by `F.map (terminal.from X)`. -/
def fiberSubfunctor (F : A ⥤ Type u) (i : F.obj (⊤_ A)) : Subfunctor F where
  obj X := { x : F.obj X | F.map (terminal.from X) x = i }
  map {X Y} f x hx := by
    change F.map (terminal.from Y) (F.map f x) = i
    rw [← Functor.map_comp_apply, terminal.comp_from]
    exact hx

lemma fiberSubfunctor_obj (F : A ⥤ Type u) (i : F.obj (⊤_ A)) (X : A) :
    (fiberSubfunctor F i).obj X = { x : F.obj X | F.map (terminal.from X) x = i } :=
  rfl

@[simp, grind =]
lemma mem_fiberSubfunctor_iff (F : A ⥤ Type u) (i : F.obj (⊤_ A)) {X : A} {x : F.obj X} :
    x ∈ (fiberSubfunctor F i).obj X ↔ F.map (terminal.from X) x = i :=
  Iff.rfl

/-- Every fiber subfunctor `(fiberSubfunctor F i).toFunctor` is connected. -/
theorem isConnectedTypes_fiberSubfunctor (F : A ⥤ Type u) (i : F.obj (⊤_ A)) :
    IsConnectedTypes (fiberSubfunctor F i).toFunctor := by
  rw [isConnectedTypes_iff_terminal]
  have hterm : terminal.from (⊤_ A) = 𝟙 (⊤_ A) := terminal.hom_ext _ _
  refine ⟨⟨⟨i, by simp [hterm]⟩⟩, ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩⟩
  simp only [mem_fiberSubfunctor_iff, hterm, Functor.map_id_apply] at ha hb
  exact ha.trans hb.symm

/-- The fiber subfunctor `fiberSubfunctor F i` is the pullback of the terminal-component natural
transformation `F ⟶ (Functor.const A).obj (F.obj (⊤_ A))` along the constant map picking `i`. -/
theorem isPullback_fiberSubfunctor (F : A ⥤ Type u) (i : F.obj (⊤_ A)) :
    IsPullback (fiberSubfunctor F i).ι
      { app := fun _ ↦ ↾fun _ ↦ PUnit.unit }
      { app := fun X ↦ ↾fun x ↦ F.map (terminal.from X) x
        naturality := fun X Y f ↦ by
          ext x
          dsimp
          rw [← Functor.map_comp_apply, terminal.comp_from] }
      ((Functor.const A).map (↾fun _ : PUnit ↦ i)) := by
  refine IsPullback.of_isLimit' ⟨by ext X ⟨x, hx⟩; exact hx⟩ ?_
  refine PullbackCone.IsLimit.mk _
    (fun s ↦ Subfunctor.lift s.fst fun X _ ⟨w, hw⟩ ↦ by
      have hcond := ConcreteCategory.congr_hom (congr_app s.condition X) w
      rw [← hw]
      simpa using hcond)
    (fun _ ↦ rfl)
    (fun _ ↦ by ext _ _; rfl)
    (fun s m hm _ ↦ by
      apply (cancel_mono (fiberSubfunctor F i).ι).1
      exact hm.trans (Subfunctor.lift_ι s.fst _).symm)

private lemma isIso_sigmaDesc_fiberSubfunctor (F : A ⥤ Type u) :
    IsIso (Sigma.desc fun i : F.obj (⊤_ A) ↦ (fiberSubfunctor F i).ι) := by
  let fFam : F.obj (⊤_ A) → A ⥤ Type u := fun i ↦ (fiberSubfunctor F i).toFunctor
  let g : (∐ fFam) ⟶ F := Sigma.desc fun i ↦ (fiberSubfunctor F i).ι
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  let e₁ : (∐ fFam).obj X ≅ ∐ fun i ↦ (fFam i).obj X := sigmaObjIso fFam X
  let e₂ : (∐ fun i ↦ (fFam i).obj X) ≅ Σ i, (fFam i).obj X :=
    Types.coproductIso fun i ↦ (fFam i).obj X
  let compMap : (Σ i : F.obj (⊤_ A), (fFam i).obj X) ⟶ F.obj X := ↾fun p ↦ p.2.1
  have hcomp : e₁.inv ≫ g.app X = e₂.hom ≫ compMap := by
    refine (coproductIsCoproduct (fun i ↦ (fFam i).obj X)).hom_ext fun ⟨i⟩ ↦ ?_
    change Sigma.ι (fun i ↦ (fFam i).obj X) i ≫ e₁.inv ≫ g.app X =
      Sigma.ι (fun i ↦ (fFam i).obj X) i ≫ e₂.hom ≫ compMap
    rw [← Category.assoc, ι_comp_sigmaObjIso_inv]
    have hι : (Sigma.ι fFam i).app X ≫ g.app X = (fiberSubfunctor F i).ι.app X :=
      congr_app (Sigma.ι_comp_desc (fun j ↦ (fiberSubfunctor F j).ι) i) X
    calc
      (Sigma.ι fFam i).app X ≫ g.app X
          = (fiberSubfunctor F i).ι.app X := hι
      _ = (↾fun x ↦ ⟨i, x⟩) ≫ compMap := rfl
      _ = (Sigma.ι (fun i ↦ (fFam i).obj X) i ≫ e₂.hom) ≫ compMap := by
            rw [Types.coproductIso_ι_comp_hom]
      _ = Sigma.ι (fun i ↦ (fFam i).obj X) i ≫ e₂.hom ≫ compMap := Category.assoc _ _ _
  have hbij : Function.Bijective compMap := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun x ↦ ⟨F.map (terminal.from X) x, ⟨x, rfl⟩⟩, ?_, ?_⟩
    · rintro ⟨i, ⟨x, rfl⟩⟩; rfl
    · intro x; rfl
  have hcompIso : IsIso compMap := (isIso_iff_bijective _).2 hbij
  have hgApp : g.app X = e₁.hom ≫ e₂.hom ≫ compMap := by
    rw [← Iso.inv_comp_eq]
    exact hcomp
  rw [hgApp]
  infer_instance

/-- Every functor `F : A ⥤ Type u` on a category `A` with a terminal object decomposes
canonically as the coproduct of its connected fiber subfunctors indexed by `F.obj (⊤_ A)`. -/
@[no_expose]
noncomputable def sumDecompIso (F : A ⥤ Type u) :
    F ≅ ∐ fun i : F.obj (⊤_ A) ↦ (fiberSubfunctor F i).toFunctor :=
  have := isIso_sigmaDesc_fiberSubfunctor F
  (asIso (Sigma.desc fun i : F.obj (⊤_ A) ↦ (fiberSubfunctor F i).ι)).symm

@[reassoc (attr := simp)]
theorem ι_sumDecompIso_inv (F : A ⥤ Type u) (i : F.obj (⊤_ A)) :
    Sigma.ι (fun j : F.obj (⊤_ A) ↦ (fiberSubfunctor F j).toFunctor) i ≫
        (sumDecompIso F).inv =
      (fiberSubfunctor F i).ι :=
  Sigma.ι_comp_desc _ _

@[simp]
theorem sumDecompIso_hom_app_apply (F : A ⥤ Type u) (X : A) (x : F.obj X) :
    (sumDecompIso F).hom.app X x =
      (Sigma.ι (fun i : F.obj (⊤_ A) ↦ (fiberSubfunctor F i).toFunctor)
        (F.map (terminal.from X) x)).app X ⟨x, rfl⟩ := by
  apply (injective_of_mono ((sumDecompIso F).inv.app X))
  have hL : (sumDecompIso F).inv.app X ((sumDecompIso F).hom.app X x) = x :=
    ConcreteCategory.congr_hom (congr_app (sumDecompIso F).hom_inv_id X) x
  have hR := ConcreteCategory.congr_hom
    (congr_app (ι_sumDecompIso_inv F (F.map (terminal.from X) x)) X) ⟨x, rfl⟩
  rw [NatTrans.comp_app, types_comp_apply] at hR
  exact hL.trans hR.symm

end SumDecomposition

section Cancellation

variable {A : Type u₁} [Category.{v₁} A]

private lemma coprod_inr_mem_range_of_inl_comp {F G H : A ⥤ Type u}
    (φ : F ⨿ G ≅ F ⨿ H) (hφ : coprod.inl ≫ φ.hom = coprod.inl) (X : A) (x : G.obj X) :
    φ.hom.app X ((coprod.inr : G ⟶ F ⨿ G).app X x) ∈
      Set.range ((coprod.inr : H ⟶ F ⨿ H).app X) := by
  have hcomplL := ((Types.binaryCofan_isColimit_iff _).1
    ⟨coprodAppBinaryCofanIsColimit F G X⟩).2.2
  have hcomplR := ((Types.binaryCofan_isColimit_iff _).1
    ⟨coprodAppBinaryCofanIsColimit F H X⟩).2.2
  have hnot : φ.hom.app X ((coprod.inr : G ⟶ F ⨿ G).app X x) ∉
      Set.range ((coprod.inl : F ⟶ F ⨿ H).app X) := by
    rintro ⟨a, ha⟩
    have hinv : (coprod.inl : F ⟶ F ⨿ H) ≫ φ.inv = coprod.inl := by
      rw [← hφ, Category.assoc, φ.hom_inv_id, Category.comp_id]
    have hback := congrArg (φ.inv.app X) ha
    have hL : φ.inv.app X (φ.hom.app X ((coprod.inr : G ⟶ F ⨿ G).app X x)) =
        (coprod.inr : G ⟶ F ⨿ G).app X x :=
      ConcreteCategory.congr_hom (congr_app φ.hom_inv_id X) _
    have hR : φ.inv.app X ((coprod.inl : F ⟶ F ⨿ H).app X a) =
        (coprod.inl : F ⟶ F ⨿ G).app X a :=
      ConcreteCategory.congr_hom (congr_app hinv X) a
    rw [hL, hR] at hback
    exact (Set.disjoint_left.1 hcomplL.disjoint) ⟨a, hback⟩ ⟨x, rfl⟩
  have huniv : φ.hom.app X ((coprod.inr : G ⟶ F ⨿ G).app X x) ∈
      Set.range ((coprod.inl : F ⟶ F ⨿ H).app X) ∪
        Set.range ((coprod.inr : H ⟶ F ⨿ H).app X) := by
    dsimp at hcomplR
    rw [hcomplR.codisjoint.eq_top]
    exact Set.mem_univ _
  exact huniv.resolve_left hnot

private noncomputable def restrictCoprodHom {F G H : A ⥤ Type u}
    (φ : F ⨿ G ≅ F ⨿ H) (hφ : coprod.inl ≫ φ.hom = coprod.inl) : G ⟶ H where
  app X := ↾fun x ↦ (coprod_inr_mem_range_of_inl_comp φ hφ X x).choose
  naturality X Y f := by
    ext x
    have hinj := ((Types.binaryCofan_isColimit_iff _).1
      ⟨coprodAppBinaryCofanIsColimit F H Y⟩).2.1
    dsimp at hinj ⊢
    apply hinj
    have hspecY := (coprod_inr_mem_range_of_inl_comp φ hφ Y (G.map f x)).choose_spec
    have hspecX := (coprod_inr_mem_range_of_inl_comp φ hφ X x).choose_spec
    have hnatH := NatTrans.naturality_apply (coprod.inr : H ⟶ F ⨿ H) f
      ((coprod_inr_mem_range_of_inl_comp φ hφ X x).choose)
    have hnatG := NatTrans.naturality_apply (coprod.inr : G ⟶ F ⨿ G) f x
    have hnatφ := NatTrans.naturality_apply φ.hom f ((coprod.inr : G ⟶ F ⨿ G).app X x)
    exact hspecY.trans ((congrArg (φ.hom.app Y) hnatG).trans (hnatφ.trans
      ((congrArg ((F ⨿ H).map f) hspecX.symm).trans hnatH.symm)))

private lemma restrictCoprodHom_comp_inr {F G H : A ⥤ Type u}
    (φ : F ⨿ G ≅ F ⨿ H) (hφ : coprod.inl ≫ φ.hom = coprod.inl) :
    restrictCoprodHom φ hφ ≫ coprod.inr = coprod.inr ≫ φ.hom := by
  ext X x
  exact (coprod_inr_mem_range_of_inl_comp φ hφ X x).choose_spec

private lemma mono_coprod_inr (F G : A ⥤ Type u) : Mono (coprod.inr : G ⟶ F ⨿ G) := by
  rw [NatTrans.mono_iff_mono_app]
  intro X
  rw [mono_iff_injective]
  exact ((Types.binaryCofan_isColimit_iff _).1 ⟨coprodAppBinaryCofanIsColimit F G X⟩).2.1

/-- Cancellation of binary coproducts of type-valued functors when the isomorphism commutes with
the left coproduct injection: any isomorphism `φ : F ⨿ G ≅ F ⨿ H` satisfying
`coprod.inl ≫ φ.hom = coprod.inl` restricts to an isomorphism `G ≅ H` commuting with
`coprod.inr`. -/
@[no_expose]
noncomputable def natIsoCoprodCancelOfInl {F G H : A ⥤ Type u}
    (φ : F ⨿ G ≅ F ⨿ H) (hφ : coprod.inl ≫ φ.hom = coprod.inl) : G ≅ H := by
  have hφ' : coprod.inl ≫ φ.inv = coprod.inl := by
    rw [← hφ, Category.assoc, φ.hom_inv_id, Category.comp_id]
  have hmonoG := mono_coprod_inr F G
  have hmonoH := mono_coprod_inr F H
  exact
    { hom := restrictCoprodHom φ hφ
      inv := restrictCoprodHom φ.symm hφ'
      hom_inv_id := by
        have hr := restrictCoprodHom_comp_inr φ.symm hφ'
        rw [Iso.symm_hom] at hr
        rw [← cancel_mono (coprod.inr : G ⟶ F ⨿ G), Category.assoc, Category.id_comp,
          hr, ← Category.assoc, restrictCoprodHom_comp_inr φ hφ, Category.assoc,
          φ.hom_inv_id, Category.comp_id]
      inv_hom_id := by
        have hr := restrictCoprodHom_comp_inr φ.symm hφ'
        rw [Iso.symm_hom] at hr
        rw [← cancel_mono (coprod.inr : H ⟶ F ⨿ H), Category.assoc, Category.id_comp,
          restrictCoprodHom_comp_inr φ hφ, ← Category.assoc, hr, Category.assoc,
          φ.inv_hom_id, Category.comp_id] }

/-- The forward component of `natIsoCoprodCancelOfInl` commutes with `coprod.inr`. -/
@[reassoc (attr := simp)]
theorem natIsoCoprodCancelOfInl_hom_comp_inr {F G H : A ⥤ Type u}
    (φ : F ⨿ G ≅ F ⨿ H) (hφ : coprod.inl ≫ φ.hom = coprod.inl) :
    (natIsoCoprodCancelOfInl φ hφ).hom ≫ coprod.inr = coprod.inr ≫ φ.hom :=
  restrictCoprodHom_comp_inr φ hφ

/-- The inverse component of `natIsoCoprodCancelOfInl` commutes with `coprod.inr`. -/
@[reassoc (attr := simp)]
theorem natIsoCoprodCancelOfInl_inv_comp_inr {F G H : A ⥤ Type u}
    (φ : F ⨿ G ≅ F ⨿ H) (hφ : coprod.inl ≫ φ.hom = coprod.inl) :
    (natIsoCoprodCancelOfInl φ hφ).inv ≫ coprod.inr = coprod.inr ≫ φ.inv := by
  have hφ' : coprod.inl ≫ φ.inv = coprod.inl := by
    rw [← hφ, Category.assoc, φ.hom_inv_id, Category.comp_id]
  exact restrictCoprodHom_comp_inr φ.symm hφ'

private def natSumUnitEquivNatSumBool : ℕ ⊕ Unit ≃ ℕ ⊕ Bool where
  toFun
    | .inr () => .inl 0
    | .inl 0 => .inr false
    | .inl 1 => .inr true
    | .inl (n + 2) => .inl (n + 1)
  invFun
    | .inl 0 => .inr ()
    | .inl (n + 1) => .inl (n + 2)
    | .inr false => .inl 0
    | .inr true => .inl 1
  left_inv x := by rcases x with (_ | _ | n) | ⟨⟩ <;> rfl
  right_inv x := by rcases x with (_ | n) | (_ | _) <;> rfl

private def natAddUnitEquivNatAddBool :
    ULift.{u} ℕ ⊕ ULift.{u} Unit ≃ ULift.{u} ℕ ⊕ ULift.{u} Bool :=
  (Equiv.ulift.sumCongr Equiv.ulift).trans
    (natSumUnitEquivNatSumBool.trans (Equiv.ulift.symm.sumCongr Equiv.ulift.symm))

/-- Binary coproducts in functor categories `A ⥤ Type u` are not cancellative in general when
the isomorphism is not assumed to commute with the first injection: for any nonempty category `A`,
there exist constant functors `F, G, H : A ⥤ Type u` with `F ⨿ G ≅ F ⨿ H` yet `¬ Nonempty (G ≅ H)`.
-/
theorem exists_iso_coprod_not_iso [Nonempty A] :
    ∃ (F G H : A ⥤ Type u), Nonempty (F ⨿ G ≅ F ⨿ H) ∧ ¬ Nonempty (G ≅ H) := by
  let N : Type u := ULift.{u} ℕ
  let One : Type u := ULift.{u} Unit
  let Two : Type u := ULift.{u} Bool
  refine ⟨(Functor.const A).obj N, (Functor.const A).obj One, (Functor.const A).obj Two,
    ⟨?_⟩, ?_⟩
  · refine PreservesColimitPair.iso (Functor.const A) N One ≪≫
      (Functor.const A).mapIso (Types.binaryCoproductIso N One) ≪≫
      (Functor.const A).mapIso natAddUnitEquivNatAddBool.toIso ≪≫
      (Functor.const A).mapIso (Types.binaryCoproductIso N Two).symm ≪≫
      (PreservesColimitPair.iso (Functor.const A) N Two).symm
  · rintro ⟨ψ⟩
    let e : ULift.{u} Unit ≃ ULift.{u} Bool := (ψ.app (Classical.arbitrary A)).toEquiv
    have heq : e.symm ⟨false⟩ = e.symm ⟨true⟩ := by ext
    exact Bool.false_ne_true (congrArg ULift.down (e.symm.injective heq))

/-- Binary coproducts of endofunctors `Type u ⥤ Type u` are not cancellative in general. -/
theorem exists_iso_coprod_not_iso_endofunctor :
    ∃ (F G H : Type u ⥤ Type u), Nonempty (F ⨿ G ≅ F ⨿ H) ∧ ¬ Nonempty (G ≅ H) :=
  exists_iso_coprod_not_iso

end Cancellation

end Papers.arxiv_2407_21129
