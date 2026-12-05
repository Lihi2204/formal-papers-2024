module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Cappelletti and Andrea Montoli, "Homological lemmas in a non-pointed context",
arXiv:2405.11038 (published in Theory and Applications of Categories, Vol. 44, 2025, No. 18,
pp. 544-564), https://arxiv.org/abs/2405.11038. Original paper copyright (c) 2024-2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.CategoryTheory.RegularCategory.Coslice
public import PaperLib.CategoryTheory.RegularCategory.IdeallyExact
public import PaperLib.ModelTheory.UniversalAlgebra.Protomodular
public import PaperLib.ModelTheory.UniversalAlgebra.TopologicalDescent
public import PaperLib.Order.BooleanAlgebra.StoneCategory
public import Mathlib.Algebra.Category.BoolRing
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Order.Category.BoolAlg
public import Papers.arxiv_2405_11038.Context

import Mathlib.Algebra.CharP.Defs
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Data.Bool.Basic

/-!
# Varieties, Topological Models, Unitary Rings, and Boolean Algebras (`arXiv:2405.11038`, §3)

This module formalizes the equivalence-transport infrastructure and the first half of the algebraic
and topological examples from Section 3 of Andrea Cappelletti and Andrea Montoli, *Homological
lemmas in a non-pointed context* (`arXiv:2405.11038`,
`non-pointed_hom_lemmas_revised.tex`):

1. **Equivalence transport**: `Regular`, `IsBournProtomodular`, `IsBarrExact`, and
   `IsIdeallyExact` along categorical equivalences `C ≌ D`.
2. **Protomodular varieties and topological models with a constant**:
   `Variety.ModelCat` and `Variety.TopModelCat` over algebraic languages admitting closed
   constant terms and syntactic Bourn terms.
3. **Unitary rings (`RingCat`)**: equivalence with `Variety.ModelCat ringVariety`, regularity,
   Bourn protomodularity, Barr-exactness, ideal exactness, identification of
   `regularQuotientsOfInitial RingCat` with quotients of `ℤ`, and characterization of isomorphic
   zero parts via equality of characteristics `ringChar A = ringChar B`.
4. **Boolean algebras (`BoolAlg`)**: regularity, Bourn protomodularity, Barr-exactness, ideal
   exactness, identification of the initial object with `ULift Bool`, and proof that its zero
   subcategory consists precisely of the initial and terminal objects.

## Main declarations

- `Papers.arxiv_2405_11038.Regular.ofEquivalence`,
  `Papers.arxiv_2405_11038.IsBournProtomodular.ofEquivalence`,
  `Papers.arxiv_2405_11038.IsBarrExact.ofEquivalence`,
  `Papers.arxiv_2405_11038.IsIdeallyExact.ofEquivalence`:
  transport of regularity, protomodularity, Barr-exactness, and ideal exactness along equivalences.
- `Papers.arxiv_2405_11038.Variety.ModelCat.regular`,
  `Papers.arxiv_2405_11038.Variety.ModelCat.isRegularEpi_initial_to_terminal`,
  `Papers.arxiv_2405_11038.Variety.ModelCat.isIdeallyExact_of_satisfiesBournTerms`,
  `Papers.arxiv_2405_11038.Variety.TopModelCat.regular_of_satisfiesBournTerms`,
  `Papers.arxiv_2405_11038.Variety.TopModelCat.isBournProtomodular_of_satisfiesBournTerms`,
  `Papers.arxiv_2405_11038.Variety.TopModelCat.isRegularEpi_initial_to_terminal`,
  `Papers.arxiv_2405_11038.Variety.TopModelCat.isZeroSubcategory_regularQuotientsOfInitial`:
  general results for algebraic and topological models of protomodular varieties with constants.
- `Papers.arxiv_2405_11038.RingCat.instRegular`,
  `Papers.arxiv_2405_11038.RingCat.isBournProtomodular`,
  `Papers.arxiv_2405_11038.RingCat.isBarrExact`,
  `Papers.arxiv_2405_11038.RingCat.isIdeallyExact`,
  `Papers.arxiv_2405_11038.RingCat.isRegularEpi_iff_surjective`,
  `Papers.arxiv_2405_11038.RingCat.mem_regularQuotientsOfInitial_iff`,
  `Papers.arxiv_2405_11038.RingCat.nonempty_zeroPart_iso_iff_ringChar_eq`:
  unitary rings and characteristic classification of zero parts.
- `Papers.arxiv_2405_11038.BoolAlg.instRegular`,
  `Papers.arxiv_2405_11038.BoolAlg.isBournProtomodular`,
  `Papers.arxiv_2405_11038.BoolAlg.isBarrExact`,
  `Papers.arxiv_2405_11038.BoolAlg.isIdeallyExact`,
  `Papers.arxiv_2405_11038.BoolAlg.isInitialULiftBool`,
  `Papers.arxiv_2405_11038.BoolAlg.mem_regularQuotientsOfInitial_iff`: Boolean algebras.

## Source correspondence

Corresponds to `non-pointed_hom_lemmas_revised.tex`, Section 3
("Examples", lines 211–218):
- Varieties of universal algebras with at least one constant and their topological models:
  `Variety.ModelCat.*`, `Variety.TopModelCat.*`.
- $\mathbf{Ring}$: `RingCat.*`.
- $\mathbf{Boole}$: `BoolAlg.*`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace Papers.arxiv_2405_11038

/-! ### 1. Equivalence Transport for Regularity, Protomodularity, and Exactness -/

section EquivalenceTransport

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

private lemma isRegularEpi_of_map {X Y : C} (e : C ≌ D) (f : X ⟶ Y)
    (hf : IsRegularEpi (e.functor.map f)) : IsRegularEpi f := by
  let re := hf.regularEpi.some
  let F := e.inverse
  have hw : F.map re.left ≫ F.map (e.functor.map f) =
      F.map re.right ≫ F.map (e.functor.map f) := by
    rw [← F.map_comp, re.w, F.map_comp]
  have hc : IsColimit (Cofork.ofπ (F.map (e.functor.map f)) hw) :=
    isColimitCoforkMapOfIsColimit F re.w re.isColimit
  have hreg : IsRegularEpi (F.map (e.functor.map f)) :=
    ⟨⟨⟨F.obj re.W, F.map re.left, F.map re.right, hw, hc⟩⟩⟩
  have hnat : (e.unitIso.app X).symm.hom ≫ f =
      F.map (e.functor.map f) ≫ (e.unitIso.app Y).symm.hom := by
    exact (e.unitInv.naturality f).symm
  exact ⟨⟨RegularEpi.ofArrowIso
    (Arrow.isoMk (e.unitIso.app X).symm (e.unitIso.app Y).symm hnat)
    hreg.regularEpi.some⟩⟩

/-- Along an equivalence `e : C ≌ D`, `e.functor.map f` is a regular epimorphism if and only if
`f` is a regular epimorphism. -/
theorem isRegularEpi_map_iff_of_equivalence (e : C ≌ D) {X Y : C} (f : X ⟶ Y) :
    IsRegularEpi (e.functor.map f) ↔ IsRegularEpi f :=
  ⟨isRegularEpi_of_map e f, fun hf ↦ by
    let re := hf.regularEpi.some
    have hw : e.functor.map re.left ≫ e.functor.map f =
        e.functor.map re.right ≫ e.functor.map f := by
      rw [← e.functor.map_comp, re.w, e.functor.map_comp]
    exact ⟨⟨⟨e.functor.obj re.W, e.functor.map re.left, e.functor.map re.right, hw,
      isColimitCoforkMapOfIsColimit e.functor re.w re.isColimit⟩⟩⟩⟩

/-- Transport `Regular D` back along an equivalence `e : C ≌ D` when `C` already has finite
limits. -/
theorem Regular.ofEquivalence (e : C ≌ D) [HasFiniteLimits C] [Regular D] :
    Regular C where
  hasCoequalizer_of_isKernelPair {X Y Z f g₁ g₂} hkp := by
    have hkpD : IsKernelPair (e.functor.map f) (e.functor.map g₁) (e.functor.map g₂) :=
      hkp.map e.functor
    have : HasCoequalizer (e.functor.map g₁) (e.functor.map g₂) :=
      Regular.hasCoequalizer_of_isKernelPair hkpD
    let iso : parallelPair g₁ g₂ ⋙ e.functor ≅
        parallelPair (e.functor.map g₁) (e.functor.map g₂) :=
      diagramIsoParallelPair (parallelPair g₁ g₂ ⋙ e.functor)
    have : HasColimit (parallelPair g₁ g₂ ⋙ e.functor) :=
      (hasColimit_iff_of_iso iso).mpr inferInstance
    let _ : e.functor.IsEquivalence := e.isEquivalence_functor
    exact Adjunction.hasColimit_of_comp_equivalence (parallelPair g₁ g₂) e.functor
  regularEpiIsStableUnderBaseChange :=
    { of_isPullback {X Y Y' S f g f' g'} sq hg := by
        rw [MorphismProperty.regularEpi_iff] at hg ⊢
        have hgD : IsRegularEpi (e.functor.map g) :=
          (isRegularEpi_map_iff_of_equivalence e g).mpr hg
        have hg'D : IsRegularEpi (e.functor.map g') := by
          rw [← MorphismProperty.regularEpi_iff] at hgD ⊢
          exact Regular.regularEpiIsStableUnderBaseChange.of_isPullback (sq.map e.functor) hgD
        exact (isRegularEpi_map_iff_of_equivalence e g').mp hg'D }

/-- Transport Bourn protomodularity back along an equivalence `e : C ≌ D`. -/
theorem IsBournProtomodular.ofEquivalence (e : C ≌ D) [HasPullbacks C] [HasPullbacks D]
    (hD : IsBournProtomodular D) : IsBournProtomodular C :=
  let _ : e.functor.IsEquivalence := e.isEquivalence_functor
  IsBournProtomodular.of_reflectsIsomorphisms e.functor hD

/-- Transport Barr-exactness back along an equivalence `e : C ≌ D`. -/
theorem IsBarrExact.ofEquivalence (e : C ≌ D) [HasFiniteLimits C] (hD : IsBarrExact D) :
    IsBarrExact C := by
  have _ : Regular D := hD.regular
  have _ : Regular C := Regular.ofEquivalence e
  let _ : e.functor.IsEquivalence := e.isEquivalence_functor
  let _ : e.inverse.IsEquivalence := e.isEquivalence_inverse
  refine ⟨⟨inferInstance⟩, fun {R X} r₁ r₂ hr ↦ ?_⟩
  have hunitInv_nat {Z : C} (m : R ⟶ Z) :
      e.inverse.map (e.functor.map m) ≫ e.unitInv.app Z = e.unitInv.app R ≫ m :=
    e.unitInv.naturality m
  have hcounitInv_nat {W₁ W₂ : D} (h : W₁ ⟶ W₂) :
      e.counitInv.app W₁ ≫ e.functor.map (e.inverse.map h) = h ≫ e.counitInv.app W₂ :=
    (e.counitInv.naturality h).symm
  have htri : e.counitInv.app (e.functor.obj R) ≫ e.functor.map (e.unitInv.app R) =
      𝟙 (e.functor.obj R) := by
    have h0 : e.functor.map (e.unit.app R) ≫ e.counit.app (e.functor.obj R) =
        𝟙 (e.functor.obj R) := e.functor_unitIso_comp R
    calc
      e.counitInv.app (e.functor.obj R) ≫ e.functor.map (e.unitInv.app R)
          = 𝟙 (e.functor.obj R) ≫
              e.counitInv.app (e.functor.obj R) ≫ e.functor.map (e.unitInv.app R) :=
            (Category.id_comp _).symm
      _ = (e.functor.map (e.unit.app R) ≫ e.counit.app (e.functor.obj R)) ≫
            e.counitInv.app (e.functor.obj R) ≫ e.functor.map (e.unitInv.app R) := by
            rw [h0]
      _ = e.functor.map (e.unit.app R) ≫ (e.counit.app (e.functor.obj R) ≫
            e.counitInv.app (e.functor.obj R)) ≫ e.functor.map (e.unitInv.app R) := by
            simp only [Category.assoc]
      _ = e.functor.map (e.unit.app R) ≫ e.functor.map (e.unitInv.app R) := by
            simp
      _ = 𝟙 _ := by
            simp
  have hrD : IsInternalEqRel (e.functor.map r₁) (e.functor.map r₂) := by
    refine ⟨fun {W} u v h₁ h₂ ↦ ?_, ?_, ?_, fun {W} a b hab ↦ ?_⟩
    · have hmap {Z : C} (m : R ⟶ Z) (hm : u ≫ e.functor.map m = v ≫ e.functor.map m) :
          (e.inverse.map u ≫ e.unitInv.app R) ≫ m =
            (e.inverse.map v ≫ e.unitInv.app R) ≫ m := by
        have hcomp := congrArg e.inverse.map hm
        rw [e.inverse.map_comp, e.inverse.map_comp] at hcomp
        calc
          (e.inverse.map u ≫ e.unitInv.app R) ≫ m
              = e.inverse.map u ≫ e.unitInv.app R ≫ m := Category.assoc _ _ _
          _ = e.inverse.map u ≫ e.inverse.map (e.functor.map m) ≫ e.unitInv.app Z := by
              rw [hunitInv_nat m]
          _ = (e.inverse.map u ≫ e.inverse.map (e.functor.map m)) ≫ e.unitInv.app Z := by
              rw [Category.assoc]
          _ = (e.inverse.map v ≫ e.inverse.map (e.functor.map m)) ≫ e.unitInv.app Z := by
              rw [hcomp]
          _ = e.inverse.map v ≫ e.inverse.map (e.functor.map m) ≫ e.unitInv.app Z :=
              Category.assoc _ _ _
          _ = (e.inverse.map v ≫ e.unitInv.app R) ≫ m := by
              rw [hunitInv_nat m, Category.assoc]
      have huv := hr.hom_ext (hmap r₁ h₁) (hmap r₂ h₂)
      exact e.inverse.map_injective ((cancel_mono (e.unitInv.app R)).mp huv)
    · obtain ⟨δ, hδ₁, hδ₂⟩ := hr.refl
      exact ⟨e.functor.map δ, by rw [← e.functor.map_comp, hδ₁, e.functor.map_id],
        by rw [← e.functor.map_comp, hδ₂, e.functor.map_id]⟩
    · obtain ⟨σ, hσ₁, hσ₂⟩ := hr.symm
      exact ⟨e.functor.map σ, by rw [← e.functor.map_comp, hσ₁],
        by rw [← e.functor.map_comp, hσ₂]⟩
    · have hab' : (e.inverse.map a ≫ e.unitInv.app R) ≫ r₂ =
          (e.inverse.map b ≫ e.unitInv.app R) ≫ r₁ := by
        have hcomp := congrArg e.inverse.map hab
        rw [e.inverse.map_comp, e.inverse.map_comp] at hcomp
        calc
          (e.inverse.map a ≫ e.unitInv.app R) ≫ r₂
              = e.inverse.map a ≫ e.inverse.map (e.functor.map r₂) ≫ e.unitInv.app X := by
                rw [Category.assoc, hunitInv_nat r₂]
          _ = (e.inverse.map a ≫ e.inverse.map (e.functor.map r₂)) ≫ e.unitInv.app X := by
              rw [Category.assoc]
          _ = (e.inverse.map b ≫ e.inverse.map (e.functor.map r₁)) ≫ e.unitInv.app X := by
              rw [hcomp]
          _ = (e.inverse.map b ≫ e.unitInv.app R) ≫ r₁ := by
              rw [Category.assoc, hunitInv_nat r₁, Category.assoc]
      obtain ⟨c', hc'₁, hc'₂⟩ := hr.trans _ _ hab'
      let c : W ⟶ e.functor.obj R := e.counitInv.app W ≫ e.functor.map c'
      have hfac {Z : C} (m : R ⟶ Z) (h : W ⟶ e.functor.obj R)
          (hc : c' ≫ m = (e.inverse.map h ≫ e.unitInv.app R) ≫ m) :
          c ≫ e.functor.map m = h ≫ e.functor.map m := by
        have h1 : e.counitInv.app W ≫ e.functor.map (c' ≫ m) =
            e.counitInv.app W ≫ e.functor.map ((e.inverse.map h ≫ e.unitInv.app R) ≫ m) :=
          congrArg (fun t ↦ e.counitInv.app W ≫ e.functor.map t) hc
        rw [e.functor.map_comp, e.functor.map_comp, e.functor.map_comp] at h1
        calc
          c ≫ e.functor.map m
              = e.counitInv.app W ≫ e.functor.map c' ≫ e.functor.map m := Category.assoc _ _ _
          _ = e.counitInv.app W ≫ (e.functor.map (e.inverse.map h) ≫
                e.functor.map (e.unitInv.app R)) ≫ e.functor.map m := h1
          _ = (e.counitInv.app W ≫ e.functor.map (e.inverse.map h)) ≫
                e.functor.map (e.unitInv.app R) ≫ e.functor.map m := by
              simp only [Category.assoc]
          _ = (h ≫ e.counitInv.app (e.functor.obj R)) ≫
                e.functor.map (e.unitInv.app R) ≫ e.functor.map m := by
              rw [hcounitInv_nat h]
          _ = h ≫ (e.counitInv.app (e.functor.obj R) ≫ e.functor.map (e.unitInv.app R)) ≫
                e.functor.map m := by
              simp only [Category.assoc]
          _ = h ≫ e.functor.map m := by
              rw [htri, Category.id_comp]
      exact ⟨c, hfac r₁ a hc'₁, hfac r₂ b hc'₂⟩
  obtain ⟨Y, f, hkp⟩ := hD.exists_isKernelPair hrD
  have hkpInv := hkp.map e.inverse
  refine ⟨e.inverse.obj Y, e.unit.app X ≫ e.inverse.map f, ?_⟩
  refine IsPullback.of_iso hkpInv (e.unitIso.app R).symm (e.unitIso.app X).symm
    (e.unitIso.app X).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

/-- Transport ideal exactness back along an equivalence `e : C ≌ D`. -/
theorem IsIdeallyExact.ofEquivalence (e : C ≌ D) [HasFiniteLimits C] [HasFiniteCoproducts C]
    (hD : IsIdeallyExact D) : IsIdeallyExact C := by
  have _ : Regular D := hD.regular
  have _ : Regular C := Regular.ofEquivalence e
  have _ : HasFiniteCoproducts D := hD.hasFiniteCoproducts
  let _ : e.functor.IsEquivalence := e.isEquivalence_functor
  rw [isIdeallyExact_iff_of_limits]
  refine ⟨IsBarrExact.ofEquivalence e hD.isBarrExact,
    IsBournProtomodular.ofEquivalence e hD.isBournProtomodular, ?_⟩
  have hI : IsInitial (e.functor.obj (⊥_ C)) := IsInitial.isInitialObj e.functor _ initialIsInitial
  have hT : IsTerminal (e.functor.obj (⊤_ C)) :=
    IsTerminal.isTerminalObj e.functor _ terminalIsTerminal
  have hreg : IsRegularEpi (e.functor.map (terminal.from (⊥_ C))) :=
    hD.isRegularEpi_initial_to_terminal hI hT _
  exact (isRegularEpi_map_iff_of_equivalence e _).mp hreg

end EquivalenceTransport

/-! ### 2. Protomodular Varieties and Topological Models with Constants -/

section VarietiesAndTopologicalModels

open FirstOrder FirstOrder.Language

variable {L : Language.{u, v}} [L.IsAlgebraic] (V : L.Variety)

/-- The category of models `Variety.ModelCat V` of any variety `V` over an algebraic language is
regular. -/
theorem Variety.ModelCat.regular : Regular (Variety.ModelCat.{u, v, w} V) :=
  (FirstOrder.Language.Variety.ModelCat.isBarrExact V).regular

/-- In the category of models of any variety `V` over an algebraic language `L` possessing at
least one closed constant term, `terminal.from (⊥_ Variety.ModelCat.{u, v, max u w} V)` is a
regular epimorphism. -/
theorem Variety.ModelCat.isRegularEpi_initial_to_terminal (hclosed : Nonempty (L.Term Empty)) :
    IsRegularEpi (terminal.from (⊥_ Variety.ModelCat.{u, v, max u w} V)) := by
  obtain ⟨c⟩ := hclosed
  let I : Variety.ModelCat.{u, v, max u w} V := ⊥_ Variety.ModelCat.{u, v, max u w} V
  let T : Variety.ModelCat.{u, v, max u w} V := ⊤_ Variety.ModelCat.{u, v, max u w} V
  let eT : T ≅ Quasivariety.ModelCat.punitObj.{u, v, max u w} V.toQuasivariety :=
    terminalIsTerminal.uniqueUpToIso
      (Quasivariety.ModelCat.isTerminalPUnitObj V.toQuasivariety)
  have hSubT : Subsingleton T :=
    (Quasivariety.ModelCat.equivOfIso eT).toEquiv.subsingleton
      (β := PUnit.{max u w + 1})
  have hx : Nonempty I := ⟨c.realize Empty.elim⟩
  rw [Quasivariety.ModelCat.isRegularEpi_iff_surjective]
  intro y
  exact ⟨Classical.arbitrary I, hSubT.elim _ y⟩

/-- In the category of models of any variety `V` with at least one closed constant term, regular
quotients of the initial object form a zero subcategory. -/
theorem Variety.ModelCat.isZeroSubcategory_regularQuotientsOfInitial :
    IsZeroSubcategory (regularQuotientsOfInitial (Variety.ModelCat.{u, v, max u w} V)) :=
  Papers.arxiv_2405_11038.isZeroSubcategory_regularQuotientsOfInitial

/-- Any variety `V` over an algebraic language with at least one closed constant term and
syntactic Bourn terms has an ideally exact category of models `Variety.ModelCat V`. -/
theorem Variety.ModelCat.isIdeallyExact_of_satisfiesBournTerms {bt : L.BournTerms}
    (hbt : SatisfiesBournTerms V.toQuasivariety bt) (hclosed : Nonempty (L.Term Empty)) :
    IsIdeallyExact (Variety.ModelCat.{u, v, max u w} V) := by
  rw [isIdeallyExact_iff_of_limits]
  exact ⟨FirstOrder.Language.Variety.ModelCat.isBarrExact V,
    FirstOrder.Language.Variety.isBournProtomodular_of_satisfiesBournTerms hbt,
    Variety.ModelCat.isRegularEpi_initial_to_terminal V hclosed⟩

/-- The category of topological models `Variety.TopModelCat V` of any variety satisfying syntactic
Bourn terms is regular. -/
theorem Variety.TopModelCat.regular_of_satisfiesBournTerms {bt : L.BournTerms}
    (hbt : SatisfiesBournTerms V.toQuasivariety bt) :
    Regular (Variety.TopModelCat.{u, v, w} V) :=
  FirstOrder.Language.Variety.TopModelCat.regular_of_satisfiesBournTerms hbt

/-- The category of topological models `Variety.TopModelCat V` of any variety satisfying syntactic
Bourn terms is Bourn-protomodular. -/
theorem Variety.TopModelCat.isBournProtomodular_of_satisfiesBournTerms {bt : L.BournTerms}
    (hbt : SatisfiesBournTerms V.toQuasivariety bt) :
    IsBournProtomodular (Variety.TopModelCat.{u, v, w} V) :=
  FirstOrder.Language.Variety.TopModelCat.isBournProtomodular_of_satisfiesBournTerms hbt

/-- In the category of topological models `Variety.TopModelCat V` of any variety satisfying
syntactic Bourn terms and having at least one closed constant term, `0 ⟶ 1` is a regular
epimorphism. -/
theorem Variety.TopModelCat.isRegularEpi_initial_to_terminal {bt : L.BournTerms}
    (hbt : SatisfiesBournTerms V.toQuasivariety bt) (hclosed : Nonempty (L.Term Empty)) :
    IsRegularEpi (terminal.from (⊥_ Variety.TopModelCat.{u, v, max u w} V)) := by
  obtain ⟨t₀⟩ := hclosed
  let I : Variety.TopModelCat.{u, v, max u w} V := ⊥_ Variety.TopModelCat.{u, v, max u w} V
  let T : Variety.TopModelCat.{u, v, max u w} V := ⊤_ Variety.TopModelCat.{u, v, max u w} V
  let eI : Variety.TopModelCat.freeEmptyObj.{u, v, w} V ≅ I :=
    (Variety.TopModelCat.isInitialFreeEmpty V).uniqueUpToIso initialIsInitial
  let eT : T ≅ Variety.TopModelCat.punitObj.{u, v, max u w} V :=
    terminalIsTerminal.uniqueUpToIso (Variety.TopModelCat.isTerminalPUnitObj V)
  have hneI : Nonempty I := ⟨eI.hom.hom (t₀.realize Empty.elim)⟩
  have hSubT : Subsingleton T :=
    (Variety.TopModelCat.equivOfIso eT).toEquiv.subsingleton (β := PUnit.{max u w + 1})
  refine (Variety.TopModelCat.isRegularEpi_iff_isOpenMap_and_surjective hbt
    (terminal.from I)).mpr ⟨fun U _ ↦ ?_, fun y ↦ ⟨Classical.arbitrary I, hSubT.elim _ y⟩⟩
  by_cases hU : U.Nonempty
  · obtain ⟨x, hx⟩ := hU
    have huniv : (terminal.from I).hom '' U = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ ⟨x, hx, hSubT.elim _ y⟩
    rw [huniv]
    exact isOpen_univ
  · rw [Set.not_nonempty_iff_eq_empty.mp hU, Set.image_empty]
    exact isOpen_empty

/-- In the category of topological models `Variety.TopModelCat V` of any variety satisfying
syntactic Bourn terms, regular quotients of the initial object form a zero subcategory. -/
theorem Variety.TopModelCat.isZeroSubcategory_regularQuotientsOfInitial {bt : L.BournTerms}
    (hbt : SatisfiesBournTerms V.toQuasivariety bt) :
    IsZeroSubcategory (regularQuotientsOfInitial (Variety.TopModelCat.{u, v, max u w} V)) := by
  have _ : Regular (Variety.TopModelCat.{u, v, max u w} V) :=
    FirstOrder.Language.Variety.TopModelCat.regular_of_satisfiesBournTerms hbt
  exact Papers.arxiv_2405_11038.isZeroSubcategory_regularQuotientsOfInitial

/-- The category of topological unitary rings is regular. -/
theorem ringVariety_topModelCat_regular :
    Regular (Variety.TopModelCat.{0, 0, w} ringVariety) :=
  FirstOrder.Language.ringVariety_topModelCat_regular

/-- The category of topological unitary rings is Bourn-protomodular. -/
theorem ringVariety_topModelCat_isBournProtomodular :
    IsBournProtomodular (Variety.TopModelCat.{0, 0, w} ringVariety) :=
  FirstOrder.Language.ringVariety_topModelCat_isBournProtomodular

/-- In topological unitary rings, the initial-to-terminal morphism is a regular epimorphism. -/
theorem ringVariety_topModelCat_isRegularEpi_initial_to_terminal :
    IsRegularEpi (terminal.from (⊥_ Variety.TopModelCat.{0, 0, w} ringVariety)) :=
  Variety.TopModelCat.isRegularEpi_initial_to_terminal ringVariety
    ringVariety_satisfiesBournTerms ⟨(0 : Language.ring.Term Empty)⟩

/-- In topological unitary rings, regular quotients of the initial object form a zero subcategory.
-/
theorem ringVariety_topModelCat_isZeroSubcategory_regularQuotientsOfInitial :
    IsZeroSubcategory
      (regularQuotientsOfInitial (Variety.TopModelCat.{0, 0, w} ringVariety)) :=
  Variety.TopModelCat.isZeroSubcategory_regularQuotientsOfInitial
    ringVariety ringVariety_satisfiesBournTerms

end VarietiesAndTopologicalModels

/-! ### 3. Unitary Rings (`RingCat`) -/

namespace RingCat

open FirstOrder FirstOrder.Language

section EquivalenceAndStructure

/-- Convert a ring homomorphism into a `Language.ring` homomorphism. -/
def ringHomToLanguageHom {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
    @FirstOrder.Language.Hom Language.ring R S
      (ringStructureOfRing R) (ringStructureOfRing S) :=
  let _ : Language.ring.Structure R := ringStructureOfRing R
  let _ : Language.ring.Structure S := ringStructureOfRing S
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  let _ := FirstOrder.Ring.compatibleRingOfRing S
  { toFun := f
    map_fun' := fun {n} op x ↦ by
      cases op with
      | add => exact f.map_add (x 0) (x 1)
      | mul => exact f.map_mul (x 0) (x 1)
      | neg => exact f.map_neg (x 0)
      | zero => exact f.map_zero
      | one => exact f.map_one
    map_rel' := fun r _ ↦ Empty.elim r }

/-- Extract a `_root_.Ring` instance from a `Language.ring.Structure` satisfying the eight
minimal ring axioms. -/
@[instance_reducible]
def ringOfAxioms (M : Type u) [Language.ring.Structure M]
    (hax : ∀ ax : RingEquationalAxiom,
      SatisfiesEquation M ax.toFinEquation.2.1 ax.toFinEquation.2.2) : _root_.Ring M :=
  let _ := FirstOrder.Ring.addOfRingStructure M
  let _ := FirstOrder.Ring.mulOfRingStructure M
  let _ := FirstOrder.Ring.negOfRingStructure M
  let _ := FirstOrder.Ring.zeroOfRingStructure M
  let _ := FirstOrder.Ring.oneOfRingStructure M
  let _ := FirstOrder.Ring.compatibleRingOfRingStructure M
  have h (ax : RingEquationalAxiom) := satisfiesEquation_iff.mp (hax ax)
  _root_.Ring.ofMinimalAxioms
    (fun a b c ↦ by
      have h0 : ((Term.var 0 + Term.var 1) + Term.var 2 : Language.ring.Term (Fin 3)).realize
          ![a, b, c] =
        (Term.var 0 + (Term.var 1 + Term.var 2) : Language.ring.Term (Fin 3)).realize ![a, b, c] :=
        h .addAssoc ![a, b, c]
      simpa using h0)
    (fun a ↦ by
      have h0 : (0 + Term.var 0 : Language.ring.Term (Fin 1)).realize ![a] =
        (Term.var 0 : Language.ring.Term (Fin 1)).realize ![a] := h .zeroAdd ![a]
      simpa using h0)
    (fun a ↦ by
      have h0 : (-Term.var 0 + Term.var 0 : Language.ring.Term (Fin 1)).realize ![a] =
        (0 : Language.ring.Term (Fin 1)).realize ![a] := h .negAddCancel ![a]
      simpa using h0)
    (fun a b c ↦ by
      have h0 : ((Term.var 0 * Term.var 1) * Term.var 2 : Language.ring.Term (Fin 3)).realize
          ![a, b, c] =
        (Term.var 0 * (Term.var 1 * Term.var 2) : Language.ring.Term (Fin 3)).realize ![a, b, c] :=
        h .mulAssoc ![a, b, c]
      simpa using h0)
    (fun a ↦ by
      have h0 : (1 * Term.var 0 : Language.ring.Term (Fin 1)).realize ![a] =
        (Term.var 0 : Language.ring.Term (Fin 1)).realize ![a] := h .oneMul ![a]
      simpa using h0)
    (fun a ↦ by
      have h0 : (Term.var 0 * 1 : Language.ring.Term (Fin 1)).realize ![a] =
        (Term.var 0 : Language.ring.Term (Fin 1)).realize ![a] := h .mulOne ![a]
      simpa using h0)
    (fun a b c ↦ by
      have h0 : (Term.var 0 * (Term.var 1 + Term.var 2) : Language.ring.Term (Fin 3)).realize
          ![a, b, c] =
        (Term.var 0 * Term.var 1 + Term.var 0 * Term.var 2 : Language.ring.Term (Fin 3)).realize
          ![a, b, c] := h .leftDistrib ![a, b, c]
      simpa using h0)
    (fun a b c ↦ by
      have h0 : ((Term.var 0 + Term.var 1) * Term.var 2 : Language.ring.Term (Fin 3)).realize
          ![a, b, c] =
        (Term.var 0 * Term.var 2 + Term.var 1 * Term.var 2 : Language.ring.Term (Fin 3)).realize
          ![a, b, c] := h .rightDistrib ![a, b, c]
      simpa using h0)

/-- Extract a `_root_.Ring` instance from a `Language.ring.Structure` modeling `ringVariety`. -/
@[instance_reducible]
def ringOfModel (M : Type u) [Language.ring.Structure M] (hM : ringVariety.Models M) :
    _root_.Ring M :=
  ringOfAxioms M fun ax ↦ hM ax.toFinEquation ⟨ax, rfl⟩

/-- Convert a `Language.ring` homomorphism between models satisfying the ring axioms into a ring
homomorphism. -/
def languageHomToRingHom {M N : Type u} [sM : Language.ring.Structure M]
    [sN : Language.ring.Structure N]
    (hM : ∀ ax : RingEquationalAxiom,
      SatisfiesEquation M ax.toFinEquation.2.1 ax.toFinEquation.2.2)
    (hN : ∀ ax : RingEquationalAxiom,
      SatisfiesEquation N ax.toFinEquation.2.1 ax.toFinEquation.2.2)
    (f : M →[Language.ring] N) :
    @RingHom M N (ringOfAxioms M hM).toNonAssocSemiring (ringOfAxioms N hN).toNonAssocSemiring :=
  let _ : _root_.Ring M := ringOfAxioms M hM
  let _ : _root_.Ring N := ringOfAxioms N hN
  { toFun := f
    map_one' := by
      change f (sM.funMap FirstOrder.Ring.oneFunc ![]) = sN.funMap FirstOrder.Ring.oneFunc ![]
      rw [f.map_fun]
      exact congrArg (sN.funMap FirstOrder.Ring.oneFunc) (Subsingleton.elim _ _)
    map_mul' := fun x y ↦ by
      change f (sM.funMap FirstOrder.Ring.mulFunc ![x, y]) =
        sN.funMap FirstOrder.Ring.mulFunc ![f x, f y]
      rw [f.map_fun]
      exact congrArg (sN.funMap FirstOrder.Ring.mulFunc) (funext fun i ↦ by fin_cases i <;> rfl)
    map_zero' := by
      change f (sM.funMap FirstOrder.Ring.zeroFunc ![]) = sN.funMap FirstOrder.Ring.zeroFunc ![]
      rw [f.map_fun]
      exact congrArg (sN.funMap FirstOrder.Ring.zeroFunc) (Subsingleton.elim _ _)
    map_add' := fun x y ↦ by
      change f (sM.funMap FirstOrder.Ring.addFunc ![x, y]) =
        sN.funMap FirstOrder.Ring.addFunc ![f x, f y]
      rw [f.map_fun]
      exact congrArg (sN.funMap FirstOrder.Ring.addFunc) (funext fun i ↦ by fin_cases i <;> rfl) }

/-- Identity `Language.ring` equivalence between `ringStructureOfRing M` (via `ringOfAxioms`) and
the original `Language.ring.Structure M`. -/
def ringModelEquivSelf (M : Type u) [sM : Language.ring.Structure M]
    (hM : ∀ ax : RingEquationalAxiom,
      SatisfiesEquation M ax.toFinEquation.2.1 ax.toFinEquation.2.2) :
    @Language.Equiv Language.ring M M (@ringStructureOfRing M (ringOfAxioms M hM)) sM :=
  let _ : _root_.Ring M := ringOfAxioms M hM
  @Language.Equiv.mk Language.ring M M (@ringStructureOfRing M (ringOfAxioms M hM)) sM
    (Equiv.refl M)
    (fun {n} (op : Language.ring.Functions n) x ↦
      match n, op with
      | _, .add => by
        change sM.funMap FirstOrder.Ring.addFunc ![x 0, x 1] =
          sM.funMap FirstOrder.Ring.addFunc (id ∘ x)
        exact congrArg (sM.funMap FirstOrder.Ring.addFunc) (funext fun i ↦ by fin_cases i <;> rfl)
      | _, .mul => by
        change sM.funMap FirstOrder.Ring.mulFunc ![x 0, x 1] =
          sM.funMap FirstOrder.Ring.mulFunc (id ∘ x)
        exact congrArg (sM.funMap FirstOrder.Ring.mulFunc) (funext fun i ↦ by fin_cases i <;> rfl)
      | _, .neg => by
        change sM.funMap FirstOrder.Ring.negFunc ![x 0] =
          sM.funMap FirstOrder.Ring.negFunc (id ∘ x)
        exact congrArg (sM.funMap FirstOrder.Ring.negFunc) (funext fun i ↦ by fin_cases i; rfl)
      | _, .zero => by
        change sM.funMap FirstOrder.Ring.zeroFunc ![] = sM.funMap FirstOrder.Ring.zeroFunc (id ∘ x)
        exact congrArg (sM.funMap FirstOrder.Ring.zeroFunc) (Subsingleton.elim ![] (id ∘ x))
      | _, .one => by
        change sM.funMap FirstOrder.Ring.oneFunc ![] = sM.funMap FirstOrder.Ring.oneFunc (id ∘ x)
        exact congrArg (sM.funMap FirstOrder.Ring.oneFunc) (Subsingleton.elim ![] (id ∘ x)))
    (fun r _ ↦ Empty.elim r)

/-- Every `_root_.Ring` with `ringStructureOfRing R` models `ringVariety`. -/
lemma ringModels_of_ring (R : Type u) [_root_.Ring R] :
    @Variety.Models Language.ring ringVariety R (ringStructureOfRing R) := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  rw [ringVariety.models_iff_mem_modelsFinEquations]
  exact mem_ringClass_iff.mpr ⟨inferInstance, rfl⟩

/-- Functor `RingCat.{u} ⥤ Variety.ModelCat.{0, 0, u} ringVariety`. -/
def toModelCat : RingCat.{u} ⥤ Variety.ModelCat.{0, 0, u} ringVariety where
  obj R :=
    let _ : Language.ring.Structure R := ringStructureOfRing R
    Quasivariety.ModelCat.of ringVariety.toQuasivariety R
      ((ringVariety.toQuasivariety_models_iff R).mpr (ringModels_of_ring R))
  map {R S} f := Quasivariety.ModelCat.ofHom
    (A := let _ : Language.ring.Structure R := ringStructureOfRing R
      Quasivariety.ModelCat.of ringVariety.toQuasivariety R
        ((ringVariety.toQuasivariety_models_iff R).mpr (ringModels_of_ring R)))
    (B := let _ : Language.ring.Structure S := ringStructureOfRing S
      Quasivariety.ModelCat.of ringVariety.toQuasivariety S
        ((ringVariety.toQuasivariety_models_iff S).mpr (ringModels_of_ring S)))
    (ringHomToLanguageHom (R := R.carrier) (S := S.carrier) f.hom)
  map_id _ := Quasivariety.ModelCat.hom_ext fun _ ↦ rfl
  map_comp _ _ := Quasivariety.ModelCat.hom_ext fun _ ↦ rfl

/-- Inverse functor `Variety.ModelCat.{0, 0, u} ringVariety ⥤ RingCat.{u}`. -/
def ofModelCat : Variety.ModelCat.{0, 0, u} ringVariety ⥤ RingCat.{u} where
  obj M := @RingCat.of M (ringOfModel M M.models_variety)
  map {M N} f := @RingCat.ofHom M N (ringOfModel M M.models_variety)
    (ringOfModel N N.models_variety)
    (languageHomToRingHom (fun ax ↦ M.models_variety ax.toFinEquation ⟨ax, rfl⟩)
      (fun ax ↦ N.models_variety ax.toFinEquation ⟨ax, rfl⟩) f.hom)
  map_id _ := RingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  map_comp _ _ := RingCat.hom_ext (RingHom.ext fun _ ↦ rfl)

/-- Categorical equivalence `RingCat.{u} ≌ Variety.ModelCat.{0, 0, u} ringVariety`. -/
def equivModelCat :
    RingCat.{u} ≌ Variety.ModelCat.{0, 0, u} ringVariety where
  functor := toModelCat
  inverse := ofModelCat
  unitIso := NatIso.ofComponents
    (fun R ↦
      let inst' : _root_.Ring R := @ringOfModel R (ringStructureOfRing R) (ringModels_of_ring R)
      ⟨@RingCat.ofHom R R R.ring inst'
        (@RingHom.mk R R R.ring.toNonAssocSemiring inst'.toNonAssocSemiring
          ⟨⟨id, by rfl⟩, fun _ _ ↦ rfl⟩ rfl fun _ _ ↦ rfl),
       @RingCat.ofHom R R inst' R.ring
        (@RingHom.mk R R inst'.toNonAssocSemiring R.ring.toNonAssocSemiring
          ⟨⟨id, by rfl⟩, fun _ _ ↦ rfl⟩ rfl fun _ _ ↦ rfl),
       RingCat.hom_ext (RingHom.ext fun _ ↦ rfl),
       @RingCat.hom_ext (@RingCat.of R inst') (@RingCat.of R inst') _ _
         (RingHom.ext fun _ ↦ rfl)⟩)
    (fun _ ↦ RingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
  counitIso := NatIso.ofComponents
    (fun M ↦ Quasivariety.ModelCat.isoOfEquiv
      (ringModelEquivSelf M fun ax ↦ M.models_variety ax.toFinEquation ⟨ax, rfl⟩))
    (fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)
  functor_unitIso_comp _ := Quasivariety.ModelCat.hom_ext fun _ ↦ rfl

/-- `_root_.RingCat.{u}` is a regular category. -/
noncomputable scoped instance instRegular : Regular _root_.RingCat.{u} :=
  Regular.ofEquivalence equivModelCat

/-- `_root_.RingCat.{u}` is Bourn-protomodular. -/
theorem isBournProtomodular : IsBournProtomodular _root_.RingCat.{u} :=
  IsBournProtomodular.ofEquivalence equivModelCat ringVariety_isBournProtomodular

/-- `_root_.RingCat.{u}` is Barr-exact. -/
theorem isBarrExact : IsBarrExact _root_.RingCat.{u} :=
  IsBarrExact.ofEquivalence equivModelCat
    (FirstOrder.Language.Variety.ModelCat.isBarrExact ringVariety)

/-- `_root_.RingCat.{u}` is ideally exact. -/
theorem isIdeallyExact : IsIdeallyExact _root_.RingCat.{u} :=
  IsIdeallyExact.ofEquivalence equivModelCat
    (Variety.ModelCat.isIdeallyExact_of_satisfiesBournTerms
      ringVariety ringVariety_satisfiesBournTerms ⟨(0 : Language.ring.Term Empty)⟩)

/-- A morphism in `_root_.RingCat.{u}` is a regular epimorphism if and only if it is surjective. -/
theorem isRegularEpi_iff_surjective {R S : _root_.RingCat.{u}} (f : R ⟶ S) :
    IsRegularEpi f ↔ Function.Surjective f := by
  rw [← isRegularEpi_map_iff_of_equivalence equivModelCat f,
    Quasivariety.ModelCat.isRegularEpi_iff_surjective]
  exact ⟨fun h y ↦ h y, fun h y ↦ h y⟩

/-- In `_root_.RingCat.{u}`, `terminal.from (⊥_ _root_.RingCat.{u})` is a regular epimorphism. -/
theorem isRegularEpi_initial_to_terminal :
    IsRegularEpi (terminal.from (⊥_ _root_.RingCat.{u})) :=
  isIdeallyExact.isRegularEpi_initial_to_terminal initialIsInitial terminalIsTerminal _

/-- Regular quotients of the initial object form a zero subcategory of `_root_.RingCat.{u}`. -/
scoped instance isZeroSubcategory_regularQuotientsOfInitial :
    IsZeroSubcategory (regularQuotientsOfInitial _root_.RingCat.{u}) :=
  Papers.arxiv_2405_11038.isZeroSubcategory_regularQuotientsOfInitial

end EquivalenceAndStructure

section InitialAndCharacteristic

/-- `_root_.RingCat.of (ULift.{u} ℤ)` is an initial object in `_root_.RingCat.{u}`. -/
def isInitialULiftInt : IsInitial (_root_.RingCat.of (ULift.{u} ℤ)) :=
  IsInitial.ofUnique (h := fun R ↦
    ⟨⟨_root_.RingCat.ofHom ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)⟩, fun _ ↦ by
      ext : 1
      rw [← RingHom.cancel_right (f := (ULift.ringEquiv.{0, u} (R := ℤ)).symm.toRingHom)
        (hf := ULift.ringEquiv.symm.surjective)]
      apply RingHom.ext_int⟩)

private lemma initial_to_eq_comp_cast {R : _root_.RingCat.{u}} :
    ∃ e : _root_.RingCat.of (ULift.{u} ℤ) ≅ ⊥_ _root_.RingCat.{u},
      e.hom ≫ initial.to R =
        _root_.RingCat.ofHom ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom) :=
  ⟨isInitialULiftInt.uniqueUpToIso initialIsInitial, isInitialULiftInt.hom_ext _ _⟩

/-- A unitary ring `Z` belongs to `regularQuotientsOfInitial _root_.RingCat.{u}` if and only if
`Int.castRingHom Z : ℤ →+* Z` is surjective (i.e., `Z` is a quotient of `ℤ`). -/
theorem mem_regularQuotientsOfInitial_iff (Z : _root_.RingCat.{u}) :
    regularQuotientsOfInitial _root_.RingCat.{u} Z ↔ Function.Surjective (Int.castRingHom Z) := by
  obtain ⟨e, he⟩ := initial_to_eq_comp_cast (R := Z)
  rw [regularQuotientsOfInitial_iff]
  have h1 : IsRegularEpi (initial.to Z) ↔ IsRegularEpi (e.hom ≫ initial.to Z) := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · exact ⟨⟨RegularEpi.ofArrowIso (Arrow.isoMk e.symm (Iso.refl Z) (by simp))
        (IsRegularEpi.getStruct (initial.to Z))⟩⟩
    · exact ⟨⟨RegularEpi.ofArrowIso (Arrow.isoMk e (Iso.refl Z) (by simp))
        (IsRegularEpi.getStruct (e.hom ≫ initial.to Z))⟩⟩
  rw [h1, he, isRegularEpi_iff_surjective]
  refine ⟨fun hs z ↦ ?_, fun hs z ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hs z
    exact ⟨k.down, hk⟩
  · obtain ⟨k, hk⟩ := hs z
    exact ⟨ULift.up k, hk⟩

private lemma int_cast_range_iso_zeroPart (A : _root_.RingCat.{u}) :
    Nonempty ((zeroFunctor (regularQuotientsOfInitial _root_.RingCat.{u})).obj A ≅
      _root_.RingCat.of (Int.castRingHom A).range) := by
  let Z0 := regularQuotientsOfInitial _root_.RingCat.{u}
  let R := _root_.RingCat.of (Int.castRingHom A).range
  have hR_mem : Z0 R := by
    change regularQuotientsOfInitial _root_.RingCat.{u} R
    rw [mem_regularQuotientsOfInitial_iff]
    intro ⟨y, k, hk⟩
    exact ⟨k, Subtype.ext hk⟩
  let ι : R ⟶ A := _root_.RingCat.ofHom (Int.castRingHom A).range.subtype
  have hmono_ι : Mono ι := by
    change Mono (_root_.RingCat.ofHom (Int.castRingHom A).range.subtype)
    exact ConcreteCategory.mono_of_injective _ Subtype.coe_injective
  have hZ_A : Z0 ((zeroFunctor Z0).obj A) := zeroFunctor_obj_mem Z0 A
  obtain ⟨φ, hφ, _⟩ := existsUnique_factor_of_mem_mono Z0 hZ_A hR_mem
    ((zeroCounit Z0).app A) ι
  obtain ⟨ψ, hψ, _⟩ := existsUnique_factor_of_mem_mono Z0 hR_mem hZ_A
    ι ((zeroCounit Z0).app A)
  exact ⟨{ hom := ψ, inv := φ
           hom_inv_id := hom_ext_of_mem Z0 hZ_A (ψ ≫ φ) (𝟙 ((zeroFunctor Z0).obj A))
           inv_hom_id := hom_ext_of_mem Z0 hR_mem (φ ≫ ψ) (𝟙 R) }⟩

/-- Two unitary rings `A` and `B` have isomorphic zero parts in `RingCat.{u}` if and only if they
have the same characteristic (`ringChar A = ringChar B`). -/
theorem nonempty_zeroPart_iso_iff_ringChar_eq (A B : RingCat.{u}) :
    Nonempty ((zeroFunctor (regularQuotientsOfInitial RingCat.{u})).obj A ≅
      (zeroFunctor (regularQuotientsOfInitial RingCat.{u})).obj B) ↔
      ringChar A = ringChar B := by
  obtain ⟨eA⟩ := int_cast_range_iso_zeroPart A
  obtain ⟨eB⟩ := int_cast_range_iso_zeroPart B
  have hIso : Nonempty ((zeroFunctor (regularQuotientsOfInitial RingCat.{u})).obj A ≅
      (zeroFunctor (regularQuotientsOfInitial RingCat.{u})).obj B) ↔
      Nonempty (RingCat.of (Int.castRingHom A).range ≅ RingCat.of (Int.castRingHom B).range) :=
    ⟨fun ⟨e⟩ ↦ ⟨eA.symm ≪≫ e ≪≫ eB⟩, fun ⟨e⟩ ↦ ⟨eA ≪≫ e ≪≫ eB.symm⟩⟩
  rw [hIso, ringChar.eq_iff]
  constructor
  · rintro ⟨e⟩
    refine ⟨fun n ↦ ?_⟩
    have hA : (n : (Int.castRingHom A).range) = 0 ↔ (n : A) = 0 := by
      simp [Subtype.ext_iff]
    have hB : (n : (Int.castRingHom B).range) = 0 ↔ (n : B) = 0 := by
      simp [Subtype.ext_iff]
    rw [← CharP.cast_eq_zero_iff (↑B) (ringChar ↑B) n, ← hA, ← hB]
    constructor
    · intro h
      have h0 := congrArg e.hom.hom h
      simpa only [map_natCast, map_zero] using h0
    · intro h
      have h0 := congrArg e.inv.hom h
      simpa only [map_natCast, map_zero] using h0
  · intro hchar
    have hnat : ∀ n : ℕ, (n : A) = 0 ↔ (n : B) = 0 := fun n ↦
      (CharP.cast_eq_zero_iff (↑A) (ringChar ↑B) n).trans
        (CharP.cast_eq_zero_iff (↑B) (ringChar ↑B) n).symm
    have hint : ∀ k : ℤ, (k : A) = 0 ↔ (k : B) = 0 := fun k ↦ by
      rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
      · simpa using hnat n
      · simpa using hnat n
    have hker : ∀ k₁ k₂ : ℤ, (k₁ : A) = (k₂ : A) ↔ (k₁ : B) = (k₂ : B) := fun k₁ k₂ ↦ by
      rw [← sub_eq_zero, ← sub_eq_zero (a := (k₁ : B)), ← Int.cast_sub, ← Int.cast_sub]
      exact hint (k₁ - k₂)
    let hx (x : (Int.castRingHom A).range) : ∃ k : ℤ, (k : A) = x.1 := RingHom.mem_range.mp x.2
    let hy (y : (Int.castRingHom B).range) : ∃ k : ℤ, (k : B) = y.1 := RingHom.mem_range.mp y.2
    let toFun : (Int.castRingHom A).range → (Int.castRingHom B).range := fun x ↦
      ⟨(((hx x).choose : ℤ) : B), (hx x).choose, rfl⟩
    let invFun : (Int.castRingHom B).range → (Int.castRingHom A).range := fun y ↦
      ⟨(((hy y).choose : ℤ) : A), (hy y).choose, rfl⟩
    have hto_eq : ∀ (k : ℤ) (x : (Int.castRingHom A).range),
        (k : A) = x.1 → (toFun x : B) = (k : B) := fun k x hk ↦ by
      dsimp [toFun]
      exact (hker (hx x).choose k).mp ((hx x).choose_spec.trans hk.symm)
    have hinv_eq : ∀ (k : ℤ) (y : (Int.castRingHom B).range),
        (k : B) = y.1 → (invFun y : A) = (k : A) := fun k y hk ↦ by
      dsimp [invFun]
      exact (hker (hy y).choose k).mpr ((hy y).choose_spec.trans hk.symm)
    let eqv : (Int.castRingHom A).range ≃+* (Int.castRingHom B).range :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun x ↦ Subtype.ext (by
          have h1 : (toFun x : B) = (((hx x).choose : ℤ) : B) := rfl
          exact (hinv_eq (hx x).choose (toFun x) h1.symm).trans (hx x).choose_spec)
        right_inv := fun y ↦ Subtype.ext (by
          have h1 : (invFun y : A) = (((hy y).choose : ℤ) : A) := rfl
          exact (hto_eq (hy y).choose (invFun y) h1.symm).trans (hy y).choose_spec)
        map_mul' := fun x₁ x₂ ↦ Subtype.ext (by
          have hmul : (((hx x₁).choose * (hx x₂).choose : ℤ) : A) = (x₁ * x₂).1 := by
            push_cast
            rw [(hx x₁).choose_spec, (hx x₂).choose_spec]
          rw [hto_eq ((hx x₁).choose * (hx x₂).choose) (x₁ * x₂) hmul]
          push_cast
          rfl)
        map_add' := fun x₁ x₂ ↦ Subtype.ext (by
          have hadd : (((hx x₁).choose + (hx x₂).choose : ℤ) : A) = (x₁ + x₂).1 := by
            push_cast
            rw [(hx x₁).choose_spec, (hx x₂).choose_spec]
          rw [hto_eq ((hx x₁).choose + (hx x₂).choose) (x₁ + x₂) hadd]
          push_cast
          rfl) }
    exact ⟨eqv.toRingCatIso⟩

end InitialAndCharacteristic

end RingCat

/-! ### 4. Boolean Algebras (`BoolAlg`) -/

namespace BoolAlg

open FirstOrder FirstOrder.Language

/-- Finitary ring equation expressing idempotence `x₀ * x₀ ≈ x₀`. -/
def boolRingIdemEq : Language.ring.FinEquation :=
  ⟨1, Term.var 0 * Term.var 0, Term.var 0⟩

/-- Equational variety of Boolean rings (`x * x ≈ x` added to `ringFinEquations`). -/
def boolRingVariety : Language.ring.Variety :=
  ⟨insert boolRingIdemEq ringFinEquations⟩

/-- Definitional equality for `BoolAlg.boolRingVariety`. -/
theorem boolRingVariety_def :
    boolRingVariety = ⟨insert boolRingIdemEq ringFinEquations⟩ := rfl

private lemma boolRingVariety_satisfiesBournTerms :
    SatisfiesBournTerms boolRingVariety.toQuasivariety ringBournTerms :=
  ringVariety_satisfiesBournTerms.mono fun M _ hM q hq ↦
    hM q (by
      rw [Variety.toQuasivariety_def] at hq ⊢
      obtain ⟨e, he, rfl⟩ := hq
      exact ⟨e, Set.mem_insert_of_mem _ he, rfl⟩)

/-- Every `BooleanRing` with `ringStructureOfRing R` models `boolRingVariety`. -/
lemma boolRingModels_of_booleanRing (R : Type u) [BooleanRing R] :
    @Variety.Models Language.ring boolRingVariety R (ringStructureOfRing R) := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  rintro e (rfl | he)
  · intro v
    dsimp only [boolRingIdemEq] at v ⊢
    change v 0 * v 0 = v 0
    exact BooleanRing.mul_self (v 0)
  · have hring : @Variety.Models Language.ring ringVariety R (ringStructureOfRing R) := by
      rw [ringVariety.models_iff_mem_modelsFinEquations]
      exact mem_ringClass_iff.mpr ⟨inferInstance, rfl⟩
    exact hring e he

/-- Extract a `BooleanRing` instance from a `Language.ring.Structure` modeling `boolRingVariety`.
-/
@[instance_reducible]
def booleanRingOfModel (M : Type u) [Language.ring.Structure M]
    (hM : boolRingVariety.Models M) : BooleanRing M :=
  let _ := FirstOrder.Ring.mulOfRingStructure M
  let _ := FirstOrder.Ring.compatibleRingOfRingStructure M
  let instR : _root_.Ring M :=
    RingCat.ringOfAxioms M fun ax ↦ hM ax.toFinEquation (Set.mem_insert_of_mem _ ⟨ax, rfl⟩)
  { instR with
    isIdempotentElem := fun a ↦ by
      have hidem := hM boolRingIdemEq (Set.mem_insert _ _) (fun _ ↦ a)
      change a * a = a
      simpa [boolRingIdemEq] using hidem }

/-- Categorical equivalence `BoolRing.{u} ≌ Variety.ModelCat.{0, 0, u} boolRingVariety`. -/
def boolRingEquivModelCat :
    BoolRing.{u} ≌ Variety.ModelCat.{0, 0, u} boolRingVariety where
  functor :=
    { obj := fun R ↦
        let _ : Language.ring.Structure R := ringStructureOfRing R
        Quasivariety.ModelCat.of boolRingVariety.toQuasivariety R
          ((boolRingVariety.toQuasivariety_models_iff R).mpr (boolRingModels_of_booleanRing R))
      map := fun {R S} f ↦ Quasivariety.ModelCat.ofHom
        (A := let _ : Language.ring.Structure R := ringStructureOfRing R
          Quasivariety.ModelCat.of boolRingVariety.toQuasivariety R
            ((boolRingVariety.toQuasivariety_models_iff R).mpr (boolRingModels_of_booleanRing R)))
        (B := let _ : Language.ring.Structure S := ringStructureOfRing S
          Quasivariety.ModelCat.of boolRingVariety.toQuasivariety S
            ((boolRingVariety.toQuasivariety_models_iff S).mpr (boolRingModels_of_booleanRing S)))
        (RingCat.ringHomToLanguageHom (R := R.carrier) (S := S.carrier) f.hom)
      map_id := fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl }
  inverse :=
    { obj := fun M ↦ @BoolRing.of M (booleanRingOfModel M M.models_variety)
      map := fun {M N} f ↦ @BoolRing.ofHom M N (booleanRingOfModel M M.models_variety)
        (booleanRingOfModel N N.models_variety)
        (RingCat.languageHomToRingHom
          (fun ax ↦ M.models_variety ax.toFinEquation (Set.mem_insert_of_mem _ ⟨ax, rfl⟩))
          (fun ax ↦ N.models_variety ax.toFinEquation (Set.mem_insert_of_mem _ ⟨ax, rfl⟩)) f.hom)
      map_id := fun _ ↦ BoolRing.hom_ext (RingHom.ext fun _ ↦ rfl)
      map_comp := fun _ _ ↦ BoolRing.hom_ext (RingHom.ext fun _ ↦ rfl) }
  unitIso := NatIso.ofComponents
    (fun R ↦
      let inst' : BooleanRing R :=
        @booleanRingOfModel R (ringStructureOfRing R) (boolRingModels_of_booleanRing R)
      ⟨@BoolRing.ofHom R R R.booleanRing inst'
        (@RingHom.mk R R R.booleanRing.toNonAssocSemiring inst'.toNonAssocSemiring
          ⟨⟨id, by rfl⟩, fun _ _ ↦ rfl⟩ rfl fun _ _ ↦ rfl),
       @BoolRing.ofHom R R inst' R.booleanRing
        (@RingHom.mk R R inst'.toNonAssocSemiring R.booleanRing.toNonAssocSemiring
          ⟨⟨id, by rfl⟩, fun _ _ ↦ rfl⟩ rfl fun _ _ ↦ rfl),
       BoolRing.hom_ext (RingHom.ext fun _ ↦ rfl),
       @BoolRing.hom_ext (@BoolRing.of R inst') (@BoolRing.of R inst') _ _
         (RingHom.ext fun _ ↦ rfl)⟩)
    (fun _ ↦ BoolRing.hom_ext (RingHom.ext fun _ ↦ rfl))
  counitIso := NatIso.ofComponents
    (fun M ↦ Quasivariety.ModelCat.isoOfEquiv
      (RingCat.ringModelEquivSelf M
        fun ax ↦ M.models_variety ax.toFinEquation (Set.mem_insert_of_mem _ ⟨ax, rfl⟩)))
    (fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)
  functor_unitIso_comp _ := Quasivariety.ModelCat.hom_ext fun _ ↦ rfl

/-- Categorical equivalence `_root_.BoolAlg.{u} ≌ Variety.ModelCat.{0, 0, u} boolRingVariety`. -/
def equivModelCat :
    _root_.BoolAlg.{u} ≌ Variety.ModelCat.{0, 0, u} boolRingVariety :=
  boolRingCatEquivBoolAlg.symm.trans boolRingEquivModelCat

/-- `_root_.BoolAlg.{u}` is a regular category. -/
noncomputable scoped instance instRegular :
    Regular _root_.BoolAlg.{u} :=
  Regular.ofEquivalence equivModelCat

/-- `_root_.BoolAlg.{u}` is Bourn-protomodular. -/
theorem isBournProtomodular : IsBournProtomodular _root_.BoolAlg.{u} :=
  IsBournProtomodular.ofEquivalence equivModelCat
    (FirstOrder.Language.Variety.isBournProtomodular_of_satisfiesBournTerms
      boolRingVariety_satisfiesBournTerms)

/-- `_root_.BoolAlg.{u}` is Barr-exact. -/
theorem isBarrExact : IsBarrExact _root_.BoolAlg.{u} :=
  IsBarrExact.ofEquivalence equivModelCat
    (FirstOrder.Language.Variety.ModelCat.isBarrExact boolRingVariety)

/-- `_root_.BoolAlg.{u}` is ideally exact. -/
theorem isIdeallyExact : IsIdeallyExact _root_.BoolAlg.{u} :=
  IsIdeallyExact.ofEquivalence equivModelCat
    (Variety.ModelCat.isIdeallyExact_of_satisfiesBournTerms
      boolRingVariety boolRingVariety_satisfiesBournTerms ⟨(0 : Language.ring.Term Empty)⟩)

/-- A morphism in `_root_.BoolAlg.{u}` is a regular epimorphism if and only if it is surjective. -/
theorem isRegularEpi_iff_surjective {A B : _root_.BoolAlg.{u}} (f : A ⟶ B) :
    IsRegularEpi f ↔ Function.Surjective f := by
  rw [← isRegularEpi_map_iff_of_equivalence equivModelCat f,
    Quasivariety.ModelCat.isRegularEpi_iff_surjective]
  exact ⟨fun h y ↦ h y, fun h y ↦ h y⟩

/-- In `_root_.BoolAlg.{u}`, `terminal.from (⊥_ _root_.BoolAlg.{u})` is a regular epimorphism. -/
theorem isRegularEpi_initial_to_terminal :
    IsRegularEpi (terminal.from (⊥_ _root_.BoolAlg.{u})) :=
  isIdeallyExact.isRegularEpi_initial_to_terminal initialIsInitial terminalIsTerminal _

/-- Regular quotients of the initial object form a zero subcategory of `_root_.BoolAlg.{u}`. -/
scoped instance isZeroSubcategory_regularQuotientsOfInitial :
    IsZeroSubcategory (regularQuotientsOfInitial _root_.BoolAlg.{u}) :=
  Papers.arxiv_2405_11038.isZeroSubcategory_regularQuotientsOfInitial

/-- Definitional Boolean algebra structure on `ULift.{u} Bool`. -/
@[instance_reducible]
def uliftBoolAlg : BooleanAlgebra (ULift.{u} Bool) where
  le a b := a.down ≤ b.down
  lt a b := a.down < b.down
  le_refl a := le_refl a.down
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := a.down) (b := b.down)
  le_antisymm a b h1 h2 := by cases a; cases b; congr 1; exact le_antisymm h1 h2
  sup a b := ULift.up (a.down || b.down)
  le_sup_left a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> decide
  le_sup_right a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> decide
  sup_le a b c h1 h2 := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> simp_all
  inf a b := ULift.up (a.down && b.down)
  inf_le_left a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> decide
  inf_le_right a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> decide
  le_inf a b c h1 h2 := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> simp_all
  le_sup_inf a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> decide
  compl a := ULift.up (!a.down)
  bot := ULift.up false
  top := ULift.up true
  inf_compl_le_bot a := by rcases a with ⟨_ | _⟩ <;> decide
  top_le_sup_compl a := by rcases a with ⟨_ | _⟩ <;> decide
  le_top a := by rcases a with ⟨_ | _⟩ <;> decide
  bot_le a := by rcases a with ⟨_ | _⟩ <;> decide
  sdiff a b := ULift.up (a.down && !b.down)
  himp a b := ULift.up (!a.down || b.down)
  sdiff_eq a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl
  himp_eq a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl

/-- The two-element Boolean algebra `@_root_.BoolAlg.of (ULift.{u} Bool) uliftBoolAlg` is initial
in `_root_.BoolAlg.{u}`. -/
def isInitialULiftBool : IsInitial (@_root_.BoolAlg.of (ULift.{u} Bool) uliftBoolAlg) :=
  let _ : BooleanAlgebra (ULift.{u} Bool) := uliftBoolAlg
  IsInitial.ofUnique (h := fun B ↦
    ⟨⟨@_root_.BoolAlg.ofHom (ULift.{u} Bool) B uliftBoolAlg B.str
      { toFun := fun b ↦ if b.down then ⊤ else ⊥
        map_sup' := fun x y ↦ by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> simp
        map_inf' := fun x y ↦ by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> simp
        map_top' := rfl
        map_bot' := rfl }⟩,
     fun g ↦ by
      ext b
      rcases b with ⟨_ | _⟩
      · exact g.hom.map_bot'.trans rfl
      · exact g.hom.map_top'.trans rfl⟩)

/-- `_root_.BoolAlg.of PUnit.{u + 1}` is terminal in `_root_.BoolAlg.{u}`. -/
def isTerminalPUnit : IsTerminal (_root_.BoolAlg.of PUnit.{u + 1}) :=
  IsTerminal.ofUnique (h := fun A ↦
    ⟨⟨_root_.BoolAlg.ofHom
      { toFun := fun _ ↦ PUnit.unit
        map_sup' := fun _ _ ↦ rfl
        map_inf' := fun _ _ ↦ rfl
        map_top' := rfl
        map_bot' := rfl }⟩,
      fun _ ↦ by ext⟩)

/-- In `_root_.BoolAlg.{u}`, the zero subcategory `regularQuotientsOfInitial _root_.BoolAlg.{u}`
consists precisely of the objects isomorphic to the initial object `0` or the terminal object
`1`. -/
theorem mem_regularQuotientsOfInitial_iff (Z : _root_.BoolAlg.{u}) :
    regularQuotientsOfInitial _root_.BoolAlg.{u} Z ↔
      Nonempty (Z ≅ ⊥_ _root_.BoolAlg.{u}) ∨ Nonempty (Z ≅ ⊤_ _root_.BoolAlg.{u}) := by
  let _ : BooleanAlgebra (ULift.{u} Bool) := uliftBoolAlg
  let B2 : _root_.BoolAlg.{u} := @_root_.BoolAlg.of (ULift.{u} Bool) uliftBoolAlg
  let eI : B2 ≅ ⊥_ _root_.BoolAlg.{u} := isInitialULiftBool.uniqueUpToIso initialIsInitial
  let eT : _root_.BoolAlg.of PUnit.{u + 1} ≅ ⊤_ _root_.BoolAlg.{u} :=
    isTerminalPUnit.uniqueUpToIso terminalIsTerminal
  constructor
  · intro hZ
    rw [regularQuotientsOfInitial_iff] at hZ
    have hsurj : Function.Surjective (eI.hom ≫ initial.to Z) := by
      have : IsRegularEpi (eI.hom ≫ initial.to Z) :=
        ⟨⟨RegularEpi.ofArrowIso (Arrow.isoMk eI.symm (Iso.refl Z) (by simp))
          (IsRegularEpi.getStruct (initial.to Z))⟩⟩
      exact (isRegularEpi_iff_surjective _).mp this
    by_cases hbot : (⊥ : Z) = ⊤
    · right
      have hsub : Subsingleton Z := ⟨fun x y ↦ by
        obtain ⟨a, rfl⟩ := hsurj x
        obtain ⟨b, rfl⟩ := hsurj y
        rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
        · rfl
        · exact (eI.hom ≫ initial.to Z).hom.map_bot'.trans
            (hbot.trans (eI.hom ≫ initial.to Z).hom.map_top'.symm)
        · exact (eI.hom ≫ initial.to Z).hom.map_top'.trans
            (hbot.symm.trans (eI.hom ≫ initial.to Z).hom.map_bot'.symm)
        · rfl⟩
      let iso : Z ≅ _root_.BoolAlg.of PUnit.{u + 1} :=
        ⟨_root_.BoolAlg.ofHom
          { toFun := fun _ ↦ PUnit.unit
            map_sup' := fun _ _ ↦ rfl
            map_inf' := fun _ _ ↦ rfl
            map_top' := rfl
            map_bot' := rfl },
         _root_.BoolAlg.ofHom
          { toFun := fun _ ↦ ⊥
            map_sup' := fun _ _ ↦ by simp
            map_inf' := fun _ _ ↦ by simp
            map_top' := hbot
            map_bot' := rfl },
         by ext x; exact Subsingleton.elim _ _, by ext⟩
      exact ⟨iso ≪≫ eT⟩
    · left
      have hinj : Function.Injective (eI.hom ≫ initial.to Z) := by
        intro a b hab
        rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
        · rfl
        · exfalso
          apply hbot
          calc
            (⊥ : Z) = (eI.hom ≫ initial.to Z) (ULift.up false) :=
              ((eI.hom ≫ initial.to Z).hom.map_bot').symm
            _ = (eI.hom ≫ initial.to Z) (ULift.up true) := hab
            _ = ⊤ := (eI.hom ≫ initial.to Z).hom.map_top'
        · exfalso
          apply hbot
          calc
            (⊥ : Z) = (eI.hom ≫ initial.to Z) (ULift.up false) :=
              ((eI.hom ≫ initial.to Z).hom.map_bot').symm
            _ = (eI.hom ≫ initial.to Z) (ULift.up true) := hab.symm
            _ = ⊤ := (eI.hom ≫ initial.to Z).hom.map_top'
        · rfl
      let eqv := Equiv.ofBijective _ ⟨hinj, hsurj⟩
      let iso : B2 ≅ Z :=
        _root_.BoolAlg.Iso.mk
          { toFun := eqv
            invFun := eqv.symm
            left_inv := eqv.left_inv
            right_inv := eqv.right_inv
            map_rel_iff' := fun {a b} ↦ by
              change (eI.hom ≫ initial.to Z) a ≤ (eI.hom ≫ initial.to Z) b ↔ a ≤ b
              rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
              · simp
              · have hbot_eq : (eI.hom ≫ initial.to Z) (ULift.up false) = (⊥ : Z) :=
                  (eI.hom ≫ initial.to Z).hom.map_bot'
                rw [hbot_eq]
                exact ⟨fun _ ↦ by change false ≤ true; decide, fun _ ↦ bot_le⟩
              · have htop_eq : (eI.hom ≫ initial.to Z) (ULift.up true) = (⊤ : Z) :=
                  (eI.hom ≫ initial.to Z).hom.map_top'
                have hbot_eq : (eI.hom ≫ initial.to Z) (ULift.up false) = (⊥ : Z) :=
                  (eI.hom ≫ initial.to Z).hom.map_bot'
                rw [htop_eq, hbot_eq]
                exact ⟨fun hle ↦ absurd (le_antisymm bot_le hle) hbot,
                  fun hle ↦ absurd hle (by change ¬ (true ≤ false); decide)⟩
              · simp }
      exact ⟨iso.symm ≪≫ eI⟩
  · rintro (h | h)
    · obtain ⟨e⟩ := h
      rw [regularQuotientsOfInitial_iff]
      have heq : initial.to Z = e.inv := initialIsInitial.hom_ext _ _
      rw [heq]
      infer_instance
    · obtain ⟨e⟩ := h
      rw [regularQuotientsOfInitial_iff]
      have heq : initial.to Z = terminal.from (⊥_ _root_.BoolAlg.{u}) ≫ e.inv :=
        initialIsInitial.hom_ext _ _
      rw [heq]
      rw [← MorphismProperty.regularEpi_iff]
      exact MorphismProperty.RespectsIso.postcomp
        (MorphismProperty.regularEpi _root_.BoolAlg.{u}) e.inv
        (terminal.from (⊥_ _root_.BoolAlg.{u}))
        (by rw [MorphismProperty.regularEpi_iff]; exact isRegularEpi_initial_to_terminal)

end BoolAlg

end Papers.arxiv_2405_11038
