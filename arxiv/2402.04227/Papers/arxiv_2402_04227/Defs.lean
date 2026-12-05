module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reid Barton, "A short proof of the
   Frobenius property for generic fibrations", arXiv:2402.04227,
   https://arxiv.org/abs/2402.04227, DOI: https://doi.org/10.1017/S0960129525000106. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Closed.LocallyCartesianClosed.Over
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Monoidal.PushoutProduct
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

import PaperLib.CategoryTheory.Closed.LocallyCartesianClosed.Presheaf
import PaperLib.CategoryTheory.HigherToposAlgebra.UniversalColimit
import PaperLib.CategoryTheory.Monad.SlicePullback
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Generic Fibrations, Standing Hypotheses, and Basic Lemmas

Core definitions, standing hypotheses (H1)-(H3), and preliminary lemmas from Section 2 and the
final remark of Reid Barton, *"A short proof of the Frobenius property for generic fibrations"*
(`arXiv:2402.04227`).

## Main declarations

- `Papers.arxiv_2402_04227.PullbackPreservesFiniteColimits`,
  `Papers.arxiv_2402_04227.InitialMorphismsIn`: standing hypotheses (H1) and (H3), paired with
  Mathlib's `MorphismProperty.IsStableUnderBaseChange` for (H2).
- `Papers.arxiv_2402_04227.pullbackPreservesFiniteColimits_of_isLocallyCartesianClosed`,
  `Papers.arxiv_2402_04227.pullbackPreservesFiniteColimits_type`,
  `Papers.arxiv_2402_04227.nonMonoCofibration_witness`: locally Cartesian closed categories and
  `Type u` satisfy (H1), and `(H1)`-`(H3)` do not force cofibrations to be monomorphisms.
- `Papers.arxiv_2402_04227.preservesFiniteColimits_prodRight`,
  `Papers.arxiv_2402_04227.isInitialProdOfIsInitial`: under (H1), `- ⨯ I` preserves finite
  colimits and initial objects.
- `Papers.arxiv_2402_04227.gtcMap`,
  `Papers.arxiv_2402_04227.generatingTrivialCofibrations`,
  `Papers.arxiv_2402_04227.genericFibrations`, `Papers.arxiv_2402_04227.IsGenericFibration`,
  `Papers.arxiv_2402_04227.genericTrivialCofibrations`: generating trivial cofibrations
  `c ⊗_i δ`, generic fibrations, and generic trivial cofibrations, with lifting/closure API.
- `Papers.arxiv_2402_04227.graphIsoGtcMap`,
  `Papers.arxiv_2402_04227.graph_iso_generatingTrivialCofibration`,
  `Papers.arxiv_2402_04227.mono_graph`: graph morphisms `⟨1, i⟩ : X ⟶ X ⨯ I` are isomorphic to
  generating trivial cofibrations and are monomorphisms.
- `Papers.arxiv_2402_04227.isPullback_gtcSquare`,
  `Papers.arxiv_2402_04227.cof_prod_map_id`,
  `Papers.arxiv_2402_04227.gtcSquare_isPullback_and_cof_prod_map`: the defining square of
  `gtcMap c i` is a pullback and `c ⨯ 𝟙 I` is a cofibration.
- `Papers.arxiv_2402_04227.biasedPushoutProduct`,
  `Papers.arxiv_2402_04227.biasedPushoutProductIsoGtcMap`,
  `Papers.arxiv_2402_04227.biasedPushoutProductIsoPushoutProduct`,
  `Papers.arxiv_2402_04227.biasedFibrations`,
  `Papers.arxiv_2402_04227.IsBiasedFibration`,
  `Papers.arxiv_2402_04227.biasedTrivialCofibrations`: `pt`-biased pushout-products, biased
  fibrations, and comparison with generic fibrations when `T` is terminal.

## Source correspondence

Formalizes `frob.tex` lines 172-335, 655-660, and 760-768 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_04227

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open PaperLib.CategoryTheory (IsLocallyCartesianClosed)

universe v u

section StandingHypotheses

/-- Standing hypothesis (H1) (pullback part): for every morphism `f : X' ⟶ X`, the slice
pullback functor `Over.pullback f : Over X ⥤ Over X'` preserves finite colimits. Together with
`[HasFiniteLimits C]` and `[HasFiniteColimits C]`, this forms hypothesis (H1). -/
class PullbackPreservesFiniteColimits (C : Type u) [Category.{v} C] [HasPullbacks C] : Prop where
  /-- Pullback functors between slice categories preserve finite colimits. -/
  preservesFiniteColimits_pullback :
    ∀ ⦃X' X : C⦄ (f : X' ⟶ X), PreservesFiniteColimits (Over.pullback f)

/-- Scoped instance providing `PreservesFiniteColimits (Over.pullback f)` from
`PullbackPreservesFiniteColimits C`. -/
scoped instance instPreservesFiniteColimitsOverPullback
    {C : Type u} [Category.{v} C] [HasPullbacks C] [PullbackPreservesFiniteColimits C]
    {X' X : C} (f : X' ⟶ X) :
    PreservesFiniteColimits (Over.pullback f) :=
  PullbackPreservesFiniteColimits.preservesFiniteColimits_pullback f

/-- Standing hypothesis (H3): every morphism whose domain is an initial object of `C` belongs to
the class `cof` of cofibrations. -/
class InitialMorphismsIn {C : Type u} [Category.{v} C] (cof : MorphismProperty C) : Prop where
  /-- Any morphism out of an initial object belongs to `cof`. -/
  mem_of_isInitial : ∀ ⦃X Y : C⦄, IsInitial X → ∀ (f : X ⟶ Y), cof f

/-- Under `InitialMorphismsIn cof`, the canonical morphism `initial.to Y` belongs to `cof`. -/
lemma initial_to_mem_cof {C : Type u} [Category.{v} C] {cof : MorphismProperty C}
    [HasInitial C] [InitialMorphismsIn cof] (Y : C) :
    cof (initial.to Y) :=
  InitialMorphismsIn.mem_of_isInitial initialIsInitial (initial.to Y)

/-- The top morphism property `⊤ : MorphismProperty C` satisfies `InitialMorphismsIn`. -/
lemma InitialMorphismsIn.of_top (C : Type u) [Category.{v} C] :
    InitialMorphismsIn (⊤ : MorphismProperty C) :=
  ⟨fun _ _ _ _ ↦ trivial⟩

end StandingHypotheses

section LocallyCartesianClosedAndTypeWitness

/-- In any locally Cartesian closed category `C` with chosen pullbacks, Mathlib's
`Over.pullback f` is a left adjoint (for every `f : Y ⟶ X`). -/
theorem isLeftAdjoint_pullback_of_isLocallyCartesianClosed
    {C : Type u} [Category.{v} C] [ChosenPullbacks C]
    (h : IsLocallyCartesianClosed C) {Y X : C} (f : Y ⟶ X) :
    (Over.pullback f).IsLeftAdjoint :=
  h.isLeftAdjoint_pullback f

/-- Every locally Cartesian closed category satisfies `PullbackPreservesFiniteColimits`. -/
theorem pullbackPreservesFiniteColimits_of_isLocallyCartesianClosed
    {C : Type u} [Category.{v} C] [ChosenPullbacks C]
    (h : IsLocallyCartesianClosed C) :
    PullbackPreservesFiniteColimits C where
  preservesFiniteColimits_pullback _ _ f := by
    have : (Over.pullback f).IsLeftAdjoint :=
      isLeftAdjoint_pullback_of_isLocallyCartesianClosed h f
    exact PreservesColimits.preservesFiniteColimits (Over.pullback f)

/-- The category `Type u` satisfies `PullbackPreservesFiniteColimits`. -/
theorem pullbackPreservesFiniteColimits_type :
    PullbackPreservesFiniteColimits (Type u) where
  preservesFiniteColimits_pullback _ _ f :=
    letI := Types.instPreservesColimitsOfSizeOverPullback f
    PreservesColimits.preservesFiniteColimits (Over.pullback f)

/-- Witness showing that standing hypotheses (H1)-(H3) do not force cofibrations to be
monomorphisms: in `Type u` with `cof = ⊤`, (H1)-(H3) hold while `ULift Bool ⟶ PUnit` is a
non-monomorphic cofibration. -/
theorem nonMonoCofibration_witness :
    let cof : MorphismProperty (Type u) := ⊤
    PullbackPreservesFiniteColimits (Type u) ∧ cof.IsStableUnderBaseChange ∧
      InitialMorphismsIn cof ∧
      (let c : ULift.{u} Bool ⟶ PUnit.{u + 1} := TypeCat.ofHom (fun _ ↦ PUnit.unit)
       cof c ∧ ¬ Mono c) := by
  refine ⟨pullbackPreservesFiniteColimits_type, inferInstance, InitialMorphismsIn.of_top _,
    trivial, fun hMono ↦ ?_⟩
  let t : PUnit.{u + 1} ⟶ ULift.{u} Bool := TypeCat.ofHom (fun _ ↦ ULift.up true)
  let f : PUnit.{u + 1} ⟶ ULift.{u} Bool := TypeCat.ofHom (fun _ ↦ ULift.up false)
  let c : ULift.{u} Bool ⟶ PUnit.{u + 1} := TypeCat.ofHom (fun _ ↦ PUnit.unit)
  have htf : t ≫ c = f ≫ c := rfl
  have heq : t = f := hMono.right_cancellation t f htf
  have hval : ULift.up true = ULift.up.{u} false :=
    ConcreteCategory.congr_hom heq PUnit.unit
  cases hval

end LocallyCartesianClosedAndTypeWitness

section ProdPreservesFiniteColimits

/-- Under (H1), the right-product functor `- ⨯ I` (`prod.functor.flip.obj I`) preserves finite
colimits. -/
theorem preservesFiniteColimits_prodRight
    {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [PullbackPreservesFiniteColimits C] (I : C) :
    PreservesFiniteColimits (prod.functor.flip.obj I) := by
  have e₁ : (Over.equivalenceOfIsTerminal (terminalIsTerminal (C := C))).inverse ⋙
      Over.pullback (terminal.from I) ⋙ Over.forget I ≅
      Over.star I ⋙ Over.forget I :=
    Functor.isoWhiskerRight (Over.starIsoEquivTerminalPullback I).symm (Over.forget I)
  have e₂ : Over.star I ⋙ Over.forget I ≅ prod.functor.obj I :=
    NatIso.ofComponents (fun Y ↦ Iso.refl (I ⨯ Y)) (fun f ↦ by
      simp only [Functor.comp_map, Over.forget_map, Over.star_map_left, prod.functor_obj_map,
        Iso.refl_hom]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have e₃ : prod.functor.obj I ≅ prod.functor.flip.obj I :=
    NatIso.ofComponents (fun Y ↦ prod.braiding I Y) (fun f ↦ by
      apply prod.hom_ext <;> simp)
  have e : (Over.equivalenceOfIsTerminal (terminalIsTerminal (C := C))).inverse ⋙
      Over.pullback (terminal.from I) ⋙ Over.forget I ≅ prod.functor.flip.obj I :=
    e₁ ≪≫ e₂ ≪≫ e₃
  have : PreservesFiniteColimits
      ((Over.equivalenceOfIsTerminal (terminalIsTerminal (C := C))).inverse ⋙
        Over.pullback (terminal.from I) ⋙ Over.forget I) :=
    comp_preservesFiniteColimits _ _
  exact preservesFiniteColimits_of_natIso e

/-- Under (H1), if `X` is initial in `C`, then `X ⨯ I` is initial in `C`. -/
noncomputable def isInitialProdOfIsInitial
    {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    [PullbackPreservesFiniteColimits C] {X : C} (hX : IsInitial X) (I : C) :
    IsInitial (X ⨯ I) := by
  have : PreservesFiniteColimits (prod.functor.flip.obj I) :=
    preservesFiniteColimits_prodRight I
  exact @IsInitial.isInitialObj _ _ _ _ (prod.functor.flip.obj I) X
    PreservesColimitsOfShape.preservesColimit hX

end ProdPreservesFiniteColimits

section GenericFibrations

/-- Given `c : C' ⟶ Z` and `i : Z ⟶ I`, the cogap morphism
`c ⊗_i δ : Z ⨿_{C'} (C' ⨯ I) ⟶ Z ⨯ I` of the defining generic-trivial-cofibration square. -/
noncomputable def gtcMap {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {C' Z I : C} (c : C' ⟶ Z) (i : Z ⟶ I) :
    pushout c (prod.lift (𝟙 C') (c ≫ i)) ⟶ Z ⨯ I :=
  pushout.desc (prod.lift (𝟙 Z) i) (prod.map c (𝟙 I)) (by ext <;> simp)

/-- Definitional formula for `gtcMap`. -/
theorem gtcMap_def {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {C' Z I : C} (c : C' ⟶ Z) (i : Z ⟶ I) :
    gtcMap c i = pushout.desc (prod.lift (𝟙 Z) i) (prod.map c (𝟙 I)) (by ext <;> simp) := by
  rfl

/-- Left pushout inclusion composed with `gtcMap c i` equals the graph `⟨𝟙 Z, i⟩`. -/
@[reassoc (attr := simp)]
lemma inl_gtcMap {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {C' Z I : C} (c : C' ⟶ Z) (i : Z ⟶ I) :
    pushout.inl c (prod.lift (𝟙 C') (c ≫ i)) ≫ gtcMap c i = prod.lift (𝟙 Z) i :=
  pushout.inl_desc _ _ _

/-- Right pushout inclusion composed with `gtcMap c i` equals `c ⨯ 𝟙 I`. -/
@[reassoc (attr := simp)]
lemma inr_gtcMap {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {C' Z I : C} (c : C' ⟶ Z) (i : Z ⟶ I) :
    pushout.inr c (prod.lift (𝟙 C') (c ≫ i)) ≫ gtcMap c i = prod.map c (𝟙 I) :=
  pushout.inr_desc _ _ _

/-- The class of generating trivial cofibrations in `C` with respect to cofibrations `cof` and
interval object `I`: all morphisms of the form `gtcMap c i` for `c : C' ⟶ Z` in `cof` and
`i : Z ⟶ I`. -/
inductive generatingTrivialCofibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) : MorphismProperty C where
  /-- Every cogap map `gtcMap c i` for `c` in `cof` and `i : Z ⟶ I` is a generating trivial
  cofibration. -/
  | mk {C' Z : C} (c : C' ⟶ Z) (hc : cof c) (i : Z ⟶ I) :
      generatingTrivialCofibrations cof I (gtcMap c i)

/-- The class of generic (unbiased) fibrations in `C` with respect to `cof` and `I`:
morphisms having the right lifting property with respect to `generatingTrivialCofibrations`. -/
def genericFibrations {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) : MorphismProperty C :=
  (generatingTrivialCofibrations cof I).rlp

/-- Definitional formula for `genericFibrations`. -/
theorem genericFibrations_def {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) :
    genericFibrations cof I = (generatingTrivialCofibrations cof I).rlp := by
  rfl

/-- `genericFibrations cof I` is the right lifting property of
`generatingTrivialCofibrations cof I`. -/
lemma genericFibrations_eq_rlp {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) :
    genericFibrations cof I = (generatingTrivialCofibrations cof I).rlp := by
  rfl

/-- Characterization of `genericFibrations cof I p` via lifting against all generating trivial
cofibrations. -/
@[simp]
lemma genericFibrations_iff {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) {X Y : C} (p : X ⟶ Y) :
    genericFibrations cof I p ↔
      ∀ ⦃A B : C⦄ (u : A ⟶ B), generatingTrivialCofibrations cof I u → HasLiftingProperty u p :=
  Iff.rfl

/-- Characterization of `genericFibrations cof I p` directly via lifting against all `gtcMap c i`
with `cof c`. -/
lemma genericFibrations_iff_gtcMap
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) {X Y : C} (p : X ⟶ Y) :
    genericFibrations cof I p ↔
      ∀ ⦃C' Z : C⦄ (c : C' ⟶ Z) (_ : cof c) (i : Z ⟶ I), HasLiftingProperty (gtcMap c i) p := by
  refine ⟨fun hp C' Z c hc i ↦ hp _ (generatingTrivialCofibrations.mk c hc i),
    fun hp A B u hu ↦ ?_⟩
  cases hu with
  | mk c hc i => exact hp c hc i

/-- Predicate typeclass stating that `p : X ⟶ Y` is a generic fibration with respect to
`(cof, I)`. -/
@[mk_iff]
class IsGenericFibration
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) {X Y : C} (p : X ⟶ Y) : Prop where
  /-- `p` belongs to `genericFibrations cof I`. -/
  mem : genericFibrations cof I p

/-- `IsGenericFibration cof I p` iff `p` has the right lifting property with respect to all
generating trivial cofibrations. -/
lemma isGenericFibration_iff_hasLiftingProperty
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) {X Y : C} (p : X ⟶ Y) :
    IsGenericFibration cof I p ↔
      ∀ ⦃A B : C⦄ (u : A ⟶ B), generatingTrivialCofibrations cof I u → HasLiftingProperty u p :=
  isGenericFibration_iff cof I p

/-- `IsGenericFibration cof I p` iff `p` lifts on the right against every `gtcMap c i` with
`cof c`. -/
lemma isGenericFibration_iff_gtcMap
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) {X Y : C} (p : X ⟶ Y) :
    IsGenericFibration cof I p ↔
      ∀ ⦃C' Z : C⦄ (c : C' ⟶ Z) (_ : cof c) (i : Z ⟶ I), HasLiftingProperty (gtcMap c i) p :=
  (isGenericFibration_iff cof I p).trans (genericFibrations_iff_gtcMap cof I p)

/-- Lifting property of a generic fibration against any generating trivial cofibration. -/
lemma IsGenericFibration.hasLiftingProperty
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {cof : MorphismProperty C} {I : C} {A B X Y : C}
    {u : A ⟶ B} (hu : generatingTrivialCofibrations cof I u) (p : X ⟶ Y)
    [IsGenericFibration cof I p] :
    HasLiftingProperty u p :=
  IsGenericFibration.mem u hu

/-- Lifting property of a generic fibration against any `gtcMap c i` with `cof c`. -/
lemma IsGenericFibration.hasLiftingProperty_gtcMap
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {cof : MorphismProperty C} {I : C} {C' Z X Y : C}
    {c : C' ⟶ Z} (hc : cof c) (i : Z ⟶ I) (p : X ⟶ Y)
    [IsGenericFibration cof I p] :
    HasLiftingProperty (gtcMap c i) p :=
  IsGenericFibration.mem _ (generatingTrivialCofibrations.mk c hc i)

/-- `genericFibrations cof I` is stable under base change. -/
theorem genericFibrations_isStableUnderBaseChange
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) :
    (genericFibrations cof I).IsStableUnderBaseChange := by
  rw [genericFibrations_eq_rlp]
  infer_instance

/-- Scoped instance for `(genericFibrations cof I).IsStableUnderBaseChange`. -/
scoped instance instIsStableUnderBaseChangeGenericFibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) :
    (genericFibrations cof I).IsStableUnderBaseChange :=
  genericFibrations_isStableUnderBaseChange cof I

/-- `genericFibrations cof I` is stable under retracts. -/
theorem genericFibrations_isStableUnderRetracts
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) :
    (genericFibrations cof I).IsStableUnderRetracts := by
  rw [genericFibrations_eq_rlp]
  infer_instance

/-- Scoped instance for `(genericFibrations cof I).IsStableUnderRetracts`. -/
scoped instance instIsStableUnderRetractsGenericFibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) :
    (genericFibrations cof I).IsStableUnderRetracts :=
  genericFibrations_isStableUnderRetracts cof I

/-- `genericFibrations cof I` is multiplicative (contains identities and is closed under
composition). -/
theorem genericFibrations_isMultiplicative
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) :
    (genericFibrations cof I).IsMultiplicative := by
  rw [genericFibrations_eq_rlp]
  infer_instance

/-- Scoped instance for `(genericFibrations cof I).IsMultiplicative`. -/
scoped instance instIsMultiplicativeGenericFibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) :
    (genericFibrations cof I).IsMultiplicative :=
  genericFibrations_isMultiplicative cof I

/-- Every isomorphism is a generic fibration. -/
scoped instance IsGenericFibration.of_isIso
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {cof : MorphismProperty C} {I : C} {X Y : C} (p : X ⟶ Y) [IsIso p] :
    IsGenericFibration cof I p where
  mem := MorphismProperty.rlp_of_isIso _ p

/-- The composition of two generic fibrations is a generic fibration. -/
scoped instance IsGenericFibration.comp
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {cof : MorphismProperty C} {I : C} {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z)
    [hp : IsGenericFibration cof I p] [hq : IsGenericFibration cof I q] :
    IsGenericFibration cof I (p ≫ q) where
  mem := (genericFibrations cof I).comp_mem p q hp.mem hq.mem

/-- Generic fibrations are closed under pullback. -/
lemma IsGenericFibration.of_isPullback
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {cof : MorphismProperty C} {I : C} {X Y Y' S : C}
    {f : X ⟶ S} {g : Y ⟶ S} {f' : Y' ⟶ Y} {g' : Y' ⟶ X}
    (sq : IsPullback g' f' f g) [hf : IsGenericFibration cof I f] :
    IsGenericFibration cof I f' where
  mem := MorphismProperty.IsStableUnderBaseChange.of_isPullback sq hf.mem

/-- Generic fibrations are closed under retracts. -/
lemma IsGenericFibration.of_retract
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {cof : MorphismProperty C} {I : C} {X Y Z W : C} {p' : X ⟶ Y} {p : Z ⟶ W}
    (h : RetractArrow p' p) [hp : IsGenericFibration cof I p] :
    IsGenericFibration cof I p' where
  mem := MorphismProperty.of_retract h hp.mem

/-- Generic fibrations are closed under arrow isomorphism. -/
lemma IsGenericFibration.of_arrow_iso
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {cof : MorphismProperty C} {I : C} {X Y X' Y' : C} {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (e : Arrow.mk p ≅ Arrow.mk p') [hp : IsGenericFibration cof I p] :
    IsGenericFibration cof I p' where
  mem := (MorphismProperty.arrow_mk_iso_iff (genericFibrations cof I) e).mp hp.mem

/-- The class of trivial cofibrations associated to generic fibrations: morphisms having the left
lifting property with respect to all generic fibrations. -/
def genericTrivialCofibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) : MorphismProperty C :=
  (genericFibrations cof I).llp

/-- Definitional formula for `genericTrivialCofibrations`. -/
theorem genericTrivialCofibrations_def
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) :
    genericTrivialCofibrations cof I = (genericFibrations cof I).llp := by
  rfl

/-- `genericTrivialCofibrations cof I` is the left lifting property of `genericFibrations cof I`. -/
lemma genericTrivialCofibrations_eq_llp
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) :
    genericTrivialCofibrations cof I = (genericFibrations cof I).llp := by
  rfl

/-- Characterization of `genericTrivialCofibrations cof I u` via lifting against all generic
fibrations. -/
@[simp]
lemma genericTrivialCofibrations_iff
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) {A B : C} (u : A ⟶ B) :
    genericTrivialCofibrations cof I u ↔
      ∀ ⦃X Y : C⦄ (p : X ⟶ Y), genericFibrations cof I p → HasLiftingProperty u p :=
  Iff.rfl

/-- Every generating trivial cofibration is a generic trivial cofibration. -/
theorem generatingTrivialCofibrations_le_genericTrivialCofibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) :
    generatingTrivialCofibrations cof I ≤ genericTrivialCofibrations cof I := by
  rw [genericTrivialCofibrations_eq_llp, genericFibrations_eq_rlp]
  exact (generatingTrivialCofibrations cof I).le_llp_rlp

/-- Membership helper: a generating trivial cofibration lies in `genericTrivialCofibrations`. -/
lemma generatingTrivialCofibrations.mem_genericTrivialCofibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {cof : MorphismProperty C} {I : C} {A B : C} {u : A ⟶ B}
    (hu : generatingTrivialCofibrations cof I u) :
    genericTrivialCofibrations cof I u :=
  generatingTrivialCofibrations_le_genericTrivialCofibrations cof I u hu

/-- `genericTrivialCofibrations cof I` is stable under retracts. -/
theorem genericTrivialCofibrations_isStableUnderRetracts
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) :
    (genericTrivialCofibrations cof I).IsStableUnderRetracts := by
  rw [genericTrivialCofibrations_eq_llp]
  infer_instance

/-- Scoped instance for `(genericTrivialCofibrations cof I).IsStableUnderRetracts`. -/
scoped instance instIsStableUnderRetractsGenericTrivialCofibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) :
    (genericTrivialCofibrations cof I).IsStableUnderRetracts :=
  genericTrivialCofibrations_isStableUnderRetracts cof I

/-- `genericTrivialCofibrations cof I` is stable under cobase change. -/
theorem genericTrivialCofibrations_isStableUnderCobaseChange
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) :
    (genericTrivialCofibrations cof I).IsStableUnderCobaseChange := by
  rw [genericTrivialCofibrations_eq_llp]
  infer_instance

/-- Scoped instance for `(genericTrivialCofibrations cof I).IsStableUnderCobaseChange`. -/
scoped instance instIsStableUnderCobaseChangeGenericTrivialCofibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) :
    (genericTrivialCofibrations cof I).IsStableUnderCobaseChange :=
  genericTrivialCofibrations_isStableUnderCobaseChange cof I

/-- `genericTrivialCofibrations cof I` is multiplicative. -/
theorem genericTrivialCofibrations_isMultiplicative
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) :
    (genericTrivialCofibrations cof I).IsMultiplicative := by
  rw [genericTrivialCofibrations_eq_llp]
  infer_instance

/-- Scoped instance for `(genericTrivialCofibrations cof I).IsMultiplicative`. -/
scoped instance instIsMultiplicativeGenericTrivialCofibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) :
    (genericTrivialCofibrations cof I).IsMultiplicative :=
  genericTrivialCofibrations_isMultiplicative cof I

end GenericFibrations

section GraphLemmaAndPullbackSquare

/-- Under (H1), the graph morphism `⟨𝟙 X, i⟩ : X ⟶ X ⨯ I` is isomorphic in `Arrow C` to
`gtcMap (initial.to X) i`. -/
noncomputable def graphIsoGtcMap
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [PullbackPreservesFiniteColimits C] {X I : C} (i : X ⟶ I) :
    Arrow.mk (prod.lift (𝟙 X) i) ≅ Arrow.mk (gtcMap (initial.to X) i) := by
  let hInit : IsInitial ((⊥_ C) ⨯ I) := isInitialProdOfIsInitial initialIsInitial I
  let u := pushout.inl (initial.to X) (prod.lift (𝟙 (⊥_ C)) (initial.to X ≫ i))
  let v : pushout (initial.to X) (prod.lift (𝟙 (⊥_ C)) (initial.to X ≫ i)) ⟶ X :=
    pushout.desc (𝟙 X) (hInit.to X) (initialIsInitial.hom_ext _ _)
  refine Arrow.isoMk
    { hom := u
      inv := v
      hom_inv_id := pushout.inl_desc _ _ _
      inv_hom_id := pushout.hom_ext
        (by simp [u, v])
        (hInit.hom_ext _ _) }
    (Iso.refl (X ⨯ I))
    (by simp [u])

/-- Left component of `(graphIsoGtcMap i).hom`. -/
@[simp]
lemma graphIsoGtcMap_hom_left
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [PullbackPreservesFiniteColimits C] {X I : C} (i : X ⟶ I) :
    (graphIsoGtcMap i).hom.left =
      pushout.inl (initial.to X) (prod.lift (𝟙 (⊥_ C)) (initial.to X ≫ i)) := by
  rfl

/-- Right component of `(graphIsoGtcMap i).hom` is the identity. -/
@[simp]
lemma graphIsoGtcMap_hom_right
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [PullbackPreservesFiniteColimits C] {X I : C} (i : X ⟶ I) :
    (graphIsoGtcMap i).hom.right = 𝟙 (X ⨯ I) := by
  rfl

/-- Right component of `(graphIsoGtcMap i).inv` is the identity. -/
@[simp]
lemma graphIsoGtcMap_inv_right
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [PullbackPreservesFiniteColimits C] {X I : C} (i : X ⟶ I) :
    (graphIsoGtcMap i).inv.right = 𝟙 (X ⨯ I) := by
  rfl

/-- Under (H1) and (H3), for any object `X` and morphism `i : X ⟶ I`, the graph
`⟨𝟙 X, i⟩ : X ⟶ X ⨯ I` is isomorphic to a generating trivial cofibration. -/
theorem graph_iso_generatingTrivialCofibration
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [PullbackPreservesFiniteColimits C] (cof : MorphismProperty C) [InitialMorphismsIn cof]
    {X I : C} (i : X ⟶ I) :
    ∃ (A B : C) (u : A ⟶ B),
      generatingTrivialCofibrations cof I u ∧
        Nonempty (Arrow.mk (prod.lift (𝟙 X) i) ≅ Arrow.mk u) :=
  ⟨_, _, gtcMap (initial.to X) i,
    generatingTrivialCofibrations.mk (initial.to X) (initial_to_mem_cof X) i,
    ⟨graphIsoGtcMap i⟩⟩

/-- Under (H1) and (H3), every graph `⟨𝟙 X, i⟩ : X ⟶ X ⨯ I` is a generic trivial cofibration. -/
theorem graph_mem_genericTrivialCofibrations
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [PullbackPreservesFiniteColimits C] (cof : MorphismProperty C) [InitialMorphismsIn cof]
    {X I : C} (i : X ⟶ I) :
    genericTrivialCofibrations cof I (prod.lift (𝟙 X) i) := by
  have hgen : genericTrivialCofibrations cof I (gtcMap (initial.to X) i) :=
    generatingTrivialCofibrations_le_genericTrivialCofibrations cof I _
      (generatingTrivialCofibrations.mk (initial.to X) (initial_to_mem_cof X) i)
  exact ((genericTrivialCofibrations cof I).arrow_mk_iso_iff (graphIsoGtcMap i)).mpr hgen

/-- Under (H1) and (H3), every graph `⟨𝟙 X, i⟩ : X ⟶ X ⨯ I` lifts on the left against every
generic fibration. -/
theorem graph_hasLiftingProperty_of_isGenericFibration
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [PullbackPreservesFiniteColimits C] (cof : MorphismProperty C) [InitialMorphismsIn cof]
    {X I Y Z : C} (i : X ⟶ I) (p : Y ⟶ Z) [IsGenericFibration cof I p] :
    HasLiftingProperty (prod.lift (𝟙 X) i) p :=
  graph_mem_genericTrivialCofibrations cof i p IsGenericFibration.mem

/-- Any graph morphism `⟨𝟙 X, i⟩ : X ⟶ X ⨯ I` is a monomorphism, admitting the retraction
`prod.fst : X ⨯ I ⟶ X`. -/
theorem mono_graph {C : Type u} [Category.{v} C] [HasBinaryProducts C] {X I : C} (i : X ⟶ I) :
    Mono (prod.lift (𝟙 X) i) :=
  (IsSplitMono.mk' { retraction := prod.fst }).mono

/-- The defining square of `gtcMap c i` is a pullback square. -/
theorem isPullback_gtcSquare {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    {C' Z I : C} (c : C' ⟶ Z) (i : Z ⟶ I) :
    IsPullback (prod.lift (𝟙 C') (c ≫ i)) c (prod.map c (𝟙 I)) (prod.lift (𝟙 Z) i) := by
  have houter : IsPullback
      (prod.lift (𝟙 C') (c ≫ i) ≫ prod.fst) c c (prod.lift (𝟙 Z) i ≫ prod.fst) := by
    simp only [prod.lift_fst]
    exact IsPullback.id_horiz c
  exact houter.of_right (by ext <;> simp) (IsPullback.of_prod_fst_with_id c I)

/-- Under (H2), if `c` is a cofibration then `c ⨯ 𝟙 I` is also a cofibration. -/
theorem cof_prod_map_id {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    (cof : MorphismProperty C) [cof.IsStableUnderBaseChange]
    {C' Z : C} (c : C' ⟶ Z) (hc : cof c) (I : C) :
    cof (prod.map c (𝟙 I)) :=
  cof.of_isPullback (IsPullback.of_prod_fst_with_id c I) hc

/-- Combined pullback-and-cofibration lemma: the defining square of `gtcMap c i` is a pullback
square and `c ⨯ 𝟙 I` is a cofibration. -/
theorem gtcSquare_isPullback_and_cof_prod_map
    {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    (cof : MorphismProperty C) [cof.IsStableUnderBaseChange]
    {C' Z I : C} (c : C' ⟶ Z) (hc : cof c) (i : Z ⟶ I) :
    IsPullback (prod.lift (𝟙 C') (c ≫ i)) c (prod.map c (𝟙 I)) (prod.lift (𝟙 Z) i) ∧
      cof (prod.map c (𝟙 I)) :=
  ⟨isPullback_gtcSquare c i, cof_prod_map_id cof c hc I⟩

end GraphLemmaAndPullbackSquare

section BiasedPushoutProduct

/-- Given `c : C' ⟶ Z` and a pointed morphism `pt : T ⟶ I`, the `pt`-biased pushout-product
`c ⊗ pt : (Z ⨯ T) ⨿_{C' ⨯ T} (C' ⨯ I) ⟶ Z ⨯ I`. -/
noncomputable def biasedPushoutProduct
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {C' Z T I : C} (c : C' ⟶ Z) (pt : T ⟶ I) :
    pushout (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt) ⟶ Z ⨯ I :=
  pushout.desc (prod.map (𝟙 Z) pt) (prod.map c (𝟙 I)) (by ext <;> simp)

/-- Definitional formula for `biasedPushoutProduct`. -/
theorem biasedPushoutProduct_def
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {C' Z T I : C} (c : C' ⟶ Z) (pt : T ⟶ I) :
    biasedPushoutProduct c pt =
      pushout.desc (prod.map (𝟙 Z) pt) (prod.map c (𝟙 I)) (by ext <;> simp) := by
  rfl

/-- Left pushout inclusion composed with `biasedPushoutProduct c pt` equals `𝟙 Z ⨯ pt`. -/
@[reassoc (attr := simp)]
lemma inl_biasedPushoutProduct
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {C' Z T I : C} (c : C' ⟶ Z) (pt : T ⟶ I) :
    pushout.inl (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt) ≫ biasedPushoutProduct c pt =
      prod.map (𝟙 Z) pt :=
  pushout.inl_desc _ _ _

/-- Right pushout inclusion composed with `biasedPushoutProduct c pt` equals `c ⨯ 𝟙 I`. -/
@[reassoc (attr := simp)]
lemma inr_biasedPushoutProduct
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {C' Z T I : C} (c : C' ⟶ Z) (pt : T ⟶ I) :
    pushout.inr (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt) ≫ biasedPushoutProduct c pt =
      prod.map c (𝟙 I) :=
  pushout.inr_desc _ _ _

/-- When `T` is terminal, `biasedPushoutProduct c pt` is isomorphic in `Arrow C` to
`gtcMap c (hT.from Z ≫ pt)`. -/
noncomputable def biasedPushoutProductIsoGtcMap
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {C' Z T I : C} (hT : IsTerminal T) (c : C' ⟶ Z) (pt : T ⟶ I) :
    Arrow.mk (biasedPushoutProduct c pt) ≅ Arrow.mk (gtcMap c (hT.from Z ≫ pt)) := by
  have hcomm₁ : prod.map c (𝟙 T) ≫ prod.fst ≫
        pushout.inl c (prod.lift (𝟙 C') (c ≫ hT.from Z ≫ pt)) =
      prod.map (𝟙 C') pt ≫ pushout.inr c (prod.lift (𝟙 C') (c ≫ hT.from Z ≫ pt)) := by
    rw [prod.map_fst_assoc, pushout.condition]
    simp only [← assoc]
    refine congrArg (· ≫ pushout.inr c (prod.lift (𝟙 C') (c ≫ hT.from Z ≫ pt))) ?_
    apply prod.hom_ext
    · simp
    · simp only [assoc, prod.lift_snd, prod.map_snd]
      calc
        prod.fst ≫ c ≫ hT.from Z ≫ pt
            = (prod.fst ≫ c ≫ hT.from Z) ≫ pt := by simp only [assoc]
        _ = prod.snd ≫ pt := by rw [hT.hom_ext (prod.fst ≫ c ≫ hT.from Z) prod.snd]
  have hcomm₂ : c ≫ prod.lift (𝟙 Z) (hT.from Z) ≫
        pushout.inl (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt) =
      prod.lift (𝟙 C') (c ≫ hT.from Z ≫ pt) ≫
        pushout.inr (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt) := by
    have h1 : c ≫ prod.lift (𝟙 Z) (hT.from Z) =
        prod.lift (𝟙 C') (hT.from C') ≫ prod.map c (𝟙 T) := by
      apply prod.hom_ext
      · simp
      · simp only [assoc, prod.lift_snd, prod.map_snd, comp_id]
        exact hT.hom_ext _ _
    rw [← assoc, h1, assoc, pushout.condition, ← assoc]
    refine congrArg (· ≫ pushout.inr (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt)) ?_
    apply prod.hom_ext
    · simp
    · simp only [assoc, prod.lift_snd, prod.map_snd, prod.lift_snd_assoc]
      rw [hT.hom_ext (hT.from C') (c ≫ hT.from Z), assoc]
  refine Arrow.isoMk
    { hom := pushout.desc
        (prod.fst ≫ pushout.inl c (prod.lift (𝟙 C') (c ≫ hT.from Z ≫ pt)))
        (pushout.inr c (prod.lift (𝟙 C') (c ≫ hT.from Z ≫ pt))) hcomm₁
      inv := pushout.desc
        (prod.lift (𝟙 Z) (hT.from Z) ≫ pushout.inl (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt))
        (pushout.inr (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt)) hcomm₂
      hom_inv_id := pushout.hom_ext
        (by
          simp only [assoc, pushout.inl_desc_assoc, pushout.inl_desc, Arrow.mk_left, comp_id]
          have hid : (prod.fst : Z ⨯ T ⟶ Z) ≫ prod.lift (𝟙 Z) (hT.from Z) = 𝟙 (Z ⨯ T) := by
            apply prod.hom_ext
            · simp
            · simp only [assoc, prod.lift_snd, id_comp]
              exact hT.hom_ext _ _
          rw [← assoc, hid, id_comp])
        (by simp)
      inv_hom_id := pushout.hom_ext
        (by
          simp only [Arrow.mk_left, comp_id]
          calc
            pushout.inl c (prod.lift (𝟙 C') (c ≫ hT.from Z ≫ pt)) ≫
                pushout.desc _ _ hcomm₂ ≫ pushout.desc _ _ hcomm₁
                = (pushout.inl c (prod.lift (𝟙 C') (c ≫ hT.from Z ≫ pt)) ≫
                    pushout.desc _ _ hcomm₂) ≫ pushout.desc _ _ hcomm₁ := by rw [assoc]
            _ = (prod.lift (𝟙 Z) (hT.from Z) ≫
                    pushout.inl (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt)) ≫
                  pushout.desc _ _ hcomm₁ := by rw [pushout.inl_desc]
            _ = prod.lift (𝟙 Z) (hT.from Z) ≫
                  (pushout.inl (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt) ≫
                    pushout.desc _ _ hcomm₁) := by rw [assoc]
            _ = prod.lift (𝟙 Z) (hT.from Z) ≫
                  (prod.fst ≫ pushout.inl c (prod.lift (𝟙 C') (c ≫ hT.from Z ≫ pt))) := by
                rw [pushout.inl_desc]
            _ = (prod.lift (𝟙 Z) (hT.from Z) ≫ prod.fst) ≫
                  pushout.inl c (prod.lift (𝟙 C') (c ≫ hT.from Z ≫ pt)) := by rw [assoc]
            _ = pushout.inl c (prod.lift (𝟙 C') (c ≫ hT.from Z ≫ pt)) := by
                rw [prod.lift_fst, id_comp])
        (by simp) }
    (Iso.refl (Z ⨯ I))
    (pushout.hom_ext
      (by
        simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Iso.refl_hom, comp_id,
          inl_biasedPushoutProduct, pushout.inl_desc_assoc]
        apply prod.hom_ext
        · simp
        · simp only [assoc, inl_gtcMap, prod.lift_snd, prod.map_snd]
          rw [← assoc, hT.hom_ext (prod.fst ≫ hT.from Z) prod.snd])
      (by simp))

/-- Right component of `(biasedPushoutProductIsoGtcMap hT c pt).hom` is the identity. -/
@[simp]
lemma biasedPushoutProductIsoGtcMap_hom_right
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {C' Z T I : C} (hT : IsTerminal T) (c : C' ⟶ Z) (pt : T ⟶ I) :
    (biasedPushoutProductIsoGtcMap hT c pt).hom.right = 𝟙 (Z ⨯ I) := by
  rfl

/-- Right component of `(biasedPushoutProductIsoGtcMap hT c pt).inv` is the identity. -/
@[simp]
lemma biasedPushoutProductIsoGtcMap_inv_right
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {C' Z T I : C} (hT : IsTerminal T) (c : C' ⟶ Z) (pt : T ⟶ I) :
    (biasedPushoutProductIsoGtcMap hT c pt).inv.right = 𝟙 (Z ⨯ I) := by
  rfl

section PushoutProductComparison

open scoped MonoidalCategory

private noncomputable def prodIsoTensor {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] (A B : C) :
    A ⨯ B ≅ A ⊗ B :=
  (limit.isLimit (pair A B)).conePointUniqueUpToIso
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct A B)

private lemma prodIsoTensor_hom_fst {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] (A B : C) :
    (prodIsoTensor A B).hom ≫ CartesianMonoidalCategory.fst A B = prod.fst :=
  (limit.isLimit (pair A B)).conePointUniqueUpToIso_hom_comp
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct A B) ⟨WalkingPair.left⟩

private lemma prodIsoTensor_hom_snd {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] (A B : C) :
    (prodIsoTensor A B).hom ≫ CartesianMonoidalCategory.snd A B = prod.snd :=
  (limit.isLimit (pair A B)).conePointUniqueUpToIso_hom_comp
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct A B) ⟨WalkingPair.right⟩

@[reassoc]
private lemma prodIsoTensor_inv_fst {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] (A B : C) :
    (prodIsoTensor A B).inv ≫ prod.fst = CartesianMonoidalCategory.fst A B :=
  (limit.isLimit (pair A B)).conePointUniqueUpToIso_inv_comp
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct A B) ⟨WalkingPair.left⟩

@[reassoc]
private lemma prodIsoTensor_inv_snd {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] (A B : C) :
    (prodIsoTensor A B).inv ≫ prod.snd = CartesianMonoidalCategory.snd A B :=
  (limit.isLimit (pair A B)).conePointUniqueUpToIso_inv_comp
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct A B) ⟨WalkingPair.right⟩

private lemma prod_map_comp_prodIsoTensor_hom {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] {A₁ A₂ B₁ B₂ : C}
    (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) :
    prod.map f g ≫ (prodIsoTensor A₂ B₂).hom = (prodIsoTensor A₁ B₁).hom ≫ (f ⊗ₘ g) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [assoc, prodIsoTensor_hom_fst, prod.map_fst, assoc,
      CartesianMonoidalCategory.tensorHom_fst, reassoc_of% prodIsoTensor_hom_fst]
  · rw [assoc, prodIsoTensor_hom_snd, prod.map_snd, assoc,
      CartesianMonoidalCategory.tensorHom_snd, reassoc_of% prodIsoTensor_hom_snd]

private lemma tensorHom_comp_prodIsoTensor_inv {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] {A₁ A₂ B₁ B₂ : C}
    (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) :
    (f ⊗ₘ g) ≫ (prodIsoTensor A₂ B₂).inv = (prodIsoTensor A₁ B₁).inv ≫ prod.map f g := by
  apply prod.hom_ext
  · rw [assoc, prodIsoTensor_inv_fst, CartesianMonoidalCategory.tensorHom_fst, assoc,
      prod.map_fst, prodIsoTensor_inv_fst_assoc]
  · rw [assoc, prodIsoTensor_inv_snd, CartesianMonoidalCategory.tensorHom_snd, assoc,
      prod.map_snd, prodIsoTensor_inv_snd_assoc]

private noncomputable def biasedPushoutProductIsoSq
    {C : Type u} [Category.{v} C] [HasPushouts C]
    [CartesianMonoidalCategory C] {C' Z T I : C} (c : C' ⟶ Z) (pt : T ⟶ I) :
    Arrow.mk (biasedPushoutProduct c pt) ≅
      Arrow.mk (Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor C) c pt).ι := by
  let sq := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor C) c pt
  have hcT : prod.map c (𝟙 T) ≫ (prodIsoTensor Z T).hom =
      (prodIsoTensor C' T).hom ≫ (c ▷ T) := by
    rw [← MonoidalCategory.tensorHom_id]
    exact prod_map_comp_prodIsoTensor_hom c (𝟙 T)
  have hC'p : prod.map (𝟙 C') pt ≫ (prodIsoTensor C' I).hom =
      (prodIsoTensor C' T).hom ≫ (C' ◁ pt) := by
    rw [← MonoidalCategory.id_tensorHom]
    exact prod_map_comp_prodIsoTensor_hom (𝟙 C') pt
  have hcomm₁ : prod.map c (𝟙 T) ≫ (prodIsoTensor Z T).hom ≫ sq.inl =
      prod.map (𝟙 C') pt ≫ (prodIsoTensor C' I).hom ≫ sq.inr := by
    calc
      prod.map c (𝟙 T) ≫ (prodIsoTensor Z T).hom ≫ sq.inl
          = (prod.map c (𝟙 T) ≫ (prodIsoTensor Z T).hom) ≫ sq.inl := by rw [assoc]
      _ = ((prodIsoTensor C' T).hom ≫ (c ▷ T)) ≫ sq.inl := by rw [hcT]
      _ = (prodIsoTensor C' T).hom ≫ ((c ▷ T) ≫ sq.inl) := by rw [assoc]
      _ = (prodIsoTensor C' T).hom ≫ ((C' ◁ pt) ≫ sq.inr) := by
        exact congrArg ((prodIsoTensor C' T).hom ≫ ·) sq.isPushout.w
      _ = ((prodIsoTensor C' T).hom ≫ (C' ◁ pt)) ≫ sq.inr := by rw [assoc]
      _ = (prod.map (𝟙 C') pt ≫ (prodIsoTensor C' I).hom) ≫ sq.inr := by rw [← hC'p]
      _ = prod.map (𝟙 C') pt ≫ (prodIsoTensor C' I).hom ≫ sq.inr := by rw [assoc]
  have hcT' : (c ▷ T) ≫ (prodIsoTensor Z T).inv =
      (prodIsoTensor C' T).inv ≫ prod.map c (𝟙 T) := by
    rw [← MonoidalCategory.tensorHom_id]
    exact tensorHom_comp_prodIsoTensor_inv c (𝟙 T)
  have hC'p' : (C' ◁ pt) ≫ (prodIsoTensor C' I).inv =
      (prodIsoTensor C' T).inv ≫ prod.map (𝟙 C') pt := by
    rw [← MonoidalCategory.id_tensorHom]
    exact tensorHom_comp_prodIsoTensor_inv (𝟙 C') pt
  have hcomm₂ : (c ▷ T) ≫ (prodIsoTensor Z T).inv ≫
        pushout.inl (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt) =
      (C' ◁ pt) ≫ (prodIsoTensor C' I).inv ≫
        pushout.inr (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt) := by
    calc
      (c ▷ T) ≫ (prodIsoTensor Z T).inv ≫
          pushout.inl (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt)
          = ((c ▷ T) ≫ (prodIsoTensor Z T).inv) ≫
              pushout.inl (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt) := by rw [assoc]
      _ = ((prodIsoTensor C' T).inv ≫ prod.map c (𝟙 T)) ≫
            pushout.inl (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt) := by rw [hcT']
      _ = (prodIsoTensor C' T).inv ≫ prod.map c (𝟙 T) ≫
            pushout.inl (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt) := by rw [assoc]
      _ = (prodIsoTensor C' T).inv ≫ prod.map (𝟙 C') pt ≫
            pushout.inr (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt) := by
        rw [pushout.condition]
      _ = ((prodIsoTensor C' T).inv ≫ prod.map (𝟙 C') pt) ≫
            pushout.inr (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt) := by rw [assoc]
      _ = ((C' ◁ pt) ≫ (prodIsoTensor C' I).inv) ≫
            pushout.inr (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt) := by rw [← hC'p']
      _ = (C' ◁ pt) ≫ (prodIsoTensor C' I).inv ≫
            pushout.inr (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt) := by rw [assoc]
  let lhsIso : pushout (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt) ≅ sq.pt :=
    { hom := pushout.desc ((prodIsoTensor Z T).hom ≫ sq.inl)
        ((prodIsoTensor C' I).hom ≫ sq.inr) hcomm₁
      inv := sq.isPushout.desc
        ((prodIsoTensor Z T).inv ≫ pushout.inl (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt))
        ((prodIsoTensor C' I).inv ≫ pushout.inr (prod.map c (𝟙 T)) (prod.map (𝟙 C') pt))
        hcomm₂
      hom_inv_id := pushout.hom_ext
        (by
          simp only [assoc, pushout.inl_desc_assoc, sq.isPushout.inl_desc, comp_id]
          rw [← assoc, Iso.hom_inv_id, id_comp])
        (by
          simp only [assoc, pushout.inr_desc_assoc, sq.isPushout.inr_desc, comp_id]
          rw [← assoc, Iso.hom_inv_id, id_comp])
      inv_hom_id := sq.hom_ext
        (by
          simp only [assoc, sq.isPushout.inl_desc_assoc, pushout.inl_desc, comp_id]
          rw [← assoc, Iso.inv_hom_id, id_comp])
        (by
          simp only [assoc, sq.isPushout.inr_desc_assoc, pushout.inr_desc, comp_id]
          rw [← assoc, Iso.inv_hom_id, id_comp]) }
  refine Arrow.isoMk lhsIso (prodIsoTensor Z I) (pushout.hom_ext ?_ ?_)
  · simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom]
    rw [← assoc, pushout.inl_desc, assoc, sq.inl_ι]
    change (prodIsoTensor Z T).hom ≫ (Z ◁ pt) = _
    rw [← assoc, inl_biasedPushoutProduct, ← MonoidalCategory.id_tensorHom,
      prod_map_comp_prodIsoTensor_hom]
  · simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom]
    rw [← assoc, pushout.inr_desc, assoc, sq.inr_ι]
    change (prodIsoTensor C' I).hom ≫ (c ▷ I) = _
    rw [← assoc, inr_biasedPushoutProduct, ← MonoidalCategory.tensorHom_id,
      prod_map_comp_prodIsoTensor_hom]

/-- When `C` is a Cartesian monoidal category, `biasedPushoutProduct c pt` is isomorphic in
`Arrow C` to Mathlib's pushout-product `Arrow.mk c □ Arrow.mk pt`. -/
noncomputable def biasedPushoutProductIsoPushoutProduct
    {C : Type u} [Category.{v} C] [HasPushouts C]
    [CartesianMonoidalCategory C] {C' Z T I : C} (c : C' ⟶ Z) (pt : T ⟶ I) :
    Arrow.mk (biasedPushoutProduct c pt) ≅ Arrow.mk c □ Arrow.mk pt :=
  biasedPushoutProductIsoSq c pt

/-- First projection of `(biasedPushoutProductIsoPushoutProduct c pt).hom.right`. -/
@[simp, reassoc]
lemma biasedPushoutProductIsoPushoutProduct_hom_right_fst
    {C : Type u} [Category.{v} C] [HasPushouts C]
    [CartesianMonoidalCategory C] {C' Z T I : C} (c : C' ⟶ Z) (pt : T ⟶ I) :
    (biasedPushoutProductIsoPushoutProduct c pt).hom.right ≫
      CartesianMonoidalCategory.fst Z I = prod.fst := by
  exact prodIsoTensor_hom_fst Z I

/-- Second projection of `(biasedPushoutProductIsoPushoutProduct c pt).hom.right`. -/
@[simp, reassoc]
lemma biasedPushoutProductIsoPushoutProduct_hom_right_snd
    {C : Type u} [Category.{v} C] [HasPushouts C]
    [CartesianMonoidalCategory C] {C' Z T I : C} (c : C' ⟶ Z) (pt : T ⟶ I) :
    (biasedPushoutProductIsoPushoutProduct c pt).hom.right ≫
      CartesianMonoidalCategory.snd Z I = prod.snd := by
  exact prodIsoTensor_hom_snd Z I

/-- First projection of `(biasedPushoutProductIsoPushoutProduct c pt).inv.right`. -/
@[reassoc (attr := simp)]
lemma biasedPushoutProductIsoPushoutProduct_inv_right_fst
    {C : Type u} [Category.{v} C] [HasPushouts C]
    [CartesianMonoidalCategory C] {C' Z T I : C} (c : C' ⟶ Z) (pt : T ⟶ I) :
    (biasedPushoutProductIsoPushoutProduct c pt).inv.right ≫ prod.fst =
      CartesianMonoidalCategory.fst Z I := by
  exact prodIsoTensor_inv_fst Z I

/-- Second projection of `(biasedPushoutProductIsoPushoutProduct c pt).inv.right`. -/
@[reassoc (attr := simp)]
lemma biasedPushoutProductIsoPushoutProduct_inv_right_snd
    {C : Type u} [Category.{v} C] [HasPushouts C]
    [CartesianMonoidalCategory C] {C' Z T I : C} (c : C' ⟶ Z) (pt : T ⟶ I) :
    (biasedPushoutProductIsoPushoutProduct c pt).inv.right ≫ prod.snd =
      CartesianMonoidalCategory.snd Z I := by
  exact prodIsoTensor_inv_snd Z I

end PushoutProductComparison

/-- Generating trivial cofibrations for `pt`-biased fibrations: morphisms
`biasedPushoutProduct c pt` for `c` in `cof`. -/
inductive biasedGeneratingTrivialCofibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) : MorphismProperty C where
  /-- Every biased pushout-product `biasedPushoutProduct c pt` for `c` in `cof` is a
  `pt`-biased generating trivial cofibration. -/
  | mk {C' Z : C} (c : C' ⟶ Z) (hc : cof c) :
      biasedGeneratingTrivialCofibrations cof pt (biasedPushoutProduct c pt)

/-- The class of `pt`-biased fibrations in `C`: morphisms with the right lifting property with
respect to `biasedGeneratingTrivialCofibrations cof pt`. -/
def biasedFibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) : MorphismProperty C :=
  (biasedGeneratingTrivialCofibrations cof pt).rlp

/-- Definitional formula for `biasedFibrations`. -/
theorem biasedFibrations_def
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) :
    biasedFibrations cof pt = (biasedGeneratingTrivialCofibrations cof pt).rlp := by
  rfl

/-- `biasedFibrations cof pt` is the right lifting property of
`biasedGeneratingTrivialCofibrations cof pt`. -/
lemma biasedFibrations_eq_rlp
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) :
    biasedFibrations cof pt = (biasedGeneratingTrivialCofibrations cof pt).rlp := by
  rfl

/-- Characterization of `biasedFibrations cof pt p` via lifting against all `pt`-biased
generating trivial cofibrations. -/
@[simp]
lemma biasedFibrations_iff
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) {X Y : C} (p : X ⟶ Y) :
    biasedFibrations cof pt p ↔
      ∀ ⦃A B : C⦄ (u : A ⟶ B),
        biasedGeneratingTrivialCofibrations cof pt u → HasLiftingProperty u p :=
  Iff.rfl

/-- Characterization of `biasedFibrations cof pt p` directly via `biasedPushoutProduct c pt`. -/
lemma biasedFibrations_iff_biasedPushoutProduct
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) {X Y : C} (p : X ⟶ Y) :
    biasedFibrations cof pt p ↔
      ∀ ⦃C' Z : C⦄ (c : C' ⟶ Z) (_ : cof c),
        HasLiftingProperty (biasedPushoutProduct c pt) p := by
  refine ⟨fun hp C' Z c hc ↦ hp _ (biasedGeneratingTrivialCofibrations.mk c hc),
    fun hp A B u hu ↦ ?_⟩
  cases hu with
  | mk c hc => exact hp c hc

/-- Predicate typeclass stating that `p : X ⟶ Y` is a `pt`-biased fibration with respect to
`cof`. -/
@[mk_iff]
class IsBiasedFibration
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) {X Y : C} (p : X ⟶ Y) : Prop where
  /-- `p` belongs to `biasedFibrations cof pt`. -/
  mem : biasedFibrations cof pt p

/-- `IsBiasedFibration cof pt p` iff `p` lifts against all `pt`-biased generating trivial
cofibrations. -/
lemma isBiasedFibration_iff_hasLiftingProperty
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) {X Y : C} (p : X ⟶ Y) :
    IsBiasedFibration cof pt p ↔
      ∀ ⦃A B : C⦄ (u : A ⟶ B),
        biasedGeneratingTrivialCofibrations cof pt u → HasLiftingProperty u p :=
  isBiasedFibration_iff cof pt p

/-- `IsBiasedFibration cof pt p` iff `p` lifts against all `biasedPushoutProduct c pt` with
`cof c`. -/
lemma isBiasedFibration_iff_biasedPushoutProduct
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) {X Y : C} (p : X ⟶ Y) :
    IsBiasedFibration cof pt p ↔
      ∀ ⦃C' Z : C⦄ (c : C' ⟶ Z) (_ : cof c),
        HasLiftingProperty (biasedPushoutProduct c pt) p :=
  (isBiasedFibration_iff cof pt p).trans (biasedFibrations_iff_biasedPushoutProduct cof pt p)

/-- `biasedFibrations cof pt` is stable under base change. -/
theorem biasedFibrations_isStableUnderBaseChange
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) :
    (biasedFibrations cof pt).IsStableUnderBaseChange := by
  rw [biasedFibrations_eq_rlp]
  infer_instance

/-- Scoped instance for `(biasedFibrations cof pt).IsStableUnderBaseChange`. -/
scoped instance instIsStableUnderBaseChangeBiasedFibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) :
    (biasedFibrations cof pt).IsStableUnderBaseChange :=
  biasedFibrations_isStableUnderBaseChange cof pt

/-- `biasedFibrations cof pt` is stable under retracts. -/
theorem biasedFibrations_isStableUnderRetracts
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) :
    (biasedFibrations cof pt).IsStableUnderRetracts := by
  rw [biasedFibrations_eq_rlp]
  infer_instance

/-- Scoped instance for `(biasedFibrations cof pt).IsStableUnderRetracts`. -/
scoped instance instIsStableUnderRetractsBiasedFibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) :
    (biasedFibrations cof pt).IsStableUnderRetracts :=
  biasedFibrations_isStableUnderRetracts cof pt

/-- `biasedFibrations cof pt` is multiplicative. -/
theorem biasedFibrations_isMultiplicative
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) :
    (biasedFibrations cof pt).IsMultiplicative := by
  rw [biasedFibrations_eq_rlp]
  infer_instance

/-- Scoped instance for `(biasedFibrations cof pt).IsMultiplicative`. -/
scoped instance instIsMultiplicativeBiasedFibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) :
    (biasedFibrations cof pt).IsMultiplicative :=
  biasedFibrations_isMultiplicative cof pt

/-- Every isomorphism is a `pt`-biased fibration. -/
scoped instance IsBiasedFibration.of_isIso
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {cof : MorphismProperty C} {T I : C} {pt : T ⟶ I} {X Y : C} (p : X ⟶ Y) [IsIso p] :
    IsBiasedFibration cof pt p where
  mem := MorphismProperty.rlp_of_isIso _ p

/-- The composition of two `pt`-biased fibrations is a `pt`-biased fibration. -/
scoped instance IsBiasedFibration.comp
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {cof : MorphismProperty C} {T I : C} {pt : T ⟶ I} {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z)
    [hp : IsBiasedFibration cof pt p] [hq : IsBiasedFibration cof pt q] :
    IsBiasedFibration cof pt (p ≫ q) where
  mem := (biasedFibrations cof pt).comp_mem p q hp.mem hq.mem

/-- `pt`-biased fibrations are closed under pullback. -/
lemma IsBiasedFibration.of_isPullback
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {cof : MorphismProperty C} {T I : C} {pt : T ⟶ I} {X Y Y' S : C}
    {f : X ⟶ S} {g : Y ⟶ S} {f' : Y' ⟶ Y} {g' : Y' ⟶ X}
    (sq : IsPullback g' f' f g) [hf : IsBiasedFibration cof pt f] :
    IsBiasedFibration cof pt f' where
  mem := MorphismProperty.IsStableUnderBaseChange.of_isPullback sq hf.mem

/-- `pt`-biased fibrations are closed under retracts. -/
lemma IsBiasedFibration.of_retract
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {cof : MorphismProperty C} {T I : C} {pt : T ⟶ I} {X Y Z W : C}
    {p' : X ⟶ Y} {p : Z ⟶ W} (h : RetractArrow p' p) [hp : IsBiasedFibration cof pt p] :
    IsBiasedFibration cof pt p' where
  mem := MorphismProperty.of_retract h hp.mem

/-- The class of `pt`-biased trivial cofibrations: morphisms having the left lifting property with
respect to all `pt`-biased fibrations. -/
def biasedTrivialCofibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) : MorphismProperty C :=
  (biasedFibrations cof pt).llp

/-- Definitional formula for `biasedTrivialCofibrations`. -/
theorem biasedTrivialCofibrations_def
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) :
    biasedTrivialCofibrations cof pt = (biasedFibrations cof pt).llp := by
  rfl

/-- `biasedTrivialCofibrations cof pt` is the left lifting property of
`biasedFibrations cof pt`. -/
lemma biasedTrivialCofibrations_eq_llp
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) :
    biasedTrivialCofibrations cof pt = (biasedFibrations cof pt).llp := by
  rfl

/-- Characterization of `biasedTrivialCofibrations cof pt u` via lifting against all `pt`-biased
fibrations. -/
@[simp]
lemma biasedTrivialCofibrations_iff
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) {A B : C} (u : A ⟶ B) :
    biasedTrivialCofibrations cof pt u ↔
      ∀ ⦃X Y : C⦄ (p : X ⟶ Y), biasedFibrations cof pt p → HasLiftingProperty u p :=
  Iff.rfl

/-- Every `pt`-biased generating trivial cofibration lies in `biasedTrivialCofibrations`. -/
theorem biasedGeneratingTrivialCofibrations_le_biasedTrivialCofibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) :
    biasedGeneratingTrivialCofibrations cof pt ≤ biasedTrivialCofibrations cof pt := by
  rw [biasedTrivialCofibrations_eq_llp, biasedFibrations_eq_rlp]
  exact (biasedGeneratingTrivialCofibrations cof pt).le_llp_rlp

/-- `biasedTrivialCofibrations cof pt` is stable under retracts. -/
theorem biasedTrivialCofibrations_isStableUnderRetracts
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) :
    (biasedTrivialCofibrations cof pt).IsStableUnderRetracts := by
  rw [biasedTrivialCofibrations_eq_llp]
  infer_instance

/-- Scoped instance for `(biasedTrivialCofibrations cof pt).IsStableUnderRetracts`. -/
scoped instance instIsStableUnderRetractsBiasedTrivialCofibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (pt : T ⟶ I) :
    (biasedTrivialCofibrations cof pt).IsStableUnderRetracts :=
  biasedTrivialCofibrations_isStableUnderRetracts cof pt

/-- When `T` is terminal, every `pt`-biased generating trivial cofibration is arrow-isomorphic to
a generating trivial cofibration for `(cof, I)`. -/
theorem biasedGeneratingTrivialCofibrations_le_isoClosure
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (hT : IsTerminal T) (pt : T ⟶ I) :
    biasedGeneratingTrivialCofibrations cof pt ≤
      (generatingTrivialCofibrations cof I).isoClosure := by
  intro A B u hu
  cases hu with
  | @mk C' Z c hc =>
    exact ⟨_, _, gtcMap c (hT.from Z ≫ pt),
      generatingTrivialCofibrations.mk c hc (hT.from Z ≫ pt),
      ⟨(biasedPushoutProductIsoGtcMap hT c pt).symm⟩⟩

/-- When `T` is terminal, every generic fibration is a `pt`-biased fibration. -/
theorem genericFibrations_le_biasedFibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (hT : IsTerminal T) (pt : T ⟶ I) :
    genericFibrations cof I ≤ biasedFibrations cof pt := by
  intro X Y p hp A B u hu
  cases hu with
  | @mk C' Z c hc =>
    have hgtc : HasLiftingProperty (gtcMap c (hT.from Z ≫ pt)) p :=
      hp _ (generatingTrivialCofibrations.mk c hc (hT.from Z ≫ pt))
    exact HasLiftingProperty.of_arrow_iso_left (biasedPushoutProductIsoGtcMap hT c pt).symm p

/-- When `T` is terminal, an `IsGenericFibration cof I p` instance yields
`IsBiasedFibration cof pt p`. -/
lemma IsGenericFibration.toIsBiasedFibration
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    {cof : MorphismProperty C} {T I : C} (hT : IsTerminal T) (pt : T ⟶ I)
    {X Y : C} (p : X ⟶ Y) [hp : IsGenericFibration cof I p] :
    IsBiasedFibration cof pt p where
  mem := genericFibrations_le_biasedFibrations cof hT pt p hp.mem

/-- When `T` is terminal, every `pt`-biased trivial cofibration is a generic trivial cofibration. -/
theorem biasedTrivialCofibrations_le_genericTrivialCofibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (hT : IsTerminal T) (pt : T ⟶ I) :
    biasedTrivialCofibrations cof pt ≤ genericTrivialCofibrations cof I := by
  rw [biasedTrivialCofibrations_eq_llp, genericTrivialCofibrations_eq_llp]
  exact MorphismProperty.antitone_llp (genericFibrations_le_biasedFibrations cof hT pt)

/-- When `T` is terminal, every `pt`-biased generating trivial cofibration is a generic trivial
cofibration. -/
theorem biasedGeneratingTrivialCofibrations_le_genericTrivialCofibrations
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) {T I : C} (hT : IsTerminal T) (pt : T ⟶ I) :
    biasedGeneratingTrivialCofibrations cof pt ≤ genericTrivialCofibrations cof I :=
  (biasedGeneratingTrivialCofibrations_le_biasedTrivialCofibrations cof pt).trans
    (biasedTrivialCofibrations_le_genericTrivialCofibrations cof hT pt)

end BiasedPushoutProduct

end Papers.arxiv_2402_04227
