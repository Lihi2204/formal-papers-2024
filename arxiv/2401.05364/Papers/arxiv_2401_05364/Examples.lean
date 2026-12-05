module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Gogioso, Vincent Wang-Maścianica,
   Muhammad Hamza Waseem, Carlo Maria Scandolo, Bob Coecke, "Constructor Theory as Process
   Theory", arXiv:2401.05364 (arXiv:2401.05364v1), https://arxiv.org/abs/2401.05364v1, DOI:
   https://doi.org/10.4204/EPTCS.397.9. Copyright (c) 2023 S. Gogioso, V. Wang-Maścianica,
   M. H. Waseem, C. M. Scandolo and B. Coecke, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2401_05364.ConceivableTasks
public import Papers.arxiv_2401_05364.PossibleTasks
public import Papers.arxiv_2401_05364.PossibleTaskCategories
public import Papers.arxiv_2401_05364.CoarseGraining
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Worked Process-Theoretic Examples: Catalyst Separation and Coarse-Graining

This module instantiates the process-theoretic framework of Gogioso, Wang-Maścianica, Waseem,
Scandolo, and Coecke, *Constructor Theory as Process Theory* (`arXiv:2401.05364v1`), in Lean with
standard axioms, connecting the finite-versus-infinite catalyst motivation in Section 1 (lines
150–154) with conceivable tasks in Section 2, possible tasks and their symmetric monoidal
subcategories in Section 3, and attribute coarse-graining in Section 4.

## Main declarations

* `isoTypeProp`, `injTypeProp`: reversible (bijective) and lossless (injective) morphism properties
  on `Type 0`, with `IsStableUnderBraiding`, `HasPointStates injTypeProp`,
  `not_hasPointStates_isoTypeProp`, and `injTypeProp_endo_iff_isoTypeProp_of_finite`.
* `finiteObjProp`, `allTypeObjProp`, `finiteReversibleChoice`, `finiteReversibleSubSMC`,
  `unboundedReversibleChoice`, `unboundedReversibleSubSMC`: choices of finite versus arbitrary
  substrates and their induced `RelSubSMC.{0}` subcategories of possible tasks.
* `bitResetTask`, `not_isIso_bitResetTask`, `not_isPossibleTask_finiteReversible_bitReset`,
  `not_homProp_finiteReversibleSubSMC_bitReset`: constructor-free impossibility and impossibility
  under any finite catalyst of resetting an arbitrary bit to `false`.
* `Tape`, `tapeStepEquiv`, `tapeReadySet`, `tapeReadyAttr`,
  `not_realizes_bitReset_univ_of_bijective`, `isPossibleTask_unboundedReversible_bitReset`,
  `homProp_unboundedReversibleSubSMC_bitReset`: possibility of `bitResetTask` via a bijective
  shift process on an infinite supply/waste tape constructor.
* `chaoticBoolTask`, `partialFalseTask`, `not_isPossibleTask_unboundedReversible_partialFalse`,
  `strict_hierarchy_bool_tasks`: strict four-level chain separating bijective tasks, finite-catalyst
  possible tasks, unbounded-catalyst possible tasks, and all conceivable tasks on `Bool`.
* `firstBitAntichain`, `parityAntichain`, `firstBitFiniteCoarseObj`, `parityFiniteCoarseObj`,
  `firstBitUnboundedCoarseObj`, `cnotTask`, `cnotFirstBitCoarseHom`, `parityToFirstBitCoarseIso`,
  `bitResetFirstCoarseHom`, `unboundedReversible_end_to_end_benchmark`: end-to-end integration of
  possible-task subcategories with `CoarseGrainedCat`, `singletonEmbedding`, and
  `forgetCoarseToRel`.

## Source correspondence

* Section 1, lines 150–154 (finite paint exhaustion versus infinite reusable catalyst) and
  Section 3, Definitions 3.1–3.3 & Proposition 3.4 (lines 362–445): `finiteReversibleChoice`,
  `unboundedReversibleChoice`, `not_isPossibleTask_finiteReversible_bitReset`, and
  `isPossibleTask_unboundedReversible_bitReset`.
* Section 2 (lines 188–355) and Section 3, Proposition 3.4 (lines 427–445):
  `strict_hierarchy_bool_tasks`.
* Section 4, Definitions 4.1–4.2, Proposition 4.3, and Remarks 4.4–4.5 (lines 448–619):
  `firstBitAntichain`, `parityAntichain`, `cnotFirstBitCoarseHom`, `parityToFirstBitCoarseIso`,
  `bitResetFirstCoarseHom`, and `unboundedReversible_end_to_end_benchmark`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_05364

open CategoryTheory MonoidalCategory

/-! ### Reversible and Lossless Concrete Process Theories on `Type 0` -/

/-- Bijective (invertible) processes in `Type 0`. -/
def isoTypeProp : MorphismProperty (Type 0) :=
  MorphismProperty.isomorphisms (Type 0)

/-- Unfolding lemma for `isoTypeProp`. -/
theorem isoTypeProp_def : isoTypeProp = MorphismProperty.isomorphisms (Type 0) := by rfl

/-- Characterization of `isoTypeProp` as `IsIso` in `Type 0`. -/
@[simp] theorem isoTypeProp_iff {X Y : Type 0} (f : X ⟶ Y) :
    isoTypeProp f ↔ IsIso f := Iff.rfl

/-- Equivalence of `isoTypeProp` with `Function.Bijective`. -/
theorem isoTypeProp_iff_bijective {X Y : Type 0} (f : X ⟶ Y) :
    isoTypeProp f ↔ Function.Bijective f := by
  rw [isoTypeProp_iff, isIso_iff_bijective]

/-- `isoTypeProp` is closed under symmetric monoidal composition and coherence morphisms. -/
instance instBraidedIsoTypeProp : isoTypeProp.IsStableUnderBraiding where
  toIsMonoidal :=
    { id_mem := fun X => inferInstanceAs (IsIso (𝟙 X))
      comp_mem := fun f g (_ : IsIso f) (_ : IsIso g) => inferInstanceAs (IsIso (f ≫ g))
      whiskerLeft := fun X _ _ g (_ : IsIso g) => inferInstanceAs (IsIso (X ◁ g))
      whiskerRight := fun f (_ : IsIso f) Y => inferInstanceAs (IsIso (f ▷ Y)) }
  associator_hom_mem X Y Z := inferInstanceAs (IsIso (α_ X Y Z).hom)
  associator_inv_mem X Y Z := inferInstanceAs (IsIso (α_ X Y Z).inv)
  leftUnitor_hom_mem X := inferInstanceAs (IsIso (λ_ X).hom)
  leftUnitor_inv_mem X := inferInstanceAs (IsIso (λ_ X).inv)
  rightUnitor_hom_mem X := inferInstanceAs (IsIso (ρ_ X).hom)
  rightUnitor_inv_mem X := inferInstanceAs (IsIso (ρ_ X).inv)
  braiding_hom_mem X Y := inferInstanceAs (IsIso (β_ X Y).hom)
  braiding_inv_mem X Y := inferInstanceAs (IsIso (β_ X Y).inv)

/-- Purely bijective morphisms `isoTypeProp` do not include point-state preparations `1 ⟶ Bool`,
since a map from a singleton to a two-element set is not surjective. -/
theorem not_hasPointStates_isoTypeProp : ¬ HasPointStates isoTypeProp := by
  intro h
  have hbij : Function.Bijective (TypeCat.ofHom fun _ : PUnit.{1} => false) :=
    (isoTypeProp_iff_bijective _).mp (h.point_mem (TypeCat.ofHom fun _ : PUnit.{1} => false))
  obtain ⟨_, hu⟩ := hbij.2 true
  exact Bool.false_ne_true hu

/-- Lossless (injective / monic) processes in `Type 0`, which contain all bijections and all
point-state preparations `𝟙_ (Type 0) ⟶ X` while coinciding with bijections on every finite
endo-system. -/
def injTypeProp : MorphismProperty (Type 0) :=
  MorphismProperty.monomorphisms (Type 0)

/-- Unfolding lemma for `injTypeProp`. -/
theorem injTypeProp_def : injTypeProp = MorphismProperty.monomorphisms (Type 0) := by rfl

/-- Equivalence of `injTypeProp` with `Function.Injective`. -/
@[simp] theorem injTypeProp_iff_injective {X Y : Type 0} (f : X ⟶ Y) :
    injTypeProp f ↔ Function.Injective f := by
  change Mono f ↔ Function.Injective f
  exact mono_iff_injective f

/-- Every reversible bijection in `isoTypeProp` belongs to `injTypeProp`. -/
theorem isoTypeProp_le_injTypeProp : isoTypeProp ≤ injTypeProp :=
  fun _ _ f hf => (injTypeProp_iff_injective f).mpr ((isoTypeProp_iff_bijective f).mp hf).1

/-- On any finite type `X`, lossless endo-processes `injTypeProp` coincide with reversible
bijections `isoTypeProp`. -/
theorem injTypeProp_endo_iff_isoTypeProp_of_finite {X : Type 0} [Finite X] (f : X ⟶ X) :
    injTypeProp f ↔ isoTypeProp f := by
  rw [injTypeProp_iff_injective, isoTypeProp_iff_bijective]
  exact ⟨fun hinj => ⟨hinj, Finite.surjective_of_injective hinj⟩, fun hbij => hbij.1⟩

/-- `injTypeProp` is closed under symmetric monoidal composition and coherence morphisms. -/
instance instBraidedInjTypeProp : injTypeProp.IsStableUnderBraiding where
  toIsMonoidal :=
    { id_mem := fun X => (injTypeProp_iff_injective (𝟙 X)).mpr Function.injective_id
      comp_mem := fun f g hf hg => (injTypeProp_iff_injective (f ≫ g)).mpr
        (((injTypeProp_iff_injective g).mp hg).comp ((injTypeProp_iff_injective f).mp hf))
      whiskerLeft := fun X _ _ g hg => (injTypeProp_iff_injective (X ◁ g)).mpr
        (Function.injective_id.prodMap ((injTypeProp_iff_injective g).mp hg))
      whiskerRight := fun f hf Y => (injTypeProp_iff_injective (f ▷ Y)).mpr
        (((injTypeProp_iff_injective f).mp hf).prodMap Function.injective_id) }
  associator_hom_mem X Y Z := isoTypeProp_le_injTypeProp _ (inferInstanceAs (IsIso (α_ X Y Z).hom))
  associator_inv_mem X Y Z := isoTypeProp_le_injTypeProp _ (inferInstanceAs (IsIso (α_ X Y Z).inv))
  leftUnitor_hom_mem X := isoTypeProp_le_injTypeProp _ (inferInstanceAs (IsIso (λ_ X).hom))
  leftUnitor_inv_mem X := isoTypeProp_le_injTypeProp _ (inferInstanceAs (IsIso (λ_ X).inv))
  rightUnitor_hom_mem X := isoTypeProp_le_injTypeProp _ (inferInstanceAs (IsIso (ρ_ X).hom))
  rightUnitor_inv_mem X := isoTypeProp_le_injTypeProp _ (inferInstanceAs (IsIso (ρ_ X).inv))
  braiding_hom_mem X Y := isoTypeProp_le_injTypeProp _ (inferInstanceAs (IsIso (β_ X Y).hom))
  braiding_inv_mem X Y := isoTypeProp_le_injTypeProp _ (inferInstanceAs (IsIso (β_ X Y).inv))

/-- Every point-state preparation `𝟙_ (Type 0) ⟶ X` is injective and hence belongs to
`injTypeProp`. -/
instance instHasPointStatesInjTypeProp : HasPointStates injTypeProp where
  point_mem ρ := (injTypeProp_iff_injective ρ).mpr fun u₁ u₂ _ =>
    Subsingleton.elim (α := PUnit) u₁ u₂

/-- Object property on `Type 0` selecting finite state spaces. -/
def finiteObjProp : ObjectProperty (Type 0) := fun X => Finite X

/-- Unfolding lemma for `finiteObjProp`. -/
@[simp] theorem finiteObjProp_iff (X : Type 0) : finiteObjProp X ↔ Finite X := Iff.rfl

/-- Finite types are closed under the monoidal unit `PUnit` and Cartesian product. -/
instance instIsMonoidalFiniteObjProp : finiteObjProp.IsMonoidal where
  prop_unit := inferInstanceAs (Finite PUnit)
  prop_tensor X Y hX hY := by
    classical
    let _ : Finite X := hX
    let _ : Finite Y := hY
    let _ : Fintype X := Fintype.ofFinite X
    let _ : Fintype Y := Fintype.ofFinite Y
    exact Finite.of_fintype (X × Y)

/-- Object property on `Type 0` selecting all types (allowing infinite constructors). -/
def allTypeObjProp : ObjectProperty (Type 0) := ⊤

/-- Unfolding lemma for `allTypeObjProp`. -/
@[simp] theorem allTypeObjProp_apply (X : Type 0) : allTypeObjProp X := trivial

/-- `allTypeObjProp` is closed under the monoidal unit and Cartesian product. -/
instance instIsMonoidalAllTypeObjProp : allTypeObjProp.IsMonoidal where
  prop_unit := trivial
  prop_tensor _ _ _ _ := trivial

/-- Concrete choice of substrates restricting systems and constructors to finite types under
lossless processes (where every finite endo-process is a reversible bijection). -/
abbrev finiteReversibleChoice : ChoiceOfSubstrates (WideSubcategory injTypeProp) :=
  concreteChoiceOfSubstrates injTypeProp finiteObjProp

/-- Sub-SMC of `RelCat.{0}` of tasks possible using finite constructors in
`finiteReversibleChoice`. -/
abbrev finiteReversibleSubSMC : RelSubSMC.{0} :=
  possibleTasksRelSubSMC injTypeProp finiteObjProp

/-- Concrete choice of substrates allowing arbitrary `Type 0` systems and constructors under
lossless processes. -/
abbrev unboundedReversibleChoice : ChoiceOfSubstrates (WideSubcategory injTypeProp) :=
  concreteChoiceOfSubstrates injTypeProp allTypeObjProp

/-- Sub-SMC of `RelCat.{0}` of tasks possible using arbitrary (possibly infinite) constructors in
`unboundedReversibleChoice`. -/
abbrev unboundedReversibleSubSMC : RelSubSMC.{0} :=
  possibleTasksRelSubSMC injTypeProp allTypeObjProp

/-- An object `X` of `RelCat.{0}` belongs to `finiteReversibleSubSMC` iff `asType X` is finite. -/
theorem finiteReversibleSubSMC_objProp_iff (X : RelCat.{0}) :
    finiteReversibleSubSMC.objProp X ↔ Finite (asType X) :=
  concreteRelObjProp_iff_of_hasPointStates injTypeProp finiteObjProp X

/-- Every object `X` of `RelCat.{0}` belongs to `unboundedReversibleSubSMC`. -/
theorem unboundedReversibleSubSMC_objProp (X : RelCat.{0}) :
    unboundedReversibleSubSMC.objProp X :=
  (concreteRelObjProp_iff_of_hasPointStates injTypeProp allTypeObjProp X).mpr trivial

/-! ### Helper Equivalences for Concrete Point-State Spaces -/

private theorem wideProcessState_ext {P : MorphismProperty (Type 0)} [P.IsStableUnderBraiding]
    {X : WideSubcategory P} {ρ₁ ρ₂ : ProcessState (WideSubcategory P) X}
    (h : ρ₁.hom PUnit.unit = ρ₂.hom PUnit.unit) : ρ₁ = ρ₂ := by
  apply WideSubcategory.hom_ext
  ext u
  exact h

/-- Canonical bijection evaluating a point state in `concreteChoiceOfSubstrates P SigmaObj` at
`PUnit.unit`. -/
def stateValEquiv {P : MorphismProperty (Type 0)} [P.IsStableUnderBraiding]
    {SigmaObj : ObjectProperty (Type 0)} [SigmaObj.IsMonoidal]
    (H : (concreteChoiceOfSubstrates P SigmaObj).Substrate) :
    (concreteChoiceOfSubstrates P SigmaObj).StateType H ≃ H.obj.obj where
  toFun ρ := ρ.1.hom PUnit.unit
  invFun x := ⟨⟨TypeCat.ofHom (fun _ : PUnit => x), H.property.2 x⟩, trivial⟩
  left_inv _ := Subtype.ext (wideProcessState_ext rfl)
  right_inv _ := rfl

private theorem concrete_tensorState_comp_eq_iff {P : MorphismProperty (Type 0)}
    [P.IsStableUnderBraiding] {SigmaObj : ObjectProperty (Type 0)} [SigmaObj.IsMonoidal]
    {H K W : (concreteChoiceOfSubstrates P SigmaObj).Substrate}
    (f : (H ⊗ W).obj ⟶ (K ⊗ W).obj)
    (ρ : (concreteChoiceOfSubstrates P SigmaObj).StateType H)
    (γ : (concreteChoiceOfSubstrates P SigmaObj).StateType W)
    (ρ' : (concreteChoiceOfSubstrates P SigmaObj).StateType K)
    (γ' : (concreteChoiceOfSubstrates P SigmaObj).StateType W) :
    tensorState ρ.1 γ.1 ≫ f = tensorState ρ'.1 γ'.1 ↔
      f.hom (stateValEquiv H ρ, stateValEquiv W γ) =
        (stateValEquiv K ρ', stateValEquiv W γ') := by
  constructor
  · intro h
    have hval := congrArg
      (fun g : ProcessState (WideSubcategory P) (K ⊗ W).obj => g.hom PUnit.unit) h
    rw [tensorState_def] at hval
    change f.hom (ρ.1.hom PUnit.unit, γ.1.hom PUnit.unit) = _ at hval
    rw [tensorState_def] at hval
    exact hval
  · intro h
    apply wideProcessState_ext
    rw [tensorState_def, tensorState_def]
    exact h

private theorem relIso_to_equiv {X Y : RelCat.{0}} (e : X ≅ Y) :
    ∃ φ : asType X ≃ asType Y,
      e.hom = RelCat.graphFunctor.map (TypeCat.ofHom φ) ∧
      e.inv = RelCat.graphFunctor.map (TypeCat.ofHom φ.symm) := by
  have _ : IsIso e.hom := inferInstance
  obtain ⟨isoT, hiso⟩ := (RelCat.rel_iso_iff e.hom).mp inferInstance
  let φ : asType X ≃ asType Y := isoT.toEquiv
  have hhom : e.hom = RelCat.graphFunctor.map (TypeCat.ofHom φ) := hiso.symm
  have hinv : e.inv = RelCat.graphFunctor.map (TypeCat.ofHom φ.symm) := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id, hhom]
    change 𝟙 (ofType (asType X)) =
      RelCat.graphFunctor.map (TypeCat.ofHom φ) ≫ RelCat.graphFunctor.map (TypeCat.ofHom φ.symm)
    rw [← RelCat.graphFunctor.map_comp]
    have hid : (TypeCat.ofHom φ : asType X ⟶ asType Y) ≫ TypeCat.ofHom φ.symm = 𝟙 (asType X) := by
      ext x
      exact φ.symm_apply_apply x
    rw [hid, RelCat.graphFunctor.map_id]
  exact ⟨φ, hhom, hinv⟩

private theorem concrete_isTaskInducing {P : MorphismProperty (Type 0)} [P.IsStableUnderBraiding]
    {SigmaObj : ObjectProperty (Type 0)} [SigmaObj.IsMonoidal]
    {H K : (concreteChoiceOfSubstrates P SigmaObj).Substrate} (f : H.obj ⟶ K.obj) :
    IsTaskInducing (concreteChoiceOfSubstrates P SigmaObj) H K f :=
  (isTaskInducing_def _ H K f).mpr fun _ _ => trivial

/-! ### Finite vs Infinite Catalyst Separation for Bit Reset -/

/-- The conceivable bit-reset task `Bool ⟶ Bool` sending both `false` and `true` to `false`. -/
def bitResetTask : ofType Bool ⟶ ofType Bool :=
  RelCat.graphFunctor.map (TypeCat.ofHom fun _ : Bool => false)

/-- Unfolding lemma for `bitResetTask`. -/
theorem bitResetTask_def :
    bitResetTask = RelCat.graphFunctor.map (TypeCat.ofHom fun _ : Bool => false) := by rfl

/-- Input-output membership characterization of `bitResetTask`. -/
@[simp] theorem mem_bitResetTask_rel (x y : Bool) :
    (x, y) ∈ bitResetTask.rel ↔ y = false := by
  rw [bitResetTask_def, mem_graphFunctor_map_rel]
  exact eq_comm

/-- Constructor-free impossibility: `bitResetTask` is not an isomorphism in `RelCat.{0}`. -/
theorem not_isIso_bitResetTask : ¬ IsIso bitResetTask := by
  intro hIso
  have hcomp : bitResetTask ≫ inv bitResetTask = 𝟙 (ofType Bool) := IsIso.hom_inv_id bitResetTask
  have ht : (true, true) ∈ (bitResetTask ≫ inv bitResetTask).rel := by
    rw [hcomp]
    exact (mem_id_rel (X := ofType Bool) true true).mpr rfl
  obtain ⟨b, hb₁, hb₂⟩ := (mem_comp_rel bitResetTask (inv bitResetTask) true true).mp ht
  have hbf : b = false := (mem_bitResetTask_rel true b).mp hb₁
  subst hbf
  have hft : (false, true) ∈ (bitResetTask ≫ inv bitResetTask).rel :=
    (mem_comp_rel bitResetTask (inv bitResetTask) false true).mpr
      ⟨false, (mem_bitResetTask_rel false false).mpr rfl, hb₂⟩
  rw [hcomp] at hft
  exact Bool.false_ne_true ((mem_id_rel (X := ofType Bool) false true).mp hft)

/-- The constant function `Bool → Bool` underlying `bitResetTask` is not in `injTypeProp`. -/
theorem not_injTypeProp_bitReset : ¬ injTypeProp (TypeCat.ofHom fun _ : Bool => false) := by
  rw [injTypeProp_iff_injective]
  intro hinj
  exact Bool.false_ne_true (hinj rfl)

/-- `ofType Bool` bundled as an object of `finiteReversibleSubSMC.objProp.FullSubcategory`. -/
abbrev boolFiniteSubObj : finiteReversibleSubSMC.objProp.FullSubcategory :=
  ⟨ofType Bool, (finiteReversibleSubSMC_objProp_iff (ofType Bool)).mpr
    (inferInstanceAs (Finite Bool))⟩

/-- `ofType Bool` bundled as an object of `unboundedReversibleSubSMC.objProp.FullSubcategory`. -/
abbrev boolUnboundedSubObj : unboundedReversibleSubSMC.objProp.FullSubcategory :=
  ⟨ofType Bool, unboundedReversibleSubSMC_objProp (ofType Bool)⟩

/-- `Bool` as a concrete substrate in `finiteReversibleChoice`. -/
abbrev boolFiniteSubstrate : finiteReversibleChoice.Substrate :=
  toConcreteSubstrate injTypeProp finiteObjProp boolFiniteSubObj

/-- `Bool` as a concrete substrate in `unboundedReversibleChoice`. -/
abbrev boolUnboundedSubstrate : unboundedReversibleChoice.Substrate :=
  toConcreteSubstrate injTypeProp allTypeObjProp boolUnboundedSubObj

/-- The bit-reset task expressed directly on `finiteReversibleChoice.stateObj boolFiniteSubstrate`,
mapping every point state of `Bool` to the `false` point state. -/
def bitResetFiniteStateTask :
    finiteReversibleChoice.stateObj boolFiniteSubstrate ⟶
      finiteReversibleChoice.stateObj boolFiniteSubstrate :=
  mkRel {p | p.2 = (stateValEquiv boolFiniteSubstrate).symm false}

/-- Membership characterization of `bitResetFiniteStateTask`. -/
@[simp] theorem mem_bitResetFiniteStateTask_rel
    (ρ ρ' : finiteReversibleChoice.StateType boolFiniteSubstrate) :
    (ρ, ρ') ∈ bitResetFiniteStateTask.rel ↔
      ρ' = (stateValEquiv boolFiniteSubstrate).symm false := by
  dsimp [bitResetFiniteStateTask]
  rw [mkRel_rel]
  rfl

/-- The bit-reset task expressed directly on
`unboundedReversibleChoice.stateObj boolUnboundedSubstrate`. -/
def bitResetUnboundedStateTask :
    unboundedReversibleChoice.stateObj boolUnboundedSubstrate ⟶
      unboundedReversibleChoice.stateObj boolUnboundedSubstrate :=
  mkRel {p | p.2 = (stateValEquiv boolUnboundedSubstrate).symm false}

/-- Membership characterization of `bitResetUnboundedStateTask`. -/
@[simp] theorem mem_bitResetUnboundedStateTask_rel
    (ρ ρ' : unboundedReversibleChoice.StateType boolUnboundedSubstrate) :
    (ρ, ρ') ∈ bitResetUnboundedStateTask.rel ↔
      ρ' = (stateValEquiv boolUnboundedSubstrate).symm false := by
  dsimp [bitResetUnboundedStateTask]
  rw [mkRel_rel]
  rfl

private theorem not_isPossibleTask_finiteReversible_const
    (ρ₀ : finiteReversibleChoice.StateType boolFiniteSubstrate)
    {A : finiteReversibleChoice.stateObj boolFiniteSubstrate ⟶
      finiteReversibleChoice.stateObj boolFiniteSubstrate}
    (hA : ∀ (ρ ρ' : finiteReversibleChoice.StateType boolFiniteSubstrate),
      (ρ, ρ') ∈ A.rel ↔ ρ' = ρ₀) :
    ¬ IsPossibleTask finiteReversibleChoice boolFiniteSubstrate boolFiniteSubstrate A := by
  classical
  rw [isPossibleTask_iff_statewise]
  rintro ⟨W, P, f, _, hreal, hpres⟩
  have hfinW : Finite W.obj.obj := W.property.1
  let _ : Finite W.obj.obj := hfinW
  let _ : Finite (finiteReversibleChoice.StateType W) :=
    Finite.of_equiv W.obj.obj (stateValEquiv W).symm
  let _ : Fintype ↥P := Fintype.ofFinite ↥P
  obtain ⟨γ₀, hγ₀, _, _⟩ := (hreal ρ₀ ρ₀).mp ((hA ρ₀ ρ₀).mpr rfl)
  have hcard_pos : 0 < Fintype.card ↥P := Fintype.card_pos_iff.mpr ⟨⟨γ₀, hγ₀⟩⟩
  let b₀ : Bool := stateValEquiv boolFiniteSubstrate ρ₀
  have hstep : ∀ (b : Bool) (γ : ↥P),
      let out := f.hom (b, stateValEquiv W γ.1)
      out.1 = b₀ ∧ (stateValEquiv W).symm out.2 ∈ P := by
    intro b γ
    let ρb := (stateValEquiv boolFiniteSubstrate).symm b
    let out := f.hom (b, stateValEquiv W γ.1)
    let ρ' := (stateValEquiv boolFiniteSubstrate).symm out.1
    let γ' := (stateValEquiv W).symm out.2
    have heq : tensorState ρb.1 γ.1.1 ≫ f = tensorState ρ'.1 γ'.1 := by
      rw [concrete_tensorState_comp_eq_iff]
      have hb : stateValEquiv boolFiniteSubstrate ρb = b :=
        (stateValEquiv boolFiniteSubstrate).apply_symm_apply b
      have hρ'1 : stateValEquiv boolFiniteSubstrate ρ' = out.1 :=
        (stateValEquiv boolFiniteSubstrate).apply_symm_apply out.1
      have hγ'2 : stateValEquiv W γ' = out.2 :=
        (stateValEquiv W).apply_symm_apply out.2
      rw [hb, hρ'1, hγ'2]
      rfl
    have hγ' : γ' ∈ P := hpres ρb γ.1 γ.2 ρ' γ' heq
    have hρ' : ρ' = ρ₀ := (hA ρb ρ').mp ((hreal ρb ρ').mpr ⟨γ.1, γ.2, γ', heq⟩)
    have hout1 : out.1 = b₀ := by
      have h1 := congrArg (stateValEquiv boolFiniteSubstrate) hρ'
      exact ((stateValEquiv boolFiniteSubstrate).apply_symm_apply out.1).symm.trans h1
    exact ⟨hout1, hγ'⟩
  let stepFn : Bool × ↥P → ↥P := fun p =>
    ⟨(stateValEquiv W).symm (f.hom (p.1, stateValEquiv W p.2.1)).2, (hstep p.1 p.2).2⟩
  have hinj_step : Function.Injective stepFn := by
    rintro ⟨b₁, γ₁⟩ ⟨b₂, γ₂⟩ heq
    have h2 : (f.hom (b₁, stateValEquiv W γ₁.1)).2 = (f.hom (b₂, stateValEquiv W γ₂.1)).2 := by
      have hsub := congrArg Subtype.val heq
      exact (stateValEquiv W).symm.injective hsub
    have h1 : (f.hom (b₁, stateValEquiv W γ₁.1)).1 = (f.hom (b₂, stateValEquiv W γ₂.1)).1 :=
      (hstep b₁ γ₁).1.trans (hstep b₂ γ₂).1.symm
    have hpair : f.hom (b₁, stateValEquiv W γ₁.1) = f.hom (b₂, stateValEquiv W γ₂.1) :=
      Prod.ext h1 h2
    have hinj_f : Function.Injective f.hom := (injTypeProp_iff_injective f.hom).mp f.2
    have hin_eq := hinj_f hpair
    rcases Prod.mk.inj hin_eq with ⟨rfl, hw⟩
    exact Prod.ext rfl (Subtype.ext ((stateValEquiv W).injective hw))
  have hle : Fintype.card (Bool × ↥P) ≤ Fintype.card ↥P :=
    Fintype.card_le_of_injective stepFn hinj_step
  rw [Fintype.card_prod, Fintype.card_bool] at hle
  omega

/-- Impossibility with finite constructors: `bitResetFiniteStateTask` is not a possible task in
`finiteReversibleChoice` (any finite catalyst stock is exhausted by pigeonhole). -/
theorem not_isPossibleTask_finiteReversible_bitReset :
    ¬ IsPossibleTask finiteReversibleChoice boolFiniteSubstrate boolFiniteSubstrate
        bitResetFiniteStateTask :=
  not_isPossibleTask_finiteReversible_const ((stateValEquiv boolFiniteSubstrate).symm false)
    mem_bitResetFiniteStateTask_rel

/-- `bitResetTask` does not belong to `finiteReversibleSubSMC`. -/
theorem not_homProp_finiteReversibleSubSMC_bitReset :
    ¬ finiteReversibleSubSMC.homProp
        (ObjectProperty.homMk bitResetTask : boolFiniteSubObj ⟶ boolFiniteSubObj) := by
  rw [possibleTasksRelSubSMC_homProp_iff]
  obtain ⟨φ, hhom, hinv⟩ := relIso_to_equiv
    (concreteObjRelIso injTypeProp finiteObjProp boolFiniteSubObj)
  refine not_isPossibleTask_finiteReversible_const (φ false) fun ρ ρ' => ?_
  rw [hhom, hinv]
  constructor
  · rintro ⟨b₁, _, b₂, hb₂, hb₃⟩
    have hb₂_eq : b₂ = false := (mem_bitResetTask_rel b₁ b₂).mp hb₂
    subst hb₂_eq
    have hφ : φ false = ρ' := (mem_graphFunctor_map_rel _ false ρ').mp hb₃
    exact hφ.symm
  · rintro rfl
    exact ⟨φ.symm ρ, (mem_graphFunctor_map_rel _ ρ (φ.symm ρ)).mpr rfl, false,
      (mem_bitResetTask_rel (φ.symm ρ) false).mpr rfl,
      (mem_graphFunctor_map_rel _ false (φ false)).mpr rfl⟩

/-- Infinite constructor carrier consisting of a supply stream `ℕ → Bool` and a waste stream
`ℕ → Bool`. -/
abbrev Tape : Type 0 := (ℕ → Bool) × (ℕ → Bool)

private def streamPush (b : Bool) (s : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | n + 1 => s n

private def streamTail (s : ℕ → Bool) : ℕ → Bool := fun n => s (n + 1)

/-- Reversible shift bijection `Bool × Tape ≃ Bool × Tape` popping the head of the supply stream to
the output bit while pushing the input bit onto the head of the waste stream. -/
def tapeStepEquiv : Bool × Tape ≃ Bool × Tape where
  toFun p := (p.2.1 0, (streamTail p.2.1, streamPush p.1 p.2.2))
  invFun q := (q.2.2 0, (streamPush q.1 q.2.1, streamTail q.2.2))
  left_inv := by
    rintro ⟨b, supply, waste⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext k
    cases k <;> rfl
  right_inv := by
    rintro ⟨b', supply', waste'⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext k
    cases k <;> rfl

/-- `tapeStepEquiv` defines a reversible bijection in `isoTypeProp` (and hence in `injTypeProp`). -/
theorem isoTypeProp_tapeStep : isoTypeProp (TypeCat.ofHom tapeStepEquiv) :=
  (isoTypeProp_iff_bijective _).mpr tapeStepEquiv.bijective

/-- Even on an infinite constructor `W`, no bijection `e : Bool × W ≃ Bool × W` can reset every
input `(b, w)` to `false` across the unrestricted attribute `Set.univ`; a proper constructor
attribute `P ⊂ W` is strictly necessary under bijective dynamics. -/
theorem not_realizes_bitReset_univ_of_bijective {W : Type 0} [Nonempty W]
    (e : Bool × W ≃ Bool × W) : ¬ ∀ (b : Bool) (w : W), (e (b, w)).1 = false := by
  intro hall
  obtain ⟨w₀⟩ := ‹Nonempty W›
  let p := e.symm (true, w₀)
  have hp : (e p).1 = true := by simp [p]
  exact Bool.false_ne_true ((hall p.1 p.2).symm.trans hp)

/-- Constructor attribute on `Tape` requiring every entry of the supply stream to equal `b₀`. -/
def tapeReadySet (b₀ : Bool) : Set Tape :=
  {t : Tape | ∀ n : ℕ, t.1 n = b₀}

/-- Unfolding lemma for `tapeReadySet`. -/
@[simp] theorem mem_tapeReadySet_iff (b₀ : Bool) (t : Tape) :
    t ∈ tapeReadySet b₀ ↔ ∀ n : ℕ, t.1 n = b₀ := Iff.rfl

/-- Constructor attribute on `Tape` with an inexhaustible supply of `false` states. -/
abbrev tapeReadyAttr : Set Tape := tapeReadySet false

private theorem isPossibleTask_unboundedReversible_const
    (ρ₀ : unboundedReversibleChoice.StateType boolUnboundedSubstrate)
    {A : unboundedReversibleChoice.stateObj boolUnboundedSubstrate ⟶
      unboundedReversibleChoice.stateObj boolUnboundedSubstrate}
    (hA : ∀ (ρ ρ' : unboundedReversibleChoice.StateType boolUnboundedSubstrate),
      (ρ, ρ') ∈ A.rel ↔ ρ' = ρ₀) :
    IsPossibleTask unboundedReversibleChoice boolUnboundedSubstrate boolUnboundedSubstrate A := by
  rw [isPossibleTask_iff_statewise]
  let tapeSubObj : unboundedReversibleSubSMC.objProp.FullSubcategory :=
    ⟨ofType Tape, unboundedReversibleSubSMC_objProp (ofType Tape)⟩
  let W : unboundedReversibleChoice.Substrate :=
    toConcreteSubstrate injTypeProp allTypeObjProp tapeSubObj
  let b₀ : Bool := stateValEquiv boolUnboundedSubstrate ρ₀
  let P : Set (unboundedReversibleChoice.StateType W) :=
    {γ | stateValEquiv W γ ∈ tapeReadySet b₀}
  let f : (boolUnboundedSubstrate ⊗ W).obj ⟶ (boolUnboundedSubstrate ⊗ W).obj :=
    ⟨TypeCat.ofHom tapeStepEquiv, isoTypeProp_le_injTypeProp _ isoTypeProp_tapeStep⟩
  have hf := concrete_isTaskInducing (SigmaObj := allTypeObjProp)
    (H := boolUnboundedSubstrate ⊗ W) (K := boolUnboundedSubstrate ⊗ W) f
  refine ⟨W, P, f, hf, ?_, ?_⟩
  · intro ρ ρ'
    rw [hA ρ ρ']
    constructor
    · rintro rfl
      let t₀ : Tape := (fun _ => b₀, fun _ => false)
      let γ₀ : unboundedReversibleChoice.StateType W := (stateValEquiv W).symm t₀
      have hγ₀ : γ₀ ∈ P := by
        change ∀ n : ℕ, (stateValEquiv W γ₀).1 n = b₀
        intro n
        have hval : stateValEquiv W γ₀ = t₀ := (stateValEquiv W).apply_symm_apply t₀
        rw [hval]
      let b : Bool := stateValEquiv boolUnboundedSubstrate ρ
      let γ' : unboundedReversibleChoice.StateType W :=
        (stateValEquiv W).symm (streamTail t₀.1, streamPush b t₀.2)
      refine ⟨γ₀, hγ₀, γ', ?_⟩
      rw [concrete_tensorState_comp_eq_iff]
      have hγ₀_val : stateValEquiv W γ₀ = t₀ := (stateValEquiv W).apply_symm_apply t₀
      have hγ'_val : stateValEquiv W γ' = (streamTail t₀.1, streamPush b t₀.2) :=
        (stateValEquiv W).apply_symm_apply _
      rw [hγ₀_val, hγ'_val]
      rfl
    · rintro ⟨γ, hγ, γ', heq⟩
      rw [concrete_tensorState_comp_eq_iff] at heq
      have h1 : (tapeStepEquiv (stateValEquiv boolUnboundedSubstrate ρ, stateValEquiv W γ)).1 =
          stateValEquiv boolUnboundedSubstrate ρ' :=
        congrArg Prod.fst heq
      have ht0 : (stateValEquiv W γ).1 0 = b₀ := hγ 0
      have hb' : stateValEquiv boolUnboundedSubstrate ρ' = b₀ := h1.symm.trans ht0
      exact (stateValEquiv boolUnboundedSubstrate).injective hb'
  · intro ρ γ hγ ρ' γ' heq
    rw [concrete_tensorState_comp_eq_iff] at heq
    have h2 : (tapeStepEquiv (stateValEquiv boolUnboundedSubstrate ρ, stateValEquiv W γ)).2 =
        stateValEquiv W γ' :=
      congrArg Prod.snd heq
    change ∀ n : ℕ, (stateValEquiv W γ').1 n = b₀
    intro n
    rw [← h2]
    exact hγ (n + 1)

/-- Possibility with an infinite reusable reversible constructor: `bitResetUnboundedStateTask` is
possible in `unboundedReversibleChoice`, realized by `tapeStepEquiv` and `tapeReadyAttr`. -/
theorem isPossibleTask_unboundedReversible_bitReset :
    IsPossibleTask unboundedReversibleChoice boolUnboundedSubstrate boolUnboundedSubstrate
      bitResetUnboundedStateTask :=
  isPossibleTask_unboundedReversible_const ((stateValEquiv boolUnboundedSubstrate).symm false)
    mem_bitResetUnboundedStateTask_rel

/-- `bitResetTask` belongs to `unboundedReversibleSubSMC`. -/
theorem homProp_unboundedReversibleSubSMC_bitReset :
    unboundedReversibleSubSMC.homProp
      (ObjectProperty.homMk bitResetTask : boolUnboundedSubObj ⟶ boolUnboundedSubObj) := by
  rw [possibleTasksRelSubSMC_homProp_iff]
  obtain ⟨φ, hhom, hinv⟩ := relIso_to_equiv
    (concreteObjRelIso injTypeProp allTypeObjProp boolUnboundedSubObj)
  refine isPossibleTask_unboundedReversible_const (φ false) fun ρ ρ' => ?_
  rw [hhom, hinv]
  constructor
  · rintro ⟨b₁, _, b₂, hb₂, hb₃⟩
    have hb₂_eq : b₂ = false := (mem_bitResetTask_rel b₁ b₂).mp hb₂
    subst hb₂_eq
    have hφ : φ false = ρ' := (mem_graphFunctor_map_rel _ false ρ').mp hb₃
    exact hφ.symm
  · rintro rfl
    exact ⟨φ.symm ρ, (mem_graphFunctor_map_rel _ ρ (φ.symm ρ)).mpr rfl, false,
      (mem_bitResetTask_rel (φ.symm ρ) false).mpr rfl,
      (mem_graphFunctor_map_rel _ false (φ false)).mpr rfl⟩

/-! ### Strict Four-Level Hierarchy of Task Sub-SMCs on `Bool` -/

/-- Every isomorphism in `RelCat.{0}` between state spaces of substrates in
`concreteChoiceOfSubstrates injTypeProp SigmaObj` is a possible task (with trivial constructor). -/
theorem isPossibleTask_of_isIso {SigmaObj : ObjectProperty (Type 0)} [SigmaObj.IsMonoidal]
    {H K : (concreteChoiceOfSubstrates injTypeProp SigmaObj).Substrate}
    (A : (concreteChoiceOfSubstrates injTypeProp SigmaObj).stateObj H ⟶
      (concreteChoiceOfSubstrates injTypeProp SigmaObj).stateObj K) [IsIso A] :
    IsPossibleTask (concreteChoiceOfSubstrates injTypeProp SigmaObj) H K A := by
  obtain ⟨isoT, hiso⟩ := (RelCat.rel_iso_iff A).mp inferInstance
  let φ : (concreteChoiceOfSubstrates injTypeProp SigmaObj).StateType H ≃
      (concreteChoiceOfSubstrates injTypeProp SigmaObj).StateType K := isoT.toEquiv
  let eRaw : H.obj.obj ≃ K.obj.obj :=
    (stateValEquiv H).symm.trans (φ.trans (stateValEquiv K))
  let g : H.obj ⟶ K.obj :=
    ⟨TypeCat.ofHom eRaw, isoTypeProp_le_injTypeProp _
      ((isoTypeProp_iff_bijective _).mpr eRaw.bijective)⟩
  have hg := concrete_isTaskInducing (SigmaObj := SigmaObj) g
  suffices hEq : A = inducedTask (concreteChoiceOfSubstrates injTypeProp SigmaObj) H K g hg by
    rw [hEq]
    exact IsPossibleTask.of_isTaskInducing g hg
  apply ofType_hom_ext
  intro ρ ρ'
  rw [← hiso, mem_inducedTask_rel]
  refine (mem_graphFunctor_map_rel isoT.hom ρ ρ').trans ?_
  change φ ρ = ρ' ↔ ρ.1 ≫ g = ρ'.1
  constructor
  · rintro rfl
    apply wideProcessState_ext
    change eRaw (stateValEquiv H ρ) = stateValEquiv K (φ ρ)
    simp only [eRaw, Equiv.trans_apply, Equiv.symm_apply_apply]
  · intro hcomp
    have hval := congrArg
      (fun m : ProcessState (WideSubcategory injTypeProp) K.obj => m.hom PUnit.unit) hcomp
    change eRaw (stateValEquiv H ρ) = stateValEquiv K ρ' at hval
    simp only [eRaw, Equiv.trans_apply, Equiv.symm_apply_apply] at hval
    exact (stateValEquiv K).injective hval

/-- Every `IsIso` morphism in `RelCat.{0}` between finite objects belongs to
`finiteReversibleSubSMC`. -/
theorem homProp_finiteReversibleSubSMC_of_isIso
    {X Y : finiteReversibleSubSMC.objProp.FullSubcategory} (f : X ⟶ Y) (hIso : IsIso f.hom) :
    finiteReversibleSubSMC.homProp f := by
  let _ : IsIso f.hom := hIso
  rw [possibleTasksRelSubSMC_homProp_iff]
  exact isPossibleTask_of_isIso _

/-- Every `IsIso` morphism in `RelCat.{0}` belongs to `unboundedReversibleSubSMC`. -/
theorem homProp_unboundedReversibleSubSMC_of_isIso
    {X Y : unboundedReversibleSubSMC.objProp.FullSubcategory} (f : X ⟶ Y) (hIso : IsIso f.hom) :
    unboundedReversibleSubSMC.homProp f := by
  let _ : IsIso f.hom := hIso
  rw [possibleTasksRelSubSMC_homProp_iff]
  exact isPossibleTask_of_isIso _

/-- Monotonicity in the substrate supply: every task between finite substrates that is possible
with a finite constructor is also possible in `unboundedReversibleSubSMC`. -/
theorem homProp_unboundedReversible_of_finiteReversible
    {X Y : RelCat.{0}} (hX : Finite (asType X)) (hY : Finite (asType Y)) (A : X ⟶ Y)
    (hf : finiteReversibleSubSMC.homProp
      (ObjectProperty.homMk A :
        (⟨X, (finiteReversibleSubSMC_objProp_iff X).mpr hX⟩ :
          finiteReversibleSubSMC.objProp.FullSubcategory) ⟶
        ⟨Y, (finiteReversibleSubSMC_objProp_iff Y).mpr hY⟩)) :
    unboundedReversibleSubSMC.homProp
      (ObjectProperty.homMk A :
        (⟨X, unboundedReversibleSubSMC_objProp X⟩ :
          unboundedReversibleSubSMC.objProp.FullSubcategory) ⟶
        ⟨Y, unboundedReversibleSubSMC_objProp Y⟩) := by
  let X_fin : finiteReversibleSubSMC.objProp.FullSubcategory :=
    ⟨X, (finiteReversibleSubSMC_objProp_iff X).mpr hX⟩
  let Y_fin : finiteReversibleSubSMC.objProp.FullSubcategory :=
    ⟨Y, (finiteReversibleSubSMC_objProp_iff Y).mpr hY⟩
  let X_unb : unboundedReversibleSubSMC.objProp.FullSubcategory :=
    ⟨X, unboundedReversibleSubSMC_objProp X⟩
  let Y_unb : unboundedReversibleSubSMC.objProp.FullSubcategory :=
    ⟨Y, unboundedReversibleSubSMC_objProp Y⟩
  rw [possibleTasksRelSubSMC_homProp_iff] at hf ⊢
  let HX_unb := toConcreteSubstrate injTypeProp allTypeObjProp X_unb
  let HY_unb := toConcreteSubstrate injTypeProp allTypeObjProp Y_unb
  have hmid : IsPossibleTask unboundedReversibleChoice HX_unb HY_unb
      ((concreteObjRelIso injTypeProp finiteObjProp X_fin).inv ≫ A ≫
        (concreteObjRelIso injTypeProp finiteObjProp Y_fin).hom) := by
    rw [isPossibleTask_iff_statewise] at hf ⊢
    rcases hf with ⟨W_fin, P, g, _, hreal, hpres⟩
    let W_unb : unboundedReversibleChoice.Substrate := ⟨W_fin.obj, ⟨trivial, W_fin.property.2⟩⟩
    exact ⟨W_unb, P, g, concrete_isTaskInducing (SigmaObj := allTypeObjProp)
      (H := HX_unb ⊗ W_unb) (K := HY_unb ⊗ W_unb) g, hreal, hpres⟩
  let isoL : unboundedReversibleChoice.stateObj HX_unb ≅
      unboundedReversibleChoice.stateObj HX_unb :=
    (concreteObjRelIso injTypeProp allTypeObjProp X_unb).symm ≪≫
      concreteObjRelIso injTypeProp finiteObjProp X_fin
  let isoR : unboundedReversibleChoice.stateObj HY_unb ≅
      unboundedReversibleChoice.stateObj HY_unb :=
    (concreteObjRelIso injTypeProp finiteObjProp Y_fin).symm ≪≫
      concreteObjRelIso injTypeProp allTypeObjProp Y_unb
  have hL : IsPossibleTask unboundedReversibleChoice HX_unb HX_unb isoL.hom :=
    isPossibleTask_of_isIso (SigmaObj := allTypeObjProp) (H := HX_unb) (K := HX_unb) isoL.hom
  have hR : IsPossibleTask unboundedReversibleChoice HY_unb HY_unb isoR.hom :=
    isPossibleTask_of_isIso (SigmaObj := allTypeObjProp) (H := HY_unb) (K := HY_unb) isoR.hom
  have hcomp := (hL.comp hmid).comp hR
  have heq :
      (isoL.hom ≫
        ((concreteObjRelIso injTypeProp finiteObjProp X_fin).inv ≫ A ≫
          (concreteObjRelIso injTypeProp finiteObjProp Y_fin).hom)) ≫ isoR.hom =
      (concreteObjRelIso injTypeProp allTypeObjProp X_unb).inv ≫ A ≫
        (concreteObjRelIso injTypeProp allTypeObjProp Y_unb).hom := by
    change (((concreteObjRelIso injTypeProp allTypeObjProp X_unb).inv ≫
        (concreteObjRelIso injTypeProp finiteObjProp X_fin).hom) ≫
      ((concreteObjRelIso injTypeProp finiteObjProp X_fin).inv ≫ A ≫
        (concreteObjRelIso injTypeProp finiteObjProp Y_fin).hom)) ≫
      ((concreteObjRelIso injTypeProp finiteObjProp Y_fin).inv ≫
        (concreteObjRelIso injTypeProp allTypeObjProp Y_unb).hom) = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact heq ▸ hcomp

/-- The total non-deterministic relation `Bool ⟶ Bool` relating every input bit to every output
bit. -/
def chaoticBoolTask : ofType Bool ⟶ ofType Bool := mkRel Set.univ

/-- Membership characterization of `chaoticBoolTask`. -/
@[simp] theorem mem_chaoticBoolTask_rel (x y : Bool) :
    (x, y) ∈ chaoticBoolTask.rel := by
  dsimp [chaoticBoolTask]
  rw [mkRel_rel]
  trivial

/-- `chaoticBoolTask` is not an isomorphism in `RelCat.{0}` (not deterministic). -/
theorem not_isIso_chaoticBoolTask : ¬ IsIso chaoticBoolTask := by
  intro hIso
  have hdet := (isDeterministicRel_def chaoticBoolTask).mp
    ((isTotalDeterministic_def chaoticBoolTask).mp
      (IsTotalDeterministic.of_isIso chaoticBoolTask)).2
  exact Bool.false_ne_true
    (hdet false false true (mem_chaoticBoolTask_rel false false)
      (mem_chaoticBoolTask_rel false true))

/-- `chaoticBoolTask` belongs to `finiteReversibleSubSMC`, witnessed by the two-state finite
constructor `Bool`, unrestricted attribute `Set.univ`, and the reversible swap bijection. -/
theorem homProp_finiteReversibleSubSMC_chaoticBool :
    finiteReversibleSubSMC.homProp
      (ObjectProperty.homMk chaoticBoolTask : boolFiniteSubObj ⟶ boolFiniteSubObj) := by
  rw [possibleTasksRelSubSMC_homProp_iff, isPossibleTask_iff_statewise]
  let W : finiteReversibleChoice.Substrate := boolFiniteSubstrate
  let f : (boolFiniteSubstrate ⊗ W).obj ⟶ (boolFiniteSubstrate ⊗ W).obj :=
    ⟨TypeCat.ofHom Prod.swap,
      isoTypeProp_le_injTypeProp _
        ((isoTypeProp_iff_bijective _).mpr (Equiv.prodComm _ _).bijective)⟩
  refine ⟨W, Set.univ, f,
    concrete_isTaskInducing (SigmaObj := finiteObjProp)
      (H := boolFiniteSubstrate ⊗ W) (K := boolFiniteSubstrate ⊗ W) f,
    ?_, fun _ _ _ _ _ _ => trivial⟩
  obtain ⟨φ, hhom, hinv⟩ := relIso_to_equiv
    (concreteObjRelIso injTypeProp finiteObjProp boolFiniteSubObj)
  intro ρ ρ'
  constructor
  · intro _
    refine ⟨ρ', trivial, ρ, ?_⟩
    rw [concrete_tensorState_comp_eq_iff]
    rfl
  · intro _
    rw [hhom, hinv]
    exact ⟨φ.symm ρ, (mem_graphFunctor_map_rel _ ρ (φ.symm ρ)).mpr rfl,
      φ.symm ρ', mem_chaoticBoolTask_rel _ _,
      (mem_graphFunctor_map_rel _ (φ.symm ρ') ρ').mpr (φ.apply_symm_apply ρ')⟩

/-- Partial non-empty task `{(false, false)}` on `Bool`, defined at `false` and undefined at
`true`. -/
def partialFalseTask : ofType Bool ⟶ ofType Bool := mkRel {(false, false)}

/-- Input-output membership characterization of `partialFalseTask`. -/
@[simp] theorem mem_partialFalseTask_rel (x y : Bool) :
    (x, y) ∈ partialFalseTask.rel ↔ x = false ∧ y = false := by
  dsimp [partialFalseTask]
  rw [mkRel_rel]
  exact Set.mem_singleton_iff.trans Prod.ext_iff

/-- The partial non-empty task `{(false, false)}` expressed on `unboundedReversibleChoice` point
states. -/
def partialFalseUnboundedStateTask :
    unboundedReversibleChoice.stateObj boolUnboundedSubstrate ⟶
      unboundedReversibleChoice.stateObj boolUnboundedSubstrate :=
  mkRel {p | p.1 = (stateValEquiv boolUnboundedSubstrate).symm false ∧
    p.2 = (stateValEquiv boolUnboundedSubstrate).symm false}

/-- Membership characterization of `partialFalseUnboundedStateTask`. -/
@[simp] theorem mem_partialFalseUnboundedStateTask_rel
    (ρ ρ' : unboundedReversibleChoice.StateType boolUnboundedSubstrate) :
    (ρ, ρ') ∈ partialFalseUnboundedStateTask.rel ↔
      ρ = (stateValEquiv boolUnboundedSubstrate).symm false ∧
      ρ' = (stateValEquiv boolUnboundedSubstrate).symm false := by
  dsimp [partialFalseUnboundedStateTask]
  rw [mkRel_rel]
  rfl

private theorem not_isPossibleTask_partial_of_defined_and_undefined
    {P : MorphismProperty (Type 0)} [P.IsStableUnderBraiding]
    {SigmaObj : ObjectProperty (Type 0)} [SigmaObj.IsMonoidal]
    {H K : (concreteChoiceOfSubstrates P SigmaObj).Substrate}
    {A : (concreteChoiceOfSubstrates P SigmaObj).stateObj H ⟶
      (concreteChoiceOfSubstrates P SigmaObj).stateObj K}
    {ρ_def ρ_undef : (concreteChoiceOfSubstrates P SigmaObj).StateType H}
    {ρ'_def : (concreteChoiceOfSubstrates P SigmaObj).StateType K}
    (hdef : (ρ_def, ρ'_def) ∈ A.rel)
    (hundef : ∀ (ρ' : (concreteChoiceOfSubstrates P SigmaObj).StateType K),
      (ρ_undef, ρ') ∉ A.rel) :
    ¬ IsPossibleTask (concreteChoiceOfSubstrates P SigmaObj) H K A := by
  rw [isPossibleTask_iff_statewise]
  rintro ⟨W, CAttr, f, _, hreal, _⟩
  obtain ⟨γ₀, hγ₀, _, _⟩ := (hreal ρ_def ρ'_def).mp hdef
  let out := f.hom (stateValEquiv H ρ_undef, stateValEquiv W γ₀)
  let ρ'_out := (stateValEquiv K).symm out.1
  let γ'_out := (stateValEquiv W).symm out.2
  have heq : tensorState ρ_undef.1 γ₀.1 ≫ f = tensorState ρ'_out.1 γ'_out.1 := by
    rw [concrete_tensorState_comp_eq_iff]
    have h1 : stateValEquiv K ρ'_out = out.1 := (stateValEquiv K).apply_symm_apply out.1
    have h2 : stateValEquiv W γ'_out = out.2 := (stateValEquiv W).apply_symm_apply out.2
    rw [h1, h2]
    rfl
  exact hundef ρ'_out ((hreal ρ_undef ρ'_out).mpr ⟨γ₀, hγ₀, γ'_out, heq⟩)

/-- Even with arbitrary infinite constructors, `partialFalseUnboundedStateTask` is impossible in
`unboundedReversibleChoice`, because realizing `false ↦ false` forces the constructor attribute `P`
to be nonempty, which then produces at least one output on input `true`. -/
theorem not_isPossibleTask_unboundedReversible_partialFalse :
    ¬ IsPossibleTask unboundedReversibleChoice boolUnboundedSubstrate boolUnboundedSubstrate
        partialFalseUnboundedStateTask :=
  not_isPossibleTask_partial_of_defined_and_undefined
    (ρ_def := (stateValEquiv boolUnboundedSubstrate).symm false)
    (ρ_undef := (stateValEquiv boolUnboundedSubstrate).symm true)
    (ρ'_def := (stateValEquiv boolUnboundedSubstrate).symm false)
    ((mem_partialFalseUnboundedStateTask_rel _ _).mpr ⟨rfl, rfl⟩)
    (fun ρ' h => Bool.false_ne_true.symm ((stateValEquiv boolUnboundedSubstrate).symm.injective
      ((mem_partialFalseUnboundedStateTask_rel _ ρ').mp h).1))

/-- For any braiding-stable concrete process property `P` with point states and any monoidal
substrate property `SigmaObj` containing `Bool`, `partialFalseTask` is impossible in
`possibleTasksRelSubSMC P SigmaObj`. -/
theorem not_homProp_possibleTasksRelSubSMC_partialFalse
    (P : MorphismProperty (Type 0)) [P.IsStableUnderBraiding] [HasPointStates P]
    (SigmaObj : ObjectProperty (Type 0)) [SigmaObj.IsMonoidal] (hBool : SigmaObj Bool) :
    let HB : (possibleTasksRelSubSMC P SigmaObj).objProp.FullSubcategory :=
      ⟨ofType Bool, (concreteRelObjProp_iff_of_hasPointStates P SigmaObj (ofType Bool)).mpr hBool⟩
    ¬ (possibleTasksRelSubSMC P SigmaObj).homProp
        (ObjectProperty.homMk partialFalseTask : HB ⟶ HB) := by
  intro HB
  rw [possibleTasksRelSubSMC_homProp_iff]
  obtain ⟨φ, hhom, hinv⟩ := relIso_to_equiv (concreteObjRelIso P SigmaObj HB)
  refine not_isPossibleTask_partial_of_defined_and_undefined
    (ρ_def := φ false) (ρ_undef := φ true) (ρ'_def := φ false) ?_ ?_
  · rw [hhom, hinv]
    exact ⟨false, (mem_graphFunctor_map_rel _ (φ false) false).mpr (φ.symm_apply_apply false),
      false, (mem_partialFalseTask_rel false false).mpr ⟨rfl, rfl⟩,
      (mem_graphFunctor_map_rel _ false (φ false)).mpr rfl⟩
  · intro ρ' hmem
    rw [hhom, hinv] at hmem
    obtain ⟨b₁, hb₁, b₂, hb₂, _⟩ := hmem
    have htf : φ.symm (φ true) = b₁ := (mem_graphFunctor_map_rel _ (φ true) b₁).mp hb₁
    have htb : true = b₁ := (φ.symm_apply_apply true).symm.trans htf
    subst htb
    exact Bool.false_ne_true.symm ((mem_partialFalseTask_rel true b₂).mp hb₂).1

/-- `partialFalseTask` does not belong to `unboundedReversibleSubSMC`. -/
theorem not_homProp_unboundedReversibleSubSMC_partialFalse :
    ¬ unboundedReversibleSubSMC.homProp
        (ObjectProperty.homMk partialFalseTask : boolUnboundedSubObj ⟶ boolUnboundedSubObj) :=
  not_homProp_possibleTasksRelSubSMC_partialFalse injTypeProp allTypeObjProp trivial

/-- `ofType Bool` bundled as an object of `conceivableTasksSubSMC`. -/
abbrev boolConceivableSubObj : conceivableTasksSubSMC.{0}.objProp.FullSubcategory :=
  ⟨ofType Bool, by rw [conceivableTasksSubSMC_objProp]; trivial⟩

/-- Complete strict four-level chain of task classes on `ofType Bool ⟶ ofType Bool`:
`bijSubSMC < finiteReversibleSubSMC < unboundedReversibleSubSMC < conceivableTasksSubSMC`. -/
theorem strict_hierarchy_bool_tasks :
    (∀ A : ofType Bool ⟶ ofType Bool, IsIso A →
      finiteReversibleSubSMC.homProp
        (ObjectProperty.homMk A : boolFiniteSubObj ⟶ boolFiniteSubObj)) ∧
    (finiteReversibleSubSMC.homProp
        (ObjectProperty.homMk chaoticBoolTask : boolFiniteSubObj ⟶ boolFiniteSubObj) ∧
      ¬ IsIso chaoticBoolTask) ∧
    (∀ A : ofType Bool ⟶ ofType Bool,
      finiteReversibleSubSMC.homProp
        (ObjectProperty.homMk A : boolFiniteSubObj ⟶ boolFiniteSubObj) →
      unboundedReversibleSubSMC.homProp
        (ObjectProperty.homMk A : boolUnboundedSubObj ⟶ boolUnboundedSubObj)) ∧
    (unboundedReversibleSubSMC.homProp
        (ObjectProperty.homMk bitResetTask : boolUnboundedSubObj ⟶ boolUnboundedSubObj) ∧
      ¬ finiteReversibleSubSMC.homProp
        (ObjectProperty.homMk bitResetTask : boolFiniteSubObj ⟶ boolFiniteSubObj)) ∧
    (conceivableTasksSubSMC.homProp
        (ObjectProperty.homMk partialFalseTask : boolConceivableSubObj ⟶ boolConceivableSubObj) ∧
      ¬ unboundedReversibleSubSMC.homProp
        (ObjectProperty.homMk partialFalseTask : boolUnboundedSubObj ⟶ boolUnboundedSubObj)) :=
  ⟨fun A hIso => homProp_finiteReversibleSubSMC_of_isIso
     (X := boolFiniteSubObj) (Y := boolFiniteSubObj) (ObjectProperty.homMk A) hIso,
   ⟨homProp_finiteReversibleSubSMC_chaoticBool, not_isIso_chaoticBoolTask⟩,
   fun A hA => homProp_unboundedReversible_of_finiteReversible
     (inferInstanceAs (Finite Bool)) (inferInstanceAs (Finite Bool)) A hA,
   ⟨homProp_unboundedReversibleSubSMC_bitReset, not_homProp_finiteReversibleSubSMC_bitReset⟩,
   ⟨conceivableTasksSubSMC_homProp _, not_homProp_unboundedReversibleSubSMC_partialFalse⟩⟩

/-! ### End-to-End Integration with Coarse-Grained Process Theories -/

/-- Macrostate antichain on `Bool × Bool` observing the value of the first bit. -/
def firstBitAntichain : Set (Set (Bool × Bool)) :=
  {{p | p.1 = false}, {p | p.1 = true}}

/-- Unfolding lemma for `firstBitAntichain`. -/
theorem firstBitAntichain_def :
    firstBitAntichain = {{p | p.1 = false}, {p | p.1 = true}} := by rfl

/-- `firstBitAntichain` is an inclusion antichain of nonempty attributes on `Bool × Bool`. -/
theorem isNonemptyAttrAntichain_firstBitAntichain :
    IsNonemptyAttrAntichain firstBitAntichain := by
  rw [isNonemptyAttrAntichain_def, isAttrAntichain_def]
  refine ⟨?_, ?_⟩
  · rintro S (rfl | rfl) T (rfl | rfl) hST
    · rfl
    · exact False.elim (Bool.false_ne_true (@hST (false, false) rfl))
    · exact False.elim (Bool.false_ne_true.symm (@hST (true, false) rfl))
    · rfl
  · rintro S (rfl | rfl)
    · exact ⟨(false, false), rfl⟩
    · exact ⟨(true, false), rfl⟩

/-- The two macrostates in `firstBitAntichain` are pairwise disjoint. -/
theorem pairwise_disjoint_firstBitAntichain :
    firstBitAntichain.Pairwise Disjoint := by
  rintro S (rfl | rfl) T (rfl | rfl) hne
  · exact False.elim (hne rfl)
  · rw [Set.disjoint_left]
    exact fun _ hp₁ hp₂ => Bool.false_ne_true (hp₁.symm.trans hp₂)
  · rw [Set.disjoint_left]
    exact fun _ hp₁ hp₂ => Bool.false_ne_true (hp₂.symm.trans hp₁)
  · exact False.elim (hne rfl)

/-- Macrostate antichain on `Bool × Bool` observing joint parity (`p.1 = p.2` vs `p.1 ≠ p.2`). -/
def parityAntichain : Set (Set (Bool × Bool)) :=
  {{p | p.1 = p.2}, {p | p.1 ≠ p.2}}

/-- Unfolding lemma for `parityAntichain`. -/
theorem parityAntichain_def :
    parityAntichain = {{p | p.1 = p.2}, {p | p.1 ≠ p.2}} := by rfl

/-- `parityAntichain` is an inclusion antichain of nonempty attributes on `Bool × Bool`. -/
theorem isNonemptyAttrAntichain_parityAntichain :
    IsNonemptyAttrAntichain parityAntichain := by
  rw [isNonemptyAttrAntichain_def, isAttrAntichain_def]
  refine ⟨?_, ?_⟩
  · rintro S (rfl | rfl) T (rfl | rfl) hST
    · rfl
    · exact False.elim ((@hST (false, false) rfl) rfl)
    · exact False.elim (Bool.false_ne_true (@hST (false, true) Bool.false_ne_true))
    · rfl
  · rintro S (rfl | rfl)
    · exact ⟨(false, false), rfl⟩
    · exact ⟨(false, true), Bool.false_ne_true⟩

/-- The two macrostates in `parityAntichain` are pairwise disjoint. -/
theorem pairwise_disjoint_parityAntichain :
    parityAntichain.Pairwise Disjoint := by
  rintro S (rfl | rfl) T (rfl | rfl) hne
  · exact False.elim (hne rfl)
  · rw [Set.disjoint_left]
    exact fun _ hp₁ hp₂ => hp₂ hp₁
  · rw [Set.disjoint_left]
    exact fun _ hp₁ hp₂ => hp₁ hp₂
  · exact False.elim (hne rfl)

/-- The `firstBitAntichain` macrostate `{p | p.1 = false}` as an element of `↥firstBitAntichain`. -/
abbrev firstBitFalseMacro : ↥firstBitAntichain :=
  ⟨{p | p.1 = false}, by rw [firstBitAntichain_def]; exact Or.inl rfl⟩

/-- The `firstBitAntichain` macrostate `{p | p.1 = true}` as an element of `↥firstBitAntichain`. -/
abbrev firstBitTrueMacro : ↥firstBitAntichain :=
  ⟨{p | p.1 = true}, by rw [firstBitAntichain_def]; exact Or.inr rfl⟩

/-- `firstBitFalseMacro` and `firstBitTrueMacro` are distinct macrostates. -/
theorem firstBitFalseMacro_ne_trueMacro : firstBitFalseMacro ≠ firstBitTrueMacro := by
  intro h
  have hmem : ((false, false) : Bool × Bool) ∈ firstBitTrueMacro.1 :=
    congrArg Subtype.val h ▸ (rfl : ((false, false) : Bool × Bool).1 = false)
  exact Bool.false_ne_true hmem

/-- Exhaustive two-element case split for `↥firstBitAntichain`. -/
theorem eq_falseMacro_or_trueMacro (S : ↥firstBitAntichain) :
    S = firstBitFalseMacro ∨ S = firstBitTrueMacro := by
  rcases S with ⟨S, rfl | rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `CoarseObj` over `finiteReversibleSubSMC` on `Bool × Bool` with `firstBitAntichain`. -/
abbrev firstBitFiniteCoarseObj : CoarseGrainedCat finiteReversibleSubSMC :=
  { carrier := boolFiniteSubObj ⊗ boolFiniteSubObj
    attrs := firstBitAntichain
    antichain := isNonemptyAttrAntichain_firstBitAntichain }

/-- `CoarseObj` over `finiteReversibleSubSMC` on `Bool × Bool` with `parityAntichain`. -/
abbrev parityFiniteCoarseObj : CoarseGrainedCat finiteReversibleSubSMC :=
  { carrier := boolFiniteSubObj ⊗ boolFiniteSubObj
    attrs := parityAntichain
    antichain := isNonemptyAttrAntichain_parityAntichain }

/-- `CoarseObj` over `unboundedReversibleSubSMC` on `Bool × Bool` with `firstBitAntichain`. -/
abbrev firstBitUnboundedCoarseObj : CoarseGrainedCat unboundedReversibleSubSMC :=
  { carrier := boolUnboundedSubObj ⊗ boolUnboundedSubObj
    attrs := firstBitAntichain
    antichain := isNonemptyAttrAntichain_firstBitAntichain }

/-- `CoarseObj` over `unboundedReversibleSubSMC` on `Bool × Bool` with `parityAntichain`. -/
abbrev parityUnboundedCoarseObj : CoarseGrainedCat unboundedReversibleSubSMC :=
  { carrier := boolUnboundedSubObj ⊗ boolUnboundedSubObj
    attrs := parityAntichain
    antichain := isNonemptyAttrAntichain_parityAntichain }

/-- Reversible controlled-NOT (CNOT) bijection `(a, b) ↦ (a, xor a b)` on `Bool × Bool`. -/
def cnotEquiv : Bool × Bool ≃ Bool × Bool where
  toFun p := (p.1, xor p.1 p.2)
  invFun p := (p.1, xor p.1 p.2)
  left_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl

private theorem cnotEquiv_image_firstBit (b₀ : Bool) :
    cnotEquiv '' {p : Bool × Bool | p.1 = b₀} = {p | p.1 = b₀} := by
  ext ⟨a, b⟩
  simp only [Set.mem_image, Prod.exists]
  refine ⟨by rintro ⟨a', b', ha' : a' = b₀, h⟩; exact (congrArg Prod.fst h).symm.trans ha',
    fun ha : a = b₀ => ⟨b₀, xor b₀ b, rfl, Prod.ext ha.symm ?_⟩⟩
  cases b₀ <;> cases b <;> rfl

/-- The CNOT task on `ofType (Bool × Bool)` in `RelCat.{0}`. -/
def cnotTask : ofType (Bool × Bool) ⟶ ofType (Bool × Bool) :=
  RelCat.graphFunctor.map (TypeCat.ofHom cnotEquiv)

/-- Unfolding lemma for `cnotTask`. -/
theorem cnotTask_def :
    cnotTask = RelCat.graphFunctor.map (TypeCat.ofHom cnotEquiv) := by rfl

/-- `cnotTask` is an isomorphism in `RelCat.{0}`. -/
instance instIsIsoCnotTask : IsIso cnotTask := by
  have heq : cnotTask = (equivToRelIso cnotEquiv).hom := (equivToRelIso_hom cnotEquiv).symm
  rw [heq]
  infer_instance

/-- `cnotTask` is distinct from the identity task on `Bool × Bool`. -/
theorem cnotTask_ne_id : cnotTask ≠ 𝟙 (ofType (Bool × Bool)) := by
  intro h
  have hmem : ((true, false), (true, true)) ∈ cnotTask.rel := by
    rw [cnotTask_def, mem_graphFunctor_map_rel]
    rfl
  rw [h] at hmem
  have heq := (mem_id_rel (X := ofType (Bool × Bool)) (true, false) (true, true)).mp hmem
  exact Bool.false_ne_true (congrArg Prod.snd heq)

/-- `cnotTask` belongs to `finiteReversibleSubSMC`. -/
theorem homProp_finiteReversibleSubSMC_cnot :
    finiteReversibleSubSMC.homProp
      (ObjectProperty.homMk cnotTask :
        (boolFiniteSubObj ⊗ boolFiniteSubObj) ⟶ (boolFiniteSubObj ⊗ boolFiniteSubObj)) :=
  homProp_finiteReversibleSubSMC_of_isIso
    (X := boolFiniteSubObj ⊗ boolFiniteSubObj) (Y := boolFiniteSubObj ⊗ boolFiniteSubObj)
    (ObjectProperty.homMk cnotTask) (inferInstanceAs (IsIso cnotTask))

/-- Bundled CNOT morphism in `finiteReversibleSubSMC.Cat`. -/
def cnotFiniteCatHom :
    (⟨boolFiniteSubObj ⊗ boolFiniteSubObj⟩ : finiteReversibleSubSMC.Cat) ⟶
      ⟨boolFiniteSubObj ⊗ boolFiniteSubObj⟩ :=
  ⟨ObjectProperty.homMk cnotTask, homProp_finiteReversibleSubSMC_cnot⟩

/-- Under `singletonEmbedding finiteReversibleSubSMC`, CNOT maps to a non-identity morphism on
singleton microstates. -/
theorem singletonEmbedding_map_cnot_ne_id :
    (singletonEmbedding finiteReversibleSubSMC).map cnotFiniteCatHom ≠
      𝟙 ((singletonEmbedding finiteReversibleSubSMC).obj
        ⟨boolFiniteSubObj ⊗ boolFiniteSubObj⟩) := by
  intro h
  rw [← CategoryTheory.Functor.map_id] at h
  have hcat := (singletonEmbedding finiteReversibleSubSMC).map_injective h
  have hrel : cnotTask = 𝟙 (ofType (Bool × Bool)) :=
    congrArg (finiteReversibleSubSMC.inclusion.map) hcat
  exact cnotTask_ne_id hrel

/-- Single-step coarse-grained morphism induced by CNOT on `firstBitFiniteCoarseObj`. -/
def cnotFirstBitCoarseHom : firstBitFiniteCoarseObj ⟶ firstBitFiniteCoarseObj :=
  CoarseGrainedCat.singleHom (ObjectProperty.homMk cnotTask) homProp_finiteReversibleSubSMC_cnot

/-- Coarse-graining CNOT onto `firstBitAntichain` yields the identity morphism in
`CoarseGrainedCat finiteReversibleSubSMC` (preserving control-bit macrostates identically). -/
theorem cnotFirstBitCoarseHom_eq_id :
    cnotFirstBitCoarseHom = 𝟙 firstBitFiniteCoarseObj := by
  apply CoarseGrainedCat.hom_ext
  change coarseGrainTask cnotTask firstBitAntichain firstBitAntichain =
    𝟙 (ofType ↥firstBitAntichain)
  have himg_mem : ∀ ⦃S : Set (Bool × Bool)⦄, S ∈ firstBitAntichain →
      cnotEquiv '' S ∈ firstBitAntichain := by
    rintro S (rfl | rfl)
    · rw [cnotEquiv_image_firstBit false]; exact Or.inl rfl
    · rw [cnotEquiv_image_firstBit true]; exact Or.inr rfl
  rw [cnotTask_def, coarseGrainTask_graphFunctor_map_of_image_mem cnotEquiv himg_mem
    isNonemptyAttrAntichain_firstBitAntichain.isAttrAntichain]
  apply ofType_hom_ext
  intro S T
  refine (mem_graphFunctor_map_rel _ S T).trans
    (Iff.trans ?_ (mem_id_rel (X := ofType ↥firstBitAntichain) S T).symm)
  have himg : cnotEquiv '' S.1 = S.1 := by
    rcases eq_falseMacro_or_trueMacro S with rfl | rfl
    · exact cnotEquiv_image_firstBit false
    · exact cnotEquiv_image_firstBit true
  exact ⟨fun h => (Subtype.ext himg).symm.trans h, fun h => (Subtype.ext himg).trans h⟩

private theorem equiv_symm_image_image {α β : Type 0} (e : α ≃ β) (s : Set α) :
    e.symm '' (e '' s) = s := by
  ext x
  exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact (e.symm_apply_apply z).symm ▸ hz,
    fun hx => ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩

/-- Composing CNOT with coordinate swap `(a, b) ↦ (xor a b, a)` decodes parity macrostates into
first-bit macrostates as an isomorphism in `CoarseGrainedCat finiteReversibleSubSMC`. -/
noncomputable def parityToFirstBitCoarseIso :
    parityFiniteCoarseObj ≅ firstBitFiniteCoarseObj := by
  let decodeEquiv : Bool × Bool ≃ Bool × Bool := cnotEquiv.trans (Equiv.prodComm Bool Bool)
  let decodeTask : ofType (Bool × Bool) ⟶ ofType (Bool × Bool) :=
    (equivToRelIso decodeEquiv).hom
  let encodeTask : ofType (Bool × Bool) ⟶ ofType (Bool × Bool) :=
    (equivToRelIso decodeEquiv).inv
  have hdec : finiteReversibleSubSMC.homProp
      (ObjectProperty.homMk decodeTask :
        (boolFiniteSubObj ⊗ boolFiniteSubObj) ⟶ (boolFiniteSubObj ⊗ boolFiniteSubObj)) :=
    homProp_finiteReversibleSubSMC_of_isIso
      (X := boolFiniteSubObj ⊗ boolFiniteSubObj) (Y := boolFiniteSubObj ⊗ boolFiniteSubObj)
      (ObjectProperty.homMk decodeTask) (inferInstanceAs (IsIso decodeTask))
  have henc : finiteReversibleSubSMC.homProp
      (ObjectProperty.homMk encodeTask :
        (boolFiniteSubObj ⊗ boolFiniteSubObj) ⟶ (boolFiniteSubObj ⊗ boolFiniteSubObj)) :=
    homProp_finiteReversibleSubSMC_of_isIso
      (X := boolFiniteSubObj ⊗ boolFiniteSubObj) (Y := boolFiniteSubObj ⊗ boolFiniteSubObj)
      (ObjectProperty.homMk encodeTask) (inferInstanceAs (IsIso encodeTask))
  have hdec_img : ∀ ⦃S : Set (Bool × Bool)⦄, S ∈ parityAntichain →
      decodeEquiv '' S ∈ firstBitAntichain := by
    rintro S (rfl | rfl)
    · have himg : decodeEquiv '' {p : Bool × Bool | p.1 = p.2} = {p | p.1 = false} := by
        ext ⟨a, b⟩
        simp only [Set.mem_image, Prod.exists, decodeEquiv, Equiv.trans_apply, cnotEquiv,
          Equiv.prodComm_apply]
        refine ⟨?_, fun ha : a = false => ⟨b, b, rfl, by subst ha; cases b <;> rfl⟩⟩
        rintro ⟨x, y, hxy : x = y, heq⟩
        subst hxy
        have hx : xor x x = a := congrArg Prod.fst heq
        cases x <;> exact hx.symm
      rw [himg]
      exact Or.inl rfl
    · have himg : decodeEquiv '' {p : Bool × Bool | p.1 ≠ p.2} = {p | p.1 = true} := by
        ext ⟨a, b⟩
        simp only [Set.mem_image, Prod.exists, decodeEquiv, Equiv.trans_apply, cnotEquiv,
          Equiv.prodComm_apply]
        refine ⟨?_, fun ha : a = true =>
          ⟨b, !b, by cases b <;> decide, by subst ha; cases b <;> rfl⟩⟩
        rintro ⟨x, y, hxy : x ≠ y, heq⟩
        have hx : xor x y = a := congrArg Prod.fst heq
        cases x <;> cases y
        · exact False.elim (hxy rfl)
        · exact hx.symm
        · exact hx.symm
        · exact False.elim (hxy rfl)
      rw [himg]
      exact Or.inr rfl
  have henc_img : ∀ ⦃T : Set (Bool × Bool)⦄, T ∈ firstBitAntichain →
      decodeEquiv.symm '' T ∈ parityAntichain := by
    rintro T (rfl | rfl)
    · have himg : decodeEquiv.symm '' {p : Bool × Bool | p.1 = false} = {p | p.1 = p.2} := by
        ext ⟨a, b⟩
        simp only [Set.mem_image, Prod.exists, decodeEquiv, Equiv.symm_trans_apply,
          Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, cnotEquiv]
        refine ⟨?_, fun hab : a = b => ⟨false, a, rfl, by subst hab; cases a <;> rfl⟩⟩
        rintro ⟨x, y, hx : x = false, heq⟩
        subst hx
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        cases y <;> rfl
      rw [himg]
      exact Or.inl rfl
    · have himg : decodeEquiv.symm '' {p : Bool × Bool | p.1 = true} = {p | p.1 ≠ p.2} := by
        ext ⟨a, b⟩
        simp only [Set.mem_image, Prod.exists, decodeEquiv, Equiv.symm_trans_apply,
          Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, cnotEquiv]
        refine ⟨?_, fun hab : a ≠ b =>
          ⟨true, a, rfl, by cases a <;> cases b <;> first | exact False.elim (hab rfl) | rfl⟩⟩
        rintro ⟨x, y, hx : x = true, heq⟩
        subst hx
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        cases y <;> decide
      rw [himg]
      exact Or.inr rfl
  refine
    { hom := CoarseGrainedCat.singleHom (ObjectProperty.homMk decodeTask) hdec
      inv := CoarseGrainedCat.singleHom (ObjectProperty.homMk encodeTask) henc
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply CoarseGrainedCat.hom_ext
    change coarseGrainTask decodeTask parityAntichain firstBitAntichain ≫
      coarseGrainTask encodeTask firstBitAntichain parityAntichain = 𝟙 (ofType ↥parityAntichain)
    have hd : decodeTask = RelCat.graphFunctor.map (TypeCat.ofHom decodeEquiv) :=
      equivToRelIso_hom decodeEquiv
    have he : encodeTask = RelCat.graphFunctor.map (TypeCat.ofHom decodeEquiv.symm) :=
      equivToRelIso_inv decodeEquiv
    rw [hd, he,
      coarseGrainTask_graphFunctor_map_of_image_mem decodeEquiv hdec_img
        isNonemptyAttrAntichain_firstBitAntichain.isAttrAntichain,
      coarseGrainTask_graphFunctor_map_of_image_mem decodeEquiv.symm henc_img
        isNonemptyAttrAntichain_parityAntichain.isAttrAntichain,
      ← RelCat.graphFunctor.map_comp]
    suffices hcomp_id :
        (TypeCat.ofHom fun S : ↥parityAntichain => ⟨decodeEquiv '' S.1, hdec_img S.2⟩) ≫
          (TypeCat.ofHom fun T : ↥firstBitAntichain =>
            ⟨decodeEquiv.symm '' T.1, henc_img T.2⟩) = 𝟙 ↥parityAntichain by
      rw [hcomp_id, RelCat.graphFunctor.map_id]
    ext S p
    exact Set.ext_iff.mp (equiv_symm_image_image decodeEquiv S.1) p
  · apply CoarseGrainedCat.hom_ext
    change coarseGrainTask encodeTask firstBitAntichain parityAntichain ≫
      coarseGrainTask decodeTask parityAntichain firstBitAntichain = 𝟙 (ofType ↥firstBitAntichain)
    have hd : decodeTask = RelCat.graphFunctor.map (TypeCat.ofHom decodeEquiv) :=
      equivToRelIso_hom decodeEquiv
    have he : encodeTask = RelCat.graphFunctor.map (TypeCat.ofHom decodeEquiv.symm) :=
      equivToRelIso_inv decodeEquiv
    rw [hd, he,
      coarseGrainTask_graphFunctor_map_of_image_mem decodeEquiv.symm henc_img
        isNonemptyAttrAntichain_parityAntichain.isAttrAntichain,
      coarseGrainTask_graphFunctor_map_of_image_mem decodeEquiv hdec_img
        isNonemptyAttrAntichain_firstBitAntichain.isAttrAntichain,
      ← RelCat.graphFunctor.map_comp]
    suffices hcomp_id :
        (TypeCat.ofHom fun T : ↥firstBitAntichain => ⟨decodeEquiv.symm '' T.1, henc_img T.2⟩) ≫
          (TypeCat.ofHom fun S : ↥parityAntichain => ⟨decodeEquiv '' S.1, hdec_img S.2⟩) =
          𝟙 ↥firstBitAntichain by
      rw [hcomp_id, RelCat.graphFunctor.map_id]
    ext T p
    exact Set.ext_iff.mp (equiv_symm_image_image decodeEquiv.symm T.1) p

/-- Parallel composition `bitResetTask ⊗ₘ 𝟙 (ofType Bool)` resetting the first bit while leaving
the second bit untouched. -/
def bitResetFirstTask : ofType (Bool × Bool) ⟶ ofType (Bool × Bool) :=
  bitResetTask ⊗ₘ 𝟙 (ofType Bool)

/-- Unfolding lemma for `bitResetFirstTask`. -/
theorem bitResetFirstTask_def :
    bitResetFirstTask = bitResetTask ⊗ₘ 𝟙 (ofType Bool) := by rfl

/-- `bitResetFirstTask` belongs to `unboundedReversibleSubSMC` by parallel closure of possible
tasks. -/
theorem homProp_unboundedReversibleSubSMC_bitResetFirst :
    unboundedReversibleSubSMC.homProp
      (ObjectProperty.homMk bitResetFirstTask :
        (boolUnboundedSubObj ⊗ boolUnboundedSubObj) ⟶
          (boolUnboundedSubObj ⊗ boolUnboundedSubObj)) :=
  unboundedReversibleSubSMC.homProp.tensorHom_mem
    (ObjectProperty.homMk bitResetTask : boolUnboundedSubObj ⟶ boolUnboundedSubObj)
    (𝟙 boolUnboundedSubObj)
    homProp_unboundedReversibleSubSMC_bitReset
    (unboundedReversibleSubSMC.homProp.id_mem boolUnboundedSubObj)

/-- Coarse-grained morphism in `CoarseGrainedCat unboundedReversibleSubSMC` induced by
`bitResetTask ⊗ₘ 𝟙 (ofType Bool)` on `firstBitUnboundedCoarseObj`. -/
def bitResetFirstCoarseHom : firstBitUnboundedCoarseObj ⟶ firstBitUnboundedCoarseObj :=
  CoarseGrainedCat.singleHom
    (ObjectProperty.homMk bitResetFirstTask) homProp_unboundedReversibleSubSMC_bitResetFirst

/-- Exact relational action of `bitResetFirstCoarseHom`: both `{p | p.1 = false}` and
`{p | p.1 = true}` map uniquely to `firstBitFalseMacro`. -/
theorem mem_bitResetFirstCoarseHom_rel (S T : ↥firstBitAntichain) :
    (S, T) ∈ ((forgetCoarseToRel unboundedReversibleSubSMC).map bitResetFirstCoarseHom).rel ↔
      T = firstBitFalseMacro := by
  change (S, T) ∈ (coarseGrainTask bitResetFirstTask firstBitAntichain firstBitAntichain).rel ↔
    T = firstBitFalseMacro
  rw [mem_coarseGrainTask_rel]
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab⟩ := isNonemptyAttrAntichain_firstBitAntichain.nonempty S.2
    obtain ⟨⟨a', b'⟩, hT, hrel⟩ := h (a, b) hab
    rw [bitResetFirstTask_def] at hrel
    rcases (mem_tensorHom_rel bitResetTask (𝟙 (ofType Bool)) a b a' b').mp hrel with ⟨ha', _⟩
    have ha'_false : a' = false := (mem_bitResetTask_rel a a').mp ha'
    subst ha'_false
    rcases eq_falseMacro_or_trueMacro T with rfl | rfl
    · rfl
    · exact False.elim (Bool.false_ne_true hT)
  · rintro rfl ⟨a, b⟩ _
    refine ⟨(false, b), rfl, ?_⟩
    rw [bitResetFirstTask_def]
    exact (mem_tensorHom_rel bitResetTask (𝟙 (ofType Bool)) a b false b).mpr
      ⟨(mem_bitResetTask_rel a false).mpr rfl, (mem_id_rel (X := ofType Bool) b b).mpr rfl⟩

/-- `bitResetFirstCoarseHom` is not the identity on `firstBitUnboundedCoarseObj` (and is not an
isomorphism in `CoarseGrainedCat unboundedReversibleSubSMC`). -/
theorem bitResetFirstCoarseHom_ne_id_and_not_isIso :
    bitResetFirstCoarseHom ≠ 𝟙 firstBitUnboundedCoarseObj ∧
      ¬ IsIso bitResetFirstCoarseHom := by
  have hne : bitResetFirstCoarseHom ≠ 𝟙 firstBitUnboundedCoarseObj := by
    intro hEq
    have hmem : (firstBitTrueMacro, firstBitTrueMacro) ∈
        ((forgetCoarseToRel unboundedReversibleSubSMC).map bitResetFirstCoarseHom).rel := by
      rw [hEq, CategoryTheory.Functor.map_id]
      exact (mem_id_rel (X := ofType ↥firstBitAntichain) _ _).mpr rfl
    have heq := (mem_bitResetFirstCoarseHom_rel firstBitTrueMacro firstBitTrueMacro).mp hmem
    exact firstBitFalseMacro_ne_trueMacro heq.symm
  refine ⟨hne, fun hIso => ?_⟩
  let _ : IsIso bitResetFirstCoarseHom := hIso
  have _ : IsIso ((forgetCoarseToRel unboundedReversibleSubSMC).map bitResetFirstCoarseHom) :=
    inferInstance
  have hcomp :
      (forgetCoarseToRel unboundedReversibleSubSMC).map bitResetFirstCoarseHom ≫
        inv ((forgetCoarseToRel unboundedReversibleSubSMC).map bitResetFirstCoarseHom) =
      𝟙 (ofType ↥firstBitAntichain) :=
    IsIso.hom_inv_id _
  have ht : (firstBitTrueMacro, firstBitTrueMacro) ∈
      ((forgetCoarseToRel unboundedReversibleSubSMC).map bitResetFirstCoarseHom ≫
        inv ((forgetCoarseToRel unboundedReversibleSubSMC).map bitResetFirstCoarseHom)).rel := by
    rw [hcomp]
    exact (mem_id_rel (X := ofType ↥firstBitAntichain) _ _).mpr rfl
  obtain ⟨M, hM₁, hM₂⟩ := (mem_comp_rel _ _ firstBitTrueMacro firstBitTrueMacro).mp ht
  have hMf : M = firstBitFalseMacro :=
    (mem_bitResetFirstCoarseHom_rel firstBitTrueMacro M).mp hM₁
  subst hMf
  have hft : (firstBitFalseMacro, firstBitTrueMacro) ∈
      ((forgetCoarseToRel unboundedReversibleSubSMC).map bitResetFirstCoarseHom ≫
        inv ((forgetCoarseToRel unboundedReversibleSubSMC).map bitResetFirstCoarseHom)).rel :=
    (mem_comp_rel _ _ firstBitFalseMacro firstBitTrueMacro).mpr
      ⟨firstBitFalseMacro,
        (mem_bitResetFirstCoarseHom_rel firstBitFalseMacro firstBitFalseMacro).mpr rfl, hM₂⟩
  rw [hcomp] at hft
  exact firstBitFalseMacro_ne_trueMacro ((mem_id_rel (X := ofType ↥firstBitAntichain) _ _).mp hft)

/-- Joint non-vacuity benchmark connecting `PossibleTaskCat unboundedReversibleChoice`,
`possibleToRel`, `CoarseGrainedCat unboundedReversibleSubSMC`, `singletonEmbedding`,
`forgetCoarseToRel`, `singletonCompForgetIso`, and `singletonCompForgetBraidedIso` on multi-state
objects and non-identity tasks. -/
theorem unboundedReversible_end_to_end_benchmark :
    let HBool : PossibleTaskCat unboundedReversibleChoice := ⟨boolUnboundedSubstrate⟩
    let resetPossibleHom : HBool ⟶ HBool :=
      ⟨bitResetUnboundedStateTask, isPossibleTask_unboundedReversible_bitReset⟩
    let XBool2 : unboundedReversibleSubSMC.Cat := ⟨boolUnboundedSubObj ⊗ boolUnboundedSubObj⟩
    let resetCatHom : XBool2 ⟶ XBool2 :=
      ⟨ObjectProperty.homMk bitResetFirstTask, homProp_unboundedReversibleSubSMC_bitResetFirst⟩
    resetPossibleHom ≠ 𝟙 HBool ∧
      (possibleToRel unboundedReversibleChoice).map (resetPossibleHom ⊗ₘ 𝟙 HBool) ≠
        𝟙 ((possibleToRel unboundedReversibleChoice).obj (HBool ⊗ HBool)) ∧
      (singletonEmbedding unboundedReversibleSubSMC).map resetCatHom ≠
        𝟙 ((singletonEmbedding unboundedReversibleSubSMC).obj XBool2) ∧
      ((singletonEmbedding unboundedReversibleSubSMC ⋙
          forgetCoarseToRel unboundedReversibleSubSMC).map resetCatHom ≫
        (singletonCompForgetIso unboundedReversibleSubSMC).hom.app XBool2 =
        (singletonCompForgetIso unboundedReversibleSubSMC).hom.app XBool2 ≫
          unboundedReversibleSubSMC.inclusion.map resetCatHom) ∧
      ((singletonCompForgetBraidedIso unboundedReversibleSubSMC).hom ≫
        (singletonCompForgetBraidedIso unboundedReversibleSubSMC).inv =
        𝟙 (LaxBraidedFunctor.of (singletonEmbedding unboundedReversibleSubSMC ⋙
          forgetCoarseToRel unboundedReversibleSubSMC))) ∧
      firstBitFalseMacro ≠ firstBitTrueMacro ∧
      bitResetFirstCoarseHom ≠ 𝟙 firstBitUnboundedCoarseObj ∧
      ¬ IsIso bitResetFirstCoarseHom := by
  intro HBool resetPossibleHom XBool2 resetCatHom
  have hreset_ne : resetPossibleHom ≠ 𝟙 HBool := by
    intro hEq
    have htask : bitResetUnboundedStateTask =
        𝟙 (unboundedReversibleChoice.stateObj HBool.substrate) :=
      congrArg PossibleTaskCat.Hom.task hEq
    let ρt := (stateValEquiv boolUnboundedSubstrate).symm true
    have hmem : (ρt, ρt) ∈ bitResetUnboundedStateTask.rel := by
      rw [htask]
      exact (mem_id_rel _ _).mpr rfl
    have heq := (mem_bitResetUnboundedStateTask_rel ρt ρt).mp hmem
    exact Bool.false_ne_true ((stateValEquiv boolUnboundedSubstrate).symm.injective heq).symm
  have hpar_ne :
      (possibleToRel unboundedReversibleChoice).map (resetPossibleHom ⊗ₘ 𝟙 HBool) ≠
        𝟙 ((possibleToRel unboundedReversibleChoice).obj (HBool ⊗ HBool)) := by
    intro hEq
    rw [← CategoryTheory.Functor.map_id] at hEq
    have hpar := (possibleToRel unboundedReversibleChoice).map_injective hEq
    let ρt := (stateValEquiv boolUnboundedSubstrate).symm true
    let s := unboundedReversibleChoice.tensorStateEquiv
      boolUnboundedSubstrate boolUnboundedSubstrate (ρt, ρt)
    have htask := congrArg PossibleTaskCat.Hom.task hpar
    have hmem : (s, s) ∈ (resetPossibleHom ⊗ₘ 𝟙 HBool).task.rel := by
      rw [htask, PossibleTaskCat.id_task]
      exact (mem_id_rel _ _).mpr rfl
    rw [PossibleTaskCat.tensorHom_task] at hmem
    obtain ⟨⟨u₁, u₂⟩, hu, ⟨v₁, v₂⟩, hv, hs⟩ := hmem
    have hu_eq : unboundedReversibleChoice.tensorStateEquiv _ _ (u₁, u₂) = s := by
      have h1 := (unboundedReversibleChoice.mem_tensorStateRelIso_inv_rel
        boolUnboundedSubstrate boolUnboundedSubstrate s (u₁, u₂)).mp hu
      exact Subtype.ext (by rw [ChoiceOfSubstrates.tensorStateEquiv_apply_coe]; exact h1.symm)
    rcases Prod.mk.inj ((unboundedReversibleChoice.tensorStateEquiv _ _).injective hu_eq) with
      ⟨rfl, rfl⟩
    have hv_eq : unboundedReversibleChoice.tensorStateEquiv _ _ (v₁, v₂) = s := by
      have h2 := (unboundedReversibleChoice.mem_tensorStateRelIso_hom_rel
        boolUnboundedSubstrate boolUnboundedSubstrate (v₁, v₂) s).mp hs
      exact Subtype.ext (by rw [ChoiceOfSubstrates.tensorStateEquiv_apply_coe]; exact h2)
    rcases Prod.mk.inj ((unboundedReversibleChoice.tensorStateEquiv _ _).injective hv_eq) with
      ⟨rfl, rfl⟩
    have hrt := ((mem_tensorHom_rel resetPossibleHom.task (𝟙 _) ρt ρt ρt ρt).mp hv).1
    have heq := (mem_bitResetUnboundedStateTask_rel ρt ρt).mp hrt
    exact Bool.false_ne_true ((stateValEquiv boolUnboundedSubstrate).symm.injective heq).symm
  have hsing_ne :
      (singletonEmbedding unboundedReversibleSubSMC).map resetCatHom ≠
        𝟙 ((singletonEmbedding unboundedReversibleSubSMC).obj XBool2) := by
    intro hEq
    rw [← CategoryTheory.Functor.map_id] at hEq
    have hcat := (singletonEmbedding unboundedReversibleSubSMC).map_injective hEq
    have hrel : bitResetFirstTask = 𝟙 (ofType (Bool × Bool)) :=
      congrArg (unboundedReversibleSubSMC.inclusion.map) hcat
    have hmem : ((true, false), (true, false)) ∈ bitResetFirstTask.rel := by
      rw [hrel]
      exact (mem_id_rel _ _).mpr rfl
    rw [bitResetFirstTask_def] at hmem
    have ht := ((mem_tensorHom_rel bitResetTask (𝟙 (ofType Bool)) true false true false).mp hmem).1
    exact Bool.false_ne_true ((mem_bitResetTask_rel true true).mp ht).symm
  exact ⟨hreset_ne, hpar_ne, hsing_ne,
    (singletonCompForgetIso unboundedReversibleSubSMC).hom.naturality resetCatHom,
    (singletonCompForgetBraidedIso unboundedReversibleSubSMC).hom_inv_id,
    firstBitFalseMacro_ne_trueMacro, bitResetFirstCoarseHom_ne_id_and_not_isIso.1,
    bitResetFirstCoarseHom_ne_id_and_not_isIso.2⟩

end Papers.arxiv_2401_05364
