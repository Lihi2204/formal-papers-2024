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

public import Papers.arxiv_2401_05364.PossibleTasks

/-!
# Symmetric Monoidal Category of Possible Tasks and Concrete Subcategories

This module formalizes the symmetric monoidal category `(C, Σ, Γ)^✓` of possible tasks and its
specialization to concrete set-based process theories from Proposition 3.4 of Gogioso,
Wang-Maścianica, Waseem, Scandolo, and Coecke, *Constructor Theory as Process Theory*
(`arXiv:2401.05364v1`, lines 427–446), under standard Lean axioms.

## Main declarations

* `PossibleTaskCat`, `possibleToRel`: the symmetric monoidal category of substrates and possible
  tasks associated to any `S : ChoiceOfSubstrates C`, equipped with its faithful braided strong
  monoidal embedding into `RelCat`.
* `HasPointStates`, `concreteWideSubstrates`, `concreteChoiceOfSubstrates`, `concreteRelObjProp`,
  `toConcreteSubstrate`, `concreteStateEquiv`, `concreteObjRelIso`, `possibleTasksRelSubSMC`:
  specialization to concrete process theories `WideSubcategory P` on `Type u` and monoidal
  substrate predicates `SigmaObj`, packaging possible tasks directly as a `RelSubSMC.{u}` of
  `RelCat.{u}`.

## Source correspondence

* Section 3, Proposition 3.4 (lines 427–445): `PossibleTaskCat`, `possibleToRel`,
  `concreteChoiceOfSubstrates`, and `possibleTasksRelSubSMC`.

## Formalization Notes

None in Section 3.
-/

public section

namespace Papers.arxiv_2401_05364

open CategoryTheory MonoidalCategory

universe v u

/-! ### The Symmetric Monoidal Category `PossibleTaskCat` and Its Embedding into `RelCat` -/

section PossibleTaskCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Objects of the symmetric monoidal category `(C, Σ, Γ)^✓` of possible tasks for a choice of
substrates `S : ChoiceOfSubstrates C`. -/
@[ext]
structure PossibleTaskCat (S : ChoiceOfSubstrates C) : Type u where
  /-- The underlying substrate in `S.Substrate`. -/
  substrate : S.Substrate

namespace PossibleTaskCat

variable {S : ChoiceOfSubstrates C}

/-- Morphisms in `PossibleTaskCat S` from `H` to `K` are tasks `S.stateObj H.substrate ⟶
S.stateObj K.substrate` in `RelCat.{v}` that satisfy `IsPossibleTask`. -/
@[ext]
structure Hom (H K : PossibleTaskCat S) : Type v where
  /-- The underlying conceivable task in `RelCat.{v}`. -/
  task : S.stateObj H.substrate ⟶ S.stateObj K.substrate
  /-- Proof that `task` is possible under `S`. -/
  isPossible : IsPossibleTask S H.substrate K.substrate task

/-- Category structure on `PossibleTaskCat S` with identity tasks and sequential composition. -/
instance instCategory (S : ChoiceOfSubstrates C) : Category.{v} (PossibleTaskCat S) where
  Hom := Hom
  id H := ⟨𝟙 (S.stateObj H.substrate), IsPossibleTask.id S H.substrate⟩
  comp f g := ⟨f.task ≫ g.task, f.isPossible.comp g.isPossible⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[simp] theorem id_task (H : PossibleTaskCat S) :
    (𝟙 H : H ⟶ H).task = 𝟙 (S.stateObj H.substrate) := by rfl

@[simp] theorem comp_task {H K L : PossibleTaskCat S} (f : H ⟶ K) (g : K ⟶ L) :
    (f ≫ g).task = f.task ≫ g.task := by rfl

end PossibleTaskCat

/-- The canonical forgetful embedding `(C, Σ, Γ)^✓ ⥤ RelCat.{v}` sending each substrate `H` to its
state set `S.stateObj H.substrate` and each possible task to its underlying relation. -/
@[expose] def possibleToRel (S : ChoiceOfSubstrates C) : PossibleTaskCat S ⥤ RelCat.{v} where
  obj H := S.stateObj H.substrate
  map f := f.task

@[simp] theorem possibleToRel_obj (S : ChoiceOfSubstrates C) (H : PossibleTaskCat S) :
    (possibleToRel S).obj H = S.stateObj H.substrate := rfl

@[simp] theorem possibleToRel_map (S : ChoiceOfSubstrates C) {H K : PossibleTaskCat S}
    (f : H ⟶ K) : (possibleToRel S).map f = f.task := rfl

/-- The forgetful functor `possibleToRel S : PossibleTaskCat S ⥤ RelCat.{v}` is faithful. -/
instance instFaithfulPossibleToRel (S : ChoiceOfSubstrates C) : (possibleToRel S).Faithful where
  map_injective h := PossibleTaskCat.Hom.ext h

namespace PossibleTaskCat

/-- Monoidal category data on `PossibleTaskCat S` induced by substrate tensor products. -/
noncomputable instance instMonoidalCategoryStruct (S : ChoiceOfSubstrates C) :
    MonoidalCategoryStruct (PossibleTaskCat S) where
  tensorObj H K := ⟨H.substrate ⊗ K.substrate⟩
  whiskerLeft H {K₁ K₂} g :=
    ⟨(S.tensorStateRelIso H.substrate K₁.substrate).inv ≫
      (𝟙 (S.stateObj H.substrate) ⊗ₘ g.task) ≫
        (S.tensorStateRelIso H.substrate K₂.substrate).hom,
      (IsPossibleTask.id S H.substrate).tensor g.isPossible⟩
  whiskerRight {H₁ H₂} f K :=
    ⟨(S.tensorStateRelIso H₁.substrate K.substrate).inv ≫
      (f.task ⊗ₘ 𝟙 (S.stateObj K.substrate)) ≫
        (S.tensorStateRelIso H₂.substrate K.substrate).hom,
      f.isPossible.tensor (IsPossibleTask.id S K.substrate)⟩
  tensorHom f g :=
    ⟨(S.tensorStateRelIso _ _).inv ≫ (f.task ⊗ₘ g.task) ≫ (S.tensorStateRelIso _ _).hom,
      f.isPossible.tensor g.isPossible⟩
  tensorUnit := ⟨𝟙_ S.Substrate⟩
  associator H K L :=
    let e := ((S.tensorStateRelIso (H.substrate ⊗ K.substrate) L.substrate).symm ≪≫
        ((S.tensorStateRelIso H.substrate K.substrate).symm ⊗ᵢ .refl _)) ≪≫
      α_ (S.stateObj H.substrate) (S.stateObj K.substrate) (S.stateObj L.substrate) ≪≫
        ((.refl _ ⊗ᵢ S.tensorStateRelIso K.substrate L.substrate) ≪≫
          S.tensorStateRelIso H.substrate (K.substrate ⊗ L.substrate))
    { hom := ⟨e.hom, by simpa [e, tensorIso_hom, tensorHom_id, id_tensorHom, Category.assoc] using
        IsPossibleTask.associator_hom S H.substrate K.substrate L.substrate⟩
      inv := ⟨e.inv, by simpa [e, tensorIso_inv, tensorHom_id, id_tensorHom, Category.assoc] using
        IsPossibleTask.associator_inv S H.substrate K.substrate L.substrate⟩
      hom_inv_id := Hom.ext e.hom_inv_id
      inv_hom_id := Hom.ext e.inv_hom_id }
  leftUnitor H :=
    let e := ((S.tensorStateRelIso (𝟙_ S.Substrate) H.substrate).symm ≪≫
        (S.unitStateRelIso.symm ⊗ᵢ .refl _)) ≪≫ λ_ (S.stateObj H.substrate)
    { hom := ⟨e.hom, by simpa [e, tensorIso_hom, tensorHom_id, Category.assoc] using
        IsPossibleTask.leftUnitor_hom S H.substrate⟩
      inv := ⟨e.inv, by simpa [e, tensorIso_inv, tensorHom_id, Category.assoc] using
        IsPossibleTask.leftUnitor_inv S H.substrate⟩
      hom_inv_id := Hom.ext e.hom_inv_id
      inv_hom_id := Hom.ext e.inv_hom_id }
  rightUnitor H :=
    let e := ((S.tensorStateRelIso H.substrate (𝟙_ S.Substrate)).symm ≪≫
        (.refl _ ⊗ᵢ S.unitStateRelIso.symm)) ≪≫ ρ_ (S.stateObj H.substrate)
    { hom := ⟨e.hom, by simpa [e, tensorIso_hom, id_tensorHom, Category.assoc] using
        IsPossibleTask.rightUnitor_hom S H.substrate⟩
      inv := ⟨e.inv, by simpa [e, tensorIso_inv, id_tensorHom, Category.assoc] using
        IsPossibleTask.rightUnitor_inv S H.substrate⟩
      hom_inv_id := Hom.ext e.hom_inv_id
      inv_hom_id := Hom.ext e.inv_hom_id }

@[simp] theorem tensorObj_substrate {S : ChoiceOfSubstrates C} (H K : PossibleTaskCat S) :
    (H ⊗ K).substrate = H.substrate ⊗ K.substrate := rfl

@[simp] theorem tensorUnit_substrate (S : ChoiceOfSubstrates C) :
    (𝟙_ (PossibleTaskCat S)).substrate = 𝟙_ S.Substrate := rfl

@[simp] theorem whiskerLeft_task {S : ChoiceOfSubstrates C} (H : PossibleTaskCat S)
    {K₁ K₂ : PossibleTaskCat S} (g : K₁ ⟶ K₂) :
    (H ◁ g).task = (S.tensorStateRelIso H.substrate K₁.substrate).inv ≫
      (𝟙 (S.stateObj H.substrate) ⊗ₘ g.task) ≫
        (S.tensorStateRelIso H.substrate K₂.substrate).hom := rfl

@[simp] theorem whiskerRight_task {S : ChoiceOfSubstrates C} {H₁ H₂ : PossibleTaskCat S}
    (f : H₁ ⟶ H₂) (K : PossibleTaskCat S) :
    (f ▷ K).task = (S.tensorStateRelIso H₁.substrate K.substrate).inv ≫
      (f.task ⊗ₘ 𝟙 (S.stateObj K.substrate)) ≫
        (S.tensorStateRelIso H₂.substrate K.substrate).hom := rfl

@[simp] theorem tensorHom_task {S : ChoiceOfSubstrates C} {H₁ H₂ K₁ K₂ : PossibleTaskCat S}
    (f : H₁ ⟶ K₁) (g : H₂ ⟶ K₂) :
    (f ⊗ₘ g).task = (S.tensorStateRelIso H₁.substrate H₂.substrate).inv ≫
      (f.task ⊗ₘ g.task) ≫ (S.tensorStateRelIso K₁.substrate K₂.substrate).hom := rfl

@[simp] theorem associator_hom_task {S : ChoiceOfSubstrates C} (H K L : PossibleTaskCat S) :
    (α_ H K L).hom.task =
      (((S.tensorStateRelIso (H.substrate ⊗ K.substrate) L.substrate).symm ≪≫
        ((S.tensorStateRelIso H.substrate K.substrate).symm ⊗ᵢ .refl _)) ≪≫
      α_ (S.stateObj H.substrate) (S.stateObj K.substrate) (S.stateObj L.substrate) ≪≫
        ((.refl _ ⊗ᵢ S.tensorStateRelIso K.substrate L.substrate) ≪≫
          S.tensorStateRelIso H.substrate (K.substrate ⊗ L.substrate))).hom := rfl

@[simp] theorem leftUnitor_hom_task {S : ChoiceOfSubstrates C} (H : PossibleTaskCat S) :
    (λ_ H).hom.task = (((S.tensorStateRelIso (𝟙_ S.Substrate) H.substrate).symm ≪≫
      (S.unitStateRelIso.symm ⊗ᵢ .refl _)) ≪≫ λ_ (S.stateObj H.substrate)).hom := rfl

@[simp] theorem rightUnitor_hom_task {S : ChoiceOfSubstrates C} (H : PossibleTaskCat S) :
    (ρ_ H).hom.task = (((S.tensorStateRelIso H.substrate (𝟙_ S.Substrate)).symm ≪≫
      (.refl _ ⊗ᵢ S.unitStateRelIso.symm)) ≪≫ ρ_ (S.stateObj H.substrate)).hom := rfl

/-- Monoidal category coherence laws on `PossibleTaskCat S` transported along `possibleToRel S`. -/
noncomputable instance instMonoidalCategory (S : ChoiceOfSubstrates C) :
    MonoidalCategory (PossibleTaskCat S) :=
  Monoidal.induced (possibleToRel S)
    { μIso := fun H K => S.tensorStateRelIso H.substrate K.substrate
      whiskerLeft_eq := fun H {_ _} g => by
        simp only [possibleToRel_obj, possibleToRel_map, whiskerLeft_task, id_tensorHom]
      whiskerRight_eq := fun {_ _} f K => by
        simp only [possibleToRel_obj, possibleToRel_map, whiskerRight_task, tensorHom_id]
      tensorHom_eq := fun _ _ => rfl
      εIso := S.unitStateRelIso
      associator_eq := fun _ _ _ => rfl
      leftUnitor_eq := fun _ => rfl
      rightUnitor_eq := fun _ => rfl }

end PossibleTaskCat

/-- Strong monoidal structure on the embedding `possibleToRel S : PossibleTaskCat S ⥤ RelCat.{v}`.
-/
noncomputable instance instMonoidalPossibleToRel (S : ChoiceOfSubstrates C) :
    (possibleToRel S).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := S.unitStateRelIso
      μIso := fun H K => S.tensorStateRelIso H.substrate K.substrate
      μIso_hom_natural_left := fun f K => by
        simp only [possibleToRel_obj, possibleToRel_map, PossibleTaskCat.whiskerRight_task,
          tensorHom_id, Iso.hom_inv_id_assoc]
      μIso_hom_natural_right := fun H g => by
        simp only [possibleToRel_obj, possibleToRel_map, PossibleTaskCat.whiskerLeft_task,
          id_tensorHom, Iso.hom_inv_id_assoc]
      associativity := fun H K L => by
        simp only [possibleToRel_obj, possibleToRel_map, PossibleTaskCat.associator_hom_task,
          PossibleTaskCat.tensorObj_substrate, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
          Iso.refl_hom, tensorHom_id, id_tensorHom, Category.assoc, Iso.hom_inv_id_assoc,
          ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
      left_unitality := fun H => by
        simp only [possibleToRel_obj, possibleToRel_map, PossibleTaskCat.leftUnitor_hom_task,
          PossibleTaskCat.tensorUnit_substrate, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
          Iso.refl_hom, tensorHom_id, Category.assoc, Iso.hom_inv_id_assoc,
          ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
      right_unitality := fun H => by
        simp only [possibleToRel_obj, possibleToRel_map, PossibleTaskCat.rightUnitor_hom_task,
          PossibleTaskCat.tensorUnit_substrate, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
          Iso.refl_hom, id_tensorHom, Category.assoc, Iso.hom_inv_id_assoc,
          ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp] }

theorem possibleToRel_ε (S : ChoiceOfSubstrates C) :
    Functor.LaxMonoidal.ε (possibleToRel S) = S.unitStateRelIso.hom := rfl

theorem possibleToRel_η (S : ChoiceOfSubstrates C) :
    Functor.OplaxMonoidal.η (possibleToRel S) = S.unitStateRelIso.inv := rfl

theorem possibleToRel_μ (S : ChoiceOfSubstrates C) (H K : PossibleTaskCat S) :
    Functor.LaxMonoidal.μ (possibleToRel S) H K =
      (S.tensorStateRelIso H.substrate K.substrate).hom := rfl

theorem possibleToRel_δ (S : ChoiceOfSubstrates C) (H K : PossibleTaskCat S) :
    Functor.OplaxMonoidal.δ (possibleToRel S) H K =
      (S.tensorStateRelIso H.substrate K.substrate).inv := rfl

namespace PossibleTaskCat

/-- Braided monoidal structure on `PossibleTaskCat S` given by substrate swap tasks. -/
noncomputable instance instBraidedCategory (S : ChoiceOfSubstrates C) :
    BraidedCategory (PossibleTaskCat S) :=
  BraidedCategory.ofFaithful (possibleToRel S)
    (fun H K =>
      let e := (S.tensorStateRelIso H.substrate K.substrate).symm ≪≫
        β_ (S.stateObj H.substrate) (S.stateObj K.substrate) ≪≫
          S.tensorStateRelIso K.substrate H.substrate
      { hom := ⟨e.hom, IsPossibleTask.braiding S H.substrate K.substrate⟩
        inv := ⟨((S.tensorStateRelIso K.substrate H.substrate).symm ≪≫
          β_ (S.stateObj K.substrate) (S.stateObj H.substrate) ≪≫
            S.tensorStateRelIso H.substrate K.substrate).hom,
          IsPossibleTask.braiding S K.substrate H.substrate⟩
        hom_inv_id := Hom.ext <| by
          change ((S.tensorStateRelIso H.substrate K.substrate).inv ≫
              (β_ (S.stateObj H.substrate) (S.stateObj K.substrate)).hom ≫
                (S.tensorStateRelIso K.substrate H.substrate).hom) ≫
            ((S.tensorStateRelIso K.substrate H.substrate).inv ≫
              (β_ (S.stateObj K.substrate) (S.stateObj H.substrate)).hom ≫
                (S.tensorStateRelIso H.substrate K.substrate).hom) =
            𝟙 (S.stateObj (H.substrate ⊗ K.substrate))
          simp only [Category.assoc, Iso.hom_inv_id_assoc,
            SymmetricCategory.symmetry_assoc, Iso.inv_hom_id]
        inv_hom_id := Hom.ext <| by
          change ((S.tensorStateRelIso K.substrate H.substrate).inv ≫
              (β_ (S.stateObj K.substrate) (S.stateObj H.substrate)).hom ≫
                (S.tensorStateRelIso H.substrate K.substrate).hom) ≫
            ((S.tensorStateRelIso H.substrate K.substrate).inv ≫
              (β_ (S.stateObj H.substrate) (S.stateObj K.substrate)).hom ≫
                (S.tensorStateRelIso K.substrate H.substrate).hom) =
            𝟙 (S.stateObj (K.substrate ⊗ H.substrate))
          simp only [Category.assoc, Iso.hom_inv_id_assoc,
            SymmetricCategory.symmetry_assoc, Iso.inv_hom_id] })
    (fun H K => by
      rw [possibleToRel_μ, possibleToRel_μ]
      simp only [possibleToRel_obj, possibleToRel_map, Iso.trans_hom, Iso.symm_hom,
        Iso.hom_inv_id_assoc])

@[simp] theorem braiding_hom_task {S : ChoiceOfSubstrates C} (H K : PossibleTaskCat S) :
    (β_ H K).hom.task =
      (S.tensorStateRelIso H.substrate K.substrate).inv ≫
        (β_ (S.stateObj H.substrate) (S.stateObj K.substrate)).hom ≫
          (S.tensorStateRelIso K.substrate H.substrate).hom := by rfl

end PossibleTaskCat

/-- Braided (symmetric) strong monoidal functor structure on `possibleToRel S`. -/
noncomputable instance instBraidedPossibleToRel (S : ChoiceOfSubstrates C) :
    (possibleToRel S).Braided where
  braided H K := by
    rw [possibleToRel_μ, possibleToRel_μ]
    simp only [possibleToRel_obj, possibleToRel_map, PossibleTaskCat.braiding_hom_task,
      Iso.hom_inv_id_assoc]

namespace PossibleTaskCat

/-- Symmetric monoidal category structure on `PossibleTaskCat S`. -/
noncomputable instance instSymmetricCategory (S : ChoiceOfSubstrates C) :
    SymmetricCategory (PossibleTaskCat S) :=
  SymmetricCategory.ofFaithful (possibleToRel S)

end PossibleTaskCat

end PossibleTaskCat

/-! ### Concrete Set-Based Process Theories and `RelSubSMC` Specialization -/

section ConcreteProcessTheory

private theorem wideState_ext {P : MorphismProperty (Type u)} [P.IsStableUnderBraiding]
    {X : WideSubcategory P} {ρ₁ ρ₂ : ProcessState (WideSubcategory P) X}
    (h : ρ₁.hom PUnit.unit = ρ₂.hom PUnit.unit) : ρ₁ = ρ₂ := by
  apply WideSubcategory.hom_ext
  ext u
  exact h

private theorem typeState_ext {X : Type u} {ρ₁ ρ₂ : ProcessState (Type u) X}
    (h : ρ₁ PUnit.unit = ρ₂ PUnit.unit) : ρ₁ = ρ₂ := by
  ext u
  exact h

/-- A concrete process property `P : MorphismProperty (Type u)` has point states if every map
`𝟙_ (Type u) ⟶ X` belongs to `P`. -/
class HasPointStates (P : MorphismProperty (Type u)) : Prop where
  /-- Every point-state map `𝟙_ (Type u) ⟶ X` satisfies `P`. -/
  point_mem : ∀ {X : Type u} (ρ : 𝟙_ (Type u) ⟶ X), P ρ

/-- The maximal morphism property `⊤` on `Type u` contains all point states. -/
instance instHasPointStatesTop : HasPointStates (⊤ : MorphismProperty (Type u)) where
  point_mem _ := trivial

/-- Substrate predicate on `WideSubcategory P` selecting objects satisfying `SigmaObj` whose
elements are all preparable as point states `PUnit ⟶ X` in `P`. -/
abbrev concreteWideSubstrates (P : MorphismProperty (Type u)) [P.IsStableUnderBraiding]
    (SigmaObj : ObjectProperty (Type u)) : ObjectProperty (WideSubcategory P) :=
  fun X => SigmaObj X.obj ∧ ∀ x : X.obj, P (TypeCat.ofHom fun _ : PUnit.{u + 1} => x)

/-- Closure of `concreteWideSubstrates P SigmaObj` under the monoidal unit and tensor product. -/
instance instIsMonoidalConcreteWideSubstrates (P : MorphismProperty (Type u))
    [P.IsStableUnderBraiding] (SigmaObj : ObjectProperty (Type u)) [SigmaObj.IsMonoidal] :
    (concreteWideSubstrates P SigmaObj).IsMonoidal where
  prop_unit := ⟨SigmaObj.prop_unit, fun u => by
    have heq : (TypeCat.ofHom fun _ : PUnit.{u + 1} => u) = 𝟙 (𝟙_ (Type u)) :=
      typeState_ext (Subsingleton.elim (α := PUnit) _ _)
    exact heq ▸ P.id_mem (𝟙_ (Type u))⟩
  prop_tensor X₁ X₂ h₁ h₂ :=
    ⟨ObjectProperty.TensorLE.prop_tensor (P₁ := SigmaObj) (P₂ := SigmaObj) (Q := SigmaObj)
      X₁.obj X₂.obj h₁.1 h₂.1,
     fun ⟨x₁, x₂⟩ => by
       have heq : (TypeCat.ofHom fun _ : PUnit.{u + 1} => (x₁, x₂)) =
           (λ_ (𝟙_ (Type u))).inv ≫
             ((TypeCat.ofHom fun _ : PUnit.{u + 1} => x₁) ⊗ₘ
               (TypeCat.ofHom fun _ : PUnit.{u + 1} => x₂)) := typeState_ext rfl
       exact heq ▸ P.comp_mem _ _ (P.leftUnitor_inv_mem _)
         (P.tensorHom_mem _ _ (h₁.2 x₁) (h₂.2 x₂))⟩

/-- Choice of substrates `concreteChoiceOfSubstrates P SigmaObj : ChoiceOfSubstrates
(WideSubcategory P)` on any concrete process theory `WideSubcategory P` (`P` braiding-stable on
`Type u`) and monoidal `SigmaObj : ObjectProperty (Type u)`. -/
@[expose] def concreteChoiceOfSubstrates (P : MorphismProperty (Type u)) [P.IsStableUnderBraiding]
    (SigmaObj : ObjectProperty (Type u)) [SigmaObj.IsMonoidal] :
    ChoiceOfSubstrates (WideSubcategory P) where
  substrates := concreteWideSubstrates P SigmaObj
  substratesMonoidal := instIsMonoidalConcreteWideSubstrates P SigmaObj
  stateSet _ := Set.univ
  stateSet_unit := by
    ext ρ
    simp only [Set.mem_univ, Set.mem_singleton_iff, true_iff]
    exact wideState_ext (Subsingleton.elim (α := PUnit) _ _)
  stateSet_tensor H K := by
    ext τ
    simp only [Set.mem_univ, Set.mem_image2, true_iff]
    refine ⟨⟨TypeCat.ofHom (fun _ : PUnit => (τ.hom PUnit.unit).1), H.property.2 _⟩, trivial,
      ⟨TypeCat.ofHom (fun _ : PUnit => (τ.hom PUnit.unit).2), K.property.2 _⟩, trivial,
      wideState_ext ?_⟩
    rw [tensorState_def]
    rfl
  tensorState_injOn H K := by
    rintro ⟨ρ₁, σ₁⟩ _ ⟨ρ₂, σ₂⟩ _ heq
    have hval : (ρ₁.hom PUnit.unit, σ₁.hom PUnit.unit) =
        (ρ₂.hom PUnit.unit, σ₂.hom PUnit.unit) := by
      have h' : (tensorState ρ₁ σ₁).hom PUnit.unit = (tensorState ρ₂ σ₂).hom PUnit.unit :=
        congrArg (fun f : ProcessState (WideSubcategory P) (H ⊗ K).obj => f.hom PUnit.unit) heq
      rw [tensorState_def, tensorState_def] at h'
      exact h'
    exact Prod.ext (wideState_ext (Prod.ext_iff.mp hval).1)
      (wideState_ext (Prod.ext_iff.mp hval).2)

/-- Predicate on `RelCat.{u}` objects corresponding to substrates of
`concreteChoiceOfSubstrates P SigmaObj`. -/
abbrev concreteRelObjProp (P : MorphismProperty (Type u)) [P.IsStableUnderBraiding]
    (SigmaObj : ObjectProperty (Type u)) : ObjectProperty RelCat.{u} :=
  fun X => concreteWideSubstrates P SigmaObj ⟨asType X⟩

theorem concreteRelObjProp_iff_of_hasPointStates (P : MorphismProperty (Type u))
    [P.IsStableUnderBraiding] [HasPointStates P] (SigmaObj : ObjectProperty (Type u))
    (X : RelCat.{u}) : concreteRelObjProp P SigmaObj X ↔ SigmaObj (asType X) :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ => HasPointStates.point_mem _⟩⟩

/-- Monoidal closure of `concreteRelObjProp P SigmaObj` as an object property on `RelCat`. -/
instance instIsMonoidalConcreteRelObjProp (P : MorphismProperty (Type u))
    [P.IsStableUnderBraiding] (SigmaObj : ObjectProperty (Type u)) [SigmaObj.IsMonoidal] :
    (concreteRelObjProp P SigmaObj).IsMonoidal where
  prop_unit := (instIsMonoidalConcreteWideSubstrates P SigmaObj).prop_unit
  prop_tensor X Y hX hY :=
    (instIsMonoidalConcreteWideSubstrates P SigmaObj).prop_tensor ⟨asType X⟩ ⟨asType Y⟩ hX hY

/-- Underlying substrate in `concreteChoiceOfSubstrates P SigmaObj` of an object `X` in
`(concreteRelObjProp P SigmaObj).FullSubcategory`. -/
abbrev toConcreteSubstrate (P : MorphismProperty (Type u)) [P.IsStableUnderBraiding]
    (SigmaObj : ObjectProperty (Type u)) [SigmaObj.IsMonoidal]
    (X : (concreteRelObjProp P SigmaObj).FullSubcategory) :
    (concreteChoiceOfSubstrates P SigmaObj).Substrate :=
  ⟨⟨asType X.obj⟩, X.property⟩

/-- Canonical bijection `asType X.obj ≃ StateType (toConcreteSubstrate P SigmaObj X)`. -/
def concreteStateEquiv (P : MorphismProperty (Type u)) [P.IsStableUnderBraiding]
    (SigmaObj : ObjectProperty (Type u)) [SigmaObj.IsMonoidal]
    (X : (concreteRelObjProp P SigmaObj).FullSubcategory) :
    asType X.obj ≃
      (concreteChoiceOfSubstrates P SigmaObj).StateType (toConcreteSubstrate P SigmaObj X) where
  toFun x := ⟨⟨TypeCat.ofHom (fun _ : PUnit => x), X.property.2 x⟩, trivial⟩
  invFun ρ := ρ.1.hom PUnit.unit
  left_inv _ := rfl
  right_inv _ := Subtype.ext (wideState_ext rfl)

/-- Canonical isomorphism `X.obj ≅ stateObj (toConcreteSubstrate P SigmaObj X)` in `RelCat.{u}`. -/
def concreteObjRelIso (P : MorphismProperty (Type u)) [P.IsStableUnderBraiding]
    (SigmaObj : ObjectProperty (Type u)) [SigmaObj.IsMonoidal]
    (X : (concreteRelObjProp P SigmaObj).FullSubcategory) :
    X.obj ≅
      (concreteChoiceOfSubstrates P SigmaObj).stateObj (toConcreteSubstrate P SigmaObj X) :=
  RelCat.graphFunctor.mapIso (concreteStateEquiv P SigmaObj X).toIso

private theorem concreteObjRelIso_unit (P : MorphismProperty (Type u)) [P.IsStableUnderBraiding]
    (SigmaObj : ObjectProperty (Type u)) [SigmaObj.IsMonoidal] :
    concreteObjRelIso P SigmaObj (𝟙_ (concreteRelObjProp P SigmaObj).FullSubcategory) =
      (concreteChoiceOfSubstrates P SigmaObj).unitStateRelIso := by
  apply Iso.ext
  apply hom_ext
  intro u ρ
  let u' : PUnit.{u + 1} := u
  have heq : concreteStateEquiv P SigmaObj
      (𝟙_ (concreteRelObjProp P SigmaObj).FullSubcategory) u =
      (concreteChoiceOfSubstrates P SigmaObj).unitStateEquiv u' :=
    Subtype.ext (wideState_ext (Subsingleton.elim (α := PUnit) _ _))
  have hL : (u, ρ) ∈
      (concreteObjRelIso P SigmaObj (𝟙_ (concreteRelObjProp P SigmaObj).FullSubcategory)).hom.rel ↔
      concreteStateEquiv P SigmaObj _ u = ρ := Iff.rfl
  refine hL.trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩
    (ChoiceOfSubstrates.mem_unitStateRelIso_hom_rel
      (concreteChoiceOfSubstrates P SigmaObj) u' ρ).symm)
  · rw [heq] at h
    exact ((congrArg Subtype.val h).symm.trans
      (ChoiceOfSubstrates.unitStateEquiv_apply_coe
        (concreteChoiceOfSubstrates P SigmaObj) u')).symm
  · exact heq.trans (Subtype.ext
      ((ChoiceOfSubstrates.unitStateEquiv_apply_coe
        (concreteChoiceOfSubstrates P SigmaObj) u').trans h.symm))

private theorem concreteObjRelIso_tensor (P : MorphismProperty (Type u))
    [P.IsStableUnderBraiding] (SigmaObj : ObjectProperty (Type u)) [SigmaObj.IsMonoidal]
    (X Y : (concreteRelObjProp P SigmaObj).FullSubcategory) :
    concreteObjRelIso P SigmaObj (X ⊗ Y) =
      (concreteObjRelIso P SigmaObj X ⊗ᵢ concreteObjRelIso P SigmaObj Y) ≪≫
        (concreteChoiceOfSubstrates P SigmaObj).tensorStateRelIso
          (toConcreteSubstrate P SigmaObj X) (toConcreteSubstrate P SigmaObj Y) := by
  let S := concreteChoiceOfSubstrates P SigmaObj
  let HX := toConcreteSubstrate P SigmaObj X
  let HY := toConcreteSubstrate P SigmaObj Y
  apply Iso.ext
  apply hom_ext
  rintro ⟨x, y⟩ s
  constructor
  · intro h
    have hs : concreteStateEquiv P SigmaObj (X ⊗ Y) (x, y) = s := h
    subst hs
    refine ⟨(concreteStateEquiv P SigmaObj X x, concreteStateEquiv P SigmaObj Y y),
      (mem_tensorHom_rel (concreteObjRelIso P SigmaObj X).hom
        (concreteObjRelIso P SigmaObj Y).hom x y _ _).mpr ⟨rfl, rfl⟩,
      (S.mem_tensorStateRelIso_hom_rel HX HY _ _).mpr (wideState_ext ?_)⟩
    rw [tensorState_def]
    rfl
  · rintro ⟨⟨ρ, σ⟩, h₁, h₂⟩
    rcases (mem_tensorHom_rel (concreteObjRelIso P SigmaObj X).hom
      (concreteObjRelIso P SigmaObj Y).hom x y ρ σ).mp h₁ with ⟨hρ, hσ⟩
    have hρ' : concreteStateEquiv P SigmaObj X x = ρ := hρ
    have hσ' : concreteStateEquiv P SigmaObj Y y = σ := hσ
    subst hρ' hσ'
    have hs := (S.mem_tensorStateRelIso_hom_rel HX HY _ s).mp h₂
    change concreteStateEquiv P SigmaObj (X ⊗ Y) (x, y) = s
    refine Subtype.ext ((wideState_ext ?_).trans hs)
    rw [tensorState_def]
    rfl

/-- Morphism property on `(concreteRelObjProp P SigmaObj).FullSubcategory` selecting tasks that are
possible under `concreteChoiceOfSubstrates P SigmaObj`. -/
def concreteRelHomProp (P : MorphismProperty (Type u)) [P.IsStableUnderBraiding]
    (SigmaObj : ObjectProperty (Type u)) [SigmaObj.IsMonoidal] :
    MorphismProperty (concreteRelObjProp P SigmaObj).FullSubcategory :=
  fun X Y A =>
    IsPossibleTask (concreteChoiceOfSubstrates P SigmaObj)
      (toConcreteSubstrate P SigmaObj X) (toConcreteSubstrate P SigmaObj Y)
      ((concreteObjRelIso P SigmaObj X).inv ≫ A.hom ≫ (concreteObjRelIso P SigmaObj Y).hom)

private theorem rel_conj_whiskerLeft {A B₁ B₂ A' B₁' B₂' C₁ C₂ : RelCat.{u}}
    (eX : A ≅ A') (e₁ : B₁ ≅ B₁') (e₂ : B₂ ≅ B₂')
    (t₁ : A' ⊗ B₁' ≅ C₁) (t₂ : A' ⊗ B₂' ≅ C₂) (g : B₁ ⟶ B₂) :
    ((eX ⊗ᵢ e₁) ≪≫ t₁).inv ≫ (A ◁ g) ≫ ((eX ⊗ᵢ e₂) ≪≫ t₂).hom =
      t₁.inv ≫ (𝟙 A' ⊗ₘ (e₁.inv ≫ g ≫ e₂.hom)) ≫ t₂.hom := by
  simp only [Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom, ← id_tensorHom,
    Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_comp_tensorHom_assoc,
    Iso.inv_hom_id, Category.assoc]

private theorem rel_conj_whiskerRight {A₁ A₂ B A₁' A₂' B' C₁ C₂ : RelCat.{u}}
    (e₁ : A₁ ≅ A₁') (e₂ : A₂ ≅ A₂') (eY : B ≅ B')
    (t₁ : A₁' ⊗ B' ≅ C₁) (t₂ : A₂' ⊗ B' ≅ C₂) (f : A₁ ⟶ A₂) :
    ((e₁ ⊗ᵢ eY) ≪≫ t₁).inv ≫ (f ▷ B) ≫ ((e₂ ⊗ᵢ eY) ≪≫ t₂).hom =
      t₁.inv ≫ ((e₁.inv ≫ f ≫ e₂.hom) ⊗ₘ 𝟙 B') ≫ t₂.hom := by
  simp only [Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom, ← tensorHom_id,
    Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_comp_tensorHom_assoc,
    Iso.inv_hom_id, Category.assoc]

private theorem rel_conj_associator_hom {A₁ A₂ A₃ B₁ B₂ B₃ D₁ D₂ E₁ E₂ : RelCat.{u}}
    (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) (e₃ : A₃ ≅ B₃)
    (tXY : B₁ ⊗ B₂ ≅ D₁) (tYZ : B₂ ⊗ B₃ ≅ D₂)
    (tXYZ₁ : D₁ ⊗ B₃ ≅ E₁) (tXYZ₂ : B₁ ⊗ D₂ ≅ E₂) :
    ((((e₁ ⊗ᵢ e₂) ≪≫ tXY) ⊗ᵢ e₃) ≪≫ tXYZ₁).inv ≫ (α_ A₁ A₂ A₃).hom ≫
        ((e₁ ⊗ᵢ ((e₂ ⊗ᵢ e₃) ≪≫ tYZ)) ≪≫ tXYZ₂).hom =
      tXYZ₁.inv ≫ (tXY.inv ▷ B₃) ≫ (α_ B₁ B₂ B₃).hom ≫ (B₁ ◁ tYZ.hom) ≫ tXYZ₂.hom := by
  have hmid :
      ((e₁.inv ⊗ₘ e₂.inv) ⊗ₘ e₃.inv) ≫ (α_ A₁ A₂ A₃).hom ≫ (e₁.hom ⊗ₘ (e₂.hom ⊗ₘ e₃.hom)) =
        (α_ B₁ B₂ B₃).hom := by
    rw [associator_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Iso.inv_hom_id, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, id_tensorHom_id,
      Category.comp_id]
  have h₁ : (((e₁ ⊗ᵢ e₂) ≪≫ tXY).inv ⊗ₘ e₃.inv) =
      (tXY.inv ▷ B₃) ≫ ((e₁.inv ⊗ₘ e₂.inv) ⊗ₘ e₃.inv) := by
    rw [Iso.trans_inv, tensorIso_inv, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have h₂ : (e₁.hom ⊗ₘ ((e₂ ⊗ᵢ e₃) ≪≫ tYZ).hom) =
      (e₁.hom ⊗ₘ (e₂.hom ⊗ₘ e₃.hom)) ≫ (B₁ ◁ tYZ.hom) := by
    rw [Iso.trans_hom, tensorIso_hom, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  calc
    ((((e₁ ⊗ᵢ e₂) ≪≫ tXY) ⊗ᵢ e₃) ≪≫ tXYZ₁).inv ≫ (α_ A₁ A₂ A₃).hom ≫
        ((e₁ ⊗ᵢ ((e₂ ⊗ᵢ e₃) ≪≫ tYZ)) ≪≫ tXYZ₂).hom
      = tXYZ₁.inv ≫ (((e₁ ⊗ᵢ e₂) ≪≫ tXY).inv ⊗ₘ e₃.inv) ≫ (α_ A₁ A₂ A₃).hom ≫
          (e₁.hom ⊗ₘ ((e₂ ⊗ᵢ e₃) ≪≫ tYZ).hom) ≫ tXYZ₂.hom := by
        simp only [Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom, Category.assoc]
    _ = tXYZ₁.inv ≫ (tXY.inv ▷ B₃) ≫
          (((e₁.inv ⊗ₘ e₂.inv) ⊗ₘ e₃.inv) ≫ (α_ A₁ A₂ A₃).hom ≫
            (e₁.hom ⊗ₘ (e₂.hom ⊗ₘ e₃.hom))) ≫ (B₁ ◁ tYZ.hom) ≫ tXYZ₂.hom := by
        rw [h₁, h₂]; simp only [Category.assoc]
    _ = tXYZ₁.inv ≫ (tXY.inv ▷ B₃) ≫ (α_ B₁ B₂ B₃).hom ≫ (B₁ ◁ tYZ.hom) ≫ tXYZ₂.hom := by
        rw [hmid]

private theorem rel_conj_associator_inv {A₁ A₂ A₃ B₁ B₂ B₃ D₁ D₂ E₁ E₂ : RelCat.{u}}
    (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) (e₃ : A₃ ≅ B₃)
    (tXY : B₁ ⊗ B₂ ≅ D₁) (tYZ : B₂ ⊗ B₃ ≅ D₂)
    (tXYZ₁ : D₁ ⊗ B₃ ≅ E₁) (tXYZ₂ : B₁ ⊗ D₂ ≅ E₂) :
    ((e₁ ⊗ᵢ ((e₂ ⊗ᵢ e₃) ≪≫ tYZ)) ≪≫ tXYZ₂).inv ≫ (α_ A₁ A₂ A₃).inv ≫
        ((((e₁ ⊗ᵢ e₂) ≪≫ tXY) ⊗ᵢ e₃) ≪≫ tXYZ₁).hom =
      tXYZ₂.inv ≫ (B₁ ◁ tYZ.inv) ≫ (α_ B₁ B₂ B₃).inv ≫ (tXY.hom ▷ B₃) ≫ tXYZ₁.hom := by
  have hmid :
      (e₁.inv ⊗ₘ (e₂.inv ⊗ₘ e₃.inv)) ≫ (α_ A₁ A₂ A₃).inv ≫ ((e₁.hom ⊗ₘ e₂.hom) ⊗ₘ e₃.hom) =
        (α_ B₁ B₂ B₃).inv := by
    rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, Iso.inv_hom_id, id_tensorHom_id,
      Category.comp_id]
  have h₁ : (e₁.inv ⊗ₘ ((e₂ ⊗ᵢ e₃) ≪≫ tYZ).inv) =
      (B₁ ◁ tYZ.inv) ≫ (e₁.inv ⊗ₘ (e₂.inv ⊗ₘ e₃.inv)) := by
    rw [Iso.trans_inv, tensorIso_inv, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have h₂ : (((e₁ ⊗ᵢ e₂) ≪≫ tXY).hom ⊗ₘ e₃.hom) =
      ((e₁.hom ⊗ₘ e₂.hom) ⊗ₘ e₃.hom) ≫ (tXY.hom ▷ B₃) := by
    rw [Iso.trans_hom, tensorIso_hom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  calc
    ((e₁ ⊗ᵢ ((e₂ ⊗ᵢ e₃) ≪≫ tYZ)) ≪≫ tXYZ₂).inv ≫ (α_ A₁ A₂ A₃).inv ≫
        ((((e₁ ⊗ᵢ e₂) ≪≫ tXY) ⊗ᵢ e₃) ≪≫ tXYZ₁).hom
      = tXYZ₂.inv ≫ (e₁.inv ⊗ₘ ((e₂ ⊗ᵢ e₃) ≪≫ tYZ).inv) ≫ (α_ A₁ A₂ A₃).inv ≫
          (((e₁ ⊗ᵢ e₂) ≪≫ tXY).hom ⊗ₘ e₃.hom) ≫ tXYZ₁.hom := by
        simp only [Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom, Category.assoc]
    _ = tXYZ₂.inv ≫ (B₁ ◁ tYZ.inv) ≫
          ((e₁.inv ⊗ₘ (e₂.inv ⊗ₘ e₃.inv)) ≫ (α_ A₁ A₂ A₃).inv ≫
            ((e₁.hom ⊗ₘ e₂.hom) ⊗ₘ e₃.hom)) ≫ (tXY.hom ▷ B₃) ≫ tXYZ₁.hom := by
        rw [h₁, h₂]; simp only [Category.assoc]
    _ = tXYZ₂.inv ≫ (B₁ ◁ tYZ.inv) ≫ (α_ B₁ B₂ B₃).inv ≫ (tXY.hom ▷ B₃) ≫ tXYZ₁.hom := by
        rw [hmid]

private theorem rel_conj_leftUnitor_hom {A B U D : RelCat.{u}}
    (uIso : 𝟙_ RelCat.{u} ≅ U) (e : A ≅ B) (t : U ⊗ B ≅ D) :
    ((uIso ⊗ᵢ e) ≪≫ t).inv ≫ (λ_ A).hom ≫ e.hom = t.inv ≫ (uIso.inv ▷ B) ≫ (λ_ B).hom := by
  have h₁ : (uIso.inv ⊗ₘ e.inv) = (uIso.inv ▷ B) ≫ (𝟙 (𝟙_ RelCat.{u}) ⊗ₘ e.inv) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  simp only [Iso.trans_inv, tensorIso_inv, h₁, id_tensorHom, Category.assoc]
  rw [leftUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

private theorem rel_conj_leftUnitor_inv {A B U D : RelCat.{u}}
    (uIso : 𝟙_ RelCat.{u} ≅ U) (e : A ≅ B) (t : U ⊗ B ≅ D) :
    e.inv ≫ (λ_ A).inv ≫ ((uIso ⊗ᵢ e) ≪≫ t).hom = (λ_ B).inv ≫ (uIso.hom ▷ B) ≫ t.hom := by
  have h₁ : (uIso.hom ⊗ₘ e.hom) = (𝟙 (𝟙_ RelCat.{u}) ⊗ₘ e.hom) ≫ (uIso.hom ▷ B) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  simp only [Iso.trans_hom, tensorIso_hom, h₁, id_tensorHom, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
    Category.id_comp]

private theorem rel_conj_rightUnitor_hom {A B U D : RelCat.{u}}
    (uIso : 𝟙_ RelCat.{u} ≅ U) (e : A ≅ B) (t : B ⊗ U ≅ D) :
    ((e ⊗ᵢ uIso) ≪≫ t).inv ≫ (ρ_ A).hom ≫ e.hom = t.inv ≫ (B ◁ uIso.inv) ≫ (ρ_ B).hom := by
  have h₁ : (e.inv ⊗ₘ uIso.inv) = (B ◁ uIso.inv) ≫ (e.inv ⊗ₘ 𝟙 (𝟙_ RelCat.{u})) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  simp only [Iso.trans_inv, tensorIso_inv, h₁, tensorHom_id, Category.assoc]
  rw [rightUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

private theorem rel_conj_rightUnitor_inv {A B U D : RelCat.{u}}
    (uIso : 𝟙_ RelCat.{u} ≅ U) (e : A ≅ B) (t : B ⊗ U ≅ D) :
    e.inv ≫ (ρ_ A).inv ≫ ((e ⊗ᵢ uIso) ≪≫ t).hom = (ρ_ B).inv ≫ (B ◁ uIso.hom) ≫ t.hom := by
  have h₁ : (e.hom ⊗ₘ uIso.hom) = (e.hom ⊗ₘ 𝟙 (𝟙_ RelCat.{u})) ≫ (B ◁ uIso.hom) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  simp only [Iso.trans_hom, tensorIso_hom, h₁, tensorHom_id, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]

private theorem rel_conj_braiding_hom {A₁ A₂ B₁ B₂ D₁ D₂ : RelCat.{u}}
    (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) (t₁ : B₁ ⊗ B₂ ≅ D₁) (t₂ : B₂ ⊗ B₁ ≅ D₂) :
    ((e₁ ⊗ᵢ e₂) ≪≫ t₁).inv ≫ (β_ A₁ A₂).hom ≫ ((e₂ ⊗ᵢ e₁) ≪≫ t₂).hom =
      t₁.inv ≫ (β_ B₁ B₂).hom ≫ t₂.hom := by
  have hmid : (e₁.inv ⊗ₘ e₂.inv) ≫ (β_ A₁ A₂).hom ≫ (e₂.hom ⊗ₘ e₁.hom) = (β_ B₁ B₂).hom := by
    rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom,
      Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, Category.comp_id]
  calc
    ((e₁ ⊗ᵢ e₂) ≪≫ t₁).inv ≫ (β_ A₁ A₂).hom ≫ ((e₂ ⊗ᵢ e₁) ≪≫ t₂).hom
      = t₁.inv ≫ ((e₁.inv ⊗ₘ e₂.inv) ≫ (β_ A₁ A₂).hom ≫ (e₂.hom ⊗ₘ e₁.hom)) ≫ t₂.hom := by
        simp only [Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom, Category.assoc]
    _ = t₁.inv ≫ (β_ B₁ B₂).hom ≫ t₂.hom := by rw [hmid]

/-- Stability of `concreteRelHomProp P SigmaObj` under monoidal structure and braidings. -/
instance instBraidedConcreteRelHomProp (P : MorphismProperty (Type u))
    [P.IsStableUnderBraiding] (SigmaObj : ObjectProperty (Type u)) [SigmaObj.IsMonoidal] :
    (concreteRelHomProp P SigmaObj).IsStableUnderBraiding where
  toIsMonoidal :=
    { id_mem := fun X => by
        dsimp [concreteRelHomProp]
        rw [Category.id_comp, Iso.inv_hom_id]
        exact IsPossibleTask.id _ _
      comp_mem := fun {X Y Z} f g hf hg => by
        dsimp [concreteRelHomProp] at hf hg
        change IsPossibleTask _ _ _
          ((concreteObjRelIso P SigmaObj X).inv ≫ (f.hom ≫ g.hom) ≫
            (concreteObjRelIso P SigmaObj Z).hom)
        have hcomp :
            ((concreteObjRelIso P SigmaObj X).inv ≫ f.hom ≫ (concreteObjRelIso P SigmaObj Y).hom) ≫
              ((concreteObjRelIso P SigmaObj Y).inv ≫ g.hom ≫
                (concreteObjRelIso P SigmaObj Z).hom) =
              (concreteObjRelIso P SigmaObj X).inv ≫ (f.hom ≫ g.hom) ≫
                (concreteObjRelIso P SigmaObj Z).hom := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
        exact hcomp ▸ hf.comp hg
      whiskerLeft := fun X {Y₁ Y₂} g hg => by
        dsimp [concreteRelHomProp] at hg
        change IsPossibleTask _ (toConcreteSubstrate P SigmaObj X ⊗
            toConcreteSubstrate P SigmaObj Y₁)
          (toConcreteSubstrate P SigmaObj X ⊗ toConcreteSubstrate P SigmaObj Y₂)
          ((concreteObjRelIso P SigmaObj (X ⊗ Y₁)).inv ≫ (X.obj ◁ g.hom) ≫
            (concreteObjRelIso P SigmaObj (X ⊗ Y₂)).hom)
        rw [concreteObjRelIso_tensor P SigmaObj X Y₁, concreteObjRelIso_tensor P SigmaObj X Y₂,
          rel_conj_whiskerLeft]
        exact (IsPossibleTask.id _ _).tensor hg
      whiskerRight := fun {X₁ X₂} f hf Y => by
        dsimp [concreteRelHomProp] at hf
        change IsPossibleTask _ (toConcreteSubstrate P SigmaObj X₁ ⊗
            toConcreteSubstrate P SigmaObj Y)
          (toConcreteSubstrate P SigmaObj X₂ ⊗ toConcreteSubstrate P SigmaObj Y)
          ((concreteObjRelIso P SigmaObj (X₁ ⊗ Y)).inv ≫ (f.hom ▷ Y.obj) ≫
            (concreteObjRelIso P SigmaObj (X₂ ⊗ Y)).hom)
        rw [concreteObjRelIso_tensor P SigmaObj X₁ Y, concreteObjRelIso_tensor P SigmaObj X₂ Y,
          rel_conj_whiskerRight]
        exact hf.tensor (IsPossibleTask.id _ _) }
  associator_hom_mem X Y Z := by
    let S := concreteChoiceOfSubstrates P SigmaObj
    let HX := toConcreteSubstrate P SigmaObj X
    let HY := toConcreteSubstrate P SigmaObj Y
    let HZ := toConcreteSubstrate P SigmaObj Z
    have heq :
        (concreteObjRelIso P SigmaObj ((X ⊗ Y) ⊗ Z)).inv ≫ (α_ X.obj Y.obj Z.obj).hom ≫
            (concreteObjRelIso P SigmaObj (X ⊗ (Y ⊗ Z))).hom =
          (S.tensorStateRelIso (HX ⊗ HY) HZ).inv ≫ ((S.tensorStateRelIso HX HY).inv ▷ _) ≫
            (α_ _ _ _).hom ≫ (_ ◁ (S.tensorStateRelIso HY HZ).hom) ≫
              (S.tensorStateRelIso HX (HY ⊗ HZ)).hom := by
      rw [concreteObjRelIso_tensor P SigmaObj (X ⊗ Y) Z, concreteObjRelIso_tensor P SigmaObj X Y,
        concreteObjRelIso_tensor P SigmaObj X (Y ⊗ Z), concreteObjRelIso_tensor P SigmaObj Y Z]
      exact rel_conj_associator_hom _ _ _ _ _ _ _
    exact (congrArg (IsPossibleTask S ((HX ⊗ HY) ⊗ HZ) (HX ⊗ (HY ⊗ HZ))) heq).mpr
      (IsPossibleTask.associator_hom S HX HY HZ)
  associator_inv_mem X Y Z := by
    let S := concreteChoiceOfSubstrates P SigmaObj
    let HX := toConcreteSubstrate P SigmaObj X
    let HY := toConcreteSubstrate P SigmaObj Y
    let HZ := toConcreteSubstrate P SigmaObj Z
    have heq :
        (concreteObjRelIso P SigmaObj (X ⊗ (Y ⊗ Z))).inv ≫ (α_ X.obj Y.obj Z.obj).inv ≫
            (concreteObjRelIso P SigmaObj ((X ⊗ Y) ⊗ Z)).hom =
          (S.tensorStateRelIso HX (HY ⊗ HZ)).inv ≫ (_ ◁ (S.tensorStateRelIso HY HZ).inv) ≫
            (α_ _ _ _).inv ≫ ((S.tensorStateRelIso HX HY).hom ▷ _) ≫
              (S.tensorStateRelIso (HX ⊗ HY) HZ).hom := by
      rw [concreteObjRelIso_tensor P SigmaObj X (Y ⊗ Z), concreteObjRelIso_tensor P SigmaObj Y Z,
        concreteObjRelIso_tensor P SigmaObj (X ⊗ Y) Z, concreteObjRelIso_tensor P SigmaObj X Y]
      exact rel_conj_associator_inv _ _ _ _ _ _ _
    exact (congrArg (IsPossibleTask S (HX ⊗ (HY ⊗ HZ)) ((HX ⊗ HY) ⊗ HZ)) heq).mpr
      (IsPossibleTask.associator_inv S HX HY HZ)
  leftUnitor_hom_mem X := by
    let S := concreteChoiceOfSubstrates P SigmaObj
    let HX := toConcreteSubstrate P SigmaObj X
    have heq :
        (concreteObjRelIso P SigmaObj (𝟙_ _ ⊗ X)).inv ≫ (λ_ X.obj).hom ≫
            (concreteObjRelIso P SigmaObj X).hom =
          (S.tensorStateRelIso (𝟙_ _) HX).inv ≫ (S.unitStateRelIso.inv ▷ _) ≫ (λ_ _).hom := by
      rw [concreteObjRelIso_tensor P SigmaObj (𝟙_ _) X, concreteObjRelIso_unit P SigmaObj]
      exact rel_conj_leftUnitor_hom _ _ _
    exact (congrArg (IsPossibleTask S (𝟙_ _ ⊗ HX) HX) heq).mpr (IsPossibleTask.leftUnitor_hom S HX)
  leftUnitor_inv_mem X := by
    let S := concreteChoiceOfSubstrates P SigmaObj
    let HX := toConcreteSubstrate P SigmaObj X
    have heq :
        (concreteObjRelIso P SigmaObj X).inv ≫ (λ_ X.obj).inv ≫
            (concreteObjRelIso P SigmaObj (𝟙_ _ ⊗ X)).hom =
          (λ_ _).inv ≫ (S.unitStateRelIso.hom ▷ _) ≫ (S.tensorStateRelIso (𝟙_ _) HX).hom := by
      rw [concreteObjRelIso_tensor P SigmaObj (𝟙_ _) X, concreteObjRelIso_unit P SigmaObj]
      exact rel_conj_leftUnitor_inv _ _ _
    exact (congrArg (IsPossibleTask S HX (𝟙_ _ ⊗ HX)) heq).mpr (IsPossibleTask.leftUnitor_inv S HX)
  rightUnitor_hom_mem X := by
    let S := concreteChoiceOfSubstrates P SigmaObj
    let HX := toConcreteSubstrate P SigmaObj X
    have heq :
        (concreteObjRelIso P SigmaObj (X ⊗ 𝟙_ _)).inv ≫ (ρ_ X.obj).hom ≫
            (concreteObjRelIso P SigmaObj X).hom =
          (S.tensorStateRelIso HX (𝟙_ _)).inv ≫ (_ ◁ S.unitStateRelIso.inv) ≫ (ρ_ _).hom := by
      rw [concreteObjRelIso_tensor P SigmaObj X (𝟙_ _), concreteObjRelIso_unit P SigmaObj]
      exact rel_conj_rightUnitor_hom _ _ _
    exact (congrArg (IsPossibleTask S (HX ⊗ 𝟙_ _) HX) heq).mpr (IsPossibleTask.rightUnitor_hom S HX)
  rightUnitor_inv_mem X := by
    let S := concreteChoiceOfSubstrates P SigmaObj
    let HX := toConcreteSubstrate P SigmaObj X
    have heq :
        (concreteObjRelIso P SigmaObj X).inv ≫ (ρ_ X.obj).inv ≫
            (concreteObjRelIso P SigmaObj (X ⊗ 𝟙_ _)).hom =
          (ρ_ _).inv ≫ (_ ◁ S.unitStateRelIso.hom) ≫ (S.tensorStateRelIso HX (𝟙_ _)).hom := by
      rw [concreteObjRelIso_tensor P SigmaObj X (𝟙_ _), concreteObjRelIso_unit P SigmaObj]
      exact rel_conj_rightUnitor_inv _ _ _
    exact (congrArg (IsPossibleTask S HX (HX ⊗ 𝟙_ _)) heq).mpr (IsPossibleTask.rightUnitor_inv S HX)
  braiding_hom_mem X Y := by
    change IsPossibleTask _ (toConcreteSubstrate P SigmaObj X ⊗ toConcreteSubstrate P SigmaObj Y)
      (toConcreteSubstrate P SigmaObj Y ⊗ toConcreteSubstrate P SigmaObj X)
      ((concreteObjRelIso P SigmaObj (X ⊗ Y)).inv ≫ (β_ X.obj Y.obj).hom ≫
        (concreteObjRelIso P SigmaObj (Y ⊗ X)).hom)
    rw [concreteObjRelIso_tensor P SigmaObj X Y, concreteObjRelIso_tensor P SigmaObj Y X,
      rel_conj_braiding_hom]
    exact IsPossibleTask.braiding _ _ _
  braiding_inv_mem X Y := by
    rw [show (β_ X Y).inv = (β_ Y X).hom from
      (SymmetricCategory.braiding_swap_eq_inv_braiding X Y).symm]
    change IsPossibleTask _ (toConcreteSubstrate P SigmaObj Y ⊗ toConcreteSubstrate P SigmaObj X)
      (toConcreteSubstrate P SigmaObj X ⊗ toConcreteSubstrate P SigmaObj Y)
      ((concreteObjRelIso P SigmaObj (Y ⊗ X)).inv ≫ (β_ Y.obj X.obj).hom ≫
        (concreteObjRelIso P SigmaObj (X ⊗ Y)).hom)
    rw [concreteObjRelIso_tensor P SigmaObj Y X, concreteObjRelIso_tensor P SigmaObj X Y,
      rel_conj_braiding_hom]
    exact IsPossibleTask.braiding _ _ _

/-- Bundled symmetric monoidal subcategory `RelSubSMC.{u}` of `RelCat.{u}` consisting of possible
tasks for the concrete process theory `WideSubcategory P` and substrate predicate `SigmaObj`. -/
@[expose] def possibleTasksRelSubSMC (P : MorphismProperty (Type u)) [P.IsStableUnderBraiding]
    (SigmaObj : ObjectProperty (Type u)) [SigmaObj.IsMonoidal] : RelSubSMC.{u} where
  objProp := concreteRelObjProp P SigmaObj
  objMonoidal := instIsMonoidalConcreteRelObjProp P SigmaObj
  homProp := concreteRelHomProp P SigmaObj
  homBraided := instBraidedConcreteRelHomProp P SigmaObj

@[simp] theorem possibleTasksRelSubSMC_objProp_iff (P : MorphismProperty (Type u))
    [P.IsStableUnderBraiding] (SigmaObj : ObjectProperty (Type u)) [SigmaObj.IsMonoidal]
    (X : RelCat.{u}) :
    (possibleTasksRelSubSMC P SigmaObj).objProp X ↔
      SigmaObj (asType X) ∧ ∀ x : asType X, P (TypeCat.ofHom fun _ : PUnit.{u + 1} => x) :=
  Iff.rfl

@[simp] theorem possibleTasksRelSubSMC_homProp_iff (P : MorphismProperty (Type u))
    [P.IsStableUnderBraiding] (SigmaObj : ObjectProperty (Type u)) [SigmaObj.IsMonoidal]
    {X Y : (possibleTasksRelSubSMC P SigmaObj).objProp.FullSubcategory} (A : X ⟶ Y) :
    (possibleTasksRelSubSMC P SigmaObj).homProp A ↔
      IsPossibleTask (concreteChoiceOfSubstrates P SigmaObj)
        (toConcreteSubstrate P SigmaObj X) (toConcreteSubstrate P SigmaObj Y)
        ((concreteObjRelIso P SigmaObj X).inv ≫ A.hom ≫ (concreteObjRelIso P SigmaObj Y).hom) :=
  Iff.rfl

end ConcreteProcessTheory

end Papers.arxiv_2401_05364
