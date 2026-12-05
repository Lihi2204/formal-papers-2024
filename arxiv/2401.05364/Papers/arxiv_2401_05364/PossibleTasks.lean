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
public import Mathlib.Logic.Equiv.Set

/-!
# Substrates, Task-Inducing Processes, and Possible Tasks

This module formalizes choices of substrates, task-inducing processes, and possible tasks from
Section 3 (Definitions 3.1–3.3 and Proposition 3.4) of Gogioso, Wang-Maścianica, Waseem, Scandolo,
and Coecke, *Constructor Theory as Process Theory* (`arXiv:2401.05364v1`, lines 358–446), under
standard Lean axioms.

The categorical packaging of `PossibleTaskCat` and the `RelSubSMC` specialization to concrete
set-based process theories live in `Papers.arxiv_2401_05364.PossibleTaskCategories`.

## Main declarations

* `ProcessState`, `applyProcess`, `tensorState`: states `𝟙_ C ⟶ H` in a monoidal category `C`,
  action of processes on states, and parallel composition via `(λ_ (𝟙_ C)).inv ≫ (ρ ⊗ₘ σ)`,
  together with functoriality, braiding, associator, and unitor coherence laws.
* `ChoiceOfSubstrates`, `ChoiceOfSubstrates.Substrate`, `ChoiceOfSubstrates.StateType`,
  `ChoiceOfSubstrates.stateObj`, `ChoiceOfSubstrates.unitStateEquiv`,
  `ChoiceOfSubstrates.tensorStateEquiv`, `ChoiceOfSubstrates.unitStateRelIso`,
  `ChoiceOfSubstrates.tensorStateRelIso`: choices of substrates `(C, Σ, Γ)` in an arbitrary
  symmetric monoidal category `C` and canonical product equivalences and `RelCat` isomorphisms on
  substrate state spaces.
* `IsTaskInducing`, `inducedTask`, `inducedTensorTask`: task-inducing processes (`∀ ρ ∈ Γ_H,
  ρ ≫ f ∈ Γ_K`), closure under symmetric monoidal operations, and the induced functional tasks
  `⌊f⌋` on single and composite substrate state spaces.
* `RealizesTaskWithConstructor`, `PreservesConstructorAttr`, `IsPossibleTask`: diagrammatic
  `RelCat` definitions of constructor-mediated task realization and constructor attribute
  preservation, their equivalence with statewise characterizations
  (`realizesTaskWithConstructor_iff`, `preservesConstructorAttr_iff`,
  `isPossibleTask_iff_statewise`), and unconditional closure under all symmetric monoidal
  operations (`IsPossibleTask.of_isTaskInducing`, `IsPossibleTask.id`, `IsPossibleTask.braiding`,
  `IsPossibleTask.associator_hom`, `IsPossibleTask.associator_inv`,
  `IsPossibleTask.leftUnitor_hom`, `IsPossibleTask.leftUnitor_inv`,
  `IsPossibleTask.rightUnitor_hom`, `IsPossibleTask.rightUnitor_inv`, `IsPossibleTask.comp`,
  `IsPossibleTask.tensor`).

## Source correspondence

* Section 3, Definition 3.1 (lines 362–370): `ProcessState`, `tensorState`, `ChoiceOfSubstrates`,
  `ChoiceOfSubstrates.unitStateEquiv`, `ChoiceOfSubstrates.tensorStateEquiv`,
  `ChoiceOfSubstrates.unitStateRelIso`, and `ChoiceOfSubstrates.tensorStateRelIso`.
* Section 3, Definition 3.2 (lines 374–384): `applyProcess`, `IsTaskInducing`, `inducedTask`, and
  `inducedTensorTask`.
* Section 3, Definition 3.3 (lines 386–423): `RealizesTaskWithConstructor` (`\tikzfig{def28}`,
  lines 397–409), `PreservesConstructorAttr` (`\tikzfig{def282}`, lines 411–420),
  `realizesTaskWithConstructor_iff`, `preservesConstructorAttr_iff`, `IsPossibleTask`, and
  `isPossibleTask_iff_statewise`.
* Section 3, Proposition 3.4 (lines 427–445, closure laws): `IsPossibleTask.id`
  (`\tikzfig{idtask}`), `IsPossibleTask.braiding` (`\tikzfig{swaptask}`), `IsPossibleTask.comp`
  (`\tikzfig{seqtaskcomp}`), and `IsPossibleTask.tensor` (`\tikzfig{partaskcomp}`).

## Formalization Notes

None in Section 3.
-/

public section

namespace Papers.arxiv_2401_05364

open CategoryTheory MonoidalCategory

universe v u

/-! ### Process States and Parallel Composition of States -/

/-- A state of an object `H` in a monoidal category `C` is a morphism `𝟙_ C ⟶ H` from the
monoidal unit. -/
abbrev ProcessState (C : Type u) [Category.{v} C] [MonoidalCategory C] (H : C) : Type v :=
  𝟙_ C ⟶ H

/-- Action of a process `f : H ⟶ K` on a state `ρ : ProcessState C H` by diagram-order
post-composition `ρ ≫ f`. -/
def applyProcess {C : Type u} [Category.{v} C] [MonoidalCategory C] {H K : C}
    (f : H ⟶ K) (ρ : ProcessState C H) : ProcessState C K := ρ ≫ f

theorem applyProcess_def {C : Type u} [Category.{v} C] [MonoidalCategory C] {H K : C}
    (f : H ⟶ K) (ρ : ProcessState C H) : applyProcess f ρ = ρ ≫ f := by rfl

@[simp] theorem applyProcess_id {C : Type u} [Category.{v} C] [MonoidalCategory C] {H : C}
    (ρ : ProcessState C H) : applyProcess (𝟙 H) ρ = ρ := Category.comp_id ρ

@[simp] theorem applyProcess_comp {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {H K L : C} (f : H ⟶ K) (g : K ⟶ L) (ρ : ProcessState C H) :
    applyProcess (f ≫ g) ρ = applyProcess g (applyProcess f ρ) := (Category.assoc ρ f g).symm

/-- Parallel composition of states `ρ : ProcessState C H` and `σ : ProcessState C K` in a monoidal
category `C`, given by `(λ_ (𝟙_ C)).inv ≫ (ρ ⊗ₘ σ) : 𝟙_ C ⟶ H ⊗ K`. -/
@[expose] def tensorState {C : Type u} [Category.{v} C] [MonoidalCategory C] {H K : C}
    (ρ : ProcessState C H) (σ : ProcessState C K) : ProcessState C (H ⊗ K) :=
  (λ_ (𝟙_ C)).inv ≫ (ρ ⊗ₘ σ)

theorem tensorState_def {C : Type u} [Category.{v} C] [MonoidalCategory C] {H K : C}
    (ρ : ProcessState C H) (σ : ProcessState C K) :
    tensorState ρ σ = (λ_ (𝟙_ C)).inv ≫ (ρ ⊗ₘ σ) := by rfl

/-- Parallel composition of states commutes with parallel composition of processes. -/
@[reassoc] theorem tensorState_comp_tensorHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {H₁ H₂ K₁ K₂ : C} (ρ : ProcessState C H₁) (σ : ProcessState C H₂)
    (f : H₁ ⟶ K₁) (g : H₂ ⟶ K₂) :
    tensorState ρ σ ≫ (f ⊗ₘ g) = tensorState (ρ ≫ f) (σ ≫ g) := by
  rw [tensorState, tensorState, Category.assoc, tensorHom_comp_tensorHom]

/-- Post-composing a product state `tensorState ρ σ` with the braiding swaps its factors. -/
@[reassoc] theorem tensorState_braiding {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {H K : C} (ρ : ProcessState C H) (σ : ProcessState C K) :
    tensorState ρ σ ≫ (β_ H K).hom = tensorState σ ρ := by
  have hunit : (ρ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv := by monoidal
  rw [tensorState, tensorState, Category.assoc, BraidedCategory.braiding_naturality,
    ← Category.assoc, leftUnitor_inv_braiding, hunit]

/-- Associativity of `tensorState` under the forward associator `(α_ H K L).hom`. -/
@[reassoc] theorem tensorState_associator_hom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {H K L : C} (ρ : ProcessState C H) (σ : ProcessState C K) (τ : ProcessState C L) :
    tensorState (tensorState ρ σ) τ ≫ (α_ H K L).hom = tensorState ρ (tensorState σ τ) := by
  have hunit : (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) := by monoidal
  have hleft : ((λ_ (𝟙_ C)).inv ≫ (ρ ⊗ₘ σ)) ⊗ₘ τ = ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ ((ρ ⊗ₘ σ) ⊗ₘ τ) := by
    conv_lhs => rw [← Category.id_comp τ]
    rw [← tensorHom_comp_tensorHom, tensorHom_id]
  have hright : ρ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (σ ⊗ₘ τ)) = (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) ≫ (ρ ⊗ₘ (σ ⊗ₘ τ)) := by
    conv_lhs => rw [← Category.id_comp ρ]
    rw [← tensorHom_comp_tensorHom, id_tensorHom]
  calc tensorState (tensorState ρ σ) τ ≫ (α_ H K L).hom
      = ((λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom) ≫
          (ρ ⊗ₘ (σ ⊗ₘ τ)) := by
        simp only [tensorState, hleft, Category.assoc, associator_naturality]
    _ = tensorState ρ (tensorState σ τ) := by
        rw [hunit, Category.assoc, ← hright, tensorState, tensorState]

/-- Associativity of `tensorState` under the inverse associator `(α_ H K L).inv`. -/
@[reassoc] theorem tensorState_associator_inv {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {H K L : C} (ρ : ProcessState C H) (σ : ProcessState C K) (τ : ProcessState C L) :
    tensorState ρ (tensorState σ τ) ≫ (α_ H K L).inv = tensorState (tensorState ρ σ) τ := by
  rw [← tensorState_associator_hom ρ σ τ, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Left unitality of `tensorState` with the unit state `𝟙 (𝟙_ C)`. -/
@[simp, reassoc] theorem tensorState_id_left {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {H : C} (ρ : ProcessState C H) : tensorState (𝟙 (𝟙_ C)) ρ ≫ (λ_ H).hom = ρ := by
  rw [tensorState, Category.assoc, id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- Right unitality of `tensorState` with the unit state `𝟙 (𝟙_ C)`. -/
@[simp, reassoc] theorem tensorState_id_right {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {H : C} (ρ : ProcessState C H) : tensorState ρ (𝟙 (𝟙_ C)) ≫ (ρ_ H).hom = ρ := by
  have hunit : (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by monoidal
  rw [tensorState, Category.assoc, tensorHom_id, rightUnitor_naturality, ← Category.assoc,
    hunit, Category.id_comp]

/-- Post-composing a state `ρ` with `(λ_ H).inv` produces `tensorState (𝟙 (𝟙_ C)) ρ`. -/
theorem comp_leftUnitor_inv_eq_tensorState {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {H : C} (ρ : ProcessState C H) : ρ ≫ (λ_ H).inv = tensorState (𝟙 (𝟙_ C)) ρ := by
  conv_lhs => rw [← tensorState_id_left ρ]
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Post-composing a state `ρ` with `(ρ_ H).inv` produces `tensorState ρ (𝟙 (𝟙_ C))`. -/
theorem comp_rightUnitor_inv_eq_tensorState {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {H : C} (ρ : ProcessState C H) : ρ ≫ (ρ_ H).inv = tensorState ρ (𝟙 (𝟙_ C)) := by
  conv_lhs => rw [← tensorState_id_right ρ]
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-! ### Choice of Substrates -/

/-- A choice of substrates `(C, Σ, Γ)` in a symmetric monoidal category `C` consists of a monoidal
collection `substrates` of objects (`I ∈ Σ` and `H ⊗ K ∈ Σ`) together with a family `stateSet` of
distinguished state sets `Γ_H ⊆ ProcessState C H.obj` satisfying `Γ_I = {𝟙 (𝟙_ C)}` and
bijectively identifying `Γ_{H ⊗ K}` with `Γ_H × Γ_K` under `tensorState`. -/
structure ChoiceOfSubstrates (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] where
  /-- Predicate `Σ` selecting the substrates among the objects of `C`. -/
  substrates : ObjectProperty C
  /-- Closure of `substrates` under the monoidal unit and tensor product. -/
  substratesMonoidal : substrates.IsMonoidal
  /-- Distinguished set `Γ_H` of substrate states for each substrate `H`. -/
  stateSet : ∀ (H : substrates.FullSubcategory), Set (ProcessState C H.obj)
  /-- The state set of the unit substrate consists solely of the identity on `𝟙_ C`. -/
  stateSet_unit : stateSet (𝟙_ substrates.FullSubcategory) = {𝟙 (𝟙_ C)}
  /-- The state set of `H ⊗ K` is the image of `stateSet H ×ˢ stateSet K` under `tensorState`. -/
  stateSet_tensor : ∀ (H K : substrates.FullSubcategory),
    stateSet (H ⊗ K) = Set.image2 tensorState (stateSet H) (stateSet K)
  /-- `tensorState` is injective on `stateSet H ×ˢ stateSet K`, giving `Γ_{H ⊗ K} ≃ Γ_H × Γ_K`. -/
  tensorState_injOn : ∀ (H K : substrates.FullSubcategory),
    Set.InjOn (fun p : ProcessState C H.obj × ProcessState C K.obj => tensorState p.1 p.2)
      (stateSet H ×ˢ stateSet K)

attribute [instance] ChoiceOfSubstrates.substratesMonoidal

namespace ChoiceOfSubstrates

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (S : ChoiceOfSubstrates C)

/-- The full symmetric monoidal subcategory of substrates `Σ` in `C`. -/
abbrev Substrate : Type u := S.substrates.FullSubcategory

/-- The type `↥(S.stateSet H)` of substrate states of `H : S.Substrate`. -/
abbrev StateType (H : S.Substrate) : Type v := ↥(S.stateSet H)

/-- The object of `RelCat.{v}` representing the state space `Γ_H` of a substrate `H`. -/
abbrev stateObj (H : S.Substrate) : RelCat.{v} := ofType (S.StateType H)

theorem mem_stateSet_unit_iff (ρ : ProcessState C (𝟙_ S.Substrate).obj) :
    ρ ∈ S.stateSet (𝟙_ S.Substrate) ↔ ρ = 𝟙 (𝟙_ C) := by
  rw [S.stateSet_unit, Set.mem_singleton_iff]

theorem id_mem_stateSet_unit : (𝟙 (𝟙_ C) : ProcessState C (𝟙_ S.Substrate).obj) ∈
    S.stateSet (𝟙_ S.Substrate) := (S.mem_stateSet_unit_iff _).mpr rfl

theorem tensorState_mem_stateSet {H K : S.Substrate} {ρ : ProcessState C H.obj}
    {σ : ProcessState C K.obj} (hρ : ρ ∈ S.stateSet H) (hσ : σ ∈ S.stateSet K) :
    tensorState ρ σ ∈ S.stateSet (H ⊗ K) := S.stateSet_tensor H K ▸ Set.mem_image2_of_mem hρ hσ

theorem mem_stateSet_tensor_iff {H K : S.Substrate} (τ : ProcessState C (H ⊗ K).obj) :
    τ ∈ S.stateSet (H ⊗ K) ↔
      ∃ ρ ∈ S.stateSet H, ∃ σ ∈ S.stateSet K, tensorState ρ σ = τ := by
  rw [S.stateSet_tensor, Set.mem_image2]

theorem tensorState_inj_of_mem {H K : S.Substrate}
    {ρ₁ ρ₂ : ProcessState C H.obj} {σ₁ σ₂ : ProcessState C K.obj}
    (hρ₁ : ρ₁ ∈ S.stateSet H) (hσ₁ : σ₁ ∈ S.stateSet K)
    (hρ₂ : ρ₂ ∈ S.stateSet H) (hσ₂ : σ₂ ∈ S.stateSet K)
    (heq : tensorState ρ₁ σ₁ = tensorState ρ₂ σ₂) : ρ₁ = ρ₂ ∧ σ₁ = σ₂ :=
  Prod.ext_iff.mp (S.tensorState_injOn H K (x₁ := (ρ₁, σ₁)) (x₂ := (ρ₂, σ₂))
    ⟨hρ₁, hσ₁⟩ ⟨hρ₂, hσ₂⟩ heq)

/-- Canonical equivalence `PUnit.{v + 1} ≃ Γ_I` witnessing `Γ_I = 1`. -/
@[expose] def unitStateEquiv : PUnit.{v + 1} ≃ S.StateType (𝟙_ S.Substrate) where
  toFun _ := ⟨𝟙 (𝟙_ C), S.id_mem_stateSet_unit⟩
  invFun _ := PUnit.unit
  left_inv u := Subsingleton.elim _ u
  right_inv ρ := Subtype.ext ((S.mem_stateSet_unit_iff ρ.1).mp ρ.2).symm

@[simp] theorem unitStateEquiv_apply_coe (u : PUnit.{v + 1}) :
    (S.unitStateEquiv u).1 = 𝟙 (𝟙_ C) := by rfl

@[simp] theorem unitStateEquiv_symm_apply (ρ : S.StateType (𝟙_ S.Substrate)) :
    S.unitStateEquiv.symm ρ = PUnit.unit := by rfl

theorem coe_unit_state_eq (ρ : S.StateType (𝟙_ S.Substrate)) : ρ.1 = 𝟙 (𝟙_ C) :=
  (S.mem_stateSet_unit_iff ρ.1).mp ρ.2

private theorem tensorState_bijOn (H K : S.Substrate) :
    Set.BijOn (fun p : ProcessState C H.obj × ProcessState C K.obj => tensorState p.1 p.2)
      (S.stateSet H ×ˢ S.stateSet K) (S.stateSet (H ⊗ K)) :=
  ⟨fun ⟨_, _⟩ ⟨hρ, hσ⟩ => S.tensorState_mem_stateSet hρ hσ, S.tensorState_injOn H K,
   fun τ hτ => let ⟨ρ, hρ, σ, hσ, h⟩ := (S.mem_stateSet_tensor_iff τ).mp hτ
     ⟨(ρ, σ), ⟨hρ, hσ⟩, h⟩⟩

/-- Canonical equivalence `Γ_H × Γ_K ≃ Γ_{H ⊗ K}` induced by `tensorState`. -/
noncomputable def tensorStateEquiv (H K : S.Substrate) :
    S.StateType H × S.StateType K ≃ S.StateType (H ⊗ K) :=
  (Equiv.Set.prod (S.stateSet H) (S.stateSet K)).symm.trans (S.tensorState_bijOn H K).equiv

@[simp] theorem tensorStateEquiv_apply_coe (H K : S.Substrate)
    (p : S.StateType H × S.StateType K) :
    (S.tensorStateEquiv H K p).1 = tensorState p.1.1 p.2.1 := by rfl

@[simp] theorem tensorStateEquiv_symm_eq_iff (H K : S.Substrate)
    (s : S.StateType (H ⊗ K)) (ρ : S.StateType H) (σ : S.StateType K) :
    (S.tensorStateEquiv H K).symm s = (ρ, σ) ↔ s.1 = tensorState ρ.1 σ.1 := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, tensorStateEquiv_apply_coe]

theorem tensorState_coe_inj {H K : S.Substrate} {p q : S.StateType H × S.StateType K} :
    tensorState p.1.1 p.2.1 = tensorState q.1.1 q.2.1 ↔ p = q := by
  rw [← S.tensorStateEquiv_apply_coe H K p, ← S.tensorStateEquiv_apply_coe H K q,
    ← Subtype.ext_iff, (S.tensorStateEquiv H K).injective.eq_iff]

/-- Canonical isomorphism `𝟙_ RelCat.{v} ≅ S.stateObj (𝟙_ S.Substrate)` in `RelCat.{v}`. -/
@[expose] def unitStateRelIso : 𝟙_ RelCat.{v} ≅ S.stateObj (𝟙_ S.Substrate) :=
  RelCat.graphFunctor.mapIso S.unitStateEquiv.toIso

@[simp, grind =] theorem mem_unitStateRelIso_hom_rel (u : PUnit.{v + 1})
    (ρ : S.StateType (𝟙_ S.Substrate)) :
    (u, ρ) ∈ S.unitStateRelIso.hom.rel ↔ ρ.1 = 𝟙 (𝟙_ C) := by
  change S.unitStateEquiv u = ρ ↔ _
  exact ⟨fun h => h ▸ rfl, fun h => Subtype.ext h.symm⟩

@[simp] theorem mem_unitStateRelIso_inv_rel (ρ : S.StateType (𝟙_ S.Substrate))
    (u : PUnit.{v + 1}) : (ρ, u) ∈ S.unitStateRelIso.inv.rel :=
  Subsingleton.elim PUnit.unit u

/-- Canonical isomorphism `S.stateObj H ⊗ S.stateObj K ≅ S.stateObj (H ⊗ K)` in `RelCat.{v}`. -/
noncomputable def tensorStateRelIso (H K : S.Substrate) :
    S.stateObj H ⊗ S.stateObj K ≅ S.stateObj (H ⊗ K) :=
  RelCat.graphFunctor.mapIso (S.tensorStateEquiv H K).toIso

@[simp, grind =] theorem mem_tensorStateRelIso_hom_rel (H K : S.Substrate)
    (p : S.StateType H × S.StateType K) (s : S.StateType (H ⊗ K)) :
    (p, s) ∈ (S.tensorStateRelIso H K).hom.rel ↔ tensorState p.1.1 p.2.1 = s.1 := by
  change S.tensorStateEquiv H K p = s ↔ _
  rw [Subtype.ext_iff, tensorStateEquiv_apply_coe]

@[simp, grind =] theorem mem_tensorStateRelIso_inv_rel (H K : S.Substrate)
    (s : S.StateType (H ⊗ K)) (p : S.StateType H × S.StateType K) :
    (s, p) ∈ (S.tensorStateRelIso H K).inv.rel ↔ s.1 = tensorState p.1.1 p.2.1 := by
  change (S.tensorStateEquiv H K).symm s = p ↔ _
  exact S.tensorStateEquiv_symm_eq_iff H K s p.1 p.2

end General

end ChoiceOfSubstrates

/-! ### Task-Inducing Processes and Induced Tasks -/

section TaskInducing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (S : ChoiceOfSubstrates C)

/-- A process `f : H.obj ⟶ K.obj` between substrates `H, K` is *task-inducing* if post-composition
with `f` maps every state in `S.stateSet H` into `S.stateSet K`. -/
def IsTaskInducing (H K : S.Substrate) (f : H.obj ⟶ K.obj) : Prop :=
  ∀ ρ ∈ S.stateSet H, ρ ≫ f ∈ S.stateSet K

theorem isTaskInducing_def (H K : S.Substrate) (f : H.obj ⟶ K.obj) :
    IsTaskInducing S H K f ↔ ∀ ρ ∈ S.stateSet H, ρ ≫ f ∈ S.stateSet K := Iff.rfl

theorem IsTaskInducing.id (H : S.Substrate) : IsTaskInducing S H H (𝟙 H.obj) :=
  fun ρ hρ => by simpa using hρ

theorem IsTaskInducing.comp {H K L : S.Substrate} {f : H.obj ⟶ K.obj} {g : K.obj ⟶ L.obj}
    (hf : IsTaskInducing S H K f) (hg : IsTaskInducing S K L g) :
    IsTaskInducing S H L (f ≫ g) :=
  fun ρ hρ => Category.assoc ρ f g ▸ hg (ρ ≫ f) (hf ρ hρ)

theorem IsTaskInducing.tensorHom {H₁ H₂ K₁ K₂ : S.Substrate}
    {f : H₁.obj ⟶ K₁.obj} {g : H₂.obj ⟶ K₂.obj}
    (hf : IsTaskInducing S H₁ K₁ f) (hg : IsTaskInducing S H₂ K₂ g) :
    IsTaskInducing S (H₁ ⊗ H₂) (K₁ ⊗ K₂) (f ⊗ₘ g) := by
  intro τ hτ
  rcases (S.mem_stateSet_tensor_iff τ).mp hτ with ⟨ρ, hρ, σ, hσ, rfl⟩
  exact tensorState_comp_tensorHom ρ σ f g ▸ S.tensorState_mem_stateSet (hf ρ hρ) (hg σ hσ)

theorem IsTaskInducing.whiskerLeft (H : S.Substrate) {K₁ K₂ : S.Substrate}
    {g : K₁.obj ⟶ K₂.obj} (hg : IsTaskInducing S K₁ K₂ g) :
    IsTaskInducing S (H ⊗ K₁) (H ⊗ K₂) (H.obj ◁ g) :=
  id_tensorHom (X := H.obj) g ▸ (IsTaskInducing.id S H).tensorHom S hg

theorem IsTaskInducing.whiskerRight {H₁ H₂ : S.Substrate} {f : H₁.obj ⟶ H₂.obj}
    (hf : IsTaskInducing S H₁ H₂ f) (K : S.Substrate) :
    IsTaskInducing S (H₁ ⊗ K) (H₂ ⊗ K) (f ▷ K.obj) :=
  tensorHom_id f K.obj ▸ hf.tensorHom S (IsTaskInducing.id S K)

theorem IsTaskInducing.braiding_hom (H K : S.Substrate) :
    IsTaskInducing S (H ⊗ K) (K ⊗ H) (β_ H.obj K.obj).hom := by
  intro τ hτ
  rcases (S.mem_stateSet_tensor_iff τ).mp hτ with ⟨ρ, hρ, σ, hσ, rfl⟩
  exact tensorState_braiding ρ σ ▸ S.tensorState_mem_stateSet hσ hρ

theorem IsTaskInducing.braiding_inv (H K : S.Substrate) :
    IsTaskInducing S (K ⊗ H) (H ⊗ K) (β_ H.obj K.obj).inv :=
  SymmetricCategory.braiding_swap_eq_inv_braiding H.obj K.obj ▸ IsTaskInducing.braiding_hom S K H

theorem IsTaskInducing.associator_hom (H K L : S.Substrate) :
    IsTaskInducing S ((H ⊗ K) ⊗ L) (H ⊗ (K ⊗ L)) (α_ H.obj K.obj L.obj).hom := by
  intro ω hω
  rcases (S.mem_stateSet_tensor_iff ω).mp hω with ⟨μ, hμ, τ, hτ, rfl⟩
  rcases (S.mem_stateSet_tensor_iff μ).mp hμ with ⟨ρ, hρ, σ, hσ, rfl⟩
  exact tensorState_associator_hom ρ σ τ ▸
    S.tensorState_mem_stateSet hρ (S.tensorState_mem_stateSet hσ hτ)

theorem IsTaskInducing.associator_inv (H K L : S.Substrate) :
    IsTaskInducing S (H ⊗ (K ⊗ L)) ((H ⊗ K) ⊗ L) (α_ H.obj K.obj L.obj).inv := by
  intro ω hω
  rcases (S.mem_stateSet_tensor_iff ω).mp hω with ⟨ρ, hρ, ν, hν, rfl⟩
  rcases (S.mem_stateSet_tensor_iff ν).mp hν with ⟨σ, hσ, τ, hτ, rfl⟩
  exact tensorState_associator_inv ρ σ τ ▸
    S.tensorState_mem_stateSet (S.tensorState_mem_stateSet hρ hσ) hτ

theorem IsTaskInducing.leftUnitor_hom (H : S.Substrate) :
    IsTaskInducing S (𝟙_ S.Substrate ⊗ H) H (λ_ H.obj).hom := by
  intro τ hτ
  rcases (S.mem_stateSet_tensor_iff τ).mp hτ with ⟨u, hu, ρ, hρ, rfl⟩
  rcases (S.mem_stateSet_unit_iff u).mp hu with rfl
  rwa [tensorState_id_left]

theorem IsTaskInducing.leftUnitor_inv (H : S.Substrate) :
    IsTaskInducing S H (𝟙_ S.Substrate ⊗ H) (λ_ H.obj).inv :=
  fun ρ hρ => comp_leftUnitor_inv_eq_tensorState ρ ▸
    S.tensorState_mem_stateSet S.id_mem_stateSet_unit hρ

theorem IsTaskInducing.rightUnitor_hom (H : S.Substrate) :
    IsTaskInducing S (H ⊗ 𝟙_ S.Substrate) H (ρ_ H.obj).hom := by
  intro τ hτ
  rcases (S.mem_stateSet_tensor_iff τ).mp hτ with ⟨ρ, hρ, u, hu, rfl⟩
  rcases (S.mem_stateSet_unit_iff u).mp hu with rfl
  rwa [tensorState_id_right]

theorem IsTaskInducing.rightUnitor_inv (H : S.Substrate) :
    IsTaskInducing S H (H ⊗ 𝟙_ S.Substrate) (ρ_ H.obj).inv :=
  fun ρ hρ => comp_rightUnitor_inv_eq_tensorState ρ ▸
    S.tensorState_mem_stateSet hρ S.id_mem_stateSet_unit

/-- The functional task `⌊f⌋ : Γ_H ⟶ Γ_K` in `RelCat` induced by a task-inducing process
`f : H.obj ⟶ K.obj`. -/
def inducedTask (H K : S.Substrate) (f : H.obj ⟶ K.obj) (hf : IsTaskInducing S H K f) :
    S.stateObj H ⟶ S.stateObj K :=
  RelCat.graphFunctor.map
    (TypeCat.ofHom fun ρ : S.StateType H => ⟨ρ.1 ≫ f, (isTaskInducing_def S H K f).mp hf ρ.1 ρ.2⟩)

theorem inducedTask_def (H K : S.Substrate) (f : H.obj ⟶ K.obj) (hf : IsTaskInducing S H K f) :
    inducedTask S H K f hf =
      RelCat.graphFunctor.map (TypeCat.ofHom fun ρ : S.StateType H =>
        ⟨ρ.1 ≫ f, (isTaskInducing_def S H K f).mp hf ρ.1 ρ.2⟩) := by rfl

@[simp, grind =] theorem mem_inducedTask_rel (H K : S.Substrate) (f : H.obj ⟶ K.obj)
    (hf : IsTaskInducing S H K f) (ρ : S.StateType H) (ρ' : S.StateType K) :
    (ρ, ρ') ∈ (inducedTask S H K f hf).rel ↔ ρ.1 ≫ f = ρ'.1 := by
  change (⟨ρ.1 ≫ f, _⟩ : S.StateType K) = ρ' ↔ _
  exact Subtype.ext_iff

theorem isTotalDeterministic_inducedTask (H K : S.Substrate) (f : H.obj ⟶ K.obj)
    (hf : IsTaskInducing S H K f) : IsTotalDeterministic (inducedTask S H K f hf) :=
  isTotalDeterministic_graphFunctor_map _

@[simp] theorem inducedTask_id (H : S.Substrate) :
    inducedTask S H H (𝟙 H.obj) (IsTaskInducing.id S H) = 𝟙 (S.stateObj H) := by
  apply ofType_hom_ext
  intro ρ ρ'
  rw [mem_inducedTask_rel, Category.comp_id]
  exact ⟨Subtype.ext, congrArg Subtype.val⟩

@[simp] theorem inducedTask_comp {H K L : S.Substrate}
    (f : H.obj ⟶ K.obj) (hf : IsTaskInducing S H K f)
    (g : K.obj ⟶ L.obj) (hg : IsTaskInducing S K L g) :
    inducedTask S H L (f ≫ g) (hf.comp S hg) =
      inducedTask S H K f hf ≫ inducedTask S K L g hg := by
  apply ofType_hom_ext
  intro ρ τ
  rw [mem_inducedTask_rel]
  refine ⟨fun h => ⟨⟨ρ.1 ≫ f, (isTaskInducing_def S H K f).mp hf ρ.1 ρ.2⟩,
      (mem_inducedTask_rel S H K f hf ρ _).mpr rfl,
      (mem_inducedTask_rel S K L g hg _ τ).mpr ((Category.assoc ρ.1 f g).trans h)⟩, ?_⟩
  rintro ⟨σ, h₁, h₂⟩
  rw [← Category.assoc, (mem_inducedTask_rel S H K f hf ρ σ).mp h₁,
    (mem_inducedTask_rel S K L g hg σ τ).mp h₂]

/-- The induced task `Γ_{H₁} ⊗ Γ_{H₂} ⟶ Γ_{K₁} ⊗ Γ_{K₂}` of a task-inducing process
`f : (H₁ ⊗ H₂).obj ⟶ (K₁ ⊗ K₂).obj`, transported across `tensorStateRelIso`. -/
noncomputable def inducedTensorTask (H₁ H₂ K₁ K₂ : S.Substrate)
    (f : (H₁ ⊗ H₂).obj ⟶ (K₁ ⊗ K₂).obj) (hf : IsTaskInducing S (H₁ ⊗ H₂) (K₁ ⊗ K₂) f) :
    S.stateObj H₁ ⊗ S.stateObj H₂ ⟶ S.stateObj K₁ ⊗ S.stateObj K₂ :=
  (S.tensorStateRelIso H₁ H₂).hom ≫
    inducedTask S (H₁ ⊗ H₂) (K₁ ⊗ K₂) f hf ≫ (S.tensorStateRelIso K₁ K₂).inv

theorem inducedTensorTask_def (H₁ H₂ K₁ K₂ : S.Substrate)
    (f : (H₁ ⊗ H₂).obj ⟶ (K₁ ⊗ K₂).obj) (hf : IsTaskInducing S (H₁ ⊗ H₂) (K₁ ⊗ K₂) f) :
    inducedTensorTask S H₁ H₂ K₁ K₂ f hf =
      (S.tensorStateRelIso H₁ H₂).hom ≫
        inducedTask S (H₁ ⊗ H₂) (K₁ ⊗ K₂) f hf ≫ (S.tensorStateRelIso K₁ K₂).inv := by rfl

@[simp, grind =] theorem mem_inducedTensorTask_rel (H₁ H₂ K₁ K₂ : S.Substrate)
    (f : (H₁ ⊗ H₂).obj ⟶ (K₁ ⊗ K₂).obj) (hf : IsTaskInducing S (H₁ ⊗ H₂) (K₁ ⊗ K₂) f)
    (ρ : S.StateType H₁) (γ : S.StateType H₂)
    (ρ' : S.StateType K₁) (γ' : S.StateType K₂) :
    ((ρ, γ), (ρ', γ')) ∈ (inducedTensorTask S H₁ H₂ K₁ K₂ f hf).rel ↔
      tensorState ρ.1 γ.1 ≫ f = tensorState ρ'.1 γ'.1 := by
  constructor
  · rintro ⟨s, hs, t, hft, ht⟩
    rw [(S.mem_tensorStateRelIso_hom_rel H₁ H₂ (ρ, γ) s).mp hs,
      (mem_inducedTask_rel S (H₁ ⊗ H₂) (K₁ ⊗ K₂) f hf s t).mp hft,
      (S.mem_tensorStateRelIso_inv_rel K₁ K₂ t (ρ', γ')).mp ht]
  · exact fun h => ⟨S.tensorStateEquiv H₁ H₂ (ρ, γ),
      (S.mem_tensorStateRelIso_hom_rel H₁ H₂ (ρ, γ) _).mpr rfl,
      S.tensorStateEquiv K₁ K₂ (ρ', γ'),
      (mem_inducedTask_rel S (H₁ ⊗ H₂) (K₁ ⊗ K₂) f hf _ _).mpr h,
      (S.mem_tensorStateRelIso_inv_rel K₁ K₂ _ (ρ', γ')).mpr rfl⟩

theorem isTotalDeterministic_inducedTensorTask (H₁ H₂ K₁ K₂ : S.Substrate)
    (f : (H₁ ⊗ H₂).obj ⟶ (K₁ ⊗ K₂).obj) (hf : IsTaskInducing S (H₁ ⊗ H₂) (K₁ ⊗ K₂) f) :
    IsTotalDeterministic (inducedTensorTask S H₁ H₂ K₁ K₂ f hf) :=
  (IsTotalDeterministic.of_isIso (S.tensorStateRelIso H₁ H₂).hom).comp
    ((isTotalDeterministic_inducedTask S (H₁ ⊗ H₂) (K₁ ⊗ K₂) f hf).comp
      (IsTotalDeterministic.of_isIso (S.tensorStateRelIso K₁ K₂).inv))

end TaskInducing

/-! ### Possible Tasks: Diagrammatic and Statewise Formulations -/

section PossibleTasks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (S : ChoiceOfSubstrates C)

/-- Diagrammatic condition that a task-inducing process `f : (H ⊗ W).obj ⟶ (K ⊗ W).obj` with
constructor attribute `P ⊆ Γ_W` realizes `A : Γ_H ⟶ Γ_K` by pre-conditioning against `P` and
discarding the constructor output (`(id_{Γ_K} × ε_{Γ_W}) ∘ ⌊f⌋ ∘ (id_{Γ_H} × P) = A`). -/
def RealizesTaskWithConstructor (H K W : S.Substrate) (P : Set (S.StateType W))
    (f : (H ⊗ W).obj ⟶ (K ⊗ W).obj) (hf : IsTaskInducing S (H ⊗ W) (K ⊗ W) f)
    (A : S.stateObj H ⟶ S.stateObj K) : Prop :=
  postcondDiscardTask (precondTask (inducedTensorTask S H W K W f hf) P) = A

theorem realizesTaskWithConstructor_def (H K W : S.Substrate) (P : Set (S.StateType W))
    (f : (H ⊗ W).obj ⟶ (K ⊗ W).obj) (hf : IsTaskInducing S (H ⊗ W) (K ⊗ W) f)
    (A : S.stateObj H ⟶ S.stateObj K) :
    RealizesTaskWithConstructor S H K W P f hf A ↔
      postcondDiscardTask (precondTask (inducedTensorTask S H W K W f hf) P) = A := Iff.rfl

/-- Equivalence of `RealizesTaskWithConstructor` with simultaneous pre/post-conditioning against
`P` and `Set.univ`. -/
theorem realizesTaskWithConstructor_iff_prePostcondTask (H K W : S.Substrate)
    (P : Set (S.StateType W)) (f : (H ⊗ W).obj ⟶ (K ⊗ W).obj)
    (hf : IsTaskInducing S (H ⊗ W) (K ⊗ W) f) (A : S.stateObj H ⟶ S.stateObj K) :
    RealizesTaskWithConstructor S H K W P f hf A ↔
      prePostcondTask (inducedTensorTask S H W K W f hf) P Set.univ = A := by
  rw [RealizesTaskWithConstructor, postcondDiscardTask_eq_postcondTask_univ,
    prePostcondTask_eq_postcond_precond]

private theorem mem_realized_rel_iff (H K W : S.Substrate) (P : Set (S.StateType W))
    (f : (H ⊗ W).obj ⟶ (K ⊗ W).obj) (hf : IsTaskInducing S (H ⊗ W) (K ⊗ W) f)
    (ρ : S.StateType H) (ρ' : S.StateType K) :
    (ρ, ρ') ∈ (postcondDiscardTask (precondTask (inducedTensorTask S H W K W f hf) P)).rel ↔
      ∃ γ ∈ P, ∃ γ' : S.StateType W, tensorState ρ.1 γ.1 ≫ f = tensorState ρ'.1 γ'.1 := by
  rw [mem_postcondDiscardTask_rel]
  refine ⟨fun ⟨γ', hpre⟩ => ?_, fun ⟨γ, hγ, γ', heq⟩ => ?_⟩
  · rcases (mem_precondTask_rel _ P ρ (ρ', γ')).mp hpre with ⟨γ, hγ, hind⟩
    exact ⟨γ, hγ, γ', (mem_inducedTensorTask_rel S H W K W f hf ρ γ ρ' γ').mp hind⟩
  · exact ⟨γ', (mem_precondTask_rel _ P ρ (ρ', γ')).mpr
      ⟨γ, hγ, (mem_inducedTensorTask_rel S H W K W f hf ρ γ ρ' γ').mpr heq⟩⟩

/-- Equivalence of the diagrammatic `RelCat` definition `RealizesTaskWithConstructor` with the
statewise formula `(ρ, ρ') ∈ A.rel ↔ ∃ γ ∈ P, ∃ γ' ∈ Γ_W, f(ρ ⊗ γ) = ρ' ⊗ γ'`. -/
theorem realizesTaskWithConstructor_iff (H K W : S.Substrate) (P : Set (S.StateType W))
    (f : (H ⊗ W).obj ⟶ (K ⊗ W).obj) (hf : IsTaskInducing S (H ⊗ W) (K ⊗ W) f)
    (A : S.stateObj H ⟶ S.stateObj K) :
    RealizesTaskWithConstructor S H K W P f hf A ↔
      ∀ (ρ : S.StateType H) (ρ' : S.StateType K),
        (ρ, ρ') ∈ A.rel ↔
          ∃ γ ∈ P, ∃ γ' : S.StateType W, tensorState ρ.1 γ.1 ≫ f = tensorState ρ'.1 γ'.1 := by
  rw [RealizesTaskWithConstructor]
  refine ⟨?_, fun h => ofType_hom_ext fun ρ ρ' =>
    (mem_realized_rel_iff S H K W P f hf ρ ρ').trans (h ρ ρ').symm⟩
  rintro rfl ρ ρ'
  exact mem_realized_rel_iff S H K W P f hf ρ ρ'

/-- Diagrammatic condition in `RelCat` that the induced task `⌊f⌋` preserves the constructor
attribute `P ⊆ Γ_W` regardless of the substrate input and output
(`(ε_{Γ_K} × id_{Γ_W}) ∘ ⌊f⌋ ∘ (η_{Γ_H} × P) ⊆ P`). -/
def PreservesConstructorAttr (H K W : S.Substrate) (P : Set (S.StateType W))
    (f : (H ⊗ W).obj ⟶ (K ⊗ W).obj) (hf : IsTaskInducing S (H ⊗ W) (K ⊗ W) f) : Prop :=
  ((λ_ (𝟙_ RelCat.{v})).inv ≫
    (trivialAttr (S.StateType H) ⊗ₘ attrRel P) ≫
    inducedTensorTask S H W K W f hf ≫
    (discardMap (S.stateObj K) ⊗ₘ 𝟙 (S.stateObj W)) ≫
    (λ_ (S.stateObj W)).hom).rel ⊆ (attrRel P).rel

theorem preservesConstructorAttr_def (H K W : S.Substrate) (P : Set (S.StateType W))
    (f : (H ⊗ W).obj ⟶ (K ⊗ W).obj) (hf : IsTaskInducing S (H ⊗ W) (K ⊗ W) f) :
    PreservesConstructorAttr S H K W P f hf ↔
      ((λ_ (𝟙_ RelCat.{v})).inv ≫
        (trivialAttr (S.StateType H) ⊗ₘ attrRel P) ≫
        inducedTensorTask S H W K W f hf ≫
        (discardMap (S.stateObj K) ⊗ₘ 𝟙 (S.stateObj W)) ≫
        (λ_ (S.stateObj W)).hom).rel ⊆ (attrRel P).rel := Iff.rfl

/-- Equivalence of the diagrammatic `RelCat` inclusion `PreservesConstructorAttr` with the
statewise preservation condition that whenever `γ ∈ P` and `f(ρ ⊗ γ) = ρ' ⊗ γ'`, one has `γ' ∈ P`.
-/
theorem preservesConstructorAttr_iff (H K W : S.Substrate) (P : Set (S.StateType W))
    (f : (H ⊗ W).obj ⟶ (K ⊗ W).obj) (hf : IsTaskInducing S (H ⊗ W) (K ⊗ W) f) :
    PreservesConstructorAttr S H K W P f hf ↔
      ∀ (ρ : S.StateType H) (γ : S.StateType W), γ ∈ P →
        ∀ (ρ' : S.StateType K) (γ' : S.StateType W),
          tensorState ρ.1 γ.1 ≫ f = tensorState ρ'.1 γ'.1 → γ' ∈ P := by
  rw [PreservesConstructorAttr]
  constructor
  · intro hsub ρ γ hγ ρ' γ' heq
    exact (mem_attrRel_rel P PUnit.unit γ').mp <| hsub
      ⟨(PUnit.unit, PUnit.unit),
        (mem_leftUnitor_inv_rel (𝟙_ RelCat.{v}) PUnit.unit PUnit.unit PUnit.unit).mpr rfl,
        (ρ, γ),
        (mem_tensorHom_rel _ _ PUnit.unit PUnit.unit ρ γ).mpr
          ⟨mem_trivialAttr_rel (S.StateType H) PUnit.unit ρ,
            (mem_attrRel_rel P PUnit.unit γ).mpr hγ⟩,
        (ρ', γ'),
        (mem_inducedTensorTask_rel S H W K W f hf ρ γ ρ' γ').mpr heq,
        (PUnit.unit, γ'),
        (mem_tensorHom_rel _ _ ρ' γ' PUnit.unit γ').mpr
          ⟨mem_discardMap_rel (S.stateObj K) ρ' PUnit.unit, (mem_id_rel γ' γ').mpr rfl⟩,
        (mem_leftUnitor_hom_rel (S.stateObj W) PUnit.unit γ' γ').mpr rfl⟩
  · rintro hpres ⟨u, γ'⟩ ⟨⟨u₁, u₂⟩, _, ⟨ρ, γ⟩, hta, ⟨ρ', γ₁⟩, hind, ⟨u₃, γ₂⟩, hdisc, hlu⟩
    have hγ : γ ∈ P := (mem_attrRel_rel P u₂ γ).mp
      ((mem_tensorHom_rel (trivialAttr (S.StateType H)) (attrRel P) u₁ u₂ ρ γ).mp hta).2
    have heq := (mem_inducedTensorTask_rel S H W K W f hf ρ γ ρ' γ₁).mp hind
    have hγ₁₂ : γ₁ = γ₂ := (mem_id_rel γ₁ γ₂).mp
      ((mem_tensorHom_rel (discardMap (S.stateObj K)) (𝟙 (S.stateObj W)) ρ' γ₁ u₃ γ₂).mp hdisc).2
    have hγ₂' : γ₂ = γ' := (mem_leftUnitor_hom_rel (S.stateObj W) u₃ γ₂ γ').mp hlu
    subst hγ₁₂ hγ₂'
    exact (mem_attrRel_rel P u γ₁).mpr (hpres ρ γ hγ ρ' γ₁ heq)

/-- Simplified statewise characterization of `PreservesConstructorAttr` exploiting that `f` is
task-inducing: for every `ρ : Γ_H` and `γ ∈ P`, the unique constructor output component of
`ρ.1 ⊗ γ.1 ≫ f` belongs to `P`. -/
theorem preservesConstructorAttr_iff_forall_input (H K W : S.Substrate) (P : Set (S.StateType W))
    (f : (H ⊗ W).obj ⟶ (K ⊗ W).obj) (hf : IsTaskInducing S (H ⊗ W) (K ⊗ W) f) :
    PreservesConstructorAttr S H K W P f hf ↔
      ∀ (ρ : S.StateType H) (γ : S.StateType W), γ ∈ P →
        ((S.tensorStateEquiv K W).symm ⟨tensorState ρ.1 γ.1 ≫ f,
          (isTaskInducing_def S (H ⊗ W) (K ⊗ W) f).mp hf _
            (S.tensorState_mem_stateSet ρ.2 γ.2)⟩).2 ∈ P := by
  rw [preservesConstructorAttr_iff]
  constructor
  · intro h ρ γ hγ
    set out := (S.tensorStateEquiv K W).symm
      ⟨tensorState ρ.1 γ.1 ≫ f, (isTaskInducing_def S (H ⊗ W) (K ⊗ W) f).mp hf _
        (S.tensorState_mem_stateSet ρ.2 γ.2)⟩ with hout
    exact h ρ γ hγ out.1 out.2 ((S.tensorStateEquiv_symm_eq_iff K W _ out.1 out.2).mp hout.symm)
  · intro h ρ γ hγ ρ' γ' heq
    have hsymm : (S.tensorStateEquiv K W).symm
        ⟨tensorState ρ.1 γ.1 ≫ f, (isTaskInducing_def S (H ⊗ W) (K ⊗ W) f).mp hf _
          (S.tensorState_mem_stateSet ρ.2 γ.2)⟩ = (ρ', γ') :=
      (S.tensorStateEquiv_symm_eq_iff K W _ ρ' γ').mpr heq
    simpa [hsymm] using h ρ γ hγ

/-- A task `A : S.stateObj H ⟶ S.stateObj K` is *possible* under the choice of substrates `S` if
there exist a constructor substrate `W`, an attribute `P ⊆ Γ_W`, and a task-inducing process
`f : (H ⊗ W).obj ⟶ (K ⊗ W).obj` that realizes `A` and preserves `P`. -/
def IsPossibleTask (H K : S.Substrate) (A : S.stateObj H ⟶ S.stateObj K) : Prop :=
  ∃ (W : S.Substrate) (P : Set (S.StateType W)) (f : (H ⊗ W).obj ⟶ (K ⊗ W).obj)
    (hf : IsTaskInducing S (H ⊗ W) (K ⊗ W) f),
    RealizesTaskWithConstructor S H K W P f hf A ∧ PreservesConstructorAttr S H K W P f hf

theorem isPossibleTask_def (H K : S.Substrate) (A : S.stateObj H ⟶ S.stateObj K) :
    IsPossibleTask S H K A ↔
      ∃ (W : S.Substrate) (P : Set (S.StateType W)) (f : (H ⊗ W).obj ⟶ (K ⊗ W).obj)
        (hf : IsTaskInducing S (H ⊗ W) (K ⊗ W) f),
        RealizesTaskWithConstructor S H K W P f hf A ∧
          PreservesConstructorAttr S H K W P f hf := Iff.rfl

/-- Statewise characterization of `IsPossibleTask` combining `realizesTaskWithConstructor_iff` and
`preservesConstructorAttr_iff`. -/
theorem isPossibleTask_iff_statewise (H K : S.Substrate) (A : S.stateObj H ⟶ S.stateObj K) :
    IsPossibleTask S H K A ↔
      ∃ (W : S.Substrate) (P : Set (S.StateType W)) (f : (H ⊗ W).obj ⟶ (K ⊗ W).obj),
        IsTaskInducing S (H ⊗ W) (K ⊗ W) f ∧
        (∀ (ρ : S.StateType H) (ρ' : S.StateType K),
          (ρ, ρ') ∈ A.rel ↔
            ∃ γ ∈ P, ∃ γ' : S.StateType W, tensorState ρ.1 γ.1 ≫ f = tensorState ρ'.1 γ'.1) ∧
        (∀ (ρ : S.StateType H) (γ : S.StateType W), γ ∈ P →
          ∀ (ρ' : S.StateType K) (γ' : S.StateType W),
            tensorState ρ.1 γ.1 ≫ f = tensorState ρ'.1 γ'.1 → γ' ∈ P) := by
  simp only [IsPossibleTask, realizesTaskWithConstructor_iff, preservesConstructorAttr_iff,
    exists_prop]

end PossibleTasks

/-! ### Closure of Possible Tasks Under Symmetric Monoidal Structure -/

namespace IsPossibleTask

section Closure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {S : ChoiceOfSubstrates C}

/-- Every task directly induced by a task-inducing process `g : H.obj ⟶ K.obj` is possible, using
the trivial constructor `W := 𝟙_ S.Substrate`, attribute `P := Set.univ`, and process
`(ρ_ H.obj).hom ≫ g ≫ (ρ_ K.obj).inv`. -/
theorem of_isTaskInducing {H K : S.Substrate} (g : H.obj ⟶ K.obj)
    (hg : IsTaskInducing S H K g) : IsPossibleTask S H K (inducedTask S H K g hg) := by
  let W : S.Substrate := 𝟙_ S.Substrate
  let f : (H ⊗ W).obj ⟶ (K ⊗ W).obj := (ρ_ H.obj).hom ≫ g ≫ (ρ_ K.obj).inv
  have hf : IsTaskInducing S (H ⊗ W) (K ⊗ W) f :=
    (IsTaskInducing.rightUnitor_hom S H).comp S
      (hg.comp S (IsTaskInducing.rightUnitor_inv S K))
  rw [isPossibleTask_iff_statewise]
  refine ⟨W, Set.univ, f, hf, ?_, fun _ _ _ _ _ _ => trivial⟩
  intro ρ ρ'
  rw [mem_inducedTask_rel]
  constructor
  · intro h
    refine ⟨⟨𝟙 (𝟙_ C), S.id_mem_stateSet_unit⟩, trivial,
      ⟨𝟙 (𝟙_ C), S.id_mem_stateSet_unit⟩, ?_⟩
    dsimp [f]
    rw [tensorState_id_right_assoc, ← Category.assoc, h, comp_rightUnitor_inv_eq_tensorState]
  · rintro ⟨γ, _, γ', heq⟩
    dsimp [f] at heq
    rw [S.coe_unit_state_eq γ, S.coe_unit_state_eq γ', tensorState_id_right_assoc,
      ← Category.assoc, ← comp_rightUnitor_inv_eq_tensorState] at heq
    exact (cancel_mono (ρ_ K.obj).inv).mp heq

/-- Identity tasks `𝟙 (S.stateObj H)` are possible for every substrate `H`. -/
theorem id (S : ChoiceOfSubstrates C) (H : S.Substrate) :
    IsPossibleTask S H H (𝟙 (S.stateObj H)) :=
  inducedTask_id S H ▸ of_isTaskInducing (S := S) (H := H) (K := H) (𝟙 H.obj)
    (IsTaskInducing.id S H)

/-- Braiding (swap) tasks `(S.tensorStateRelIso H K).inv ≫ β ≫ (S.tensorStateRelIso K H).hom` on
composite substrates are possible. -/
theorem braiding (S : ChoiceOfSubstrates C) (H K : S.Substrate) :
    IsPossibleTask S (H ⊗ K) (K ⊗ H)
      ((S.tensorStateRelIso H K).inv ≫
        (β_ (S.stateObj H) (S.stateObj K)).hom ≫
          (S.tensorStateRelIso K H).hom) := by
  suffices h : (S.tensorStateRelIso H K).inv ≫ (β_ (S.stateObj H) (S.stateObj K)).hom ≫
        (S.tensorStateRelIso K H).hom =
      inducedTask S (H ⊗ K) (K ⊗ H) (β_ H.obj K.obj).hom (IsTaskInducing.braiding_hom S H K) by
    rw [h]
    exact of_isTaskInducing (S := S) (H := H ⊗ K) (K := K ⊗ H)
      (β_ H.obj K.obj).hom (IsTaskInducing.braiding_hom S H K)
  apply ofType_hom_ext
  intro s t
  obtain ⟨⟨ρ, σ⟩, rfl⟩ := (S.tensorStateEquiv H K).surjective s
  obtain ⟨⟨σ', ρ'⟩, rfl⟩ := (S.tensorStateEquiv K H).surjective t
  rw [mem_inducedTask_rel, ChoiceOfSubstrates.tensorStateEquiv_apply_coe,
    ChoiceOfSubstrates.tensorStateEquiv_apply_coe, tensorState_braiding]
  constructor
  · rintro ⟨⟨ρ₁, σ₁⟩, h₁, ⟨σ₂, ρ₂⟩, h₂, h₃⟩
    rcases Prod.ext_iff.mp ((S.tensorState_coe_inj (p := (ρ, σ)) (q := (ρ₁, σ₁))).mp
      ((S.mem_tensorStateRelIso_inv_rel H K _ (ρ₁, σ₁)).mp h₁)) with ⟨rfl, rfl⟩
    rcases (mem_braiding_hom_rel (S.stateObj H) (S.stateObj K) ρ σ σ₂ ρ₂).mp h₂ with ⟨rfl, rfl⟩
    exact (S.mem_tensorStateRelIso_hom_rel K H (σ₂, ρ₂) _).mp h₃
  · intro heq
    rcases Prod.ext_iff.mp ((S.tensorState_coe_inj (p := (σ, ρ)) (q := (σ', ρ'))).mp heq)
      with ⟨rfl, rfl⟩
    exact ⟨(ρ, σ), (S.mem_tensorStateRelIso_inv_rel H K _ (ρ, σ)).mpr rfl,
      (σ, ρ), (mem_braiding_hom_rel (S.stateObj H) (S.stateObj K) ρ σ σ ρ).mpr ⟨rfl, rfl⟩,
      (S.mem_tensorStateRelIso_hom_rel K H (σ, ρ) _).mpr rfl⟩

/-- Forward associator tasks on composite substrates are possible. -/
theorem associator_hom (S : ChoiceOfSubstrates C) (H K L : S.Substrate) :
    IsPossibleTask S ((H ⊗ K) ⊗ L) (H ⊗ (K ⊗ L))
      ((S.tensorStateRelIso (H ⊗ K) L).inv ≫
        ((S.tensorStateRelIso H K).inv ▷ S.stateObj L) ≫
          (α_ (S.stateObj H) (S.stateObj K) (S.stateObj L)).hom ≫
            (S.stateObj H ◁ (S.tensorStateRelIso K L).hom) ≫
              (S.tensorStateRelIso H (K ⊗ L)).hom) := by
  suffices h : (S.tensorStateRelIso (H ⊗ K) L).inv ≫
        ((S.tensorStateRelIso H K).inv ▷ S.stateObj L) ≫
          (α_ (S.stateObj H) (S.stateObj K) (S.stateObj L)).hom ≫
            (S.stateObj H ◁ (S.tensorStateRelIso K L).hom) ≫
              (S.tensorStateRelIso H (K ⊗ L)).hom =
      inducedTask S ((H ⊗ K) ⊗ L) (H ⊗ (K ⊗ L)) (α_ H.obj K.obj L.obj).hom
        (IsTaskInducing.associator_hom S H K L) by
    rw [h]
    exact of_isTaskInducing (S := S) (H := (H ⊗ K) ⊗ L) (K := H ⊗ (K ⊗ L))
      (α_ H.obj K.obj L.obj).hom (IsTaskInducing.associator_hom S H K L)
  apply ofType_hom_ext
  intro s t
  obtain ⟨⟨p, τ⟩, rfl⟩ := (S.tensorStateEquiv (H ⊗ K) L).surjective s
  obtain ⟨⟨ρ, σ⟩, rfl⟩ := (S.tensorStateEquiv H K).surjective p
  obtain ⟨⟨ρ', q⟩, rfl⟩ := (S.tensorStateEquiv H (K ⊗ L)).surjective t
  obtain ⟨⟨σ', τ'⟩, rfl⟩ := (S.tensorStateEquiv K L).surjective q
  rw [mem_inducedTask_rel]
  simp only [ChoiceOfSubstrates.tensorStateEquiv_apply_coe, tensorState_associator_hom]
  constructor
  · rintro ⟨⟨p₁, τ₁⟩, h₁, ⟨⟨ρ₁, σ₁⟩, τ₂⟩, h₂, ⟨ρ₂, ⟨σ₂, τ₃⟩⟩, h₃, ⟨ρ₃, q₁⟩, h₄, h₅⟩
    rcases Prod.ext_iff.mp ((S.tensorState_coe_inj
      (p := (S.tensorStateEquiv H K (ρ, σ), τ)) (q := (p₁, τ₁))).mp
      ((S.mem_tensorStateRelIso_inv_rel (H ⊗ K) L _ (p₁, τ₁)).mp h₁)) with ⟨rfl, rfl⟩
    rcases (mem_whiskerRight_rel (S.tensorStateRelIso H K).inv (S.stateObj L)
      (S.tensorStateEquiv H K (ρ, σ)) τ (ρ₁, σ₁) τ₂).mp h₂ with ⟨h₂l, rfl⟩
    rcases Prod.ext_iff.mp ((S.tensorState_coe_inj (p := (ρ, σ)) (q := (ρ₁, σ₁))).mp
      ((S.mem_tensorStateRelIso_inv_rel H K _ (ρ₁, σ₁)).mp h₂l)) with ⟨rfl, rfl⟩
    rcases (mem_associator_hom_rel (S.stateObj H) (S.stateObj K) (S.stateObj L)
      ρ ρ₂ σ σ₂ τ τ₃).mp h₃ with ⟨rfl, rfl, rfl⟩
    rcases (mem_whiskerLeft_rel (S.stateObj H) (S.tensorStateRelIso K L).hom
      ρ ρ₃ (σ, τ) q₁).mp h₄ with ⟨rfl, h₄r⟩
    have hq₁ := (S.mem_tensorStateRelIso_hom_rel K L (σ, τ) q₁).mp h₄r
    have h₅' := (S.mem_tensorStateRelIso_hom_rel H (K ⊗ L) (ρ, q₁) _).mp h₅
    rwa [ChoiceOfSubstrates.tensorStateEquiv_apply_coe, ← hq₁] at h₅'
  · intro heq
    rcases Prod.ext_iff.mp ((S.tensorState_coe_inj
      (p := (ρ, S.tensorStateEquiv K L (σ, τ)))
      (q := (ρ', S.tensorStateEquiv K L (σ', τ')))).mp heq) with ⟨rfl, hq⟩
    rcases Prod.ext_iff.mp ((S.tensorStateEquiv K L).injective hq) with ⟨rfl, rfl⟩
    exact ⟨(S.tensorStateEquiv H K (ρ, σ), τ),
      (S.mem_tensorStateRelIso_inv_rel (H ⊗ K) L _ _).mpr rfl,
      ((ρ, σ), τ),
      (mem_whiskerRight_rel (S.tensorStateRelIso H K).inv (S.stateObj L) _ τ (ρ, σ) τ).mpr
        ⟨(S.mem_tensorStateRelIso_inv_rel H K _ (ρ, σ)).mpr rfl, rfl⟩,
      (ρ, (σ, τ)),
      (mem_associator_hom_rel (S.stateObj H) (S.stateObj K) (S.stateObj L) ρ ρ σ σ τ τ).mpr
        ⟨rfl, rfl, rfl⟩,
      (ρ, S.tensorStateEquiv K L (σ, τ)),
      (mem_whiskerLeft_rel (S.stateObj H) (S.tensorStateRelIso K L).hom ρ ρ (σ, τ) _).mpr
        ⟨rfl, (S.mem_tensorStateRelIso_hom_rel K L (σ, τ) _).mpr rfl⟩,
      (S.mem_tensorStateRelIso_hom_rel H (K ⊗ L) _ _).mpr rfl⟩

/-- Inverse associator tasks on composite substrates are possible. -/
theorem associator_inv (S : ChoiceOfSubstrates C) (H K L : S.Substrate) :
    IsPossibleTask S (H ⊗ (K ⊗ L)) ((H ⊗ K) ⊗ L)
      ((S.tensorStateRelIso H (K ⊗ L)).inv ≫
        (S.stateObj H ◁ (S.tensorStateRelIso K L).inv) ≫
          (α_ (S.stateObj H) (S.stateObj K) (S.stateObj L)).inv ≫
            ((S.tensorStateRelIso H K).hom ▷ S.stateObj L) ≫
              (S.tensorStateRelIso (H ⊗ K) L).hom) := by
  suffices h : (S.tensorStateRelIso H (K ⊗ L)).inv ≫
        (S.stateObj H ◁ (S.tensorStateRelIso K L).inv) ≫
          (α_ (S.stateObj H) (S.stateObj K) (S.stateObj L)).inv ≫
            ((S.tensorStateRelIso H K).hom ▷ S.stateObj L) ≫
              (S.tensorStateRelIso (H ⊗ K) L).hom =
      inducedTask S (H ⊗ (K ⊗ L)) ((H ⊗ K) ⊗ L) (α_ H.obj K.obj L.obj).inv
        (IsTaskInducing.associator_inv S H K L) by
    rw [h]
    exact of_isTaskInducing (S := S) (H := H ⊗ (K ⊗ L)) (K := (H ⊗ K) ⊗ L)
      (α_ H.obj K.obj L.obj).inv (IsTaskInducing.associator_inv S H K L)
  apply ofType_hom_ext
  intro s t
  obtain ⟨⟨ρ, q⟩, rfl⟩ := (S.tensorStateEquiv H (K ⊗ L)).surjective s
  obtain ⟨⟨σ, τ⟩, rfl⟩ := (S.tensorStateEquiv K L).surjective q
  obtain ⟨⟨p, τ'⟩, rfl⟩ := (S.tensorStateEquiv (H ⊗ K) L).surjective t
  obtain ⟨⟨ρ', σ'⟩, rfl⟩ := (S.tensorStateEquiv H K).surjective p
  rw [mem_inducedTask_rel]
  simp only [ChoiceOfSubstrates.tensorStateEquiv_apply_coe, tensorState_associator_inv]
  constructor
  · rintro ⟨⟨ρ₁, q₁⟩, h₁, ⟨ρ₂, ⟨σ₁, τ₁⟩⟩, h₂, ⟨⟨ρ₃, σ₂⟩, τ₂⟩, h₃, ⟨p₁, τ₃⟩, h₄, h₅⟩
    rcases Prod.ext_iff.mp ((S.tensorState_coe_inj
      (p := (ρ, S.tensorStateEquiv K L (σ, τ))) (q := (ρ₁, q₁))).mp
      ((S.mem_tensorStateRelIso_inv_rel H (K ⊗ L) _ (ρ₁, q₁)).mp h₁)) with ⟨rfl, rfl⟩
    rcases (mem_whiskerLeft_rel (S.stateObj H) (S.tensorStateRelIso K L).inv
      ρ ρ₂ (S.tensorStateEquiv K L (σ, τ)) (σ₁, τ₁)).mp h₂ with ⟨rfl, h₂r⟩
    rcases Prod.ext_iff.mp ((S.tensorState_coe_inj (p := (σ, τ)) (q := (σ₁, τ₁))).mp
      ((S.mem_tensorStateRelIso_inv_rel K L _ (σ₁, τ₁)).mp h₂r)) with ⟨rfl, rfl⟩
    rcases (mem_associator_inv_rel (S.stateObj H) (S.stateObj K) (S.stateObj L)
      ρ ρ₃ σ σ₂ τ τ₂).mp h₃ with ⟨rfl, rfl, rfl⟩
    rcases (mem_whiskerRight_rel (S.tensorStateRelIso H K).hom (S.stateObj L)
      (ρ, σ) τ p₁ τ₃).mp h₄ with ⟨h₄l, rfl⟩
    have hp₁ := (S.mem_tensorStateRelIso_hom_rel H K (ρ, σ) p₁).mp h₄l
    have h₅' := (S.mem_tensorStateRelIso_hom_rel (H ⊗ K) L (p₁, τ) _).mp h₅
    rwa [ChoiceOfSubstrates.tensorStateEquiv_apply_coe, ← hp₁] at h₅'
  · intro heq
    rcases Prod.ext_iff.mp ((S.tensorState_coe_inj
      (p := (S.tensorStateEquiv H K (ρ, σ), τ))
      (q := (S.tensorStateEquiv H K (ρ', σ'), τ'))).mp heq) with ⟨hp, rfl⟩
    rcases Prod.ext_iff.mp ((S.tensorStateEquiv H K).injective hp) with ⟨rfl, rfl⟩
    exact ⟨(ρ, S.tensorStateEquiv K L (σ, τ)),
      (S.mem_tensorStateRelIso_inv_rel H (K ⊗ L) _ _).mpr rfl,
      (ρ, (σ, τ)),
      (mem_whiskerLeft_rel (S.stateObj H) (S.tensorStateRelIso K L).inv ρ ρ _ (σ, τ)).mpr
        ⟨rfl, (S.mem_tensorStateRelIso_inv_rel K L _ (σ, τ)).mpr rfl⟩,
      ((ρ, σ), τ),
      (mem_associator_inv_rel (S.stateObj H) (S.stateObj K) (S.stateObj L) ρ ρ σ σ τ τ).mpr
        ⟨rfl, rfl, rfl⟩,
      (S.tensorStateEquiv H K (ρ, σ), τ),
      (mem_whiskerRight_rel (S.tensorStateRelIso H K).hom (S.stateObj L) (ρ, σ) τ _ τ).mpr
        ⟨(S.mem_tensorStateRelIso_hom_rel H K (ρ, σ) _).mpr rfl, rfl⟩,
      (S.mem_tensorStateRelIso_hom_rel (H ⊗ K) L _ _).mpr rfl⟩

/-- Forward left-unitor tasks on substrates are possible. -/
theorem leftUnitor_hom (S : ChoiceOfSubstrates C) (H : S.Substrate) :
    IsPossibleTask S (𝟙_ S.Substrate ⊗ H) H
      ((S.tensorStateRelIso (𝟙_ S.Substrate) H).inv ≫
        (S.unitStateRelIso.inv ▷ S.stateObj H) ≫ (λ_ (S.stateObj H)).hom) := by
  suffices h : (S.tensorStateRelIso (𝟙_ S.Substrate) H).inv ≫
        (S.unitStateRelIso.inv ▷ S.stateObj H) ≫ (λ_ (S.stateObj H)).hom =
      inducedTask S (𝟙_ S.Substrate ⊗ H) H (λ_ H.obj).hom (IsTaskInducing.leftUnitor_hom S H) by
    rw [h]
    exact of_isTaskInducing (S := S) (H := 𝟙_ S.Substrate ⊗ H) (K := H)
      (λ_ H.obj).hom (IsTaskInducing.leftUnitor_hom S H)
  apply ofType_hom_ext
  intro s ρ'
  obtain ⟨⟨u, ρ⟩, rfl⟩ := (S.tensorStateEquiv (𝟙_ S.Substrate) H).surjective s
  rw [mem_inducedTask_rel, ChoiceOfSubstrates.tensorStateEquiv_apply_coe, S.coe_unit_state_eq u,
    tensorState_id_left]
  constructor
  · rintro ⟨⟨u₁, ρ₁⟩, h₁, ⟨v, ρ₂⟩, h₂, h₃⟩
    rcases Prod.ext_iff.mp ((S.tensorState_coe_inj (p := (u, ρ)) (q := (u₁, ρ₁))).mp
      ((S.mem_tensorStateRelIso_inv_rel (𝟙_ S.Substrate) H _ (u₁, ρ₁)).mp h₁)) with ⟨_, rfl⟩
    rcases (mem_whiskerRight_rel S.unitStateRelIso.inv (S.stateObj H) u₁ ρ v ρ₂).mp h₂
      with ⟨_, rfl⟩
    exact congrArg Subtype.val ((mem_leftUnitor_hom_rel (S.stateObj H) v ρ ρ').mp h₃)
  · intro heq
    have hρ : ρ = ρ' := Subtype.ext heq
    subst hρ
    exact ⟨(u, ρ), (S.mem_tensorStateRelIso_inv_rel (𝟙_ S.Substrate) H _ (u, ρ)).mpr rfl,
      (PUnit.unit, ρ),
      (mem_whiskerRight_rel S.unitStateRelIso.inv (S.stateObj H) u ρ PUnit.unit ρ).mpr
        ⟨S.mem_unitStateRelIso_inv_rel u PUnit.unit, rfl⟩,
      (mem_leftUnitor_hom_rel (S.stateObj H) PUnit.unit ρ ρ).mpr rfl⟩

/-- Inverse left-unitor tasks on substrates are possible. -/
theorem leftUnitor_inv (S : ChoiceOfSubstrates C) (H : S.Substrate) :
    IsPossibleTask S H (𝟙_ S.Substrate ⊗ H)
      ((λ_ (S.stateObj H)).inv ≫
        (S.unitStateRelIso.hom ▷ S.stateObj H) ≫
          (S.tensorStateRelIso (𝟙_ S.Substrate) H).hom) := by
  suffices h : (λ_ (S.stateObj H)).inv ≫ (S.unitStateRelIso.hom ▷ S.stateObj H) ≫
        (S.tensorStateRelIso (𝟙_ S.Substrate) H).hom =
      inducedTask S H (𝟙_ S.Substrate ⊗ H) (λ_ H.obj).inv (IsTaskInducing.leftUnitor_inv S H) by
    rw [h]
    exact of_isTaskInducing (S := S) (H := H) (K := 𝟙_ S.Substrate ⊗ H)
      (λ_ H.obj).inv (IsTaskInducing.leftUnitor_inv S H)
  apply ofType_hom_ext
  intro ρ s
  obtain ⟨⟨u, ρ'⟩, rfl⟩ := (S.tensorStateEquiv (𝟙_ S.Substrate) H).surjective s
  have hu : u.1 = 𝟙 (𝟙_ C) := S.coe_unit_state_eq u
  rw [mem_inducedTask_rel, ChoiceOfSubstrates.tensorStateEquiv_apply_coe, hu,
    comp_leftUnitor_inv_eq_tensorState]
  constructor
  · rintro ⟨⟨v, ρ₁⟩, h₁, ⟨u₁, ρ₂⟩, h₂, h₃⟩
    have hρ₁ := (mem_leftUnitor_inv_rel (S.stateObj H) ρ v ρ₁).mp h₁
    subst hρ₁
    rcases (mem_whiskerRight_rel S.unitStateRelIso.hom (S.stateObj H) v ρ u₁ ρ₂).mp h₂
      with ⟨hu₁, rfl⟩
    have hu₁' := (S.mem_unitStateRelIso_hom_rel v u₁).mp hu₁
    have h₃' := (S.mem_tensorStateRelIso_hom_rel (𝟙_ S.Substrate) H (u₁, ρ) _).mp h₃
    rwa [ChoiceOfSubstrates.tensorStateEquiv_apply_coe, hu₁', hu] at h₃'
  · intro heq
    exact ⟨(PUnit.unit, ρ), (mem_leftUnitor_inv_rel (S.stateObj H) ρ PUnit.unit ρ).mpr rfl,
      (u, ρ),
      (mem_whiskerRight_rel S.unitStateRelIso.hom (S.stateObj H) PUnit.unit ρ u ρ).mpr
        ⟨(S.mem_unitStateRelIso_hom_rel PUnit.unit u).mpr hu, rfl⟩,
      (S.mem_tensorStateRelIso_hom_rel (𝟙_ S.Substrate) H (u, ρ) _).mpr
        (by rw [ChoiceOfSubstrates.tensorStateEquiv_apply_coe, hu]; exact heq)⟩

/-- Forward right-unitor tasks on substrates are possible. -/
theorem rightUnitor_hom (S : ChoiceOfSubstrates C) (H : S.Substrate) :
    IsPossibleTask S (H ⊗ 𝟙_ S.Substrate) H
      ((S.tensorStateRelIso H (𝟙_ S.Substrate)).inv ≫
        (S.stateObj H ◁ S.unitStateRelIso.inv) ≫ (ρ_ (S.stateObj H)).hom) := by
  suffices h : (S.tensorStateRelIso H (𝟙_ S.Substrate)).inv ≫
        (S.stateObj H ◁ S.unitStateRelIso.inv) ≫ (ρ_ (S.stateObj H)).hom =
      inducedTask S (H ⊗ 𝟙_ S.Substrate) H (ρ_ H.obj).hom (IsTaskInducing.rightUnitor_hom S H) by
    rw [h]
    exact of_isTaskInducing (S := S) (H := H ⊗ 𝟙_ S.Substrate) (K := H)
      (ρ_ H.obj).hom (IsTaskInducing.rightUnitor_hom S H)
  apply ofType_hom_ext
  intro s ρ'
  obtain ⟨⟨ρ, u⟩, rfl⟩ := (S.tensorStateEquiv H (𝟙_ S.Substrate)).surjective s
  rw [mem_inducedTask_rel, ChoiceOfSubstrates.tensorStateEquiv_apply_coe, S.coe_unit_state_eq u,
    tensorState_id_right]
  constructor
  · rintro ⟨⟨ρ₁, u₁⟩, h₁, ⟨ρ₂, v⟩, h₂, h₃⟩
    rcases Prod.ext_iff.mp ((S.tensorState_coe_inj (p := (ρ, u)) (q := (ρ₁, u₁))).mp
      ((S.mem_tensorStateRelIso_inv_rel H (𝟙_ S.Substrate) _ (ρ₁, u₁)).mp h₁)) with ⟨rfl, _⟩
    rcases (mem_whiskerLeft_rel (S.stateObj H) S.unitStateRelIso.inv ρ ρ₂ u₁ v).mp h₂
      with ⟨rfl, _⟩
    exact congrArg Subtype.val ((mem_rightUnitor_hom_rel (S.stateObj H) ρ v ρ').mp h₃)
  · intro heq
    have hρ : ρ = ρ' := Subtype.ext heq
    subst hρ
    exact ⟨(ρ, u), (S.mem_tensorStateRelIso_inv_rel H (𝟙_ S.Substrate) _ (ρ, u)).mpr rfl,
      (ρ, PUnit.unit),
      (mem_whiskerLeft_rel (S.stateObj H) S.unitStateRelIso.inv ρ ρ u PUnit.unit).mpr
        ⟨rfl, S.mem_unitStateRelIso_inv_rel u PUnit.unit⟩,
      (mem_rightUnitor_hom_rel (S.stateObj H) ρ PUnit.unit ρ).mpr rfl⟩

/-- Inverse right-unitor tasks on substrates are possible. -/
theorem rightUnitor_inv (S : ChoiceOfSubstrates C) (H : S.Substrate) :
    IsPossibleTask S H (H ⊗ 𝟙_ S.Substrate)
      ((ρ_ (S.stateObj H)).inv ≫
        (S.stateObj H ◁ S.unitStateRelIso.hom) ≫
          (S.tensorStateRelIso H (𝟙_ S.Substrate)).hom) := by
  suffices h : (ρ_ (S.stateObj H)).inv ≫ (S.stateObj H ◁ S.unitStateRelIso.hom) ≫
        (S.tensorStateRelIso H (𝟙_ S.Substrate)).hom =
      inducedTask S H (H ⊗ 𝟙_ S.Substrate) (ρ_ H.obj).inv (IsTaskInducing.rightUnitor_inv S H) by
    rw [h]
    exact of_isTaskInducing (S := S) (H := H) (K := H ⊗ 𝟙_ S.Substrate)
      (ρ_ H.obj).inv (IsTaskInducing.rightUnitor_inv S H)
  apply ofType_hom_ext
  intro ρ s
  obtain ⟨⟨ρ', u⟩, rfl⟩ := (S.tensorStateEquiv H (𝟙_ S.Substrate)).surjective s
  have hu : u.1 = 𝟙 (𝟙_ C) := S.coe_unit_state_eq u
  rw [mem_inducedTask_rel, ChoiceOfSubstrates.tensorStateEquiv_apply_coe, hu,
    comp_rightUnitor_inv_eq_tensorState]
  constructor
  · rintro ⟨⟨ρ₁, v⟩, h₁, ⟨ρ₂, u₁⟩, h₂, h₃⟩
    have hρ₁ := (mem_rightUnitor_inv_rel (S.stateObj H) ρ ρ₁ v).mp h₁
    subst hρ₁
    rcases (mem_whiskerLeft_rel (S.stateObj H) S.unitStateRelIso.hom ρ ρ₂ v u₁).mp h₂
      with ⟨rfl, hu₁⟩
    have hu₁' := (S.mem_unitStateRelIso_hom_rel v u₁).mp hu₁
    have h₃' := (S.mem_tensorStateRelIso_hom_rel H (𝟙_ S.Substrate) (ρ, u₁) _).mp h₃
    rwa [ChoiceOfSubstrates.tensorStateEquiv_apply_coe, hu₁', hu] at h₃'
  · intro heq
    exact ⟨(ρ, PUnit.unit), (mem_rightUnitor_inv_rel (S.stateObj H) ρ ρ PUnit.unit).mpr rfl,
      (ρ, u),
      (mem_whiskerLeft_rel (S.stateObj H) S.unitStateRelIso.hom ρ ρ PUnit.unit u).mpr
        ⟨rfl, (S.mem_unitStateRelIso_hom_rel PUnit.unit u).mpr hu⟩,
      (S.mem_tensorStateRelIso_hom_rel H (𝟙_ S.Substrate) (ρ, u) _).mpr
        (by rw [ChoiceOfSubstrates.tensorStateEquiv_apply_coe, hu]; exact heq)⟩

private theorem seqProcess_eval {H K L W₁ W₂ : C}
    {f : H ⊗ W₁ ⟶ K ⊗ W₁} {g : K ⊗ W₂ ⟶ L ⊗ W₂}
    {ρ : ProcessState C H} {γ₁ γ₁' : ProcessState C W₁} {γ₂ γ₂' : ProcessState C W₂}
    {σ : ProcessState C K} {τ : ProcessState C L}
    (hf : tensorState ρ γ₁ ≫ f = tensorState σ γ₁')
    (hg : tensorState σ γ₂ ≫ g = tensorState τ γ₂') :
    tensorState ρ (tensorState γ₁ γ₂) ≫
      ((α_ H W₁ W₂).inv ≫ (f ▷ W₂) ≫ (α_ K W₁ W₂).hom ≫
        (K ◁ (β_ W₁ W₂).hom) ≫ (α_ K W₂ W₁).inv ≫ (g ▷ W₁) ≫
          (α_ L W₂ W₁).hom ≫ (L ◁ (β_ W₂ W₁).hom)) =
      tensorState τ (tensorState γ₁' γ₂') := by
  calc tensorState ρ (tensorState γ₁ γ₂) ≫
        ((α_ H W₁ W₂).inv ≫ (f ▷ W₂) ≫ (α_ K W₁ W₂).hom ≫
          (K ◁ (β_ W₁ W₂).hom) ≫ (α_ K W₂ W₁).inv ≫ (g ▷ W₁) ≫
            (α_ L W₂ W₁).hom ≫ (L ◁ (β_ W₂ W₁).hom))
      = (tensorState (tensorState ρ γ₁) γ₂ ≫ (f ⊗ₘ 𝟙 W₂)) ≫
          (α_ K W₁ W₂).hom ≫ (K ◁ (β_ W₁ W₂).hom) ≫ (α_ K W₂ W₁).inv ≫
            (g ▷ W₁) ≫ (α_ L W₂ W₁).hom ≫ (L ◁ (β_ W₂ W₁).hom) := by
        rw [← Category.assoc, tensorState_associator_inv, tensorHom_id]
        simp only [Category.assoc]
    _ = (tensorState σ (tensorState γ₁' γ₂) ≫ (𝟙 K ⊗ₘ (β_ W₁ W₂).hom)) ≫
          (α_ K W₂ W₁).inv ≫ (g ▷ W₁) ≫ (α_ L W₂ W₁).hom ≫ (L ◁ (β_ W₂ W₁).hom) := by
        rw [tensorState_comp_tensorHom, Category.comp_id, hf, ← Category.assoc,
          tensorState_associator_hom, id_tensorHom]
        simp only [Category.assoc]
    _ = (tensorState (tensorState σ γ₂) γ₁' ≫ (g ⊗ₘ 𝟙 W₁)) ≫
          (α_ L W₂ W₁).hom ≫ (L ◁ (β_ W₂ W₁).hom) := by
        rw [tensorState_comp_tensorHom, Category.comp_id, tensorState_braiding, ← Category.assoc,
          tensorState_associator_inv, tensorHom_id]
        simp only [Category.assoc]
    _ = tensorState τ (tensorState γ₁' γ₂') := by
        rw [tensorState_comp_tensorHom, Category.comp_id, hg, ← Category.assoc,
          tensorState_associator_hom, ← id_tensorHom, tensorState_comp_tensorHom,
          Category.comp_id, tensorState_braiding]

/-- Sequential composition `A ≫ B` of possible tasks `A` (with constructor `W₁`) and `B` (with
constructor `W₂`) is possible, witnessed by the composite constructor `W₁ ⊗ W₂`. -/
theorem comp {H K L : S.Substrate} {A : S.stateObj H ⟶ S.stateObj K}
    {B : S.stateObj K ⟶ S.stateObj L}
    (hA : IsPossibleTask S H K A) (hB : IsPossibleTask S K L B) :
    IsPossibleTask S H L (A ≫ B) := by
  rw [isPossibleTask_iff_statewise] at hA hB ⊢
  rcases hA with ⟨W₁, P₁, f, hf, hA_real, hA_pres⟩
  rcases hB with ⟨W₂, P₂, g, hg, hB_real, hB_pres⟩
  let W : S.Substrate := W₁ ⊗ W₂
  let P : Set (S.StateType W) := S.tensorStateEquiv W₁ W₂ '' (P₁ ×ˢ P₂)
  let h : (H ⊗ W).obj ⟶ (L ⊗ W).obj :=
    (α_ H.obj W₁.obj W₂.obj).inv ≫ (f ▷ W₂.obj) ≫ (α_ K.obj W₁.obj W₂.obj).hom ≫
      (K.obj ◁ (β_ W₁.obj W₂.obj).hom) ≫ (α_ K.obj W₂.obj W₁.obj).inv ≫
        (g ▷ W₁.obj) ≫ (α_ L.obj W₂.obj W₁.obj).hom ≫ (L.obj ◁ (β_ W₂.obj W₁.obj).hom)
  have hh : IsTaskInducing S (H ⊗ W) (L ⊗ W) h :=
    (IsTaskInducing.associator_inv S H W₁ W₂).comp S <| (hf.whiskerRight S W₂).comp S <|
      (IsTaskInducing.associator_hom S K W₁ W₂).comp S <|
        (IsTaskInducing.whiskerLeft S K (IsTaskInducing.braiding_hom S W₁ W₂)).comp S <|
          (IsTaskInducing.associator_inv S K W₂ W₁).comp S <| (hg.whiskerRight S W₁).comp S <|
            (IsTaskInducing.associator_hom S L W₂ W₁).comp S <|
              IsTaskInducing.whiskerLeft S L (IsTaskInducing.braiding_hom S W₂ W₁)
  refine ⟨W, P, h, hh, ?_, ?_⟩
  · intro ρ τ
    constructor
    · rintro ⟨σ, hρσ, hστ⟩
      rcases (hA_real ρ σ).mp hρσ with ⟨γ₁, hγ₁, γ₁', heqf⟩
      rcases (hB_real σ τ).mp hστ with ⟨γ₂, hγ₂, γ₂', heqg⟩
      refine ⟨S.tensorStateEquiv W₁ W₂ (γ₁, γ₂), ⟨(γ₁, γ₂), ⟨hγ₁, hγ₂⟩, rfl⟩,
        S.tensorStateEquiv W₁ W₂ (γ₁', γ₂'), ?_⟩
      simpa [h, ChoiceOfSubstrates.tensorStateEquiv_apply_coe] using seqProcess_eval heqf heqg
    · rintro ⟨γ, ⟨⟨γ₁, γ₂⟩, ⟨hγ₁, hγ₂⟩, rfl⟩, γ', heqh⟩
      obtain ⟨⟨γ₁', γ₂'⟩, rfl⟩ := (S.tensorStateEquiv W₁ W₂).surjective γ'
      let out₁ := (S.tensorStateEquiv K W₁).symm ⟨tensorState ρ.1 γ₁.1 ≫ f,
        (isTaskInducing_def S (H ⊗ W₁) (K ⊗ W₁) f).mp hf _
          (S.tensorState_mem_stateSet ρ.2 γ₁.2)⟩
      have heqf : tensorState ρ.1 γ₁.1 ≫ f = tensorState out₁.1.1 out₁.2.1 :=
        (S.tensorStateEquiv_symm_eq_iff K W₁ _ out₁.1 out₁.2).mp rfl
      let out₂ := (S.tensorStateEquiv L W₂).symm ⟨tensorState out₁.1.1 γ₂.1 ≫ g,
        (isTaskInducing_def S (K ⊗ W₂) (L ⊗ W₂) g).mp hg _
          (S.tensorState_mem_stateSet out₁.1.2 γ₂.2)⟩
      have heqg : tensorState out₁.1.1 γ₂.1 ≫ g = tensorState out₂.1.1 out₂.2.1 :=
        (S.tensorStateEquiv_symm_eq_iff L W₂ _ out₂.1 out₂.2).mp rfl
      have heval : tensorState ρ.1 (tensorState γ₁.1 γ₂.1) ≫ h =
          tensorState out₂.1.1 (tensorState out₁.2.1 out₂.2.1) := seqProcess_eval heqf heqg
      simp only [ChoiceOfSubstrates.tensorStateEquiv_apply_coe] at heqh
      rw [heval] at heqh
      rcases Prod.ext_iff.mp ((S.tensorState_coe_inj
        (p := (out₂.1, S.tensorStateEquiv W₁ W₂ (out₁.2, out₂.2)))
        (q := (τ, S.tensorStateEquiv W₁ W₂ (γ₁', γ₂')))).mp heqh) with ⟨rfl, _⟩
      exact ⟨out₁.1, (hA_real ρ out₁.1).mpr ⟨γ₁, hγ₁, out₁.2, heqf⟩,
        (hB_real out₁.1 out₂.1).mpr ⟨γ₂, hγ₂, out₂.2, heqg⟩⟩
  · rintro ρ γ ⟨⟨γ₁, γ₂⟩, ⟨hγ₁, hγ₂⟩, rfl⟩ τ γ' heqh
    obtain ⟨⟨γ₁', γ₂'⟩, rfl⟩ := (S.tensorStateEquiv W₁ W₂).surjective γ'
    let out₁ := (S.tensorStateEquiv K W₁).symm ⟨tensorState ρ.1 γ₁.1 ≫ f,
      (isTaskInducing_def S (H ⊗ W₁) (K ⊗ W₁) f).mp hf _
        (S.tensorState_mem_stateSet ρ.2 γ₁.2)⟩
    have heqf : tensorState ρ.1 γ₁.1 ≫ f = tensorState out₁.1.1 out₁.2.1 :=
      (S.tensorStateEquiv_symm_eq_iff K W₁ _ out₁.1 out₁.2).mp rfl
    let out₂ := (S.tensorStateEquiv L W₂).symm ⟨tensorState out₁.1.1 γ₂.1 ≫ g,
      (isTaskInducing_def S (K ⊗ W₂) (L ⊗ W₂) g).mp hg _
        (S.tensorState_mem_stateSet out₁.1.2 γ₂.2)⟩
    have heqg : tensorState out₁.1.1 γ₂.1 ≫ g = tensorState out₂.1.1 out₂.2.1 :=
      (S.tensorStateEquiv_symm_eq_iff L W₂ _ out₂.1 out₂.2).mp rfl
    have heval : tensorState ρ.1 (tensorState γ₁.1 γ₂.1) ≫ h =
        tensorState out₂.1.1 (tensorState out₁.2.1 out₂.2.1) := seqProcess_eval heqf heqg
    simp only [ChoiceOfSubstrates.tensorStateEquiv_apply_coe] at heqh
    rw [heval] at heqh
    rcases Prod.ext_iff.mp ((S.tensorState_coe_inj
      (p := (out₂.1, S.tensorStateEquiv W₁ W₂ (out₁.2, out₂.2)))
      (q := (τ, S.tensorStateEquiv W₁ W₂ (γ₁', γ₂')))).mp heqh) with ⟨_, hγpair⟩
    rcases Prod.ext_iff.mp ((S.tensorStateEquiv W₁ W₂).injective hγpair) with ⟨rfl, rfl⟩
    exact ⟨(out₁.2, out₂.2),
      ⟨hA_pres ρ γ₁ hγ₁ out₁.1 out₁.2 heqf, hB_pres out₁.1 γ₂ hγ₂ out₂.1 out₂.2 heqg⟩, rfl⟩

private theorem tensorState_tensorμ {H₁ H₂ W₁ W₂ : C}
    (ρ₁ : ProcessState C H₁) (ρ₂ : ProcessState C H₂)
    (γ₁ : ProcessState C W₁) (γ₂ : ProcessState C W₂) :
    tensorState (tensorState ρ₁ ρ₂) (tensorState γ₁ γ₂) ≫ tensorμ H₁ H₂ W₁ W₂ =
      tensorState (tensorState ρ₁ γ₁) (tensorState ρ₂ γ₂) := by
  dsimp only [tensorμ]
  simp only [← Category.assoc]
  rw [tensorState_associator_hom, ← id_tensorHom, tensorState_comp_tensorHom, Category.comp_id,
    tensorState_associator_inv, ← id_tensorHom, ← tensorHom_id, tensorState_comp_tensorHom,
    Category.comp_id, tensorState_comp_tensorHom, Category.comp_id, tensorState_braiding,
    ← id_tensorHom, tensorState_comp_tensorHom, Category.comp_id, tensorState_associator_hom,
    tensorState_associator_inv]

private theorem parProcess_eval {H₁ H₂ K₁ K₂ W₁ W₂ : C}
    {f₁ : H₁ ⊗ W₁ ⟶ K₁ ⊗ W₁} {f₂ : H₂ ⊗ W₂ ⟶ K₂ ⊗ W₂}
    {ρ₁ : ProcessState C H₁} {ρ₂ : ProcessState C H₂}
    {γ₁ γ₁' : ProcessState C W₁} {γ₂ γ₂' : ProcessState C W₂}
    {ρ₁' : ProcessState C K₁} {ρ₂' : ProcessState C K₂}
    (hf₁ : tensorState ρ₁ γ₁ ≫ f₁ = tensorState ρ₁' γ₁')
    (hf₂ : tensorState ρ₂ γ₂ ≫ f₂ = tensorState ρ₂' γ₂') :
    tensorState (tensorState ρ₁ ρ₂) (tensorState γ₁ γ₂) ≫
      (tensorμ H₁ H₂ W₁ W₂ ≫ (f₁ ⊗ₘ f₂) ≫ tensorδ K₁ K₂ W₁ W₂) =
      tensorState (tensorState ρ₁' ρ₂') (tensorState γ₁' γ₂') := by
  have hδ : tensorState (tensorState ρ₁' γ₁') (tensorState ρ₂' γ₂') ≫ tensorδ K₁ K₂ W₁ W₂ =
      tensorState (tensorState ρ₁' ρ₂') (tensorState γ₁' γ₂') := by
    rw [← tensorState_tensorμ ρ₁' ρ₂' γ₁' γ₂', Category.assoc, tensorμ_tensorδ, Category.comp_id]
  rw [← Category.assoc, ← Category.assoc, tensorState_tensorμ, Category.assoc,
    ← Category.assoc, tensorState_comp_tensorHom, hf₁, hf₂, hδ]

private theorem isTaskInducing_tensorμ (H₁ H₂ W₁ W₂ : S.Substrate) :
    IsTaskInducing S ((H₁ ⊗ H₂) ⊗ (W₁ ⊗ W₂)) ((H₁ ⊗ W₁) ⊗ (H₂ ⊗ W₂))
      (tensorμ H₁.obj H₂.obj W₁.obj W₂.obj) :=
  (IsTaskInducing.associator_hom S H₁ H₂ (W₁ ⊗ W₂)).comp S <|
    (IsTaskInducing.whiskerLeft S H₁ (IsTaskInducing.associator_inv S H₂ W₁ W₂)).comp S <|
      (IsTaskInducing.whiskerLeft S H₁
        ((IsTaskInducing.braiding_hom S H₂ W₁).whiskerRight S W₂)).comp S <|
        (IsTaskInducing.whiskerLeft S H₁ (IsTaskInducing.associator_hom S W₁ H₂ W₂)).comp S <|
          IsTaskInducing.associator_inv S H₁ W₁ (H₂ ⊗ W₂)

private theorem isTaskInducing_tensorδ (K₁ K₂ W₁ W₂ : S.Substrate) :
    IsTaskInducing S ((K₁ ⊗ W₁) ⊗ (K₂ ⊗ W₂)) ((K₁ ⊗ K₂) ⊗ (W₁ ⊗ W₂))
      (tensorδ K₁.obj K₂.obj W₁.obj W₂.obj) :=
  (IsTaskInducing.associator_hom S K₁ W₁ (K₂ ⊗ W₂)).comp S <|
    (IsTaskInducing.whiskerLeft S K₁ (IsTaskInducing.associator_inv S W₁ K₂ W₂)).comp S <|
      (IsTaskInducing.whiskerLeft S K₁
        ((IsTaskInducing.braiding_inv S K₂ W₁).whiskerRight S W₂)).comp S <|
        (IsTaskInducing.whiskerLeft S K₁ (IsTaskInducing.associator_hom S K₂ W₁ W₂)).comp S <|
          IsTaskInducing.associator_inv S K₁ K₂ (W₁ ⊗ W₂)

/-- Parallel composition of possible tasks `A₁ : Γ_{H₁} ⟶ Γ_{K₁}` (with constructor `W₁`) and
`A₂ : Γ_{H₂} ⟶ Γ_{K₂}` (with constructor `W₂`), transported to `Γ_{H₁ ⊗ H₂} ⟶ Γ_{K₁ ⊗ K₂}`, is
possible, witnessed by the composite constructor `W₁ ⊗ W₂`. -/
theorem tensor {H₁ H₂ K₁ K₂ : S.Substrate}
    {A₁ : S.stateObj H₁ ⟶ S.stateObj K₁} {A₂ : S.stateObj H₂ ⟶ S.stateObj K₂}
    (hA₁ : IsPossibleTask S H₁ K₁ A₁) (hA₂ : IsPossibleTask S H₂ K₂ A₂) :
    IsPossibleTask S (H₁ ⊗ H₂) (K₁ ⊗ K₂)
      ((S.tensorStateRelIso H₁ H₂).inv ≫ (A₁ ⊗ₘ A₂) ≫ (S.tensorStateRelIso K₁ K₂).hom) := by
  rw [isPossibleTask_iff_statewise] at hA₁ hA₂ ⊢
  rcases hA₁ with ⟨W₁, P₁, f₁, hf₁, hA₁_real, hA₁_pres⟩
  rcases hA₂ with ⟨W₂, P₂, f₂, hf₂, hA₂_real, hA₂_pres⟩
  let W : S.Substrate := W₁ ⊗ W₂
  let P : Set (S.StateType W) := S.tensorStateEquiv W₁ W₂ '' (P₁ ×ˢ P₂)
  let h : ((H₁ ⊗ H₂) ⊗ W).obj ⟶ ((K₁ ⊗ K₂) ⊗ W).obj :=
    tensorμ H₁.obj H₂.obj W₁.obj W₂.obj ≫ (f₁ ⊗ₘ f₂) ≫ tensorδ K₁.obj K₂.obj W₁.obj W₂.obj
  have hh : IsTaskInducing S ((H₁ ⊗ H₂) ⊗ W) ((K₁ ⊗ K₂) ⊗ W) h :=
    (isTaskInducing_tensorμ H₁ H₂ W₁ W₂).comp S
      ((hf₁.tensorHom S hf₂).comp S (isTaskInducing_tensorδ K₁ K₂ W₁ W₂))
  refine ⟨W, P, h, hh, ?_, ?_⟩
  · intro s t
    obtain ⟨⟨ρ₁, ρ₂⟩, rfl⟩ := (S.tensorStateEquiv H₁ H₂).surjective s
    obtain ⟨⟨ρ₁', ρ₂'⟩, rfl⟩ := (S.tensorStateEquiv K₁ K₂).surjective t
    have hmem_par :
        (S.tensorStateEquiv H₁ H₂ (ρ₁, ρ₂), S.tensorStateEquiv K₁ K₂ (ρ₁', ρ₂')) ∈
          ((S.tensorStateRelIso H₁ H₂).inv ≫ (A₁ ⊗ₘ A₂) ≫
            (S.tensorStateRelIso K₁ K₂).hom).rel ↔
          (ρ₁, ρ₁') ∈ A₁.rel ∧ (ρ₂, ρ₂') ∈ A₂.rel := by
      constructor
      · rintro ⟨⟨u₁, u₂⟩, h₁, ⟨v₁, v₂⟩, h₂, h₃⟩
        rcases Prod.ext_iff.mp ((S.tensorState_coe_inj (p := (ρ₁, ρ₂)) (q := (u₁, u₂))).mp
          ((S.mem_tensorStateRelIso_inv_rel H₁ H₂ _ (u₁, u₂)).mp h₁)) with ⟨rfl, rfl⟩
        rcases Prod.ext_iff.mp ((S.tensorState_coe_inj (p := (v₁, v₂)) (q := (ρ₁', ρ₂'))).mp
          ((S.mem_tensorStateRelIso_hom_rel K₁ K₂ (v₁, v₂) _).mp h₃)) with ⟨rfl, rfl⟩
        exact (mem_tensorHom_rel A₁ A₂ ρ₁ ρ₂ v₁ v₂).mp h₂
      · exact fun ⟨h₁, h₂⟩ =>
          ⟨(ρ₁, ρ₂), (S.mem_tensorStateRelIso_inv_rel H₁ H₂ _ (ρ₁, ρ₂)).mpr rfl,
            (ρ₁', ρ₂'), (mem_tensorHom_rel A₁ A₂ ρ₁ ρ₂ ρ₁' ρ₂').mpr ⟨h₁, h₂⟩,
            (S.mem_tensorStateRelIso_hom_rel K₁ K₂ (ρ₁', ρ₂') _).mpr rfl⟩
    rw [hmem_par]
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases (hA₁_real ρ₁ ρ₁').mp h₁ with ⟨γ₁, hγ₁, γ₁', heq₁⟩
      rcases (hA₂_real ρ₂ ρ₂').mp h₂ with ⟨γ₂, hγ₂, γ₂', heq₂⟩
      refine ⟨S.tensorStateEquiv W₁ W₂ (γ₁, γ₂), ⟨(γ₁, γ₂), ⟨hγ₁, hγ₂⟩, rfl⟩,
        S.tensorStateEquiv W₁ W₂ (γ₁', γ₂'), ?_⟩
      simpa [h, ChoiceOfSubstrates.tensorStateEquiv_apply_coe] using parProcess_eval heq₁ heq₂
    · rintro ⟨γ, ⟨⟨γ₁, γ₂⟩, ⟨hγ₁, hγ₂⟩, rfl⟩, γ', heqh⟩
      obtain ⟨⟨γ₁', γ₂'⟩, rfl⟩ := (S.tensorStateEquiv W₁ W₂).surjective γ'
      let out₁ := (S.tensorStateEquiv K₁ W₁).symm ⟨tensorState ρ₁.1 γ₁.1 ≫ f₁,
        (isTaskInducing_def S (H₁ ⊗ W₁) (K₁ ⊗ W₁) f₁).mp hf₁ _
          (S.tensorState_mem_stateSet ρ₁.2 γ₁.2)⟩
      have heq₁ : tensorState ρ₁.1 γ₁.1 ≫ f₁ = tensorState out₁.1.1 out₁.2.1 :=
        (S.tensorStateEquiv_symm_eq_iff K₁ W₁ _ out₁.1 out₁.2).mp rfl
      let out₂ := (S.tensorStateEquiv K₂ W₂).symm ⟨tensorState ρ₂.1 γ₂.1 ≫ f₂,
        (isTaskInducing_def S (H₂ ⊗ W₂) (K₂ ⊗ W₂) f₂).mp hf₂ _
          (S.tensorState_mem_stateSet ρ₂.2 γ₂.2)⟩
      have heq₂ : tensorState ρ₂.1 γ₂.1 ≫ f₂ = tensorState out₂.1.1 out₂.2.1 :=
        (S.tensorStateEquiv_symm_eq_iff K₂ W₂ _ out₂.1 out₂.2).mp rfl
      have heval : tensorState (tensorState ρ₁.1 ρ₂.1) (tensorState γ₁.1 γ₂.1) ≫ h =
          tensorState (tensorState out₁.1.1 out₂.1.1) (tensorState out₁.2.1 out₂.2.1) :=
        parProcess_eval heq₁ heq₂
      simp only [ChoiceOfSubstrates.tensorStateEquiv_apply_coe] at heqh
      rw [heval] at heqh
      rcases Prod.ext_iff.mp ((S.tensorState_coe_inj
        (p := (S.tensorStateEquiv K₁ K₂ (out₁.1, out₂.1),
          S.tensorStateEquiv W₁ W₂ (out₁.2, out₂.2)))
        (q := (S.tensorStateEquiv K₁ K₂ (ρ₁', ρ₂'),
          S.tensorStateEquiv W₁ W₂ (γ₁', γ₂')))).mp heqh) with ⟨hρpair, _⟩
      rcases Prod.ext_iff.mp ((S.tensorStateEquiv K₁ K₂).injective hρpair) with ⟨rfl, rfl⟩
      exact ⟨(hA₁_real ρ₁ out₁.1).mpr ⟨γ₁, hγ₁, out₁.2, heq₁⟩,
        (hA₂_real ρ₂ out₂.1).mpr ⟨γ₂, hγ₂, out₂.2, heq₂⟩⟩
  · rintro s γ ⟨⟨γ₁, γ₂⟩, ⟨hγ₁, hγ₂⟩, rfl⟩ t γ' heqh
    obtain ⟨⟨ρ₁, ρ₂⟩, rfl⟩ := (S.tensorStateEquiv H₁ H₂).surjective s
    obtain ⟨⟨ρ₁', ρ₂'⟩, rfl⟩ := (S.tensorStateEquiv K₁ K₂).surjective t
    obtain ⟨⟨γ₁', γ₂'⟩, rfl⟩ := (S.tensorStateEquiv W₁ W₂).surjective γ'
    let out₁ := (S.tensorStateEquiv K₁ W₁).symm ⟨tensorState ρ₁.1 γ₁.1 ≫ f₁,
      (isTaskInducing_def S (H₁ ⊗ W₁) (K₁ ⊗ W₁) f₁).mp hf₁ _
        (S.tensorState_mem_stateSet ρ₁.2 γ₁.2)⟩
    have heq₁ : tensorState ρ₁.1 γ₁.1 ≫ f₁ = tensorState out₁.1.1 out₁.2.1 :=
      (S.tensorStateEquiv_symm_eq_iff K₁ W₁ _ out₁.1 out₁.2).mp rfl
    let out₂ := (S.tensorStateEquiv K₂ W₂).symm ⟨tensorState ρ₂.1 γ₂.1 ≫ f₂,
      (isTaskInducing_def S (H₂ ⊗ W₂) (K₂ ⊗ W₂) f₂).mp hf₂ _
        (S.tensorState_mem_stateSet ρ₂.2 γ₂.2)⟩
    have heq₂ : tensorState ρ₂.1 γ₂.1 ≫ f₂ = tensorState out₂.1.1 out₂.2.1 :=
      (S.tensorStateEquiv_symm_eq_iff K₂ W₂ _ out₂.1 out₂.2).mp rfl
    have heval : tensorState (tensorState ρ₁.1 ρ₂.1) (tensorState γ₁.1 γ₂.1) ≫ h =
        tensorState (tensorState out₁.1.1 out₂.1.1) (tensorState out₁.2.1 out₂.2.1) :=
      parProcess_eval heq₁ heq₂
    simp only [ChoiceOfSubstrates.tensorStateEquiv_apply_coe] at heqh
    rw [heval] at heqh
    rcases Prod.ext_iff.mp ((S.tensorState_coe_inj
      (p := (S.tensorStateEquiv K₁ K₂ (out₁.1, out₂.1),
        S.tensorStateEquiv W₁ W₂ (out₁.2, out₂.2)))
      (q := (S.tensorStateEquiv K₁ K₂ (ρ₁', ρ₂'),
        S.tensorStateEquiv W₁ W₂ (γ₁', γ₂')))).mp heqh) with ⟨_, hγpair⟩
    rcases Prod.ext_iff.mp ((S.tensorStateEquiv W₁ W₂).injective hγpair) with ⟨rfl, rfl⟩
    exact ⟨(out₁.2, out₂.2),
      ⟨hA₁_pres ρ₁ γ₁ hγ₁ out₁.1 out₁.2 heq₁, hA₂_pres ρ₂ γ₂ hγ₂ out₂.1 out₂.2 heq₂⟩, rfl⟩

end Closure

end IsPossibleTask

end Papers.arxiv_2401_05364
