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

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Papers.arxiv_2407_21129.DifferenceOperator
public import Papers.arxiv_2407_21129.ReducedPowers

import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.Data.Fintype.Powerset

/-!
# Differences of Reduced Power Functors

Formalization of Section 4.4 (`Section4.tex`, lines 604–776) of
Robert Paré, *Taut functors and the difference operator* (`arXiv:2407.21129`):

* Partial-function model of `(X + 1)^ℱ` (`PartialMap`, `partialMapSetoid`,
  `reducedPowerShiftEquivPartialMapQuotient`, lines 607–618).
* Filter-equivalence of subsets `filterSubsetSetoid` (`A₀ ≈ B₀ ↔ (A₀ ∩ B₀) ∪ (A₀ᶜ ∩ B₀ᶜ) ∈ ℱ`,
  equivalently `A₀ =ᶠ[ℱ] B₀`) and identifications of `(1 + 1)^ℱ` and `2^ℱ` with
  `Quotient (filterSubsetSetoid ℱ)` (`reducedPowerShiftUnitEquivQuotient`,
  `reducedPowerTwoEquivQuotient`, lines 620–626).
* Partition of `(X + 1)^ℱ` into fibers `reducedPowerShiftFiber ℱ q`
  (`shiftReducedPowerGermIsoCoprod`, lines 628–637), the restricted filter
  `restrictedFilter ℱ A₀` (`{ A₁ ⊆ A₀ | A₁ ∪ A₀ᶜ ∈ ℱ } = Filter.comap Subtype.val ℱ`,
  lines 639–643), and Proposition (`Section4.tex`, lines 646–702) identifying the `[A₀]`-fiber with
  the reduced power by `restrictedFilter ℱ A₀` (`reducedPowerShiftFiberIsoGerm`,
  `reducedPowerShiftFiberIsoColimit`).
* Corollary (`Section4.tex`, lines 705–720): `Δ[X^ℱ]` decomposes as the coproduct of
  `X^{ℱ_{A₀}}` over equivalence classes `[A₀] ≠ [A]` (`deltaReducedPowerGermIso`,
  `deltaReducedPowerColimitIso`).
* Corollary (`Section4.tex`, lines 725–751): for any ultrafilter `𝒰`, `Δ[X^𝒰] ≅ 1`
  (`deltaReducedPowerUltrafilterIso`, `deltaReducedPowerColimitUltrafilterIso`).
* Concluding remarks (`Section4.tex`, lines 755–776): a non-principal ultrafilter `𝒰` on
  `ULift ℕ` yields functors `X` and `X^𝒰` with isomorphic finite differences `≅ 1` that do not
  differ by a constant (`deltaNonPrincipalUltrafilterIsoId`,
  `not_iso_id_coprod_const_nonPrincipalUltrafilter`,
  `not_iso_nonPrincipalUltrafilter_coprod_const_id`), reduced power series
  `∑_{i ∈ I} C_i × X^{ℱ_i}` are taut and closed under `Δ` (`reducedPowerSeriesFunctor`,
  `isTaut_reducedPowerSeriesFunctor`, `deltaReducedPowerSeriesIso`,
  `reducedPowerSeries_delta_closed`, lines 759–765), and every filter on a finite set is principal
  (`filter_eq_principal_sInter_of_finite`, `filter_eq_principal_of_finite`,
  `reducedPowerColimitFiniteIso`, `reducedPowerGermFiniteIso`).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits

section PartialFunctionsAndSubsetQuotient

universe u

/-- A partial map from `A` to `X`, represented as a subset `A₀ : Set A` together with `f : ↥A₀ → X`
(`Section4.tex`, lines 608–610). -/
abbrev PartialMap (A X : Type u) : Type u := Σ A₀ : Set A, ↥A₀ → X

/-- Extension of a partial map `⟨A₀, f⟩ : PartialMap A X` to a total map `A → X ⊕ PUnit`. -/
noncomputable def PartialMap.toShiftFn {A X : Type u} (p : PartialMap A X) :
    A → shiftFunctor.obj X := by
  classical
  exact fun a ↦ if ha : a ∈ p.1 then .inl (p.2 ⟨a, ha⟩) else .inr PUnit.unit

private lemma partialMap_toShiftFn_eq_iff {A X : Type u} (p q : PartialMap A X) (a : A) :
    p.toShiftFn a = q.toShiftFn a ↔
      (∃ (ha : a ∈ p.1) (hb : a ∈ q.1), p.2 ⟨a, ha⟩ = q.2 ⟨a, hb⟩) ∨ (a ∈ p.1ᶜ ∧ a ∈ q.1ᶜ) := by
  classical
  dsimp [PartialMap.toShiftFn]
  by_cases ha : a ∈ p.1 <;> by_cases hb : a ∈ q.1 <;> simp [ha, hb]

/-- Filter equivalence relation on `PartialMap A X` (`Section4.tex`, lines 611–618):
`⟨A₀, f⟩ ≈ ⟨B₀, g⟩` iff `{ a ∈ A₀ ∩ B₀ | f a = g a } ∪ (A₀ᶜ ∩ B₀ᶜ) ∈ ℱ`. -/
@[instance_reducible]
def partialMapSetoid {A : Type u} (ℱ : Filter A) (X : Type u) : Setoid (PartialMap A X) where
  r p q :=
    { a : A | ∃ (ha : a ∈ p.1) (hb : a ∈ q.1), p.2 ⟨a, ha⟩ = q.2 ⟨a, hb⟩ } ∪ (p.1ᶜ ∩ q.1ᶜ) ∈ ℱ
  iseqv := by
    have hiff : ∀ p q : PartialMap A X,
        ({ a : A | ∃ (ha : a ∈ p.1) (hb : a ∈ q.1), p.2 ⟨a, ha⟩ = q.2 ⟨a, hb⟩ } ∪
          (p.1ᶜ ∩ q.1ᶜ) ∈ ℱ) ↔ p.toShiftFn =ᶠ[ℱ] q.toShiftFn := fun p q ↦ by
      rw [show { a : A | ∃ (ha : a ∈ p.1) (hb : a ∈ q.1), p.2 ⟨a, ha⟩ = q.2 ⟨a, hb⟩ } ∪
          (p.1ᶜ ∩ q.1ᶜ) = { a : A | p.toShiftFn a = q.toShiftFn a } from
        Set.ext fun a ↦ (partialMap_toShiftFn_eq_iff p q a).symm]
      rfl
    exact ⟨fun p ↦ (hiff p p).2 Filter.EventuallyEq.rfl,
      fun {p q} h ↦ (hiff q p).2 ((hiff p q).1 h).symm,
      fun {p q r} h₁ h₂ ↦ (hiff p r).2 (((hiff p q).1 h₁).trans ((hiff q r).1 h₂))⟩

/-- Identification of `(X + 1)^ℱ` with equivalence classes of partial functions `A ↩ A₀ → X`
(`Section4.tex`, lines 607–618). -/
@[no_expose] noncomputable def reducedPowerShiftEquivPartialMapQuotient {A : Type u} (ℱ : Filter A)
    (X : Type u) :
    (shiftFunctor ⋙ reducedPowerGerm ℱ).obj X ≃ Quotient (partialMapSetoid ℱ X) := by
  classical
  let ofShiftFn (h : A → shiftFunctor.obj X) : PartialMap A X :=
    ⟨{ a : A | ∃ x : X, h a = .inl x }, fun ⟨a, ha⟩ ↦ ha.choose⟩
  have hOfShift (h : A → shiftFunctor.obj X) : (ofShiftFn h).toShiftFn = h := by
    funext a; dsimp [PartialMap.toShiftFn, ofShiftFn]
    split_ifs with ha
    · exact ha.choose_spec.symm
    · rcases hh : h a with x | ⟨⟩
      · exact False.elim (ha ⟨x, hh⟩)
      · rfl
  have hRel (p q : PartialMap A X) :
      (partialMapSetoid ℱ X).r p q ↔ p.toShiftFn =ᶠ[ℱ] q.toShiftFn := by
    change ({ a : A | ∃ (ha : a ∈ p.1) (hb : a ∈ q.1), p.2 ⟨a, ha⟩ = q.2 ⟨a, hb⟩ } ∪
        (p.1ᶜ ∩ q.1ᶜ) ∈ ℱ) ↔ _
    rw [show { a : A | ∃ (ha : a ∈ p.1) (hb : a ∈ q.1), p.2 ⟨a, ha⟩ = q.2 ⟨a, hb⟩ } ∪
        (p.1ᶜ ∩ q.1ᶜ) = { a : A | p.toShiftFn a = q.toShiftFn a } from
      Set.ext fun a ↦ (partialMap_toShiftFn_eq_iff p q a).symm]
    rfl
  refine
    { toFun := Quotient.lift (fun h ↦ Quotient.mk (partialMapSetoid ℱ X) (ofShiftFn h))
        fun h₁ h₂ hh ↦ Quotient.sound ((hRel _ _).2 (by rwa [hOfShift, hOfShift]))
      invFun := Quotient.lift (fun p ↦ (p.toShiftFn : Filter.Germ ℱ (shiftFunctor.obj X)))
        fun p q hpq ↦ Filter.Germ.coe_eq.2 ((hRel p q).1 hpq)
      left_inv := fun g ↦ g.inductionOn fun h ↦ congrArg Filter.Germ.ofFun (hOfShift h)
      right_inv := Quotient.ind fun p ↦ Quotient.sound ((hRel _ _).2 (by rw [hOfShift])) }

/-- Equivalence relation on subsets `Set A` induced by `ℱ : Filter A` (`Section4.tex`,
lines 622–626): `A₀ ≈ B₀` iff `(A₀ ∩ B₀) ∪ (A₀ᶜ ∩ B₀ᶜ) ∈ ℱ`. -/
@[instance_reducible]
def filterSubsetSetoid {A : Type u} (ℱ : Filter A) : Setoid (Set A) where
  r A₀ B₀ := (A₀ ∩ B₀) ∪ (A₀ᶜ ∩ B₀ᶜ) ∈ ℱ
  iseqv := by
    have hset : ∀ A₀ B₀ : Set A,
        (A₀ ∩ B₀) ∪ (A₀ᶜ ∩ B₀ᶜ) = { a : A | (a ∈ A₀) = (a ∈ B₀) } := fun A₀ B₀ ↦ by
      ext a; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
        eq_iff_iff]; tauto
    exact ⟨fun A₀ ↦ by rw [hset]; exact Filter.Eventually.of_forall fun _ ↦ rfl,
      fun {A₀ B₀} h ↦ by rw [hset] at h ⊢; exact Filter.mem_of_superset h fun _ ha ↦ ha.symm,
      fun {A₀ B₀ C₀} h₁ h₂ ↦ by
        rw [hset] at h₁ h₂ ⊢; filter_upwards [h₁, h₂] with _ ha₁ ha₂ using ha₁.trans ha₂⟩

/-- `(filterSubsetSetoid ℱ).r A₀ B₀` is equivalent to eventual equality `A₀ =ᶠ[ℱ] B₀`. -/
theorem filterSubsetSetoid_iff_eventuallyEq {A : Type u} (ℱ : Filter A) (A₀ B₀ : Set A) :
    (filterSubsetSetoid ℱ).r A₀ B₀ ↔ A₀ =ᶠ[ℱ] B₀ := by
  change (A₀ ∩ B₀) ∪ (A₀ᶜ ∩ B₀ᶜ) ∈ ℱ ↔ { a : A | a ∈ A₀ ↔ a ∈ B₀ } ∈ ℱ
  rw [show (A₀ ∩ B₀) ∪ (A₀ᶜ ∩ B₀ᶜ) = { a : A | a ∈ A₀ ↔ a ∈ B₀ } from by
    ext a; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
    tauto]

/-- Characterization `A₀ ≈ Set.univ ↔ A₀ ∈ ℱ`. -/
@[simp] lemma filterSubsetSetoid_univ_iff {A : Type u} (ℱ : Filter A) (A₀ : Set A) :
    (filterSubsetSetoid ℱ).r A₀ Set.univ ↔ A₀ ∈ ℱ := by
  change (A₀ ∩ Set.univ) ∪ (A₀ᶜ ∩ Set.univᶜ) ∈ ℱ ↔ A₀ ∈ ℱ; simp

/-- Characterization `A₀ ≈ ∅ ↔ A₀ᶜ ∈ ℱ`. -/
@[simp] lemma filterSubsetSetoid_empty_iff {A : Type u} (ℱ : Filter A) (A₀ : Set A) :
    (filterSubsetSetoid ℱ).r A₀ ∅ ↔ A₀ᶜ ∈ ℱ := by
  change (A₀ ∩ ∅) ∪ (A₀ᶜ ∩ (∅ : Set A)ᶜ) ∈ ℱ ↔ A₀ᶜ ∈ ℱ; simp

/-- Bijection between `(1 + 1)^ℱ` and `Quotient (filterSubsetSetoid ℱ)` (`Section4.tex`,
lines 620–626). -/
noncomputable def reducedPowerShiftUnitEquivQuotient {A : Type u} (ℱ : Filter A) :
    (reducedPowerGerm ℱ).obj (shiftFunctor.obj PUnit.{u + 1}) ≃
      Quotient (filterSubsetSetoid ℱ) := by
  classical
  let toSet (h : A → PUnit.{u + 1} ⊕ PUnit.{u + 1}) : Set A :=
    { a : A | h a = .inl PUnit.unit }
  let ofSet (A₀ : Set A) : A → PUnit.{u + 1} ⊕ PUnit.{u + 1} :=
    fun a ↦ if a ∈ A₀ then .inl PUnit.unit else .inr PUnit.unit
  exact
    { toFun := Quotient.lift (fun h ↦ Quotient.mk (filterSubsetSetoid ℱ) (toSet h))
        fun h₁ h₂ (hh : h₁ =ᶠ[ℱ] h₂) ↦ Quotient.sound <|
          (filterSubsetSetoid_iff_eventuallyEq ℱ (toSet h₁) (toSet h₂)).2 <|
            hh.mono fun a ha ↦ by dsimp [toSet]; rw [ha]
      invFun := Quotient.lift (fun A₀ ↦ (ofSet A₀ : Filter.Germ ℱ (PUnit.{u + 1} ⊕ PUnit.{u + 1})))
        fun A₀ B₀ hAB ↦ Filter.Germ.coe_eq.2 <|
          ((filterSubsetSetoid_iff_eventuallyEq ℱ A₀ B₀).1 hAB).mono fun a ha ↦ by
            have hiff : a ∈ A₀ ↔ a ∈ B₀ := ha
            dsimp [ofSet]; by_cases h : a ∈ A₀
            · have hb : a ∈ B₀ := hiff.1 h; simp [h, hb]
            · have hb : a ∉ B₀ := fun hb ↦ h (hiff.2 hb); simp [h, hb]
      left_inv := fun g ↦ g.inductionOn fun (h : A → PUnit.{u + 1} ⊕ PUnit.{u + 1}) ↦
        Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun a ↦ by
          dsimp [ofSet, toSet]
          by_cases hx : h a = .inl PUnit.unit
          · exact (ite_eq_left hx).trans hx.symm
          · have hinr : h a = .inr PUnit.unit :=
              match h a, hx with
              | .inl ⟨⟩, hx => False.elim (hx rfl)
              | .inr ⟨⟩, _ => rfl
            exact (ite_eq_right hx).trans hinr.symm
      right_inv := Quotient.ind fun A₀ ↦ Quotient.sound <|
        (filterSubsetSetoid_iff_eventuallyEq ℱ (toSet (ofSet A₀)) A₀).2 <|
          Filter.Eventually.of_forall fun a ↦ by
            by_cases ha : a ∈ A₀ <;> simp [toSet, ofSet, ha] }

/-- Bijection between `(reducedPowerGerm ℱ).obj (ULift Bool)` and `Quotient (filterSubsetSetoid ℱ)`
(`Section4.tex`, lines 620–626). -/
@[no_expose] noncomputable def reducedPowerTwoEquivQuotient {A : Type u} (ℱ : Filter A) :
    (reducedPowerGerm ℱ).obj (ULift.{u} Bool) ≃ Quotient (filterSubsetSetoid ℱ) :=
  ((reducedPowerGerm ℱ).mapIso
    ({ toFun := fun b ↦ if b.down then .inl PUnit.unit else .inr PUnit.unit
       invFun := fun | .inl _ => ULift.up true | .inr _ => ULift.up false
       left_inv := fun ⟨b⟩ ↦ by cases b <;> rfl
       right_inv := fun | .inl ⟨⟩ => rfl | .inr ⟨⟩ => rfl } :
      ULift.{u} Bool ≃ shiftFunctor.obj PUnit.{u + 1}).toIso).toEquiv.trans
    (reducedPowerShiftUnitEquivQuotient ℱ)

end PartialFunctionsAndSubsetQuotient

section FibersAndRestrictedFilter

universe u

/-- Support equivalence class in `Quotient (filterSubsetSetoid ℱ)` assigned to an element of
`(X + 1)^ℱ` via `(X + 1)^ℱ → (1 + 1)^ℱ` (`Section4.tex`, lines 628–637). -/
noncomputable def reducedPowerSupportClass {A X : Type u} (ℱ : Filter A)
    (g : (shiftFunctor ⋙ reducedPowerGerm ℱ).obj X) : Quotient (filterSubsetSetoid ℱ) :=
  reducedPowerShiftUnitEquivQuotient ℱ
    ((shiftFunctor ⋙ reducedPowerGerm ℱ).map (↾fun _ : X ↦ PUnit.unit) g)

/-- Evaluation of `reducedPowerSupportClass` on a representative `h : A → X ⊕ PUnit`. -/
@[simp] lemma reducedPowerSupportClass_coe {A X : Type u} (ℱ : Filter A)
    (h : A → shiftFunctor.obj X) :
    reducedPowerSupportClass ℱ (h : Filter.Germ ℱ (shiftFunctor.obj X)) =
      Quotient.mk (filterSubsetSetoid ℱ) { a : A | ∃ x : X, h a = .inl x } := by
  dsimp [reducedPowerSupportClass, reducedPowerShiftUnitEquivQuotient]
  refine Quotient.sound ((filterSubsetSetoid_iff_eventuallyEq ℱ _ _).2
    (Filter.Eventually.of_forall fun a ↦ ?_))
  change Sum.map (fun _ : X ↦ PUnit.unit) id (h a) = .inl PUnit.unit ↔ ∃ x : X, h a = .inl x
  rcases hh : h a with x | ⟨⟩ <;> simp

/-- Invariance of `reducedPowerSupportClass` under `(shiftFunctor ⋙ reducedPowerGerm ℱ).map k`. -/
lemma reducedPowerSupportClass_map {A X Y : Type u} (ℱ : Filter A) (k : X ⟶ Y)
    (g : (shiftFunctor ⋙ reducedPowerGerm ℱ).obj X) :
    reducedPowerSupportClass ℱ ((shiftFunctor ⋙ reducedPowerGerm ℱ).map k g) =
      reducedPowerSupportClass ℱ g := by
  refine g.inductionOn fun (h : A → shiftFunctor.obj X) ↦ ?_
  have hL := reducedPowerSupportClass_coe ℱ (Sum.map k id ∘ h : A → shiftFunctor.obj Y)
  have hR := reducedPowerSupportClass_coe ℱ h
  refine hL.trans (Eq.trans ?_ hR.symm)
  refine Quotient.sound ((filterSubsetSetoid_iff_eventuallyEq ℱ _ _).2
    (Filter.Eventually.of_forall fun a ↦ ?_))
  change (∃ y : Y, Sum.map k id (h a) = .inl y) ↔ ∃ x : X, h a = .inl x
  rcases hh : h a with x | ⟨⟩ <;> simp

/-- The `q`-fiber subfunctor `(X + 1)^ℱ_q` of `shiftFunctor ⋙ reducedPowerGerm ℱ`
(`Section4.tex`, lines 628–637). -/
noncomputable def reducedPowerShiftFiber {A : Type u} (ℱ : Filter A)
    (q : Quotient (filterSubsetSetoid ℱ)) : Type u ⥤ Type u where
  obj X := { g : (shiftFunctor ⋙ reducedPowerGerm ℱ).obj X // reducedPowerSupportClass ℱ g = q }
  map k := ↾fun g ↦ ⟨(shiftFunctor ⋙ reducedPowerGerm ℱ).map k g.1,
    (reducedPowerSupportClass_map ℱ k g.1).trans g.2⟩
  map_id X := by
    apply ConcreteCategory.hom_ext; rintro ⟨g, _⟩
    exact Subtype.ext (ConcreteCategory.congr_hom ((shiftFunctor ⋙ reducedPowerGerm ℱ).map_id X) g)
  map_comp f k := by
    apply ConcreteCategory.hom_ext; rintro ⟨g, _⟩
    exact Subtype.ext
      (ConcreteCategory.congr_hom ((shiftFunctor ⋙ reducedPowerGerm ℱ).map_comp f k) g)

/-- Partition of `shiftFunctor ⋙ reducedPowerGerm ℱ` into the coproduct of fibers
`reducedPowerShiftFiber ℱ q` (`Section4.tex`, lines 628–633). -/
@[no_expose] noncomputable def shiftReducedPowerGermIsoCoprod {A : Type u} (ℱ : Filter A) :
    shiftFunctor ⋙ reducedPowerGerm ℱ ≅
      ∐ fun q : Quotient (filterSubsetSetoid ℱ) ↦ reducedPowerShiftFiber ℱ q :=
  sigmaIsoCoprod (fun q ↦ reducedPowerShiftFiber ℱ q) (shiftFunctor ⋙ reducedPowerGerm ℱ)
    (fun X ↦
      { toFun := fun ⟨_, g⟩ ↦ g.1
        invFun := fun g ↦ ⟨reducedPowerSupportClass ℱ g, ⟨g, rfl⟩⟩
        left_inv := fun ⟨_, ⟨g, hg⟩⟩ ↦ by subst hg; rfl
        right_inv := fun _ ↦ rfl })
    (fun _ _ _ ↦ rfl)

/-- Restricted filter `ℱ_{A₀} = { A₁ ⊆ A₀ | A₁ ∪ A₀ᶜ ∈ ℱ }` on a subset `A₀ : Set A`
(`Section4.tex`, lines 639–648). -/
def restrictedFilter {A : Type u} (ℱ : Filter A) (A₀ : Set A) : Filter ↥A₀ where
  sets := { A₁ : Set ↥A₀ | (Subtype.val : A₀ → A) '' A₁ ∪ A₀ᶜ ∈ ℱ }
  univ_sets := by
    change (Subtype.val : A₀ → A) '' Set.univ ∪ A₀ᶜ ∈ ℱ
    rw [Set.image_univ, Subtype.range_coe, Set.union_compl_self]
    exact Filter.univ_mem
  sets_of_superset {A₁ A₂} hA₁ hsub :=
    Filter.mem_of_superset hA₁ (Set.union_subset_union_left _ (Set.image_mono hsub))
  inter_sets {A₁ A₂} hA₁ hA₂ := by
    change (Subtype.val : A₀ → A) '' (A₁ ∩ A₂) ∪ A₀ᶜ ∈ ℱ
    rw [Set.image_inter Subtype.val_injective, Set.inter_union_distrib_right]
    exact Filter.inter_mem hA₁ hA₂

/-- Membership in `restrictedFilter ℱ A₀` (`Section4.tex`, lines 641–642). -/
@[simp] lemma mem_restrictedFilter_iff {A : Type u} (ℱ : Filter A) (A₀ : Set A) (A₁ : Set ↥A₀) :
    A₁ ∈ restrictedFilter ℱ A₀ ↔ (Subtype.val : A₀ → A) '' A₁ ∪ A₀ᶜ ∈ ℱ := Iff.rfl

/-- `restrictedFilter ℱ A₀` coincides with the subspace pullback filter
`Filter.comap Subtype.val ℱ`. -/
theorem restrictedFilter_eq_comap {A : Type u} (ℱ : Filter A) (A₀ : Set A) :
    restrictedFilter ℱ A₀ = Filter.comap (Subtype.val : A₀ → A) ℱ := by
  ext A₁; rw [mem_restrictedFilter_iff, Filter.mem_comap]
  refine ⟨fun h ↦ ⟨(Subtype.val : A₀ → A) '' A₁ ∪ A₀ᶜ, h, fun ⟨a, ha⟩ hmem ↦ ?_⟩,
    fun ⟨S, hS, hsub⟩ ↦ Filter.mem_of_superset hS fun a haS ↦ ?_⟩
  · rcases hmem with ⟨⟨b, hb⟩, hbA₁, hab⟩ | hnot
    · cases hab; exact hbA₁
    · exact False.elim (hnot ha)
  · by_cases ha : a ∈ A₀
    · exact Or.inl ⟨⟨a, ha⟩, hsub haS, rfl⟩
    · exact Or.inr ha

/-- `restrictedFilter ℱ A₀` is proper (`NeBot`) if and only if `A₀ᶜ ∉ ℱ`. -/
theorem restrictedFilter_neBot_iff {A : Type u} (ℱ : Filter A) (A₀ : Set A) :
    (restrictedFilter ℱ A₀).NeBot ↔ A₀ᶜ ∉ ℱ := by
  rw [Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot, mem_restrictedFilter_iff]; simp

private noncomputable def extendFromSubset {A X : Type u} (A₀ : Set A) (f : ↥A₀ → X) :
    A → shiftFunctor.obj X := by
  classical
  exact fun a ↦ if ha : a ∈ A₀ then .inl (f ⟨a, ha⟩) else .inr PUnit.unit

private lemma extendFromSubset_eventuallyEq_iff {A X : Type u} (ℱ : Filter A) (A₀ : Set A)
    (f g : ↥A₀ → X) :
    extendFromSubset A₀ f =ᶠ[ℱ] extendFromSubset A₀ g ↔ f =ᶠ[restrictedFilter ℱ A₀] g := by
  classical
  change { a : A | extendFromSubset A₀ f a = extendFromSubset A₀ g a } ∈ ℱ ↔
    (Subtype.val : A₀ → A) '' { x : ↥A₀ | f x = g x } ∪ A₀ᶜ ∈ ℱ
  rw [show { a : A | extendFromSubset A₀ f a = extendFromSubset A₀ g a } =
      (Subtype.val : A₀ → A) '' { x : ↥A₀ | f x = g x } ∪ A₀ᶜ from by
    ext a; dsimp [extendFromSubset]
    by_cases ha : a ∈ A₀
    · simp only [ha, ↓reduceDIte, Set.mem_ofPred_eq, Sum.inl.injEq, Set.mem_union, Set.mem_image,
        Set.mem_compl_iff, not_true_eq_false, or_false]
      exact ⟨fun h ↦ ⟨⟨a, ha⟩, h, rfl⟩, fun ⟨⟨_, _⟩, h, hEq⟩ ↦ by cases hEq; exact h⟩
    · simp [ha]]

/-- Natural transformation embedding `reducedPowerGerm (restrictedFilter ℱ A₀)` into the fiber
`reducedPowerShiftFiber ℱ ⟦A₀⟧` (`Section4.tex`, lines 656–673). -/
@[no_expose] noncomputable def reducedPowerGermToShiftFiber {A : Type u} (ℱ : Filter A)
    (A₀ : Set A) :
    reducedPowerGerm (restrictedFilter ℱ A₀) ⟶
      reducedPowerShiftFiber ℱ (Quotient.mk (filterSubsetSetoid ℱ) A₀) where
  app X := ↾(Quotient.lift
    (fun f : ↥A₀ → X ↦
      ⟨(extendFromSubset A₀ f : Filter.Germ ℱ (shiftFunctor.obj X)), by
        rw [reducedPowerSupportClass_coe]
        refine Quotient.sound ((filterSubsetSetoid_iff_eventuallyEq ℱ _ _).2
          (Filter.Eventually.of_forall fun a ↦ ?_))
        classical
        dsimp [extendFromSubset]; by_cases ha : a ∈ A₀ <;> simp [ha]⟩)
    fun f g hfg ↦ Subtype.ext <| Filter.Germ.coe_eq.2 <|
      (extendFromSubset_eventuallyEq_iff ℱ A₀ f g).2 hfg)
  naturality _ _ k := by
    apply ConcreteCategory.hom_ext; intro g
    refine g.inductionOn fun f ↦ Subtype.ext (Filter.Germ.coe_eq.2 ?_)
    refine Filter.Eventually.of_forall fun a ↦ ?_
    classical
    change extendFromSubset A₀ (k ∘ f) a = Sum.map k id (extendFromSubset A₀ f a)
    dsimp [extendFromSubset]; split_ifs <;> rfl

/-- Proposition (`Section4.tex`, lines 646–702), germ formulation: whenever `A₀ = ∅` or
`restrictedFilter ℱ A₀` is proper, `(X + 1)^ℱ_{[A₀]} ≅ X^{ℱ_{A₀}}`. -/
@[no_expose] noncomputable def reducedPowerShiftFiberIsoGerm {A : Type u} (ℱ : Filter A)
    (A₀ : Set A) (hA₀ : A₀ = ∅ ∨ (restrictedFilter ℱ A₀).NeBot) :
    reducedPowerShiftFiber ℱ (Quotient.mk (filterSubsetSetoid ℱ) A₀) ≅
      reducedPowerGerm (restrictedFilter ℱ A₀) := by
  have : IsIso (reducedPowerGermToShiftFiber ℱ A₀) := by
    rw [NatTrans.isIso_iff_isIso_app]; intro X
    refine (isIso_iff_bijective _).2 ⟨fun g₁ g₂ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · refine g₁.inductionOn fun f₁ ↦ g₂.inductionOn fun f₂ ↦ fun h₁₂ ↦ ?_
      exact Filter.Germ.coe_eq.2 ((extendFromSubset_eventuallyEq_iff ℱ A₀ f₁ f₂).1
        (Filter.Germ.coe_eq.1 (congrArg Subtype.val h₁₂)))
    · refine g.inductionOn (fun (h : A → shiftFunctor.obj X) hh ↦ ?_) hg
      have hBA : ({ a : A | ∃ x : X, h a = .inl x } ∩ A₀) ∪
          ({ a : A | ∃ x : X, h a = .inl x }ᶜ ∩ A₀ᶜ) ∈ ℱ :=
        Quotient.exact ((reducedPowerSupportClass_coe ℱ h).symm.trans hh)
      by_cases hX : Nonempty X
      · obtain ⟨x₀⟩ := hX
        let f : ↥A₀ → X := fun a ↦ match h a.1 with | .inl x => x | .inr _ => x₀
        refine ⟨(f : Filter.Germ (restrictedFilter ℱ A₀) X), Subtype.ext ?_⟩
        change (extendFromSubset A₀ f : Filter.Germ ℱ (shiftFunctor.obj X)) =
          (h : Filter.Germ ℱ (shiftFunctor.obj X))
        refine Filter.Germ.coe_eq.2 (Filter.mem_of_superset hBA fun a ha ↦ ?_)
        classical
        change extendFromSubset A₀ f a = h a
        dsimp [extendFromSubset, f]
        rcases ha with ⟨⟨x, hx⟩, haA₀⟩ | ⟨hnotB, haNotA₀⟩
        · simp [haA₀, hx]
        · have haNot : a ∉ A₀ := haNotA₀
          simp only [haNot, ↓reduceIte]
          rcases hh_a : h a with x | ⟨⟩
          · exact False.elim (hnotB ⟨x, hh_a⟩)
          · rfl
      · rw [not_nonempty_iff] at hX
        have hBempty : { a : A | ∃ x : X, h a = .inl x } = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ ⟨x, _⟩ ↦ hX.false x
        rw [hBempty, Set.empty_inter, Set.compl_empty, Set.univ_inter, Set.empty_union] at hBA
        rcases hA₀ with rfl | hne
        · let f₀ : ↥(∅ : Set A) → X := fun a ↦ False.elim a.2
          refine ⟨(f₀ : Filter.Germ (restrictedFilter ℱ ∅) X), Subtype.ext ?_⟩
          change (extendFromSubset ∅ f₀ : Filter.Germ ℱ (shiftFunctor.obj X)) =
            (h : Filter.Germ ℱ (shiftFunctor.obj X))
          refine Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun a ↦ ?_)
          classical
          dsimp [extendFromSubset]
          have haNot : a ∉ (∅ : Set A) := Set.notMem_empty a
          simp only [haNot, ↓reduceDIte]
          rcases h a with x | ⟨⟩
          · exact hX.elim x
          · rfl
        · exact False.elim (((restrictedFilter_neBot_iff ℱ A₀).1 hne) hBA)
  exact (asIso (reducedPowerGermToShiftFiber ℱ A₀)).symm

private noncomputable def shiftFiberEmptyIsoConst {A : Type u} (ℱ : Filter A) {A₀ : Set A}
    (hA₀ : A₀ᶜ ∈ ℱ) :
    reducedPowerShiftFiber ℱ (Quotient.mk (filterSubsetSetoid ℱ) A₀) ≅
      (Functor.const (Type u)).obj PUnit.{u + 1} := by
  have hEqEmpty : Quotient.mk (filterSubsetSetoid ℱ) (∅ : Set A) =
      Quotient.mk (filterSubsetSetoid ℱ) A₀ :=
    (Quotient.sound ((filterSubsetSetoid_empty_iff ℱ A₀).2 hA₀)).symm
  let c (X : Type u) : A → shiftFunctor.obj X := fun _ ↦ .inr PUnit.unit
  let pt (X : Type u) :
      (reducedPowerShiftFiber ℱ (Quotient.mk (filterSubsetSetoid ℱ) A₀)).obj X :=
    ⟨(c X : Filter.Germ ℱ (shiftFunctor.obj X)), by
      rw [reducedPowerSupportClass_coe, show { a : A | ∃ x : X, c X a = .inl x } = ∅ from
        Set.eq_empty_of_forall_notMem fun _ ⟨_, h⟩ ↦ Sum.inr_ne_inl h, hEqEmpty]⟩
  have huniq (X : Type u)
      (z : (reducedPowerShiftFiber ℱ (Quotient.mk (filterSubsetSetoid ℱ) A₀)).obj X) :
      z = pt X := by
    rcases z with ⟨g, hg⟩
    refine g.inductionOn (fun (h : A → shiftFunctor.obj X) hh ↦ ?_) hg
    refine Subtype.ext ?_
    change (h : Filter.Germ ℱ (shiftFunctor.obj X)) = (c X : Filter.Germ ℱ (shiftFunctor.obj X))
    refine Filter.Germ.coe_eq.2 ?_
    have hBcompl : { a : A | ∃ x : X, h a = .inl x }ᶜ ∈ ℱ :=
      (filterSubsetSetoid_empty_iff ℱ _).1
        (Quotient.exact ((reducedPowerSupportClass_coe ℱ h).symm.trans (hh.trans hEqEmpty.symm)))
    refine Filter.mem_of_superset hBcompl fun a ha ↦ ?_
    change h a = .inr PUnit.unit
    rcases hh_a : h a with x | ⟨⟩
    · exact False.elim (ha ⟨x, hh_a⟩)
    · rfl
  exact NatIso.ofComponents
    (fun X ↦ ({ toFun := fun _ ↦ PUnit.unit
                invFun := fun _ ↦ pt X
                left_inv := fun z ↦ (huniq X z).symm
                right_inv := fun ⟨⟩ ↦ rfl } : _ ≃ PUnit.{u + 1}).toIso)
    fun _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl

/-- Proposition (`Section4.tex`, lines 646–702), colimit formulation: for every filter `ℱ` and
every subset `A₀ : Set A`, `(X + 1)^ℱ_{[A₀]} ≅ reducedPowerColimit (restrictedFilter ℱ A₀)`. -/
@[no_expose] noncomputable def reducedPowerShiftFiberIsoColimit {A : Type u} (ℱ : Filter A)
    (A₀ : Set A) :
    reducedPowerShiftFiber ℱ (Quotient.mk (filterSubsetSetoid ℱ) A₀) ≅
      reducedPowerColimit (restrictedFilter ℱ A₀) := by
  classical
  by_cases hne : (restrictedFilter ℱ A₀).NeBot
  · exact reducedPowerShiftFiberIsoGerm ℱ A₀ (.inr hne) ≪≫
      (reducedPowerColimitIsoGerm (restrictedFilter ℱ A₀)).symm
  · have hbot : restrictedFilter ℱ A₀ = ⊥ := Filter.not_neBot.1 hne
    have hA₀c : A₀ᶜ ∈ ℱ := not_not.1 (mt (restrictedFilter_neBot_iff ℱ A₀).2 hne)
    exact shiftFiberEmptyIsoConst ℱ hA₀c ≪≫ (reducedPowerColimitBotIso ↥A₀).symm ≪≫
      eqToIso (congrArg reducedPowerColimit hbot.symm)

end FibersAndRestrictedFilter

section DifferenceDecompositionAndUltrafilters

universe u

private lemma mem_delta_reducedPowerGerm_iff {A X : Type u} (ℱ : Filter A) [ℱ.NeBot]
    (g : (shiftFunctor ⋙ reducedPowerGerm ℱ).obj X) :
    g ∈ (deltaSubfunctor (reducedPowerGerm ℱ)).obj X ↔
      reducedPowerSupportClass ℱ g ≠ Quotient.mk (filterSubsetSetoid ℱ) Set.univ := by
  refine g.inductionOn fun (h : A → shiftFunctor.obj X) ↦ ?_
  have hMem := mem_range_reducedPowerGerm_map_iff ℱ (Sum.inl : X → shiftFunctor.obj X) h
  have hL : ((h : Filter.Germ ℱ (shiftFunctor.obj X)) ∈
      (deltaSubfunctor (reducedPowerGerm ℱ)).obj X) ↔
      ¬ ∃ A₀ ∈ ℱ, ∃ φ : ↥A₀ → X, ∀ a : ↥A₀, (.inl (φ a) : shiftFunctor.obj X) = h a.1 :=
    not_congr hMem
  refine hL.trans ?_
  rw [reducedPowerSupportClass_coe, ne_eq,
    Quotient.eq (r := filterSubsetSetoid ℱ), filterSubsetSetoid_univ_iff]
  refine not_congr ⟨fun ⟨S, hS, φ, hφ⟩ ↦ Filter.mem_of_superset hS fun a ha ↦
    ⟨φ ⟨a, ha⟩, (hφ ⟨a, ha⟩).symm⟩, fun hB ↦ ?_⟩
  classical
  exact ⟨{ a : A | ∃ x : X, h a = .inl x }, hB, fun a ↦ a.2.choose,
    fun a ↦ a.2.choose_spec.symm⟩

private noncomputable def deltaReducedPowerGermIsoShiftFibers {A : Type u} (ℱ : Filter A)
    [ℱ.NeBot] :
    delta (reducedPowerGerm ℱ) ≅
      ∐ fun q : { q : Quotient (filterSubsetSetoid ℱ) //
          q ≠ Quotient.mk (filterSubsetSetoid ℱ) Set.univ } ↦
        reducedPowerShiftFiber ℱ q.1 := by
  refine sigmaIsoCoprod
    (fun q : { q : Quotient (filterSubsetSetoid ℱ) //
        q ≠ Quotient.mk (filterSubsetSetoid ℱ) Set.univ } ↦ reducedPowerShiftFiber ℱ q.1)
    (delta (reducedPowerGerm ℱ))
    (fun X ↦
      { toFun := fun ⟨q, ⟨g, hg⟩⟩ ↦
          ⟨g, (mem_delta_reducedPowerGerm_iff ℱ g).2 (hg ▸ q.2)⟩
        invFun := fun ⟨g, hg⟩ ↦
          ⟨⟨reducedPowerSupportClass ℱ g, (mem_delta_reducedPowerGerm_iff ℱ g).1 hg⟩, ⟨g, rfl⟩⟩
        left_inv := fun ⟨⟨q, hq⟩, ⟨g, hg⟩⟩ ↦ by
          have hqEq : reducedPowerSupportClass ℱ g = q := hg
          subst hqEq; rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl })
    (fun _ _ _ ↦ rfl)

/-- Canonical subset representative of a class `q : Quotient (filterSubsetSetoid ℱ)`, choosing `∅`
on the empty-support class `⟦∅⟧` and `Quotient.out q` otherwise. -/
noncomputable def filterSubsetRep {A : Type u} {ℱ : Filter A}
    (q : Quotient (filterSubsetSetoid ℱ)) : Set A := by
  classical
  exact if q = Quotient.mk (filterSubsetSetoid ℱ) ∅ then ∅ else q.out

/-- `filterSubsetRep` is a section of `Quotient.mk (filterSubsetSetoid ℱ)`. -/
@[simp] lemma quotient_mk_filterSubsetRep {A : Type u} {ℱ : Filter A}
    (q : Quotient (filterSubsetSetoid ℱ)) :
    Quotient.mk (filterSubsetSetoid ℱ) (filterSubsetRep q) = q := by
  classical
  dsimp [filterSubsetRep]
  split_ifs with h
  · exact h.symm
  · exact Quotient.out_eq q

private lemma filterSubsetRep_empty_or_neBot {A : Type u} {ℱ : Filter A}
    (q : Quotient (filterSubsetSetoid ℱ)) :
    filterSubsetRep q = ∅ ∨ (restrictedFilter ℱ (filterSubsetRep q)).NeBot := by
  classical
  by_cases h : q = Quotient.mk (filterSubsetSetoid ℱ) ∅
  · left; dsimp [filterSubsetRep]; rw [ite_eq_left h]
  · right; dsimp [filterSubsetRep]; rw [ite_eq_right h]
    refine (restrictedFilter_neBot_iff ℱ q.out).2 fun hcompl ↦ h ?_
    rw [← Quotient.out_eq q]
    exact Quotient.sound ((filterSubsetSetoid_empty_iff ℱ q.out).2 hcompl)

/-- Corollary (`Section4.tex`, lines 705–720), germ formulation: for any proper filter `ℱ`,
`Δ[X^ℱ]` is naturally isomorphic to the coproduct of `X^{ℱ_{A₀}}` over equivalence classes
`[A₀] ≠ [A]`. -/
@[no_expose] noncomputable def deltaReducedPowerGermIso {A : Type u} (ℱ : Filter A) [ℱ.NeBot] :
    delta (reducedPowerGerm ℱ) ≅
      ∐ fun q : { q : Quotient (filterSubsetSetoid ℱ) //
          q ≠ Quotient.mk (filterSubsetSetoid ℱ) Set.univ } ↦
        reducedPowerGerm (restrictedFilter ℱ (filterSubsetRep q.1)) :=
  deltaReducedPowerGermIsoShiftFibers ℱ ≪≫
    Sigma.mapIso fun q ↦
      eqToIso (congrArg (reducedPowerShiftFiber ℱ) (quotient_mk_filterSubsetRep q.1).symm) ≪≫
        reducedPowerShiftFiberIsoGerm ℱ (filterSubsetRep q.1) (filterSubsetRep_empty_or_neBot q.1)

/-- Corollary (`Section4.tex`, lines 705–720), colimit formulation: for any filter `ℱ` and any
choice of representatives `rep` of classes `q ≠ ⟦Set.univ⟧`, `Δ[X^ℱ]` is naturally isomorphic to
`∐ q, X^{ℱ_{rep q}}`. -/
@[no_expose] noncomputable def deltaReducedPowerColimitIso {A : Type u} (ℱ : Filter A)
    (rep : { q : Quotient (filterSubsetSetoid ℱ) //
        q ≠ Quotient.mk (filterSubsetSetoid ℱ) Set.univ } → Set A)
    (hrep : ∀ q, Quotient.mk (filterSubsetSetoid ℱ) (rep q) = q.1) :
    delta (reducedPowerColimit ℱ) ≅
      ∐ fun q ↦ reducedPowerColimit (restrictedFilter ℱ (rep q)) := by
  by_cases hne : ℱ.NeBot
  · exact deltaMapIso (reducedPowerColimitIsoGerm ℱ) ≪≫
      deltaReducedPowerGermIsoShiftFibers ℱ ≪≫
      Sigma.mapIso fun q ↦
        eqToIso (congrArg (reducedPowerShiftFiber ℱ) (hrep q).symm) ≪≫
          reducedPowerShiftFiberIsoColimit ℱ (rep q)
  · have hbot : ℱ = ⊥ := Filter.not_neBot.1 hne
    have hEmptyIdx : IsEmpty { q : Quotient (filterSubsetSetoid ℱ) //
        q ≠ Quotient.mk (filterSubsetSetoid ℱ) Set.univ } :=
      ⟨fun ⟨q, hq⟩ ↦ hq (Quotient.inductionOn q fun A₀ ↦
        Quotient.sound ((filterSubsetSetoid_univ_iff ℱ A₀).2 (hbot ▸ Filter.mem_bot)))⟩
    have hCoprodEmpty :
        ((Functor.const (Type u)).obj PEmpty.{u + 1}) ≅
          ∐ fun q ↦ reducedPowerColimit (restrictedFilter ℱ (rep q)) :=
      sigmaIsoCoprod _ ((Functor.const (Type u)).obj PEmpty.{u + 1})
        (fun X ↦
          have : IsEmpty (((Functor.const (Type u)).obj PEmpty.{u + 1}).obj X) := ⟨PEmpty.elim⟩
          Equiv.equivOfIsEmpty _ _)
        (fun _ i _ ↦ False.elim (hEmptyIdx.false i))
    exact deltaMapIso (eqToIso (congrArg reducedPowerColimit hbot) ≪≫
        reducedPowerColimitBotIso A) ≪≫
      deltaConstIso PUnit.{u + 1} ≪≫ hCoprodEmpty

/-- Corollary (`Section4.tex`, lines 725–751), germ formulation: for any ultrafilter `𝒰`,
`Δ[X^𝒰] ≅ 1`. -/
@[no_expose] noncomputable def deltaReducedPowerUltrafilterIso {A : Type u} (𝒰 : Ultrafilter A) :
    delta (reducedPowerGerm (𝒰 : Filter A)) ≅
      (Functor.const (Type u)).obj PUnit.{u + 1} := by
  let Idx := { q : Quotient (filterSubsetSetoid (𝒰 : Filter A)) //
    q ≠ Quotient.mk (filterSubsetSetoid (𝒰 : Filter A)) Set.univ }
  have hEmptyNeUniv : Quotient.mk (filterSubsetSetoid (𝒰 : Filter A)) (∅ : Set A) ≠
      Quotient.mk (filterSubsetSetoid (𝒰 : Filter A)) Set.univ := fun hEq ↦
    Filter.empty_notMem (𝒰 : Filter A)
      ((filterSubsetSetoid_univ_iff (𝒰 : Filter A) ∅).1 (Quotient.exact hEq))
  let q₀ : Idx := ⟨Quotient.mk (filterSubsetSetoid (𝒰 : Filter A)) ∅, hEmptyNeUniv⟩
  have hUniq : ∀ q : Idx, q = q₀ := by
    rintro ⟨q, hq⟩
    refine Subtype.ext (Quotient.inductionOn q (fun A₀ hq' ↦ ?_) hq)
    rcases 𝒰.mem_or_compl_mem A₀ with hmem | hcompl
    · exact False.elim (hq' (Quotient.sound ((filterSubsetSetoid_univ_iff _ A₀).2 hmem)))
    · exact Quotient.sound ((filterSubsetSetoid_empty_iff _ A₀).2 hcompl)
  let F : Idx → Type u ⥤ Type u := fun q ↦
    reducedPowerGerm (restrictedFilter (𝒰 : Filter A) (filterSubsetRep q.1))
  have hIsoι : IsIso (Sigma.ι F q₀) := by
    refine ⟨⟨Sigma.desc fun q ↦ eqToHom (congrArg F (hUniq q)), by simp, ?_⟩⟩
    refine Sigma.hom_ext _ _ fun q ↦ ?_; rw [hUniq q]; simp
  have hRep0 : filterSubsetRep q₀.1 = (∅ : Set A) := by
    classical
    dsimp [filterSubsetRep, q₀]; rw [ite_eq_left rfl]
  have hGermEmpty : reducedPowerGerm (restrictedFilter (𝒰 : Filter A) (∅ : Set A)) ≅
      (Functor.const (Type u)).obj PUnit.{u + 1} :=
    NatIso.ofComponents
      (fun X ↦
        ({ toFun := fun _ ↦ PUnit.unit
           invFun := fun _ ↦
             (((fun a : ↥(∅ : Set A) ↦ False.elim a.2) : ↥(∅ : Set A) → X) : Filter.Germ _ X)
           left_inv := fun g ↦ g.inductionOn fun _ ↦ Filter.Germ.coe_eq.2
             (Filter.Eventually.of_forall fun a ↦ False.elim a.2)
           right_inv := fun ⟨⟩ ↦ rfl } : _ ≃ PUnit.{u + 1}).toIso)
      fun _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl
  exact deltaReducedPowerGermIso (𝒰 : Filter A) ≪≫ (asIso (Sigma.ι F q₀)).symm ≪≫
    eqToIso (by dsimp [F]; rw [hRep0]) ≪≫ hGermEmpty

/-- Corollary (`Section4.tex`, lines 725–751), colimit formulation: for any ultrafilter `𝒰`,
`delta (reducedPowerColimit ↑𝒰) ≅ const PUnit`. -/
@[no_expose] noncomputable def deltaReducedPowerColimitUltrafilterIso {A : Type u}
    (𝒰 : Ultrafilter A) :
    delta (reducedPowerColimit (𝒰 : Filter A)) ≅
      (Functor.const (Type u)).obj PUnit.{u + 1} :=
  deltaMapIso (reducedPowerColimitIsoGerm (𝒰 : Filter A)) ≪≫ deltaReducedPowerUltrafilterIso 𝒰

end DifferenceDecompositionAndUltrafilters

section ConcludingRemarks

universe u

/-- Non-principal ultrafilter on `ULift ℕ` extending `Filter.cofinite`
(`Section4.tex`, lines 755–757). -/
noncomputable def nonPrincipalUltrafilterNat : Ultrafilter (ULift.{u} ℕ) :=
  have : Infinite (ULift.{u} ℕ) := Infinite.of_injective ULift.up ULift.up_injective
  Ultrafilter.of Filter.cofinite

/-- `nonPrincipalUltrafilterNat` is non-principal. -/
theorem not_principal_nonPrincipalUltrafilterNat :
    ¬ ∃ s : Set (ULift.{u} ℕ),
      (nonPrincipalUltrafilterNat.{u} : Filter (ULift.{u} ℕ)) = Filter.principal s := by
  have : Infinite (ULift.{u} ℕ) := Infinite.of_injective ULift.up ULift.up_injective
  rintro ⟨s, hs⟩
  have hs_ne : s.Nonempty := Filter.principal_neBot_iff.1 (hs ▸ nonPrincipalUltrafilterNat.neBot)
  obtain ⟨x, hx⟩ := hs_ne
  have hxc : ({x}ᶜ : Set (ULift.{u} ℕ)) ∈ (nonPrincipalUltrafilterNat.{u} : Filter _) :=
    Ultrafilter.of_le Filter.cofinite (Set.finite_singleton x).compl_mem_cofinite
  rw [hs, Filter.mem_principal] at hxc
  exact hxc hx rfl

/-- `reducedPowerGerm ↑nonPrincipalUltrafilterNat` and `𝟭 (Type u)` have isomorphic finite
differences `≅ 1` (`Section4.tex`, lines 755–757). -/
@[no_expose] noncomputable def deltaNonPrincipalUltrafilterIsoId :
    delta (reducedPowerGerm (nonPrincipalUltrafilterNat.{u} : Filter (ULift.{u} ℕ))) ≅
      delta (𝟭 (Type u)) :=
  deltaReducedPowerUltrafilterIso nonPrincipalUltrafilterNat.{u} ≪≫ deltaIdIso.symm

private lemma not_iso_reducedPower_nonPrincipalUltrafilter_id :
    IsEmpty (reducedPowerGerm (nonPrincipalUltrafilterNat.{u} : Filter (ULift.{u} ℕ)) ≅
      𝟭 (Type u)) := by
  have : Infinite (ULift.{u} ℕ) := Infinite.of_injective ULift.up ULift.up_injective
  refine ⟨fun e ↦ ?_⟩
  let ℱ : Filter (ULift.{u} ℕ) := nonPrincipalUltrafilterNat.{u}
  let idGerm : (reducedPowerGerm ℱ).obj (ULift.{u} ℕ) :=
    ((id : ULift.{u} ℕ → ULift.{u} ℕ) : Filter.Germ ℱ (ULift.{u} ℕ))
  let n₀ : ULift.{u} ℕ := e.hom.app (ULift.{u} ℕ) idGerm
  let f : ULift.{u} ℕ ⟶ ULift.{u} Bool := ↾fun n ↦ ULift.up (decide (n = n₀))
  let c : ULift.{u} ℕ ⟶ ULift.{u} Bool := ↾fun _ ↦ ULift.up false
  have hGermEq : (reducedPowerGerm ℱ).map f idGerm = (reducedPowerGerm ℱ).map c idGerm := by
    refine Filter.Germ.coe_eq.2 (Filter.mem_of_superset
      (Ultrafilter.of_le Filter.cofinite (Set.finite_singleton n₀).compl_mem_cofinite)
      fun n hn ↦ ?_)
    have hne : n ≠ n₀ := hn
    change ULift.up (decide (n = n₀)) = ULift.up false
    simp [hne]
  have hNatF := NatTrans.naturality_apply e.hom f idGerm
  have hNatC := NatTrans.naturality_apply e.hom c idGerm
  have hTrueFalse : f n₀ = c n₀ := hNatF.symm.trans ((congrArg (e.hom.app _) hGermEq).trans hNatC)
  have hval : ULift.up (decide (n₀ = n₀)) = ULift.up false := hTrueFalse
  simp at hval

private noncomputable def coprodConstEmptyIso (F : Type u ⥤ Type u) (C : Type u) [IsEmpty C] :
    F ⨿ (Functor.const (Type u)).obj C ≅ F where
  hom := coprod.desc (𝟙 F)
    { app := fun X ↦ ↾(isEmptyElim : C → F.obj X)
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro (c : C); exact isEmptyElim c }
  inv := coprod.inl
  hom_inv_id := coprod.hom_ext (by simp)
    (by ext X : 2; apply ConcreteCategory.hom_ext; intro (c : C); exact isEmptyElim c)
  inv_hom_id := by simp

@[instance_reducible]
private def uniqueReducedPowerGermPUnit {A : Type u} (ℱ : Filter A) :
    Unique ((reducedPowerGerm ℱ).obj PUnit.{u + 1}) :=
  ⟨⟨((fun _ : A ↦ PUnit.unit) : Filter.Germ ℱ PUnit.{u + 1})⟩, fun g ↦
    g.inductionOn fun _ ↦ Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ rfl)⟩

/-- For the non-principal ultrafilter `nonPrincipalUltrafilterNat`, `reducedPowerGerm ↑𝒰` is not
isomorphic to `𝟭 (Type u) ⨿ const C` for any `C : Type u` (`Section4.tex`, lines 755–757). -/
theorem not_iso_id_coprod_const_nonPrincipalUltrafilter (C : Type u) :
    IsEmpty (reducedPowerGerm (nonPrincipalUltrafilterNat.{u} : Filter (ULift.{u} ℕ)) ≅
      𝟭 (Type u) ⨿ (Functor.const (Type u)).obj C) := by
  refine ⟨fun e ↦ ?_⟩
  let _ : Unique ((reducedPowerGerm (nonPrincipalUltrafilterNat.{u} :
      Filter (ULift.{u} ℕ))).obj PUnit.{u + 1}) := uniqueReducedPowerGermPUnit _
  let eqv := (e.app PUnit.{u + 1}).toEquiv.trans
    (FunctorToTypes.binaryCoproductEquiv (𝟭 (Type u))
      ((Functor.const (Type u)).obj C) PUnit.{u + 1})
  have : IsEmpty C := ⟨fun c ↦ Sum.inl_ne_inr (eqv.symm.injective
    (Subsingleton.elim (eqv.symm (.inl PUnit.unit)) (eqv.symm (.inr c))))⟩
  exact not_iso_reducedPower_nonPrincipalUltrafilter_id.false
    (e ≪≫ coprodConstEmptyIso (𝟭 (Type u)) C)

/-- Symmetric form: `𝟭 (Type u)` is not isomorphic to `reducedPowerGerm ↑𝒰 ⨿ const C` for any
`C : Type u` (`Section4.tex`, lines 755–757). -/
theorem not_iso_nonPrincipalUltrafilter_coprod_const_id (C : Type u) :
    IsEmpty (𝟭 (Type u) ≅
      reducedPowerGerm (nonPrincipalUltrafilterNat.{u} : Filter (ULift.{u} ℕ)) ⨿
        (Functor.const (Type u)).obj C) := by
  refine ⟨fun e ↦ ?_⟩
  let G := reducedPowerGerm (nonPrincipalUltrafilterNat.{u} : Filter (ULift.{u} ℕ))
  let g₀ : G.obj PUnit.{u + 1} := (uniqueReducedPowerGermPUnit _).default
  have : Subsingleton ((𝟭 (Type u)).obj PUnit.{u + 1}) :=
    inferInstanceAs (Subsingleton PUnit.{u + 1})
  let eqv := (e.app PUnit.{u + 1}).toEquiv.trans
    (FunctorToTypes.binaryCoproductEquiv G ((Functor.const (Type u)).obj C) PUnit.{u + 1})
  have : IsEmpty C := ⟨fun c ↦ Sum.inl_ne_inr (eqv.symm.injective
    (Subsingleton.elim (eqv.symm (.inl g₀)) (eqv.symm (.inr c))))⟩
  exact not_iso_reducedPower_nonPrincipalUltrafilter_id.false
    ((e ≪≫ coprodConstEmptyIso G C).symm)

/-- Every filter `ℱ` on a finite type `A` equals `Filter.principal (⋂₀ ℱ.sets)`
(`Section4.tex`, lines 768–772). -/
theorem filter_eq_principal_sInter_of_finite {A : Type u} [Finite A] (ℱ : Filter A) :
    ℱ = Filter.principal (⋂₀ ℱ.sets) := by
  have hsInter : ⋂₀ ℱ.sets ∈ ℱ := (Filter.sInter_mem (Set.toFinite ℱ.sets)).2 fun _ h ↦ h
  exact le_antisymm (Filter.le_principal_iff.2 hsInter)
    fun _ hS ↦ Filter.mem_principal.2 (Set.sInter_subset_of_mem hS)

/-- Every filter `ℱ` on a finite type `A` is principal (`Section4.tex`, lines 768–772). -/
theorem filter_eq_principal_of_finite {A : Type u} [Finite A] (ℱ : Filter A) :
    ∃ A₀ : Set A, ℱ = Filter.principal A₀ :=
  ⟨⋂₀ ℱ.sets, filter_eq_principal_sInter_of_finite ℱ⟩

/-- For any filter `ℱ` on a finite type `A`, `reducedPowerColimit ℱ ≅ powerFunctor ↥(⋂₀ ℱ.sets)`
(`Section4.tex`, line 772). -/
@[no_expose] noncomputable def reducedPowerColimitFiniteIso {A : Type u} [Finite A] (ℱ : Filter A) :
    reducedPowerColimit ℱ ≅ powerFunctor ↥(⋂₀ ℱ.sets) :=
  eqToIso (congrArg reducedPowerColimit (filter_eq_principal_sInter_of_finite ℱ)) ≪≫
    reducedPowerColimitPrincipalIso (⋂₀ ℱ.sets)

/-- For any proper filter `ℱ` on a finite type `A`,
`reducedPowerGerm ℱ ≅ powerFunctor ↥(⋂₀ ℱ.sets)` (`Section4.tex`, line 772). -/
@[no_expose] noncomputable def reducedPowerGermFiniteIso {A : Type u} [Finite A] (ℱ : Filter A)
    [ℱ.NeBot] :
    reducedPowerGerm ℱ ≅ powerFunctor ↥(⋂₀ ℱ.sets) :=
  (reducedPowerColimitIsoGerm ℱ).symm ≪≫ reducedPowerColimitFiniteIso ℱ

end ConcludingRemarks

section ReducedPowerSeries

universe u

/-- Reduced power series functor `X ↦ ∐_{i ∈ I} C_i × X^{ℱ_i}` (`Section4.tex`, lines 759–764). -/
noncomputable def reducedPowerSeriesFunctor {I : Type u} (C : I → Type u) (A : I → Type u)
    (ℱ : ∀ i, Filter (A i)) : Type u ⥤ Type u :=
  ∐ fun i ↦ (Functor.const (Type u)).obj (C i) ⨯ reducedPowerColimit (ℱ i)

/-- Definitional expansion of `reducedPowerSeriesFunctor`. -/
theorem reducedPowerSeriesFunctor_def {I : Type u} (C : I → Type u) (A : I → Type u)
    (ℱ : ∀ i, Filter (A i)) :
    reducedPowerSeriesFunctor C A ℱ =
      ∐ fun i ↦ (Functor.const (Type u)).obj (C i) ⨯ reducedPowerColimit (ℱ i) := rfl

/-- Every reduced power series functor is taut (`Section4.tex`, lines 759–764). -/
theorem isTaut_reducedPowerSeriesFunctor {I : Type u} (C : I → Type u) (A : I → Type u)
    (ℱ : ∀ i, Filter (A i)) : IsTaut (reducedPowerSeriesFunctor C A ℱ) :=
  instIsTautSigma _

/-- Typeclass instance witnessing that every reduced power series functor is taut. -/
instance instIsTautReducedPowerSeriesFunctor {I : Type u} (C : I → Type u) (A : I → Type u)
    (ℱ : ∀ i, Filter (A i)) : IsTaut (reducedPowerSeriesFunctor C A ℱ) :=
  isTaut_reducedPowerSeriesFunctor C A ℱ

private noncomputable def sigmaSigmaIso {I : Type u} {J : I → Type u}
    (H : ∀ i, J i → Type u ⥤ Type u) :
    (∐ fun i ↦ ∐ fun j ↦ H i j) ≅ ∐ fun p : Σ i, J i ↦ H p.1 p.2 where
  hom := Sigma.desc fun i ↦ Sigma.desc fun j ↦ Sigma.ι (fun p : Σ i, J i ↦ H p.1 p.2) ⟨i, j⟩
  inv := Sigma.desc fun p ↦ Sigma.ι (H p.1) p.2 ≫ Sigma.ι (fun i ↦ ∐ H i) p.1
  hom_inv_id := Sigma.hom_ext _ _ fun i ↦ by
    rw [Category.comp_id, Sigma.ι_comp_desc_assoc]
    exact Sigma.hom_ext _ _ fun j ↦ by simp
  inv_hom_id := Sigma.hom_ext _ _ fun ⟨i, j⟩ ↦ by simp

private noncomputable def prodSigmaIso {J : Type u} (K : Type u ⥤ Type u)
    (F : J → Type u ⥤ Type u) :
    K ⨯ (∐ F) ≅ ∐ fun j ↦ K ⨯ F j := by
  let φ : (∐ fun j ↦ K ⨯ F j) ⟶ K ⨯ (∐ F) := Sigma.desc fun j ↦ prod.map (𝟙 K) (Sigma.ι F j)
  have : IsIso φ := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    let eCop (G : J → Type u ⥤ Type u) : (∐ G).obj X ≅ Σ j : J, (G j).obj X :=
      sigmaObjIso G X ≪≫ Types.coproductIso fun j ↦ (G j).obj X
    have heCop_inv (G : J → Type u ⥤ Type u) (j : J) (y : (G j).obj X) :
        (eCop G).inv ⟨j, y⟩ = (Sigma.ι G j).app X y := by
      change (sigmaObjIso G X).inv ((Types.coproductIso fun j ↦ (G j).obj X).inv ⟨j, y⟩) = _
      have h1 : (Types.coproductIso fun j ↦ (G j).obj X).inv ⟨j, y⟩ =
          Sigma.ι (fun j ↦ (G j).obj X) j y :=
        ConcreteCategory.congr_hom (Types.coproductIso_mk_comp_inv (fun j ↦ (G j).obj X) j) y
      rw [h1]
      exact ConcreteCategory.congr_hom (ι_comp_sigmaObjIso_inv G X j) y
    have heCop_hom (G : J → Type u ⥤ Type u) (j : J) (y : (G j).obj X) :
        (eCop G).hom ((Sigma.ι G j).app X y) = ⟨j, y⟩ := by
      rw [← heCop_inv G j y]
      exact Iso.inv_hom_id_apply (eCop G) ⟨j, y⟩
    let eL : (Σ j : J, K.obj X × (F j).obj X) ≃ (∐ fun j ↦ K ⨯ F j).obj X :=
      (Equiv.sigmaCongrRight fun j ↦ (FunctorToTypes.binaryProductEquiv K (F j) X).symm).trans
        (eCop fun j ↦ K ⨯ F j).symm.toEquiv
    let eR : (K ⨯ (∐ F)).obj X ≃ K.obj X × (Σ j : J, (F j).obj X) :=
      (FunctorToTypes.binaryProductEquiv K (∐ F) X).trans
        (Equiv.prodCongr (Equiv.refl _) (eCop F).toEquiv)
    let distrib : (Σ j : J, K.obj X × (F j).obj X) ≃ K.obj X × (Σ j : J, (F j).obj X) :=
      { toFun := fun ⟨j, k, y⟩ ↦ (k, ⟨j, y⟩)
        invFun := fun (k, ⟨j, y⟩) ↦ ⟨j, k, y⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun (_, ⟨_, _⟩) ↦ rfl }
    have hcomp : ∀ p : Σ j : J, K.obj X × (F j).obj X, eR (φ.app X (eL p)) = distrib p := by
      rintro ⟨j, k, y⟩
      have heL : eL ⟨j, k, y⟩ =
          (Sigma.ι (fun j ↦ K ⨯ F j) j).app X
            ((FunctorToTypes.binaryProductEquiv K (F j) X).symm (k, y)) :=
        heCop_inv (fun j ↦ K ⨯ F j) j _
      have hφ : φ.app X (eL ⟨j, k, y⟩) =
          (prod.map (𝟙 K) (Sigma.ι F j)).app X
            ((FunctorToTypes.binaryProductEquiv K (F j) X).symm (k, y)) := by
        rw [heL]
        exact ConcreteCategory.congr_hom
          (congr_app (Sigma.ι_comp_desc (fun j ↦ prod.map (𝟙 K) (Sigma.ι F j)) j) X) _
      have hfst : (prod.fst : K ⨯ (∐ F) ⟶ K).app X (φ.app X (eL ⟨j, k, y⟩)) = k := by
        rw [hφ]
        have h1 := ConcreteCategory.congr_hom (congr_app (prod.map_fst (𝟙 K) (Sigma.ι F j)) X)
          ((FunctorToTypes.binaryProductEquiv K (F j) X).symm (k, y))
        have h2 : (prod.fst : K ⨯ F j ⟶ K).app X
            ((FunctorToTypes.binaryProductEquiv K (F j) X).symm (k, y)) = k := by
          simp [FunctorToTypes.binaryProductEquiv]
        exact h1.trans (by simp [h2])
      have hsnd : (prod.snd : K ⨯ (∐ F) ⟶ ∐ F).app X (φ.app X (eL ⟨j, k, y⟩)) =
          (Sigma.ι F j).app X y := by
        rw [hφ]
        have h1 := ConcreteCategory.congr_hom (congr_app (prod.map_snd (𝟙 K) (Sigma.ι F j)) X)
          ((FunctorToTypes.binaryProductEquiv K (F j) X).symm (k, y))
        have h2 : (prod.snd : K ⨯ F j ⟶ F j).app X
            ((FunctorToTypes.binaryProductEquiv K (F j) X).symm (k, y)) = y := by
          simp [FunctorToTypes.binaryProductEquiv]
        exact h1.trans (congrArg ((Sigma.ι F j).app X) h2)
      refine Prod.ext hfst ?_
      change (eCop F).hom ((prod.snd : K ⨯ (∐ F) ⟶ ∐ F).app X (φ.app X (eL ⟨j, k, y⟩))) = ⟨j, y⟩
      rw [hsnd, heCop_hom]
    have hbij : Function.Bijective (fun p ↦ eR (φ.app X (eL p))) := by
      have : (fun p ↦ eR (φ.app X (eL p))) = distrib := funext hcomp
      rw [this]; exact distrib.bijective
    refine (isIso_iff_bijective (φ.app X)).2 ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · apply eL.symm.injective
      exact hbij.1 (by simp [hab])
    · obtain ⟨p, hp⟩ := hbij.2 (eR y)
      exact ⟨eL p, eR.injective hp⟩
  exact (asIso φ).symm

/-- Explicit natural isomorphism expressing `Δ` of a reduced power series as a reduced power series
(`Section4.tex`, lines 759–765). -/
@[no_expose] noncomputable def deltaReducedPowerSeriesIso {I : Type u} (C : I → Type u)
    (A : I → Type u) (ℱ : ∀ i, Filter (A i)) :
    delta (reducedPowerSeriesFunctor C A ℱ) ≅
      reducedPowerSeriesFunctor
        (I := Σ i : I, { q : Quotient (filterSubsetSetoid (ℱ i)) //
          q ≠ Quotient.mk (filterSubsetSetoid (ℱ i)) Set.univ })
        (fun p ↦ C p.1)
        (fun p ↦ ↥(filterSubsetRep p.2.1))
        (fun p ↦ restrictedFilter (ℱ p.1) (filterSubsetRep p.2.1)) :=
  deltaSigmaIso (fun i ↦ (Functor.const (Type u)).obj (C i) ⨯ reducedPowerColimit (ℱ i)) ≪≫
    Sigma.mapIso (fun i ↦
      deltaConstMulIso (C i) (reducedPowerColimit (ℱ i)) ≪≫
        prod.mapIso (Iso.refl _)
          (deltaReducedPowerColimitIso (ℱ i) (fun q ↦ filterSubsetRep q.1)
            (fun q ↦ quotient_mk_filterSubsetRep q.1)) ≪≫
        prodSigmaIso ((Functor.const (Type u)).obj (C i))
          (fun q : { q : Quotient (filterSubsetSetoid (ℱ i)) //
              q ≠ Quotient.mk (filterSubsetSetoid (ℱ i)) Set.univ } ↦
            reducedPowerColimit (restrictedFilter (ℱ i) (filterSubsetRep q.1)))) ≪≫
    sigmaSigmaIso (fun i (q : { q : Quotient (filterSubsetSetoid (ℱ i)) //
        q ≠ Quotient.mk (filterSubsetSetoid (ℱ i)) Set.univ }) ↦
      (Functor.const (Type u)).obj (C i) ⨯
        reducedPowerColimit (restrictedFilter (ℱ i) (filterSubsetRep q.1)))

/-- Closure of reduced power series under the difference operator `Δ`
(`Section4.tex`, lines 759–765). -/
theorem reducedPowerSeries_delta_closed {I : Type u} (C : I → Type u) (A : I → Type u)
    (ℱ : ∀ i, Filter (A i)) :
    ∃ (J : Type u) (D : J → Type u) (B : J → Type u) (𝒢 : ∀ j, Filter (B j)),
      Nonempty (delta (reducedPowerSeriesFunctor C A ℱ) ≅ reducedPowerSeriesFunctor D B 𝒢) :=
  ⟨Σ i : I, { q : Quotient (filterSubsetSetoid (ℱ i)) //
      q ≠ Quotient.mk (filterSubsetSetoid (ℱ i)) Set.univ },
    fun p ↦ C p.1,
    fun p ↦ ↥(filterSubsetRep p.2.1),
    fun p ↦ restrictedFilter (ℱ p.1) (filterSubsetRep p.2.1),
    ⟨deltaReducedPowerSeriesIso C A ℱ⟩⟩

end ReducedPowerSeries

end Papers.arxiv_2407_21129
