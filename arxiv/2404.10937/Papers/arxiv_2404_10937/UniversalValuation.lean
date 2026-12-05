module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bernardoni, "A Universal Property
   of the Spectrum of a Ring and the Semiring of its Ideals", arXiv:2404.10937,
   https://arxiv.org/abs/2404.10937. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Papers.arxiv_2404_10937.SemiringValuation

import Mathlib.Tactic.FinCases

/-!
# Universal Valuations, Additive Span Classification, and Noncommutative Matrix Examples

This module formalizes Section 3 ("Universal Valuations") of William Bernardoni,
*"A Universal Property of the Spectrum of a Ring and the Semiring of its Ideals"*
(`arXiv:2404.10937v1`), under standard Lean axioms over an arbitrary (not necessarily
commutative) unital ring `R`:

* Construction of the universal valuation Baker semiring `Γ_R` (`UniversalValSemiring R`) as the
  quotient of the free Boolean expression semiring `𝔹⟨x_R⟩` by the five valuation congruence
  relations, together with its canonical valuation `univVal R : R → Γ_R`, commutativity of `Γ_R`
  when `R` is commutative, universal factoring and bijection `ISR(Γ_R, Γ') ≃ Val(R, Γ')`, and
  initiality in the slice category `R ↓ ISR` (`ValuationSliceCat R`).
* Realization via `ℤ`-submodules of `R`: complete Baker semiring structure on `(Submodule ℤ R)ᵒᵈ`,
  the additive structure theorem identifying equality of finite sums in `Γ_R` with equality of
  `ℤ`-linear spans in `R` (`univVal_sum_eq_iff_span_eq`), the semiring isomorphism
  `Γ_R ≃+* (FGZSubmodule R)ᵒᵈ`, and universal initiality of `(Submodule ℤ R)ᵒᵈ` among valuations
  with complete Baker semiring codomains (`existsUnique_completeHom_zSubmoduleVal`).
* Complete formalization of the smallest noncommutative example `UpperTriF2` (upper triangular
  `2 × 2` matrices over `𝔽₂`), including its `6 × 6` multiplication table and all seven Fano-plane
  additive lines, three-element sums, and strict non-degeneracy in `Γ_R`.

## Main declarations

* `UniversalValRel`, `universalValCongruence`, `UniversalValSemiring`, `univVal`
* `exists_finset_sum_univVal`, `UniversalValSemiring.lift`, `UniversalValSemiring.hom_ext`,
  `UniversalValSemiring.existsUnique_ringHom`, `UniversalValSemiring.ringHomEquivValuation`
* `ValuationSliceCat`, `initialObj`, `isInitialUniversalVal`
* `instIsCompleteBakerSemiringZSubmoduleDual`, `zSubmoduleVal`,
  `SemiringValuation.geSubmodule`, `SemiringValuation.finset_sum_le_of_mem_span`
* `univVal_sum_le_iff_span_le`, `univVal_sum_eq_iff_span_eq`,
  `univVal_fintype_sum_eq_iff_span_eq`, `FGZSubmodule`, `univValSemiringEquivFGZSubmodule`,
  `zSubmoduleCompleteLift`, `existsUnique_completeHom_zSubmoduleVal`
* `upperTriF2Subring`, `UpperTriF2`, `matI`, `matJ`, `matK`, `xI`, `xJ`, `xK`, `xIJ`, `xJK`,
  `xIJK`, `upperTriF2Atoms_mul`, `fano_red_solid`, `fano_magenta_solid`, `fano_blue_solid`,
  `fano_black_solid`, `fano_black_dashed`, `fano_green_dashed`, `fano_orange_dashed`,
  `upperTriF2_three_sum_eq`, `upperTriF2_degenerate_three_sum`,
  `upperTriF2_one_add_xIJ_ne_three_sum`

## Source correspondence

* `template.tex` (Section 3, lines 482–615):
  * Proposition 3.1 (lines 484–501): `UniversalValSemiring.lift`,
    `UniversalValSemiring.existsUnique_ringHom`, `UniversalValSemiring.ringHomEquivValuation`,
    `ValuationSliceCat`, `initialObj`, `isInitialUniversalVal`.
  * Footnote 3 & Definition 3.3 (`\label{UnivVal}`, lines 507–527): `UniversalValRel`,
    `universalValCongruence`, `UniversalValSemiring`, `UniversalValSemiring.instCommSemiring`,
    `univVal`, `exists_finset_sum_univVal`.
  * Example 3.4 (`\label{ex:SmallestNC}`, lines 529–588): `UpperTriF2`, `card_upperTriF2`,
    `upperTriF2_span_generators`, `upperTriF2_noncommutative`, `matI`, `matJ`, `matK`, `xI`, `xJ`,
    `xK`, `xIJ`, `xJK`, `xIJK`, `univVal_matI_add_matK`,
    `exists_finset_sum_upperTriF2EightGenerators`, `universalValSemiring_upperTriF2_noncommutative`,
    `upperTriF2Atoms_mul`, `xI_mul_table`, `xJ_mul_table`, `xK_mul_table`, `xIJ_mul_table`,
    `xJK_mul_table`, `xIJK_mul_table`, `fano_red_solid`, `fano_magenta_solid`, `fano_blue_solid`,
    `fano_black_solid`, `fano_black_dashed`, `fano_green_dashed`, `fano_orange_dashed`,
    `upperTriF2_three_sum_eq`, `upperTriF2_degenerate_three_sum`,
    `upperTriF2_one_add_xIJ_ne_three_sum`.
  * Theorem 3.5 (`\label{thm:valladdstruct}`, lines 590–595): `univVal_sum_eq_iff_span_eq`,
    `univVal_fintype_sum_eq_iff_span_eq`, `univVal_sum_le_iff_span_le`.
  * Remark 3.2 & Remark 3.6 (lines 503–505, 597–612):
    `instIsCompleteBakerSemiringZSubmoduleDual`, `zSubmoduleVal`, `FGZSubmodule`,
    `fgZSubmoduleVal`, `univValSemiringEquivFGZSubmodule`, `zSubmoduleCompleteLift`,
    `existsUnique_completeHom_zSubmoduleVal`, `completeHomEquivValuation`.
-/

@[expose] public section

namespace Papers.arxiv_2404_10937
open scoped BigOperators Pointwise
universe u v

/-! ### 1. Construction of the universal valuation semiring `Γ_R` and universal property -/

/-- Generating relations on the free Boolean expression semiring `𝔹⟨x_R⟩` defining the universal
valuation congruence of a unital ring `R`. -/
inductive UniversalValRel (R : Type u) [Ring R] :
    FreeExprSemiring BoolSemiring R → FreeExprSemiring BoolSemiring R → Prop
  /-- Zero relation `x_0 ∼ 0`. -/
  | map_zero : UniversalValRel R (FreeExprSemiring.ofVar 0) 0
  /-- Multiplicative identity relation `x_1 ∼ 1`. -/
  | map_one : UniversalValRel R (FreeExprSemiring.ofVar 1) 1
  /-- Negation-of-one relation `x_{-1} ∼ 1`. -/
  | map_neg_one : UniversalValRel R (FreeExprSemiring.ofVar (-1)) 1
  /-- Multiplicativity relation `x_a * x_b ∼ x_{a * b}`. -/
  | map_mul (a b : R) : UniversalValRel R
      (FreeExprSemiring.ofVar a * FreeExprSemiring.ofVar b) (FreeExprSemiring.ofVar (a * b))
  /-- Superadditivity relation `x_{a + b} + x_a + x_b ∼ x_a + x_b`. -/
  | map_add (a b : R) : UniversalValRel R
      (FreeExprSemiring.ofVar (a + b) + FreeExprSemiring.ofVar a + FreeExprSemiring.ofVar b)
      (FreeExprSemiring.ofVar a + FreeExprSemiring.ofVar b)

/-- The semiring congruence on `𝔹⟨x_R⟩` generated by `UniversalValRel R`. -/
def universalValCongruence (R : Type u) [Ring R] : RingCon (FreeExprSemiring BoolSemiring R) :=
  ringConGen (UniversalValRel R)

/-- The universal valuation Baker semiring `Γ_R` of a (possibly noncommutative) unital ring `R`,
constructed as `𝔹⟨x_R⟩ / ∼` equipped with its natural Baker partial order. -/
def UniversalValSemiring (R : Type u) [Ring R] : Type u :=
  WithBakerOrder (universalValCongruence R).Quotient

namespace UniversalValSemiring
section Ring
variable {R : Type u} [Ring R]

/-- Unital semiring structure on `UniversalValSemiring R`. -/
instance instSemiring : Semiring (UniversalValSemiring R) :=
  inferInstanceAs (Semiring (WithBakerOrder (universalValCongruence R).Quotient))

/-- Additive idempotence (`x + x = x`) on `UniversalValSemiring R`. -/
instance instIsAddIdempotentSemiring : IsAddIdempotentSemiring (UniversalValSemiring R) :=
  inferInstanceAs (IsAddIdempotentSemiring (WithBakerOrder (universalValCongruence R).Quotient))

/-- Meet-semilattice structure (`a ⊓ b = a + b`) on `UniversalValSemiring R`. -/
instance instSemilatticeInf : SemilatticeInf (UniversalValSemiring R) :=
  inferInstanceAs (SemilatticeInf (WithBakerOrder (universalValCongruence R).Quotient))

/-- Top element (`⊤ = 0`) on `UniversalValSemiring R` for the Baker partial order. -/
instance instOrderTop : OrderTop (UniversalValSemiring R) :=
  inferInstanceAs (OrderTop (WithBakerOrder (universalValCongruence R).Quotient))

/-- Absorptive Baker semiring compatibility (`a ≤ b ↔ a + b = a`) on `UniversalValSemiring R`. -/
instance instIsBakerSemiring : IsBakerSemiring (UniversalValSemiring R) :=
  inferInstanceAs (IsBakerSemiring (WithBakerOrder (universalValCongruence R).Quotient))

/-- Canonical quotient semiring homomorphism `𝔹⟨x_R⟩ →+* UniversalValSemiring R`. -/
def mkHom : FreeExprSemiring BoolSemiring R →+* UniversalValSemiring R :=
  (WithBakerOrder.toBakerRingEquiv (universalValCongruence R).Quotient).toRingHom.comp
    (universalValCongruence R).mk'

private theorem mkHom_eq_of_rel {x y : FreeExprSemiring BoolSemiring R}
    (h : UniversalValRel R x y) : mkHom x = mkHom y :=
  congrArg WithBakerOrder.toBaker
    ((universalValCongruence R).eq.mpr (RingCon.le_ringConGen _ _ h))
end Ring
end UniversalValSemiring

/-- The canonical universal valuation `R → UniversalValSemiring R` sending `a ↦ [x_a]`. -/
def univVal (R : Type u) [Ring R] : SemiringValuation R (UniversalValSemiring R) where
  toFun a := UniversalValSemiring.mkHom (FreeExprSemiring.ofVar a)
  map_zero' := by exact UniversalValSemiring.mkHom_eq_of_rel .map_zero
  map_one' := by exact UniversalValSemiring.mkHom_eq_of_rel .map_one
  map_mul' a b := by exact (UniversalValSemiring.mkHom_eq_of_rel (.map_mul a b)).symm
  map_add_ge' a b := by
    have h := UniversalValSemiring.mkHom_eq_of_rel (.map_add a b); simp only [map_add] at h
    exact (SemiringValuation.superadditivity_iff_add_eq
      (fun x ↦ UniversalValSemiring.mkHom (FreeExprSemiring.ofVar x)) a b).mpr h
  map_neg_one' := by exact UniversalValSemiring.mkHom_eq_of_rel .map_neg_one

/-- `univVal R` evaluates `a : R` to the congruence class of `ofVar a` in `Γ_R`. -/
theorem univVal_def (R : Type u) [Ring R] (a : R) :
    univVal R a = UniversalValSemiring.mkHom (FreeExprSemiring.ofVar a) := rfl

private theorem finset_sum_union_baker {S α : Type*} [Semiring S] [PartialOrder S]
    [IsBakerSemiring S] [DecidableEq α] (s₁ s₂ : Finset α) (f : α → S) :
    ∑ a ∈ s₁ ∪ s₂, f a = (∑ a ∈ s₁, f a) + (∑ a ∈ s₂, f a) := by
  refine le_antisymm ?_ (le_finset_sum_iff _ _ |>.mpr fun a ha ↦ ?_)
  · rw [IsBakerSemiring.le_add_iff, le_finset_sum_iff, le_finset_sum_iff]
    exact ⟨fun a ha ↦ finset_sum_le f (Finset.mem_union_left s₂ ha),
      fun a ha ↦ finset_sum_le f (Finset.mem_union_right s₁ ha)⟩
  · rcases Finset.mem_union.mp ha with h₁ | h₂
    · exact (IsBakerSemiring.add_le_left _ _).trans (finset_sum_le f h₁)
    · exact (IsBakerSemiring.add_le_right _ _).trans (finset_sum_le f h₂)

private theorem finset_sum_image_baker {S α β : Type*} [Semiring S] [PartialOrder S]
    [IsBakerSemiring S] [DecidableEq α] (t : Finset β) (g : β → α) (f : α → S) :
    ∑ a ∈ t.image g, f a = ∑ b ∈ t, f (g b) := by
  refine le_antisymm ((le_finset_sum_iff _ _).mpr fun b hb ↦
      finset_sum_le f (Finset.mem_image_of_mem g hb))
    ((le_finset_sum_iff _ _).mpr fun a ha ↦ ?_)
  rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
  exact finset_sum_le (fun x ↦ f (g x)) hb

/-- Every element of `UniversalValSemiring R` is a finite sum of generators `univVal R a` over
some `s : Finset R`. -/
theorem exists_finset_sum_univVal {R : Type u} [Ring R] (x : UniversalValSemiring R) :
    ∃ s : Finset R, x = ∑ a ∈ s, univVal R a := by
  classical
  obtain ⟨q, rfl⟩ := (WithBakerOrder.toBakerRingEquiv _).surjective x
  obtain ⟨z, rfl⟩ := (universalValCongruence R).mk'_surjective q
  change ∃ s : Finset R, UniversalValSemiring.mkHom z = ∑ a ∈ s, univVal R a
  induction z using FreeExprSemiring.induction_on with
  | scalar b =>
    rcases b with ⟨_ | _⟩
    · exact ⟨∅, by change UniversalValSemiring.mkHom (FreeExprSemiring.ofScalar 0) = _; simp⟩
    · exact ⟨{1}, by change UniversalValSemiring.mkHom (FreeExprSemiring.ofScalar 1) = _; simp⟩
  | var r => exact ⟨{r}, by simp [univVal_def]⟩
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, hs₁⟩; rcases ih₂ with ⟨s₂, hs₂⟩
    exact ⟨s₁ ∪ s₂, by rw [map_add, hs₁, hs₂, finset_sum_union_baker]⟩
  | mul _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, hs₁⟩; rcases ih₂ with ⟨s₂, hs₂⟩
    refine ⟨(s₁ ×ˢ s₂).image (fun p ↦ p.1 * p.2), ?_⟩
    rw [map_mul, hs₁, hs₂, finset_sum_image_baker, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ ((univVal R).map_mul p.1 p.2).symm

namespace UniversalValSemiring

/-- When `R` is a commutative ring, `UniversalValSemiring R` is a commutative semiring. -/
instance instCommSemiring {R : Type u} [CommRing R] : CommSemiring (UniversalValSemiring R) where
  __ := instSemiring
  mul_comm x y := by
    obtain ⟨s, rfl⟩ := exists_finset_sum_univVal x; obtain ⟨t, rfl⟩ := exists_finset_sum_univVal y
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← (univVal R).map_mul, ← (univVal R).map_mul, mul_comm]

section UniversalProperty
variable {R : Type u} [Ring R]

/-- Semiring homomorphisms out of `UniversalValSemiring R` are uniquely determined by their values
on `univVal R r` for `r : R`. -/
theorem hom_ext {T : Type v} [Semiring T] {φ₁ φ₂ : UniversalValSemiring R →+* T}
    (h : ∀ r : R, φ₁ (univVal R r) = φ₂ (univVal R r)) : φ₁ = φ₂ := by
  ext x; obtain ⟨s, rfl⟩ := exists_finset_sum_univVal x; simp only [map_sum, h]

variable {Γ : Type v} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]

/-- Universal factoring semiring homomorphism `UniversalValSemiring R →+* Γ` induced by a
generalized valuation `ν : SemiringValuation R Γ`. -/
def lift (ν : SemiringValuation R Γ) : UniversalValSemiring R →+* Γ :=
  ((universalValCongruence R).lift (FreeExprSemiring.lift (boolSemiringHom Γ) ν) <| by
    dsimp only [universalValCongruence]; rw [RingCon.ringConGen_le]
    rintro _ _ (⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨a, b⟩ | ⟨a, b⟩)
    · change ν 0 = 0; exact ν.map_zero
    · change ν 1 = 1; exact ν.map_one
    · change ν (-1) = 1; exact ν.map_neg_one
    · change ν a * ν b = ν (a * b); exact (ν.map_mul a b).symm
    · change ν (a + b) + ν a + ν b = ν a + ν b
      exact (SemiringValuation.superadditivity_iff_add_eq ν a b).mp (ν.map_add_ge a b)).comp
    (WithBakerOrder.toBakerRingEquiv (universalValCongruence R).Quotient).symm.toRingHom

/-- Evaluating `lift ν` at `univVal R a` recovers `ν a`. -/
@[simp, grind =] theorem lift_univVal (ν : SemiringValuation R Γ) (a : R) :
    lift ν (univVal R a) = ν a := rfl

/-- Pushing `univVal R` forward along `lift ν` recovers `ν`. -/
@[simp, grind =] theorem comp_lift (ν : SemiringValuation R Γ) :
    (univVal R).comp (lift ν) = ν := SemiringValuation.ext fun _ ↦ rfl

/-- Any semiring homomorphism `φ : UniversalValSemiring R →+* Γ` factoring `ν` equals `lift ν`. -/
theorem ringHom_eq_lift {φ : UniversalValSemiring R →+* Γ} {ν : SemiringValuation R Γ}
    (h : (univVal R).comp φ = ν) : φ = lift ν :=
  hom_ext fun r ↦ by rw [lift_univVal, ← h]; rfl

/-- Universal property of `UniversalValSemiring R`: for every valuation `ν : SemiringValuation R Γ`,
there exists a unique semiring homomorphism `φ : UniversalValSemiring R →+* Γ` such that
`(univVal R).comp φ = ν`. -/
theorem existsUnique_ringHom (ν : SemiringValuation R Γ) :
    ∃! φ : UniversalValSemiring R →+* Γ, (univVal R).comp φ = ν :=
  ⟨lift ν, comp_lift ν, fun _ hφ ↦ ringHom_eq_lift hφ⟩

variable (R Γ) in
/-- Canonical bijection `ISR(Γ_R, Γ) ≃ Val(R, Γ)` between semiring homomorphisms out of `Γ_R` and
generalized valuations on `R` with codomain `Γ`. -/
def ringHomEquivValuation : (UniversalValSemiring R →+* Γ) ≃ SemiringValuation R Γ where
  toFun φ := (univVal R).comp φ
  invFun ν := lift ν
  left_inv _ := by exact (ringHom_eq_lift rfl).symm
  right_inv ν := by exact comp_lift ν

/-- Applying `ringHomEquivValuation` pushes `univVal R` forward along `φ`. -/
@[simp, grind =] theorem ringHomEquivValuation_apply (φ : UniversalValSemiring R →+* Γ) :
    ringHomEquivValuation R Γ φ = (univVal R).comp φ := rfl

/-- The inverse of `ringHomEquivValuation` is `UniversalValSemiring.lift`. -/
@[simp, grind =] theorem ringHomEquivValuation_symm_apply (ν : SemiringValuation R Γ) :
    (ringHomEquivValuation R Γ).symm ν = lift ν := rfl

end UniversalProperty
end UniversalValSemiring

/-- Object of the slice category `R ↓ \mathrm{ISR}` of generalized semiring valuations out of a
unital ring `R` into `Type u`-valued Baker semirings. -/
structure ValuationSliceCat (R : Type u) [Ring R] : Type (u + 1) where
  /-- The codomain Baker semiring `Γ`. -/
  carrier : Type u
  /-- Unital semiring structure on `carrier`. -/
  [semiring : Semiring carrier]
  /-- Partial order on `carrier`. -/
  [partialOrder : PartialOrder carrier]
  /-- Absorptive Baker semiring compatibility on `carrier`. -/
  [isBaker : IsBakerSemiring carrier]
  /-- The generalized semiring valuation `R → carrier`. -/
  val : SemiringValuation R carrier

attribute [local instance] ValuationSliceCat.semiring ValuationSliceCat.partialOrder
  ValuationSliceCat.isBaker

/-- Morphism type `{φ : X.carrier →+* Y.carrier // X.val.comp φ = Y.val}` in `ValuationSliceCat R`.
-/
abbrev ValuationSliceCat.Hom {R : Type u} [Ring R] (X Y : ValuationSliceCat R) : Type u :=
  {φ : X.carrier →+* Y.carrier // X.val.comp φ = Y.val}

/-- Category structure on `ValuationSliceCat R` whose morphisms `(Γ, ν) ⟶ (Γ', ν')` are unital
semiring homomorphisms `φ : Γ →+* Γ'` making the valuation triangle `ν.comp φ = ν'` commute. -/
instance instCategoryValuationSliceCat (R : Type u) [Ring R] :
    CategoryTheory.Category.{u} (ValuationSliceCat R) where
  Hom := ValuationSliceCat.Hom
  id X := ⟨RingHom.id X.carrier, by exact SemiringValuation.ext fun _ ↦ rfl⟩
  comp {X _ _} f g := ⟨g.1.comp f.1, by
    refine SemiringValuation.ext fun r ↦ ?_
    change g.1 (f.1 (X.val r)) = _
    exact (congrArg g.1 (DFunLike.congr_fun f.2 r)).trans (DFunLike.congr_fun g.2 r)⟩
  id_comp _ := by exact Subtype.ext (RingHom.ext fun _ ↦ rfl)
  comp_id _ := by exact Subtype.ext (RingHom.ext fun _ ↦ rfl)
  assoc _ _ _ := by exact Subtype.ext (RingHom.ext fun _ ↦ rfl)

/-- The canonical universal valuation object `(UniversalValSemiring R, univVal R)` in the slice
category `ValuationSliceCat R`. -/
def initialObj (R : Type u) [Ring R] : ValuationSliceCat R where
  carrier := UniversalValSemiring R
  val := univVal R

/-- `(UniversalValSemiring R, univVal R)` is initial in the slice category `ValuationSliceCat R`. -/
def isInitialUniversalVal (R : Type u) [Ring R] :
    CategoryTheory.Limits.IsInitial (initialObj R) :=
  CategoryTheory.Limits.IsInitial.ofUniqueHom
    (fun Y ↦ (⟨UniversalValSemiring.lift Y.val, UniversalValSemiring.comp_lift Y.val⟩ :
      ValuationSliceCat.Hom (initialObj R) Y))
    (fun Y (m : ValuationSliceCat.Hom (initialObj R) Y) ↦ by
      exact Subtype.ext (UniversalValSemiring.ringHom_eq_lift m.2))

/-- The slice category `ValuationSliceCat R` has an initial object. -/
instance instHasInitialValuationSliceCat (R : Type u) [Ring R] :
    CategoryTheory.Limits.HasInitial (ValuationSliceCat R) :=
  CategoryTheory.Limits.IsInitial.hasInitial (isInitialUniversalVal R)

/-! ### 2. `ℤ`-submodule semiring realization and the additive structure theorem for `Γ_R` -/

/-- `(Submodule ℤ R)ᵒᵈ` is a complete Baker semiring for any (not necessarily commutative) unital
ring `R`: `+` is `⊔`, `*` is submodule product, `0` is `⊥`, `1` is `ℤ ∙ 1`, and `sInf` is `sSup`. -/
instance instIsCompleteBakerSemiringZSubmoduleDual {R : Type u} [Ring R] :
    IsCompleteBakerSemiring (Submodule ℤ R)ᵒᵈ where
  mul_sInf a s := by
    rw [sInf_eq_iInf]
    apply OrderDual.ofDual.injective
    change OrderDual.ofDual a * OrderDual.ofDual (⨅ b ∈ s, b) =
      OrderDual.ofDual (⨅ b ∈ s, a * b)
    simp only [ofDual_iInf, Submodule.mul_iSup]
    rfl
  sInf_mul s a := by
    rw [sInf_eq_iInf]
    apply OrderDual.ofDual.injective
    change OrderDual.ofDual (⨅ b ∈ s, b) * OrderDual.ofDual a =
      OrderDual.ofDual (⨅ b ∈ s, b * a)
    simp only [ofDual_iInf, Submodule.iSup_mul]
    rfl

/-- Canonical `ℤ`-submodule valuation `R → (Submodule ℤ R)ᵒᵈ` sending `r ↦ ℤ ∙ r`. -/
def zSubmoduleVal (R : Type u) [Ring R] : SemiringValuation R (Submodule ℤ R)ᵒᵈ where
  toFun r := OrderDual.toDual (Submodule.span ℤ {r})
  map_zero' := by
    apply OrderDual.ofDual.injective
    exact Submodule.span_singleton_eq_bot.mpr rfl
  map_one' := by
    apply OrderDual.ofDual.injective
    exact Submodule.one_eq_span.symm
  map_mul' a b := by
    apply OrderDual.ofDual.injective
    change Submodule.span ℤ {a * b} = Submodule.span ℤ {a} * Submodule.span ℤ {b}
    rw [Submodule.span_mul_span, Set.singleton_mul_singleton]
  map_add_ge' a b := by
    change Submodule.span ℤ {a + b} ≤ Submodule.span ℤ {a} ⊔ Submodule.span ℤ {b}
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr <|
      Submodule.add_mem_sup (Submodule.mem_span_singleton_self a)
        (Submodule.mem_span_singleton_self b)
  map_neg_one' := by
    apply OrderDual.ofDual.injective
    change Submodule.span ℤ {(-1 : R)} = (1 : Submodule ℤ R)
    rw [Submodule.one_eq_span]
    refine le_antisymm
      ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (neg_mem (Submodule.mem_span_singleton_self 1)))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    simpa using neg_mem (Submodule.mem_span_singleton_self (-1 : R))

/-- Unwrapping `OrderDual.ofDual` on `zSubmoduleVal R r` yields `Submodule.span ℤ {r}`. -/
@[simp, grind =] theorem ofDual_zSubmoduleVal_apply (R : Type u) [Ring R] (r : R) :
    OrderDual.ofDual (zSubmoduleVal R r) = Submodule.span ℤ {r} := rfl

namespace SemiringValuation

section SpanLowerBound
variable {R : Type*} [Ring R] {Γ : Type*} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]

/-- Every generalized valuation satisfies `ν x ≤ ν (n • x)` for `n : ℕ`. -/
theorem le_map_nsmul (ν : SemiringValuation R Γ) (n : ℕ) (x : R) : ν x ≤ ν (n • x) := by
  induction n with
  | zero => rw [zero_nsmul, ν.map_zero]; exact IsBakerSemiring.le_zero (ν x)
  | succ k ih =>
    rw [succ_nsmul, ← IsAddIdempotentSemiring.add_self (ν x)]
    exact (IsBakerSemiring.add_mono ih le_rfl).trans (ν.map_add_ge (k • x) x)

/-- Every generalized valuation satisfies `ν x ≤ ν (n • x)` for `n : ℤ`. -/
theorem le_map_zsmul (ν : SemiringValuation R Γ) (n : ℤ) (x : R) : ν x ≤ ν (n • x) := by
  cases n with
  | ofNat k => simpa [natCast_zsmul] using ν.le_map_nsmul k x
  | negSucc k => rw [negSucc_zsmul, ν.map_neg]; exact ν.le_map_nsmul (k + 1) x

/-- For a generalized valuation `ν : SemiringValuation R Γ` and threshold `c : Γ`, the level set
`{x : R | c ≤ ν x}` forms a `ℤ`-submodule of `R`. -/
def geSubmodule (ν : SemiringValuation R Γ) (c : Γ) : Submodule ℤ R where
  carrier := {x : R | c ≤ ν x}
  zero_mem' := by rw [Set.mem_ofPred_eq, ν.map_zero]; exact IsBakerSemiring.le_zero c
  add_mem' hx hy := by exact (IsBakerSemiring.le_add hx hy).trans (ν.map_add_ge _ _)
  smul_mem' n x hx := by exact hx.trans (ν.le_map_zsmul n x)

/-- Membership in `ν.geSubmodule c` is equivalent to `c ≤ ν x`. -/
@[simp, grind =] theorem mem_geSubmodule_iff (ν : SemiringValuation R Γ) (c : Γ) {x : R} :
    x ∈ ν.geSubmodule c ↔ c ≤ ν x := Iff.rfl

/-- If `r` lies in the `ℤ`-span of `{f i | i ∈ I}`, then `∑ i ∈ I, ν (f i) ≤ ν r`. -/
theorem finset_sum_le_of_mem_span {ι : Type*} (ν : SemiringValuation R Γ)
    (I : Finset ι) (f : ι → R) {r : R} (hr : r ∈ Submodule.span ℤ (f '' (I : Set ι))) :
    (∑ i ∈ I, ν (f i)) ≤ ν r := by
  have hle : Submodule.span ℤ (f '' (I : Set ι)) ≤ ν.geSubmodule (∑ i ∈ I, ν (f i)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact finset_sum_le (fun j ↦ ν (f j)) hi
  exact hle hr

end SpanLowerBound
end SemiringValuation

private theorem ofDual_lift_zSubmoduleVal_sum {R : Type u} [Ring R] {ι : Type*}
    (I : Finset ι) (a : ι → R) :
    OrderDual.ofDual (UniversalValSemiring.lift (zSubmoduleVal R) (∑ i ∈ I, univVal R (a i))) =
      Submodule.span ℤ (a '' (I : Set ι)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    rw [Finset.sum_insert hi₀, map_add, UniversalValSemiring.lift_univVal]
    change Submodule.span ℤ {a i₀} ⊔ OrderDual.ofDual
        (UniversalValSemiring.lift (zSubmoduleVal R) (∑ i ∈ s, univVal R (a i))) = _
    rw [ih, ← Submodule.span_union, Finset.coe_insert, Set.image_insert_eq, Set.singleton_union]

/-- Order characterization in `Γ_R`: a finite sum `∑ i ∈ I, univVal R (a i)` is bounded above by
`∑ j ∈ J, univVal R (b j)` in the Baker order if and only if the `ℤ`-span of `(b j)_{j ∈ J}` is
contained in the `ℤ`-span of `(a i)_{i ∈ I}`. -/
theorem univVal_sum_le_iff_span_le {R : Type u} [Ring R] {ι κ : Type*}
    (I : Finset ι) (J : Finset κ) (a : ι → R) (b : κ → R) :
    (∑ i ∈ I, univVal R (a i)) ≤ (∑ j ∈ J, univVal R (b j)) ↔
      Submodule.span ℤ (b '' (J : Set κ)) ≤ Submodule.span ℤ (a '' (I : Set ι)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := ringHom_monotone (UniversalValSemiring.lift (zSubmoduleVal R)) h
    change OrderDual.ofDual (UniversalValSemiring.lift (zSubmoduleVal R)
        (∑ j ∈ J, univVal R (b j))) ≤
      OrderDual.ofDual (UniversalValSemiring.lift (zSubmoduleVal R)
        (∑ i ∈ I, univVal R (a i))) at hm
    rwa [ofDual_lift_zSubmoduleVal_sum, ofDual_lift_zSubmoduleVal_sum] at hm
  · rw [le_finset_sum_iff]
    intro j hj
    exact (univVal R).finset_sum_le_of_mem_span I a
      (h (Submodule.subset_span ⟨j, hj, rfl⟩))

/-- Additive structure characterization for the universal valuation semiring `Γ_R`: for any finite
families `(a i)_{i ∈ I}` and `(b j)_{j ∈ J}` in a (possibly noncommutative) ring `R`,
`∑ i ∈ I, univVal R (a i) = ∑ j ∈ J, univVal R (b j)` holds in `Γ_R` if and only if
`Submodule.span ℤ (a '' I) = Submodule.span ℤ (b '' J)`. -/
theorem univVal_sum_eq_iff_span_eq {R : Type u} [Ring R] {ι κ : Type*}
    (I : Finset ι) (J : Finset κ) (a : ι → R) (b : κ → R) :
    (∑ i ∈ I, univVal R (a i)) = (∑ j ∈ J, univVal R (b j)) ↔
      Submodule.span ℤ (a '' (I : Set ι)) = Submodule.span ℤ (b '' (J : Set κ)) := by
  rw [le_antisymm_iff, univVal_sum_le_iff_span_le, univVal_sum_le_iff_span_le,
    and_comm, ← le_antisymm_iff]

/-- Fintype-indexed additive structure characterization for `Γ_R`:
`(∑ i : I, univVal R (a i)) = (∑ j : J, univVal R (b j))` holds in `Γ_R` if and only if
`Submodule.span ℤ (Set.range a) = Submodule.span ℤ (Set.range b)`. -/
theorem univVal_fintype_sum_eq_iff_span_eq {R : Type u} [Ring R] {I J : Type*}
    [Fintype I] [Fintype J] (a : I → R) (b : J → R) :
    (∑ i : I, univVal R (a i)) = (∑ j : J, univVal R (b j)) ↔
      Submodule.span ℤ (Set.range a) = Submodule.span ℤ (Set.range b) := by
  simpa using univVal_sum_eq_iff_span_eq Finset.univ Finset.univ a b

/-- Subset-indexed additive structure characterization for `Γ_R`: for `s t : Finset R`,
`∑ a ∈ s, univVal R a = ∑ b ∈ t, univVal R b` if and only if
`Submodule.span ℤ (s : Set R) = Submodule.span ℤ (t : Set R)`. -/
theorem univVal_finset_sum_id_eq_iff_span_eq {R : Type u} [Ring R] (s t : Finset R) :
    (∑ a ∈ s, univVal R a) = (∑ b ∈ t, univVal R b) ↔
      Submodule.span ℤ (s : Set R) = Submodule.span ℤ (t : Set R) := by
  simpa using univVal_sum_eq_iff_span_eq s t id id

/-- Order characterization on singletons in `Γ_R`: `univVal R a ≤ univVal R b` if and only if
`b ∈ Submodule.span ℤ {a}`. -/
theorem univVal_le_iff_mem_span_singleton {R : Type u} [Ring R] (a b : R) :
    univVal R a ≤ univVal R b ↔ b ∈ Submodule.span ℤ {a} := by
  simpa [Submodule.span_singleton_le_iff_mem] using
    univVal_sum_le_iff_span_le ({0} : Finset (Fin 1)) ({0} : Finset (Fin 1))
      (fun _ ↦ a) (fun _ ↦ b)

/-- Equality on singletons in `Γ_R`: `univVal R a = univVal R b` if and only if
`Submodule.span ℤ {a} = Submodule.span ℤ {b}`. -/
theorem univVal_eq_iff_span_singleton_eq {R : Type u} [Ring R] (a b : R) :
    univVal R a = univVal R b ↔ Submodule.span ℤ {a} = Submodule.span ℤ {b} := by
  simpa using
    univVal_sum_eq_iff_span_eq ({0} : Finset (Fin 1)) ({0} : Finset (Fin 1))
      (fun _ ↦ a) (fun _ ↦ b)

/-- `univVal R a = 0` in `Γ_R` if and only if `a = 0`. -/
@[simp, grind =] theorem univVal_eq_zero_iff {R : Type u} [Ring R] (a : R) :
    univVal R a = 0 ↔ a = 0 := by
  rw [← (univVal R).map_zero, univVal_eq_iff_span_singleton_eq,
    Submodule.span_singleton_eq_bot.mpr rfl, Submodule.span_singleton_eq_bot]

/-- `1 ≤ univVal R r` in `Γ_R` if and only if `r` lies in the image of `ℤ → R`. -/
theorem one_le_univVal_iff {R : Type u} [Ring R] (r : R) :
    (1 : UniversalValSemiring R) ≤ univVal R r ↔ ∃ n : ℤ, (n : R) = r := by
  rw [← (univVal R).map_one, univVal_le_iff_mem_span_singleton, Submodule.mem_span_singleton]
  simp

/-- The subsemiring of finitely generated `ℤ`-submodules of a unital ring `R`. -/
def fgZSubmoduleSubsemiring (R : Type u) [Ring R] : Subsemiring (Submodule ℤ R) where
  carrier := {M : Submodule ℤ R | M.FG}
  mul_mem' {M N} hM hN := by
    obtain ⟨s, rfl⟩ := hM
    obtain ⟨t, rfl⟩ := hN
    rw [Submodule.span_mul_span]
    exact Submodule.fg_span (s.finite_toSet.mul t.finite_toSet)
  one_mem' := by
    exact Submodule.one_eq_span (R := ℤ) (A := R) ▸ Submodule.fg_span_singleton (1 : R)
  add_mem' hM hN := by exact hM.sup hN
  zero_mem' := by exact Submodule.fg_bot

/-- Type of finitely generated `ℤ`-submodules `\mathrm{SubMod}^0_ℤ(R)` of a unital ring `R`. -/
abbrev FGZSubmodule (R : Type u) [Ring R] : Type u := ↥(fgZSubmoduleSubsemiring R)

/-- `(FGZSubmodule R)ᵒᵈ` is a Baker semiring with `M ≤ N ↔ N ⊆ M` and `M + N = M ⊔ N`. -/
instance instIsBakerSemiringFGZSubmoduleDual {R : Type u} [Ring R] :
    IsBakerSemiring (FGZSubmodule R)ᵒᵈ where
  add_idem a :=
    OrderDual.rec (fun x ↦ congrArg OrderDual.toDual (Subtype.ext (_root_.add_idem x.1))) a
  le_iff_add_eq_left a b := by
    induction a using OrderDual.rec with | toDual x =>
      induction b using OrderDual.rec with | toDual y =>
        change y.1 ≤ x.1 ↔ OrderDual.toDual (x + y) = OrderDual.toDual x
        rw [OrderDual.toDual_inj, Subtype.ext_iff]
        exact (add_eq_left_iff_le (a := x.1) (b := y.1)).symm

/-- Canonical generalized valuation `R → (FGZSubmodule R)ᵒᵈ` sending `r ↦ ℤ ∙ r`. -/
def fgZSubmoduleVal (R : Type u) [Ring R] : SemiringValuation R (FGZSubmodule R)ᵒᵈ where
  toFun r := OrderDual.toDual ⟨Submodule.span ℤ {r}, Submodule.fg_span_singleton r⟩
  map_zero' := by
    apply OrderDual.ofDual.injective; apply Subtype.ext
    exact Submodule.span_singleton_eq_bot.mpr rfl
  map_one' := by
    apply OrderDual.ofDual.injective; apply Subtype.ext
    exact Submodule.one_eq_span.symm
  map_mul' a b := by
    apply OrderDual.ofDual.injective; apply Subtype.ext
    change Submodule.span ℤ {a * b} = Submodule.span ℤ {a} * Submodule.span ℤ {b}
    rw [Submodule.span_mul_span, Set.singleton_mul_singleton]
  map_add_ge' a b := by
    change Submodule.span ℤ {a + b} ≤ Submodule.span ℤ {a} ⊔ Submodule.span ℤ {b}
    exact (zSubmoduleVal R).map_add_ge a b
  map_neg_one' := by
    apply OrderDual.ofDual.injective; apply Subtype.ext
    change Submodule.span ℤ {(-1 : R)} = (1 : Submodule ℤ R)
    exact congrArg OrderDual.ofDual (zSubmoduleVal R).map_neg_one

private def fgZSubmoduleDualInclusion (R : Type u) [Ring R] :
    (FGZSubmodule R)ᵒᵈ →+* (Submodule ℤ R)ᵒᵈ where
  toFun m := OrderDual.toDual (OrderDual.ofDual m).1
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

/-- Canonical semiring isomorphism `Γ_R ≃+* (FGZSubmodule R)ᵒᵈ` identifying the universal
valuation semiring of `R` with the semiring of finitely generated `ℤ`-submodules of `R`. -/
noncomputable def univValSemiringEquivFGZSubmodule (R : Type u) [Ring R] :
    UniversalValSemiring R ≃+* (FGZSubmodule R)ᵒᵈ :=
  RingEquiv.ofBijective (UniversalValSemiring.lift (fgZSubmoduleVal R)) <| by
    have hcomp : (fgZSubmoduleDualInclusion R).comp
        (UniversalValSemiring.lift (fgZSubmoduleVal R)) =
          UniversalValSemiring.lift (zSubmoduleVal R) :=
      UniversalValSemiring.ringHom_eq_lift (SemiringValuation.ext fun _ ↦ rfl)
    refine ⟨fun x y hxy ↦ ?_, fun m ↦ ?_⟩
    · have hz : UniversalValSemiring.lift (zSubmoduleVal R) x =
          UniversalValSemiring.lift (zSubmoduleVal R) y := by
        rw [← hcomp]; exact congrArg (fgZSubmoduleDualInclusion R) hxy
      obtain ⟨s, rfl⟩ := exists_finset_sum_univVal x; obtain ⟨t, rfl⟩ := exists_finset_sum_univVal y
      have hspan := congrArg OrderDual.ofDual hz
      rw [ofDual_lift_zSubmoduleVal_sum, ofDual_lift_zSubmoduleVal_sum,
        Set.image_id', Set.image_id'] at hspan
      exact (univVal_finset_sum_id_eq_iff_span_eq s t).mpr hspan
    · obtain ⟨s, hs⟩ := (OrderDual.ofDual m).2
      refine ⟨∑ a ∈ s, univVal R a, OrderDual.ofDual.injective (Subtype.ext ?_)⟩
      change OrderDual.ofDual ((fgZSubmoduleDualInclusion R).comp
        (UniversalValSemiring.lift (fgZSubmoduleVal R)) (∑ a ∈ s, univVal R a)) =
        (OrderDual.ofDual m).1
      rw [hcomp, ofDual_lift_zSubmoduleVal_sum, Set.image_id', hs]

/-- `univValSemiringEquivFGZSubmodule R` sends `univVal R r` to `fgZSubmoduleVal R r`. -/
@[simp, grind =] theorem univValSemiringEquivFGZSubmodule_univVal (R : Type u) [Ring R] (r : R) :
    univValSemiringEquivFGZSubmodule R (univVal R r) = fgZSubmoduleVal R r := rfl

section CompleteUniversalProperty
variable {R : Type u} [Ring R] {Γ : Type v} [Semiring Γ] [CompleteLattice Γ]
  [IsCompleteBakerSemiring Γ]

private theorem le_biInf_val_iff (ν : SemiringValuation R Γ) (M : (Submodule ℤ R)ᵒᵈ) (c : Γ) :
    c ≤ (⨅ x ∈ (OrderDual.ofDual M : Submodule ℤ R), ν x) ↔
      OrderDual.ofDual M ≤ ν.geSubmodule c := le_iInf₂_iff

/-- Universal complete Baker semiring homomorphism `(Submodule ℤ R)ᵒᵈ → Γ` induced by a valuation
`ν : SemiringValuation R Γ` into a complete Baker semiring, given by `M ↦ ⨅ x ∈ ofDual M, ν x`. -/
noncomputable def zSubmoduleCompleteLift (ν : SemiringValuation R Γ) :
    CompleteBakerSemiringHom (Submodule ℤ R)ᵒᵈ Γ where
  toFun M := ⨅ x ∈ (OrderDual.ofDual M : Submodule ℤ R), ν x
  map_zero' := by
    refine le_antisymm (IsBakerSemiring.le_zero _) (le_iInf₂ fun x hx ↦ ?_)
    rw [(Submodule.mem_bot ℤ).mp hx, ν.map_zero]
  map_one' := by
    exact le_antisymm
      ((iInf₂_le (1 : R) (Submodule.one_le.mp le_rfl)).trans_eq ν.map_one)
      ((le_biInf_val_iff ν 1 1).mpr
        (Submodule.one_le.mpr (by rw [ν.mem_geSubmodule_iff, ν.map_one])))
  map_add' M N := by
    refine le_antisymm (IsBakerSemiring.le_add_iff.mpr
      ⟨biInf_mono (le_sup_left : OrderDual.ofDual M ≤ OrderDual.ofDual (M + N)),
       biInf_mono (le_sup_right : OrderDual.ofDual N ≤ OrderDual.ofDual (M + N))⟩) ?_
    rw [le_biInf_val_iff]; change OrderDual.ofDual M ⊔ OrderDual.ofDual N ≤ _
    rw [sup_le_iff, ← le_biInf_val_iff, ← le_biInf_val_iff]
    exact ⟨IsBakerSemiring.add_le_left _ _, IsBakerSemiring.add_le_right _ _⟩
  map_mul' M N := by
    have hdistrib : (⨅ a ∈ (OrderDual.ofDual M : Submodule ℤ R), ν a) *
          (⨅ b ∈ (OrderDual.ofDual N : Submodule ℤ R), ν b) =
        ⨅ a ∈ (OrderDual.ofDual M : Submodule ℤ R),
          ⨅ b ∈ (OrderDual.ofDual N : Submodule ℤ R), ν (a * b) := by
      rw [IsCompleteBakerSemiring.iInf_mul]; refine iInf_congr fun a ↦ ?_
      rw [IsCompleteBakerSemiring.iInf_mul]; refine iInf_congr fun _ ↦ ?_
      rw [IsCompleteBakerSemiring.mul_iInf]; refine iInf_congr fun b ↦ ?_
      rw [IsCompleteBakerSemiring.mul_iInf]; exact iInf_congr fun _ ↦ (ν.map_mul a b).symm
    rw [hdistrib]
    refine le_antisymm (le_iInf₂ fun a ha ↦ le_iInf₂ fun b hb ↦
      iInf₂_le (a * b) (Submodule.mul_mem_mul ha hb)) ?_
    rw [le_biInf_val_iff]; change OrderDual.ofDual M * OrderDual.ofDual N ≤ _
    exact Submodule.mul_le.mpr fun a ha b hb ↦ (iInf₂_le a ha).trans (iInf₂_le b hb)
  map_sInf' s := by
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun M hM ↦ biInf_mono <| SetLike.coe_subset_coe.mpr ?_
      rw [ofDual_sInf]
      exact le_sSup (s := OrderDual.toDual ⁻¹' s) hM
    · rw [le_biInf_val_iff, ofDual_sInf, sSup_le_iff]
      intro A hA
      exact (le_biInf_val_iff ν (OrderDual.toDual A) _).mp (iInf₂_le (OrderDual.toDual A) hA)

/-- `zSubmoduleCompleteLift ν` evaluates on `M` to `⨅ x ∈ OrderDual.ofDual M, ν x`. -/
@[simp, grind =] theorem zSubmoduleCompleteLift_apply (ν : SemiringValuation R Γ)
    (M : (Submodule ℤ R)ᵒᵈ) :
    zSubmoduleCompleteLift ν M = ⨅ x ∈ (OrderDual.ofDual M : Submodule ℤ R), ν x := rfl

/-- Evaluating `zSubmoduleCompleteLift ν` on `zSubmoduleVal R r` recovers `ν r`. -/
@[grind =] theorem zSubmoduleCompleteLift_zSubmoduleVal (ν : SemiringValuation R Γ) (r : R) :
    zSubmoduleCompleteLift ν (zSubmoduleVal R r) = ν r := by
  rw [zSubmoduleCompleteLift_apply, ofDual_zSubmoduleVal_apply]
  refine le_antisymm (iInf₂_le r (Submodule.mem_span_singleton_self r)) ?_
  rw [le_iInf₂_iff]
  intro x hx
  obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.mp hx
  exact ν.le_map_zsmul n r

private theorem eq_iInf_zSubmoduleVal (M : (Submodule ℤ R)ᵒᵈ) :
    M = ⨅ x : ↥(OrderDual.ofDual M), zSubmoduleVal R x.1 := by
  apply OrderDual.ofDual.injective
  rw [ofDual_iInf]
  exact le_antisymm
    (fun x hx ↦ Submodule.mem_iSup_of_mem ⟨x, hx⟩ (Submodule.mem_span_singleton_self x))
    (iSup_le fun x ↦ (Submodule.span_singleton_le_iff_mem _ _).mpr x.2)

/-- `((Submodule ℤ R)ᵒᵈ, zSubmoduleVal R)` is initial among valuations into complete Baker
semirings: for every valuation `ν : SemiringValuation R Γ`, there exists a unique complete Baker
semiring homomorphism `φ : CompleteBakerSemiringHom (Submodule ℤ R)ᵒᵈ Γ` factoring `ν`. -/
theorem existsUnique_completeHom_zSubmoduleVal (ν : SemiringValuation R Γ) :
    ∃! φ : CompleteBakerSemiringHom (Submodule ℤ R)ᵒᵈ Γ,
      (zSubmoduleVal R).comp φ.toRingHom = ν := by
  refine ⟨zSubmoduleCompleteLift ν,
    SemiringValuation.ext (zSubmoduleCompleteLift_zSubmoduleVal ν), fun φ hφ ↦ ?_⟩
  ext M
  conv_lhs => rw [eq_iInf_zSubmoduleVal M]
  rw [φ.map_iInf, zSubmoduleCompleteLift_apply, iInf_subtype]
  refine iInf_congr fun x ↦ iInf_congr fun _ ↦ ?_
  exact DFunLike.congr_fun hφ x

variable (R Γ) in
/-- Canonical bijection between `CompleteBakerSemiringHom (Submodule ℤ R)ᵒᵈ Γ` and
`SemiringValuation R Γ` for any complete Baker semiring `Γ`. -/
noncomputable def completeHomEquivValuation :
    CompleteBakerSemiringHom (Submodule ℤ R)ᵒᵈ Γ ≃ SemiringValuation R Γ where
  toFun φ := (zSubmoduleVal R).comp φ.toRingHom
  invFun ν := zSubmoduleCompleteLift ν
  left_inv φ := by
    exact (existsUnique_completeHom_zSubmoduleVal ((zSubmoduleVal R).comp φ.toRingHom)).unique
      (SemiringValuation.ext (zSubmoduleCompleteLift_zSubmoduleVal _)) rfl
  right_inv ν := by exact SemiringValuation.ext (zSubmoduleCompleteLift_zSubmoduleVal ν)

end CompleteUniversalProperty

/-! ### 3. Smallest noncommutative example: upper triangular `2 × 2` matrices over `𝔽₂` -/

/-- The subring of upper triangular `2 × 2` matrices `{M | M 1 0 = 0}` over `𝔽₂` (`ZMod 2`). -/
def upperTriF2Subring : Subring (Matrix (Fin 2) (Fin 2) (ZMod 2)) where
  carrier := {M : Matrix (Fin 2) (Fin 2) (ZMod 2) | M 1 0 = 0}
  mul_mem' {A B} hA hB := by
    change (A * B) 1 0 = 0; rw [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]; simp
  one_mem' := Matrix.one_apply_ne (by decide)
  add_mem' {A B} hA hB := by change A 1 0 + B 1 0 = 0; rw [hA, hB, add_zero]
  zero_mem' := rfl
  neg_mem' {A} hA := by change -A 1 0 = 0; rw [hA, neg_zero]

/-- Decidable membership in `upperTriF2Subring`. -/
instance instDecidableMemUpperTriF2Subring : DecidablePred (· ∈ upperTriF2Subring) :=
  fun M ↦ inferInstanceAs (Decidable (M 1 0 = 0))

/-- The noncommutative ring of upper triangular `2 × 2` matrices over `𝔽₂`. -/
abbrev UpperTriF2 : Type := ↥upperTriF2Subring

/-- Explicit equivalence `UpperTriF2 ≃ ZMod 2 × ZMod 2 × ZMod 2` reading off `(M₀₀, M₀₁, M₁₁)`. -/
def upperTriF2EquivTriple : UpperTriF2 ≃ ZMod 2 × ZMod 2 × ZMod 2 where
  toFun M := (M.1 0 0, M.1 0 1, M.1 1 1)
  invFun t := ⟨Matrix.of ![![t.1, t.2.1], ![0, t.2.2]], rfl⟩
  left_inv M := by
    apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c
    exacts [rfl, rfl, M.2.symm, rfl]
  right_inv _ := rfl

/-- `UpperTriF2` has exactly `8` elements. -/
theorem card_upperTriF2 : Fintype.card UpperTriF2 = 8 :=
  (Fintype.card_congr upperTriF2EquivTriple).trans (by decide)

/-- Generator `i = [[1, 0], [0, 0]]` of `UpperTriF2`. -/
def matI : UpperTriF2 := ⟨Matrix.of ![![1, 0], ![0, 0]], rfl⟩
/-- Generator `j = [[0, 1], [0, 0]]` of `UpperTriF2`. -/
def matJ : UpperTriF2 := ⟨Matrix.of ![![0, 1], ![0, 0]], rfl⟩
/-- Generator `k = [[0, 0], [0, 1]]` of `UpperTriF2`. -/
def matK : UpperTriF2 := ⟨Matrix.of ![![0, 0], ![0, 1]], rfl⟩

/-- `UpperTriF2` is additively spanned over `ℤ` by `{matI, matJ, matK}`. -/
theorem upperTriF2_span_generators :
    Submodule.span ℤ ({matI, matJ, matK} : Set UpperTriF2) = ⊤ := by
  have hdecomp : ∀ M : UpperTriF2, M = (if M.1 0 0 = 1 then matI else 0) +
      (if M.1 0 1 = 1 then matJ else 0) + (if M.1 1 1 = 1 then matK else 0) := by decide
  rw [eq_top_iff]
  intro M _
  rw [hdecomp M]
  refine add_mem (add_mem ?_ ?_) ?_ <;> split_ifs <;>
    first | exact zero_mem _ | exact Submodule.subset_span (by simp)

/-- In `UpperTriF2`, `i + k` is the identity matrix `1`. -/
theorem matI_add_matK : matI + matK = 1 := by decide

/-- `UpperTriF2` is noncommutative (`matI * matJ = matJ ≠ 0 = matJ * matI`). -/
theorem upperTriF2_noncommutative : ∃ A B : UpperTriF2, A * B ≠ B * A :=
  ⟨matI, matJ, by decide⟩

/-- Generator `x_i = [x_{matI}]` in `UniversalValSemiring UpperTriF2`. -/
def xI : UniversalValSemiring UpperTriF2 := univVal UpperTriF2 matI
/-- Generator `x_j = [x_{matJ}]` in `UniversalValSemiring UpperTriF2`. -/
def xJ : UniversalValSemiring UpperTriF2 := univVal UpperTriF2 matJ
/-- Generator `x_k = [x_{matK}]` in `UniversalValSemiring UpperTriF2`. -/
def xK : UniversalValSemiring UpperTriF2 := univVal UpperTriF2 matK
/-- Generator `x_{i+j} = [x_{matI + matJ}]` in `UniversalValSemiring UpperTriF2`. -/
def xIJ : UniversalValSemiring UpperTriF2 := univVal UpperTriF2 (matI + matJ)
/-- Generator `x_{j+k} = [x_{matJ + matK}]` in `UniversalValSemiring UpperTriF2`. -/
def xJK : UniversalValSemiring UpperTriF2 := univVal UpperTriF2 (matJ + matK)
/-- Generator `x_{i+j+k} = [x_{matI + matJ + matK}]` in `UniversalValSemiring UpperTriF2`. -/
def xIJK : UniversalValSemiring UpperTriF2 := univVal UpperTriF2 (matI + matJ + matK)

/-- In `UniversalValSemiring UpperTriF2`, `x_{i + k} = x_1 = 1`. -/
theorem univVal_matI_add_matK : univVal UpperTriF2 (matI + matK) = 1 := by
  rw [matI_add_matK, SemiringValuation.map_one]

/-- The eight additive spanning elements `![0, 1, xI, xJ, xK, xIJ, xJK, xIJK]` of
`UniversalValSemiring UpperTriF2`. -/
def upperTriF2EightGenerators : Fin 8 → UniversalValSemiring UpperTriF2 :=
  ![0, 1, xI, xJ, xK, xIJ, xJK, xIJK]

/-- Every element of `UniversalValSemiring UpperTriF2` is a `𝔹`-linear combination (finite sum)
of elements from `![0, 1, xI, xJ, xK, xIJ, xJK, xIJK]`. -/
theorem exists_finset_sum_upperTriF2EightGenerators (z : UniversalValSemiring UpperTriF2) :
    ∃ s : Finset (Fin 8), z = ∑ idx ∈ s, upperTriF2EightGenerators idx := by
  obtain ⟨t, rfl⟩ := exists_finset_sum_univVal z
  let enumMat : Fin 8 → UpperTriF2 :=
    ![0, 1, matI, matJ, matK, matI + matJ, matJ + matK, matI + matJ + matK]
  have hsurj : ∀ M : UpperTriF2, ∃ idx : Fin 8, enumMat idx = M := by decide
  choose g hg using hsurj
  have heval : ∀ idx : Fin 8, univVal UpperTriF2 (enumMat idx) = upperTriF2EightGenerators idx := by
    intro idx
    fin_cases idx <;> simp [enumMat, upperTriF2EightGenerators, xI, xJ, xK, xIJ, xJK, xIJK]
  refine ⟨t.image g, ?_⟩
  rw [finset_sum_image_baker]
  exact Finset.sum_congr rfl fun M _ ↦ by rw [← heval (g M), hg M]

/-- `x_j ≠ 0` in `UniversalValSemiring UpperTriF2`. -/
theorem xJ_ne_zero : xJ ≠ 0 := (univVal_eq_zero_iff matJ).not.mpr (by decide)

private theorem upperTriVal_mul (a b : UpperTriF2) :
    univVal UpperTriF2 a * univVal UpperTriF2 b = univVal UpperTriF2 (a * b) :=
  ((univVal UpperTriF2).map_mul a b).symm

private theorem upperTriVal_mul_zero {a b : UpperTriF2} (h : a * b = 0) :
    univVal UpperTriF2 a * univVal UpperTriF2 b = 0 := by
  rw [upperTriVal_mul, h, SemiringValuation.map_zero]

/-- `x_i * x_j = x_j` in `UniversalValSemiring UpperTriF2`. -/
theorem xI_mul_xJ : xI * xJ = xJ := (upperTriVal_mul matI matJ).trans (congrArg _ (by decide))

/-- `x_j * x_i = 0` in `UniversalValSemiring UpperTriF2`. -/
theorem xJ_mul_xI : xJ * xI = 0 := upperTriVal_mul_zero (by decide)

/-- `UniversalValSemiring UpperTriF2` is noncommutative (`x_i * x_j ≠ x_j * x_i`). -/
theorem universalValSemiring_upperTriF2_noncommutative :
    ∃ x y : UniversalValSemiring UpperTriF2, x * y ≠ y * x :=
  ⟨xI, xJ, by rw [xI_mul_xJ, xJ_mul_xI]; exact xJ_ne_zero⟩

/-- First row (`x_i`) of the `6 × 6` multiplication table of `UniversalValSemiring UpperTriF2`. -/
theorem xI_mul_table :
    xI * xI = xI ∧ xI * xJ = xJ ∧ xI * xK = 0 ∧
      xI * xIJ = xIJ ∧ xI * xJK = xJ ∧ xI * xIJK = xIJ :=
  ⟨(upperTriVal_mul _ _).trans (congrArg _ (by decide)), xI_mul_xJ,
    upperTriVal_mul_zero (by decide), (upperTriVal_mul _ _).trans (congrArg _ (by decide)),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide)),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide))⟩

/-- Second row (`x_j`) of the `6 × 6` multiplication table of `UniversalValSemiring UpperTriF2`. -/
theorem xJ_mul_table :
    xJ * xI = 0 ∧ xJ * xJ = 0 ∧ xJ * xK = xJ ∧
      xJ * xIJ = 0 ∧ xJ * xJK = xJ ∧ xJ * xIJK = xJ :=
  ⟨xJ_mul_xI, upperTriVal_mul_zero (by decide),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide)), upperTriVal_mul_zero (by decide),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide)),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide))⟩

/-- Third row (`x_k`) of the `6 × 6` multiplication table of `UniversalValSemiring UpperTriF2`. -/
theorem xK_mul_table :
    xK * xI = 0 ∧ xK * xJ = 0 ∧ xK * xK = xK ∧
      xK * xIJ = 0 ∧ xK * xJK = xK ∧ xK * xIJK = xK :=
  ⟨upperTriVal_mul_zero (by decide), upperTriVal_mul_zero (by decide),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide)), upperTriVal_mul_zero (by decide),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide)),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide))⟩

/-- Fourth row (`x_{i+j}`) of the `6 × 6` multiplication table of
`UniversalValSemiring UpperTriF2`. -/
theorem xIJ_mul_table :
    xIJ * xI = xI ∧ xIJ * xJ = xJ ∧ xIJ * xK = xJ ∧
      xIJ * xIJ = xIJ ∧ xIJ * xJK = 0 ∧ xIJ * xIJK = xI :=
  ⟨(upperTriVal_mul _ _).trans (congrArg _ (by decide)),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide)),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide)),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide)), upperTriVal_mul_zero (by decide),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide))⟩

/-- Fifth row (`x_{j+k}`) of the `6 × 6` multiplication table of
`UniversalValSemiring UpperTriF2`. -/
theorem xJK_mul_table :
    xJK * xI = 0 ∧ xJK * xJ = 0 ∧ xJK * xK = xJK ∧
      xJK * xIJ = 0 ∧ xJK * xJK = xJK ∧ xJK * xIJK = xJK :=
  ⟨upperTriVal_mul_zero (by decide), upperTriVal_mul_zero (by decide),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide)), upperTriVal_mul_zero (by decide),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide)),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide))⟩

/-- Sixth row (`x_{i+j+k}`) of the `6 × 6` multiplication table of
`UniversalValSemiring UpperTriF2`. -/
theorem xIJK_mul_table :
    xIJK * xI = xI ∧ xIJK * xJ = xJ ∧ xIJK * xK = xJK ∧
      xIJK * xIJ = xIJ ∧ xIJK * xJK = xK ∧ xIJK * xIJK = 1 :=
  ⟨(upperTriVal_mul _ _).trans (congrArg _ (by decide)),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide)),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide)),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide)),
    (upperTriVal_mul _ _).trans (congrArg _ (by decide)), by
      change univVal UpperTriF2 _ * univVal UpperTriF2 _ = 1
      rw [upperTriVal_mul, show (matI + matJ + matK) * (matI + matJ + matK) = 1 by decide,
        SemiringValuation.map_one]⟩

/-- The six non-unit, non-zero generator elements `![xI, xJ, xK, xIJ, xJK, xIJK]` of
`UniversalValSemiring UpperTriF2`. -/
def upperTriF2Atoms : Fin 6 → UniversalValSemiring UpperTriF2 :=
  ![xI, xJ, xK, xIJ, xJK, xIJK]

/-- Explicit `6 × 6` multiplication matrix of `upperTriF2Atoms` in
`UniversalValSemiring UpperTriF2`. -/
def upperTriF2MulTable : Matrix (Fin 6) (Fin 6) (UniversalValSemiring UpperTriF2) :=
  Matrix.of ![![xI, xJ, 0, xIJ, xJ, xIJ], ![0, 0, xJ, 0, xJ, xJ], ![0, 0, xK, 0, xK, xK],
              ![xI, xJ, xJ, xIJ, 0, xI], ![0, 0, xJK, 0, xJK, xJK], ![xI, xJ, xJK, xIJ, xK, 1]]

/-- Complete `6 × 6` multiplication table theorem: for all `r c : Fin 6`,
`upperTriF2Atoms r * upperTriF2Atoms c = upperTriF2MulTable r c`. -/
theorem upperTriF2Atoms_mul (r c : Fin 6) :
    upperTriF2Atoms r * upperTriF2Atoms c = upperTriF2MulTable r c := by
  obtain ⟨h00, h01, h02, h03, h04, h05⟩ := xI_mul_table
  obtain ⟨h10, h11, h12, h13, h14, h15⟩ := xJ_mul_table
  obtain ⟨h20, h21, h22, h23, h24, h25⟩ := xK_mul_table
  obtain ⟨h30, h31, h32, h33, h34, h35⟩ := xIJ_mul_table
  obtain ⟨h40, h41, h42, h43, h44, h45⟩ := xJK_mul_table
  obtain ⟨h50, h51, h52, h53, h54, h55⟩ := xIJK_mul_table
  fin_cases r <;> fin_cases c <;> simpa [upperTriF2Atoms, upperTriF2MulTable] using ‹_›

private theorem univVal_pair_eq_of_span_eq {R : Type u} [Ring R] {a b c d : R}
    (h : Submodule.span ℤ ({a, b} : Set R) = Submodule.span ℤ ({c, d} : Set R)) :
    univVal R a + univVal R b = univVal R c + univVal R d := by
  have hf : (∑ i : Fin 2, univVal R (![a, b] i)) = ∑ j : Fin 2, univVal R (![c, d] j) := by
    rw [univVal_fintype_sum_eq_iff_span_eq]
    have hr1 : Set.range ![a, b] = ({a, b} : Set R) := by ext x; simp [or_comm]
    have hr2 : Set.range ![c, d] = ({c, d} : Set R) := by ext x; simp [or_comm]
    rw [hr1, hr2, h]
  simpa [Fin.sum_univ_two] using hf

private theorem span_pair_eq_of_sum {R : Type u} [Ring R] (u₀ v₀ w₀ : R) (hw : u₀ + v₀ = w₀) :
    Submodule.span ℤ ({u₀, v₀} : Set R) = Submodule.span ℤ ({v₀, w₀} : Set R) ∧
      Submodule.span ℤ ({v₀, w₀} : Set R) = Submodule.span ℤ ({w₀, u₀} : Set R) := by
  subst hw
  have h1 : Submodule.span ℤ ({u₀, v₀} : Set R) = Submodule.span ℤ ({v₀, u₀ + v₀} : Set R) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_) <;> intro x hx <;>
      rcases Set.mem_insert_iff.mp hx with hx0 | hx'
    · exact Set.mem_of_eq_of_mem (by rw [hx0]; abel : x = (u₀ + v₀) - v₀)
        (sub_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
    · rw [Set.mem_singleton_iff.mp hx']; exact Submodule.subset_span (by simp)
    · rw [hx0]; exact Submodule.subset_span (by simp)
    · rw [Set.mem_singleton_iff.mp hx']
      exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  have h2 : Submodule.span ℤ ({u₀, v₀} : Set R) = Submodule.span ℤ ({u₀ + v₀, u₀} : Set R) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_) <;> intro x hx <;>
      rcases Set.mem_insert_iff.mp hx with hx0 | hx'
    · rw [hx0]; exact Submodule.subset_span (by simp)
    · exact Set.mem_of_eq_of_mem
        (by rw [Set.mem_singleton_iff.mp hx']; abel : x = (u₀ + v₀) - u₀)
        (sub_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
    · rw [hx0]; exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · rw [Set.mem_singleton_iff.mp hx']; exact Submodule.subset_span (by simp)
  exact ⟨h1, h1.symm.trans h2⟩

/-- Fano-plane additive identities (red solid edges `{1, x_i, x_k}`):
`x_i + x_k = x_k + 1 = 1 + x_i`. -/
theorem fano_red_solid : xI + xK = xK + 1 ∧ xK + 1 = 1 + xI := by
  obtain ⟨h1, h2⟩ := span_pair_eq_of_sum matI matK 1 (by decide)
  rw [← (univVal UpperTriF2).map_one]
  exact ⟨univVal_pair_eq_of_span_eq h1, univVal_pair_eq_of_span_eq h2⟩

/-- Fano-plane additive identities (magenta solid edges `{x_i, x_j, x_{i+j}}`):
`x_i + x_j = x_i + x_{i+j} = x_j + x_{i+j}`. -/
theorem fano_magenta_solid : xI + xJ = xI + xIJ ∧ xI + xIJ = xJ + xIJ := by
  obtain ⟨h1, h2⟩ := span_pair_eq_of_sum matJ matI (matI + matJ) (by decide)
  exact ⟨by rw [add_comm xI xJ]; exact univVal_pair_eq_of_span_eq h1,
    by rw [add_comm xJ xIJ]; exact univVal_pair_eq_of_span_eq h2⟩

/-- Fano-plane additive identities (blue solid edges `{x_k, x_j, x_{j+k}}`):
`x_k + x_j = x_k + x_{j+k} = x_j + x_{j+k}`. -/
theorem fano_blue_solid : xK + xJ = xK + xJK ∧ xK + xJK = xJ + xJK := by
  obtain ⟨h1, h2⟩ := span_pair_eq_of_sum matJ matK (matJ + matK) (by decide)
  exact ⟨by rw [add_comm xK xJ]; exact univVal_pair_eq_of_span_eq h1,
    by rw [add_comm xJ xJK]; exact univVal_pair_eq_of_span_eq h2⟩

/-- Fano-plane additive identities (black solid edges `{1, x_{i+j}, x_{j+k}}`):
`x_{i+j} + 1 = x_{j+k} + 1 = x_{j+k} + x_{i+j}`. -/
theorem fano_black_solid : xIJ + 1 = xJK + 1 ∧ xJK + 1 = xJK + xIJ := by
  obtain ⟨h1, h2⟩ := span_pair_eq_of_sum (matI + matJ) 1 (matJ + matK) (by decide)
  rw [← (univVal UpperTriF2).map_one]
  exact ⟨by rw [add_comm xJK]; exact univVal_pair_eq_of_span_eq h1,
    by rw [add_comm _ (univVal UpperTriF2 1)]; exact univVal_pair_eq_of_span_eq h2⟩

/-- Fano-plane additive identities (black dashed edges `{1, x_j, x_{i+j+k}}`):
`1 + x_{i+j+k} = x_{i+j+k} + x_j = 1 + x_j`. -/
theorem fano_black_dashed : 1 + xIJK = xIJK + xJ ∧ xIJK + xJ = 1 + xJ := by
  obtain ⟨h1, h2⟩ := span_pair_eq_of_sum 1 (matI + matJ + matK) matJ (by decide)
  rw [← (univVal UpperTriF2).map_one]
  exact ⟨univVal_pair_eq_of_span_eq h1,
    by rw [add_comm (univVal UpperTriF2 1) xJ]; exact univVal_pair_eq_of_span_eq h2⟩

/-- Fano-plane additive identities (green dashed edges `{x_i, x_{j+k}, x_{i+j+k}}`):
`x_i + x_{i+j+k} = x_{i+j+k} + x_{j+k} = x_i + x_{j+k}`. -/
theorem fano_green_dashed : xI + xIJK = xIJK + xJK ∧ xIJK + xJK = xI + xJK := by
  obtain ⟨h1, h2⟩ := span_pair_eq_of_sum matI (matI + matJ + matK) (matJ + matK) (by decide)
  exact ⟨univVal_pair_eq_of_span_eq h1,
    by rw [add_comm xI xJK]; exact univVal_pair_eq_of_span_eq h2⟩

/-- Fano-plane additive identities (orange dashed edges `{x_k, x_{i+j}, x_{i+j+k}}`):
`x_{i+j+k} + x_{i+j} = x_{i+j+k} + x_k = x_{i+j} + x_k`. -/
theorem fano_orange_dashed : xIJK + xIJ = xIJK + xK ∧ xIJK + xK = xIJ + xK := by
  obtain ⟨h1, h2⟩ := span_pair_eq_of_sum (matI + matJ) (matI + matJ + matK) matK (by decide)
  exact ⟨by rw [add_comm xIJK xIJ]; exact univVal_pair_eq_of_span_eq h1,
    by rw [add_comm xIJ xK]; exact univVal_pair_eq_of_span_eq h2⟩

private theorem range_vec3 {α : Type*} (a b c : α) :
    Set.range ![a, b, c] = ({a, b, c} : Set α) := by
  ext x; constructor
  · rintro ⟨idx, rfl⟩; fin_cases idx <;> simp
  · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

private theorem univVal_triple_eq_of_span_eq {R : Type u} [Ring R] {a b c d e f : R}
    (h : Submodule.span ℤ ({a, b, c} : Set R) = Submodule.span ℤ ({d, e, f} : Set R)) :
    univVal R a + univVal R b + univVal R c = univVal R d + univVal R e + univVal R f := by
  have hf : (∑ i : Fin 3, univVal R (![a, b, c] i)) = ∑ j : Fin 3, univVal R (![d, e, f] j) := by
    rw [univVal_fintype_sum_eq_iff_span_eq, range_vec3, range_vec3, h]
  simpa [Fin.sum_univ_three, add_assoc] using hf

/-- Non-degenerate three-element sum identity in `UniversalValSemiring UpperTriF2`:
`x_i + x_j + x_k = 1 + x_{i+j} + x_j`. -/
theorem upperTriF2_three_sum_eq : xI + xJ + xK = 1 + xIJ + xJ := by
  rw [← (univVal UpperTriF2).map_one]
  apply univVal_triple_eq_of_span_eq
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro x (rfl | rfl | rfl)
    · exact Set.mem_of_eq_of_mem (by decide : matI = (matI + matJ) - matJ)
        (sub_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
    · exact Submodule.subset_span (by simp)
    · exact Set.mem_of_eq_of_mem (by decide : matK = 1 - ((matI + matJ) - matJ))
        (sub_mem (Submodule.subset_span (by simp))
          (sub_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))))
  · rintro x (rfl | rfl | rfl)
    · exact Set.mem_of_eq_of_mem (by decide : (1 : UpperTriF2) = matI + matK)
        (add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
    · exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · exact Submodule.subset_span (by simp)

/-- Collinear three-element sum collapse in `UniversalValSemiring UpperTriF2`:
`1 + x_{i+j} + x_{j+k} = 1 + x_{i+j}`. -/
theorem upperTriF2_degenerate_three_sum : 1 + xIJ + xJK = 1 + xIJ := by
  have h : univVal UpperTriF2 1 + xIJ + xJK = univVal UpperTriF2 1 + xIJ + xIJ := by
    apply univVal_triple_eq_of_span_eq
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro x (rfl | rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Set.mem_of_eq_of_mem (by decide : matJ + matK = 1 - (matI + matJ))
          (sub_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
    · rintro x (rfl | rfl | rfl) <;> exact Submodule.subset_span (by simp)
  have hidem : (1 : UniversalValSemiring UpperTriF2) + xIJ + xIJ = 1 + xIJ := by
    rw [add_assoc, IsAddIdempotentSemiring.add_self]
  rwa [(univVal UpperTriF2).map_one, hidem] at h

private def upperTriEntrySumLinear : UpperTriF2 →ₗ[ℤ] ZMod 2 :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun M ↦ M.1 0 0 + M.1 0 1 + M.1 1 1
      map_zero' := by decide
      map_add' := fun A B ↦ by
        change (A.1 0 0 + B.1 0 0) + (A.1 0 1 + B.1 0 1) + (A.1 1 1 + B.1 1 1) =
          (A.1 0 0 + A.1 0 1 + A.1 1 1) + (B.1 0 0 + B.1 0 1 + B.1 1 1)
        ring }

/-- Strict non-equality in `UniversalValSemiring UpperTriF2`: the collinear sum `1 + x_{i+j}` is
strictly distinct from the non-collinear three-element sum `x_i + x_j + x_k`. -/
theorem upperTriF2_one_add_xIJ_ne_three_sum : 1 + xIJ ≠ xI + xJ + xK := by
  intro h
  have h3 : univVal UpperTriF2 1 + univVal UpperTriF2 (matI + matJ) +
      univVal UpperTriF2 (matI + matJ) =
      univVal UpperTriF2 matI + univVal UpperTriF2 matJ + univVal UpperTriF2 matK := by
    rw [add_assoc, IsAddIdempotentSemiring.add_self, (univVal UpperTriF2).map_one]; exact h
  have hf : (∑ n : Fin 3, univVal UpperTriF2 (![1, matI + matJ, matI + matJ] n)) =
      ∑ m : Fin 3, univVal UpperTriF2 (![matI, matJ, matK] m) := by
    simpa [Fin.sum_univ_three, add_assoc] using h3
  have hmemI : matI ∈ Submodule.span ℤ (Set.range ![1, matI + matJ, matI + matJ]) :=
    ((univVal_fintype_sum_eq_iff_span_eq _ _).mp hf).symm ▸ Submodule.subset_span ⟨0, rfl⟩
  have hker : Submodule.span ℤ (Set.range ![1, matI + matJ, matI + matJ]) ≤
      LinearMap.ker upperTriEntrySumLinear := by
    rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]; fin_cases idx <;> decide
  exact absurd (LinearMap.mem_ker.mp (hker hmemI)) (by decide)

end Papers.arxiv_2404_10937
