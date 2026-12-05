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

public import PaperLib.RingTheory.TwoSidedIdeal.Mul
public import Mathlib.Order.Closure
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Papers.arxiv_2404_10937.UniversalValuation

import Mathlib.Tactic.FinCases

/-!
# Positive Valuations, Valuation Rings, and the Semiring of Ideals

Section 4 Part 1 ("Positive Valuations", lines 616–843) of William Bernardoni, *"A Universal
Property of the Spectrum of a Ring and the Semiring of its Ideals"* (`arXiv:2404.10937v1`),
formalized under standard Lean axioms:

* **Positive valuations & subrings**: `SemiringValuation.IsPositive`, tropical positivity on
  `MinTropical (WithTop ℝ)`, `positiveSubring` as greatest positive subring, and
  `(univVal R).positiveSubring = (Int.castRingHom R).range`.
* **Generalized valuation rings**: `IsSemiringValuationRing R`, total ordering of ideals from
  `1`-comparable valuations, and equivalence with Mathlib's `ValuationRing R`.
* **Universal positive valuation semiring `Γ_R^+`**: `UniversalPosValSemiring R`, factoring
  bijection, and initiality in `PosValuationSliceCat R`.
* **Semiring of ideals & Galois correspondence**: complete Baker semiring structures on
  `(TwoSidedIdeal R)ᵒᵈ` and `(Ideal R)ᵒᵈ`, `principalIdealVal R`, Galois connections
  `idealOfVal ⊣ valOfIdeal` and `idealOfVal ⊣ cardValOfIdeal`, closure/kernel operators, complete,
  `|R|`-complete, and Noetherian factorizations, and `(Ideal R)ᵒᵈ ≃+* Γ_R^+`.
* **Examples**: positive `p`-adic valuation on `ℤ` (`p = 3`), and the five two-sided ideals of
  `UpperTriF2`, proving `Γ_{UpperTriF2}^+ ≃+* I(UpperTriF2) / ⟨(j) ∼ 0⟩` and
  `¬ Nonempty (Γ_{UpperTriF2}^+ ≃+* I(UpperTriF2))`.

## Main declarations

* `SemiringValuation.IsPositive`, `SemiringValuation.positiveSubring`, `positiveSubring_univVal`
* `IsSemiringValuationRing`, `ideals_total_of_one_comparable_valuation`,
  `isSemiringValuationRing_iff_valuationRing`
* `UniversalPosValSemiring`, `univPosVal`, `UniversalPosValSemiring.lift`, `PosValuationSliceCat`,
  `isInitialUniversalPosVal`, `instIsCompleteBakerSemiringTwoSidedIdealDual`,
  `instIsCompleteBakerSemiringIdealDual`, `principalIdealVal`, `idealOfVal`, `valOfIdeal`,
  `galoisConnection_idealOfVal_valOfIdeal`, `valClosureOperator`, `idealClosureOperator`,
  `valOfIdealHom`, `valOfIdeal_span`, `existsUnique_completeHom_principalIdealVal`,
  `cardValOfIdealHom`, `existsUnique_cardCompleteHom_principalIdealVal`, `noethValOfIdealHom`,
  `existsUnique_ringHom_principalIdealVal_of_noetherian`, `idealDualEquivUniversalPosVal`
* `intPadicPosValuation`, `valOfIdeal_idealOfVal_intPadicPosValuation`,
  `intPadicPosValuation_three_examples`, `upperTriF2_twoSidedIdeal_classification`,
  `upperTriIdeal_mul_table`, `upperTriUniversalPosValEquivQuotient`,
  `not_nonempty_ringEquiv_universalPosVal_twoSidedIdeal`

## Source correspondence

* `template.tex` (§4 Part 1, lines 616–843): Defs 4.1, 4.4, 4.7,
  4.11, 4.13–4.14; Rems 4.2, 4.5, 4.9, 4.16, 4.19–4.20; Props 4.3, 4.6, 4.10, 4.12; Thms 4.8,
  4.15 (`\label{thm:GaloisConnection}`), 4.18; Cors 4.21 (`\label{thm:I(R) initial}`), 4.22;
  Exs 4.17, 4.23.
-/

@[expose] public section
namespace Papers.arxiv_2404_10937
open scoped BigOperators Pointwise
universe u v

/-! ### 1. Positive valuations and positive subrings -/

namespace SemiringValuation
section Positive
variable {R R' Γ Γ' : Type*} [Ring R] [Ring R']
  [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
  [Semiring Γ'] [PartialOrder Γ'] [IsBakerSemiring Γ']
/-- A generalized semiring valuation `ν : R → Γ` is positive if `1 ≤ ν r` for all `r : R`. -/
def IsPositive (ν : SemiringValuation R Γ) : Prop := ∀ r : R, 1 ≤ ν r
/-- Unfolding characterization of `SemiringValuation.IsPositive`. -/
theorem isPositive_def (ν : SemiringValuation R Γ) : ν.IsPositive = ∀ r : R, 1 ≤ ν r := rfl
/-- Pointwise equivalence for `SemiringValuation.IsPositive`. -/
@[grind =] theorem isPositive_iff {ν : SemiringValuation R Γ} :
    ν.IsPositive ↔ ∀ r : R, 1 ≤ ν r := Iff.rfl
/-- Left absorption lower bound `ν a ≤ ν (r * a)` for a positive valuation `ν`. -/
theorem IsPositive.le_mul_left {ν : SemiringValuation R Γ} (hν : ν.IsPositive) (r a : R) :
    ν a ≤ ν (r * a) := by rw [ν.map_mul]; simpa using IsBakerSemiring.mul_le_mul_right' (hν r) (ν a)
/-- Right absorption lower bound `ν a ≤ ν (a * r)` for a positive valuation `ν`. -/
theorem IsPositive.le_mul_right {ν : SemiringValuation R Γ} (hν : ν.IsPositive) (a r : R) :
    ν a ≤ ν (a * r) := by rw [ν.map_mul]; simpa using IsBakerSemiring.mul_le_mul_left' (hν r) (ν a)
/-- Pushing a positive valuation forward along a semiring homomorphism preserves positivity. -/
theorem IsPositive.comp {ν : SemiringValuation R Γ} (hν : ν.IsPositive) (φ : Γ →+* Γ') :
    (ν.comp φ).IsPositive := fun r ↦ by
  rw [comp_apply, ← φ.map_one]; exact ringHom_monotone φ (hν r)
/-- Pulling a positive valuation back along a ring homomorphism preserves positivity. -/
theorem IsPositive.comap {ν : SemiringValuation R Γ} (hν : ν.IsPositive) (f : R' →+* R) :
    (ν.comap f).IsPositive := fun r ↦ hν (f r)
/-- Tropical positivity characterization `0 ≤ untrop (ν r)` on `MinTropical (WithTop ℝ)`. -/
theorem isPositive_minTropical_iff (ν : SemiringValuation R (MinTropical (WithTop ℝ))) :
    ν.IsPositive ↔ ∀ r : R, (0 : WithTop ℝ) ≤ MinTropical.untrop (ν r) := by
  simp only [IsPositive, ← MinTropical.untrop_le_iff, MinTropical.untrop_one]
/-- The `ν`-positive subring `R_+ = {r : R | 1 ≤ ν r}` of a generalized valuation `ν : R → Γ`. -/
def positiveSubring (ν : SemiringValuation R Γ) : Subring R where
  carrier := {r : R | 1 ≤ ν r}
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, ν.map_mul, ← mul_one (1 : Γ)]; exact IsBakerSemiring.mul_mono ha hb
  one_mem' := by rw [Set.mem_ofPred_eq, ν.map_one]
  add_mem' {a b} ha hb := (IsBakerSemiring.le_add ha hb).trans (ν.map_add_ge a b)
  zero_mem' := by rw [Set.mem_ofPred_eq, ν.map_zero]; exact IsBakerSemiring.le_zero 1
  neg_mem' {a} ha := by rw [Set.mem_ofPred_eq, ν.map_neg]; exact ha
/-- Membership in `ν.positiveSubring` is equivalent to `1 ≤ ν r`. -/
@[simp, grind =] theorem mem_positiveSubring_iff (ν : SemiringValuation R Γ) {r : R} :
    r ∈ ν.positiveSubring ↔ 1 ≤ ν r := Iff.rfl
/-- Canonical restriction of a generalized valuation `ν : R → Γ` to `ν.positiveSubring`. -/
def restrictPositiveSubring (ν : SemiringValuation R Γ) :
    SemiringValuation ν.positiveSubring Γ := ν.comap ν.positiveSubring.subtype
/-- Evaluating `ν.restrictPositiveSubring` on `x : ν.positiveSubring` agrees with `ν x.1`. -/
@[simp, grind =] theorem restrictPositiveSubring_apply (ν : SemiringValuation R Γ)
    (x : ν.positiveSubring) : ν.restrictPositiveSubring x = ν x.1 := rfl
/-- The restriction of any valuation `ν` to `ν.positiveSubring` is positive. -/
theorem isPositive_restrictPositiveSubring (ν : SemiringValuation R Γ) :
    ν.restrictPositiveSubring.IsPositive := fun x ↦ x.2
/-- `ν.positiveSubring` is the greatest subring of `R` on which `ν` restricts positively. -/
theorem isPositive_comap_subtype_iff (ν : SemiringValuation R Γ) (S : Subring R) :
    (ν.comap S.subtype).IsPositive ↔ S ≤ ν.positiveSubring :=
  ⟨fun h r hr ↦ h ⟨r, hr⟩, fun h x ↦ h x.2⟩
end Positive
end SemiringValuation

/-- The positive subring of `R` for `univVal R` is the canonical image of `ℤ` in `R`. -/
theorem positiveSubring_univVal (R : Type u) [Ring R] :
    (univVal R).positiveSubring = (Int.castRingHom R).range := by
  ext r; simp only [SemiringValuation.mem_positiveSubring_iff, one_le_univVal_iff,
    RingHom.mem_range, Int.coe_castRingHom]

/-! ### 2. Valuation rings and totally ordered ideals -/

/-- A commutative ring `R` is a generalized semiring valuation ring if `FractionRing R` admits a
linearly ordered Baker semiring valuation with positive subring
`(algebraMap R (FractionRing R)).range`. -/
def IsSemiringValuationRing (R : Type u) [CommRing R] : Prop :=
  ∃ (Γ : Type u) (_ : Semiring Γ) (_ : LinearOrder Γ) (_ : IsBakerSemiring Γ)
    (ν : SemiringValuation (FractionRing R) Γ),
    ν.positiveSubring = (algebraMap R (FractionRing R)).range
/-- Unfolding characterization of `IsSemiringValuationRing`. -/
theorem isSemiringValuationRing_def (R : Type u) [CommRing R] :
    IsSemiringValuationRing R ↔
      ∃ (Γ : Type u) (_ : Semiring Γ) (_ : LinearOrder Γ) (_ : IsBakerSemiring Γ)
        (ν : SemiringValuation (FractionRing R) Γ),
        ν.positiveSubring = (algebraMap R (FractionRing R)).range := Iff.rfl
/-- If `FractionRing R` admits a valuation `ν` into a Baker semiring `Γ` with every `ν k`
comparable to `1` and `ν.positiveSubring = (algebraMap R (FractionRing R)).range`, then the ideals
of `R` are totally ordered by inclusion. -/
theorem ideals_total_of_one_comparable_valuation {R : Type u} [CommRing R] [IsDomain R]
    {Γ : Type v} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
    (ν : SemiringValuation (FractionRing R) Γ) (hcomp : ∀ k : FractionRing R, ν k ≤ 1 ∨ 1 ≤ ν k)
    (hpos : ν.positiveSubring = (algebraMap R (FractionRing R)).range) :
    ∀ I J : Ideal R, I ≤ J ∨ J ≤ I := by
  have hprinc : ∀ a b : R, Ideal.span {a} ≤ Ideal.span {b} ∨ Ideal.span {b} ≤ Ideal.span {a} := by
    intro a b
    rcases eq_or_ne a 0 with rfl | ha; · exact Or.inl (by simp)
    rcases eq_or_ne b 0 with rfl | hb; · exact Or.inr (by simp)
    let xa : FractionRing R := algebraMap R (FractionRing R) a
    let xb : FractionRing R := algebraMap R (FractionRing R) b
    have hinj := IsFractionRing.injective R (FractionRing R)
    have hxa : xa ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha
    have hxb : xb ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
    rcases hcomp (xa * xb⁻¹) with hle | hge
    · have hinv : (1 : Γ) ≤ ν (xb * xa⁻¹) := by
        have h1 : (xa * xb⁻¹) * (xb * xa⁻¹) = 1 := by field_simp
        calc (1 : Γ) = ν ((xa * xb⁻¹) * (xb * xa⁻¹)) := by rw [h1, ν.map_one]
          _ = ν (xa * xb⁻¹) * ν (xb * xa⁻¹) := ν.map_mul _ _
          _ ≤ 1 * ν (xb * xa⁻¹) := IsBakerSemiring.mul_le_mul_right' hle _
          _ = ν (xb * xa⁻¹) := one_mul _
      obtain ⟨c, hc⟩ := RingHom.mem_range.mp (hpos ▸ ν.mem_positiveSubring_iff.mpr hinv)
      have hcb : c * a = b := hinj (by rw [map_mul, hc, mul_assoc, inv_mul_cancel₀ hxa, mul_one])
      exact Or.inr ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_span_singleton.mpr ⟨c, by rw [mul_comm, hcb]⟩))
    · obtain ⟨c, hc⟩ := RingHom.mem_range.mp (hpos ▸ ν.mem_positiveSubring_iff.mpr hge)
      have hca : c * b = a := hinj (by rw [map_mul, hc, mul_assoc, inv_mul_cancel₀ hxb, mul_one])
      exact Or.inl ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_span_singleton.mpr ⟨c, by rw [mul_comm, hca]⟩))
  intro I J; by_cases hIJ : I ≤ J; · exact Or.inl hIJ
  refine Or.inr fun b hb ↦ ?_
  obtain ⟨a, haI, haJ⟩ := Set.not_subset.mp hIJ
  rcases hprinc a b with hab | hba
  · exact False.elim (haJ ((Ideal.span_singleton_le_iff_mem J).mp
      (hab.trans ((Ideal.span_singleton_le_iff_mem J).mpr hb))))
  · exact (Ideal.span_singleton_le_iff_mem I).mp
      (hba.trans ((Ideal.span_singleton_le_iff_mem I).mpr haI))
/-- Every generalized semiring valuation ring has ideals totally ordered by inclusion. -/
theorem ideals_total_of_isSemiringValuationRing {R : Type u} [CommRing R] [IsDomain R]
    (hR : IsSemiringValuationRing R) : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I := by
  obtain ⟨Γ, _, _, _, ν, hpos⟩ := hR
  exact ideals_total_of_one_comparable_valuation ν (fun k ↦ le_total (ν k) 1) hpos
/-- Wrapper equipping any `LinearOrderedCommGroupWithZero G` with its `(max, *)` linearly ordered
Baker semiring structure (`a ≤ b ↔ b.val ≤ a.val`). -/
@[ext] structure ValueGroupBakerSemiring (G : Type u) where
  /-- Underlying element of `G`. -/
  val : G
namespace ValueGroupBakerSemiring
section GroupWithZero
variable {G : Type u} [LinearOrderedCommGroupWithZero G]
/-- Additive identity `0` in `ValueGroupBakerSemiring G`. -/
instance instZero : Zero (ValueGroupBakerSemiring G) := ⟨⟨0⟩⟩
/-- Multiplicative identity `1` in `ValueGroupBakerSemiring G`. -/
instance instOne : One (ValueGroupBakerSemiring G) := ⟨⟨1⟩⟩
/-- Idempotent addition `max` in `ValueGroupBakerSemiring G`. -/
instance instAdd : Add (ValueGroupBakerSemiring G) := ⟨fun a b ↦ ⟨max a.val b.val⟩⟩
/-- Multiplication inherited from `G` in `ValueGroupBakerSemiring G`. -/
instance instMul : Mul (ValueGroupBakerSemiring G) := ⟨fun a b ↦ ⟨a.val * b.val⟩⟩
/-- Commutative semiring structure `(max, *)` on `ValueGroupBakerSemiring G`. -/
instance instCommSemiring : CommSemiring (ValueGroupBakerSemiring G) where
  add_assoc a b c := ValueGroupBakerSemiring.ext (max_assoc a.val b.val c.val)
  zero_add _ := ValueGroupBakerSemiring.ext (max_eq_right zero_le)
  add_zero _ := ValueGroupBakerSemiring.ext (max_eq_left zero_le)
  add_comm a b := ValueGroupBakerSemiring.ext (max_comm a.val b.val); nsmul := nsmulRec
  mul_assoc a b c := ValueGroupBakerSemiring.ext (mul_assoc a.val b.val c.val)
  one_mul a := ValueGroupBakerSemiring.ext (one_mul a.val)
  mul_one a := ValueGroupBakerSemiring.ext (mul_one a.val)
  zero_mul a := ValueGroupBakerSemiring.ext (zero_mul a.val)
  mul_zero a := ValueGroupBakerSemiring.ext (mul_zero a.val)
  left_distrib a _ _ := ValueGroupBakerSemiring.ext <|
    Monotone.map_max fun _ _ h ↦ mul_le_mul_right h a.val
  right_distrib _ _ c := ValueGroupBakerSemiring.ext <|
    Monotone.map_max fun _ _ h ↦ mul_le_mul_left h c.val
  mul_comm a b := ValueGroupBakerSemiring.ext (mul_comm a.val b.val); npow := npowRec
/-- Reverse linear order `a ≤ b ↔ b.val ≤ a.val` on `ValueGroupBakerSemiring G`. -/
noncomputable instance instLinearOrder : LinearOrder (ValueGroupBakerSemiring G) where
  le a b := b.val ≤ a.val; lt a b := b.val < a.val; le_refl a := le_refl a.val
  le_trans _ _ _ hab hbc := le_trans hbc hab; lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ hab hba := ValueGroupBakerSemiring.ext (le_antisymm hba hab)
  le_total a b := le_total b.val a.val; toDecidableLE := Classical.decRel _
/-- Absorptive Baker semiring compatibility on `ValueGroupBakerSemiring G`. -/
instance instIsBakerSemiring : IsBakerSemiring (ValueGroupBakerSemiring G) where
  add_idem a := ValueGroupBakerSemiring.ext (max_self a.val)
  le_iff_add_eq_left a b := by
    change b.val ≤ a.val ↔ (⟨max a.val b.val⟩ : ValueGroupBakerSemiring G) = a
    rw [ValueGroupBakerSemiring.ext_iff, max_eq_left_iff]
end GroupWithZero
end ValueGroupBakerSemiring
/-- Convert a classical `Valuation R G` into `SemiringValuation R (ValueGroupBakerSemiring G)`. -/
def valuationToSemiringValuation {R : Type u} [Ring R] {G : Type v}
    [LinearOrderedCommGroupWithZero G] (v : Valuation R G) :
    SemiringValuation R (ValueGroupBakerSemiring G) where
  toFun r := ⟨v r⟩; map_zero' := ValueGroupBakerSemiring.ext v.map_zero
  map_one' := ValueGroupBakerSemiring.ext v.map_one
  map_mul' a b := ValueGroupBakerSemiring.ext (v.map_mul a b); map_add_ge' a b := v.map_add a b
  map_neg_one' := ValueGroupBakerSemiring.ext ((v.map_neg 1).trans v.map_one)
/-- Equivalence between `IsSemiringValuationRing R` and Mathlib's `ValuationRing R`. -/
theorem isSemiringValuationRing_iff_valuationRing {R : Type u} [CommRing R] [IsDomain R] :
    IsSemiringValuationRing R ↔ ValuationRing R := by
  refine ⟨fun hR ↦ ValuationRing.iff_ideal_total.mpr ⟨ideals_total_of_isSemiringValuationRing hR⟩,
    fun _ ↦ ?_⟩
  let G := ValuationRing.ValueGroup R (FractionRing R)
  refine ⟨ValueGroupBakerSemiring G, inferInstance, inferInstance, inferInstance,
    valuationToSemiringValuation (ValuationRing.valuation R (FractionRing R)), ?_⟩
  rw [← ValuationRing.range_algebraMap_eq R (FractionRing R)]; ext x
  exact (Valuation.mem_integer_iff (ValuationRing.valuation R (FractionRing R)) x).symm

/-! ### 3. The universal positive valuation semiring `Γ_R^+` -/

/-- Generating positivity relation `univVal R r + 1 ∼ 1` on `UniversalValSemiring R`. -/
inductive UniversalPosValRel (R : Type u) [Ring R] :
    UniversalValSemiring R → UniversalValSemiring R → Prop
  /-- Positivity relation `univVal R r + 1 ∼ 1` for each `r : R`. -/
  | pos (r : R) : UniversalPosValRel R (univVal R r + 1) 1
/-- Semiring congruence on `UniversalValSemiring R` generated by `UniversalPosValRel R`. -/
def universalPosValCongruence (R : Type u) [Ring R] : RingCon (UniversalValSemiring R) :=
  ringConGen (UniversalPosValRel R)
/-- The universal positive valuation Baker semiring `Γ_R^+ = Γ_R / ⟨x_r + 1 = 1⟩` of `R`. -/
def UniversalPosValSemiring (R : Type u) [Ring R] : Type u :=
  WithBakerOrder (universalPosValCongruence R).Quotient
namespace UniversalPosValSemiring
section Ring
variable {R : Type u} [Ring R]
/-- Unital semiring structure on `UniversalPosValSemiring R`. -/
instance instSemiring : Semiring (UniversalPosValSemiring R) :=
  inferInstanceAs (Semiring (WithBakerOrder (universalPosValCongruence R).Quotient))
/-- Additive idempotence (`x + x = x`) on `UniversalPosValSemiring R`. -/
instance instIsAddIdempotentSemiring : IsAddIdempotentSemiring (UniversalPosValSemiring R) :=
  inferInstanceAs (IsAddIdempotentSemiring (WithBakerOrder (universalPosValCongruence R).Quotient))
/-- Meet-semilattice structure (`a ⊓ b = a + b`) on `UniversalPosValSemiring R`. -/
instance instSemilatticeInf : SemilatticeInf (UniversalPosValSemiring R) :=
  inferInstanceAs (SemilatticeInf (WithBakerOrder (universalPosValCongruence R).Quotient))
/-- Top element (`⊤ = 0`) on `UniversalPosValSemiring R` for the Baker partial order. -/
instance instOrderTop : OrderTop (UniversalPosValSemiring R) :=
  inferInstanceAs (OrderTop (WithBakerOrder (universalPosValCongruence R).Quotient))
/-- Absorptive Baker semiring compatibility (`a ≤ b ↔ a + b = a`) on `UniversalPosValSemiring R`. -/
instance instIsBakerSemiring : IsBakerSemiring (UniversalPosValSemiring R) :=
  inferInstanceAs (IsBakerSemiring (WithBakerOrder (universalPosValCongruence R).Quotient))
/-- Canonical quotient homomorphism `UniversalValSemiring R →+* UniversalPosValSemiring R`. -/
def mkHom : UniversalValSemiring R →+* UniversalPosValSemiring R :=
  (WithBakerOrder.toBakerRingEquiv (universalPosValCongruence R).Quotient).toRingHom.comp
    (universalPosValCongruence R).mk'
private theorem mkHom_univVal_add_one (r : R) : mkHom (univVal R r + 1) = 1 :=
  congrArg WithBakerOrder.toBaker
    ((universalPosValCongruence R).eq.mpr (RingCon.le_ringConGen _ _ (.pos r)))
end Ring
end UniversalPosValSemiring
/-- The canonical universal positive valuation `R → UniversalPosValSemiring R`. -/
def univPosVal (R : Type u) [Ring R] : SemiringValuation R (UniversalPosValSemiring R) :=
  (univVal R).comp UniversalPosValSemiring.mkHom
/-- Definitional expansion of `univPosVal R r` via `UniversalPosValSemiring.mkHom`. -/
theorem univPosVal_def (R : Type u) [Ring R] (r : R) :
    univPosVal R r = UniversalPosValSemiring.mkHom (univVal R r) := rfl
/-- The canonical valuation `univPosVal R` is positive on `R`. -/
theorem isPositive_univPosVal (R : Type u) [Ring R] : (univPosVal R).IsPositive := fun r ↦ by
  rw [IsBakerSemiring.le_iff_add_eq_left, add_comm, univPosVal_def,
    ← UniversalPosValSemiring.mkHom.map_one, ← map_add]
  exact UniversalPosValSemiring.mkHom_univVal_add_one r
/-- Every element of `UniversalPosValSemiring R` is a finite sum of generators `univPosVal R a`. -/
theorem exists_finset_sum_univPosVal {R : Type u} [Ring R] (x : UniversalPosValSemiring R) :
    ∃ s : Finset R, x = ∑ a ∈ s, univPosVal R a := by
  obtain ⟨q, rfl⟩ := (WithBakerOrder.toBakerRingEquiv _).surjective x
  obtain ⟨y, rfl⟩ := (universalPosValCongruence R).mk'_surjective q
  obtain ⟨s, hs⟩ := exists_finset_sum_univVal y
  refine ⟨s, ?_⟩; change UniversalPosValSemiring.mkHom y = ∑ a ∈ s, univPosVal R a
  rw [hs, map_sum]; rfl
/-- Every element of `UniversalPosValSemiring R` is bounded below by `1`. -/
theorem one_le_universalPosVal {R : Type u} [Ring R] (x : UniversalPosValSemiring R) : 1 ≤ x := by
  obtain ⟨s, rfl⟩ := exists_finset_sum_univPosVal x
  exact (le_finset_sum_iff s (univPosVal R)).mpr fun a _ ↦ isPositive_univPosVal R a
namespace UniversalPosValSemiring
/-- Bottom element (`⊥ = 1`) on `UniversalPosValSemiring R` for the Baker partial order. -/
instance instOrderBot {R : Type u} [Ring R] : OrderBot (UniversalPosValSemiring R) where
  bot := 1; bot_le := one_le_universalPosVal
/-- When `R` is commutative, `UniversalPosValSemiring R` is a commutative semiring. -/
instance instCommSemiring {R : Type u} [CommRing R] :
    CommSemiring (UniversalPosValSemiring R) where
  __ := instSemiring
  mul_comm x y := by
    obtain ⟨s, rfl⟩ := exists_finset_sum_univPosVal x
    obtain ⟨t, rfl⟩ := exists_finset_sum_univPosVal y
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← (univPosVal R).map_mul, ← (univPosVal R).map_mul, mul_comm]
section UniversalProperty
variable {R : Type u} [Ring R]
/-- Semiring homomorphisms out of `UniversalPosValSemiring R` are determined on `univPosVal R r`. -/
theorem hom_ext {T : Type v} [Semiring T] {φ₁ φ₂ : UniversalPosValSemiring R →+* T}
    (h : ∀ r : R, φ₁ (univPosVal R r) = φ₂ (univPosVal R r)) : φ₁ = φ₂ := by
  ext x; obtain ⟨s, rfl⟩ := exists_finset_sum_univPosVal x; simp only [map_sum, h]
variable {Γ : Type v} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
/-- Universal factoring semiring homomorphism `UniversalPosValSemiring R →+* Γ` for positive `ν`. -/
def lift (ν : SemiringValuation R Γ) (hν : ν.IsPositive) : UniversalPosValSemiring R →+* Γ :=
  ((universalPosValCongruence R).lift (UniversalValSemiring.lift ν) <| by
    dsimp only [universalPosValCongruence]; rw [RingCon.ringConGen_le]; rintro _ _ ⟨r⟩
    change UniversalValSemiring.lift ν (univVal R r + 1) = UniversalValSemiring.lift ν 1
    rw [map_add, map_one, UniversalValSemiring.lift_univVal, add_comm]
    exact IsBakerSemiring.add_eq_left_of_le (hν r)).comp
    (WithBakerOrder.toBakerRingEquiv (universalPosValCongruence R).Quotient).symm.toRingHom
/-- Evaluating `lift ν hν` at `univPosVal R r` recovers `ν r`. -/
@[simp, grind =] theorem lift_univPosVal (ν : SemiringValuation R Γ) (hν : ν.IsPositive) (r : R) :
    lift ν hν (univPosVal R r) = ν r := rfl
/-- Pushing `univPosVal R` forward along `lift ν hν` recovers `ν`. -/
@[simp, grind =] theorem comp_lift (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    (univPosVal R).comp (lift ν hν) = ν := SemiringValuation.ext fun _ ↦ rfl
/-- Any semiring homomorphism `φ` factoring a positive valuation `ν` equals `lift ν hν`. -/
theorem ringHom_eq_lift {φ : UniversalPosValSemiring R →+* Γ} {ν : SemiringValuation R Γ}
    (hν : ν.IsPositive) (h : (univPosVal R).comp φ = ν) : φ = lift ν hν :=
  hom_ext fun r ↦ by rw [lift_univPosVal, ← h]; rfl
/-- Every positive valuation `ν` on `R` factors uniquely through `UniversalPosValSemiring R`. -/
theorem existsUnique_ringHom (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    ∃! φ : UniversalPosValSemiring R →+* Γ, (univPosVal R).comp φ = ν :=
  ⟨lift ν hν, comp_lift ν hν, fun _ hφ ↦ ringHom_eq_lift hν hφ⟩
variable (R Γ) in
/-- Bijection `(UniversalPosValSemiring R →+* Γ) ≃ {ν : SemiringValuation R Γ // ν.IsPositive}`. -/
def ringHomEquivPosValuation :
    (UniversalPosValSemiring R →+* Γ) ≃ {ν : SemiringValuation R Γ // ν.IsPositive} where
  toFun φ := ⟨(univPosVal R).comp φ, (isPositive_univPosVal R).comp φ⟩
  invFun ν := lift ν.1 ν.2; left_inv _ := (ringHom_eq_lift _ rfl).symm
  right_inv ν := Subtype.ext (comp_lift ν.1 ν.2)
end UniversalProperty
end UniversalPosValSemiring
/-- Object of the slice category of positive generalized valuations out of a unital ring `R`. -/
structure PosValuationSliceCat (R : Type u) [Ring R] : Type (u + 1) where
  /-- Codomain Baker semiring `Γ`. -/
  carrier : Type u
  /-- Unital semiring structure on `carrier`. -/
  [semiring : Semiring carrier]
  /-- Partial order on `carrier`. -/
  [partialOrder : PartialOrder carrier]
  /-- Absorptive Baker semiring compatibility on `carrier`. -/
  [isBaker : IsBakerSemiring carrier]
  /-- Generalized semiring valuation `R → carrier`. -/
  val : SemiringValuation R carrier
  /-- Positivity of `val`. -/
  isPos : val.IsPositive
attribute [local instance] PosValuationSliceCat.semiring PosValuationSliceCat.partialOrder
  PosValuationSliceCat.isBaker
/-- Morphism type in `PosValuationSliceCat R`. -/
abbrev PosValuationSliceCat.Hom {R : Type u} [Ring R] (X Y : PosValuationSliceCat R) : Type u :=
  {φ : X.carrier →+* Y.carrier // X.val.comp φ = Y.val}
/-- Category structure on `PosValuationSliceCat R`. -/
instance instCategoryPosValuationSliceCat (R : Type u) [Ring R] :
    CategoryTheory.Category.{u} (PosValuationSliceCat R) where
  Hom := PosValuationSliceCat.Hom; id X := ⟨RingHom.id X.carrier, SemiringValuation.ext fun _ ↦ rfl⟩
  comp f g := ⟨g.1.comp f.1, SemiringValuation.ext fun r ↦
    (congrArg g.1 (DFunLike.congr_fun f.2 r)).trans (DFunLike.congr_fun g.2 r)⟩
  id_comp _ := Subtype.ext (RingHom.ext fun _ ↦ rfl)
  comp_id _ := Subtype.ext (RingHom.ext fun _ ↦ rfl)
  assoc _ _ _ := Subtype.ext (RingHom.ext fun _ ↦ rfl)
/-- Canonical initial positive valuation object `(UniversalPosValSemiring R, univPosVal R)`. -/
def posInitialObj (R : Type u) [Ring R] : PosValuationSliceCat R where
  carrier := UniversalPosValSemiring R; val := univPosVal R; isPos := isPositive_univPosVal R
/-- `(UniversalPosValSemiring R, univPosVal R)` is initial in `PosValuationSliceCat R`. -/
def isInitialUniversalPosVal (R : Type u) [Ring R] :
    CategoryTheory.Limits.IsInitial (posInitialObj R) :=
  CategoryTheory.Limits.IsInitial.ofUniqueHom
    (fun Y ↦ (⟨UniversalPosValSemiring.lift Y.val Y.isPos,
      UniversalPosValSemiring.comp_lift Y.val Y.isPos⟩ : PosValuationSliceCat.Hom _ Y))
    (fun Y m ↦ Subtype.ext (UniversalPosValSemiring.ringHom_eq_lift Y.isPos m.2))
/-- `PosValuationSliceCat R` has an initial object. -/
instance instHasInitialPosValuationSliceCat (R : Type u) [Ring R] :
    CategoryTheory.Limits.HasInitial (PosValuationSliceCat R) :=
  CategoryTheory.Limits.IsInitial.hasInitial (isInitialUniversalPosVal R)

/-! ### 4. Semiring of ideals, Galois correspondence, and completeness tiers -/

/-- `(TwoSidedIdeal R)ᵒᵈ` is a complete Baker semiring for any unital ring `R`. -/
instance instIsCompleteBakerSemiringTwoSidedIdealDual {R : Type u} [Ring R] :
    IsCompleteBakerSemiring (TwoSidedIdeal R)ᵒᵈ where
  mul_sInf a s := by
    rw [sInf_eq_iInf]; apply OrderDual.ofDual.injective
    change OrderDual.ofDual a * OrderDual.ofDual (⨅ b ∈ s, b) = OrderDual.ofDual (⨅ b ∈ s, a * b)
    simp only [ofDual_iInf, TwoSidedIdeal.mul_iSup]; rfl
  sInf_mul s a := by
    rw [sInf_eq_iInf]; apply OrderDual.ofDual.injective
    change OrderDual.ofDual (⨅ b ∈ s, b) * OrderDual.ofDual a = OrderDual.ofDual (⨅ b ∈ s, b * a)
    simp only [ofDual_iInf, TwoSidedIdeal.iSup_mul]; rfl
/-- `(Ideal R)ᵒᵈ` is a complete commutative Baker semiring for any commutative ring `R`. -/
instance instIsCompleteBakerSemiringIdealDual {R : Type u} [CommRing R] :
    IsCompleteBakerSemiring (Ideal R)ᵒᵈ where
  mul_sInf a s := by
    rw [sInf_eq_iInf]; apply OrderDual.ofDual.injective
    change OrderDual.ofDual a * OrderDual.ofDual (⨅ b ∈ s, b) = OrderDual.ofDual (⨅ b ∈ s, a * b)
    simp only [ofDual_iInf, Submodule.mul_iSup]; rfl
  sInf_mul s a := by
    rw [sInf_eq_iInf]; apply OrderDual.ofDual.injective
    change OrderDual.ofDual (⨅ b ∈ s, b) * OrderDual.ofDual a = OrderDual.ofDual (⨅ b ∈ s, b * a)
    simp only [ofDual_iInf, Submodule.iSup_mul]; rfl
private theorem idealDual_one (R : Type u) [CommRing R] :
    (1 : (Ideal R)ᵒᵈ) = OrderDual.toDual ⊤ := congrArg OrderDual.toDual Ideal.one_eq_top
private theorem one_le_idealDual {R : Type u} [CommRing R] (I : (Ideal R)ᵒᵈ) : 1 ≤ I := by
  rw [idealDual_one]; exact le_top (a := OrderDual.ofDual I)
/-- The canonical principal ideal valuation `R → (Ideal R)ᵒᵈ` sending `r ↦ (r)`. -/
def principalIdealVal (R : Type u) [CommRing R] : SemiringValuation R (Ideal R)ᵒᵈ where
  toFun r := OrderDual.toDual (Ideal.span {r})
  map_zero' := OrderDual.ofDual.injective (Ideal.span_singleton_eq_bot.mpr rfl)
  map_one' := OrderDual.ofDual.injective (Ideal.span_singleton_one.trans Ideal.one_eq_top.symm)
  map_mul' a b := OrderDual.ofDual.injective (Ideal.span_singleton_mul_span_singleton a b).symm
  map_add_ge' _ _ := (Ideal.span_singleton_le_iff_mem _).mpr <|
    Submodule.add_mem_sup (Ideal.subset_span rfl) (Ideal.subset_span rfl)
  map_neg_one' := OrderDual.ofDual.injective <| by
    change Ideal.span {(-1 : R)} = OrderDual.ofDual (1 : (Ideal R)ᵒᵈ)
    rw [Ideal.span_singleton_neg, Ideal.span_singleton_one]; exact Ideal.one_eq_top.symm
/-- Unwrapping `OrderDual.ofDual` on `principalIdealVal R r` yields `Ideal.span {r}`. -/
@[simp, grind =] theorem ofDual_principalIdealVal_apply (R : Type u) [CommRing R] (r : R) :
    OrderDual.ofDual (principalIdealVal R r) = Ideal.span {r} := rfl
/-- The principal ideal valuation `principalIdealVal R` is positive. -/
theorem isPositive_principalIdealVal (R : Type u) [CommRing R] :
    (principalIdealVal R).IsPositive := fun r ↦ one_le_idealDual (principalIdealVal R r)
section IdealOfVal
variable {R : Type u} [CommRing R] {Γ : Type v} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
/-- Level-set ideal `I(γ) = {r : R | γ ≤ ν r}` in `(Ideal R)ᵒᵈ` for positive `ν`. -/
def idealOfVal (ν : SemiringValuation R Γ) (hν : ν.IsPositive) (γ : Γ) : (Ideal R)ᵒᵈ :=
  OrderDual.toDual
    { carrier := {r : R | γ ≤ ν r}
      zero_mem' := by rw [Set.mem_ofPred_eq, ν.map_zero]; exact IsBakerSemiring.le_zero γ
      add_mem' := fun ha hb ↦ (IsBakerSemiring.le_add ha hb).trans (ν.map_add_ge _ _)
      smul_mem' := fun c a ha ↦ by rw [smul_eq_mul]; exact ha.trans (hν.le_mul_left c a) }
/-- Membership in `OrderDual.ofDual (idealOfVal ν hν γ)` is equivalent to `γ ≤ ν r`. -/
@[simp, grind =] theorem mem_ofDual_idealOfVal_iff (ν : SemiringValuation R Γ) (hν : ν.IsPositive)
    (γ : Γ) {r : R} : r ∈ OrderDual.ofDual (idealOfVal ν hν γ) ↔ γ ≤ ν r := Iff.rfl
/-- `idealOfVal ν hν : Γ → (Ideal R)ᵒᵈ` is monotone (`γ₁ ≤ γ₂ → I(γ₂) ⊆ I(γ₁)`). -/
theorem idealOfVal_monotone (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    Monotone (idealOfVal ν hν) := fun _ _ h _ hr ↦ h.trans hr
/-- Finite generator span bound: if `x ∈ Ideal.span s` (`s : Finset R`), `∑ a ∈ s, ν a ≤ ν x`. -/
theorem finset_sum_le_of_mem_ideal_span (ν : SemiringValuation R Γ) (hν : ν.IsPositive)
    (s : Finset R) {x : R} (hx : x ∈ Ideal.span (s : Set R)) : (∑ a ∈ s, ν a) ≤ ν x := by
  have hle : Ideal.span (s : Set R) ≤ OrderDual.ofDual (idealOfVal ν hν (∑ a ∈ s, ν a)) :=
    Ideal.span_le.mpr fun _ ha ↦ finset_sum_le ν ha
  exact hle hx
/-- If `Ideal.span s = Ideal.span t` (`s t : Finset R`), then `∑ a ∈ s, ν a = ∑ b ∈ t, ν b`. -/
theorem finset_sum_eq_of_ideal_span_eq (ν : SemiringValuation R Γ) (hν : ν.IsPositive)
    {s t : Finset R} (hst : Ideal.span (s : Set R) = Ideal.span (t : Set R)) :
    (∑ a ∈ s, ν a) = ∑ b ∈ t, ν b :=
  le_antisymm ((le_finset_sum_iff t ν).mpr fun _ hb ↦
      finset_sum_le_of_mem_ideal_span ν hν s (hst.symm ▸ Ideal.subset_span hb))
    ((le_finset_sum_iff s ν).mpr fun _ ha ↦
      finset_sum_le_of_mem_ideal_span ν hν t (hst ▸ Ideal.subset_span ha))
end IdealOfVal
section CompleteTier
variable {R : Type u} [CommRing R] {Γ : Type v} [Semiring Γ] [CompleteLattice Γ]
  [IsCompleteBakerSemiring Γ]
/-- Infinitary ideal valuation `N(J) = ⨅ x ∈ OrderDual.ofDual J, ν x` for `J : (Ideal R)ᵒᵈ`. -/
noncomputable def valOfIdeal (ν : SemiringValuation R Γ) (J : (Ideal R)ᵒᵈ) : Γ :=
  ⨅ x ∈ (OrderDual.ofDual J : Ideal R), ν x
/-- Definitional expansion of `valOfIdeal ν J`. -/
theorem valOfIdeal_def (ν : SemiringValuation R Γ) (J : (Ideal R)ᵒᵈ) :
    valOfIdeal ν J = ⨅ x ∈ (OrderDual.ofDual J : Ideal R), ν x := rfl
/-- `valOfIdeal ν : (Ideal R)ᵒᵈ → Γ` is monotone. -/
theorem valOfIdeal_monotone (ν : SemiringValuation R Γ) : Monotone (valOfIdeal ν) :=
  fun _ _ hIJ ↦ biInf_mono hIJ
/-- Monotone Galois connection `idealOfVal ν hν ⊣ valOfIdeal ν` between `Γ` and `(Ideal R)ᵒᵈ`. -/
theorem galoisConnection_idealOfVal_valOfIdeal (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    GaloisConnection (idealOfVal ν hν) (valOfIdeal ν) := fun _ _ ↦ by
  rw [valOfIdeal_def, le_iInf₂_iff]; rfl
/-- Explicit equivalence `γ ≤ valOfIdeal ν J ↔ idealOfVal ν hν γ ≤ J`. -/
theorem le_valOfIdeal_iff (ν : SemiringValuation R Γ) (hν : ν.IsPositive) {γ : Γ}
    {J : (Ideal R)ᵒᵈ} : γ ≤ valOfIdeal ν J ↔ idealOfVal ν hν γ ≤ J :=
  (galoisConnection_idealOfVal_valOfIdeal ν hν γ J).symm
/-- Idempotent closure operator `γ ↦ N(I(γ))` on `Γ` induced by `idealOfVal ν hν ⊣ valOfIdeal ν`. -/
noncomputable def valClosureOperator (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    ClosureOperator Γ := (galoisConnection_idealOfVal_valOfIdeal ν hν).closureOperator
/-- Evaluating `valClosureOperator ν hν` at `γ` yields `valOfIdeal ν (idealOfVal ν hν γ)`. -/
@[simp, grind =] theorem valClosureOperator_apply (ν : SemiringValuation R Γ) (hν : ν.IsPositive)
    (γ : Γ) : valClosureOperator ν hν γ = valOfIdeal ν (idealOfVal ν hν γ) := rfl
/-- Extensivity `γ ≤ valOfIdeal ν (idealOfVal ν hν γ)` of the valuation closure operator on `Γ`. -/
theorem le_valClosureOperator (ν : SemiringValuation R Γ) (hν : ν.IsPositive) (γ : Γ) :
    γ ≤ valOfIdeal ν (idealOfVal ν hν γ) := (valClosureOperator ν hν).le_closure γ
/-- Deflationary kernel inequality `idealOfVal ν hν (valOfIdeal ν J) ≤ J` in `(Ideal R)ᵒᵈ`. -/
theorem idealOfVal_valOfIdeal_le (ν : SemiringValuation R Γ) (hν : ν.IsPositive) (J : (Ideal R)ᵒᵈ) :
    idealOfVal ν hν (valOfIdeal ν J) ≤ J := (galoisConnection_idealOfVal_valOfIdeal ν hν).l_u_le J
/-- Idempotence of the kernel operator `J ↦ idealOfVal ν hν (valOfIdeal ν J)` on `(Ideal R)ᵒᵈ`. -/
theorem idealOfVal_valOfIdeal_idem (ν : SemiringValuation R Γ) (hν : ν.IsPositive)
    (J : (Ideal R)ᵒᵈ) :
    idealOfVal ν hν (valOfIdeal ν (idealOfVal ν hν (valOfIdeal ν J))) =
      idealOfVal ν hν (valOfIdeal ν J) :=
  (galoisConnection_idealOfVal_valOfIdeal ν hν).l_u_l_eq_l (valOfIdeal ν J)
/-- Closure operator `J ↦ ofDual (idealOfVal ν hν (valOfIdeal ν (toDual J)))` on `Ideal R`. -/
noncomputable def idealClosureOperator (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    ClosureOperator (Ideal R) :=
  ClosureOperator.mk'
    (fun J ↦ OrderDual.ofDual (idealOfVal ν hν (valOfIdeal ν (OrderDual.toDual J))))
    (fun _ _ h ↦ idealOfVal_monotone ν hν (valOfIdeal_monotone ν h))
    (fun J ↦ idealOfVal_valOfIdeal_le ν hν (OrderDual.toDual J))
    (fun J ↦ (congrArg OrderDual.ofDual (idealOfVal_valOfIdeal_idem ν hν (OrderDual.toDual J))).le)
/-- Evaluating `idealClosureOperator ν hν` at `J : Ideal R`. -/
@[simp, grind =] theorem idealClosureOperator_apply (ν : SemiringValuation R Γ) (hν : ν.IsPositive)
    (J : Ideal R) : idealClosureOperator ν hν J =
      OrderDual.ofDual (idealOfVal ν hν (valOfIdeal ν (OrderDual.toDual J))) := rfl
/-- Complete Baker semiring homomorphism `(Ideal R)ᵒᵈ → Γ` induced by a positive valuation `ν`. -/
noncomputable def valOfIdealHom (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    CompleteBakerSemiringHom (Ideal R)ᵒᵈ Γ where
  toFun := valOfIdeal ν
  map_zero' := le_antisymm (IsBakerSemiring.le_zero _) (le_iInf₂ fun x hx ↦ by
    rw [(Submodule.mem_bot R).mp hx, ν.map_zero])
  map_one' := by
    have h1 : (1 : R) ∈ (OrderDual.ofDual (1 : (Ideal R)ᵒᵈ) : Ideal R) := by
      change (1 : R) ∈ (1 : Ideal R); rw [Ideal.one_eq_top]; exact Submodule.mem_top
    exact le_antisymm ((iInf₂_le (1 : R) h1).trans_eq ν.map_one) (le_iInf₂ fun x _ ↦ hν x)
  map_add' I J := by
    rw [IsBakerSemiring.add_eq_inf I J, IsBakerSemiring.add_eq_inf (valOfIdeal ν I)]
    exact (galoisConnection_idealOfVal_valOfIdeal ν hν).u_inf
  map_mul' I J := by
    have hdistrib : valOfIdeal ν I * valOfIdeal ν J =
        ⨅ a ∈ (OrderDual.ofDual I : Ideal R), ⨅ b ∈ (OrderDual.ofDual J : Ideal R), ν (a * b) := by
      rw [valOfIdeal_def, valOfIdeal_def, IsCompleteBakerSemiring.iInf_mul]
      refine iInf_congr fun a ↦ ?_; rw [IsCompleteBakerSemiring.iInf_mul]
      refine iInf_congr fun _ ↦ ?_; rw [IsCompleteBakerSemiring.mul_iInf]
      refine iInf_congr fun b ↦ ?_; rw [IsCompleteBakerSemiring.mul_iInf]
      exact iInf_congr fun _ ↦ (ν.map_mul a b).symm
    refine le_antisymm (hdistrib ▸ le_iInf₂ fun a ha ↦ le_iInf₂ fun b hb ↦
      iInf₂_le (a * b) (Submodule.mul_mem_mul ha hb)) ?_
    rw [le_valOfIdeal_iff ν hν]
    change OrderDual.ofDual I * OrderDual.ofDual J ≤
      OrderDual.ofDual (idealOfVal ν hν (valOfIdeal ν I * valOfIdeal ν J))
    exact Ideal.mul_le.mpr fun a ha b hb ↦ by
      rw [mem_ofDual_idealOfVal_iff, hdistrib]; exact iInf₂_le_of_le a ha (iInf₂_le b hb)
  map_sInf' s := by rw [sInf_eq_iInf]; exact (galoisConnection_idealOfVal_valOfIdeal ν hν).u_iInf₂
/-- `valOfIdealHom ν hν` evaluates on `J` to `valOfIdeal ν J`. -/
@[simp, grind =] theorem valOfIdealHom_apply (ν : SemiringValuation R Γ) (hν : ν.IsPositive)
    (J : (Ideal R)ᵒᵈ) : valOfIdealHom ν hν J = valOfIdeal ν J := rfl
/-- Generator formula for `valOfIdeal`: `valOfIdeal ν (toDual (Ideal.span s)) = ⨅ a ∈ s, ν a`. -/
theorem valOfIdeal_span (ν : SemiringValuation R Γ) (hν : ν.IsPositive) (s : Set R) :
    valOfIdeal ν (OrderDual.toDual (Ideal.span s)) = ⨅ a ∈ s, ν a := by
  refine le_antisymm (le_iInf₂ fun a ha ↦ iInf₂_le a (Ideal.subset_span ha)) ?_
  rw [le_valOfIdeal_iff ν hν]; exact Ideal.span_le.mpr fun a ha ↦ iInf₂_le a ha
/-- `valOfIdeal ν` factors `ν` along `principalIdealVal R`. -/
@[grind =] theorem valOfIdeal_principalIdealVal (ν : SemiringValuation R Γ) (hν : ν.IsPositive)
    (r : R) : valOfIdeal ν (principalIdealVal R r) = ν r := by
  change valOfIdeal ν (OrderDual.toDual (Ideal.span {r})) = ν r
  simpa using valOfIdeal_span ν hν {r}
/-- Pushing `principalIdealVal R` forward along `valOfIdealHom ν hν` recovers `ν`. -/
@[simp, grind =] theorem comp_valOfIdealHom (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    (principalIdealVal R).comp (valOfIdealHom ν hν).toRingHom = ν :=
  SemiringValuation.ext (valOfIdeal_principalIdealVal ν hν)
private theorem eq_iInf_principalIdealVal {S : Type u} [CommRing S] (J : (Ideal S)ᵒᵈ) :
    J = ⨅ x : ↥(OrderDual.ofDual J : Ideal S), principalIdealVal S x.1 := by
  apply OrderDual.ofDual.injective; rw [ofDual_iInf]
  exact le_antisymm (fun x hx ↦ Submodule.mem_iSup_of_mem
      (⟨x, hx⟩ : ↥(OrderDual.ofDual J : Ideal S)) (Ideal.subset_span rfl))
    (iSup_le fun x ↦ (Ideal.span_singleton_le_iff_mem _).mpr x.2)
/-- Universal property of `((Ideal R)ᵒᵈ, principalIdealVal R)` among complete Baker semirings. -/
theorem existsUnique_completeHom_principalIdealVal (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    ∃! φ : CompleteBakerSemiringHom (Ideal R)ᵒᵈ Γ, (principalIdealVal R).comp φ.toRingHom = ν := by
  refine ⟨valOfIdealHom ν hν, comp_valOfIdealHom ν hν, fun φ hφ ↦ ?_⟩
  ext J; conv_lhs => rw [eq_iInf_principalIdealVal J]
  rw [φ.map_iInf, valOfIdealHom_apply, valOfIdeal_def, iInf_subtype]
  exact iInf_congr fun x ↦ iInf_congr fun _ ↦ DFunLike.congr_fun hφ x
variable (R Γ) in
/-- Bijection between `CompleteBakerSemiringHom (Ideal R)ᵒᵈ Γ` and positive valuations on `R`. -/
noncomputable def completeHomEquivPosValuation :
    CompleteBakerSemiringHom (Ideal R)ᵒᵈ Γ ≃ {ν : SemiringValuation R Γ // ν.IsPositive} where
  toFun φ := ⟨(principalIdealVal R).comp φ.toRingHom,
    (isPositive_principalIdealVal R).comp φ.toRingHom⟩
  invFun ν := valOfIdealHom ν.1 ν.2
  left_inv φ := (existsUnique_completeHom_principalIdealVal _
    ((isPositive_principalIdealVal R).comp φ.toRingHom)).unique (comp_valOfIdealHom _ _) rfl
  right_inv ν := Subtype.ext (comp_valOfIdealHom ν.1 ν.2)
end CompleteTier
section CardCompleteTier
variable {R : Type u} [CommRing R] {Γ : Type v} [Semiring Γ] [PartialOrder Γ]
  [IsCardCompleteBakerSemiring (Cardinal.mk R) Γ]
/-- `#R`-bounded infinitary ideal valuation `N(J)` into an `#R`-complete Baker semiring `Γ`. -/
noncomputable def cardValOfIdeal (ν : SemiringValuation R Γ) (J : (Ideal R)ᵒᵈ) : Γ :=
  csum (Cardinal.mk_subtype_le (· ∈ (OrderDual.ofDual J : Ideal R))) fun x ↦ ν x.1
/-- Monotone Galois connection `idealOfVal ν hν ⊣ cardValOfIdeal ν` for `#R`-complete `Γ`. -/
theorem galoisConnection_idealOfVal_cardValOfIdeal (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    GaloisConnection (idealOfVal ν hν) (cardValOfIdeal ν) := fun _ _ ↦ by
  rw [cardValOfIdeal, le_csum_iff]; exact ⟨fun h x ↦ h x.2, fun h x hx ↦ h ⟨x, hx⟩⟩
/-- `#R`-complete Baker semiring homomorphism `(Ideal R)ᵒᵈ → Γ` induced by positive `ν`. -/
noncomputable def cardValOfIdealHom (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    CardCompleteBakerSemiringHom (Cardinal.mk R) (Ideal R)ᵒᵈ Γ where
  toFun := cardValOfIdeal ν
  map_zero' := by
    rw [cardValOfIdeal]; refine le_antisymm (IsBakerSemiring.le_zero _) ((le_csum_iff _ _).mpr ?_)
    exact fun x ↦ by rw [(Submodule.mem_bot R).mp x.2, ν.map_zero]
  map_one' := by
    rw [cardValOfIdeal]
    have h1 : (1 : R) ∈ (OrderDual.ofDual (1 : (Ideal R)ᵒᵈ) : Ideal R) := by
      change (1 : R) ∈ (1 : Ideal R); rw [Ideal.one_eq_top]; exact Submodule.mem_top
    exact le_antisymm
      ((csum_le _ _ (⟨1, h1⟩ : ↥(OrderDual.ofDual (1 : (Ideal R)ᵒᵈ) : Ideal R))).trans_eq ν.map_one)
      ((le_csum_iff _ _).mpr fun x ↦ hν x.1)
  map_add' I J := by
    have gc := galoisConnection_idealOfVal_cardValOfIdeal ν hν
    refine le_antisymm (IsBakerSemiring.le_add (gc.monotone_u (IsBakerSemiring.add_le_left I J))
      (gc.monotone_u (IsBakerSemiring.add_le_right I J))) ?_
    rw [← gc]; change OrderDual.ofDual I ⊔ OrderDual.ofDual J ≤
      OrderDual.ofDual (idealOfVal ν hν (cardValOfIdeal ν I + cardValOfIdeal ν J))
    exact sup_le (gc.le_iff_le.mpr (IsBakerSemiring.add_le_left _ _))
      (gc.le_iff_le.mpr (IsBakerSemiring.add_le_right _ _))
  map_mul' I J := by
    let hI := Cardinal.mk_subtype_le (· ∈ (OrderDual.ofDual I : Ideal R))
    let hJ := Cardinal.mk_subtype_le (· ∈ (OrderDual.ofDual J : Ideal R))
    have hdistrib : cardValOfIdeal ν I * cardValOfIdeal ν J =
        csum hI (fun a ↦ csum hJ (fun b ↦ ν (a.1 * b.1))) := by
      rw [cardValOfIdeal, cardValOfIdeal, csum_mul]; refine congrArg (csum hI) (funext fun a ↦ ?_)
      rw [mul_csum]; exact congrArg (csum hJ) (funext fun b ↦ (ν.map_mul a.1 b.1).symm)
    refine le_antisymm ?_ ?_
    · rw [hdistrib, le_csum_iff]; intro a; rw [le_csum_iff]; intro b; rw [cardValOfIdeal]
      exact csum_le _ _ (⟨a.1 * b.1, Submodule.mul_mem_mul a.2 b.2⟩ :
        ↥(OrderDual.ofDual (I * J) : Ideal R))
    · rw [← galoisConnection_idealOfVal_cardValOfIdeal ν hν]
      change OrderDual.ofDual I * OrderDual.ofDual J ≤
        OrderDual.ofDual (idealOfVal ν hν (cardValOfIdeal ν I * cardValOfIdeal ν J))
      exact Ideal.mul_le.mpr fun a ha b hb ↦ by
        rw [mem_ofDual_idealOfVal_iff, hdistrib]
        exact (csum_le hI _ ⟨a, ha⟩).trans (csum_le hJ _ ⟨b, hb⟩)
  map_csum' {ι} hι f := by
    have gc := galoisConnection_idealOfVal_cardValOfIdeal ν hν
    refine le_antisymm ((le_csum_iff hι _).mpr fun i ↦ gc.monotone_u (csum_le hι f i)) ?_
    rw [← gc, le_csum_iff]; exact fun i ↦ gc.le_iff_le.mpr (csum_le hι _ i)
/-- `cardValOfIdealHom ν hν` evaluates on `J` to `cardValOfIdeal ν J`. -/
@[simp, grind =] theorem cardValOfIdealHom_apply (ν : SemiringValuation R Γ) (hν : ν.IsPositive)
    (J : (Ideal R)ᵒᵈ) : cardValOfIdealHom ν hν J = cardValOfIdeal ν J := rfl
/-- `cardValOfIdeal ν` evaluates on `principalIdealVal R r` to `ν r`. -/
@[grind =] theorem cardValOfIdeal_principalIdealVal (ν : SemiringValuation R Γ) (hν : ν.IsPositive)
    (r : R) : cardValOfIdeal ν (principalIdealVal R r) = ν r := by
  rw [cardValOfIdeal]; refine le_antisymm (csum_le _ _ (⟨r, Ideal.subset_span rfl⟩ :
      ↥(OrderDual.ofDual (principalIdealVal R r) : Ideal R))) ((le_csum_iff _ _).mpr fun x ↦ ?_)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp x.2; rw [← hc]; exact hν.le_mul_left c r
/-- Pushing `principalIdealVal R` forward along `cardValOfIdealHom ν hν` recovers `ν`. -/
@[simp, grind =] theorem comp_cardValOfIdealHom (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    (principalIdealVal R).comp (cardValOfIdealHom ν hν).toRingHom = ν :=
  SemiringValuation.ext (cardValOfIdeal_principalIdealVal ν hν)
/-- Initiality of `((Ideal R)ᵒᵈ, principalIdealVal R)` among `#R`-complete positive valuations. -/
theorem existsUnique_cardCompleteHom_principalIdealVal (ν : SemiringValuation R Γ)
    (hν : ν.IsPositive) : ∃! φ : CardCompleteBakerSemiringHom (Cardinal.mk R) (Ideal R)ᵒᵈ Γ,
      (principalIdealVal R).comp φ.toRingHom = ν := by
  refine ⟨cardValOfIdealHom ν hν, comp_cardValOfIdealHom ν hν, fun φ hφ ↦ ?_⟩
  ext J; let hJ := Cardinal.mk_subtype_le (· ∈ (OrderDual.ofDual J : Ideal R))
  have hJeq : J = csum hJ (fun x : ↥(OrderDual.ofDual J : Ideal R) ↦ principalIdealVal R x.1) :=
    (csum_eq_iInf hJ _).trans (eq_iInf_principalIdealVal J).symm |>.symm
  conv_lhs => rw [hJeq]
  rw [φ.map_csum hJ, cardValOfIdealHom_apply, cardValOfIdeal]
  exact congrArg (csum hJ) (funext fun x ↦ DFunLike.congr_fun hφ x.1)
end CardCompleteTier
section NoetherianTier
private theorem toDual_ideal_span_finset {R : Type u} [CommRing R] (s : Finset R) :
    OrderDual.toDual (Ideal.span (s : Set R)) = ∑ a ∈ s, principalIdealVal R a := by
  classical induction s using Finset.induction_on with
  | empty => apply OrderDual.ofDual.injective; simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, ← ih]; apply OrderDual.ofDual.injective
    change Ideal.span (↑(insert a t) : Set R) = Ideal.span {a} ⊔ Ideal.span (t : Set R)
    rw [Finset.coe_insert, ← Set.singleton_union, Ideal.span_union]
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
private theorem exists_toDual_span_eq (I : (Ideal R)ᵒᵈ) :
    ∃ s : Finset R, I = OrderDual.toDual (Ideal.span (s : Set R)) :=
  let ⟨s, hs⟩ := IsNoetherian.noetherian (OrderDual.ofDual I)
  ⟨s, OrderDual.ofDual.injective hs.symm⟩
variable (R) in
/-- Canonical isomorphism `(Ideal R)ᵒᵈ ≃+* UniversalPosValSemiring R` for Noetherian `R`. -/
noncomputable def idealDualEquivUniversalPosVal : (Ideal R)ᵒᵈ ≃+* UniversalPosValSemiring R :=
  (RingEquiv.ofBijective (UniversalPosValSemiring.lift (principalIdealVal R)
      (isPositive_principalIdealVal R)) <| by
    let inv : (Ideal R)ᵒᵈ → UniversalPosValSemiring R := fun J ↦
      ∑ a ∈ (IsNoetherian.noetherian (OrderDual.ofDual J)).choose, univPosVal R a
    have hspan : ∀ s : Finset R,
        inv (OrderDual.toDual (Ideal.span (s : Set R))) = ∑ a ∈ s, univPosVal R a := fun s ↦
      finset_sum_eq_of_ideal_span_eq (univPosVal R) (isPositive_univPosVal R)
        (IsNoetherian.noetherian (Ideal.span (s : Set R))).choose_spec
    have hlinv : ∀ x, inv (UniversalPosValSemiring.lift (principalIdealVal R)
        (isPositive_principalIdealVal R) x) = x := fun x ↦ by
      obtain ⟨s, rfl⟩ := exists_finset_sum_univPosVal x
      rw [map_sum]; simp only [UniversalPosValSemiring.lift_univPosVal, ← toDual_ideal_span_finset]
      exact hspan s
    refine ⟨fun x y hxy ↦ (hlinv x).symm.trans ((congrArg inv hxy).trans (hlinv y)), fun J ↦ ?_⟩
    obtain ⟨s, rfl⟩ := exists_toDual_span_eq J
    exact ⟨∑ a ∈ s, univPosVal R a, by rw [toDual_ideal_span_finset, map_sum]; simp⟩).symm
/-- `idealDualEquivUniversalPosVal R` sends `principalIdealVal R r` to `univPosVal R r`. -/
@[simp, grind =] theorem idealDualEquivUniversalPosVal_principalIdealVal (r : R) :
    idealDualEquivUniversalPosVal R (principalIdealVal R r) = univPosVal R r :=
  (idealDualEquivUniversalPosVal R).symm.symm_apply_apply (univPosVal R r)
/-- Inverse of `idealDualEquivUniversalPosVal R` on `univPosVal R r`. -/
@[simp, grind =] theorem idealDualEquivUniversalPosVal_symm_univPosVal (r : R) :
    (idealDualEquivUniversalPosVal R).symm (univPosVal R r) = principalIdealVal R r := rfl
section Codomain
variable {Γ : Type v} [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
/-- Semiring homomorphism `(Ideal R)ᵒᵈ →+* Γ` induced by a positive valuation on Noetherian `R`. -/
noncomputable def noethValOfIdealHom (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    (Ideal R)ᵒᵈ →+* Γ :=
  (UniversalPosValSemiring.lift ν hν).comp (idealDualEquivUniversalPosVal R).toRingHom
/-- Evaluating `noethValOfIdealHom ν hν` on `principalIdealVal R r` recovers `ν r`. -/
@[simp, grind =] theorem noethValOfIdealHom_principalIdealVal (ν : SemiringValuation R Γ)
    (hν : ν.IsPositive) (r : R) : noethValOfIdealHom ν hν (principalIdealVal R r) = ν r := by
  simp [noethValOfIdealHom]
/-- Evaluating `noethValOfIdealHom ν hν` on `toDual (Ideal.span s)` gives `∑ a ∈ s, ν a`. -/
theorem noethValOfIdealHom_span (ν : SemiringValuation R Γ) (hν : ν.IsPositive) (s : Finset R) :
    noethValOfIdealHom ν hν (OrderDual.toDual (Ideal.span (s : Set R))) = ∑ a ∈ s, ν a := by
  rw [toDual_ideal_span_finset, map_sum]; simp
/-- Pushing `principalIdealVal R` forward along `noethValOfIdealHom ν hν` recovers `ν`. -/
@[simp, grind =] theorem comp_noethValOfIdealHom (ν : SemiringValuation R Γ) (hν : ν.IsPositive) :
    (principalIdealVal R).comp (noethValOfIdealHom ν hν) = ν :=
  SemiringValuation.ext (noethValOfIdealHom_principalIdealVal ν hν)
/-- Initiality of `((Ideal R)ᵒᵈ, principalIdealVal R)` among all positive valuations on Noetherian
`R`. -/
theorem existsUnique_ringHom_principalIdealVal_of_noetherian (ν : SemiringValuation R Γ)
    (hν : ν.IsPositive) : ∃! φ : (Ideal R)ᵒᵈ →+* Γ, (principalIdealVal R).comp φ = ν := by
  refine ⟨noethValOfIdealHom ν hν, comp_noethValOfIdealHom ν hν, fun φ hφ ↦ ?_⟩
  ext J; obtain ⟨s, rfl⟩ := exists_toDual_span_eq J
  rw [noethValOfIdealHom_span ν hν, toDual_ideal_span_finset, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ DFunLike.congr_fun hφ a
end Codomain
end NoetherianTier

/-! ### 5. Positive `p`-adic valuation on `ℤ` and induced closure/kernel operators -/

/-- Complete lattice structure on `MinTropical (WithTop ℕ)` induced from `WithTop ℕ`. -/
noncomputable scoped instance instCompleteLatticeMinTropicalWithTopNat :
    CompleteLattice (MinTropical (WithTop ℕ)) where
  __ := (inferInstance : LinearOrder (MinTropical (WithTop ℕ))).toLattice
  __ := (inferInstance : OrderTop (MinTropical (WithTop ℕ)))
  bot := 1; bot_le x := by change (0 : WithTop ℕ) ≤ MinTropical.untrop x; exact bot_le
  sSup s := MinTropical.trop (sSup (MinTropical.untrop '' s))
  sInf s := MinTropical.trop (sInf (MinTropical.untrop '' s))
  isLUB_sSup s := .of_image MinTropical.untrop_le_iff (isLUB_sSup (MinTropical.untrop '' s))
  isGLB_sInf s := .of_image MinTropical.untrop_le_iff (isGLB_sInf (MinTropical.untrop '' s))
private theorem withTopNat_sInf_mem {t : Set (WithTop ℕ)} (ht : t.Nonempty) : sInf t ∈ t := by
  by_cases hnat : ∃ n : ℕ, (n : WithTop ℕ) ∈ t
  · let S : Set ℕ := {n : ℕ | (n : WithTop ℕ) ∈ t}
    have hS : S.Nonempty := hnat; let m : ℕ := sInf S
    have hmem : (m : WithTop ℕ) ∈ t := Nat.sInf_mem hS
    have hglb : IsGLB t (m : WithTop ℕ) :=
      ⟨fun v hv ↦ by
        cases v with
        | top => exact le_top
        | coe n => exact WithTop.coe_le_coe.mpr (Nat.sInf_le (s := S) hv), fun _ hb ↦ hb hmem⟩
    rwa [(isGLB_sInf t).unique hglb]
  · push Not at hnat; obtain ⟨v, hv⟩ := ht
    have htop : ⊤ ∈ t := by cases v with | top => exact hv | coe n => exact False.elim (hnat n hv)
    have hglb : IsGLB t (⊤ : WithTop ℕ) :=
      ⟨fun w hw ↦ by cases w with | top => exact le_rfl | coe n => exact False.elim (hnat n hw),
       fun _ hb ↦ hb htop⟩
    rwa [(isGLB_sInf t).unique hglb]
private theorem mul_sInf_minTropicalWithTopNat (a : MinTropical (WithTop ℕ))
    (s : Set (MinTropical (WithTop ℕ))) : a * sInf s = ⨅ b ∈ s, a * b := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h1 : sInf (∅ : Set (MinTropical (WithTop ℕ))) = 0 := by rw [sInf_empty]; rfl
    rw [h1, mul_zero, iInf_emptyset]; rfl
  · obtain ⟨b, hb, hbeq⟩ := (Set.mem_image _ _ _).mp
      (withTopNat_sInf_mem (hs.image MinTropical.untrop))
    have hmem : sInf s ∈ s := by
      have : sInf s = b := by
        change MinTropical.trop (sInf (MinTropical.untrop '' s)) = b
        rw [← hbeq, MinTropical.trop_untrop]
      rwa [this]
    exact le_antisymm
      (le_iInf₂ fun _ hb' ↦ IsBakerSemiring.mul_le_mul_left' (sInf_le hb') a)
      (iInf₂_le (sInf s) hmem)
/-- `MinTropical (WithTop ℕ)` is a complete Baker semiring. -/
scoped instance instIsCompleteBakerSemiringMinTropicalWithTopNat :
    IsCompleteBakerSemiring (MinTropical (WithTop ℕ)) where
  mul_sInf := mul_sInf_minTropicalWithTopNat
  sInf_mul s a := by
    rw [mul_comm, mul_sInf_minTropicalWithTopNat]
    exact iInf_congr fun b ↦ iInf_congr fun _ ↦ mul_comm a b
private theorem padicValInt_mul_eq (p : ℕ) [Fact p.Prime] {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValInt p (a * b) = padicValInt p a + padicValInt p b := by
  have hq := padicValRat.mul (p := p) (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr hb)
  rw [← Int.cast_mul, padicValRat.of_int, padicValRat.of_int, padicValRat.of_int] at hq
  exact_mod_cast hq
/-- The positive `p`-adic generalized semiring valuation `ℤ → MinTropical (WithTop ℕ)`. -/
noncomputable def intPadicPosValuation (p : ℕ) [Fact p.Prime] :
    SemiringValuation ℤ (MinTropical (WithTop ℕ)) where
  toFun z := if z = 0 then 0 else MinTropical.trop (padicValInt p z : WithTop ℕ)
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by
    rcases eq_or_ne a 0 with rfl | ha; · simp
    rcases eq_or_ne b 0 with rfl | hb; · simp
    simp only [mul_ne_zero ha hb, ↓reduceIte, ha, hb, padicValInt_mul_eq p ha hb, Nat.cast_add]
    exact MinTropical.untrop_injective (by simp)
  map_add_ge' a b := by
    rcases eq_or_ne (a + b) 0 with hab | hab; · simp [hab]
    rcases eq_or_ne a 0 with rfl | ha; · simp
    rcases eq_or_ne b 0 with rfl | hb; · simp
    have habq : (a : ℚ) + (b : ℚ) ≠ 0 := by exact_mod_cast hab
    have hmin : min (padicValInt p a) (padicValInt p b) ≤ padicValInt p (a + b) := by
      have hq := padicValRat.min_le_padicValRat_add (p := p) habq
      rw [← Int.cast_add, padicValRat.of_int, padicValRat.of_int, padicValRat.of_int] at hq
      exact_mod_cast hq
    simp only [ha, ↓reduceIte, hb, hab, ← MinTropical.untrop_le_iff,
      MinTropical.untrop_add, MinTropical.untrop_trop]
    rcases le_total (padicValInt p a) (padicValInt p b) with hle | hle
    · rw [min_eq_left (Nat.cast_le.mpr hle)]
      exact Nat.cast_le.mpr ((min_eq_left hle).symm.trans_le hmin)
    · rw [min_eq_right (Nat.cast_le.mpr hle)]
      exact Nat.cast_le.mpr ((min_eq_right hle).symm.trans_le hmin)
  map_neg_one' := by
    have hn1 : padicValInt p (-1) = 0 := by simp [padicValInt]
    simp [hn1]
/-- `intPadicPosValuation p` sends nonzero `z : ℤ` to `MinTropical.trop (padicValInt p z)`. -/
@[simp, grind =] theorem intPadicPosValuation_of_ne_zero (p : ℕ) [Fact p.Prime] {z : ℤ}
    (hz : z ≠ 0) :
    intPadicPosValuation p z = MinTropical.trop (padicValInt p z : WithTop ℕ) := by
  simp [intPadicPosValuation, hz]
/-- `intPadicPosValuation p` is a positive valuation on `ℤ`. -/
theorem isPositive_intPadicPosValuation (p : ℕ) [Fact p.Prime] :
    (intPadicPosValuation p).IsPositive := fun z ↦ by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [(intPadicPosValuation p).map_zero]; exact IsBakerSemiring.le_zero 1
  · rw [intPadicPosValuation_of_ne_zero p hz, ← MinTropical.untrop_le_iff,
      MinTropical.untrop_one, MinTropical.untrop_trop]; exact bot_le
/-- `valOfIdeal` for `intPadicPosValuation p` evaluates on `(x)` to `intPadicPosValuation p x`. -/
theorem valOfIdeal_intPadicPosValuation_principal (p : ℕ) [Fact p.Prime] (x : ℤ) :
    valOfIdeal (intPadicPosValuation p) (principalIdealVal ℤ x) = intPadicPosValuation p x :=
  valOfIdeal_principalIdealVal (intPadicPosValuation p) (isPositive_intPadicPosValuation p) x
/-- Level-set ideal of `MinTropical.trop (k : WithTop ℕ)` under `intPadicPosValuation p`. -/
theorem ofDual_idealOfVal_intPadicPosValuation_coe (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    OrderDual.ofDual (idealOfVal (intPadicPosValuation p) (isPositive_intPadicPosValuation p)
      (MinTropical.trop (k : WithTop ℕ))) = Ideal.span {((p : ℤ) ^ k)} := by
  ext z; rw [mem_ofDual_idealOfVal_iff, Ideal.mem_span_singleton]
  rcases eq_or_ne z 0 with rfl | hz; · simp
  rw [intPadicPosValuation_of_ne_zero p hz, ← MinTropical.untrop_le_iff,
    MinTropical.untrop_trop, MinTropical.untrop_trop, Nat.cast_le]
  have hdvd : (p : ℤ) ^ k ∣ z ↔ p ^ k ∣ z.natAbs := by rw [← Int.ofNat_dvd_left, Nat.cast_pow]
  rw [hdvd, Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one (Int.natAbs_ne_zero.mpr hz)]; rfl
/-- Kernel operator formula `I(N((x))) = ((p : ℤ) ^ padicValInt p x)` for nonzero `x : ℤ`. -/
theorem ofDual_idealOfVal_valOfIdeal_intPadic_principal (p : ℕ) [Fact p.Prime] {x : ℤ}
    (hx : x ≠ 0) :
    OrderDual.ofDual (idealOfVal (intPadicPosValuation p) (isPositive_intPadicPosValuation p)
      (valOfIdeal (intPadicPosValuation p) (principalIdealVal ℤ x))) =
      Ideal.span {((p : ℤ) ^ padicValInt p x)} := by
  rw [valOfIdeal_intPadicPosValuation_principal, intPadicPosValuation_of_ne_zero p hx,
    ofDual_idealOfVal_intPadicPosValuation_coe]
/-- Closure operator identity `N(I(a)) = a` for all `a : MinTropical (WithTop ℕ)`. -/
theorem valOfIdeal_idealOfVal_intPadicPosValuation (p : ℕ) [hp : Fact p.Prime]
    (a : MinTropical (WithTop ℕ)) :
    valOfIdeal (intPadicPosValuation p)
      (idealOfVal (intPadicPosValuation p) (isPositive_intPadicPosValuation p) a) = a := by
  cases ha : MinTropical.untrop a with
  | top =>
    have ha0 : a = 0 := MinTropical.untrop_injective (ha.trans MinTropical.untrop_zero.symm)
    subst ha0
    have hbot : idealOfVal (intPadicPosValuation p) (isPositive_intPadicPosValuation p) 0 = 0 :=
      OrderDual.ofDual.injective <| by
        change OrderDual.ofDual (idealOfVal _ _ 0) = ⊥
        ext z; rw [mem_ofDual_idealOfVal_iff, Submodule.mem_bot]
        refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, (intPadicPosValuation p).map_zero]⟩
        by_contra hz; rw [intPadicPosValuation_of_ne_zero p hz, ← MinTropical.untrop_le_iff,
          MinTropical.untrop_zero, MinTropical.untrop_trop] at h
        exact WithTop.coe_ne_top (top_le_iff.mp h)
    rw [hbot]
    exact (valOfIdealHom (intPadicPosValuation p) (isPositive_intPadicPosValuation p)).map_zero
  | coe k =>
    have hak : a = MinTropical.trop (k : WithTop ℕ) :=
      MinTropical.untrop_injective (ha.trans (MinTropical.untrop_trop (k : WithTop ℕ)).symm)
    have hideal : idealOfVal (intPadicPosValuation p) (isPositive_intPadicPosValuation p)
        (MinTropical.trop (k : WithTop ℕ)) = principalIdealVal ℤ ((p : ℤ) ^ k) :=
      OrderDual.ofDual.injective (ofDual_idealOfVal_intPadicPosValuation_coe p k)
    rw [hak, hideal, valOfIdeal_intPadicPosValuation_principal,
      intPadicPosValuation_of_ne_zero p (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero))]
    have hq : padicValRat p ((p : ℚ) ^ k) = k := by
      rw [padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one]
    rw [← Int.cast_natCast p, ← Int.cast_pow, padicValRat.of_int] at hq
    exact congrArg (fun n : ℕ ↦ MinTropical.trop (n : WithTop ℕ)) (by exact_mod_cast hq)
/-- Concrete `3`-adic kernel evaluations on `(2)`, `(6)`, and `(24)`. -/
theorem intPadicPosValuation_three_examples :
    OrderDual.ofDual (idealOfVal (intPadicPosValuation 3) (isPositive_intPadicPosValuation 3)
      (valOfIdeal (intPadicPosValuation 3) (principalIdealVal ℤ 2))) = ⊤ ∧
    OrderDual.ofDual (idealOfVal (intPadicPosValuation 3) (isPositive_intPadicPosValuation 3)
      (valOfIdeal (intPadicPosValuation 3) (principalIdealVal ℤ 6))) = Ideal.span {(3 : ℤ)} ∧
    OrderDual.ofDual (idealOfVal (intPadicPosValuation 3) (isPositive_intPadicPosValuation 3)
      (valOfIdeal (intPadicPosValuation 3) (principalIdealVal ℤ 24))) = Ideal.span {(3 : ℤ)} := by
  have hv2 : padicValInt 3 2 = 0 := padicValInt.eq_zero_of_not_dvd (by decide)
  have hv8 : padicValInt 3 8 = 0 := padicValInt.eq_zero_of_not_dvd (by decide)
  have hv3 : padicValInt 3 3 = 1 := padicValInt.self (by decide)
  have hv6 : padicValInt 3 6 = 1 := by
    simpa [hv3, hv2] using padicValInt_mul_eq 3 (a := 3) (b := 2) (by decide) (by decide)
  have hv24 : padicValInt 3 24 = 1 := by
    simpa [hv3, hv8] using padicValInt_mul_eq 3 (a := 3) (b := 8) (by decide) (by decide)
  exact ⟨by rw [ofDual_idealOfVal_valOfIdeal_intPadic_principal 3 (by decide), hv2, pow_zero,
      Ideal.span_singleton_one],
    by rw [ofDual_idealOfVal_valOfIdeal_intPadic_principal 3 (by decide), hv6, pow_one]; rfl,
    by rw [ofDual_idealOfVal_valOfIdeal_intPadic_principal 3 (by decide), hv24, pow_one]; rfl⟩

/-! ### 6. Noncommutative two-sided ideals of `UpperTriF2` and failure of `I(R) ≃+* Γ_R^+` -/

/-- The zero two-sided ideal `(0)` of `UpperTriF2`. -/
def upperTriIdealZero : TwoSidedIdeal UpperTriF2 := TwoSidedIdeal.span {0}
/-- The two-sided ideal `(i)` of `UpperTriF2` generated by `matI`. -/
def upperTriIdealI : TwoSidedIdeal UpperTriF2 := TwoSidedIdeal.span {matI}
/-- The two-sided ideal `(j)` of `UpperTriF2` generated by `matJ`. -/
def upperTriIdealJ : TwoSidedIdeal UpperTriF2 := TwoSidedIdeal.span {matJ}
/-- The two-sided ideal `(k)` of `UpperTriF2` generated by `matK`. -/
def upperTriIdealK : TwoSidedIdeal UpperTriF2 := TwoSidedIdeal.span {matK}
/-- The improper two-sided ideal `(1)` of `UpperTriF2` generated by `1`. -/
def upperTriIdealOne : TwoSidedIdeal UpperTriF2 := TwoSidedIdeal.span {1}
/-- `upperTriIdealZero` equals the bottom ideal `⊥`. -/
theorem upperTriIdealZero_eq_bot : upperTriIdealZero = ⊥ :=
  le_bot_iff.mp (TwoSidedIdeal.span_le.mpr fun _ hx ↦
    (TwoSidedIdeal.mem_bot UpperTriF2).mpr (Set.mem_singleton_iff.mp hx))
/-- `upperTriIdealOne` equals the top ideal `⊤`. -/
theorem upperTriIdealOne_eq_top : upperTriIdealOne = ⊤ :=
  (TwoSidedIdeal.one_mem_iff _).mp (TwoSidedIdeal.subset_span rfl)
private theorem span_singleton_mem_iff (g : UpperTriF2) (p : UpperTriF2 → Prop) (h0 : p 0)
    (hadd : ∀ a b, p a → p b → p (a + b)) (hneg : ∀ a, p a → p (-a))
    (hmulL : ∀ r a, p a → p (r * a)) (hmulR : ∀ a r, p a → p (a * r)) (hg : p g)
    (hsub : ∀ m, p m → m ∈ TwoSidedIdeal.span {g}) (x : UpperTriF2) :
    x ∈ TwoSidedIdeal.span {g} ↔ p x := by
  let U : TwoSidedIdeal UpperTriF2 := TwoSidedIdeal.mk' {M | p M} h0
    (fun ha hb ↦ hadd _ _ ha hb) (fun ha ↦ hneg _ ha) (fun ha ↦ hmulL _ _ ha)
    (fun ha ↦ hmulR _ _ ha)
  have hU : TwoSidedIdeal.span {g} = U := le_antisymm
    (TwoSidedIdeal.span_le.mpr fun m hm ↦ (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ m).mpr
      (Set.mem_singleton_iff.mp hm ▸ hg))
    fun m hm ↦ hsub m ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ m).mp hm)
  rw [hU]; exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
private theorem mem_upperTriIdealI_entry (x : UpperTriF2) :
    x ∈ upperTriIdealI ↔ x.1 1 1 = 0 :=
  span_singleton_mem_iff matI (fun M ↦ M.1 1 1 = 0) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun m hm0 ↦
      (by revert m hm0; decide : matI * m = m) ▸
        upperTriIdealI.mul_mem_right matI m (TwoSidedIdeal.subset_span rfl)) x
private theorem mem_upperTriIdealJ_entry (x : UpperTriF2) :
    x ∈ upperTriIdealJ ↔ x.1 0 0 = 0 ∧ x.1 1 1 = 0 :=
  span_singleton_mem_iff matJ (fun M ↦ M.1 0 0 = 0 ∧ M.1 1 1 = 0) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (fun m hm0 ↦ by
      rcases (by revert m hm0; decide : m = 0 ∨ m = matJ) with rfl | rfl
      exacts [upperTriIdealJ.zero_mem, TwoSidedIdeal.subset_span rfl]) x
private theorem mem_upperTriIdealK_entry (x : UpperTriF2) :
    x ∈ upperTriIdealK ↔ x.1 0 0 = 0 :=
  span_singleton_mem_iff matK (fun M ↦ M.1 0 0 = 0) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun m hm0 ↦
      (by revert m hm0; decide : m * matK = m) ▸
        upperTriIdealK.mul_mem_left m matK (TwoSidedIdeal.subset_span rfl)) x
/-- Explicit carrier membership for `(0) = {0}` in `UpperTriF2`. -/
theorem mem_upperTriIdealZero_iff (x : UpperTriF2) : x ∈ upperTriIdealZero ↔ x = 0 := by
  rw [upperTriIdealZero_eq_bot, TwoSidedIdeal.mem_bot]
/-- Explicit carrier membership for `(i) = {0, i, j, i + j}` in `UpperTriF2`. -/
theorem mem_upperTriIdealI_iff (x : UpperTriF2) :
    x ∈ upperTriIdealI ↔ x ∈ ({0, matI, matJ, matI + matJ} : Set UpperTriF2) := by
  rw [mem_upperTriIdealI_entry]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide
/-- Explicit carrier membership for `(j) = {0, j}` in `UpperTriF2`. -/
theorem mem_upperTriIdealJ_iff (x : UpperTriF2) :
    x ∈ upperTriIdealJ ↔ x ∈ ({0, matJ} : Set UpperTriF2) := by
  rw [mem_upperTriIdealJ_entry]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide
/-- Explicit carrier membership for `(k) = {0, j, k, j + k}` in `UpperTriF2`. -/
theorem mem_upperTriIdealK_iff (x : UpperTriF2) :
    x ∈ upperTriIdealK ↔ x ∈ ({0, matJ, matK, matJ + matK} : Set UpperTriF2) := by
  rw [mem_upperTriIdealK_entry]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide
/-- Explicit carrier membership for `(1) = UpperTriF2`. -/
theorem mem_upperTriIdealOne (x : UpperTriF2) : x ∈ upperTriIdealOne := by
  rw [upperTriIdealOne_eq_top]; exact TwoSidedIdeal.mem_top UpperTriF2
private theorem span_singleton_eq_of_mem {a b : UpperTriF2}
    (hab : a ∈ TwoSidedIdeal.span {b}) (hba : b ∈ TwoSidedIdeal.span {a}) :
    TwoSidedIdeal.span {a} = TwoSidedIdeal.span {b} :=
  le_antisymm (TwoSidedIdeal.span_le.mpr fun _ hx ↦ Set.mem_singleton_iff.mp hx ▸ hab)
    (TwoSidedIdeal.span_le.mpr fun _ hx ↦ Set.mem_singleton_iff.mp hx ▸ hba)
/-- Principal generator identities `(i) = (i + j)`, `(k) = (j + k)`, and
`(1) = (i + k) = (i + j + k)` in `TwoSidedIdeal UpperTriF2`. -/
theorem upperTriIdeal_generator_identities :
    TwoSidedIdeal.span {matI + matJ} = upperTriIdealI ∧
    TwoSidedIdeal.span {matJ + matK} = upperTriIdealK ∧
    TwoSidedIdeal.span {matI + matK} = upperTriIdealOne ∧
    TwoSidedIdeal.span {matI + matJ + matK} = upperTriIdealOne := by
  let SI := TwoSidedIdeal.span ({matI + matJ} : Set UpperTriF2)
  let SK := TwoSidedIdeal.span ({matJ + matK} : Set UpperTriF2)
  let S1 := TwoSidedIdeal.span ({matI + matJ + matK} : Set UpperTriF2)
  have hiS : matI ∈ SI := (show (matI + matJ) * matI = matI by decide) ▸
    SI.mul_mem_right (matI + matJ) matI (TwoSidedIdeal.subset_span rfl)
  have hkS : matK ∈ SK := (show matK * (matJ + matK) = matK by decide) ▸
    SK.mul_mem_left matK (matJ + matK) (TwoSidedIdeal.subset_span rfl)
  refine ⟨span_singleton_eq_of_mem ((mem_upperTriIdealI_entry _).mpr (by decide)) hiS,
    span_singleton_eq_of_mem ((mem_upperTriIdealK_entry _).mpr (by decide)) hkS,
    by rw [matI_add_matK]; rfl, ?_⟩
  rw [upperTriIdealOne_eq_top, ← TwoSidedIdeal.one_mem_iff]
  exact (show (matI + matJ + matK) * (matI + matJ + matK) = 1 by decide) ▸
    S1.mul_mem_right _ _ (TwoSidedIdeal.subset_span rfl)
/-- Exhaustive five-element classification of all two-sided ideals of `UpperTriF2`. -/
theorem upperTriF2_twoSidedIdeal_classification (J : TwoSidedIdeal UpperTriF2) :
    J = upperTriIdealZero ∨ J = upperTriIdealI ∨ J = upperTriIdealJ ∨
      J = upperTriIdealK ∨ J = upperTriIdealOne := by
  have hi_of_00 : ∀ x ∈ J, x.1 0 0 ≠ 0 → matI ∈ J := fun x hx hx0 ↦ by
    have hprod : matI * x * matI = matI := by clear hx; revert x hx0; decide
    exact hprod ▸ J.mul_mem_right (matI * x) matI (J.mul_mem_left matI x hx)
  have hk_of_11 : ∀ y ∈ J, y.1 1 1 ≠ 0 → matK ∈ J := fun y hy hy1 ↦ by
    have hprod : matK * y * matK = matK := by clear hy; revert y hy1; decide
    exact hprod ▸ J.mul_mem_right (matK * y) matK (J.mul_mem_left matK y hy)
  by_cases h0 : ∃ x ∈ J, x.1 0 0 ≠ 0
  · obtain ⟨x, hxJ, hx0⟩ := h0; have hiJ : matI ∈ J := hi_of_00 x hxJ hx0
    by_cases h1 : ∃ y ∈ J, y.1 1 1 ≠ 0
    · obtain ⟨y, hyJ, hy1⟩ := h1; refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      rw [upperTriIdealOne_eq_top, ← TwoSidedIdeal.one_mem_iff, ← matI_add_matK]
      exact J.add_mem hiJ (hk_of_11 y hyJ hy1)
    · push Not at h1
      exact Or.inr (Or.inl (le_antisymm (fun m hm ↦ (mem_upperTriIdealI_entry m).mpr (h1 m hm))
        (TwoSidedIdeal.span_le.mpr fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ hiJ)))
  · push Not at h0
    by_cases h1 : ∃ y ∈ J, y.1 1 1 ≠ 0
    · obtain ⟨y, hyJ, hy1⟩ := h1; have hkJ : matK ∈ J := hk_of_11 y hyJ hy1
      exact Or.inr (Or.inr (Or.inr (Or.inl (le_antisymm
        (fun m hm ↦ (mem_upperTriIdealK_entry m).mpr (h0 m hm))
        (TwoSidedIdeal.span_le.mpr fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ hkJ)))))
    · push Not at h1
      have hsubJ : J ≤ upperTriIdealJ :=
        fun m hm ↦ (mem_upperTriIdealJ_entry m).mpr ⟨h0 m hm, h1 m hm⟩
      by_cases hj : matJ ∈ J
      · exact Or.inr (Or.inr (Or.inl (le_antisymm hsubJ
          (TwoSidedIdeal.span_le.mpr fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ hj))))
      · refine Or.inl (le_antisymm (fun m hm ↦ ?_) (upperTriIdealZero_eq_bot ▸ bot_le))
        rcases (mem_upperTriIdealJ_iff m).mp (hsubJ hm) with rfl | hmj
        exacts [upperTriIdealZero.zero_mem, False.elim (hj ((Set.mem_singleton_iff.mp hmj) ▸ hm))]
/-- Enumeration `(0), (i), (j), (k), (1)` of all five two-sided ideals of `UpperTriF2`. -/
def upperTriFiveIdeals : Fin 5 → TwoSidedIdeal UpperTriF2
  | 0 => upperTriIdealZero | 1 => upperTriIdealI | 2 => upperTriIdealJ
  | 3 => upperTriIdealK | 4 => upperTriIdealOne
/-- `upperTriFiveIdeals` is injective (all five two-sided ideals of `UpperTriF2` are distinct). -/
theorem upperTriFiveIdeals_injective : Function.Injective upperTriFiveIdeals := by
  have hm : ∀ idx : Fin 5, ((matI ∈ upperTriFiveIdeals idx) ↔ (idx = 1 ∨ idx = 4)) ∧
      ((matK ∈ upperTriFiveIdeals idx) ↔ (idx = 3 ∨ idx = 4)) ∧
      ((matJ ∈ upperTriFiveIdeals idx) ↔ idx ≠ 0) := fun idx ↦ by
    fin_cases idx <;> dsimp only [upperTriFiveIdeals] <;>
      simp only [mem_upperTriIdealZero_iff, mem_upperTriIdealI_entry,
        mem_upperTriIdealJ_entry, mem_upperTriIdealK_entry, mem_upperTriIdealOne] <;> decide
  intro a b hab
  have haI := (hm a).1.symm.trans ((iff_of_eq (congrArg (matI ∈ ·) hab)).trans (hm b).1)
  have haK := (hm a).2.1.symm.trans ((iff_of_eq (congrArg (matK ∈ ·) hab)).trans (hm b).2.1)
  have haJ := (hm a).2.2.symm.trans ((iff_of_eq (congrArg (matJ ∈ ·) hab)).trans (hm b).2.2)
  clear hab; revert a b haI haK haJ; decide
private theorem mul_eq_zero_of_zero {U V : TwoSidedIdeal UpperTriF2}
    (h : ∀ x ∈ U, ∀ y ∈ V, x * y = 0) : U * V = upperTriIdealZero :=
  le_antisymm (TwoSidedIdeal.mul_le.mpr fun x hx y hy ↦
    (mem_upperTriIdealZero_iff _).mpr (h x hx y hy)) (upperTriIdealZero_eq_bot ▸ bot_le)
private theorem mul_eq_span_of_le {U V : TwoSidedIdeal UpperTriF2} {g a b : UpperTriF2}
    (hle : U * V ≤ TwoSidedIdeal.span {g}) (ha : a ∈ U) (hb : b ∈ V) (hab : a * b = g) :
    U * V = TwoSidedIdeal.span {g} :=
  le_antisymm hle (TwoSidedIdeal.span_le.mpr fun m hm ↦ by
    rw [Set.mem_singleton_iff.mp hm, ← hab]; exact TwoSidedIdeal.mul_mem_mul ha hb)
/-- Complete `3 × 3` ideal multiplication table on `{(i), (j), (k)}` in `TwoSidedIdeal UpperTriF2`.
-/
theorem upperTriIdeal_mul_table :
    (upperTriIdealI * upperTriIdealI = upperTriIdealI ∧
     upperTriIdealI * upperTriIdealJ = upperTriIdealJ ∧
     upperTriIdealI * upperTriIdealK = upperTriIdealJ) ∧
    (upperTriIdealJ * upperTriIdealI = upperTriIdealZero ∧
     upperTriIdealJ * upperTriIdealJ = upperTriIdealZero ∧
     upperTriIdealJ * upperTriIdealK = upperTriIdealJ) ∧
    (upperTriIdealK * upperTriIdealI = upperTriIdealZero ∧
     upperTriIdealK * upperTriIdealJ = upperTriIdealZero ∧
     upperTriIdealK * upperTriIdealK = upperTriIdealK) := by
  have hi : matI ∈ upperTriIdealI := TwoSidedIdeal.subset_span rfl
  have hjI : matJ ∈ upperTriIdealI := (mem_upperTriIdealI_entry _).mpr (by decide)
  have hj : matJ ∈ upperTriIdealJ := TwoSidedIdeal.subset_span rfl
  have hk : matK ∈ upperTriIdealK := TwoSidedIdeal.subset_span rfl
  refine ⟨⟨mul_eq_span_of_le TwoSidedIdeal.mul_le_left hi hi (by decide),
      mul_eq_span_of_le TwoSidedIdeal.mul_le_right hi hj (by decide),
      mul_eq_span_of_le (TwoSidedIdeal.mul_le.mpr fun x hx y hy ↦ ?_) hjI hk (by decide)⟩,
    ⟨mul_eq_zero_of_zero fun x hx y hy ↦ ?_, mul_eq_zero_of_zero fun x hx y hy ↦ ?_,
      mul_eq_span_of_le TwoSidedIdeal.mul_le_left hj hk (by decide)⟩,
    ⟨mul_eq_zero_of_zero fun x hx y hy ↦ ?_, mul_eq_zero_of_zero fun x hx y hy ↦ ?_,
      mul_eq_span_of_le TwoSidedIdeal.mul_le_left hk hk (by decide)⟩⟩
  · rw [mem_upperTriIdealI_entry] at hx; rw [mem_upperTriIdealK_entry] at hy
    change x * y ∈ upperTriIdealJ; rw [mem_upperTriIdealJ_entry]; revert x y hx hy; decide
  · rw [mem_upperTriIdealJ_entry] at hx; rw [mem_upperTriIdealI_entry] at hy
    revert x y hx hy; decide
  · rw [mem_upperTriIdealJ_entry] at hx hy; revert x y hx hy; decide
  · rw [mem_upperTriIdealK_entry] at hx; rw [mem_upperTriIdealI_entry] at hy
    revert x y hx hy; decide
  · rw [mem_upperTriIdealK_entry] at hx; rw [mem_upperTriIdealJ_entry] at hy
    revert x y hx hy; decide
/-- Hasse diagram strict order relations and `(i)`/`(k)` incomparability in
`(TwoSidedIdeal UpperTriF2)ᵒᵈ`. -/
theorem upperTriIdealDual_hasse_lt :
    OrderDual.toDual upperTriIdealOne < OrderDual.toDual upperTriIdealI ∧
    OrderDual.toDual upperTriIdealOne < OrderDual.toDual upperTriIdealK ∧
    OrderDual.toDual upperTriIdealI < OrderDual.toDual upperTriIdealJ ∧
    OrderDual.toDual upperTriIdealK < OrderDual.toDual upperTriIdealJ ∧
    OrderDual.toDual upperTriIdealJ < OrderDual.toDual upperTriIdealZero ∧
    ¬ (OrderDual.toDual upperTriIdealI ≤ OrderDual.toDual upperTriIdealK) ∧
    ¬ (OrderDual.toDual upperTriIdealK ≤ OrderDual.toDual upperTriIdealI) := by
  have hne : ∀ a b : Fin 5, a ≠ b → upperTriFiveIdeals a ≠ upperTriFiveIdeals b :=
    fun _ _ h heq ↦ h (upperTriFiveIdeals_injective heq)
  exact ⟨OrderDual.toDual_lt_toDual.mpr
      (lt_of_le_of_ne (upperTriIdealOne_eq_top ▸ le_top) (hne 1 4 (by decide))),
    OrderDual.toDual_lt_toDual.mpr
      (lt_of_le_of_ne (upperTriIdealOne_eq_top ▸ le_top) (hne 3 4 (by decide))),
    OrderDual.toDual_lt_toDual.mpr (lt_of_le_of_ne (fun x hx ↦ (mem_upperTriIdealI_entry x).mpr
      ((mem_upperTriIdealJ_entry x).mp hx).2) (hne 2 1 (by decide))),
    OrderDual.toDual_lt_toDual.mpr (lt_of_le_of_ne (fun x hx ↦ (mem_upperTriIdealK_entry x).mpr
      ((mem_upperTriIdealJ_entry x).mp hx).1) (hne 2 3 (by decide))),
    OrderDual.toDual_lt_toDual.mpr
      (lt_of_le_of_ne (upperTriIdealZero_eq_bot ▸ bot_le) (hne 0 2 (by decide))),
    fun hle ↦ absurd ((mem_upperTriIdealI_entry _).mp (hle (TwoSidedIdeal.subset_span rfl)))
      (by decide),
    fun hle ↦ absurd ((mem_upperTriIdealK_entry _).mp (hle (TwoSidedIdeal.subset_span rfl)))
      (by decide)⟩
/-- Non-multiplicativity of `r ↦ TwoSidedIdeal.span {r}` on `UpperTriF2`. -/
theorem upperTriIdeal_span_not_mul :
    matI * matK = 0 ∧ TwoSidedIdeal.span {matI * matK} = upperTriIdealZero ∧
    upperTriIdealI * upperTriIdealK = upperTriIdealJ ∧ upperTriIdealJ ≠ upperTriIdealZero :=
  ⟨by decide, by rw [show matI * matK = 0 by decide]; rfl, upperTriIdeal_mul_table.1.2.2,
    fun h ↦ upperTriFiveIdeals_injective.ne (by decide : (2 : Fin 5) ≠ 0) h⟩
private theorem univPosVal_upperTri_identities :
    univPosVal UpperTriF2 (matI + matJ) = univPosVal UpperTriF2 matI ∧
    univPosVal UpperTriF2 (matJ + matK) = univPosVal UpperTriF2 matK ∧
    univPosVal UpperTriF2 matJ = 0 ∧
    univPosVal UpperTriF2 (matI + matJ + matK) = 1 ∧
    univPosVal UpperTriF2 matI + univPosVal UpperTriF2 matK = 1 := by
  let ν := univPosVal UpperTriF2; have hpos := isPositive_univPosVal UpperTriF2
  have hij : ν (matI + matJ) = ν matI := le_antisymm
    (by simpa [show (matI + matJ) * matI = matI by decide] using
      hpos.le_mul_right (matI + matJ) matI)
    (by simpa [show matI * (matI + matJ) = matI + matJ by decide] using
      hpos.le_mul_right matI (matI + matJ))
  have hjk : ν (matJ + matK) = ν matK := le_antisymm
    (by simpa [show matK * (matJ + matK) = matK by decide] using
      hpos.le_mul_left matK (matJ + matK))
    (by simpa [show (matJ + matK) * matK = matJ + matK by decide] using
      hpos.le_mul_left (matJ + matK) matK)
  have hj : ν matJ = 0 := calc
    ν matJ = ν ((matI + matJ) * matK) := congrArg ν (by decide)
    _ = ν (matI + matJ) * ν matK := ν.map_mul _ _
    _ = ν (matI * matK) := by rw [hij, ν.map_mul]
    _ = 0 := by rw [show matI * matK = 0 by decide, ν.map_zero]
  have hijk : ν (matI + matJ + matK) = 1 := le_antisymm
    (by simpa [show (matI + matJ + matK) * (matI + matJ + matK) = 1 by decide, ν.map_one] using
      hpos.le_mul_right (matI + matJ + matK) (matI + matJ + matK)) (hpos (matI + matJ + matK))
  have hik : ν matI + ν matK = 1 := le_antisymm
    (by simpa [matI_add_matK, ν.map_one] using ν.map_add_ge matI matK)
    (IsBakerSemiring.le_add (hpos matI) (hpos matK))
  exact ⟨hij, hjk, hj, hijk, hik⟩
/-- Generating relation `(j) ∼ 0` on `(TwoSidedIdeal UpperTriF2)ᵒᵈ`. -/
def upperTriIdealCollapseRel (a b : (TwoSidedIdeal UpperTriF2)ᵒᵈ) : Prop :=
  a = OrderDual.toDual upperTriIdealJ ∧ b = 0
/-- Additive idempotence on `BoolSemiring × BoolSemiring`. -/
instance instIsAddIdempotentProdBoolSemiring :
    IsAddIdempotentSemiring (BoolSemiring × BoolSemiring) :=
  ⟨fun p ↦ Prod.ext (IsAddIdempotentSemiring.add_self p.1) (IsAddIdempotentSemiring.add_self p.2)⟩
private instance instDecidableEqWithBakerBoolPair :
    DecidableEq (WithBakerOrder (BoolSemiring × BoolSemiring)) :=
  inferInstanceAs (DecidableEq (BoolSemiring × BoolSemiring))
private instance instDecidableLEWithBakerBoolPair :
    DecidableLE (WithBakerOrder (BoolSemiring × BoolSemiring)) := fun a b ↦ inferInstanceAs
  (Decidable (WithBakerOrder.ofBaker a + WithBakerOrder.ofBaker b = WithBakerOrder.ofBaker a))
private def targetBoolPair4 : Fin 4 → BoolSemiring × BoolSemiring
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (1, 1)
private theorem bijective_of_enum4 {Q : Type*} (f : Q → BoolSemiring × BoolSemiring)
    (enum4 : Fin 4 → Q) (hclass : ∀ q : Q, ∃ i : Fin 4, q = enum4 i)
    (hf : ∀ i : Fin 4, f (enum4 i) = targetBoolPair4 i) : Function.Bijective f :=
  ⟨fun q₁ q₂ h12 ↦ by
    obtain ⟨i, rfl⟩ := hclass q₁; obtain ⟨j, rfl⟩ := hclass q₂
    rw [hf i, hf j] at h12; have hij : i = j := by revert i j h12; decide
    rw [hij],
   fun p ↦ by
    rcases p with ⟨⟨_ | _⟩, ⟨_ | _⟩⟩
    exacts [⟨enum4 0, hf 0⟩, ⟨enum4 2, hf 2⟩, ⟨enum4 1, hf 1⟩, ⟨enum4 3, hf 3⟩]⟩
/-- Diagonal positive valuation `UpperTriF2 → WithBakerOrder (BoolSemiring × BoolSemiring)`. -/
def upperTriDiagPosVal :
    SemiringValuation UpperTriF2 (WithBakerOrder (BoolSemiring × BoolSemiring)) where
  toFun r := WithBakerOrder.toBaker (if r.1 0 0 = 0 then 0 else 1, if r.1 1 1 = 0 then 0 else 1)
  map_zero' := by decide
  map_one' := by decide
  map_mul' a b := by revert a b; decide
  map_add_ge' a b := by revert a b; decide
  map_neg_one' := by decide
/-- `upperTriDiagPosVal` is positive. -/
theorem isPositive_upperTriDiagPosVal : upperTriDiagPosVal.IsPositive := fun r ↦ by revert r; decide
/-- Semiring isomorphism `UniversalPosValSemiring UpperTriF2 ≃+* BoolSemiring × BoolSemiring`. -/
noncomputable def universalPosValUpperTriEquivBoolPair :
    UniversalPosValSemiring UpperTriF2 ≃+* BoolSemiring × BoolSemiring :=
  RingEquiv.ofBijective ((WithBakerOrder.toBakerRingEquiv _).symm.toRingHom.comp
      (UniversalPosValSemiring.lift upperTriDiagPosVal isPositive_upperTriDiagPosVal)) <| by
    obtain ⟨hij, hjk, hj0, hijk, hik⟩ := univPosVal_upperTri_identities
    let pVal := univPosVal UpperTriF2
    let pos4 : Fin 4 → UniversalPosValSemiring UpperTriF2
      | 0 => 0 | 1 => pVal matI | 2 => pVal matK | 3 => 1
    have h1I := IsBakerSemiring.add_eq_left_of_le (isPositive_univPosVal UpperTriF2 matI)
    have h1K := IsBakerSemiring.add_eq_left_of_le (isPositive_univPosVal UpperTriF2 matK)
    have hgen : ∀ r : UpperTriF2, ∃ i : Fin 4, pVal r = pos4 i := fun r ↦ by
      rcases (by revert r; decide : r = 0 ∨ r = matJ ∨ r = matI ∨ r = matI + matJ ∨
          r = matK ∨ r = matJ + matK ∨ r = 1 ∨ r = matI + matJ + matK) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, pVal.map_zero⟩, ⟨0, hj0⟩, ⟨1, rfl⟩, ⟨1, hij⟩, ⟨2, rfl⟩, ⟨2, hjk⟩,
        ⟨3, pVal.map_one⟩, ⟨3, hijk⟩]
    have hadd4 : ∀ i j : Fin 4, ∃ k : Fin 4, pos4 i + pos4 j = pos4 k := fun i j ↦ by
      fin_cases i <;> fin_cases j
      exacts [⟨0, add_zero 0⟩, ⟨1, zero_add _⟩, ⟨2, zero_add _⟩, ⟨3, zero_add 1⟩,
        ⟨1, add_zero _⟩, ⟨1, IsAddIdempotentSemiring.add_self _⟩, ⟨3, hik⟩,
        ⟨3, (add_comm _ 1).trans h1I⟩, ⟨2, add_zero _⟩, ⟨3, (add_comm _ _).trans hik⟩,
        ⟨2, IsAddIdempotentSemiring.add_self _⟩, ⟨3, (add_comm _ 1).trans h1K⟩,
        ⟨3, add_zero 1⟩, ⟨3, h1I⟩, ⟨3, h1K⟩, ⟨3, IsAddIdempotentSemiring.add_self 1⟩]
    refine bijective_of_enum4 _ pos4 (fun x ↦ ?_) (fun i ↦ ?_)
    · obtain ⟨s, rfl⟩ := exists_finset_sum_univPosVal x; classical
      induction s using Finset.induction_on with
      | empty => exact ⟨0, Finset.sum_empty⟩
      | insert a t ha ih =>
        obtain ⟨i, hi⟩ := hgen a; obtain ⟨j, hj⟩ := ih; obtain ⟨k, hk⟩ := hadd4 i j
        exact ⟨k, by rw [Finset.sum_insert ha, hi, hj, hk]⟩
    · fin_cases i
      exacts [RingHom.map_zero _,
        by change WithBakerOrder.ofBaker (upperTriDiagPosVal matI) = (1, 0); decide,
        by change WithBakerOrder.ofBaker (upperTriDiagPosVal matK) = (0, 1); decide,
        RingHom.map_one _]
/-- Semiring homomorphism `(TwoSidedIdeal UpperTriF2)ᵒᵈ →+* BoolSemiring` testing `e ∈ I`. -/
noncomputable def upperTriMemBoolHom (e : UpperTriF2) (P : TwoSidedIdeal UpperTriF2) (heP : e ∉ P)
    (hee : e * e = e) (hW : ∀ W : TwoSidedIdeal UpperTriF2, e ∉ W → W ≤ P) :
    (TwoSidedIdeal UpperTriF2)ᵒᵈ →+* BoolSemiring where
  toFun J := by classical exact if e ∈ OrderDual.ofDual J then 1 else 0
  map_one' := by
    classical
    change (if e ∈ (⊤ : TwoSidedIdeal UpperTriF2) then (1 : BoolSemiring) else 0) = 1
    simp [TwoSidedIdeal.mem_top]
  map_zero' := by
    classical
    have he : e ∉ (⊥ : TwoSidedIdeal UpperTriF2) :=
      fun h ↦ heP ((bot_le : (⊥ : TwoSidedIdeal UpperTriF2) ≤ P) h)
    change (if e ∈ (⊥ : TwoSidedIdeal UpperTriF2) then (1 : BoolSemiring) else 0) = 0; simp [he]
  map_add' A B := by
    classical
    let U := OrderDual.ofDual A; let V := OrderDual.ofDual B
    have hsup : e ∈ U ⊔ V ↔ e ∈ U ∨ e ∈ V :=
      ⟨fun h ↦ by by_contra! hc; exact heP (sup_le (hW U hc.1) (hW V hc.2) h),
       fun h ↦ h.elim (fun hU ↦ le_sup_left (a := U) hU) (fun hV ↦ le_sup_right (b := V) hV)⟩
    change (if e ∈ U ⊔ V then (1 : BoolSemiring) else 0) =
      (if e ∈ U then 1 else 0) + (if e ∈ V then 1 else 0)
    rw [hsup]; by_cases h1 : e ∈ U <;> by_cases h2 : e ∈ V <;> simp [h1, h2]
  map_mul' A B := by
    classical
    let U := OrderDual.ofDual A; let V := OrderDual.ofDual B
    have hmul : e ∈ U * V ↔ e ∈ U ∧ e ∈ V :=
      ⟨fun h ↦ ⟨by by_contra hU; exact heP (TwoSidedIdeal.mul_le_left.trans (hW U hU) h),
        by by_contra hV; exact heP (TwoSidedIdeal.mul_le_right.trans (hW V hV) h)⟩,
       fun ⟨hU, hV⟩ ↦ hee ▸ TwoSidedIdeal.mul_mem_mul hU hV⟩
    change (if e ∈ U * V then (1 : BoolSemiring) else 0) =
      (if e ∈ U then 1 else 0) * (if e ∈ V then 1 else 0)
    rw [hmul]; by_cases h1 : e ∈ U <;> by_cases h2 : e ∈ V <;> simp [h1, h2]
private theorem upperTri_notMem_I_le_K {W : TwoSidedIdeal UpperTriF2} (hW : matI ∉ W) :
    W ≤ upperTriIdealK := by
  rcases upperTriF2_twoSidedIdeal_classification W with rfl | rfl | rfl | rfl | rfl
  exacts [upperTriIdealZero_eq_bot ▸ bot_le, False.elim (hW (TwoSidedIdeal.subset_span rfl)),
    fun x hx ↦ (mem_upperTriIdealK_entry x).mpr ((mem_upperTriIdealJ_entry x).mp hx).1, le_rfl,
    False.elim (hW (mem_upperTriIdealOne matI))]
private theorem upperTri_notMem_K_le_I {W : TwoSidedIdeal UpperTriF2} (hW : matK ∉ W) :
    W ≤ upperTriIdealI := by
  rcases upperTriF2_twoSidedIdeal_classification W with rfl | rfl | rfl | rfl | rfl
  exacts [upperTriIdealZero_eq_bot ▸ bot_le, le_rfl,
    fun x hx ↦ (mem_upperTriIdealI_entry x).mpr ((mem_upperTriIdealJ_entry x).mp hx).2,
    False.elim (hW (TwoSidedIdeal.subset_span rfl)), False.elim (hW (mem_upperTriIdealOne matK))]
/-- Homomorphism `(TwoSidedIdeal UpperTriF2)ᵒᵈ →+* BoolSemiring × BoolSemiring` testing `matI` and
`matK`. -/
noncomputable def upperTriIdealToBoolPair :
    (TwoSidedIdeal UpperTriF2)ᵒᵈ →+* BoolSemiring × BoolSemiring :=
  RingHom.prod
    (upperTriMemBoolHom matI upperTriIdealK (by rw [mem_upperTriIdealK_entry]; decide)
      (by decide) (by intro _ hW; exact upperTri_notMem_I_le_K hW))
    (upperTriMemBoolHom matK upperTriIdealI (by rw [mem_upperTriIdealI_entry]; decide)
      (by decide) (by intro _ hW; exact upperTri_notMem_K_le_I hW))
/-- Factoring map `(TwoSidedIdeal UpperTriF2)ᵒᵈ / ⟨(j) ∼ 0⟩ →+* BoolSemiring × BoolSemiring`. -/
noncomputable def quotientToBoolPairHom :
    (ringConGen upperTriIdealCollapseRel).Quotient →+* BoolSemiring × BoolSemiring :=
  (ringConGen upperTriIdealCollapseRel).lift upperTriIdealToBoolPair <| by
    rw [RingCon.ringConGen_le]; rintro _ _ ⟨rfl, rfl⟩; classical
    have hiJ : matI ∉ upperTriIdealJ := by rw [mem_upperTriIdealJ_entry]; decide
    have hkJ : matK ∉ upperTriIdealJ := by rw [mem_upperTriIdealJ_entry]; decide
    change upperTriIdealToBoolPair (OrderDual.toDual upperTriIdealJ) = upperTriIdealToBoolPair 0
    rw [map_zero]
    change (if matI ∈ upperTriIdealJ then 1 else 0, if matK ∈ upperTriIdealJ then 1 else 0) = (0, 0)
    simp [hiJ, hkJ]
/-- Semiring isomorphism `(TwoSidedIdeal UpperTriF2)ᵒᵈ / ⟨(j) ∼ 0⟩ ≃+* BoolSemiring × BoolSemiring`.
-/
noncomputable def upperTriQuotientEquivBoolPair :
    (ringConGen upperTriIdealCollapseRel).Quotient ≃+* BoolSemiring × BoolSemiring :=
  RingEquiv.ofBijective quotientToBoolPairHom <| by
    let c := ringConGen upperTriIdealCollapseRel
    have hrelJ : c.mk' (OrderDual.toDual upperTriIdealJ) = 0 :=
      c.eq.mpr (RingCon.le_ringConGen _ _ ⟨rfl, rfl⟩)
    let enum4 : Fin 4 → c.Quotient
      | 0 => 0 | 1 => c.mk' (OrderDual.toDual upperTriIdealI)
      | 2 => c.mk' (OrderDual.toDual upperTriIdealK) | 3 => 1
    refine bijective_of_enum4 _ enum4 (fun q ↦ ?_) (fun i ↦ ?_)
    · obtain ⟨J, rfl⟩ := c.mk'_surjective q
      rcases upperTriF2_twoSidedIdeal_classification (OrderDual.ofDual J) with h | h | h | h | h
      · exact ⟨0, by rw [(OrderDual.ofDual.injective (h.trans upperTriIdealZero_eq_bot) : J = 0),
          map_zero]⟩
      · exact ⟨1, by rw [(OrderDual.ofDual.injective h : J = OrderDual.toDual upperTriIdealI)]⟩
      · exact ⟨0, by rw [(OrderDual.ofDual.injective h : J = OrderDual.toDual upperTriIdealJ),
          hrelJ]⟩
      · exact ⟨2, by rw [(OrderDual.ofDual.injective h : J = OrderDual.toDual upperTriIdealK)]⟩
      · exact ⟨3, by rw [(OrderDual.ofDual.injective (h.trans upperTriIdealOne_eq_top) : J = 1),
          map_one]⟩
    · fin_cases i
      · exact quotientToBoolPairHom.map_zero
      · classical
        have hi : matI ∈ upperTriIdealI := TwoSidedIdeal.subset_span rfl
        have hk : matK ∉ upperTriIdealI := by rw [mem_upperTriIdealI_entry]; decide
        change (if matI ∈ upperTriIdealI then 1 else 0,
          if matK ∈ upperTriIdealI then 1 else 0) = (1, 0); simp [hi, hk]
      · classical
        have hi : matI ∉ upperTriIdealK := by rw [mem_upperTriIdealK_entry]; decide
        have hk : matK ∈ upperTriIdealK := TwoSidedIdeal.subset_span rfl
        change (if matI ∈ upperTriIdealK then 1 else 0,
          if matK ∈ upperTriIdealK then 1 else 0) = (0, 1); simp [hi, hk]
      · exact quotientToBoolPairHom.map_one
/-- Explicit semiring isomorphism `UniversalPosValSemiring UpperTriF2 ≃+*
(TwoSidedIdeal UpperTriF2)ᵒᵈ / ⟨(j) ∼ 0⟩`. -/
noncomputable def upperTriUniversalPosValEquivQuotient :
    UniversalPosValSemiring UpperTriF2 ≃+* (ringConGen upperTriIdealCollapseRel).Quotient :=
  universalPosValUpperTriEquivBoolPair.trans upperTriQuotientEquivBoolPair.symm
/-- No semiring isomorphism exists between `UniversalPosValSemiring UpperTriF2` (`4` elements) and
`(TwoSidedIdeal UpperTriF2)ᵒᵈ` (`5` elements), witnessing necessity of commutativity in
`idealDualEquivUniversalPosVal`. -/
theorem not_nonempty_ringEquiv_universalPosVal_twoSidedIdeal :
    ¬ Nonempty (UniversalPosValSemiring UpperTriF2 ≃+* (TwoSidedIdeal UpperTriF2)ᵒᵈ) := by
  rintro ⟨e⟩
  let injMap : Fin 5 → BoolSemiring × BoolSemiring := fun idx ↦
    universalPosValUpperTriEquivBoolPair (e.symm (OrderDual.toDual (upperTriFiveIdeals idx)))
  have hinj : Function.Injective injMap := fun _ _ hab ↦
    upperTriFiveIdeals_injective (OrderDual.toDual.injective
      (e.symm.injective (universalPosValUpperTriEquivBoolPair.injective hab)))
  have hle := Fintype.card_le_of_injective injMap hinj
  rw [Fintype.card_fin, Fintype.card_prod, BoolSemiring.card_eq_two] at hle; omega

end Papers.arxiv_2404_10937
