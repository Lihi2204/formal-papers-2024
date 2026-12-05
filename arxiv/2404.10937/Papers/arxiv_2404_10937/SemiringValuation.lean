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

public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.AlgebraicGeometry.Tropical.Scheme
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Data.Set.Semiring
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Sets.Closeds

import Mathlib.Data.Matrix.Basic

/-!
# Idempotent Semirings, Natural Baker Order, Free Expressions, and Generalized Valuations

This module formalizes Section 2 ("Algebraic Preliminaries") of William Bernardoni,
*"A Universal Property of the Spectrum of a Ring and the Semiring of its Ideals"*
(`arXiv:2404.10937v1`), under standard Lean axioms: additively idempotent semirings and their
absorptive Baker partial order (`a ≤ b ↔ a + b = a`), complete and cardinal-complete Baker
semirings, open/closed topology semirings and coframes, tropical/Boolean/powerset examples,
congruence and noncommutative expression/polynomial semirings (`S⟨X⟩` and `S[X]`), generalized
semiring valuations, the `p`-adic valuation, and the rational `\mathrm{gcd}` valuation.

## Main declarations

* `isAddIdempotentSemiring_iff_one_add_one_eq_one` (over `IsAddIdempotentSemiring`)
* `IsBakerSemiring`, `WithBakerOrder`, `ringHom_monotone`, `ringEquivOrderIso`, `finsetInf`
* `IsCompleteBakerSemiring`, `CompleteBakerSemiringHom`, `IsCardCompleteBakerSemiring`, `csum`,
  `CardCompleteBakerSemiringHom`
* `CoframeSemiring`, `ClosedTopologySemiring`, `OpenTopologySemiring`, `closedsComplEquivOpens`,
  `coframeOfCompleteMulIdempotent`
* `MaxMulNNReal`, `maxPlusEquivMaxMul`, `BoolSemiring`, `boolSemiringHom`,
  `ringEquivBoolSemiringOfCardTwo`, `isTotal_setSemiring_iff_subsingleton`
* `ringConSubsemiring`, `FreeExprSemiring`, `PolySemiring`, `polySemiringEquivMvPolynomial`
* `SemiringValuation`, `padicSemiringValuation`, `nnratGcd`, `NNRatGcdSemiring`,
  `ratAbsGcdValuation`, `nnratGcd_nnabs_sub_eq`, `nnratGcd_eq_nnratGcd_sub`

## Source correspondence

* `template.tex` (Section 2, lines 153–481):
  * Definitions 2.1, 2.3 (`\label{def:idempotent}`), 2.5, 2.6, Remark 2.2, Proposition 2.4
    (`\label{thm:idemp1}`): `_root_.IsAddIdempotentSemiring`,
    `isAddIdempotentSemiring_iff_one_add_one_eq_one`.
  * Definition 2.12 (`\label{def:SemiringOrder}`), Proposition 2.14, Definition 2.15, Remark 2.16,
    Definition 2.17: `IsBakerSemiring`, `WithBakerOrder`, `ringHom_monotone`, `ringEquivOrderIso`,
    `finsetInf`, `isGLB_finsetInf`, `IsBakerSemiring.add_eq_min`.
  * Definition 2.20, Example 2.21, Remark 2.22: `IsCompleteBakerSemiring`,
    `CompleteBakerSemiringHom`, `IsCardCompleteBakerSemiring`, `csum`,
    `CardCompleteBakerSemiringHom`, `CoframeSemiring`, `ClosedTopologySemiring`,
    `OpenTopologySemiring`, `closedsComplEquivOpens`, `coframeOfCompleteMulIdempotent`.
  * Examples 2.7, 2.9, 2.13, 2.18 (`\label{ex:powerset}`), Remarks 2.8, 2.10, 2.11,
    Proposition 2.19: `MaxMulNNReal`, `maxPlusEquivMinPlus`, `maxPlusEquivMaxMul`, `BoolSemiring`,
    `boolSemiringHom`, `boolSemiringHom_unique`, `ringEquivBoolSemiringOfCardTwo`,
    `boolSemiringAlgebra`, `isAddIdempotentSemiring_iff_nonempty_algebra`,
    `minTropical_coe_lt_coe_iff`, `maxTropical_dual_coe_lt_coe_iff`, `BoolSemiring.one_lt_zero`,
    `powersetSemiringOfSet`, `isTotal_setSemiring_iff_subsingleton`,
    `isTotal_setSemiring_iff_univ_eq_singleton_one`.
  * Definitions 2.23–2.27, Proposition 2.28: `ringConSubsemiring`, `ringConOfSubsemiring`,
    `FreeExprSemiring`, `twelve_mul_var_ne_var_mul_twelve`, `var_mul_var_ne_comm`, `PolySemiring`,
    `polySemiringEquivMvPolynomial`, `idempotent_constructions`.
  * Definition 2.29 (`\label{def:valuation}`), Remark 2.30, Example 2.31, Lemma 2.32
    (`\label{thm:meetofsum}`), Remark 2.33, Corollary 2.34, Remark 2.35: `SemiringValuation`,
    `padicSemiringValuation`, `padicSemiringValuation_zpow_mul_div`,
    `SemiringValuation.map_add_add_left`, `SemiringValuation.map_add_add_right`,
    `superadditive_iff_meet_of_sum`, `SemiringValuation.map_add_eq_min_of_ne`,
    `SemiringValuation.map_sub_add_right`, `nnratGcd`, `nnratGcd_divNat`, `NNRatGcdSemiring`,
    `ratAbsGcdValuation`, `nnratGcd_nnabs_sub_eq`, `nnratGcd_eq_nnratGcd_sub`.
-/

@[expose] public section

namespace Papers.arxiv_2404_10937
open scoped BigOperators NNReal NNRat Pointwise
universe u v w

/-! ### 1. Idempotent semirings and the natural Baker partial order -/

/-- A unital semiring `S` is additively idempotent if and only if `1 + 1 = 1`. -/
theorem isAddIdempotentSemiring_iff_one_add_one_eq_one (S : Type*) [Semiring S] :
    IsAddIdempotentSemiring S ↔ (1 : S) + 1 = 1 :=
  ⟨fun _ ↦ IsAddIdempotentSemiring.add_self 1,
    fun h1 ↦ ⟨fun a ↦ by rw [← mul_one a, ← mul_add, h1, mul_one]⟩⟩

scoped instance instIsAddIdempotentSemiringOfIdemSemiring {S : Type*} [IdemSemiring S] :
    IsAddIdempotentSemiring S := ⟨_root_.add_idem⟩
scoped instance instIsAddIdempotentSemiringOrderDual {S : Type*} [Semiring S]
    [IsAddIdempotentSemiring S] : IsAddIdempotentSemiring Sᵒᵈ :=
  ⟨fun a ↦ OrderDual.rec
    (fun x ↦ congrArg OrderDual.toDual (IsAddIdempotentSemiring.add_self x)) a⟩

/-- Mixin class for a (possibly noncommutative) additively idempotent semiring equipped with the
absorptive Baker partial order `a ≤ b ↔ a + b = a`. -/
class IsBakerSemiring (S : Type*) [Semiring S] [PartialOrder S] : Prop
    extends IsAddIdempotentSemiring S where
  le_iff_add_eq_left : ∀ a b : S, a ≤ b ↔ a + b = a

namespace IsBakerSemiring
variable {S : Type*} [Semiring S] [PartialOrder S] [IsBakerSemiring S]
theorem add_eq_left_of_le {a b : S} (h : a ≤ b) : a + b = a := (le_iff_add_eq_left a b).mp h
theorem le_zero (a : S) : a ≤ 0 := (le_iff_add_eq_left a 0).mpr (add_zero a)
theorem add_le_left (a b : S) : a + b ≤ a := by
  rw [le_iff_add_eq_left, add_comm (a + b) a, ← add_assoc, IsAddIdempotentSemiring.add_self]
theorem add_le_right (a b : S) : a + b ≤ b := add_comm a b ▸ add_le_left b a
theorem le_add {a b c : S} (ha : c ≤ a) (hb : c ≤ b) : c ≤ a + b := by
  rw [le_iff_add_eq_left] at ha hb ⊢; rw [← add_assoc, ha, hb]
theorem le_add_iff {a b c : S} : c ≤ a + b ↔ c ≤ a ∧ c ≤ b :=
  ⟨fun h ↦ ⟨h.trans (add_le_left a b), h.trans (add_le_right a b)⟩, fun h ↦ le_add h.1 h.2⟩
theorem isGLB_pair (a b : S) : IsGLB ({a, b} : Set S) (a + b) :=
  ⟨by rintro _ (rfl | rfl); exacts [add_le_left _ _, add_le_right _ _],
    fun _ hc ↦ le_add (hc (by simp)) (hc (by simp))⟩
theorem add_mono {a₁ a₂ b₁ b₂ : S} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : a₁ + b₁ ≤ a₂ + b₂ :=
  le_add ((add_le_left a₁ b₁).trans ha) ((add_le_right a₁ b₁).trans hb)
theorem mul_le_mul_left' {a b : S} (hab : a ≤ b) (c : S) : c * a ≤ c * b := by
  rw [le_iff_add_eq_left, ← mul_add, add_eq_left_of_le hab]
theorem mul_le_mul_right' {a b : S} (hab : a ≤ b) (c : S) : a * c ≤ b * c := by
  rw [le_iff_add_eq_left, ← add_mul, add_eq_left_of_le hab]
theorem mul_mono {a₁ a₂ b₁ b₂ : S} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : a₁ * b₁ ≤ a₂ * b₂ :=
  (mul_le_mul_right' ha b₁).trans (mul_le_mul_left' hb a₂)
theorem add_eq_inf {T : Type*} [Semiring T] [SemilatticeInf T] [IsBakerSemiring T] (a b : T) :
    a + b = a ⊓ b :=
  le_antisymm (le_inf (add_le_left a b) (add_le_right a b)) (le_add inf_le_left inf_le_right)
theorem zero_eq_top {T : Type*} [Semiring T] [PartialOrder T] [OrderTop T] [IsBakerSemiring T] :
    (0 : T) = ⊤ := le_antisymm le_top (le_zero ⊤)
theorem add_eq_min {T : Type*} [Semiring T] [LinearOrder T] [IsBakerSemiring T] (a b : T) :
    a + b = min a b := add_eq_inf a b
end IsBakerSemiring

attribute [scoped simp] IsBakerSemiring.le_zero IsBakerSemiring.le_add_iff

/-- Every unital semiring homomorphism between Baker semirings is monotone. -/
theorem ringHom_monotone {S S' : Type*} [Semiring S] [PartialOrder S] [IsBakerSemiring S]
    [Semiring S'] [PartialOrder S'] [IsBakerSemiring S'] (φ : S →+* S') : Monotone φ :=
  fun _ _ hab ↦ (IsBakerSemiring.le_iff_add_eq_left _ _).mpr <| by
    rw [← map_add, IsBakerSemiring.add_eq_left_of_le hab]

/-- Every semiring isomorphism between Baker semirings is an order isomorphism. -/
def ringEquivOrderIso {S S' : Type*} [Semiring S] [PartialOrder S] [IsBakerSemiring S]
    [Semiring S'] [PartialOrder S'] [IsBakerSemiring S'] (e : S ≃+* S') : S ≃o S' :=
  ⟨e.toEquiv, ⟨fun h ↦ by simpa using ringHom_monotone e.symm.toRingHom h,
    fun h ↦ ringHom_monotone e.toRingHom h⟩⟩
@[scoped simp] theorem ringEquiv_le_iff {S S' : Type*} [Semiring S] [PartialOrder S]
    [IsBakerSemiring S] [Semiring S'] [PartialOrder S'] [IsBakerSemiring S']
    (e : S ≃+* S') {a b : S} :
    e a ≤ e b ↔ a ≤ b := (ringEquivOrderIso e).map_rel_iff

/-- Finite infimum of `X : Finset S` in an idempotent semiring, defined as `∑ x ∈ X, x`. -/
def finsetInf {S : Type*} [Semiring S] (X : Finset S) : S := ∑ x ∈ X, x
@[simp, grind =] theorem finsetInf_empty {S : Type*} [Semiring S] :
    finsetInf (∅ : Finset S) = 0 := Finset.sum_empty
@[simp, grind =] theorem finsetInf_singleton {S : Type*} [Semiring S] (a : S) :
    finsetInf ({a} : Finset S) = a := Finset.sum_singleton _ _
@[scoped simp] theorem le_finset_sum_iff {S ι : Type*} [Semiring S] [PartialOrder S]
    [IsBakerSemiring S] (I : Finset ι) (f : ι → S) {c : S} :
    c ≤ ∑ i ∈ I, f i ↔ ∀ i ∈ I, c ≤ f i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, IsBakerSemiring.le_add_iff, ih, Finset.forall_mem_insert]
theorem finset_sum_le {S ι : Type*} [Semiring S] [PartialOrder S] [IsBakerSemiring S]
    {I : Finset ι} (f : ι → S) {i : ι} (hi : i ∈ I) : ∑ j ∈ I, f j ≤ f i :=
  (le_finset_sum_iff I f).mp le_rfl i hi
@[simp] theorem le_finsetInf_iff {S : Type*} [Semiring S] [PartialOrder S] [IsBakerSemiring S]
    (X : Finset S) {c : S} : c ≤ finsetInf X ↔ ∀ x ∈ X, c ≤ x := le_finset_sum_iff X id
theorem isGLB_finsetInf {S : Type*} [Semiring S] [PartialOrder S] [IsBakerSemiring S]
    (X : Finset S) : IsGLB (X : Set S) (finsetInf X) :=
  ⟨fun _ hx ↦ finset_sum_le id hx, fun _ hc ↦ (le_finsetInf_iff X).mpr fun _ hx ↦ hc hx⟩
theorem finsetInf_pair {S : Type*} [Semiring S] [IsAddIdempotentSemiring S] [DecidableEq S]
    (a b : S) : finsetInf ({a, b} : Finset S) = a + b := by
  by_cases hab : a = b
  · subst hab; simp [finsetInf]
  · simp [finsetInf, Finset.sum_pair hab]

/-- Canonical type synonym equipping any additively idempotent semiring `S` with its Baker order. -/
def WithBakerOrder (S : Type*) : Type _ := S
namespace WithBakerOrder
/-- Canonical equivalence from `S` to `WithBakerOrder S`. -/
def toBaker {S : Type*} : S ≃ WithBakerOrder S := Equiv.refl S
/-- Canonical equivalence from `WithBakerOrder S` to `S`. -/
def ofBaker {S : Type*} : WithBakerOrder S ≃ S := Equiv.refl S
instance instSemiring {S : Type*} [Semiring S] : Semiring (WithBakerOrder S) :=
  inferInstanceAs (Semiring S)
instance instCommSemiring {S : Type*} [CommSemiring S] : CommSemiring (WithBakerOrder S) :=
  inferInstanceAs (CommSemiring S)
/-- Canonical semiring isomorphism between `S` and `WithBakerOrder S`. -/
def toBakerRingEquiv (S : Type*) [Semiring S] : S ≃+* WithBakerOrder S := RingEquiv.refl S
instance instIsAddIdempotentSemiring {S : Type*} [Semiring S] [IsAddIdempotentSemiring S] :
    IsAddIdempotentSemiring (WithBakerOrder S) :=
  ⟨fun a ↦ IsAddIdempotentSemiring.add_self (ofBaker a)⟩
instance instSemilatticeInf {S : Type*} [Semiring S] [IsAddIdempotentSemiring S] :
    SemilatticeInf (WithBakerOrder S) where
  le a b := ofBaker a + ofBaker b = ofBaker a
  le_refl a := IsAddIdempotentSemiring.add_self (ofBaker a)
  le_trans a b c hab hbc := by
    change ofBaker a + ofBaker b = ofBaker a at hab; change ofBaker b + ofBaker c = ofBaker b at hbc
    exact by rw [← hab, add_assoc, hbc]
  le_antisymm a b hab hba := by
    change ofBaker a + ofBaker b = ofBaker a at hab; change ofBaker b + ofBaker a = ofBaker b at hba
    exact ofBaker.injective (by rw [← hab, add_comm, hba])
  inf a b := a + b
  inf_le_left a b := by
    change (ofBaker a + ofBaker b) + ofBaker a = ofBaker a + ofBaker b
    rw [add_comm (ofBaker a + ofBaker b) (ofBaker a), ← add_assoc,
      IsAddIdempotentSemiring.add_self]
  inf_le_right a b := by
    change (ofBaker a + ofBaker b) + ofBaker b = ofBaker a + ofBaker b
    rw [add_assoc, IsAddIdempotentSemiring.add_self]
  le_inf a b c hab hac := by
    change ofBaker a + ofBaker b = ofBaker a at hab; change ofBaker a + ofBaker c = ofBaker a at hac
    change ofBaker a + (ofBaker b + ofBaker c) = ofBaker a; rw [← add_assoc, hab, hac]
instance instOrderTop {S : Type*} [Semiring S] [IsAddIdempotentSemiring S] :
    OrderTop (WithBakerOrder S) where
  top := 0
  le_top a := add_zero (ofBaker a)
instance instIsBakerSemiring {S : Type*} [Semiring S] [IsAddIdempotentSemiring S] :
    IsBakerSemiring (WithBakerOrder S) := { le_iff_add_eq_left := fun _ _ ↦ Iff.rfl }
@[simp, grind =] theorem toBaker_le_toBaker {S : Type*} [Semiring S] [IsAddIdempotentSemiring S]
    {a b : S} : toBaker a ≤ toBaker b ↔ a + b = a := Iff.rfl
end WithBakerOrder

instance instIsBakerSemiringOrderDualOfIdemSemiring {S : Type*} [IdemSemiring S] :
    IsBakerSemiring Sᵒᵈ where
  add_idem a := OrderDual.rec (fun x ↦ congrArg OrderDual.toDual (_root_.add_idem x)) a
  le_iff_add_eq_left a b := by
    induction a using OrderDual.rec with | toDual x =>
      induction b using OrderDual.rec with | toDual y =>
        change y ≤ x ↔ OrderDual.toDual (x + y) = OrderDual.toDual x
        rw [OrderDual.toDual_inj, add_eq_left_iff_le]

/-! ### 2. Complete and cardinal-complete Baker semirings, topologies, and coframes -/

/-- A complete Baker semiring is a Baker semiring on a complete lattice in which left and right
multiplication distribute over arbitrary infima (`sInf`). -/
class IsCompleteBakerSemiring (S : Type*) [Semiring S] [CompleteLattice S] : Prop
    extends IsBakerSemiring S where
  mul_sInf : ∀ (a : S) (s : Set S), a * sInf s = ⨅ b ∈ s, a * b
  sInf_mul : ∀ (s : Set S) (a : S), sInf s * a = ⨅ b ∈ s, b * a

namespace IsCompleteBakerSemiring
theorem mul_iInf {S : Type*} [Semiring S] [CompleteLattice S] [IsCompleteBakerSemiring S]
    (a : S) {ι : Sort*} (f : ι → S) : a * (⨅ i, f i) = ⨅ i, a * f i := by
  rw [iInf, mul_sInf, iInf_range]
theorem iInf_mul {S : Type*} [Semiring S] [CompleteLattice S] [IsCompleteBakerSemiring S]
    {ι : Sort*} (f : ι → S) (a : S) : (⨅ i, f i) * a = ⨅ i, f i * a := by
  rw [iInf, sInf_mul, iInf_range]
theorem sInf_empty_eq_zero {S : Type*} [Semiring S] [CompleteLattice S]
    [IsBakerSemiring S] : sInf (∅ : Set S) = 0 := by rw [sInf_empty, IsBakerSemiring.zero_eq_top]
theorem sInf_pair_eq_add {S : Type*} [Semiring S] [CompleteLattice S] [IsBakerSemiring S]
    (a b : S) : sInf ({a, b} : Set S) = a + b := by rw [sInf_pair, IsBakerSemiring.add_eq_inf]
end IsCompleteBakerSemiring

/-- A homomorphism of complete Baker semirings: a unital semiring homomorphism preserving `sInf`. -/
structure CompleteBakerSemiringHom (S S' : Type*)
    [Semiring S] [CompleteLattice S] [Semiring S'] [CompleteLattice S'] extends S →+* S' where
  map_sInf' : ∀ s : Set S, toFun (sInf s) = ⨅ b ∈ s, toFun b

namespace CompleteBakerSemiringHom
section
variable {S S' S'' : Type*} [Semiring S] [CompleteLattice S]
  [Semiring S'] [CompleteLattice S'] [Semiring S''] [CompleteLattice S'']
instance instFunLike : FunLike (CompleteBakerSemiringHom S S') S S' where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
instance instRingHomClass : RingHomClass (CompleteBakerSemiringHom S S') S S' where
  map_mul f := f.map_mul'; map_one f := f.map_one'
  map_add f := f.map_add'; map_zero f := f.map_zero'
@[ext] theorem ext {f g : CompleteBakerSemiringHom S S'} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] theorem map_sInf (f : CompleteBakerSemiringHom S S') (s : Set S) :
    f (sInf s) = ⨅ b ∈ s, f b := f.map_sInf' s
@[simp, grind =] theorem map_iInf (f : CompleteBakerSemiringHom S S') {ι : Sort*} (g : ι → S) :
    f (⨅ i, g i) = ⨅ i, f (g i) := by rw [iInf, f.map_sInf, iInf_range]
/-- Composition of complete Baker semiring homomorphisms. -/
def comp (g : CompleteBakerSemiringHom S' S'') (f : CompleteBakerSemiringHom S S') :
    CompleteBakerSemiringHom S S'' :=
  ⟨g.toRingHom.comp f.toRingHom, fun s ↦ by
    change g (f (sInf s)) = ⨅ b ∈ s, g (f b); simp [f.map_sInf, g.map_iInf]⟩
end
/-- Identity complete Baker semiring homomorphism. -/
def id (S : Type*) [Semiring S] [CompleteLattice S] : CompleteBakerSemiringHom S S :=
  ⟨RingHom.id S, fun _ ↦ sInf_eq_iInf⟩
end CompleteBakerSemiringHom

/-- Cardinality-bounded completeness (`κ`-completeness) for a Baker semiring `S : Type v`. -/
class IsCardCompleteBakerSemiring (κ : Cardinal.{u}) (S : Type v)
    [Semiring S] [PartialOrder S] : Prop extends IsBakerSemiring S where
  exists_isGLB : ∀ {ι : Type u} (f : ι → S), Cardinal.mk ι ≤ κ → ∃ m : S, IsGLB (Set.range f) m
  isGLB_mul_left : ∀ {ι : Type u} {m : S} (a : S) (f : ι → S),
    Cardinal.mk ι ≤ κ → IsGLB (Set.range f) m → IsGLB (Set.range fun i ↦ a * f i) (a * m)
  isGLB_mul_right : ∀ {ι : Type u} {m : S} (f : ι → S) (a : S),
    Cardinal.mk ι ≤ κ → IsGLB (Set.range f) m → IsGLB (Set.range fun i ↦ f i * a) (m * a)

/-- Canonical `κ`-bounded infinitary sum (`⨅`) of `f : ι → S` with `#ι ≤ κ`. -/
noncomputable def csum {κ : Cardinal.{u}} {S : Type v} [Semiring S] [PartialOrder S]
    [IsCardCompleteBakerSemiring κ S] {ι : Type u} (hι : Cardinal.mk ι ≤ κ) (f : ι → S) : S :=
  (IsCardCompleteBakerSemiring.exists_isGLB f hι).choose

section CardCompleteAPI
variable {κ : Cardinal.{u}} {S : Type v} [Semiring S] [PartialOrder S]
  [IsCardCompleteBakerSemiring κ S]
theorem csum_isGLB {ι : Type u} (hι : Cardinal.mk ι ≤ κ) (f : ι → S) :
    IsGLB (Set.range f) (csum hι f) := (IsCardCompleteBakerSemiring.exists_isGLB f hι).choose_spec
@[scoped simp, grind =] theorem le_csum_iff {ι : Type u} (hι : Cardinal.mk ι ≤ κ) (f : ι → S)
    {c : S} : c ≤ csum hι f ↔ ∀ i, c ≤ f i := by
  rw [isGLB_iff_le_iff.mp (csum_isGLB hι f), mem_lowerBounds, Set.forall_mem_range]
theorem csum_le {ι : Type u} (hι : Cardinal.mk ι ≤ κ) (f : ι → S) (i : ι) : csum hι f ≤ f i :=
  (le_csum_iff hι f).mp le_rfl i
theorem mul_csum {ι : Type u} (a : S) (hι : Cardinal.mk ι ≤ κ) (f : ι → S) :
    a * csum hι f = csum hι (fun i ↦ a * f i) :=
  (IsCardCompleteBakerSemiring.isGLB_mul_left a f hι (csum_isGLB hι f)).unique
    (csum_isGLB hι (fun i ↦ a * f i))
theorem csum_mul {ι : Type u} (hι : Cardinal.mk ι ≤ κ) (f : ι → S) (a : S) :
    csum hι f * a = csum hι (fun i ↦ f i * a) :=
  (IsCardCompleteBakerSemiring.isGLB_mul_right f a hι (csum_isGLB hι f)).unique
    (csum_isGLB hι (fun i ↦ f i * a))
theorem csum_fintype {ι : Type u} [Fintype ι] (hι : Cardinal.mk ι ≤ κ) (f : ι → S) :
    csum hι f = ∑ i, f i :=
  le_antisymm ((le_finset_sum_iff _ _).mpr fun i _ ↦ csum_le hι f i)
    ((le_csum_iff hι f).mpr fun i ↦ finset_sum_le f (Finset.mem_univ i))
theorem csum_sigma {J : Type u} {β : J → Type u} (hJ : Cardinal.mk J ≤ κ)
    (hβ : ∀ j, Cardinal.mk (β j) ≤ κ) (hSigma : Cardinal.mk (Sigma β) ≤ κ) (f : Sigma β → S) :
    csum hJ (fun j ↦ csum (hβ j) (fun i ↦ f ⟨j, i⟩)) = csum hSigma f :=
  le_antisymm
    ((le_csum_iff hSigma f).mpr fun ⟨j, i⟩ ↦ (csum_le hJ _ j).trans (csum_le (hβ j) _ i))
    ((le_csum_iff hJ _).mpr fun j ↦ (le_csum_iff (hβ j) _).mpr fun i ↦ csum_le hSigma f ⟨j, i⟩)
end CardCompleteAPI

instance instIsCardCompleteOfComplete {S : Type v} [Semiring S] [CompleteLattice S]
    [IsCompleteBakerSemiring S] (κ : Cardinal.{u}) : IsCardCompleteBakerSemiring κ S where
  exists_isGLB f _ := ⟨⨅ i, f i, isGLB_iInf⟩
  isGLB_mul_left a f _ hm := by
    rw [hm.unique isGLB_iInf, IsCompleteBakerSemiring.mul_iInf]; exact isGLB_iInf
  isGLB_mul_right f a _ hm := by
    rw [hm.unique isGLB_iInf, IsCompleteBakerSemiring.iInf_mul]; exact isGLB_iInf

@[simp, grind =] theorem csum_eq_iInf {S : Type v} [Semiring S] [CompleteLattice S]
    [IsCompleteBakerSemiring S] {κ : Cardinal.{u}} {ι : Type u} (hι : Cardinal.mk ι ≤ κ)
    (f : ι → S) : csum hι f = ⨅ i, f i := (csum_isGLB hι f).unique isGLB_iInf

private theorem isGLB_range_fintype_sum {S ι : Type*} [Semiring S] [PartialOrder S]
    [IsBakerSemiring S] [Fintype ι] (f : ι → S) : IsGLB (Set.range f) (∑ i, f i) :=
  ⟨by rintro _ ⟨i, rfl⟩; exact finset_sum_le f (Finset.mem_univ i),
    fun _ hc ↦ (le_finset_sum_iff _ _).mpr fun i _ ↦ hc ⟨i, rfl⟩⟩

instance instIsCardCompleteNat {S : Type v} [Semiring S] [PartialOrder S] [IsBakerSemiring S]
    (n : ℕ) : IsCardCompleteBakerSemiring (n : Cardinal.{u}) S where
  exists_isGLB {ι} f hι := by
    have _ : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (hι.trans_lt Cardinal.natCast_lt_aleph0)
    let _ : Fintype ι := Fintype.ofFinite ι; exact ⟨∑ i, f i, isGLB_range_fintype_sum f⟩
  isGLB_mul_left {ι} _ a f hι hm := by
    have _ : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (hι.trans_lt Cardinal.natCast_lt_aleph0)
    let _ : Fintype ι := Fintype.ofFinite ι
    rw [hm.unique (isGLB_range_fintype_sum f), Finset.mul_sum]; exact isGLB_range_fintype_sum _
  isGLB_mul_right {ι} _ f a hι hm := by
    have _ : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (hι.trans_lt Cardinal.natCast_lt_aleph0)
    let _ : Fintype ι := Fintype.ofFinite ι
    rw [hm.unique (isGLB_range_fintype_sum f), Finset.sum_mul]; exact isGLB_range_fintype_sum _

/-- A homomorphism of `κ`-complete Baker semirings preserving `csum`. -/
structure CardCompleteBakerSemiringHom (κ : Cardinal.{u}) (S : Type v) (S' : Type w)
    [Semiring S] [PartialOrder S] [IsCardCompleteBakerSemiring κ S]
    [Semiring S'] [PartialOrder S'] [IsCardCompleteBakerSemiring κ S'] extends S →+* S' where
  map_csum' : ∀ {ι : Type u} (hι : Cardinal.mk ι ≤ κ) (f : ι → S),
    toFun (csum hι f) = csum hι (fun i ↦ toFun (f i))

namespace CardCompleteBakerSemiringHom
section
variable {κ : Cardinal.{u}} {S : Type v} {S' : Type w} {S'' : Type*}
  [Semiring S] [PartialOrder S] [IsCardCompleteBakerSemiring κ S]
  [Semiring S'] [PartialOrder S'] [IsCardCompleteBakerSemiring κ S']
  [Semiring S''] [PartialOrder S''] [IsCardCompleteBakerSemiring κ S'']
instance instFunLike : FunLike (CardCompleteBakerSemiringHom κ S S') S S' where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
instance instRingHomClass : RingHomClass (CardCompleteBakerSemiringHom κ S S') S S' where
  map_mul f := f.map_mul'; map_one f := f.map_one'
  map_add f := f.map_add'; map_zero f := f.map_zero'
@[ext] theorem ext {f g : CardCompleteBakerSemiringHom κ S S'} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] theorem map_csum (φ : CardCompleteBakerSemiringHom κ S S') {ι : Type u}
    (hι : Cardinal.mk ι ≤ κ) (f : ι → S) :
    φ (csum hι f) = csum hι (fun i ↦ φ (f i)) := φ.map_csum' hι f
/-- Composition of `κ`-complete Baker semiring homomorphisms. -/
def comp (g : CardCompleteBakerSemiringHom κ S' S'')
    (f : CardCompleteBakerSemiringHom κ S S') : CardCompleteBakerSemiringHom κ S S'' :=
  ⟨g.toRingHom.comp f.toRingHom, fun hι h ↦ by
    change g (f (csum hι h)) = csum hι (fun i ↦ g (f (h i))); rw [f.map_csum, g.map_csum]⟩
end
/-- Identity `κ`-complete Baker semiring homomorphism. -/
def id (κ : Cardinal.{u}) (S : Type v) [Semiring S] [PartialOrder S]
    [IsCardCompleteBakerSemiring κ S] : CardCompleteBakerSemiringHom κ S S :=
  ⟨RingHom.id S, fun _ _ ↦ rfl⟩
end CardCompleteBakerSemiringHom

/-- Canonical wrapper equipping any `Order.Coframe α` with its complete, commutative, additively
and multiplicatively idempotent Baker semiring structure (`+ = ⊓`, `* = ⊔`, `0 = ⊤`, `1 = ⊥`). -/
def CoframeSemiring (α : Type*) : Type _ := α

namespace CoframeSemiring
/-- Canonical equivalence from `α` to `CoframeSemiring α`. -/
def ofCoframe {α : Type*} : α ≃ CoframeSemiring α := Equiv.refl α
/-- Canonical equivalence from `CoframeSemiring α` to `α`. -/
def toCoframe {α : Type*} : CoframeSemiring α ≃ α := Equiv.refl α
@[simp, grind =] theorem toCoframe_ofCoframe {α : Type*} (x : α) :
    toCoframe (ofCoframe x) = x := rfl
@[simp, grind =] theorem ofCoframe_toCoframe {α : Type*} (x : CoframeSemiring α) :
    ofCoframe (toCoframe x) = x := rfl

section Coframe
variable {α : Type*} [Order.Coframe α]
instance instCompleteLattice : CompleteLattice (CoframeSemiring α) :=
  inferInstanceAs (CompleteLattice α)
instance instCoframe : Order.Coframe (CoframeSemiring α) := inferInstanceAs (Order.Coframe α)
instance instZero : Zero (CoframeSemiring α) := ⟨ofCoframe ⊤⟩
instance instOne : One (CoframeSemiring α) := ⟨ofCoframe ⊥⟩
instance instAdd : Add (CoframeSemiring α) := ⟨fun a b ↦ ofCoframe (toCoframe a ⊓ toCoframe b)⟩
instance instMul : Mul (CoframeSemiring α) := ⟨fun a b ↦ ofCoframe (toCoframe a ⊔ toCoframe b)⟩
instance instCommSemiring : CommSemiring (CoframeSemiring α) where
  add_assoc a b c := inf_assoc (toCoframe a) (toCoframe b) (toCoframe c)
  zero_add a := top_inf_eq (toCoframe a); add_zero a := inf_top_eq (toCoframe a)
  add_comm a b := inf_comm (toCoframe a) (toCoframe b); nsmul := nsmulRec
  mul_assoc a b c := sup_assoc (toCoframe a) (toCoframe b) (toCoframe c)
  one_mul a := bot_sup_eq (toCoframe a); mul_one a := sup_bot_eq (toCoframe a)
  zero_mul a := top_sup_eq (toCoframe a); mul_zero a := sup_top_eq (toCoframe a)
  left_distrib a b c := sup_inf_left (toCoframe a) (toCoframe b) (toCoframe c)
  right_distrib a b c := sup_inf_right (toCoframe a) (toCoframe b) (toCoframe c)
  mul_comm a b := sup_comm (toCoframe a) (toCoframe b); npow := npowRec
@[simp, grind =] theorem toCoframe_zero : toCoframe (0 : CoframeSemiring α) = ⊤ := rfl
@[simp, grind =] theorem toCoframe_one : toCoframe (1 : CoframeSemiring α) = ⊥ := rfl
@[simp, grind =] theorem toCoframe_add (a b : CoframeSemiring α) :
    toCoframe (a + b) = toCoframe a ⊓ toCoframe b := rfl
@[simp, grind =] theorem toCoframe_mul (a b : CoframeSemiring α) :
    toCoframe (a * b) = toCoframe a ⊔ toCoframe b := rfl
@[simp, grind =] theorem ofCoframe_le_ofCoframe {a b : α} :
    ofCoframe a ≤ ofCoframe b ↔ a ≤ b := Iff.rfl
instance instIsCompleteBakerSemiring : IsCompleteBakerSemiring (CoframeSemiring α) where
  add_idem a := inf_idem (toCoframe a)
  le_iff_add_eq_left a b := (inf_eq_left (a := toCoframe a) (b := toCoframe b)).symm
  mul_sInf a s := sup_sInf_eq (α := α) (s := s) (a := toCoframe a)
  sInf_mul s a := by
    change sInf s ⊔ toCoframe a = ⨅ b ∈ s, b ⊔ toCoframe a; rw [sup_comm, sup_sInf_eq]
    exact iInf_congr fun b ↦ iInf_congr fun _ ↦ sup_comm (toCoframe a) b
@[simp, grind =] theorem mul_self (a : CoframeSemiring α) : a * a = a := sup_idem (toCoframe a)
@[simp] theorem one_le (a : CoframeSemiring α) : (1 : CoframeSemiring α) ≤ a :=
  bot_le (a := toCoframe a)
end Coframe
end CoframeSemiring

/-- The closed-topology complete Baker semiring `(Closeds Z, ∩, ∪, Z, ∅)`. -/
abbrev ClosedTopologySemiring (Z : Type*) [TopologicalSpace Z] : Type _ :=
  CoframeSemiring (TopologicalSpace.Closeds Z)
/-- The open-topology complete Baker semiring `(Opens Z, ∪, ∩, ∅, Z)`. -/
abbrev OpenTopologySemiring (Z : Type*) [TopologicalSpace Z] : Type _ :=
  CoframeSemiring (TopologicalSpace.Opens Z)ᵒᵈ

/-- Complement semiring isomorphism `(Closeds Z, ∩, ∪, Z, ∅) ≃+* (Opens Z, ∪, ∩, ∅, Z)`. -/
def closedsComplEquivOpens (Z : Type*) [TopologicalSpace Z] :
    ClosedTopologySemiring Z ≃+* OpenTopologySemiring Z where
  toEquiv := CoframeSemiring.toCoframe.trans <|
    (TopologicalSpace.Closeds.complOrderIso Z).toEquiv.trans CoframeSemiring.ofCoframe
  map_mul' _ _ := by
    apply CoframeSemiring.toCoframe.injective; apply OrderDual.ofDual.injective
    ext; simp [TopologicalSpace.Closeds.compl]
  map_add' _ _ := by
    apply CoframeSemiring.toCoframe.injective; apply OrderDual.ofDual.injective
    ext; simp [TopologicalSpace.Closeds.compl]

theorem mul_eq_sup_of_one_le_of_mul_idem {Γ : Type*} [Semiring Γ] [SemilatticeSup Γ]
    [IsBakerSemiring Γ] (hpos : ∀ x : Γ, 1 ≤ x) (hidem : ∀ x : Γ, x * x = x) (x y : Γ) :
    x * y = x ⊔ y :=
  le_antisymm ((IsBakerSemiring.mul_mono le_sup_left le_sup_right).trans_eq (hidem _))
    (sup_le (by simpa using IsBakerSemiring.mul_le_mul_left' (hpos y) x)
      (by simpa using IsBakerSemiring.mul_le_mul_right' (hpos x) y))

/-- Construct an `Order.Coframe` from any complete, commutative, positive-bounded, multiplicatively
idempotent Baker semiring. -/
noncomputable abbrev coframeOfCompleteMulIdempotent (Γ : Type*) [CommSemiring Γ]
    [CompleteLattice Γ] [IsCompleteBakerSemiring Γ] (hpos : ∀ x : Γ, 1 ≤ x)
    (hidem : ∀ x : Γ, x * x = x) : Order.Coframe Γ :=
  Order.Coframe.ofMinimalAxioms
    { iInf_sup_le_sup_sInf a s := by
        simp_rw [← mul_eq_sup_of_one_le_of_mul_idem hpos hidem]
        exact (IsCompleteBakerSemiring.mul_sInf a s).ge }

/-! ### 3. Canonical examples: tropical semirings, Boolean semiring, and monoid powersets -/

instance instIsBakerSemiringMinTropicalWithTop {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] : IsBakerSemiring (MinTropical (WithTop Γ)) :=
  { add_idem := IdempotentSemiring.add_idem
    le_iff_add_eq_left := IdempotentSemiring.le_iff_add_eq_left }
instance instIsBakerSemiringMaxTropicalDualWithBot {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] : IsBakerSemiring (MaxTropical (WithBot Γ))ᵒᵈ :=
  { add_idem := IdempotentSemiring.add_idem
    le_iff_add_eq_left := IdempotentSemiring.le_iff_add_eq_left }

theorem minTropical_coe_lt_coe_iff {a b : ℝ} :
    MinTropical.trop (a : WithTop ℝ) < MinTropical.trop (b : WithTop ℝ) ↔ a < b :=
  (MinTropical.withTopOrderIso (Γ := ℝ)).lt_iff_lt.trans WithTop.coe_lt_coe
theorem maxTropical_dual_coe_lt_coe_iff {a b : ℝ} :
    OrderDual.toDual (MaxTropical.trop (a : WithBot ℝ)) <
      OrderDual.toDual (MaxTropical.trop (b : WithBot ℝ)) ↔ b < a :=
  (MaxTropical.withBotDualOrderIso (Γ := ℝ)).lt_iff_lt.trans WithBot.coe_lt_coe

/-- Negation semiring isomorphism `x ↦ -x` between `MaxTropical (WithBot ℝ)` and
`MinTropical (WithTop ℝ)`. -/
noncomputable abbrev maxPlusEquivMinPlus :
    MaxTropical (WithBot ℝ) ≃+* MinTropical (WithTop ℝ) := MaxTropical.negRingEquivMinTropical

/-- The `(max, ×)` tropical semiring on `[0, ∞)` (`ℝ≥0`), with Baker order `a ≤ b ↔ b.val ≤ a.val`.
-/
@[ext] structure MaxMulNNReal where
  /-- Underlying nonnegative real value in `ℝ≥0`. -/
  val : ℝ≥0

namespace MaxMulNNReal
instance instZero : Zero MaxMulNNReal := ⟨⟨0⟩⟩
instance instOne : One MaxMulNNReal := ⟨⟨1⟩⟩
instance instAdd : Add MaxMulNNReal := ⟨fun a b ↦ ⟨max a.val b.val⟩⟩
instance instMul : Mul MaxMulNNReal := ⟨fun a b ↦ ⟨a.val * b.val⟩⟩
@[simp, grind =] theorem val_zero : (0 : MaxMulNNReal).val = 0 := rfl
@[simp, grind =] theorem val_one : (1 : MaxMulNNReal).val = 1 := rfl
@[simp, grind =] theorem val_add (a b : MaxMulNNReal) : (a + b).val = max a.val b.val := rfl
@[simp, grind =] theorem val_mul (a b : MaxMulNNReal) : (a * b).val = a.val * b.val := rfl
instance instCommSemiring : CommSemiring MaxMulNNReal where
  add_assoc a b c := MaxMulNNReal.ext (max_assoc a.val b.val c.val)
  zero_add _ := MaxMulNNReal.ext (max_eq_right zero_le)
  add_zero _ := MaxMulNNReal.ext (max_eq_left zero_le)
  add_comm a b := MaxMulNNReal.ext (max_comm a.val b.val); nsmul := nsmulRec
  mul_assoc a b c := MaxMulNNReal.ext (mul_assoc a.val b.val c.val)
  one_mul a := MaxMulNNReal.ext (one_mul a.val); mul_one a := MaxMulNNReal.ext (mul_one a.val)
  zero_mul a := MaxMulNNReal.ext (zero_mul a.val); mul_zero a := MaxMulNNReal.ext (mul_zero a.val)
  left_distrib _ _ _ := MaxMulNNReal.ext <|
    Monotone.map_max fun _ _ h ↦ mul_le_mul_of_nonneg_left h zero_le
  right_distrib _ _ _ := MaxMulNNReal.ext <|
    Monotone.map_max fun _ _ h ↦ mul_le_mul_of_nonneg_right h zero_le
  mul_comm a b := MaxMulNNReal.ext (mul_comm a.val b.val); npow := npowRec
noncomputable instance instLinearOrder : LinearOrder MaxMulNNReal where
  le a b := b.val ≤ a.val; lt a b := b.val < a.val; le_refl a := le_refl a.val
  le_trans _ _ _ hab hbc := le_trans hbc hab; lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ hab hba := MaxMulNNReal.ext (le_antisymm hba hab)
  le_total a b := le_total b.val a.val; toDecidableLE := Classical.decRel _
@[simp, grind =] theorem le_iff_val_ge {a b : MaxMulNNReal} : a ≤ b ↔ b.val ≤ a.val := Iff.rfl
@[simp, grind =] theorem lt_iff_val_gt {a b : MaxMulNNReal} : a < b ↔ b.val < a.val := Iff.rfl
instance instIsBakerSemiring : IsBakerSemiring MaxMulNNReal where
  add_idem a := MaxMulNNReal.ext (max_self a.val)
  le_iff_add_eq_left a b := by rw [le_iff_val_ge, MaxMulNNReal.ext_iff, val_add, max_eq_left_iff]
end MaxMulNNReal

/-- Exponential semiring isomorphism `x ↦ e^x` (`-∞ ↦ 0`) between `MaxTropical (WithBot ℝ)` and
`MaxMulNNReal`. -/
noncomputable def maxPlusEquivMaxMul : MaxTropical (WithBot ℝ) ≃+* MaxMulNNReal where
  toFun x := match MaxTropical.untrop x with
    | ⊥ => 0 | (r : ℝ) => ⟨⟨Real.exp r, (Real.exp_pos r).le⟩⟩
  invFun y := if y.val = 0 then 0 else MaxTropical.trop (Real.log (y.val : ℝ) : WithBot ℝ)
  left_inv x := by
    apply MaxTropical.untrop_injective
    cases hx : MaxTropical.untrop x with
    | bot => simp [hx]
    | coe r =>
      dsimp only; rw [hx]; split_ifs with h0
      · exact False.elim ((Real.exp_pos r).ne' (congrArg Subtype.val h0))
      · simp only [MaxTropical.untrop_trop, WithBot.coe_inj]; exact Real.log_exp r
  right_inv y := by
    apply MaxMulNNReal.ext; by_cases hy : y.val = 0
    · simp [hy]
    · simp only [hy, ↓reduceIte, MaxTropical.untrop_trop]
      exact Subtype.ext (Real.exp_log (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy)))
  map_mul' x y := by
    apply MaxMulNNReal.ext
    cases hx : MaxTropical.untrop x with
    | bot => simp [hx]
    | coe r =>
      cases hy : MaxTropical.untrop y with
      | bot => simp [hx, hy]
      | coe s =>
        simp only [MaxTropical.untrop_mul, hx, hy, ← WithBot.coe_add, MaxMulNNReal.val_mul]
        exact Subtype.ext (Real.exp_add r s)
  map_add' x y := by
    apply MaxMulNNReal.ext
    cases hx : MaxTropical.untrop x with
    | bot => cases hy : MaxTropical.untrop y with
      | bot => simp [MaxTropical.untrop_add, hx, hy]
      | coe s => simp [MaxTropical.untrop_add, hx, hy]; rfl
    | coe r => cases hy : MaxTropical.untrop y with
      | bot => simp [MaxTropical.untrop_add, hx, hy]; rfl
      | coe s =>
        rw [MaxTropical.untrop_add, hx, hy, ← WithBot.coe_max]
        exact Subtype.ext Real.exp_monotone.map_max

@[simp, grind =] theorem maxPlusEquivMaxMul_apply_coe (r : ℝ) :
    (maxPlusEquivMaxMul (MaxTropical.trop (r : WithBot ℝ))).val =
      ⟨Real.exp r, (Real.exp_pos r).le⟩ := rfl
@[simp] theorem maxPlusEquivMaxMul_zero : maxPlusEquivMaxMul 0 = 0 := rfl

/-- The Boolean idempotent semiring `𝔹 = ({⊥, ⊤}, ∨, ∧, ⊥, ⊤)`, ordered by `a ≤ b ↔ (a ∨ b) = a`
so logical true `1` (`tt`) lies strictly below logical false `0` (`ff`). -/
@[ext] structure BoolSemiring where
  /-- Underlying Boolean truth value (`false` is `0`, `true` is `1`). -/
  val : Bool
  deriving DecidableEq

namespace BoolSemiring
/-- Additive identity `0` (`false`) of `BoolSemiring`. -/
def ff : BoolSemiring := ⟨false⟩
/-- Multiplicative identity `1` (`true`) of `BoolSemiring`. -/
def tt : BoolSemiring := ⟨true⟩
instance instZero : Zero BoolSemiring := ⟨ff⟩
instance instOne : One BoolSemiring := ⟨tt⟩
instance instAdd : Add BoolSemiring := ⟨fun a b ↦ ⟨a.val || b.val⟩⟩
instance instMul : Mul BoolSemiring := ⟨fun a b ↦ ⟨a.val && b.val⟩⟩
@[simp, grind =] theorem val_zero : (0 : BoolSemiring).val = false := rfl
@[simp, grind =] theorem val_one : (1 : BoolSemiring).val = true := rfl
@[simp, grind =] theorem val_add (a b : BoolSemiring) : (a + b).val = (a.val || b.val) := rfl
@[simp, grind =] theorem val_mul (a b : BoolSemiring) : (a * b).val = (a.val && b.val) := rfl
/-- Canonical equivalence between `BoolSemiring` and `Bool`. -/
def equivBool : BoolSemiring ≃ Bool := ⟨val, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
instance instFintype : Fintype BoolSemiring := Fintype.ofEquiv Bool equivBool.symm
@[simp] theorem card_eq_two : Fintype.card BoolSemiring = 2 :=
  (Fintype.card_congr equivBool).trans Fintype.card_bool
instance instCommSemiring : CommSemiring BoolSemiring where
  add_assoc a b c := BoolSemiring.ext (Bool.or_assoc a.val b.val c.val)
  zero_add a := BoolSemiring.ext (Bool.false_or a.val)
  add_zero a := BoolSemiring.ext (Bool.or_false a.val)
  add_comm a b := BoolSemiring.ext (Bool.or_comm a.val b.val); nsmul := nsmulRec
  mul_assoc a b c := BoolSemiring.ext (Bool.and_assoc a.val b.val c.val)
  one_mul a := BoolSemiring.ext (Bool.true_and a.val)
  mul_one a := BoolSemiring.ext (Bool.and_true a.val)
  zero_mul a := BoolSemiring.ext (Bool.false_and a.val)
  mul_zero a := BoolSemiring.ext (Bool.and_false a.val)
  left_distrib a b c := BoolSemiring.ext (Bool.and_or_distrib_left a.val b.val c.val)
  right_distrib a b c := BoolSemiring.ext (Bool.and_or_distrib_right a.val b.val c.val)
  mul_comm a b := BoolSemiring.ext (Bool.and_comm a.val b.val); npow := npowRec
instance instNontrivial : Nontrivial BoolSemiring := ⟨⟨1, 0, by decide⟩⟩
instance instLinearOrder : LinearOrder BoolSemiring where
  le a b := (a.val || b.val) = a.val
  lt a b := (a.val || b.val) = a.val ∧ a ≠ b
  le_refl a := Bool.or_self a.val
  le_trans _ _ _ := by decide +revert
  lt_iff_le_not_ge _ _ := by decide +revert
  le_antisymm _ _ := by decide +revert
  le_total _ _ := by decide +revert
  toDecidableLE a b := inferInstanceAs (Decidable ((a.val || b.val) = a.val))
instance instIsBakerSemiring : IsBakerSemiring BoolSemiring where
  add_idem a := BoolSemiring.ext (Bool.or_self a.val)
  le_iff_add_eq_left _ _ := by decide +revert
theorem one_lt_zero : (1 : BoolSemiring) < 0 := by decide
@[simp] theorem one_le (a : BoolSemiring) : (1 : BoolSemiring) ≤ a := by decide +revert

noncomputable instance instCompleteLattice : CompleteLattice BoolSemiring where
  __ := instLinearOrder.toLattice
  top := 0; le_top := IsBakerSemiring.le_zero; bot := 1; bot_le := one_le
  sSup s := by classical exact if (0 : BoolSemiring) ∈ s then 0 else 1
  sInf s := by classical exact if (1 : BoolSemiring) ∈ s then 1 else 0
  isLUB_sSup s := by
    classical refine ⟨fun ⟨b⟩ ha ↦ ?_, fun c hc ↦ ?_⟩
    · split_ifs with h0
      exacts [IsBakerSemiring.le_zero _, by cases b; exacts [False.elim (h0 ha), le_rfl]]
    · split_ifs with h0; exacts [hc h0, one_le c]
  isGLB_sInf s := by
    classical refine ⟨fun ⟨b⟩ ha ↦ ?_, fun c hc ↦ ?_⟩
    · split_ifs with h1
      exacts [one_le _, by cases b; exacts [le_rfl, False.elim (h1 ha)]]
    · split_ifs with h1; exacts [hc h1, IsBakerSemiring.le_zero c]

private theorem mul_sInf_aux (a : BoolSemiring) (s : Set BoolSemiring) :
    a * sInf s = ⨅ x ∈ s, a * x := by
  rcases a with ⟨_ | _⟩
  · exact le_antisymm
      (le_iInf₂ fun x _ ↦ by change (0 : BoolSemiring) ≤ (0 : BoolSemiring) * x; rw [zero_mul])
      (IsBakerSemiring.le_zero _)
  · change (1 : BoolSemiring) * sInf s = ⨅ x ∈ s, (1 : BoolSemiring) * x
    simp only [one_mul]; exact sInf_eq_iInf

instance instIsCompleteBakerSemiring : IsCompleteBakerSemiring BoolSemiring where
  mul_sInf := mul_sInf_aux
  sInf_mul s a := by
    rw [mul_comm, mul_sInf_aux]; exact iInf_congr fun b ↦ iInf_congr fun _ ↦ mul_comm a b
end BoolSemiring

/-- Canonical semiring homomorphism from `BoolSemiring` into any additively idempotent semiring. -/
def boolSemiringHom (S : Type*) [Semiring S] [IsAddIdempotentSemiring S] : BoolSemiring →+* S where
  toFun b := if b.val then 1 else 0
  map_one' := rfl; map_zero' := rfl
  map_mul' a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> simp
  map_add' a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> simp
@[simp, grind =] theorem boolSemiringHom_apply {S : Type*} [Semiring S] [IsAddIdempotentSemiring S]
    (b : BoolSemiring) : boolSemiringHom S b = if b.val then 1 else 0 := rfl
theorem boolSemiringHom_unique {S : Type*} [Semiring S] [IsAddIdempotentSemiring S]
    (φ : BoolSemiring →+* S) : φ = boolSemiringHom S := by
  ext ⟨_ | _⟩; exacts [φ.map_zero, φ.map_one]

/-- Canonical `BoolSemiring`-algebra structure on any additively idempotent semiring `S`. -/
@[instance_reducible]
def boolSemiringAlgebra (S : Type*) [Semiring S] [IsAddIdempotentSemiring S] :
    Algebra BoolSemiring S where
  algebraMap := boolSemiringHom S
  commutes' b s := by rcases b with ⟨_ | _⟩ <;> simp
  smul b s := boolSemiringHom S b * s
  smul_def' _ _ := rfl

theorem isAddIdempotentSemiring_iff_nonempty_algebra (S : Type*) [Semiring S] :
    IsAddIdempotentSemiring S ↔ Nonempty (Algebra BoolSemiring S) := by
  refine ⟨fun _ ↦ ⟨boolSemiringAlgebra S⟩, fun ⟨alg⟩ ↦ ?_⟩
  rw [isAddIdempotentSemiring_iff_one_add_one_eq_one]
  let φ : BoolSemiring →+* S := alg.algebraMap
  have h11 : (1 : BoolSemiring) + 1 = 1 := IsAddIdempotentSemiring.add_self 1
  rw [← φ.map_one, ← φ.map_add, h11]

/-- `BoolSemiring` is the unique additively idempotent semiring of cardinality `2`. -/
noncomputable def ringEquivBoolSemiringOfCardTwo {S : Type*} [Semiring S]
    [IsAddIdempotentSemiring S] [Fintype S] (hcard : Fintype.card S = 2) :
    BoolSemiring ≃+* S :=
  RingEquiv.ofBijective (boolSemiringHom S) <| by
    have _ : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have h01 : (0 : S) ≠ 1 := zero_ne_one
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun ⟨a⟩ ⟨b⟩ hab ↦ ?_, by rw [BoolSemiring.card_eq_two, hcard]⟩
    cases a <;> cases b; exacts [rfl, False.elim (h01 hab), False.elim (h01 hab.symm), rfl]

/-- Wrap `A : Set M` into the Baker-ordered monoid powerset semiring `(SetSemiring M)ᵒᵈ`. -/
def powersetSemiringOfSet (M : Type*) (A : Set M) : (SetSemiring M)ᵒᵈ :=
  OrderDual.toDual (SetSemiring.ofSet A)
/-- Extract the underlying subset `Set M` from `(SetSemiring M)ᵒᵈ`. -/
def powersetSemiringToSet {M : Type*} (x : (SetSemiring M)ᵒᵈ) : Set M :=
  (OrderDual.ofDual x).toSet
@[simp, grind =] theorem powersetSemiringToSet_ofSet {M : Type*} (A : Set M) :
    powersetSemiringToSet (powersetSemiringOfSet M A) = A := rfl
@[simp, grind =] theorem powersetSemiringOfSet_toSet {M : Type*} (x : (SetSemiring M)ᵒᵈ) :
    powersetSemiringOfSet M (powersetSemiringToSet x) = x := rfl
@[simp] theorem powersetSemiringToSet_mul {M : Type*} [Mul M] (x y : (SetSemiring M)ᵒᵈ) :
    powersetSemiringToSet (x * y) = powersetSemiringToSet x * powersetSemiringToSet y := rfl
@[simp, grind =] theorem powersetSemiringOfSet_le_iff {M : Type*} {A B : Set M} :
    powersetSemiringOfSet M A ≤ powersetSemiringOfSet M B ↔ B ⊆ A := Iff.rfl

/-- `(SetSemiring M)ᵒᵈ` is totally ordered if and only if `Subsingleton M`. -/
theorem isTotal_setSemiring_iff_subsingleton (M : Type*) [Monoid M] :
    Std.Total (α := (SetSemiring M)ᵒᵈ) (· ≤ ·) ↔ Subsingleton M := by
  refine ⟨fun htot ↦ ⟨fun a b ↦ ?_⟩, fun _ ↦ ⟨fun x y ↦ ?_⟩⟩
  · have h1 : ∀ m : M, m = 1 := fun m ↦ by
      rcases htot.total (powersetSemiringOfSet M {1}) (powersetSemiringOfSet M {m}) with h | h
      exacts [Set.singleton_subset_singleton.mp h, (Set.singleton_subset_singleton.mp h).symm]
    exact (h1 a).trans (h1 b).symm
  · change powersetSemiringToSet y ⊆ powersetSemiringToSet x ∨
      powersetSemiringToSet x ⊆ powersetSemiringToSet y
    by_cases hx : (1 : M) ∈ powersetSemiringToSet x
    · exact Or.inl fun m _ ↦ by simpa [Subsingleton.elim m 1] using hx
    · exact Or.inr fun m hm ↦ False.elim (hx (by simpa [Subsingleton.elim m 1] using hm))

theorem isTotal_setSemiring_iff_univ_eq_singleton_one (M : Type*) [Monoid M] :
    Std.Total (α := (SetSemiring M)ᵒᵈ) (· ≤ ·) ↔ (Set.univ : Set M) = {(1 : M)} := by
  rw [isTotal_setSemiring_iff_subsingleton]
  refine ⟨fun _ ↦ Set.ext fun m ↦ by simp [Subsingleton.elim m 1], fun huniv ↦ ⟨fun a b ↦ ?_⟩⟩
  have ha : a ∈ ({(1 : M)} : Set M) := huniv ▸ Set.mem_univ a
  have hb : b ∈ ({(1 : M)} : Set M) := huniv ▸ Set.mem_univ b; simp_all

private theorem powersetSemiringToSet_sInf {M : Type*} (s : Set (SetSemiring M)ᵒᵈ) :
    powersetSemiringToSet (sInf s) = ⋃ b ∈ s, powersetSemiringToSet b :=
  Set.Subset.antisymm
    (by rw [← powersetSemiringOfSet_le_iff, powersetSemiringOfSet_toSet]
        exact le_sInf fun b hb ↦ powersetSemiringOfSet_le_iff.mpr
          (Set.subset_biUnion_of_mem (u := powersetSemiringToSet) hb))
    (Set.iUnion₂_subset fun _ hb ↦ sInf_le hb)

private theorem powersetSemiringToSet_biInf {M α : Type*} (s : Set α) (f : α → (SetSemiring M)ᵒᵈ) :
    powersetSemiringToSet (⨅ b ∈ s, f b) = ⋃ b ∈ s, powersetSemiringToSet (f b) :=
  Set.Subset.antisymm
    (by rw [← powersetSemiringOfSet_le_iff, powersetSemiringOfSet_toSet]
        exact le_iInf₂ fun b hb ↦ powersetSemiringOfSet_le_iff.mpr
          (Set.subset_biUnion_of_mem (u := fun x ↦ powersetSemiringToSet (f x)) hb))
    (Set.iUnion₂_subset fun b hb ↦ (iInf₂_le b hb : (⨅ x ∈ s, f x) ≤ f b))

instance instIsCompleteBakerSemiringSetSemiringDual {M : Type*} [Monoid M] :
    IsCompleteBakerSemiring (SetSemiring M)ᵒᵈ where
  mul_sInf a s := Function.LeftInverse.injective powersetSemiringOfSet_toSet <| by
    rw [powersetSemiringToSet_mul, powersetSemiringToSet_sInf, powersetSemiringToSet_biInf,
      Set.mul_iUnion₂]; rfl
  sInf_mul s a := Function.LeftInverse.injective powersetSemiringOfSet_toSet <| by
    rw [powersetSemiringToSet_mul, powersetSemiringToSet_sInf, powersetSemiringToSet_biInf,
      Set.iUnion₂_mul]; rfl

/-! ### 4. Congruences, noncommutative expressions `S⟨X⟩`, and polynomial semirings `S[X]` -/

/-- A semiring congruence `c : RingCon S` viewed as a subsemiring of `S × S`. -/
def ringConSubsemiring {S : Type*} [Semiring S] (c : RingCon S) : Subsemiring (S × S) where
  carrier := {p : S × S | c p.1 p.2}
  mul_mem' ha hb := c.mul ha hb; one_mem' := c.refl 1
  add_mem' ha hb := c.add ha hb; zero_mem' := c.refl 0
@[simp, grind =] theorem mem_ringConSubsemiring_iff {S : Type*} [Semiring S] (c : RingCon S)
    {p : S × S} : p ∈ ringConSubsemiring c ↔ c p.1 p.2 := Iff.rfl
/-- Construct a semiring congruence `RingCon S` from an equivalence subsemiring of `S × S`. -/
def ringConOfSubsemiring {S : Type*} [Semiring S] (C : Subsemiring (S × S))
    (heq : Equivalence fun a b : S ↦ (a, b) ∈ C) : RingCon S :=
  { r := fun a b ↦ (a, b) ∈ C, iseqv := heq
    add' := fun ha hb ↦ C.add_mem ha hb, mul' := fun ha hb ↦ C.mul_mem ha hb }

namespace FreeExprImpl
/-- Raw formal semiring syntax trees generated by scalars in `S` and variables in `X`. -/
inductive PreExpr (S : Type u) (X : Type v) : Type (max u v)
  | zero | one | scalar (s : S) | var (x : X) | add (a b : PreExpr S X) | mul (a b : PreExpr S X)
/-- Semiring congruence relation on `PreExpr S X` imposing unital semiring and scalar laws. -/
inductive PreExprRel (S : Type u) [Semiring S] (X : Type v) : PreExpr S X → PreExpr S X → Prop
  | refl (a) : PreExprRel S X a a
  | symm {a b} : PreExprRel S X a b → PreExprRel S X b a
  | trans {a b c} : PreExprRel S X a b → PreExprRel S X b c → PreExprRel S X a c
  | add_congr {a₁ a₂ b₁ b₂} :
      PreExprRel S X a₁ a₂ → PreExprRel S X b₁ b₂ → PreExprRel S X (.add a₁ b₁) (.add a₂ b₂)
  | mul_congr {a₁ a₂ b₁ b₂} :
      PreExprRel S X a₁ a₂ → PreExprRel S X b₁ b₂ → PreExprRel S X (.mul a₁ b₁) (.mul a₂ b₂)
  | add_assoc (a b c) : PreExprRel S X (.add (.add a b) c) (.add a (.add b c))
  | zero_add (a) : PreExprRel S X (.add .zero a) a
  | add_zero (a) : PreExprRel S X (.add a .zero) a
  | add_comm (a b) : PreExprRel S X (.add a b) (.add b a)
  | mul_assoc (a b c) : PreExprRel S X (.mul (.mul a b) c) (.mul a (.mul b c))
  | one_mul (a) : PreExprRel S X (.mul .one a) a
  | mul_one (a) : PreExprRel S X (.mul a .one) a
  | left_distrib (a b c) : PreExprRel S X (.mul a (.add b c)) (.add (.mul a b) (.mul a c))
  | right_distrib (a b c) : PreExprRel S X (.mul (.add a b) c) (.add (.mul a c) (.mul b c))
  | zero_mul (a) : PreExprRel S X (.mul .zero a) .zero
  | mul_zero (a) : PreExprRel S X (.mul a .zero) .zero
  | scalar_zero : PreExprRel S X (.scalar 0) .zero
  | scalar_one : PreExprRel S X (.scalar 1) .one
  | scalar_add (r s : S) : PreExprRel S X (.scalar (r + s)) (.add (.scalar r) (.scalar s))
  | scalar_mul (r s : S) : PreExprRel S X (.scalar (r * s)) (.mul (.scalar r) (.scalar s))
/-- Setoid on `PreExpr S X` induced by `PreExprRel S X`. -/
def preExprSetoid (S : Type u) [Semiring S] (X : Type v) : Setoid (PreExpr S X) :=
  ⟨PreExprRel S X, ⟨PreExprRel.refl, PreExprRel.symm, PreExprRel.trans⟩⟩
end FreeExprImpl

/-- The noncommutative polynomial (free expression) semiring `S⟨X⟩` over `S` and `X`. -/
def FreeExprSemiring (S : Type u) [Semiring S] (X : Type v) : Type (max u v) :=
  Quotient (FreeExprImpl.preExprSetoid S X)

namespace FreeExprSemiring
open FreeExprImpl
variable {S : Type u} [Semiring S] {X : Type v}
instance instZero : Zero (FreeExprSemiring S X) := ⟨⟦.zero⟧⟩
instance instOne : One (FreeExprSemiring S X) := ⟨⟦.one⟧⟩
instance instAdd : Add (FreeExprSemiring S X) :=
  ⟨Quotient.map₂ PreExpr.add fun _ _ h₁ _ _ h₂ ↦ PreExprRel.add_congr h₁ h₂⟩
instance instMul : Mul (FreeExprSemiring S X) :=
  ⟨Quotient.map₂ PreExpr.mul fun _ _ h₁ _ _ h₂ ↦ PreExprRel.mul_congr h₁ h₂⟩
instance instSemiring : Semiring (FreeExprSemiring S X) where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z ↦
    Quotient.sound (PreExprRel.add_assoc x y z)
  zero_add a := Quotient.inductionOn a fun x ↦ Quotient.sound (PreExprRel.zero_add x)
  add_zero a := Quotient.inductionOn a fun x ↦ Quotient.sound (PreExprRel.add_zero x)
  add_comm a b := Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound (PreExprRel.add_comm x y)
  nsmul := nsmulRec
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z ↦
    Quotient.sound (PreExprRel.mul_assoc x y z)
  one_mul a := Quotient.inductionOn a fun x ↦ Quotient.sound (PreExprRel.one_mul x)
  mul_one a := Quotient.inductionOn a fun x ↦ Quotient.sound (PreExprRel.mul_one x)
  zero_mul a := Quotient.inductionOn a fun x ↦ Quotient.sound (PreExprRel.zero_mul x)
  mul_zero a := Quotient.inductionOn a fun x ↦ Quotient.sound (PreExprRel.mul_zero x)
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z ↦
    Quotient.sound (PreExprRel.left_distrib x y z)
  right_distrib a b c := Quotient.inductionOn₃ a b c fun x y z ↦
    Quotient.sound (PreExprRel.right_distrib x y z)
  npow := npowRec
/-- Canonical semiring homomorphism embedding scalars `S` into `FreeExprSemiring S X`. -/
def ofScalar : S →+* FreeExprSemiring S X :=
  { toFun := fun s ↦ ⟦.scalar s⟧, map_one' := Quotient.sound PreExprRel.scalar_one
    map_mul' := fun r s ↦ Quotient.sound (PreExprRel.scalar_mul r s)
    map_zero' := Quotient.sound PreExprRel.scalar_zero
    map_add' := fun r s ↦ Quotient.sound (PreExprRel.scalar_add r s) }
/-- Canonical generator map embedding variables `X` into `FreeExprSemiring S X`. -/
def ofVar (x : X) : FreeExprSemiring S X := ⟦.var x⟧
/-- Recursive evaluator on `PreExpr S X` induced by `f : S →+* T` and `g : X → T`. -/
def preExprEval {T : Type w} [Semiring T] (f : S →+* T) (g : X → T) : PreExpr S X → T
  | .zero => 0 | .one => 1 | .scalar s => f s | .var x => g x
  | .add a b => preExprEval f g a + preExprEval f g b
  | .mul a b => preExprEval f g a * preExprEval f g b
theorem preExprEval_respects {T : Type w} [Semiring T] (f : S →+* T) (g : X → T)
    {a b : PreExpr S X} (h : PreExprRel S X a b) : preExprEval f g a = preExprEval f g b := by
  induction h with
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | _ => simp [preExprEval, add_assoc, add_comm, mul_assoc, mul_add, add_mul, *]
/-- Universal evaluation homomorphism `FreeExprSemiring S X →+* T` lifting `f` and `g`. -/
def lift {T : Type w} [Semiring T] (f : S →+* T) (g : X → T) : FreeExprSemiring S X →+* T where
  toFun := Quotient.lift (preExprEval f g) fun _ _ ↦ preExprEval_respects f g
  map_one' := rfl; map_zero' := rfl
  map_mul' a b := Quotient.inductionOn₂ a b fun _ _ ↦ rfl
  map_add' a b := Quotient.inductionOn₂ a b fun _ _ ↦ rfl
@[simp, grind =] theorem lift_ofScalar {T : Type w} [Semiring T] (f : S →+* T) (g : X → T)
    (s : S) : lift f g (ofScalar s) = f s := rfl
@[simp, grind =] theorem lift_ofVar {T : Type w} [Semiring T] (f : S →+* T) (g : X → T)
    (x : X) : lift f g (ofVar x) = g x := rfl
theorem induction_on {motive : FreeExprSemiring S X → Prop}
    (z : FreeExprSemiring S X) (scalar : ∀ s : S, motive (ofScalar s))
    (var : ∀ x : X, motive (ofVar x)) (add : ∀ a b, motive a → motive b → motive (a + b))
    (mul : ∀ a b, motive a → motive b → motive (a * b)) : motive z := by
  refine Quotient.inductionOn z fun e ↦ ?_
  induction e with
  | zero =>
    have h0 : (⟦PreExpr.zero⟧ : FreeExprSemiring S X) = ofScalar 0 := ofScalar.map_zero.symm
    exact h0 ▸ scalar 0
  | one =>
    have h1 : (⟦PreExpr.one⟧ : FreeExprSemiring S X) = ofScalar 1 := ofScalar.map_one.symm
    exact h1 ▸ scalar 1
  | scalar s => exact scalar s
  | var x => exact var x
  | add a b iha ihb => exact add ⟦a⟧ ⟦b⟧ iha ihb
  | mul a b iha ihb => exact mul ⟦a⟧ ⟦b⟧ iha ihb
theorem hom_ext {T : Type w} [Semiring T] {φ₁ φ₂ : FreeExprSemiring S X →+* T}
    (hs : ∀ s : S, φ₁ (ofScalar s) = φ₂ (ofScalar s))
    (hv : ∀ x : X, φ₁ (ofVar x) = φ₂ (ofVar x)) : φ₁ = φ₂ := by
  ext z; induction z using induction_on with
  | scalar s => exact hs s
  | var x => exact hv x
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | mul _ _ h₁ h₂ => simp [h₁, h₂]
end FreeExprSemiring

private noncomputable def doubleMinTropicalHom :
    MinTropical (WithTop ℝ) →+* MinTropical (WithTop ℝ) where
  toFun x := match MinTropical.untrop x with
    | ⊤ => 0 | (r : ℝ) => MinTropical.trop ((2 * r : ℝ) : WithTop ℝ)
  map_one' := by change MinTropical.trop ((2 * (0 : ℝ) : ℝ) : WithTop ℝ) = 1; simp
  map_mul' x y := by
    cases hx : MinTropical.untrop x with
    | top => simp [MinTropical.untrop_mul, hx]
    | coe r =>
      cases hy : MinTropical.untrop y with
      | top => simp [MinTropical.untrop_mul, hx, hy]
      | coe s =>
        simp only [MinTropical.untrop_mul, hx, hy, ← WithTop.coe_add]
        apply MinTropical.untrop_injective
        simp only [MinTropical.untrop_mul, MinTropical.untrop_trop, ← WithTop.coe_add,
          WithTop.coe_inj]; ring
  map_zero' := rfl
  map_add' x y := by
    apply MinTropical.untrop_injective
    cases hx : MinTropical.untrop x with
    | top => cases hy : MinTropical.untrop y <;> simp [MinTropical.untrop_add, hx, hy]
    | coe r =>
      cases hy : MinTropical.untrop y with
      | top => simp [MinTropical.untrop_add, hx, hy]
      | coe s =>
        simp only [MinTropical.untrop_add, hx, hy, ← WithTop.coe_min, MinTropical.untrop_trop,
          WithTop.coe_inj]
        exact mul_min_of_nonneg r s (by norm_num)

private noncomputable def twistedDiagTropicalHom :
    MinTropical (WithTop ℝ) →+* Matrix Bool Bool (MinTropical (WithTop ℝ)) where
  toFun s := Matrix.of fun i j ↦
    match i, j with | false, false => s | true, true => doubleMinTropicalHom s | _, _ => 0
  map_one' := by ext i j; cases i <;> cases j <;> simp [doubleMinTropicalHom.map_one]
  map_mul' _ _ := by ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply, map_mul]
  map_zero' := by ext i j; cases i <;> cases j <;> simp [doubleMinTropicalHom.map_zero]
  map_add' _ _ := by ext i j; cases i <;> cases j <;> simp [map_add]

/-- Concrete witness in `𝕋⟨x, y⟩` that `12 * x ≠ x * 12`. -/
theorem twelve_mul_var_ne_var_mul_twelve :
    FreeExprSemiring.ofScalar (MinTropical.trop ((12 : ℝ) : WithTop ℝ)) *
        FreeExprSemiring.ofVar false ≠
      FreeExprSemiring.ofVar false *
        FreeExprSemiring.ofScalar (MinTropical.trop ((12 : ℝ) : WithTop ℝ)) := by
  intro h
  let Xmat : Matrix Bool Bool (MinTropical (WithTop ℝ)) :=
    Matrix.of fun i j ↦ if i = false ∧ j = true then 1 else 0
  let ev := FreeExprSemiring.lift twistedDiagTropicalHom (fun _ : Bool ↦ Xmat)
  have hev := congrArg (fun M ↦ ev M false true) h
  suffices ((12 : ℝ) : WithTop ℝ) = (((2 : ℝ) * 12 : ℝ) : WithTop ℝ) by
    have h12 : (12 : ℝ) = 2 * 12 := WithTop.coe_inj.mp this; norm_num at h12
  simpa [ev, Xmat, twistedDiagTropicalHom, Matrix.mul_apply, doubleMinTropicalHom] using hev

/-- Concrete witness in `𝕋⟨x, y⟩` that `x * y ≠ y * x`. -/
theorem var_mul_var_ne_comm :
    (FreeExprSemiring.ofVar false : FreeExprSemiring (MinTropical (WithTop ℝ)) Bool) *
        FreeExprSemiring.ofVar true ≠
      FreeExprSemiring.ofVar true * FreeExprSemiring.ofVar false := by
  intro h
  let g : Bool → Matrix Bool Bool (MinTropical (WithTop ℝ)) := fun b ↦
    if b then Matrix.of (fun i j ↦ if i = false ∧ j = true then 1 else 0)
    else Matrix.of (fun i j ↦ if i = false ∧ j = false then 1 else 0)
  have hev := congrArg (fun M ↦ FreeExprSemiring.lift twistedDiagTropicalHom g M false true) h
  simp [g, Matrix.mul_apply] at hev

/-- Generating relations for `S[X]`: variables commute with each other and with scalars. -/
inductive PolySemiringRel (S : Type u) [Semiring S] (X : Type v) :
    FreeExprSemiring S X → FreeExprSemiring S X → Prop
  | var_comm (x y : X) : PolySemiringRel S X
      (FreeExprSemiring.ofVar x * FreeExprSemiring.ofVar y)
      (FreeExprSemiring.ofVar y * FreeExprSemiring.ofVar x)
  | scalar_comm (s : S) (x : X) : PolySemiringRel S X
      (FreeExprSemiring.ofScalar s * FreeExprSemiring.ofVar x)
      (FreeExprSemiring.ofVar x * FreeExprSemiring.ofScalar s)

/-- Semiring congruence on `FreeExprSemiring S X` generated by `PolySemiringRel S X`. -/
def polySemiringCongruence (S : Type u) [Semiring S] (X : Type v) :
    RingCon (FreeExprSemiring S X) := ringConGen (PolySemiringRel S X)

/-- The polynomial semiring `S[X]` over a (possibly noncommutative) semiring `S` and `X`. -/
def PolySemiring (S : Type u) [Semiring S] (X : Type v) : Type (max u v) :=
  (polySemiringCongruence S X).Quotient

namespace PolySemiring
section Semiring
variable {S : Type u} [Semiring S] {X : Type v}
instance instSemiring : Semiring (PolySemiring S X) :=
  inferInstanceAs (Semiring (polySemiringCongruence S X).Quotient)
/-- Canonical quotient homomorphism `FreeExprSemiring S X →+* PolySemiring S X`. -/
def mkHom : FreeExprSemiring S X →+* PolySemiring S X := (polySemiringCongruence S X).mk'
/-- Canonical semiring homomorphism embedding scalars `S` into `PolySemiring S X`. -/
def ofScalar : S →+* PolySemiring S X := mkHom.comp FreeExprSemiring.ofScalar
/-- Canonical generator map embedding variables `X` into `PolySemiring S X`. -/
def ofVar (x : X) : PolySemiring S X := mkHom (FreeExprSemiring.ofVar x)
theorem var_mul_var_comm (x y : X) : (ofVar x : PolySemiring S X) * ofVar y = ofVar y * ofVar x :=
  (polySemiringCongruence S X).eq.mpr (RingCon.le_ringConGen _ _ (PolySemiringRel.var_comm x y))
theorem scalar_mul_var_comm (s : S) (x : X) :
    (ofScalar s : PolySemiring S X) * ofVar x = ofVar x * ofScalar s :=
  (polySemiringCongruence S X).eq.mpr (RingCon.le_ringConGen _ _ (PolySemiringRel.scalar_comm s x))
theorem induction_on {motive : PolySemiring S X → Prop} (p : PolySemiring S X)
    (scalar : ∀ s : S, motive (ofScalar s)) (var : ∀ x : X, motive (ofVar x))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (mul : ∀ a b, motive a → motive b → motive (a * b)) : motive p := by
  obtain ⟨z, rfl⟩ := (polySemiringCongruence S X).mk'_surjective p
  induction z using FreeExprSemiring.induction_on with
  | scalar s => exact scalar s
  | var x => exact var x
  | add a b iha ihb => exact add (mkHom a) (mkHom b) iha ihb
  | mul a b iha ihb => exact mul (mkHom a) (mkHom b) iha ihb
/-- Universal evaluation homomorphism `PolySemiring S X →+* T` lifting commuting data `(f, g)`. -/
def lift {T : Type w} [Semiring T] (f : S →+* T) (g : X → T)
    (hvv : ∀ x y : X, g x * g y = g y * g x)
    (hsv : ∀ (s : S) (x : X), f s * g x = g x * f s) : PolySemiring S X →+* T :=
  (polySemiringCongruence S X).lift (FreeExprSemiring.lift f g) <| by
    dsimp only [polySemiringCongruence]; rw [RingCon.ringConGen_le]
    rintro _ _ (⟨x, y⟩ | ⟨s, x⟩) <;> simp [RingCon.ker_apply, hvv, hsv]
@[simp, grind =] theorem lift_ofScalar {T : Type w} [Semiring T] (f : S →+* T) (g : X → T)
    (hvv : ∀ x y : X, g x * g y = g y * g x) (hsv : ∀ (s : S) (x : X), f s * g x = g x * f s)
    (s : S) : lift f g hvv hsv (ofScalar s) = f s := rfl
@[simp, grind =] theorem lift_ofVar {T : Type w} [Semiring T] (f : S →+* T) (g : X → T)
    (hvv : ∀ x y : X, g x * g y = g y * g x) (hsv : ∀ (s : S) (x : X), f s * g x = g x * f s)
    (x : X) : lift f g hvv hsv (ofVar x) = g x := rfl
theorem hom_ext {T : Type w} [Semiring T] {φ₁ φ₂ : PolySemiring S X →+* T}
    (hs : ∀ s : S, φ₁ (ofScalar s) = φ₂ (ofScalar s))
    (hv : ∀ x : X, φ₁ (ofVar x) = φ₂ (ofVar x)) : φ₁ = φ₂ := by
  ext p; induction p using induction_on with
  | scalar s => exact hs s
  | var x => exact hv x
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | mul _ _ h₁ h₂ => simp [h₁, h₂]
theorem ofVar_mul_comm (x : X) (p : PolySemiring S X) : ofVar x * p = p * ofVar x := by
  induction p using induction_on with
  | scalar s => exact (scalar_mul_var_comm s x).symm
  | var y => exact var_mul_var_comm x y
  | add _ _ iha ihb => rw [mul_add, add_mul, iha, ihb]
  | mul _ _ iha ihb => rw [← mul_assoc, iha, mul_assoc, ihb, ← mul_assoc]
end Semiring

section CommSemiring
variable {S : Type u} [CommSemiring S] {X : Type v}
private theorem ofScalar_mul_comm (s : S) (p : PolySemiring S X) :
    ofScalar s * p = p * ofScalar s := by
  induction p using induction_on with
  | scalar r => rw [← map_mul, mul_comm s r, map_mul]
  | var x => exact scalar_mul_var_comm s x
  | add _ _ iha ihb => rw [mul_add, add_mul, iha, ihb]
  | mul _ _ iha ihb => rw [← mul_assoc, iha, mul_assoc, ihb, ← mul_assoc]
instance instCommSemiring : CommSemiring (PolySemiring S X) where
  mul_comm a b := by
    induction a using induction_on with
    | scalar s => exact ofScalar_mul_comm s b
    | var x => exact ofVar_mul_comm x b
    | add _ _ ihp ihq => rw [add_mul, mul_add, ihp, ihq]
    | mul _ _ ihp ihq => rw [mul_assoc, ihq, ← mul_assoc, ihp, mul_assoc]
end CommSemiring
end PolySemiring

/-- When `S` is commutative, `PolySemiring S X ≃+* MvPolynomial X S`. -/
noncomputable def polySemiringEquivMvPolynomial (S : Type u) [CommSemiring S] (X : Type v) :
    PolySemiring S X ≃+* MvPolynomial X S :=
  RingEquiv.ofRingHom
    (PolySemiring.lift MvPolynomial.C MvPolynomial.X
      (fun _ _ ↦ mul_comm _ _) (fun _ _ ↦ mul_comm _ _))
    (MvPolynomial.eval₂Hom PolySemiring.ofScalar PolySemiring.ofVar)
    (MvPolynomial.ringHom_ext' (by ext s; simp) (fun x ↦ by simp))
    (PolySemiring.hom_ext (fun s ↦ by simp) (fun x ↦ by simp))
@[simp, grind =] theorem polySemiringEquivMvPolynomial_ofScalar {S : Type u} [CommSemiring S]
    {X : Type v} (s : S) :
    polySemiringEquivMvPolynomial S X (PolySemiring.ofScalar s) = MvPolynomial.C s := rfl
@[simp, grind =] theorem polySemiringEquivMvPolynomial_ofVar {S : Type u} [CommSemiring S]
    {X : Type v} (x : X) :
    polySemiringEquivMvPolynomial S X (PolySemiring.ofVar x) = MvPolynomial.X x := rfl

instance instIsAddIdempotentFreeExprSemiring {Γ : Type u} [Semiring Γ]
    [IsAddIdempotentSemiring Γ] (X : Type v) : IsAddIdempotentSemiring (FreeExprSemiring Γ X) := by
  rw [isAddIdempotentSemiring_iff_one_add_one_eq_one, ← FreeExprSemiring.ofScalar.map_one,
    ← map_add, IsAddIdempotentSemiring.add_self]
instance instIsAddIdempotentPolySemiring {Γ : Type u} [Semiring Γ]
    [IsAddIdempotentSemiring Γ] (X : Type v) : IsAddIdempotentSemiring (PolySemiring Γ X) := by
  rw [isAddIdempotentSemiring_iff_one_add_one_eq_one, ← PolySemiring.ofScalar.map_one,
    ← map_add, IsAddIdempotentSemiring.add_self]
instance instIsAddIdempotentRingConSubsemiring {Γ : Type*} [Semiring Γ]
    [IsAddIdempotentSemiring Γ] (c : RingCon Γ) :
    IsAddIdempotentSemiring (ringConSubsemiring c) := by
  rw [isAddIdempotentSemiring_iff_one_add_one_eq_one]
  ext <;> exact IsAddIdempotentSemiring.add_self 1

theorem idempotent_constructions (Γ : Type u) [Semiring Γ] [IsAddIdempotentSemiring Γ]
    (X : Type v) (c : RingCon Γ) :
    IsAddIdempotentSemiring (FreeExprSemiring Γ X) ∧
      IsAddIdempotentSemiring (PolySemiring Γ X) ∧
      IsAddIdempotentSemiring (ringConSubsemiring c) ∧
      IsAddIdempotentSemiring c.Quotient :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-! ### 5. Generalized semiring valuations -/

/-- A generalized semiring valuation from a (possibly noncommutative) unital ring `R` to a Baker
semiring `Γ` (`a ≤ b ↔ a + b = a`). -/
structure SemiringValuation (R Γ : Type*) [Ring R] [Semiring Γ] [PartialOrder Γ]
    [IsBakerSemiring Γ] where
  /-- Underlying valuation map `R → Γ`. -/
  toFun : R → Γ
  map_zero' : toFun 0 = 0
  map_one' : toFun 1 = 1
  map_mul' : ∀ a b : R, toFun (a * b) = toFun a * toFun b
  map_add_ge' : ∀ a b : R, toFun a + toFun b ≤ toFun (a + b)
  map_neg_one' : toFun (-1) = 1

namespace SemiringValuation
section Basic
variable {R R' Γ Γ' : Type*} [Ring R] [Ring R']
  [Semiring Γ] [PartialOrder Γ] [IsBakerSemiring Γ]
  [Semiring Γ'] [PartialOrder Γ'] [IsBakerSemiring Γ']
instance instFunLike : FunLike (SemiringValuation R Γ) R Γ where
  coe ν := ν.toFun
  coe_injective ν₁ ν₂ h := by cases ν₁; cases ν₂; congr
@[simp] theorem coe_mk (f : R → Γ) (h0 h1 hm ha hn) :
    ⇑(SemiringValuation.mk f h0 h1 hm ha hn) = f := rfl
instance instMonoidWithZeroHomClass : MonoidWithZeroHomClass (SemiringValuation R Γ) R Γ where
  map_mul ν := ν.map_mul'; map_one ν := ν.map_one'; map_zero ν := ν.map_zero'
@[ext] theorem ext {ν₁ ν₂ : SemiringValuation R Γ} (h : ∀ r : R, ν₁ r = ν₂ r) : ν₁ = ν₂ :=
  DFunLike.ext ν₁ ν₂ h
@[simp, grind =] theorem map_zero (ν : SemiringValuation R Γ) : ν 0 = 0 := ν.map_zero'
@[simp, grind =] theorem map_one (ν : SemiringValuation R Γ) : ν 1 = 1 := ν.map_one'
@[simp, grind =] theorem map_mul (ν : SemiringValuation R Γ) (a b : R) :
    ν (a * b) = ν a * ν b := ν.map_mul' a b
theorem map_add_ge (ν : SemiringValuation R Γ) (a b : R) : ν a + ν b ≤ ν (a + b) :=
  ν.map_add_ge' a b
@[grind =] theorem map_neg_one (ν : SemiringValuation R Γ) : ν (-1) = 1 := ν.map_neg_one'
@[simp, grind =] theorem map_neg (ν : SemiringValuation R Γ) (a : R) : ν (-a) = ν a := by
  have ha : -a = (-1 : R) * a := by simp
  rw [ha, map_mul, map_neg_one, one_mul]
theorem map_sub_ge (ν : SemiringValuation R Γ) (a b : R) : ν a + ν b ≤ ν (a - b) := by
  rw [sub_eq_add_neg]; simpa [map_neg] using ν.map_add_ge a (-b)
theorem map_finset_sum_ge {ι : Type*} (ν : SemiringValuation R Γ) (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, ν (f i)) ≤ ν (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (IsBakerSemiring.add_mono le_rfl ih).trans (ν.map_add_ge (f a) (∑ i ∈ s, f i))
theorem superadditivity_iff_add_eq (f : R → Γ) (a b : R) :
    f a + f b ≤ f (a + b) ↔ f (a + b) + f a + f b = f a + f b := by
  rw [IsBakerSemiring.le_iff_add_eq_left, add_comm (f a + f b) (f (a + b)), ← add_assoc]
/-- Pushforward of a `SemiringValuation` along `φ : Γ →+* Γ'`. -/
def comp (φ : Γ →+* Γ') (ν : SemiringValuation R Γ) : SemiringValuation R Γ' :=
  ⟨fun r ↦ φ (ν r), by simp, by simp, fun a b ↦ by simp,
    fun a b ↦ by rw [← map_add]; exact ringHom_monotone φ (ν.map_add_ge a b), by simp⟩
@[simp, grind =] theorem comp_apply (φ : Γ →+* Γ') (ν : SemiringValuation R Γ) (r : R) :
    ν.comp φ r = φ (ν r) := rfl
/-- Pullback of a `SemiringValuation` along `f : R' →+* R`. -/
def comap (ν : SemiringValuation R Γ) (f : R' →+* R) : SemiringValuation R' Γ :=
  ⟨fun r ↦ ν (f r), by simp, by simp, fun a b ↦ by simp,
    fun a b ↦ by rw [map_add]; exact ν.map_add_ge (f a) (f b), by simp⟩
@[simp, grind =] theorem comap_apply (ν : SemiringValuation R Γ) (f : R' →+* R) (r : R') :
    ν.comap f r = ν (f r) := rfl
/-- Pairwise infimum identity (left): `ν (a + b) + ν a = ν a + ν b`. -/
theorem map_add_add_left (ν : SemiringValuation R Γ) (a b : R) :
    ν (a + b) + ν a = ν a + ν b := by
  refine le_antisymm (IsBakerSemiring.le_add (IsBakerSemiring.add_le_right _ _) ?_)
    (IsBakerSemiring.le_add (ν.map_add_ge a b) (IsBakerSemiring.add_le_left _ _))
  have hb : b = (a + b) + (-a) := by abel
  calc
    ν (a + b) + ν a = ν (a + b) + ν (-a) := by rw [map_neg]
    _ ≤ ν ((a + b) + (-a)) := ν.map_add_ge (a + b) (-a)
    _ = ν b := by rw [← hb]
/-- Pairwise infimum identity (right): `ν (a + b) + ν b = ν a + ν b`. -/
theorem map_add_add_right (ν : SemiringValuation R Γ) (a b : R) :
    ν (a + b) + ν b = ν a + ν b := by rw [add_comm a b, map_add_add_left, add_comm (ν b) (ν a)]
theorem map_sub_add_right (ν : SemiringValuation R Γ) (a b : R) :
    ν (a - b) + ν b = ν a + ν b := by simpa [sub_eq_add_neg] using ν.map_add_add_right a (-b)
theorem map_sub_add_eq_add_neg (ν : SemiringValuation R Γ) (a b : R) :
    ν (a - b) + ν b = ν a + ν (-b) := by rw [map_sub_add_right, map_neg]
end Basic

section LinearOrder
variable {R Γ : Type*} [Ring R] [Semiring Γ] [LinearOrder Γ] [IsBakerSemiring Γ]
/-- Generalized Krull ultrametric equality: when `Γ` is linearly ordered and `ν a ≠ ν b`,
`ν (a + b) = min (ν a) (ν b)`. -/
theorem map_add_eq_min_of_ne (ν : SemiringValuation R Γ) {a b : R} (hne : ν a ≠ ν b) :
    ν (a + b) = min (ν a) (ν b) := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hsum : min (ν (a + b)) (ν b) = ν a := by
      rw [← IsBakerSemiring.add_eq_min, ν.map_add_add_right, IsBakerSemiring.add_eq_min,
        min_eq_left hab.le]
    have hlt : ν (a + b) < ν b := by
      by_contra! hge; rw [min_eq_right hge] at hsum; exact hab.ne hsum.symm
    rw [min_eq_left hab.le, ← hsum, min_eq_left hlt.le]
  · have hsum : min (ν (a + b)) (ν a) = ν b := by
      rw [← IsBakerSemiring.add_eq_min, ν.map_add_add_left, IsBakerSemiring.add_eq_min,
        min_eq_right hba.le]
    have hlt : ν (a + b) < ν a := by
      by_contra! hge; rw [min_eq_right hge] at hsum; exact hba.ne hsum.symm
    rw [min_eq_right hba.le, ← hsum, min_eq_left hlt.le]
end LinearOrder
end SemiringValuation

theorem superadditive_iff_meet_of_sum {R Γ : Type*} [Ring R] [Semiring Γ] [PartialOrder Γ]
    [IsBakerSemiring Γ] {f : R → Γ} (hneg : ∀ a : R, f (-a) = f a) :
    (∀ a b : R, f a + f b ≤ f (a + b)) ↔ (∀ a b : R, f (a + b) + f a = f a + f b) := by
  refine ⟨fun hsup a b ↦ le_antisymm ?_
      (IsBakerSemiring.le_add (hsup a b) (IsBakerSemiring.add_le_left _ _)),
    fun hmeet a b ↦ hmeet a b ▸ IsBakerSemiring.add_le_left (f (a + b)) (f a)⟩
  refine IsBakerSemiring.le_add (IsBakerSemiring.add_le_right _ _) ?_
  have hb : b = (a + b) + (-a) := by abel
  calc
    f (a + b) + f a = f (a + b) + f (-a) := by rw [hneg]
    _ ≤ f ((a + b) + (-a)) := hsup (a + b) (-a)
    _ = f b := by rw [← hb]

/-! ### 6. The `p`-adic valuation and the rational `\mathrm{gcd}` semiring valuation -/

/-- The `p`-adic generalized valuation `ℚ → MinTropical (WithTop ℤ)`. -/
noncomputable def padicSemiringValuation (p : ℕ) [Fact p.Prime] :
    SemiringValuation ℚ (MinTropical (WithTop ℤ)) where
  toFun q := if q = 0 then 0 else MinTropical.trop (padicValRat p q : WithTop ℤ)
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by
    rcases eq_or_ne a 0 with rfl | ha; · simp
    rcases eq_or_ne b 0 with rfl | hb; · simp
    simp only [mul_ne_zero ha hb, ↓reduceIte, ha, hb, padicValRat.mul ha hb]
    exact MinTropical.untrop_injective (by simp [← WithTop.coe_add])
  map_add_ge' a b := by
    rcases eq_or_ne (a + b) 0 with hab | hab; · simp [hab]
    rcases eq_or_ne a 0 with rfl | ha; · simp
    rcases eq_or_ne b 0 with rfl | hb; · simp
    simp only [ha, ↓reduceIte, hb, hab]
    exact MinTropical.withTopOrderIso.monotone
      (WithTop.coe_le_coe.mpr (padicValRat.min_le_padicValRat_add (p := p) hab))
  map_neg_one' := by simp

@[grind =] theorem padicSemiringValuation_zero (p : ℕ) [Fact p.Prime] :
    padicSemiringValuation p 0 = 0 := by simp [padicSemiringValuation]
@[simp, grind =] theorem padicSemiringValuation_of_ne_zero (p : ℕ) [Fact p.Prime] {q : ℚ}
    (hq : q ≠ 0) : padicSemiringValuation p q = MinTropical.trop (padicValRat p q : WithTop ℤ) := by
  simp [padicSemiringValuation, hq]

theorem padicSemiringValuation_zpow_mul_div (p : ℕ) [Fact p.Prime] (n : ℤ) {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    padicSemiringValuation p ((p : ℚ) ^ n * ((a : ℚ) / (b : ℚ))) =
      MinTropical.trop (n : WithTop ℤ) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hqa : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ ha (h ▸ dvd_zero _)
  have hqb : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ hb (h ▸ dvd_zero _)
  have hqab : (a : ℚ) / (b : ℚ) ≠ 0 := div_ne_zero hqa hqb
  have hprod : (p : ℚ) ^ n * ((a : ℚ) / (b : ℚ)) ≠ 0 := mul_ne_zero (zpow_ne_zero n hp0) hqab
  rw [padicSemiringValuation_of_ne_zero p hprod, padicValRat.mul (zpow_ne_zero n hp0) hqab,
    padicValRat.zpow, padicValRat.self hp.one_lt, mul_one, padicValRat.div hqa hqb,
    padicValRat.of_int, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd ha,
    padicValInt.eq_zero_of_not_dvd hb]; simp

/-- Rational greatest common divisor on `ℚ≥0`:
`\mathrm{gcd}(a / b, c / d) = \mathrm{gcd}(a d, c b) / (b d)`. -/
def nnratGcd (x y : ℚ≥0) : ℚ≥0 :=
  NNRat.divNat (Nat.gcd (x.num * y.den) (y.num * x.den)) (x.den * y.den)

theorem nnratGcd_divNat (a : ℕ) {b : ℕ} (hb : b ≠ 0) (c : ℕ) {d : ℕ} (hd : d ≠ 0) :
    nnratGcd (NNRat.divNat a b) (NNRat.divNat c d) =
      NNRat.divNat (Nat.gcd (a * d) (c * b)) (b * d) := by
  set x := NNRat.divNat a b; set y := NNRat.divNat c d
  have hx : x.num * b = a * x.den := (NNRat.divNat_inj x.den_ne_zero hb).mp x.num_divNat_den
  have hy : y.num * d = c * y.den := (NNRat.divNat_inj y.den_ne_zero hd).mp y.num_divNat_den
  rw [nnratGcd, NNRat.divNat_inj (mul_ne_zero x.den_ne_zero y.den_ne_zero) (mul_ne_zero hb hd)]
  calc
    Nat.gcd (x.num * y.den) (y.num * x.den) * (b * d)
      = Nat.gcd ((x.num * b) * (y.den * d)) ((y.num * d) * (x.den * b)) := by
          rw [← Nat.gcd_mul_right]; congr 1 <;> ring
    _ = Nat.gcd ((a * d) * (x.den * y.den)) ((c * b) * (x.den * y.den)) := by
          rw [hx, hy]; congr 1 <;> ring
    _ = Nat.gcd (a * d) (c * b) * (x.den * y.den) := Nat.gcd_mul_right _ _ _

@[simp, grind =] theorem nnratGcd_zero_left (x : ℚ≥0) : nnratGcd 0 x = x := by simp [nnratGcd]
@[simp, grind =] theorem nnratGcd_zero_right (x : ℚ≥0) : nnratGcd x 0 = x := by simp [nnratGcd]
theorem nnratGcd_comm (x y : ℚ≥0) : nnratGcd x y = nnratGcd y x := by
  rw [nnratGcd, nnratGcd, Nat.gcd_comm, mul_comm x.den y.den]
@[simp, grind =] theorem nnratGcd_self (x : ℚ≥0) : nnratGcd x x = x := by
  rw [← x.num_divNat_den, nnratGcd_divNat x.num x.den_ne_zero x.num x.den_ne_zero,
    Nat.gcd_self, NNRat.divNat_mul_right x.den_ne_zero, x.num_divNat_den]

theorem nnratGcd_assoc (x y z : ℚ≥0) :
    nnratGcd (nnratGcd x y) z = nnratGcd x (nnratGcd y z) := by
  have hx := x.den_ne_zero; have hy := y.den_ne_zero; have hz := z.den_ne_zero
  conv_lhs => rw [← x.num_divNat_den, ← y.num_divNat_den, ← z.num_divNat_den,
    nnratGcd_divNat x.num hx y.num hy, nnratGcd_divNat _ (mul_ne_zero hx hy) z.num hz]
  conv_rhs => rw [← x.num_divNat_den, ← y.num_divNat_den, ← z.num_divNat_den,
    nnratGcd_divNat y.num hy z.num hz, nnratGcd_divNat x.num hx _ (mul_ne_zero hy hz)]
  rw [← Nat.gcd_mul_right (x.num * y.den), ← Nat.gcd_mul_right (y.num * z.den),
    mul_assoc x.den y.den z.den]
  apply congrArg (NNRat.divNat · (x.den * (y.den * z.den)))
  rw [Nat.gcd_assoc]; congr 1
  · ring
  · congr 1 <;> ring

theorem mul_nnratGcd (x y z : ℚ≥0) : x * nnratGcd y z = nnratGcd (x * y) (x * z) := by
  have hx := x.den_ne_zero; have hy := y.den_ne_zero; have hz := z.den_ne_zero
  conv_lhs => rw [← x.num_divNat_den, ← y.num_divNat_den, ← z.num_divNat_den,
    nnratGcd_divNat y.num hy z.num hz, NNRat.divNat_mul_divNat]
  conv_rhs => rw [← x.num_divNat_den, ← y.num_divNat_den, ← z.num_divNat_den,
    NNRat.divNat_mul_divNat, NNRat.divNat_mul_divNat,
    nnratGcd_divNat _ (mul_ne_zero hx hy) _ (mul_ne_zero hx hz)]
  have hnum : Nat.gcd (x.num * y.num * (x.den * z.den)) (x.num * z.num * (x.den * y.den)) =
      x.den * (x.num * Nat.gcd (y.num * z.den) (z.num * y.den)) := by
    rw [show x.num * y.num * (x.den * z.den) = (x.den * x.num) * (y.num * z.den) by ring,
      show x.num * z.num * (x.den * y.den) = (x.den * x.num) * (z.num * y.den) by ring,
      Nat.gcd_mul_left]; ring
  have hden : x.den * y.den * (x.den * z.den) = x.den * (x.den * (y.den * z.den)) := by ring
  rw [hnum, hden, NNRat.divNat_mul_left hx]

/-- The commutative Baker semiring `(ℚ≥0, \mathrm{gcd}, *, 0, 1)` on nonnegative rationals. -/
@[ext] structure NNRatGcdSemiring where
  /-- Underlying nonnegative rational value in `ℚ≥0`. -/
  val : ℚ≥0
  deriving DecidableEq

namespace NNRatGcdSemiring
instance instZero : Zero NNRatGcdSemiring := ⟨⟨0⟩⟩
instance instOne : One NNRatGcdSemiring := ⟨⟨1⟩⟩
instance instAdd : Add NNRatGcdSemiring := ⟨fun a b ↦ ⟨nnratGcd a.val b.val⟩⟩
instance instMul : Mul NNRatGcdSemiring := ⟨fun a b ↦ ⟨a.val * b.val⟩⟩
@[simp, grind =] theorem val_zero : (0 : NNRatGcdSemiring).val = 0 := rfl
@[simp, grind =] theorem val_one : (1 : NNRatGcdSemiring).val = 1 := rfl
@[simp, grind =] theorem val_add (a b : NNRatGcdSemiring) :
    (a + b).val = nnratGcd a.val b.val := rfl
@[simp, grind =] theorem val_mul (a b : NNRatGcdSemiring) : (a * b).val = a.val * b.val := rfl
instance instCommSemiring : CommSemiring NNRatGcdSemiring where
  add_assoc a b c := NNRatGcdSemiring.ext (nnratGcd_assoc a.val b.val c.val)
  zero_add a := NNRatGcdSemiring.ext (nnratGcd_zero_left a.val)
  add_zero a := NNRatGcdSemiring.ext (nnratGcd_zero_right a.val)
  add_comm a b := NNRatGcdSemiring.ext (nnratGcd_comm a.val b.val); nsmul := nsmulRec
  mul_assoc a b c := NNRatGcdSemiring.ext (mul_assoc a.val b.val c.val)
  one_mul _ := NNRatGcdSemiring.ext (one_mul _); mul_one _ := NNRatGcdSemiring.ext (mul_one _)
  zero_mul _ := NNRatGcdSemiring.ext (zero_mul _); mul_zero _ := NNRatGcdSemiring.ext (mul_zero _)
  left_distrib a b c := NNRatGcdSemiring.ext (mul_nnratGcd a.val b.val c.val)
  right_distrib a b c := NNRatGcdSemiring.ext <| by
    rw [val_mul, val_add, mul_comm, mul_nnratGcd, val_add, val_mul, val_mul, mul_comm c.val a.val,
      mul_comm c.val b.val]
  mul_comm a b := NNRatGcdSemiring.ext (mul_comm a.val b.val); npow := npowRec
instance instPartialOrder : PartialOrder NNRatGcdSemiring where
  le a b := nnratGcd a.val b.val = a.val; le_refl a := nnratGcd_self a.val
  le_trans a b c hab hbc := by
    change nnratGcd a.val b.val = a.val at hab; change nnratGcd b.val c.val = b.val at hbc
    rw [← hab, nnratGcd_assoc, hbc]
  le_antisymm a b hab hba := by
    change nnratGcd a.val b.val = a.val at hab; change nnratGcd b.val a.val = b.val at hba
    exact NNRatGcdSemiring.ext (by rw [← hab, nnratGcd_comm, hba])
instance instIsBakerSemiring : IsBakerSemiring NNRatGcdSemiring where
  add_idem a := NNRatGcdSemiring.ext (nnratGcd_self a.val)
  le_iff_add_eq_left _ _ := NNRatGcdSemiring.ext_iff.symm
end NNRatGcdSemiring

private theorem nnabs_divInt (n : ℤ) (d : ℕ) :
    Rat.nnabs (Rat.divInt n d) = NNRat.divNat n.natAbs d := by
  apply NNRat.ext; rw [Rat.coe_nnabs, NNRat.coe_divNat, Rat.divInt_eq_div, Rat.divInt_eq_div,
    abs_div, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg d)]

private theorem nnabs_eq_divNat (q : ℚ) : Rat.nnabs q = NNRat.divNat q.num.natAbs q.den := by
  conv_lhs => rw [← q.num_divInt_den]
  exact nnabs_divInt q.num q.den

/-- Generalized semiring valuation `ℚ → NNRatGcdSemiring` sending `q : ℚ` to `|q|`. -/
def ratAbsGcdValuation : SemiringValuation ℚ NNRatGcdSemiring where
  toFun q := ⟨Rat.nnabs q⟩
  map_zero' := NNRatGcdSemiring.ext (NNRat.ext (by simp [Rat.coe_nnabs]))
  map_one' := NNRatGcdSemiring.ext (NNRat.ext (by simp [Rat.coe_nnabs]))
  map_mul' a b := NNRatGcdSemiring.ext (NNRat.ext (by simp [Rat.coe_nnabs, abs_mul]))
  map_neg_one' := NNRatGcdSemiring.ext (NNRat.ext (by simp [Rat.coe_nnabs]))
  map_add_ge' a b := by
    change nnratGcd (nnratGcd (Rat.nnabs a) (Rat.nnabs b)) (Rat.nnabs (a + b)) =
      nnratGcd (Rat.nnabs a) (Rat.nnabs b)
    have hsum : Rat.nnabs (a + b) =
        NNRat.divNat (a.num * b.den + a.den * b.num).natAbs (a.den * b.den) := by
      rw [Rat.add_num_den, ← Nat.cast_mul]; exact nnabs_divInt _ _
    have ha := a.den_nz; have hb := b.den_nz; have hD : a.den * b.den ≠ 0 := mul_ne_zero ha hb
    rw [nnabs_eq_divNat a, nnabs_eq_divNat b, hsum,
      nnratGcd_divNat a.num.natAbs ha b.num.natAbs hb, nnratGcd_divNat _ hD _ hD]
    set g := Nat.gcd (a.num.natAbs * b.den) (b.num.natAbs * a.den)
    set m := (a.num * (b.den : ℤ) + (a.den : ℤ) * b.num).natAbs
    have hdvd : g ∣ m := by
      rw [← Int.ofNat_dvd_left]
      have h1 : (g : ℤ) ∣ a.num * (b.den : ℤ) := by
        rw [← Int.dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
        exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
      have h2 : (g : ℤ) ∣ (a.den : ℤ) * b.num := by
        rw [mul_comm, ← Int.dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
        exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
      exact dvd_add h1 h2
    rw [Nat.gcd_mul_right, Nat.gcd_eq_left hdvd, NNRat.divNat_mul_right hD]

/-- Euclidean invariance of rational `\mathrm{gcd}` on absolute values for arbitrary `a b : ℚ`. -/
theorem nnratGcd_nnabs_sub_eq (a b : ℚ) :
    nnratGcd (Rat.nnabs (a - b)) (Rat.nnabs b) = nnratGcd (Rat.nnabs a) (Rat.nnabs b) :=
  congrArg NNRatGcdSemiring.val (ratAbsGcdValuation.map_sub_add_right a b)

/-- Euclidean invariance of rational `\mathrm{gcd}` for `a b : ℚ≥0` with `b ≤ a`. -/
theorem nnratGcd_eq_nnratGcd_sub {a b : ℚ≥0} (hba : b ≤ a) :
    nnratGcd a b = nnratGcd (a - b) b := by
  have h := nnratGcd_nnabs_sub_eq (a : ℚ) (b : ℚ)
  have ha : Rat.nnabs (a : ℚ) = a := NNRat.ext (by simp [Rat.coe_nnabs])
  have hb : Rat.nnabs (b : ℚ) = b := NNRat.ext (by simp [Rat.coe_nnabs])
  have hab : Rat.nnabs ((a : ℚ) - (b : ℚ)) = a - b :=
    NNRat.ext (by simp [Rat.coe_nnabs, NNRat.coe_sub hba,
      abs_of_nonneg (sub_nonneg.mpr (NNRat.coe_le_coe.mpr hba))])
  rw [ha, hb, hab] at h; exact h.symm

end Papers.arxiv_2404_10937
