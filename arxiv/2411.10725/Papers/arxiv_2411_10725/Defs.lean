module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Nasehpour, "Covering conditions for
   ideals in semirings", arXiv:2411.10725, https://arxiv.org/abs/2411.10725, DOI:
   https://doi.org/10.1142/s0219498826502555. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Algebra.Semiring.BourneQuotient
public import PaperLib.Algebra.Semiring.TwoSidedPrime
public import PaperLib.RingTheory.Submodule.TwoAbsorbing
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Shared Definitions for Covering Conditions for Ideals in Semirings

This file defines the shared algebraic structures and predicates used across the formalization of
Peyman Nasehpour's paper *"Covering conditions for ideals in semirings"* (`arXiv:2411.10725`), built
on canonical `Mathlib` and `PaperLib` carriers (`Distrib`, `NonUnitalNonAssocSemiring`,
`NonAssocSemiring`, `Semiring`, `CommSemiring`, `NoZeroDivisors`, `IsZeroSumFree`, `Ideal`,
`Ideal.IsSubtractive`, `Ideal.IsTwoSidedPrime`, `Ideal.IsTwoAbsorbing`, `TwoSidedPrimeSpectrum`,
`Submodule.colon`).

## Main declarations

* `RingoidWithZero`, `IsAddMedial`, `IsMulIdempotent`, `IsComplementedRingoid`: ringoid properties.
* `RingoidLeftIdeal`, `RingoidRightIdeal`, `RingoidIdeal`: left, right, and two-sided ideals of a
  ringoid, together with `RingoidIdeal.span`, `RingoidIdeal.principal`, subtractivity predicates,
  and `RingoidIdeal.IsPrime`.
* `IsLeftAustere`, `IsRightAustere`: austerity properties for ringoids with zero (paired with
  canonical `NoZeroDivisors` and `IsZeroSumFree`).
* `IsSubtractiveSemiring`, `IsSemiprimeIdeal`, `IsTSemiprime`, `IsCompactlyPacked`,
  `IsWeakGaussian`, `IsPrincipalIdealSemiring`: ideal-theoretic classes for semirings (paired with
  canonical `Ideal.IsTwoAbsorbing`).
* `IsModuleAnnihilatorIdeal`, `AccOnMAnnihilators`, `DccOnMAnnihilators`, `zeroDivisors`,
  `classicalAss`, `HasVeryFewZeroDivisors`, `HasPropertyA`, `HasFewZeroDivisors`,
  `IsSemilocal`, `IsKaschSemiring`: zero-divisor and annihilator definitions for semimodules and
  commutative semirings.

## Source correspondence

* `main.tex` (`arXiv:2411.10725`):
  * Section 1 (`\label{sec:ringoids}`, lines 146–216): `RingoidWithZero`, `IsAddMedial`,
    `IsMulIdempotent`, `IsComplementedRingoid`.
  * Section 2 (`\label{sec:idealsofringoids}`, lines 240–480): `RingoidLeftIdeal`,
    `RingoidRightIdeal`, `RingoidIdeal`, `IsPrincipalIdealRingoid`,
    `RingoidIdeal.IsSubtractive`, `NoZeroDivisors` (`Mathlib`),
    `IsZeroSumFree` (`PaperLib`), `IsLeftAustere`, `IsRightAustere`, `RingoidIdeal.IsPrime`,
    `IsModuleAnnihilatorIdeal`, `Ideal.IsTwoAbsorbing`
    (`PaperLib`), `IsTSemiprime`.
  * Section 5 (`\label{sec:compactlypackedsemirings}`, lines 617–637): `IsCompactlyPacked`,
    `IsWeakGaussian`, `IsPrincipalIdealSemiring`.
  * Section 6 (`\label{sec:zerodivisors}`, lines 694–792): `zeroDivisors`, `classicalAss`,
    `HasVeryFewZeroDivisors`, `HasPropertyA`, `HasFewZeroDivisors`, `IsSemilocal`,
    `IsKaschSemiring`.

## Formalization Notes

None in this definitions module.
-/

public section

namespace Papers.arxiv_2411_10725

/-! ### Ringoids, medial magmas, and basic ringoid properties -/

/-- A ringoid with zero is a distributive bimagma `(R, +, ·)` equipped with an element `0` that is
two-sided neutral for addition and two-sided absorbing for multiplication. -/
class RingoidWithZero (R : Type*) extends Distrib R, AddZeroClass R, MulZeroClass R

/-- Every non-unital, non-associative semiring (NA-hemiring) is a ringoid with zero. -/
instance (priority := 100) instRingoidWithZeroOfNonUnitalNonAssocSemiring
    {R : Type*} [NonUnitalNonAssocSemiring R] : RingoidWithZero R where

/-- An additive magma `(M, +)` is medial if `(a + b) + (c + d) = (a + c) + (b + d)` for all
`a, b, c, d : M`. -/
def IsAddMedial (M : Type*) [Add M] : Prop :=
  ∀ a b c d : M, (a + b) + (c + d) = (a + c) + (b + d)

/-- Unfolding lemma for `IsAddMedial`. -/
theorem isAddMedial_def (M : Type*) [Add M] :
    IsAddMedial M = ∀ a b c d : M, (a + b) + (c + d) = (a + c) + (b + d) :=
  (rfl)

/-- Characterization of `IsAddMedial`. -/
@[simp, grind =]
theorem isAddMedial_iff {M : Type*} [Add M] :
    IsAddMedial M ↔ ∀ a b c d : M, (a + b) + (c + d) = (a + c) + (b + d) :=
  Iff.rfl

/-- A multiplicative magma `(R, ·)` is multiplicatively idempotent if `r * r = r` for all `r`. -/
def IsMulIdempotent (R : Type*) [Mul R] : Prop :=
  ∀ r : R, r * r = r

/-- Unfolding lemma for `IsMulIdempotent`. -/
theorem isMulIdempotent_def (R : Type*) [Mul R] :
    IsMulIdempotent R = ∀ r : R, r * r = r :=
  (rfl)

/-- Characterization of `IsMulIdempotent`. -/
@[simp, grind =]
theorem isMulIdempotent_iff {R : Type*} [Mul R] :
    IsMulIdempotent R ↔ ∀ r : R, r * r = r :=
  Iff.rfl

/-- A multiplicatively unital ringoid with zero is complemented if every `r` has a unique complement
`r'` satisfying `r * r' = 0`, `r' * r = 0`, `r + r' = 1`, and `r' + r = 1`. -/
def IsComplementedRingoid (R : Type*) [Add R] [Mul R] [Zero R] [One R] : Prop :=
  ∀ r : R, ∃! r' : R, r * r' = 0 ∧ r' * r = 0 ∧ r + r' = 1 ∧ r' + r = 1

/-- Unfolding lemma for `IsComplementedRingoid`. -/
theorem isComplementedRingoid_def (R : Type*) [Add R] [Mul R] [Zero R] [One R] :
    IsComplementedRingoid R =
      ∀ r : R, ∃! r' : R, r * r' = 0 ∧ r' * r = 0 ∧ r + r' = 1 ∧ r' + r = 1 :=
  (rfl)

/-- Characterization of `IsComplementedRingoid`. -/
@[simp, grind =]
theorem isComplementedRingoid_iff {R : Type*} [Add R] [Mul R] [Zero R] [One R] :
    IsComplementedRingoid R ↔
      ∀ r : R, ∃! r' : R, r * r' = 0 ∧ r' * r = 0 ∧ r + r' = 1 ∧ r' + r = 1 :=
  Iff.rfl

/-! ### Ideals of ringoids -/

/-- A left ideal of a ringoid `R` is a nonempty subset closed under addition and left
multiplication by elements of `R`. -/
structure RingoidLeftIdeal (R : Type*) [Distrib R] where
  /-- Underlying subset of `R`. -/
  carrier : Set R
  /-- A left ideal of a ringoid is nonempty. -/
  nonempty' : carrier.Nonempty
  /-- Closure under addition. -/
  add_mem' : ∀ ⦃a b : R⦄, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  /-- Closure under left multiplication by elements of `R`. -/
  mul_mem_left' : ∀ (r : R) ⦃a : R⦄, a ∈ carrier → r * a ∈ carrier

/-- A right ideal of a ringoid `R` is a nonempty subset closed under addition and right
multiplication by elements of `R`. -/
structure RingoidRightIdeal (R : Type*) [Distrib R] where
  /-- Underlying subset of `R`. -/
  carrier : Set R
  /-- A right ideal of a ringoid is nonempty. -/
  nonempty' : carrier.Nonempty
  /-- Closure under addition. -/
  add_mem' : ∀ ⦃a b : R⦄, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  /-- Closure under right multiplication by elements of `R`. -/
  mul_mem_right' : ∀ ⦃a : R⦄ (r : R), a ∈ carrier → a * r ∈ carrier

/-- A two-sided ideal of a ringoid `R` is a nonempty subset that is both a left and a right ideal
of `R`. -/
structure RingoidIdeal (R : Type*) [Distrib R] where
  /-- Underlying subset of `R`. -/
  carrier : Set R
  /-- An ideal of a ringoid is nonempty. -/
  nonempty' : carrier.Nonempty
  /-- Closure under addition. -/
  add_mem' : ∀ ⦃a b : R⦄, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  /-- Closure under left multiplication by elements of `R`. -/
  mul_mem_left' : ∀ (r : R) ⦃a : R⦄, a ∈ carrier → r * a ∈ carrier
  /-- Closure under right multiplication by elements of `R`. -/
  mul_mem_right' : ∀ ⦃a : R⦄ (r : R), a ∈ carrier → a * r ∈ carrier

section RingoidIdeals

variable {R : Type*} [Distrib R]

/-- `SetLike` instance for left ideals of a ringoid. -/
instance instSetLikeRingoidLeftIdeal : SetLike (RingoidLeftIdeal R) R where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

/-- Extensionality for left ideals of a ringoid. -/
@[ext]
theorem RingoidLeftIdeal.ext {I J : RingoidLeftIdeal R} (h : ∀ x : R, x ∈ I ↔ x ∈ J) :
    I = J :=
  SetLike.ext h

/-- Membership characterization for `RingoidLeftIdeal`. -/
@[simp]
theorem RingoidLeftIdeal.mem_mk {s : Set R} {hne hadd hmul} {x : R} :
    x ∈ RingoidLeftIdeal.mk s hne hadd hmul ↔ x ∈ s :=
  Iff.rfl

/-- Every left ideal of a ringoid is nonempty. -/
theorem RingoidLeftIdeal.nonempty (I : RingoidLeftIdeal R) : (I : Set R).Nonempty :=
  I.nonempty'

/-- A left ideal of a ringoid is closed under addition. -/
theorem RingoidLeftIdeal.add_mem (I : RingoidLeftIdeal R) {a b : R}
    (ha : a ∈ I) (hb : b ∈ I) : a + b ∈ I :=
  I.add_mem' ha hb

/-- A left ideal of a ringoid is closed under left multiplication. -/
theorem RingoidLeftIdeal.mul_mem_left (I : RingoidLeftIdeal R) (r : R) {a : R}
    (ha : a ∈ I) : r * a ∈ I :=
  I.mul_mem_left' r ha

/-- `SetLike` instance for right ideals of a ringoid. -/
instance instSetLikeRingoidRightIdeal : SetLike (RingoidRightIdeal R) R where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

/-- Extensionality for right ideals of a ringoid. -/
@[ext]
theorem RingoidRightIdeal.ext {I J : RingoidRightIdeal R} (h : ∀ x : R, x ∈ I ↔ x ∈ J) :
    I = J :=
  SetLike.ext h

/-- Membership characterization for `RingoidRightIdeal`. -/
@[simp]
theorem RingoidRightIdeal.mem_mk {s : Set R} {hne hadd hmul} {x : R} :
    x ∈ RingoidRightIdeal.mk s hne hadd hmul ↔ x ∈ s :=
  Iff.rfl

/-- Every right ideal of a ringoid is nonempty. -/
theorem RingoidRightIdeal.nonempty (I : RingoidRightIdeal R) : (I : Set R).Nonempty :=
  I.nonempty'

/-- A right ideal of a ringoid is closed under addition. -/
theorem RingoidRightIdeal.add_mem (I : RingoidRightIdeal R) {a b : R}
    (ha : a ∈ I) (hb : b ∈ I) : a + b ∈ I :=
  I.add_mem' ha hb

/-- A right ideal of a ringoid is closed under right multiplication. -/
theorem RingoidRightIdeal.mul_mem_right (I : RingoidRightIdeal R) {a : R} (r : R)
    (ha : a ∈ I) : a * r ∈ I :=
  I.mul_mem_right' r ha

/-- `SetLike` instance for two-sided ideals of a ringoid. -/
instance instSetLikeRingoidIdeal : SetLike (RingoidIdeal R) R where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

/-- Extensionality for two-sided ideals of a ringoid. -/
@[ext]
theorem RingoidIdeal.ext {I J : RingoidIdeal R} (h : ∀ x : R, x ∈ I ↔ x ∈ J) :
    I = J :=
  SetLike.ext h

/-- Membership characterization for `RingoidIdeal`. -/
@[simp]
theorem RingoidIdeal.mem_mk {s : Set R} {hne hadd hl hr} {x : R} :
    x ∈ RingoidIdeal.mk s hne hadd hl hr ↔ x ∈ s :=
  Iff.rfl

/-- Every ideal of a ringoid is nonempty. -/
theorem RingoidIdeal.nonempty (I : RingoidIdeal R) : (I : Set R).Nonempty :=
  I.nonempty'

/-- An ideal of a ringoid is closed under addition. -/
theorem RingoidIdeal.add_mem (I : RingoidIdeal R) {a b : R}
    (ha : a ∈ I) (hb : b ∈ I) : a + b ∈ I :=
  I.add_mem' ha hb

/-- An ideal of a ringoid is closed under left multiplication. -/
theorem RingoidIdeal.mul_mem_left (I : RingoidIdeal R) (r : R) {a : R}
    (ha : a ∈ I) : r * a ∈ I :=
  I.mul_mem_left' r ha

/-- An ideal of a ringoid is closed under right multiplication. -/
theorem RingoidIdeal.mul_mem_right (I : RingoidIdeal R) {a : R} (r : R)
    (ha : a ∈ I) : a * r ∈ I :=
  I.mul_mem_right' r ha

/-- View a two-sided ideal of a ringoid as a left ideal. -/
def RingoidIdeal.toLeft (I : RingoidIdeal R) : RingoidLeftIdeal R where
  carrier := I.carrier
  nonempty' := I.nonempty'
  add_mem' := I.add_mem'
  mul_mem_left' := I.mul_mem_left'

/-- Membership in `I.toLeft` agrees with membership in `I`. -/
@[simp, grind =]
theorem RingoidIdeal.mem_toLeft {I : RingoidIdeal R} {x : R} : x ∈ I.toLeft ↔ x ∈ I :=
  Iff.rfl

/-- View a two-sided ideal of a ringoid as a right ideal. -/
def RingoidIdeal.toRight (I : RingoidIdeal R) : RingoidRightIdeal R where
  carrier := I.carrier
  nonempty' := I.nonempty'
  add_mem' := I.add_mem'
  mul_mem_right' := I.mul_mem_right'

/-- Membership in `I.toRight` agrees with membership in `I`. -/
@[simp, grind =]
theorem RingoidIdeal.mem_toRight {I : RingoidIdeal R} {x : R} : x ∈ I.toRight ↔ x ∈ I :=
  Iff.rfl

/-- The universal ideal `R` of a nonempty ringoid `R`. -/
def RingoidIdeal.univ [Nonempty R] : RingoidIdeal R where
  carrier := Set.univ
  nonempty' := Set.univ_nonempty
  add_mem' _ _ _ _ := trivial
  mul_mem_left' _ _ _ := trivial
  mul_mem_right' _ _ _ := trivial

/-- Every element belongs to `RingoidIdeal.univ`. -/
@[simp]
theorem RingoidIdeal.mem_univ [Nonempty R] (x : R) : x ∈ (RingoidIdeal.univ : RingoidIdeal R) :=
  trivial

/-- The smallest two-sided ideal of a ringoid `R` containing a nonempty subset `X`. -/
def RingoidIdeal.span (X : Set R) (hX : X.Nonempty) : RingoidIdeal R where
  carrier := ⋂ (I : RingoidIdeal R) (_ : X ⊆ (I : Set R)), (I : Set R)
  nonempty' := by
    obtain ⟨x, hx⟩ := hX
    exact ⟨x, Set.mem_iInter₂.mpr fun _ hXI ↦ hXI hx⟩
  add_mem' a b ha hb :=
    Set.mem_iInter₂.mpr fun I hXI ↦
      I.add_mem (Set.mem_iInter₂.mp ha I hXI) (Set.mem_iInter₂.mp hb I hXI)
  mul_mem_left' r a ha :=
    Set.mem_iInter₂.mpr fun I hXI ↦
      I.mul_mem_left r (Set.mem_iInter₂.mp ha I hXI)
  mul_mem_right' a r ha :=
    Set.mem_iInter₂.mpr fun I hXI ↦
      I.mul_mem_right r (Set.mem_iInter₂.mp ha I hXI)

/-- Membership characterization for `RingoidIdeal.span`. -/
@[simp, grind =]
theorem RingoidIdeal.mem_span_iff {X : Set R} {hX : X.Nonempty} {x : R} :
    x ∈ RingoidIdeal.span X hX ↔ ∀ I : RingoidIdeal R, X ⊆ (I : Set R) → x ∈ I := by
  change x ∈ ⋂ (I : RingoidIdeal R) (_ : X ⊆ (I : Set R)), (I : Set R) ↔ _
  simp only [Set.mem_iInter, SetLike.mem_coe]

/-- `X` is contained in `RingoidIdeal.span X hX`. -/
theorem RingoidIdeal.subset_span {X : Set R} (hX : X.Nonempty) :
    X ⊆ (RingoidIdeal.span X hX : Set R) :=
  fun _ hx ↦ RingoidIdeal.mem_span_iff.mpr fun _ hXI ↦ hXI hx

/-- `RingoidIdeal.span X hX` is the smallest ideal containing `X`. -/
theorem RingoidIdeal.span_le_iff {X : Set R} {hX : X.Nonempty} {I : RingoidIdeal R} :
    (RingoidIdeal.span X hX : Set R) ⊆ (I : Set R) ↔ X ⊆ (I : Set R) :=
  ⟨fun h ↦ (RingoidIdeal.subset_span hX).trans h,
   fun hXI _ hx ↦ RingoidIdeal.mem_span_iff.mp hx I hXI⟩

/-- The principal ideal `(x)` of a ringoid `R` generated by an element `x : R`. -/
def RingoidIdeal.principal (x : R) : RingoidIdeal R :=
  RingoidIdeal.span {x} (Set.singleton_nonempty x)

/-- Unfolding lemma for `RingoidIdeal.principal`. -/
theorem RingoidIdeal.principal_def (x : R) :
    RingoidIdeal.principal x = RingoidIdeal.span {x} (Set.singleton_nonempty x) :=
  (rfl)

/-- Membership characterization for `RingoidIdeal.principal`. -/
@[simp, grind =]
theorem RingoidIdeal.mem_principal_iff {x y : R} :
    y ∈ RingoidIdeal.principal x ↔ ∀ I : RingoidIdeal R, x ∈ I → y ∈ I := by
  simp [RingoidIdeal.principal_def]

/-- The generator `x` belongs to the principal ideal `(x)`. -/
theorem RingoidIdeal.mem_principal_self (x : R) : x ∈ RingoidIdeal.principal x :=
  RingoidIdeal.mem_principal_iff.mpr fun _ hx ↦ hx

/-- `(x) ⊆ I` if and only if `x ∈ I`. -/
theorem RingoidIdeal.principal_subset_iff {x : R} {I : RingoidIdeal R} :
    (RingoidIdeal.principal x : Set R) ⊆ (I : Set R) ↔ x ∈ I := by
  simp [RingoidIdeal.principal_def, RingoidIdeal.span_le_iff]

/-- A left ideal `I` of a ringoid `R` is subtractive if `x + y ∈ I` together with either `x ∈ I` or
`y ∈ I` implies the other summand lies in `I`. -/
def RingoidLeftIdeal.IsSubtractive (I : RingoidLeftIdeal R) : Prop :=
  (∀ ⦃x y : R⦄, x + y ∈ I → x ∈ I → y ∈ I) ∧ (∀ ⦃x y : R⦄, x + y ∈ I → y ∈ I → x ∈ I)

/-- Characterization of subtractivity for left ideals of a ringoid. -/
@[simp, grind =]
theorem RingoidLeftIdeal.isSubtractive_iff {I : RingoidLeftIdeal R} :
    I.IsSubtractive ↔
      (∀ ⦃x y : R⦄, x + y ∈ I → x ∈ I → y ∈ I) ∧ (∀ ⦃x y : R⦄, x + y ∈ I → y ∈ I → x ∈ I) :=
  Iff.rfl

/-- A right ideal `I` of a ringoid `R` is subtractive if `x + y ∈ I` together with either `x ∈ I`
or `y ∈ I` implies the other summand lies in `I`. -/
def RingoidRightIdeal.IsSubtractive (I : RingoidRightIdeal R) : Prop :=
  (∀ ⦃x y : R⦄, x + y ∈ I → x ∈ I → y ∈ I) ∧ (∀ ⦃x y : R⦄, x + y ∈ I → y ∈ I → x ∈ I)

/-- Characterization of subtractivity for right ideals of a ringoid. -/
@[simp, grind =]
theorem RingoidRightIdeal.isSubtractive_iff {I : RingoidRightIdeal R} :
    I.IsSubtractive ↔
      (∀ ⦃x y : R⦄, x + y ∈ I → x ∈ I → y ∈ I) ∧ (∀ ⦃x y : R⦄, x + y ∈ I → y ∈ I → x ∈ I) :=
  Iff.rfl

/-- A two-sided ideal `I` of a ringoid `R` is subtractive if `x + y ∈ I` together with either
`x ∈ I` or `y ∈ I` implies the other summand lies in `I`. -/
def RingoidIdeal.IsSubtractive (I : RingoidIdeal R) : Prop :=
  (∀ ⦃x y : R⦄, x + y ∈ I → x ∈ I → y ∈ I) ∧ (∀ ⦃x y : R⦄, x + y ∈ I → y ∈ I → x ∈ I)

/-- Characterization of subtractivity for two-sided ideals of a ringoid. -/
@[simp, grind =]
theorem RingoidIdeal.isSubtractive_iff {I : RingoidIdeal R} :
    I.IsSubtractive ↔
      (∀ ⦃x y : R⦄, x + y ∈ I → x ∈ I → y ∈ I) ∧ (∀ ⦃x y : R⦄, x + y ∈ I → y ∈ I → x ∈ I) :=
  Iff.rfl

/-- A two-sided ideal `P` of a ringoid `R` is proper if its carrier is not `Set.univ`. -/
def RingoidIdeal.IsProper (P : RingoidIdeal R) : Prop :=
  (P : Set R) ≠ Set.univ

/-- Characterization of properness for ideals of a ringoid. -/
@[simp, grind =]
theorem RingoidIdeal.isProper_iff {P : RingoidIdeal R} :
    P.IsProper ↔ (P : Set R) ≠ Set.univ :=
  Iff.rfl

/-- A proper ideal `P` of a ringoid `R` is prime if `(a)(b) ⊆ P` implies `a ∈ P` or `b ∈ P` for
all `a, b : R`, where `(a)(b) = {a' * b' | a' ∈ (a), b' ∈ (b)}`. -/
def RingoidIdeal.IsPrime (P : RingoidIdeal R) : Prop :=
  P.IsProper ∧
    ∀ a b : R, Set.image2 (· * ·) (RingoidIdeal.principal a : Set R)
      (RingoidIdeal.principal b : Set R) ⊆ (P : Set R) → a ∈ P ∨ b ∈ P

/-- Characterization of primality for ideals of a ringoid. -/
@[simp, grind =]
theorem RingoidIdeal.isPrime_iff {P : RingoidIdeal R} :
    P.IsPrime ↔
      P.IsProper ∧
        ∀ a b : R, Set.image2 (· * ·) (RingoidIdeal.principal a : Set R)
          (RingoidIdeal.principal b : Set R) ⊆ (P : Set R) → a ∈ P ∨ b ∈ P :=
  Iff.rfl

end RingoidIdeals

/-- A ringoid `R` is a principal ideal ringoid if every two-sided ideal of `R` is principal. -/
def IsPrincipalIdealRingoid (R : Type*) [Distrib R] : Prop :=
  ∀ I : RingoidIdeal R, ∃ x : R, I = RingoidIdeal.principal x

/-- Unfolding lemma for `IsPrincipalIdealRingoid`. -/
theorem isPrincipalIdealRingoid_def (R : Type*) [Distrib R] :
    IsPrincipalIdealRingoid R = ∀ I : RingoidIdeal R, ∃ x : R, I = RingoidIdeal.principal x :=
  (rfl)

/-- Characterization of `IsPrincipalIdealRingoid`. -/
@[simp, grind =]
theorem isPrincipalIdealRingoid_iff {R : Type*} [Distrib R] :
    IsPrincipalIdealRingoid R ↔ ∀ I : RingoidIdeal R, ∃ x : R, I = RingoidIdeal.principal x :=
  Iff.rfl

/-! ### Austere ringoids -/

/-- A ringoid with zero is left austere if its only subtractive left ideals are `{0}` and `R`. -/
def IsLeftAustere (R : Type*) [RingoidWithZero R] : Prop :=
  ∀ I : RingoidLeftIdeal R, I.IsSubtractive → (I : Set R) = {0} ∨ (I : Set R) = Set.univ

/-- Characterization of `IsLeftAustere`. -/
@[simp, grind =]
theorem isLeftAustere_iff {R : Type*} [RingoidWithZero R] :
    IsLeftAustere R ↔
      ∀ I : RingoidLeftIdeal R, I.IsSubtractive → (I : Set R) = {0} ∨ (I : Set R) = Set.univ :=
  Iff.rfl

/-- A ringoid with zero is right austere if its only subtractive right ideals are `{0}` and `R`. -/
def IsRightAustere (R : Type*) [RingoidWithZero R] : Prop :=
  ∀ I : RingoidRightIdeal R, I.IsSubtractive → (I : Set R) = {0} ∨ (I : Set R) = Set.univ

/-- Characterization of `IsRightAustere`. -/
@[simp, grind =]
theorem isRightAustere_iff {R : Type*} [RingoidWithZero R] :
    IsRightAustere R ↔
      ∀ I : RingoidRightIdeal R, I.IsSubtractive → (I : Set R) = {0} ∨ (I : Set R) = Set.univ :=
  Iff.rfl

/-! ### Semiring ideal properties and compactly packed semirings -/

/-- A semiring is subtractive if every two-sided ideal of `S` is subtractive. -/
def IsSubtractiveSemiring (S : Type*) [Semiring S] : Prop :=
  ∀ I : Ideal S, I.IsTwoSided → I.IsSubtractive

/-- Characterization of `IsSubtractiveSemiring`. -/
@[simp, grind =]
theorem isSubtractiveSemiring_iff {S : Type*} [Semiring S] :
    IsSubtractiveSemiring S ↔ ∀ I : Ideal S, I.IsTwoSided → I.IsSubtractive :=
  Iff.rfl

/-- A two-sided ideal `P` of a semiring `S` is semiprime if it is proper and `I * I ≤ P` implies
`I ≤ P` for every two-sided ideal `I` of `S`. -/
def IsSemiprimeIdeal {S : Type*} [Semiring S] (P : Ideal S) : Prop :=
  P.IsTwoSided ∧ P ≠ ⊤ ∧ ∀ I : Ideal S, I.IsTwoSided → I * I ≤ P → I ≤ P

/-- Characterization of `IsSemiprimeIdeal`. -/
@[simp, grind =]
theorem isSemiprimeIdeal_iff {S : Type*} [Semiring S] {P : Ideal S} :
    IsSemiprimeIdeal P ↔ P.IsTwoSided ∧ P ≠ ⊤ ∧ ∀ I : Ideal S, I.IsTwoSided → I * I ≤ P → I ≤ P :=
  Iff.rfl

/-- A semiring `S` is compactly packed if whenever a two-sided ideal `I` is contained in the union
of an arbitrary family of two-sided prime ideals, `I` is contained in one of them. -/
def IsCompactlyPacked (S : Type*) [Semiring S] : Prop :=
  ∀ (C : Set (Ideal S)), (∀ P ∈ C, P.IsTwoSidedPrime) →
    ∀ (I : Ideal S), I.IsTwoSided → (I : Set S) ⊆ ⋃ P ∈ C, (P : Set S) → ∃ P ∈ C, I ≤ P

/-- Characterization of `IsCompactlyPacked`. -/
@[simp, grind =]
theorem isCompactlyPacked_iff {S : Type*} [Semiring S] :
    IsCompactlyPacked S ↔
      ∀ (C : Set (Ideal S)), (∀ P ∈ C, P.IsTwoSidedPrime) →
        ∀ (I : Ideal S), I.IsTwoSided → (I : Set S) ⊆ ⋃ P ∈ C, (P : Set S) → ∃ P ∈ C, I ≤ P :=
  Iff.rfl

/-- A semiring `S` is a principal ideal semiring if every two-sided ideal of `S` is generated as a
two-sided ideal by a single element `x : S`. -/
def IsPrincipalIdealSemiring (S : Type*) [Semiring S] : Prop :=
  ∀ I : Ideal S, I.IsTwoSided → ∃ x : S, x ∈ I ∧ ∀ J : Ideal S, J.IsTwoSided → x ∈ J → I ≤ J

/-- Characterization of `IsPrincipalIdealSemiring`. -/
@[simp, grind =]
theorem isPrincipalIdealSemiring_iff {S : Type*} [Semiring S] :
    IsPrincipalIdealSemiring S ↔
      ∀ I : Ideal S, I.IsTwoSided →
        ∃ x : S, x ∈ I ∧ ∀ J : Ideal S, J.IsTwoSided → x ∈ J → I ≤ J :=
  Iff.rfl

/-- An ideal `I` of a semiring `S` is an `M`-annihilator ideal if `I` is two-sided and equals
`Ann(X) = {s : S | ∀ x ∈ X, s • x = 0}` for some nonempty subset `X ⊆ M`. -/
def IsModuleAnnihilatorIdeal (S : Type*) [Semiring S] (M : Type*) [AddCommMonoid M] [Module S M]
    (I : Ideal S) : Prop :=
  I.IsTwoSided ∧ ∃ X : Set M, X.Nonempty ∧ I = Submodule.colon ⊥ X

/-- Characterization of `IsModuleAnnihilatorIdeal`. -/
@[simp, grind =]
theorem isModuleAnnihilatorIdeal_iff {S : Type*} [Semiring S] {M : Type*} [AddCommMonoid M]
    [Module S M] {I : Ideal S} :
    IsModuleAnnihilatorIdeal S M I ↔
      I.IsTwoSided ∧ ∃ X : Set M, X.Nonempty ∧ I = Submodule.colon ⊥ X :=
  Iff.rfl

/-- Ascending chain condition on `M`-annihilator ideals of `S`. -/
def AccOnMAnnihilators (S : Type*) [Semiring S] (M : Type*) [AddCommMonoid M] [Module S M] : Prop :=
  ∀ f : ℕ → Ideal S, (∀ n, IsModuleAnnihilatorIdeal S M (f n)) → Monotone f →
    ∃ N : ℕ, ∀ n ≥ N, f n = f N

/-- Characterization of `AccOnMAnnihilators`. -/
@[simp, grind =]
theorem accOnMAnnihilators_iff {S : Type*} [Semiring S] {M : Type*} [AddCommMonoid M]
    [Module S M] :
    AccOnMAnnihilators S M ↔
      ∀ f : ℕ → Ideal S, (∀ n, IsModuleAnnihilatorIdeal S M (f n)) → Monotone f →
        ∃ N : ℕ, ∀ n ≥ N, f n = f N :=
  Iff.rfl

/-- Descending chain condition on `M`-annihilator ideals of `S`. -/
def DccOnMAnnihilators (S : Type*) [Semiring S] (M : Type*) [AddCommMonoid M] [Module S M] : Prop :=
  ∀ f : ℕ → Ideal S, (∀ n, IsModuleAnnihilatorIdeal S M (f n)) → Antitone f →
    ∃ N : ℕ, ∀ n ≥ N, f n = f N

/-- Characterization of `DccOnMAnnihilators`. -/
@[simp, grind =]
theorem dccOnMAnnihilators_iff {S : Type*} [Semiring S] {M : Type*} [AddCommMonoid M]
    [Module S M] :
    DccOnMAnnihilators S M ↔
      ∀ f : ℕ → Ideal S, (∀ n, IsModuleAnnihilatorIdeal S M (f n)) → Antitone f →
        ∃ N : ℕ, ∀ n ≥ N, f n = f N :=
  Iff.rfl

/-! ### Commutative semiring ideals, zero-divisors, and Kasch semirings -/

/-- For a multiplicatively closed subset `T` of a commutative semiring `S`, an ideal `P` disjoint
from `T` is `T`-semiprime if there exists `t ∈ T` such that `s ^ 2 ∈ P → t * s ∈ P` for all
`s : S`. -/
def IsTSemiprime {S : Type*} [CommSemiring S] (T : Submonoid S) (P : Ideal S) : Prop :=
  Disjoint (P : Set S) (T : Set S) ∧ ∃ t ∈ T, ∀ s : S, s ^ 2 ∈ P → t * s ∈ P

/-- Characterization of `IsTSemiprime`. -/
@[simp, grind =]
theorem isTSemiprime_iff {S : Type*} [CommSemiring S] {T : Submonoid S} {P : Ideal S} :
    IsTSemiprime T P ↔
      Disjoint (P : Set S) (T : Set S) ∧ ∃ t ∈ T, ∀ s : S, s ^ 2 ∈ P → t * s ∈ P :=
  Iff.rfl

/-- A commutative semiring `S` is weak Gaussian if every prime ideal of `S` is subtractive. -/
def IsWeakGaussian (S : Type*) [CommSemiring S] : Prop :=
  ∀ P : Ideal S, P.IsPrime → P.IsSubtractive

/-- Characterization of `IsWeakGaussian`. -/
@[simp, grind =]
theorem isWeakGaussian_iff {S : Type*} [CommSemiring S] :
    IsWeakGaussian S ↔ ∀ P : Ideal S, P.IsPrime → P.IsSubtractive :=
  Iff.rfl

/-- The set `Z(M)` of zero-divisors of a commutative semiring `S` on an `S`-semimodule `M`. -/
def zeroDivisors (S : Type*) [CommSemiring S] (M : Type*) [AddCommMonoid M] [Module S M] :
    Set S :=
  {s : S | ∃ m : M, m ≠ 0 ∧ s • m = 0}

/-- Unfolding lemma for `zeroDivisors`. -/
theorem zeroDivisors_def (S : Type*) [CommSemiring S] (M : Type*) [AddCommMonoid M] [Module S M] :
    zeroDivisors S M = {s : S | ∃ m : M, m ≠ 0 ∧ s • m = 0} :=
  (rfl)

/-- Membership characterization for `zeroDivisors`. -/
@[simp, grind =]
theorem mem_zeroDivisors_iff {S : Type*} [CommSemiring S] {M : Type*} [AddCommMonoid M]
    [Module S M] {s : S} :
    s ∈ zeroDivisors S M ↔ ∃ m : M, m ≠ 0 ∧ s • m = 0 :=
  Iff.rfl

/-- The set `Ass(M)` of associated prime ideals of an `S`-semimodule `M`, consisting of prime
ideals of the form `Ann(m) = Submodule.colon ⊥ {m}` for some `m : M`. -/
def classicalAss (S : Type*) [CommSemiring S] (M : Type*) [AddCommMonoid M] [Module S M] :
    Set (Ideal S) :=
  {P : Ideal S | P.IsPrime ∧ ∃ m : M, P = Submodule.colon (⊥ : Submodule S M) {m}}

/-- Unfolding lemma for `classicalAss`. -/
theorem classicalAss_def (S : Type*) [CommSemiring S] (M : Type*) [AddCommMonoid M] [Module S M] :
    classicalAss S M =
      {P : Ideal S | P.IsPrime ∧ ∃ m : M, P = Submodule.colon (⊥ : Submodule S M) {m}} :=
  (rfl)

/-- Membership characterization for `classicalAss`. -/
@[simp, grind =]
theorem mem_classicalAss_iff {S : Type*} [CommSemiring S] {M : Type*} [AddCommMonoid M]
    [Module S M] {P : Ideal S} :
    P ∈ classicalAss S M ↔
      P.IsPrime ∧ ∃ m : M, P = Submodule.colon (⊥ : Submodule S M) {m} :=
  Iff.rfl

/-- An `S`-semimodule `M` has very few zero-divisors if `Z(M)` is a finite union of prime ideals
in `Ass(M)`. -/
def HasVeryFewZeroDivisors (S : Type*) [CommSemiring S] (M : Type*) [AddCommMonoid M]
    [Module S M] : Prop :=
  ∃ F : Finset (Ideal S), (∀ P ∈ F, P ∈ classicalAss S M) ∧
    zeroDivisors S M = ⋃ P ∈ F, (P : Set S)

/-- Characterization of `HasVeryFewZeroDivisors`. -/
@[simp, grind =]
theorem hasVeryFewZeroDivisors_iff {S : Type*} [CommSemiring S] {M : Type*} [AddCommMonoid M]
    [Module S M] :
    HasVeryFewZeroDivisors S M ↔
      ∃ F : Finset (Ideal S), (∀ P ∈ F, P ∈ classicalAss S M) ∧
        zeroDivisors S M = ⋃ P ∈ F, (P : Set S) :=
  Iff.rfl

/-- An `S`-semimodule `M` has Property (A) if every finitely generated ideal `I` of `S` contained
in `Z(M)` is annihilated by some nonzero element of `M`. -/
def HasPropertyA (S : Type*) [CommSemiring S] (M : Type*) [AddCommMonoid M] [Module S M] : Prop :=
  ∀ I : Ideal S, I.FG → (I : Set S) ⊆ zeroDivisors S M → ∃ m : M, m ≠ 0 ∧ ∀ s ∈ I, s • m = 0

/-- Characterization of `HasPropertyA`. -/
@[simp, grind =]
theorem hasPropertyA_iff {S : Type*} [CommSemiring S] {M : Type*} [AddCommMonoid M]
    [Module S M] :
    HasPropertyA S M ↔
      ∀ I : Ideal S, I.FG → (I : Set S) ⊆ zeroDivisors S M →
        ∃ m : M, m ≠ 0 ∧ ∀ s ∈ I, s • m = 0 :=
  Iff.rfl

/-- A commutative semiring `S` has few zero-divisors if `Z(S)` is a finite union of subtractive
prime ideals of `S`. -/
def HasFewZeroDivisors (S : Type*) [CommSemiring S] : Prop :=
  ∃ F : Finset (Ideal S), (∀ P ∈ F, P.IsPrime ∧ P.IsSubtractive) ∧
    zeroDivisors S S = ⋃ P ∈ F, (P : Set S)

/-- Characterization of `HasFewZeroDivisors`. -/
@[simp, grind =]
theorem hasFewZeroDivisors_iff {S : Type*} [CommSemiring S] :
    HasFewZeroDivisors S ↔
      ∃ F : Finset (Ideal S), (∀ P ∈ F, P.IsPrime ∧ P.IsSubtractive) ∧
        zeroDivisors S S = ⋃ P ∈ F, (P : Set S) :=
  Iff.rfl

/-- A commutative semiring `S` is semi-local if it has finitely many maximal ideals. -/
def IsSemilocal (S : Type*) [CommSemiring S] : Prop :=
  {m : Ideal S | m.IsMaximal}.Finite

/-- Characterization of `IsSemilocal`. -/
@[simp, grind =]
theorem isSemilocal_iff {S : Type*} [CommSemiring S] :
    IsSemilocal S ↔ {m : Ideal S | m.IsMaximal}.Finite :=
  Iff.rfl

/-- A commutative semiring `S` is a Kasch semiring if every maximal ideal of `S` is the annihilator
`Ann(x)` of some element `x : S`. -/
def IsKaschSemiring (S : Type*) [CommSemiring S] : Prop :=
  ∀ m : Ideal S, m.IsMaximal → ∃ x : S, m = Submodule.colon (⊥ : Submodule S S) {x}

/-- Characterization of `IsKaschSemiring`. -/
@[simp, grind =]
theorem isKaschSemiring_iff {S : Type*} [CommSemiring S] :
    IsKaschSemiring S ↔
      ∀ m : Ideal S, m.IsMaximal → ∃ x : S, m = Submodule.colon (⊥ : Submodule S S) {x} :=
  Iff.rfl

end Papers.arxiv_2411_10725
