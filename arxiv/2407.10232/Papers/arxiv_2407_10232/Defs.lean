module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Arash Javan, Omid
   Hasanzadeh, Ahmad Moussavi, "Rings Whose Non-Invertible Elements are Weakly Nil-Clean",
   arXiv:2407.10232 (v1), https://arxiv.org/abs/2407.10232v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NilClean.Ring
public import PaperLib.RingTheory.Idempotents.CleanExchange
public import PaperLib.RingTheory.Nilpotent.ReducedHierarchy
public import PaperLib.RingTheory.PowerSeries.Jacobson
public import PaperLib.Topology.Separation.PSpace
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.NonUnitalSubring.Defs

import PaperLib.RingTheory.Jacobson.Quotient
import PaperLib.RingTheory.LocalRing.Noncommutative
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Core Definitions and Fundamental Properties of GWNC Rings

This module establishes the foundational ring-theoretic classes, diagram implications, and
structural properties for rings whose non-invertible elements are weakly nil-clean (GWNC rings)
in `arXiv:2407.10232v1`, reusing `Ring.IsCleanElem`, `Ring.IsStronglyCleanElem`,
`Ring.IsCleanRing`, `Ring.IsStronglyCleanRing`, `Ring.IsExchangeElem`, `Ring.IsExchangeRing`,
`Ring.IsNilCleanElement`, `Ring.IsStronglyNilCleanElement`, `Ring.IsUnipotentElement`,
`Ring.IsNilCleanRing`, `Ring.IsStronglyNilCleanRing`, `Ring.IsVonNeumannRegular`, `Ring.IsNI`,
`Ring.primeRadical`, and `Ring.jacobson`.

## Main declarations

* `IsWeaklyCleanElem`, `IsWeaklyCleanRing`, `IsStronglyWeaklyCleanRing`,
  `IsWeaklyNilCleanElem`, `IsWeaklyNilCleanRing`, `IsStronglyWeaklyNilCleanRing`:
  weak and strongly weak variants of clean and nil-clean elements and rings.
* `IsGNCRing`, `IsGSNCRing`, `IsGWNCRing`: rings whose non-invertible elements are nil-clean,
  strongly nil-clean, or weakly nil-clean.
* `IsUURing`, `IsWUURing`, `IsUWNCRing`: unit-unipotent, weakly UU, and unit-weakly-nil-clean
  rings.
* `IsWeaklyExchangeElem`, `IsWeaklyExchangeRing`, `IsNRRing`, `IsStronglyRegularRing`,
  `IsBooleanRing`, `IsInvolutionElem`, `IsIURing`: weakly exchange, NR, strongly regular,
  Boolean, involution, and IU predicates.
* All 12 implications of the 3×3 diagram relating strongly nil-clean, GSNC, strongly clean,
  nil-clean, GNC, clean, weakly nil-clean, GWNC, and weakly clean rings, together with exchange
  and weakly exchange inclusions.
* `isNilpotent_of_mem_jacobson_of_isGWNCRing`, `not_isGWNCRing_powerSeries`,
  `not_isGWNCRing_polynomial`, `mul_comm_of_isGWNCRing_of_isUnit_two_of_sq_eq_one`,
  `nilpotent_add_jacobson_eq_nilpotent`, `isGWNCRing_iff_quotient_of_isNil`,
  `isGWNCRing_iff_jacobson_isNil_and_quotient`, `IsGWNCRing.of_surjective`,
  `isGWNCRing_quotient_pow_tfae`, `isGWNCRing_iff_quotient_primeRadical`,
  `isGWNCRing_iff_isLocalRing_of_idempotent_eq_zero_or_one`,
  `isGWNCRing_iff_isGNCRing_of_two_mem_jacobson`,
  `isGWNCRing_iff_isGNCRing_of_isLocalRing`, `isGWNCRing_subring_iff_of_sup_isNil`.

## Source correspondence

* Reused definitions: `\label{definition 1.1}` (`Ring.IsCleanElem`, `Ring.IsCleanRing`,
  `Ring.IsStronglyCleanElem`, `Ring.IsStronglyCleanRing` from
  `PaperLib.RingTheory.Idempotents.CleanExchange`) and `\label{definition 1.3}`
  (`Ring.IsNilCleanElement`, `Ring.IsNilCleanRing`, `Ring.IsStronglyNilCleanElement`,
  `Ring.IsStronglyNilCleanRing` from `PaperLib.LinearAlgebra.NilCleanMatrix.Ring`).
* `\label{definition 1.2}`: `IsWeaklyCleanElem`, `IsWeaklyCleanRing`,
  `IsStronglyWeaklyCleanRing`.
* `\label{definition 1.4}`: `IsWeaklyNilCleanElem`, `IsWeaklyNilCleanRing`,
  `IsStronglyWeaklyNilCleanRing`.
* `\label{definition 1.5}`, `\label{definition 1.7}`:
  `IsGNCRing`, `IsGSNCRing`, `IsGWNCRing`.
* `\label{definition 1.8}`, `\label{definition 1.10}`:
  `IsWUURing`, `IsUWNCRing`, `IsUURing`.
* Section 2–3 predicates (lines 855, 1003, 1107, 1139, 1369):
  `IsWeaklyExchangeElem`, `IsWeaklyExchangeRing`, `IsBooleanRing`, `IsNRRing`,
  `IsStronglyRegularRing`, `IsInvolutionElem`, `IsIURing`.
* TikZ diagram (lines 281–341): low-priority instances and theorems for all 12 arrows.
* `\label{lemma 2.2}`: `IsWeaklyNilCleanElem.isWeaklyCleanElem_neg`.
* `\label{corollary 2.3}`: `instIsWeaklyCleanRingOfIsGWNCRing`, `isWeaklyCleanRing_of_isGWNCRing`.
* `\label{lemma 2.4}`: `isNilpotent_of_mem_jacobson_of_isGWNCRing`.
* `\label{example 2.5}`: `not_isGWNCRing_powerSeries`, `not_isGWNCRing_polynomial`.
* `\label{lemma 2.6}`: `isReduced_of_isUnit_two_of_sq_eq_one`,
  `mul_comm_of_isGWNCRing_of_isUnit_two_of_sq_eq_one`,
  `commRingOfIsGWNCRingOfIsUnitTwoOfSqEqOne`.
* `\label{corollary 2.7}`: `isNilpotent_add_of_mem_jacobson`, `nilpotent_add_jacobson_eq_nilpotent`.
* `\label{proposition 2.8}`: `isGWNCRing_iff_quotient_of_isNil`,
  `isGWNCRing_iff_jacobson_isNil_and_quotient`.
* `\label{corollary 2.9}`: `IsGWNCRing.of_surjective`, `isGWNCRing_of_ringEquiv`,
  `isGWNCRing_iff_of_ringEquiv`.
* Unnumbered corollary (lines 473–483): `isGWNCRing_quotient_pow_tfae`.
* `\label{corollary 2.10}`: `isGWNCRing_iff_quotient_primeRadical`.
* `\label{proposition 2.18}`: `isGWNCRing_iff_isLocalRing_of_idempotent_eq_zero_or_one`.
* `\label{lemma 2.27}`: `isGWNCRing_iff_isGNCRing_of_two_mem_jacobson`.
* `\label{lemma 2.31}`: `isGWNCRing_iff_isGNCRing_of_isLocalRing`.
* `\label{lemma 2.48}`: `isGWNCRing_subring_iff_of_sup_isNil`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_10232

open PaperLib

/-! ### Core Definitions -/

section Defs

variable {R : Type*} [Ring R]

/-- An element `r : R` is *weakly clean* if there exists an idempotent `e : R` such that
`r - e` or `r + e` is a two-sided unit. -/
def IsWeaklyCleanElem (r : R) : Prop :=
  ∃ e : R, IsIdempotentElem e ∧ (IsUnit (r - e) ∨ IsUnit (r + e))

/-- Definitional unfolding of `IsWeaklyCleanElem`. -/
theorem isWeaklyCleanElem_def (r : R) :
    IsWeaklyCleanElem r = (∃ e : R, IsIdempotentElem e ∧ (IsUnit (r - e) ∨ IsUnit (r + e))) :=
  rfl

/-- Characterization of `IsWeaklyCleanElem`. -/
@[simp, grind =]
theorem isWeaklyCleanElem_iff {r : R} :
    IsWeaklyCleanElem r ↔ ∃ e : R, IsIdempotentElem e ∧ (IsUnit (r - e) ∨ IsUnit (r + e)) :=
  Iff.rfl

/-- Equivalent sum/difference formulation of `IsWeaklyCleanElem`: `r = u + e` or `r = u - e`
for a unit `u` and an idempotent `e`. -/
theorem isWeaklyCleanElem_iff_exists_unit {r : R} :
    IsWeaklyCleanElem r ↔
      ∃ u e : R, IsUnit u ∧ IsIdempotentElem e ∧ (r = u + e ∨ r = u - e) := by
  refine ⟨fun ⟨e, he, h⟩ ↦ ?_, fun ⟨u, e, hu, he, h⟩ ↦ ?_⟩
  · rcases h with hsub | hadd
    · exact ⟨r - e, e, hsub, he, Or.inl (sub_add_cancel r e).symm⟩
    · exact ⟨r + e, e, hadd, he, Or.inr (add_sub_cancel_right r e).symm⟩
  · rcases h with rfl | rfl
    · exact ⟨e, he, Or.inl (by simpa using hu)⟩
    · exact ⟨e, he, Or.inr (by simpa using hu)⟩

variable (R) in
/-- A ring `R` is *weakly clean* if every element of `R` is weakly clean. -/
class IsWeaklyCleanRing : Prop where
  /-- Every element of a weakly clean ring is weakly clean. -/
  isWeaklyCleanElem : ∀ r : R, IsWeaklyCleanElem r

/-- Characterization of `IsWeaklyCleanRing`. -/
theorem isWeaklyCleanRing_iff : IsWeaklyCleanRing R ↔ ∀ r : R, IsWeaklyCleanElem r :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- A ring `R` is *strongly weakly clean* if for every `a : R`, either `a` or `-a` is strongly
clean. -/
class IsStronglyWeaklyCleanRing : Prop where
  /-- For every element `a`, either `a` or `-a` is strongly clean. -/
  isStronglyCleanElem_or_neg :
    ∀ a : R, Ring.IsStronglyCleanElem a ∨ Ring.IsStronglyCleanElem (-a)

/-- Characterization of `IsStronglyWeaklyCleanRing`. -/
theorem isStronglyWeaklyCleanRing_iff :
    IsStronglyWeaklyCleanRing R ↔
      ∀ a : R, Ring.IsStronglyCleanElem a ∨ Ring.IsStronglyCleanElem (-a) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- An element `a : R` is *weakly nil-clean* if there exists an idempotent `e : R` such that
`a - e` or `a + e` is nilpotent. -/
def IsWeaklyNilCleanElem (a : R) : Prop :=
  ∃ e : R, IsIdempotentElem e ∧ (IsNilpotent (a - e) ∨ IsNilpotent (a + e))

/-- Definitional unfolding of `IsWeaklyNilCleanElem`. -/
theorem isWeaklyNilCleanElem_def (a : R) :
    IsWeaklyNilCleanElem a =
      (∃ e : R, IsIdempotentElem e ∧ (IsNilpotent (a - e) ∨ IsNilpotent (a + e))) :=
  rfl

/-- Characterization of `IsWeaklyNilCleanElem`. -/
@[simp, grind =]
theorem isWeaklyNilCleanElem_iff {a : R} :
    IsWeaklyNilCleanElem a ↔
      ∃ e : R, IsIdempotentElem e ∧ (IsNilpotent (a - e) ∨ IsNilpotent (a + e)) :=
  Iff.rfl

/-- Equivalent sum/difference formulation of `IsWeaklyNilCleanElem`: `a = q + e` or `a = q - e`
for a nilpotent `q` and an idempotent `e`. -/
theorem isWeaklyNilCleanElem_iff_exists_nilpotent {a : R} :
    IsWeaklyNilCleanElem a ↔
      ∃ q e : R, IsNilpotent q ∧ IsIdempotentElem e ∧ (a = q + e ∨ a = q - e) := by
  refine ⟨fun ⟨e, he, h⟩ ↦ ?_, fun ⟨q, e, hq, he, h⟩ ↦ ?_⟩
  · rcases h with hsub | hadd
    · exact ⟨a - e, e, hsub, he, Or.inl (sub_add_cancel a e).symm⟩
    · exact ⟨a + e, e, hadd, he, Or.inr (add_sub_cancel_right a e).symm⟩
  · rcases h with rfl | rfl
    · exact ⟨e, he, Or.inl (by simpa using hq)⟩
    · exact ⟨e, he, Or.inr (by simpa using hq)⟩

variable (R) in
/-- A ring `R` is *weakly nil-clean* if every element of `R` is weakly nil-clean. -/
class IsWeaklyNilCleanRing : Prop where
  /-- Every element of a weakly nil-clean ring is weakly nil-clean. -/
  isWeaklyNilCleanElem : ∀ a : R, IsWeaklyNilCleanElem a

/-- Characterization of `IsWeaklyNilCleanRing`. -/
theorem isWeaklyNilCleanRing_iff : IsWeaklyNilCleanRing R ↔ ∀ a : R, IsWeaklyNilCleanElem a :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- A ring `R` is *strongly weakly nil-clean* if for every `a : R`, either `a` or `-a` is
strongly nil-clean. -/
class IsStronglyWeaklyNilCleanRing : Prop where
  /-- For every element `a`, either `a` or `-a` is strongly nil-clean. -/
  isStronglyNilCleanElement_or_neg :
    ∀ a : R, Ring.IsStronglyNilCleanElement a ∨ Ring.IsStronglyNilCleanElement (-a)

/-- Characterization of `IsStronglyWeaklyNilCleanRing`. -/
theorem isStronglyWeaklyNilCleanRing_iff :
    IsStronglyWeaklyNilCleanRing R ↔
      ∀ a : R, Ring.IsStronglyNilCleanElement a ∨ Ring.IsStronglyNilCleanElement (-a) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- A ring `R` is *GNC* if every non-invertible element of `R` is nil-clean. -/
class IsGNCRing : Prop where
  /-- Every non-unit is nil-clean. -/
  isNilCleanElement_of_not_isUnit : ∀ ⦃a : R⦄, ¬ IsUnit a → Ring.IsNilCleanElement a

/-- Characterization of `IsGNCRing`. -/
theorem isGNCRing_iff : IsGNCRing R ↔ ∀ ⦃a : R⦄, ¬ IsUnit a → Ring.IsNilCleanElement a :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- A ring `R` is *GSNC* if every non-invertible element of `R` is strongly nil-clean. -/
class IsGSNCRing : Prop where
  /-- Every non-unit is strongly nil-clean. -/
  isStronglyNilCleanElement_of_not_isUnit :
    ∀ ⦃a : R⦄, ¬ IsUnit a → Ring.IsStronglyNilCleanElement a

/-- Characterization of `IsGSNCRing`. -/
theorem isGSNCRing_iff :
    IsGSNCRing R ↔ ∀ ⦃a : R⦄, ¬ IsUnit a → Ring.IsStronglyNilCleanElement a :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- A ring `R` is *GWNC* if every non-invertible element of `R` is weakly nil-clean. -/
class IsGWNCRing : Prop where
  /-- Every non-unit is weakly nil-clean. -/
  isWeaklyNilCleanElem_of_not_isUnit : ∀ ⦃a : R⦄, ¬ IsUnit a → IsWeaklyNilCleanElem a

/-- Characterization of `IsGWNCRing`. -/
theorem isGWNCRing_iff : IsGWNCRing R ↔ ∀ ⦃a : R⦄, ¬ IsUnit a → IsWeaklyNilCleanElem a :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Set-inclusion characterization of `IsGWNCRing`: every non-unit belongs to
`\mathrm{Nil}(R) ± \mathrm{Id}(R)`. -/
theorem isGWNCRing_iff_subset :
    IsGWNCRing R ↔
      {a : R | ¬ IsUnit a} ⊆
        {x : R | ∃ q e : R, IsNilpotent q ∧ IsIdempotentElem e ∧ (x = q + e ∨ x = q - e)} := by
  rw [isGWNCRing_iff]
  refine ⟨fun h a ha ↦ isWeaklyNilCleanElem_iff_exists_nilpotent.mp (h ha), fun h a ha ↦ ?_⟩
  exact isWeaklyNilCleanElem_iff_exists_nilpotent.mpr (h ha)

variable (R) in
/-- A ring `R` is *UU* if every unit of `R` is unipotent (`u = 1 + n` with `n` nilpotent). -/
class IsUURing : Prop where
  /-- Every unit is unipotent. -/
  isUnipotentElement_of_isUnit : ∀ ⦃u : R⦄, IsUnit u → Ring.IsUnipotentElement u

/-- Characterization of `IsUURing`. -/
theorem isUURing_iff : IsUURing R ↔ ∀ ⦃u : R⦄, IsUnit u → Ring.IsUnipotentElement u :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Set-equality characterization of `IsUURing`: `U(R) = 1 + \mathrm{Nil}(R)`. -/
theorem isUURing_iff_units_eq :
    IsUURing R ↔ {u : R | IsUnit u} = {x : R | ∃ n : R, IsNilpotent n ∧ x = 1 + n} := by
  rw [isUURing_iff, Set.ext_iff]
  refine ⟨fun h x ↦ ⟨fun hx ↦ h hx, ?_⟩, fun h u hu ↦ (h u).mp hu⟩
  rintro ⟨n, hn, rfl⟩
  exact hn.isUnit_one_add

variable (R) in
/-- A ring `R` is *weakly UU* (*WUU*) if every unit `u : R` has the form `n + 1` or `n - 1`
for some nilpotent `n : R`. -/
class IsWUURing : Prop where
  /-- Every unit is `n + 1` or `n - 1` for a nilpotent `n`. -/
  exists_isNilpotent_of_isUnit :
    ∀ ⦃u : R⦄, IsUnit u → ∃ n : R, IsNilpotent n ∧ (u = n + 1 ∨ u = n - 1)

/-- Characterization of `IsWUURing`. -/
theorem isWUURing_iff :
    IsWUURing R ↔ ∀ ⦃u : R⦄, IsUnit u → ∃ n : R, IsNilpotent n ∧ (u = n + 1 ∨ u = n - 1) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Set-equality characterization of `IsWUURing`: `U(R) = \mathrm{Nil}(R) ± 1`. -/
theorem isWUURing_iff_units_eq :
    IsWUURing R ↔
      {u : R | IsUnit u} = {x : R | ∃ n : R, IsNilpotent n ∧ (x = n + 1 ∨ x = n - 1)} := by
  rw [isWUURing_iff, Set.ext_iff]
  refine ⟨fun h x ↦ ⟨fun hx ↦ h hx, ?_⟩, fun h u hu ↦ (h u).mp hu⟩
  rintro ⟨n, hn, rfl | rfl⟩
  · exact hn.isUnit_add_one
  · exact (neg_sub 1 n) ▸ hn.isUnit_one_sub.neg

variable (R) in
/-- A ring `R` is *UWNC* if every unit of `R` is weakly nil-clean. -/
class IsUWNCRing : Prop where
  /-- Every unit is weakly nil-clean. -/
  isWeaklyNilCleanElem_of_isUnit : ∀ ⦃u : R⦄, IsUnit u → IsWeaklyNilCleanElem u

/-- Characterization of `IsUWNCRing`. -/
theorem isUWNCRing_iff : IsUWNCRing R ↔ ∀ ⦃u : R⦄, IsUnit u → IsWeaklyNilCleanElem u :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- An element `a : R` is *weakly exchange* if there exists an idempotent `e ∈ a R` such that
`1 - e ∈ (1 - a) R` or `1 - e ∈ (1 + a) R`. -/
def IsWeaklyExchangeElem (a : R) : Prop :=
  ∃ e r s : R, IsIdempotentElem e ∧ e = a * r ∧ (1 - e = (1 - a) * s ∨ 1 - e = (1 + a) * s)

/-- Definitional unfolding of `IsWeaklyExchangeElem`. -/
theorem isWeaklyExchangeElem_def (a : R) :
    IsWeaklyExchangeElem a =
      (∃ e r s : R, IsIdempotentElem e ∧ e = a * r ∧
        (1 - e = (1 - a) * s ∨ 1 - e = (1 + a) * s)) :=
  rfl

/-- Characterization of `IsWeaklyExchangeElem`. -/
@[simp, grind =]
theorem isWeaklyExchangeElem_iff {a : R} :
    IsWeaklyExchangeElem a ↔
      ∃ e r s : R, IsIdempotentElem e ∧ e = a * r ∧
        (1 - e = (1 - a) * s ∨ 1 - e = (1 + a) * s) :=
  Iff.rfl

variable (R) in
/-- A ring `R` is *weakly exchange* if every element of `R` is weakly exchange. -/
class IsWeaklyExchangeRing : Prop where
  /-- Every element of a weakly exchange ring is weakly exchange. -/
  isWeaklyExchangeElem : ∀ a : R, IsWeaklyExchangeElem a

/-- Characterization of `IsWeaklyExchangeRing`. -/
theorem isWeaklyExchangeRing_iff :
    IsWeaklyExchangeRing R ↔ ∀ a : R, IsWeaklyExchangeElem a :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- A ring `R` is an *NR ring* if its set of nilpotent elements forms a non-unital subring of
`R` (equivalently, is closed under addition and multiplication). -/
class IsNRRing : Prop where
  /-- The sum of two nilpotent elements is nilpotent. -/
  add_mem : ∀ ⦃x y : R⦄, IsNilpotent x → IsNilpotent y → IsNilpotent (x + y)
  /-- The product of two nilpotent elements is nilpotent. -/
  mul_mem : ∀ ⦃x y : R⦄, IsNilpotent x → IsNilpotent y → IsNilpotent (x * y)

/-- Characterization of `IsNRRing`. -/
theorem isNRRing_iff :
    IsNRRing R ↔
      (∀ ⦃x y : R⦄, IsNilpotent x → IsNilpotent y → IsNilpotent (x + y)) ∧
        (∀ ⦃x y : R⦄, IsNilpotent x → IsNilpotent y → IsNilpotent (x * y)) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Subring characterization of `IsNRRing`: `\mathrm{Nil}(R)` is the carrier of a
`NonUnitalSubring R`. -/
theorem isNRRing_iff_exists_nonUnitalSubring :
    IsNRRing R ↔ ∃ S : NonUnitalSubring R, (S : Set R) = {x : R | IsNilpotent x} := by
  refine ⟨fun h ↦ ⟨{
      carrier := {x : R | IsNilpotent x}
      zero_mem' := IsNilpotent.zero
      add_mem' := fun hx hy ↦ h.add_mem hx hy
      neg_mem' := fun hx ↦ hx.neg
      mul_mem' := fun hx hy ↦ h.mul_mem hx hy }, rfl⟩, ?_⟩
  rintro ⟨S, hS⟩
  refine ⟨fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_⟩
  · have hxS : x ∈ S := (Set.ext_iff.mp hS x).mpr hx
    have hyS : y ∈ S := (Set.ext_iff.mp hS y).mpr hy
    exact (Set.ext_iff.mp hS (x + y)).mp (S.add_mem hxS hyS)
  · have hxS : x ∈ S := (Set.ext_iff.mp hS x).mpr hx
    have hyS : y ∈ S := (Set.ext_iff.mp hS y).mpr hy
    exact (Set.ext_iff.mp hS (x * y)).mp (S.mul_mem hxS hyS)

/-- Every NI ring is an NR ring, since `\mathrm{Nil}(R)` is a two-sided ideal. -/
theorem isNRRing_of_isNI [Ring.IsNI R] : IsNRRing R where
  add_mem _ _ hx hy := (Ring.isNI_iff_add_and_mul_mem.mp inferInstance).1 hx hy
  mul_mem _ _ hx _hy := (Ring.isNI_iff_add_and_mul_mem.mp inferInstance).2.2 _ hx

variable (R) in
/-- A ring `R` is *strongly regular* if for every `r : R` there exists `x : R` with
`r ^ 2 * x = r`. -/
class IsStronglyRegularRing : Prop where
  /-- Every element `r` satisfies `r ^ 2 * x = r` for some `x`. -/
  exists_sq_mul_eq : ∀ r : R, ∃ x : R, r ^ 2 * x = r

/-- Characterization of `IsStronglyRegularRing`. -/
theorem isStronglyRegularRing_iff :
    IsStronglyRegularRing R ↔ ∀ r : R, ∃ x : R, r ^ 2 * x = r :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Every strongly regular ring is reduced. -/
theorem IsStronglyRegularRing.isReduced [hR : IsStronglyRegularRing R] : IsReduced R := by
  have hsq : ∀ y : R, y ^ 2 = 0 → y = 0 := fun y hy ↦ by
    obtain ⟨x, hx⟩ := hR.exists_sq_mul_eq y
    rw [hy, zero_mul] at hx
    exact hx.symm
  have hpow : ∀ (n : ℕ) (r : R), r ^ n = 0 → r = 0 := fun n ↦ by
    induction n with
    | zero =>
      intro r hr
      rw [pow_zero] at hr
      calc r = r * 1 := (mul_one r).symm
        _ = 0 := by rw [hr, mul_zero]
    | succ n ih =>
      intro r hr
      cases n with
      | zero => simpa using hr
      | succ k =>
        apply ih
        apply hsq
        calc (r ^ (k + 1)) ^ 2 = r ^ (k + 2) * r ^ k := by
              rw [sq, ← pow_add, ← pow_add]
              congr 1
              omega
          _ = 0 := by rw [hr, zero_mul]
  exact ⟨fun x ⟨n, hn⟩ ↦ hpow n x hn⟩

/-- Every strongly regular ring is von Neumann regular. -/
theorem IsStronglyRegularRing.isVonNeumannRegular [hR : IsStronglyRegularRing R] :
    Ring.IsVonNeumannRegular R := by
  have hred : IsReduced R := IsStronglyRegularRing.isReduced
  refine ⟨fun r ↦ ?_⟩
  obtain ⟨x, hx⟩ := hR.exists_sq_mul_eq r
  have h1 : r * (r * x - 1) = 0 := by
    calc r * (r * x - 1) = r ^ 2 * x - r := by rw [sq]; noncomm_ring
      _ = 0 := sub_eq_zero.mpr hx
  have h2 : ((r * x - 1) * r) ^ 2 = 0 := by
    calc ((r * x - 1) * r) ^ 2 = (r * x - 1) * (r * (r * x - 1)) * r := by
          rw [sq]; noncomm_ring
      _ = 0 := by rw [h1, mul_zero, zero_mul]
  have h3 : (r * x - 1) * r = 0 := hred.eq_zero _ ⟨2, h2⟩
  refine ⟨x, ?_⟩
  have h4 : r * x * r - r = 0 := by simpa [sub_mul, one_mul] using h3
  exact sub_eq_zero.mp h4

variable (R) in
/-- Prop-valued predicate asserting that every element of `R` is idempotent. -/
class IsBooleanRing : Prop where
  /-- Every element of a Boolean ring is idempotent. -/
  isIdempotentElem : ∀ r : R, IsIdempotentElem r

/-- Characterization of `IsBooleanRing`. -/
theorem isBooleanRing_iff : IsBooleanRing R ↔ ∀ r : R, IsIdempotentElem r :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Construct Mathlib's `BooleanRing R` from `IsBooleanRing R`. -/
@[instance_reducible]
def IsBooleanRing.toBooleanRing [hR : IsBooleanRing R] : BooleanRing R :=
  { (inferInstance : Ring R) with isIdempotentElem := hR.1 }

/-- Obtain `IsBooleanRing B` from Mathlib's `BooleanRing B`. -/
theorem isBooleanRing_of_booleanRing (B : Type*) [BooleanRing B] : IsBooleanRing B :=
  ⟨BooleanRing.isIdempotentElem⟩

/-- Every Boolean ring is strongly nil-clean. -/
theorem IsBooleanRing.isStronglyNilCleanRing [hR : IsBooleanRing R] :
    Ring.IsStronglyNilCleanRing R :=
  @BooleanRing.toIsStronglyNilCleanRing R (@IsBooleanRing.toBooleanRing R _ hR)

/-- An element `v : R` is an *involution* if `v ^ 2 = 1`. -/
def IsInvolutionElem (v : R) : Prop := v ^ 2 = 1

/-- Definitional unfolding of `IsInvolutionElem`. -/
theorem isInvolutionElem_def (v : R) : IsInvolutionElem v = (v ^ 2 = 1) := rfl

/-- Characterization of `IsInvolutionElem`. -/
@[simp, grind =]
theorem isInvolutionElem_iff {v : R} : IsInvolutionElem v ↔ v ^ 2 = 1 := Iff.rfl

variable (R) in
/-- A ring `R` is an *IU ring* if for every `a : R`, either `a` or `-a` is the sum of an
involution and a unipotent. -/
class IsIURing : Prop where
  /-- Either `a` or `-a` decomposes as `v + u` with `v` an involution and `u` unipotent. -/
  exists_involution_unipotent :
    ∀ a : R,
      (∃ v u : R, IsInvolutionElem v ∧ Ring.IsUnipotentElement u ∧ a = v + u) ∨
        (∃ v u : R, IsInvolutionElem v ∧ Ring.IsUnipotentElement u ∧ -a = v + u)

/-- Characterization of `IsIURing`. -/
theorem isIURing_iff :
    IsIURing R ↔
      ∀ a : R,
        (∃ v u : R, IsInvolutionElem v ∧ Ring.IsUnipotentElement u ∧ a = v + u) ∨
          (∃ v u : R, IsInvolutionElem v ∧ Ring.IsUnipotentElement u ∧ -a = v + u) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

end Defs

/-- Equivalence between `IsBooleanRing R` and the existence of a compatible `BooleanRing R`
extending the ambient `Ring R` structure. -/
theorem isBooleanRing_iff_exists_booleanRing {R : Type*} [inst : Ring R] :
    IsBooleanRing R ↔ ∃ h : BooleanRing R, h.toRing = inst :=
  ⟨fun h ↦ ⟨@IsBooleanRing.toBooleanRing R inst h, rfl⟩, fun ⟨h, heq⟩ ↦ by
    subst heq
    exact ⟨@BooleanRing.isIdempotentElem R h⟩⟩

/-! ### Elementwise Properties, Homomorphism Preservation, and Subsingleton Instances -/

section ElementwiseAndPreservation

variable {R S : Type*} [Ring R] [Ring S]

/-- Every nil-clean element is weakly nil-clean. -/
theorem IsWeaklyNilCleanElem.of_isNilCleanElement {a : R} (ha : Ring.IsNilCleanElement a) :
    IsWeaklyNilCleanElem a := by
  obtain ⟨e, n, he, hn, rfl⟩ := ha
  exact ⟨e, he, Or.inl (by simpa using hn)⟩

/-- Every clean element is weakly clean. -/
theorem IsWeaklyCleanElem.of_isCleanElem {r : R} (hr : Ring.IsCleanElem r) :
    IsWeaklyCleanElem r := by
  obtain ⟨e, u, he, hu, rfl⟩ := hr
  exact ⟨e, he, Or.inl (by simpa using hu)⟩

/-- Every unit is weakly clean (`u - 0 = u`). -/
theorem IsWeaklyCleanElem.of_isUnit {u : R} (hu : IsUnit u) : IsWeaklyCleanElem u :=
  ⟨0, IsIdempotentElem.zero, Or.inl (by simpa using hu)⟩

/-- `0` is weakly clean (`0 = 1 + (-1)`). -/
theorem IsWeaklyCleanElem.zero : IsWeaklyCleanElem (0 : R) :=
  IsWeaklyCleanElem.of_isCleanElem Ring.isCleanElem_zero

/-- `1` is weakly clean (`1 = 0 + 1`). -/
theorem IsWeaklyCleanElem.one : IsWeaklyCleanElem (1 : R) :=
  IsWeaklyCleanElem.of_isUnit isUnit_one

/-- `0` is weakly nil-clean (`0 - 0 = 0`). -/
theorem IsWeaklyNilCleanElem.zero : IsWeaklyNilCleanElem (0 : R) :=
  IsWeaklyNilCleanElem.of_isNilCleanElement
    Ring.isStronglyNilCleanElement_zero.isNilCleanElement

/-- `1` is weakly nil-clean (`1 - 1 = 0`). -/
theorem IsWeaklyNilCleanElem.one : IsWeaklyNilCleanElem (1 : R) :=
  IsWeaklyNilCleanElem.of_isNilCleanElement
    Ring.isStronglyNilCleanElement_one.isNilCleanElement

/-- Negation preserves weakly nil-clean elements. -/
theorem IsWeaklyNilCleanElem.neg {a : R} (ha : IsWeaklyNilCleanElem a) :
    IsWeaklyNilCleanElem (-a) := by
  obtain ⟨e, he, hsub | hadd⟩ := ha
  · refine ⟨e, he, Or.inr ?_⟩
    have heq : -a + e = -(a - e) := by abel
    exact heq ▸ hsub.neg
  · refine ⟨e, he, Or.inl ?_⟩
    have heq : -a - e = -(a + e) := by abel
    exact heq ▸ hadd.neg

/-- `IsWeaklyNilCleanElem (-a) ↔ IsWeaklyNilCleanElem a`. -/
theorem isWeaklyNilCleanElem_neg_iff {a : R} :
    IsWeaklyNilCleanElem (-a) ↔ IsWeaklyNilCleanElem a :=
  ⟨fun h ↦ neg_neg a ▸ h.neg, IsWeaklyNilCleanElem.neg⟩

/-- Negation preserves weakly clean elements. -/
theorem IsWeaklyCleanElem.neg {r : R} (hr : IsWeaklyCleanElem r) :
    IsWeaklyCleanElem (-r) := by
  obtain ⟨e, he, hsub | hadd⟩ := hr
  · refine ⟨e, he, Or.inr ?_⟩
    have heq : -r + e = -(r - e) := by abel
    exact heq ▸ hsub.neg
  · refine ⟨e, he, Or.inl ?_⟩
    have heq : -r - e = -(r + e) := by abel
    exact heq ▸ hadd.neg

/-- `IsWeaklyCleanElem (-r) ↔ IsWeaklyCleanElem r`. -/
theorem isWeaklyCleanElem_neg_iff {r : R} :
    IsWeaklyCleanElem (-r) ↔ IsWeaklyCleanElem r :=
  ⟨fun h ↦ neg_neg r ▸ h.neg, IsWeaklyCleanElem.neg⟩

/-- If `a` is weakly nil-clean, then `-a` is weakly clean. -/
theorem IsWeaklyNilCleanElem.isWeaklyCleanElem_neg {a : R} (ha : IsWeaklyNilCleanElem a) :
    IsWeaklyCleanElem (-a) := by
  obtain ⟨e, he, hsub | hadd⟩ := ha
  · refine ⟨1 - e, he.one_sub, Or.inl ?_⟩
    have heq : -a - (1 - e) = -(1 + (a - e)) := by abel
    exact heq ▸ hsub.isUnit_one_add.neg
  · refine ⟨1 - e, he.one_sub, Or.inr ?_⟩
    have heq : -a + (1 - e) = 1 - (a + e) := by abel
    exact heq ▸ hadd.isUnit_one_sub

/-- Every weakly clean element is weakly exchange. -/
theorem IsWeaklyCleanElem.isWeaklyExchangeElem {a : R} (ha : IsWeaklyCleanElem a) :
    IsWeaklyExchangeElem a := by
  obtain ⟨g, hg, hsub | hadd⟩ := ha
  · obtain ⟨u, hu⟩ := hsub
    refine ⟨(u : R) * (1 - g) * ↑u⁻¹, (1 - g) * ↑u⁻¹, -g * ↑u⁻¹, ?_, ?_, Or.inl ?_⟩
    · rw [IsIdempotentElem]
      calc ((u : R) * (1 - g) * ↑u⁻¹) * ((u : R) * (1 - g) * ↑u⁻¹)
          = (u : R) * (1 - g) * (↑u⁻¹ * (u : R)) * (1 - g) * ↑u⁻¹ := by simp only [mul_assoc]
        _ = (u : R) * ((1 - g) * (1 - g)) * ↑u⁻¹ := by
            rw [u.inv_mul, mul_one]; simp only [mul_assoc]
        _ = (u : R) * (1 - g) * ↑u⁻¹ := by rw [hg.one_sub.eq]
    · have ha_eq : a = (u : R) + g := by rw [hu, sub_add_cancel]
      rw [ha_eq, add_mul, ← mul_assoc g, hg.mul_one_sub_self, zero_mul, add_zero, mul_assoc]
    · have ha_eq : 1 - a = (1 - g) - (u : R) := by
        have h : (u : R) = a - g := hu
        abel_nf
        rw [h]
        abel
      have hleft : 1 - (u : R) * (1 - g) * ↑u⁻¹ = (u : R) * g * ↑u⁻¹ := by
        calc 1 - (u : R) * (1 - g) * ↑u⁻¹
            = (u : R) * (1 : R) * ↑u⁻¹ - (u : R) * (1 - g) * ↑u⁻¹ := by
              rw [mul_one, u.mul_inv]
          _ = (u : R) * g * ↑u⁻¹ := by noncomm_ring
      rw [hleft, ha_eq, sub_mul, ← mul_assoc (1 - g), mul_neg, hg.one_sub_mul_self, neg_zero,
        zero_mul, zero_sub]
      noncomm_ring
  · obtain ⟨u, hu⟩ := hadd
    refine ⟨(u : R) * (1 - g) * ↑u⁻¹, (1 - g) * ↑u⁻¹, g * ↑u⁻¹, ?_, ?_, Or.inr ?_⟩
    · rw [IsIdempotentElem]
      calc ((u : R) * (1 - g) * ↑u⁻¹) * ((u : R) * (1 - g) * ↑u⁻¹)
          = (u : R) * (1 - g) * (↑u⁻¹ * (u : R)) * (1 - g) * ↑u⁻¹ := by simp only [mul_assoc]
        _ = (u : R) * ((1 - g) * (1 - g)) * ↑u⁻¹ := by
            rw [u.inv_mul, mul_one]; simp only [mul_assoc]
        _ = (u : R) * (1 - g) * ↑u⁻¹ := by rw [hg.one_sub.eq]
    · have ha_eq : a = (u : R) - g := by rw [hu, add_sub_cancel_right]
      rw [ha_eq, sub_mul, ← mul_assoc g, hg.mul_one_sub_self, zero_mul, sub_zero, mul_assoc]
    · have ha_eq : 1 + a = (1 - g) + (u : R) := by
        have h : (u : R) = a + g := hu
        abel_nf
        rw [h]
        abel
      have hleft : 1 - (u : R) * (1 - g) * ↑u⁻¹ = (u : R) * g * ↑u⁻¹ := by
        calc 1 - (u : R) * (1 - g) * ↑u⁻¹
            = (u : R) * (1 : R) * ↑u⁻¹ - (u : R) * (1 - g) * ↑u⁻¹ := by
              rw [mul_one, u.mul_inv]
          _ = (u : R) * g * ↑u⁻¹ := by noncomm_ring
      rw [hleft, ha_eq, add_mul, ← mul_assoc (1 - g), hg.one_sub_mul_self, zero_mul, zero_add]
      simp only [mul_assoc]

/-- Every (left) exchange element in `R` is right-sided weakly exchange. -/
theorem isWeaklyExchangeElem_of_isExchangeElem {x : R} (hx : Ring.IsExchangeElem x) :
    IsWeaklyExchangeElem x := by
  obtain ⟨e, he, he_x, he_1x⟩ := hx
  obtain ⟨a₀, ha₀⟩ := Submodule.mem_span_singleton.mp he_x
  obtain ⟨b₀, hb₀⟩ := Submodule.mem_span_singleton.mp he_1x
  change a₀ * x = e at ha₀
  change b₀ * (1 - x) = 1 - e at hb₀
  let a := e * a₀
  let b := (1 - e) * b₀
  have hax : a * x = e := by rw [mul_assoc, ha₀, he.eq]
  have hb1x : b * (1 - x) = 1 - e := by rw [mul_assoc, hb₀, he.one_sub.eq]
  have hea : e * a = a := by dsimp [a]; rw [← mul_assoc, he.eq]
  have heb : e * b = 0 := by dsimp [b]; rw [← mul_assoc, he.mul_one_sub_self, zero_mul]
  let c := a - b
  let r := 1 + (1 - x) * c
  let s := 1 - x * c
  have hsum : x * r + (1 - x) * s = 1 := by
    dsimp [r, s]
    noncomm_ring
  have h1f : 1 - x * r = (1 - x) * s := sub_eq_of_eq_add' hsum.symm
  have hmid : (1 + (1 - x) * c) * (1 - x) = (1 - x) * a := by
    have hc1x : c * (1 - x) = a - 1 := by
      dsimp [c]
      calc (a - b) * (1 - x) = a - a * x - b * (1 - x) := by noncomm_ring
        _ = a - e - (1 - e) := by rw [hax, hb1x]
        _ = a - 1 := by abel
    calc (1 + (1 - x) * c) * (1 - x) = (1 - x) + (1 - x) * (c * (1 - x)) := by noncomm_ring
      _ = (1 - x) + (1 - x) * (a - 1) := by rw [hc1x]
      _ = (1 - x) * a := by noncomm_ring
  have has : a * s = 0 := by
    dsimp [s, c]
    calc a * (1 - x * (a - b)) = a - (a * x) * (a - b) := by noncomm_ring
      _ = a - (e * a - e * b) := by rw [hax]; noncomm_ring
      _ = 0 := by rw [hea, heb, sub_zero, sub_self]
  have hmul : (x * r) * (1 - x * r) = 0 := by
    rw [h1f]
    calc x * r * ((1 - x) * s) = x * (r * (1 - x)) * s := by simp only [mul_assoc]
      _ = x * ((1 - x) * a) * s := by rw [hmid]
      _ = x * (1 - x) * (a * s) := by simp only [mul_assoc]
      _ = 0 := by rw [has, mul_zero]
  exact ⟨x * r, r, s, isIdempotentElem_iff_mul_one_sub_self.mpr hmul, rfl, Or.inl h1f⟩

/-- Ring homomorphisms preserve weakly nil-clean elements. -/
theorem IsWeaklyNilCleanElem.map (φ : R →+* S) {a : R} (ha : IsWeaklyNilCleanElem a) :
    IsWeaklyNilCleanElem (φ a) := by
  obtain ⟨e, he, hsub | hadd⟩ := ha
  · exact ⟨φ e, he.map φ, Or.inl (by rw [← map_sub]; exact hsub.map φ)⟩
  · exact ⟨φ e, he.map φ, Or.inr (by rw [← map_add]; exact hadd.map φ)⟩

/-- Ring homomorphisms preserve weakly clean elements. -/
theorem IsWeaklyCleanElem.map (φ : R →+* S) {r : R} (hr : IsWeaklyCleanElem r) :
    IsWeaklyCleanElem (φ r) := by
  obtain ⟨e, he, hsub | hadd⟩ := hr
  · exact ⟨φ e, he.map φ, Or.inl (by rw [← map_sub]; exact hsub.map φ)⟩
  · exact ⟨φ e, he.map φ, Or.inr (by rw [← map_add]; exact hadd.map φ)⟩

/-- Ring homomorphisms preserve weakly exchange elements. -/
theorem IsWeaklyExchangeElem.map (φ : R →+* S) {a : R} (ha : IsWeaklyExchangeElem a) :
    IsWeaklyExchangeElem (φ a) := by
  obtain ⟨e, r, s, he, her, h1e | h1e⟩ := ha
  · refine ⟨φ e, φ r, φ s, he.map φ, by rw [← map_mul, her], Or.inl ?_⟩
    rw [← map_one φ, ← map_sub, ← map_sub, ← map_mul, h1e]
  · refine ⟨φ e, φ r, φ s, he.map φ, by rw [← map_mul, her], Or.inr ?_⟩
    rw [← map_one φ, ← map_sub, ← map_add, ← map_mul, h1e]

/-- Surjective ring homomorphisms preserve `IsWeaklyNilCleanRing`. -/
theorem IsWeaklyNilCleanRing.of_surjective [IsWeaklyNilCleanRing R] (φ : R →+* S)
    (hφ : Function.Surjective φ) : IsWeaklyNilCleanRing S :=
  ⟨fun y ↦ by obtain ⟨x, rfl⟩ := hφ y; exact (IsWeaklyNilCleanRing.isWeaklyNilCleanElem x).map φ⟩

/-- Surjective ring homomorphisms preserve `IsWeaklyCleanRing`. -/
theorem IsWeaklyCleanRing.of_surjective [IsWeaklyCleanRing R] (φ : R →+* S)
    (hφ : Function.Surjective φ) : IsWeaklyCleanRing S :=
  ⟨fun y ↦ by obtain ⟨x, rfl⟩ := hφ y; exact (IsWeaklyCleanRing.isWeaklyCleanElem x).map φ⟩

/-- Surjective ring homomorphisms preserve `IsWeaklyExchangeRing`. -/
theorem IsWeaklyExchangeRing.of_surjective [IsWeaklyExchangeRing R] (φ : R →+* S)
    (hφ : Function.Surjective φ) : IsWeaklyExchangeRing S :=
  ⟨fun y ↦ by obtain ⟨x, rfl⟩ := hφ y; exact (IsWeaklyExchangeRing.isWeaklyExchangeElem x).map φ⟩

/-- Surjective ring homomorphisms preserve `IsGSNCRing`. -/
theorem IsGSNCRing.of_surjective [IsGSNCRing R] (φ : R →+* S)
    (hφ : Function.Surjective φ) : IsGSNCRing S :=
  ⟨fun b hb ↦ by
    obtain ⟨a, rfl⟩ := hφ b
    have ha : ¬ IsUnit a := fun hua ↦ hb (hua.map φ)
    exact (IsGSNCRing.isStronglyNilCleanElement_of_not_isUnit ha).map φ⟩

/-- Surjective ring homomorphisms preserve `IsGNCRing`. -/
theorem IsGNCRing.of_surjective [IsGNCRing R] (φ : R →+* S)
    (hφ : Function.Surjective φ) : IsGNCRing S :=
  ⟨fun b hb ↦ by
    obtain ⟨a, rfl⟩ := hφ b
    have ha : ¬ IsUnit a := fun hua ↦ hb (hua.map φ)
    exact (IsGNCRing.isNilCleanElement_of_not_isUnit ha).map φ⟩

/-- Surjective ring homomorphisms preserve `IsGWNCRing`. -/
theorem IsGWNCRing.of_surjective [IsGWNCRing R] (φ : R →+* S)
    (hφ : Function.Surjective φ) : IsGWNCRing S :=
  ⟨fun b hb ↦ by
    obtain ⟨a, rfl⟩ := hφ b
    have ha : ¬ IsUnit a := fun hua ↦ hb (hua.map φ)
    exact (IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit ha).map φ⟩

/-- Ring equivalences preserve `IsGWNCRing`. -/
theorem isGWNCRing_of_ringEquiv [IsGWNCRing R] (e : R ≃+* S) : IsGWNCRing S :=
  IsGWNCRing.of_surjective e.toRingHom e.surjective

/-- Ring equivalences preserve and reflect `IsGWNCRing`. -/
theorem isGWNCRing_iff_of_ringEquiv (e : R ≃+* S) : IsGWNCRing R ↔ IsGWNCRing S :=
  ⟨fun _ ↦ isGWNCRing_of_ringEquiv e, fun _ ↦ isGWNCRing_of_ringEquiv e.symm⟩

/-- Ring equivalences preserve and reflect `IsGNCRing`. -/
theorem isGNCRing_iff_of_ringEquiv (e : R ≃+* S) : IsGNCRing R ↔ IsGNCRing S :=
  ⟨fun _ ↦ IsGNCRing.of_surjective e.toRingHom e.surjective,
    fun _ ↦ IsGNCRing.of_surjective e.symm.toRingHom e.symm.surjective⟩

/-- Ring equivalences preserve and reflect `IsGSNCRing`. -/
theorem isGSNCRing_iff_of_ringEquiv (e : R ≃+* S) : IsGSNCRing R ↔ IsGSNCRing S :=
  ⟨fun _ ↦ IsGSNCRing.of_surjective e.toRingHom e.surjective,
    fun _ ↦ IsGSNCRing.of_surjective e.symm.toRingHom e.symm.surjective⟩

/-- Ring equivalences preserve and reflect `IsWeaklyNilCleanRing`. -/
theorem isWeaklyNilCleanRing_iff_of_ringEquiv (e : R ≃+* S) :
    IsWeaklyNilCleanRing R ↔ IsWeaklyNilCleanRing S :=
  ⟨fun _ ↦ IsWeaklyNilCleanRing.of_surjective e.toRingHom e.surjective,
    fun _ ↦ IsWeaklyNilCleanRing.of_surjective e.symm.toRingHom e.symm.surjective⟩

/-- Ring equivalences preserve and reflect `IsWeaklyCleanRing`. -/
theorem isWeaklyCleanRing_iff_of_ringEquiv (e : R ≃+* S) :
    IsWeaklyCleanRing R ↔ IsWeaklyCleanRing S :=
  ⟨fun _ ↦ IsWeaklyCleanRing.of_surjective e.toRingHom e.surjective,
    fun _ ↦ IsWeaklyCleanRing.of_surjective e.symm.toRingHom e.symm.surjective⟩

section Subsingleton

/-- Every subsingleton ring is strongly weakly nil-clean. -/
instance instIsStronglyWeaklyNilCleanRingOfSubsingleton [Subsingleton R] :
    IsStronglyWeaklyNilCleanRing R :=
  ⟨fun a ↦ Or.inl (Ring.IsStronglyNilCleanRing.isStronglyNilCleanElement a)⟩

/-- Every subsingleton ring is a UU ring. -/
instance instIsUURingOfSubsingleton [Subsingleton R] : IsUURing R :=
  ⟨fun u _ ↦ ⟨0, IsNilpotent.zero, Subsingleton.elim u (1 + 0)⟩⟩

/-- Every subsingleton ring is an NR ring. -/
instance instIsNRRingOfSubsingleton [Subsingleton R] : IsNRRing R :=
  ⟨fun _ _ _ _ ↦ ⟨1, Subsingleton.elim _ 0⟩, fun _ _ _ _ ↦ ⟨1, Subsingleton.elim _ 0⟩⟩

/-- Every subsingleton ring is strongly regular. -/
instance instIsStronglyRegularRingOfSubsingleton [Subsingleton R] : IsStronglyRegularRing R :=
  ⟨fun r ↦ ⟨0, Subsingleton.elim _ r⟩⟩

/-- Every subsingleton ring is a Boolean ring. -/
instance instIsBooleanRingOfSubsingleton [Subsingleton R] : IsBooleanRing R :=
  ⟨fun r ↦ Subsingleton.elim (r * r) r⟩

/-- Every subsingleton ring is an IU ring. -/
instance instIsIURingOfSubsingleton [Subsingleton R] : IsIURing R :=
  ⟨fun a ↦ Or.inl ⟨0, 0, Subsingleton.elim _ 1, ⟨0, IsNilpotent.zero, Subsingleton.elim 0 (1 + 0)⟩,
    Subsingleton.elim a (0 + 0)⟩⟩

end Subsingleton

end ElementwiseAndPreservation

/-! ### Diagram Implications -/

section DiagramImplications

variable {R : Type*} [Ring R]

/-- Arrow 1: Every strongly nil-clean ring is GSNC. -/
instance (priority := 100) instIsGSNCRingOfIsStronglyNilCleanRing
    [Ring.IsStronglyNilCleanRing R] : IsGSNCRing R :=
  ⟨fun a _ ↦ Ring.IsStronglyNilCleanRing.isStronglyNilCleanElement a⟩

/-- Arrow 2: Every GSNC ring is strongly clean. -/
scoped instance (priority := 100) instIsStronglyCleanRingOfIsGSNCRing [IsGSNCRing R] :
    Ring.IsStronglyCleanRing R where
  isStronglyCleanElem a := by
    by_cases ha : IsUnit a
    · exact Ring.isStronglyCleanElem_of_isUnit ha
    · exact (IsGSNCRing.isStronglyNilCleanElement_of_not_isUnit
        ha).exists_isIdempotentElem_isUnit_commute_add

/-- Arrow 3: Every nil-clean ring is GNC. -/
instance (priority := 100) instIsGNCRingOfIsNilCleanRing [Ring.IsNilCleanRing R] : IsGNCRing R :=
  ⟨fun a _ ↦ Ring.IsNilCleanRing.isNilCleanElement a⟩

/-- Arrow 4: Every GNC ring is clean. -/
scoped instance (priority := 100) instIsCleanRingOfIsGNCRing [IsGNCRing R] :
    Ring.IsCleanRing R where
  isCleanElem a := by
    by_cases ha : IsUnit (a - 1)
    · exact ⟨1, a - 1, IsIdempotentElem.one, ha, (add_sub_cancel 1 a).symm⟩
    · obtain ⟨e, q, he, hq, ha1⟩ := IsGNCRing.isNilCleanElement_of_not_isUnit ha
      refine ⟨e, 1 + q, he, hq.isUnit_one_add, ?_⟩
      calc a = (a - 1) + 1 := (sub_add_cancel a 1).symm
        _ = (e + q) + 1 := by rw [ha1]
        _ = e + (1 + q) := by abel

/-- Arrow 5: Every weakly nil-clean ring is GWNC. -/
instance (priority := 100) instIsGWNCRingOfIsWeaklyNilCleanRing [IsWeaklyNilCleanRing R] :
    IsGWNCRing R :=
  ⟨fun a _ ↦ IsWeaklyNilCleanRing.isWeaklyNilCleanElem a⟩

/-- Arrow 6: Every GWNC ring is weakly clean. -/
theorem isWeaklyCleanRing_of_isGWNCRing [IsGWNCRing R] : IsWeaklyCleanRing R where
  isWeaklyCleanElem a := by
    by_cases ha : IsUnit a
    · exact IsWeaklyCleanElem.of_isUnit ha
    · have hneg : ¬ IsUnit (-a) := (IsUnit.neg_iff a).not.mpr ha
      simpa using (IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit hneg).isWeaklyCleanElem_neg

/-- Arrow 6 (instance form): Every GWNC ring is weakly clean. -/
instance (priority := 100) instIsWeaklyCleanRingOfIsGWNCRing [IsGWNCRing R] :
    IsWeaklyCleanRing R :=
  isWeaklyCleanRing_of_isGWNCRing

/-- Arrow 8: Every nil-clean ring is weakly nil-clean. -/
instance (priority := 100) instIsWeaklyNilCleanRingOfIsNilCleanRing [Ring.IsNilCleanRing R] :
    IsWeaklyNilCleanRing R :=
  ⟨fun a ↦ IsWeaklyNilCleanElem.of_isNilCleanElement (Ring.IsNilCleanRing.isNilCleanElement a)⟩

/-- Arrow 9: Every GSNC ring is GNC. -/
instance (priority := 100) instIsGNCRingOfIsGSNCRing [IsGSNCRing R] : IsGNCRing R :=
  ⟨fun _ ha ↦ (IsGSNCRing.isStronglyNilCleanElement_of_not_isUnit ha).isNilCleanElement⟩

/-- Arrow 10: Every GNC ring is GWNC. -/
instance (priority := 100) instIsGWNCRingOfIsGNCRing [IsGNCRing R] : IsGWNCRing R :=
  ⟨fun _ ha ↦ IsWeaklyNilCleanElem.of_isNilCleanElement
    (IsGNCRing.isNilCleanElement_of_not_isUnit ha)⟩

/-- Arrow 12: Every clean ring is weakly clean. -/
instance (priority := 100) instIsWeaklyCleanRingOfIsCleanRing [Ring.IsCleanRing R] :
    IsWeaklyCleanRing R :=
  ⟨fun r ↦ IsWeaklyCleanElem.of_isCleanElem (Ring.IsCleanRing.isCleanElem r)⟩

/-- Every weakly clean ring is weakly exchange. -/
instance (priority := 100) instIsWeaklyExchangeRingOfIsWeaklyCleanRing [IsWeaklyCleanRing R] :
    IsWeaklyExchangeRing R :=
  ⟨fun a ↦ (IsWeaklyCleanRing.isWeaklyCleanElem a).isWeaklyExchangeElem⟩

/-- Every exchange ring is weakly exchange. -/
instance (priority := 100) instIsWeaklyExchangeRingOfIsExchangeRing [Ring.IsExchangeRing R] :
    IsWeaklyExchangeRing R :=
  ⟨fun a ↦ isWeaklyExchangeElem_of_isExchangeElem (Ring.IsExchangeRing.isExchangeElem a)⟩

/-- Every strongly nil-clean ring is strongly weakly nil-clean. -/
instance (priority := 100) instIsStronglyWeaklyNilCleanRingOfIsStronglyNilCleanRing
    [Ring.IsStronglyNilCleanRing R] : IsStronglyWeaklyNilCleanRing R :=
  ⟨fun a ↦ Or.inl (Ring.IsStronglyNilCleanRing.isStronglyNilCleanElement a)⟩

/-- Every strongly clean ring is strongly weakly clean. -/
instance (priority := 100) instIsStronglyWeaklyCleanRingOfIsStronglyCleanRing
    [Ring.IsStronglyCleanRing R] : IsStronglyWeaklyCleanRing R :=
  ⟨fun a ↦ Or.inl (Ring.IsStronglyCleanRing.isStronglyCleanElem a)⟩

/-- Every strongly weakly nil-clean ring is weakly nil-clean. -/
instance (priority := 100) instIsWeaklyNilCleanRingOfIsStronglyWeaklyNilCleanRing
    [IsStronglyWeaklyNilCleanRing R] : IsWeaklyNilCleanRing R where
  isWeaklyNilCleanElem a := by
    rcases IsStronglyWeaklyNilCleanRing.isStronglyNilCleanElement_or_neg a with ha | ha
    · exact IsWeaklyNilCleanElem.of_isNilCleanElement ha.isNilCleanElement
    · exact isWeaklyNilCleanElem_neg_iff.mp
        (IsWeaklyNilCleanElem.of_isNilCleanElement ha.isNilCleanElement)

/-- Every strongly weakly nil-clean ring is strongly weakly clean. -/
instance (priority := 100) instIsStronglyWeaklyCleanRingOfIsStronglyWeaklyNilCleanRing
    [IsStronglyWeaklyNilCleanRing R] : IsStronglyWeaklyCleanRing R where
  isStronglyCleanElem_or_neg a := by
    rcases IsStronglyWeaklyNilCleanRing.isStronglyNilCleanElement_or_neg a with ha | ha
    · exact Or.inl ha.exists_isIdempotentElem_isUnit_commute_add
    · exact Or.inr ha.exists_isIdempotentElem_isUnit_commute_add

/-- Every strongly weakly clean ring is weakly clean. -/
instance (priority := 100) instIsWeaklyCleanRingOfIsStronglyWeaklyCleanRing
    [IsStronglyWeaklyCleanRing R] : IsWeaklyCleanRing R where
  isWeaklyCleanElem a := by
    rcases IsStronglyWeaklyCleanRing.isStronglyCleanElem_or_neg a with ha | ha
    · exact IsWeaklyCleanElem.of_isCleanElem ha.isCleanElem
    · exact isWeaklyCleanElem_neg_iff.mp (IsWeaklyCleanElem.of_isCleanElem ha.isCleanElem)

/-- Every strongly nil-clean ring is a UU ring. -/
instance (priority := 100) instIsUURingOfIsStronglyNilCleanRing
    [Ring.IsStronglyNilCleanRing R] : IsUURing R :=
  ⟨fun u hu ↦ (Ring.isStronglyNilCleanElement_iff_isUnipotentElement_of_isUnit hu).mp
    (Ring.IsStronglyNilCleanRing.isStronglyNilCleanElement u)⟩

/-- Every UU ring is weakly UU. -/
instance (priority := 100) instIsWUURingOfIsUURing [IsUURing R] : IsWUURing R where
  exists_isNilpotent_of_isUnit _ hu := by
    obtain ⟨n, hn, rfl⟩ := IsUURing.isUnipotentElement_of_isUnit hu
    exact ⟨n, hn, Or.inl (add_comm 1 n)⟩

/-- Every weakly UU ring is UWNC. -/
instance (priority := 100) instIsUWNCRingOfIsWUURing [IsWUURing R] : IsUWNCRing R where
  isWeaklyNilCleanElem_of_isUnit _ hu := by
    obtain ⟨n, hn, rfl | rfl⟩ := IsWUURing.exists_isNilpotent_of_isUnit hu
    · exact ⟨1, IsIdempotentElem.one, Or.inl (by simpa using hn)⟩
    · exact ⟨1, IsIdempotentElem.one, Or.inr (by simpa using hn)⟩

/-- Every weakly nil-clean ring is UWNC. -/
instance (priority := 100) instIsUWNCRingOfIsWeaklyNilCleanRing
    [IsWeaklyNilCleanRing R] : IsUWNCRing R :=
  ⟨fun u _ ↦ IsWeaklyNilCleanRing.isWeaklyNilCleanElem u⟩

/-- Every NI ring is an NR ring (typeclass instance). -/
instance (priority := 100) instIsNRRingOfIsNI [Ring.IsNI R] : IsNRRing R :=
  isNRRing_of_isNI

/-- Every Mathlib `BooleanRing` satisfies `IsBooleanRing`. -/
instance (priority := 100) instIsBooleanRingOfBooleanRing {B : Type*} [BooleanRing B] :
    IsBooleanRing B :=
  isBooleanRing_of_booleanRing B

/-- Direct product of two `IsBooleanRing`s is an `IsBooleanRing`. -/
instance instIsBooleanRingProd {A B : Type*} [Ring A] [Ring B] [IsBooleanRing A]
    [IsBooleanRing B] : IsBooleanRing (A × B) :=
  ⟨fun p ↦ Prod.ext (IsBooleanRing.isIdempotentElem p.1) (IsBooleanRing.isIdempotentElem p.2)⟩

/-- Every Boolean ring is strongly regular. -/
instance (priority := 100) instIsStronglyRegularRingOfIsBooleanRing [IsBooleanRing R] :
    IsStronglyRegularRing R :=
  ⟨fun r ↦ ⟨1, by rw [mul_one, sq, (IsBooleanRing.isIdempotentElem r).eq]⟩⟩

/-- Every division ring is strongly regular. -/
instance (priority := 100) instIsStronglyRegularRingOfDivisionRing {D : Type*} [DivisionRing D] :
    IsStronglyRegularRing D where
  exists_sq_mul_eq r := ⟨r⁻¹, by
    by_cases hr : r = 0
    · simp [hr]
    · rw [sq, mul_assoc, mul_inv_cancel₀ hr, mul_one]⟩

/-- Direct product of two strongly regular rings is strongly regular. -/
instance instIsStronglyRegularRingProd {A B : Type*} [Ring A] [Ring B] [IsStronglyRegularRing A]
    [IsStronglyRegularRing B] : IsStronglyRegularRing (A × B) where
  exists_sq_mul_eq p := by
    obtain ⟨x, hx⟩ := IsStronglyRegularRing.exists_sq_mul_eq p.1
    obtain ⟨y, hy⟩ := IsStronglyRegularRing.exists_sq_mul_eq p.2
    exact ⟨(x, y), Prod.ext hx hy⟩

/-- Every Boolean ring (in the `IsBooleanRing` Prop-class sense) is strongly nil-clean. -/
scoped instance (priority := 100) instIsStronglyNilCleanRingOfIsBooleanRing [IsBooleanRing R] :
    Ring.IsStronglyNilCleanRing R :=
  IsBooleanRing.isStronglyNilCleanRing

/-- `ZMod 2` is a nontrivial Boolean ring. -/
instance instIsBooleanRingZModTwo : IsBooleanRing (ZMod 2) :=
  ⟨fun r ↦ by rw [IsIdempotentElem]; revert r; decide⟩

/-- `ZMod 4` is a nontrivial UU ring (`U(ℤ₄) = {1, 3} = 1 + {0, 2}`). -/
instance instIsUURingZModFour : IsUURing (ZMod 4) := by
  have : Ring.IsStronglyNilCleanRing (ZMod 4) := Ring.isStronglyNilCleanRing_zmod_four.2
  exact inferInstance

/-- `ZMod 3` is a nontrivial strongly weakly nil-clean ring. -/
instance instIsStronglyWeaklyNilCleanRingZModThree : IsStronglyWeaklyNilCleanRing (ZMod 3) where
  isStronglyNilCleanElement_or_neg a := by
    fin_cases a
    · exact Or.inl Ring.isStronglyNilCleanElement_zero
    · exact Or.inl Ring.isStronglyNilCleanElement_one
    · exact Or.inr ((by decide : -((2 : ZMod 3)) = 1) ▸
        (Ring.isStronglyNilCleanElement_one (R := ZMod 3)))

/-- `ZMod 3` is a nontrivial weakly UU ring (`U(ℤ₃) = {1, 2} = {0 ± 1}`). -/
instance instIsWUURingZModThree : IsWUURing (ZMod 3) where
  exists_isNilpotent_of_isUnit u hu := by
    fin_cases u
    · exact absurd hu not_isUnit_zero
    · exact ⟨0, IsNilpotent.zero, Or.inl rfl⟩
    · exact ⟨0, IsNilpotent.zero, Or.inr rfl⟩

/-- `ZMod 3` is a nontrivial strongly regular ring. -/
instance instIsStronglyRegularRingZModThree : IsStronglyRegularRing (ZMod 3) :=
  ⟨fun r ↦ ⟨r, by revert r; decide⟩⟩

/-- `ZMod 3` is a nontrivial IU ring. -/
instance instIsIURingZModThree : IsIURing (ZMod 3) where
  exists_involution_unipotent a := by
    have hunip1 : Ring.IsUnipotentElement (1 : ZMod 3) :=
      ⟨0, IsNilpotent.zero, (add_zero (1 : ZMod 3)).symm⟩
    have hinv1 : IsInvolutionElem (1 : ZMod 3) := isInvolutionElem_iff.mpr (by decide)
    have hinv2 : IsInvolutionElem (2 : ZMod 3) := isInvolutionElem_iff.mpr (by decide)
    fin_cases a
    · exact Or.inl ⟨2, 1, hinv2, hunip1, rfl⟩
    · exact Or.inr ⟨1, 1, hinv1, hunip1, rfl⟩
    · exact Or.inl ⟨1, 1, hinv1, hunip1, rfl⟩

end DiagramImplications

/-! ### Fundamental Structural Properties of GWNC Rings -/

section CoreProperties

variable {R : Type*} [Ring R]

/-- The Jacobson radical of a GWNC ring is nil. -/
theorem isNilpotent_of_mem_jacobson_of_isGWNCRing [IsGWNCRing R] {j : R}
    (hj : j ∈ Ring.jacobson R) : IsNilpotent j := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · rw [Subsingleton.elim j 0]
    exact IsNilpotent.zero
  · have hnu : ¬ IsUnit j := by
      rintro ⟨u, rfl⟩
      have hu0 := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj) (-↑u⁻¹)
      rw [neg_mul, u.inv_mul, add_neg_cancel] at hu0
      exact not_isUnit_zero hu0
    obtain ⟨e, he, hsub | hadd⟩ := IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit hnu
    · obtain ⟨u, hu⟩ := hsub.isUnit_add_one
      have h1e_eq : 1 - e = (u : R) * (1 - ↑u⁻¹ * j) := by
        calc 1 - e = (j - e + 1) - j := by abel
          _ = (u : R) - (u : R) * ↑u⁻¹ * j := by rw [u.mul_inv, one_mul, hu]
          _ = (u : R) * (1 - ↑u⁻¹ * j) := by noncomm_ring
      have hj_unit : IsUnit (1 - ↑u⁻¹ * j) := by
        simpa [sub_eq_add_neg, neg_mul] using
          (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj) (-↑u⁻¹)
      have h1e_unit : IsUnit (1 - e) := h1e_eq ▸ u.isUnit.mul hj_unit
      have h1e_one : 1 - e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit h1e_unit).mp he.one_sub
      have he0 : e = 0 := sub_eq_self.mp h1e_one
      simpa [he0] using hsub
    · obtain ⟨u, hu⟩ := hadd.isUnit_one_sub
      have h1e_eq : 1 - e = (u : R) * (1 + ↑u⁻¹ * j) := by
        calc 1 - e = (1 - (j + e)) + j := by abel
          _ = (u : R) + (u : R) * ↑u⁻¹ * j := by rw [u.mul_inv, one_mul, hu]
          _ = (u : R) * (1 + ↑u⁻¹ * j) := by noncomm_ring
      have hj_unit : IsUnit (1 + ↑u⁻¹ * j) :=
        (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj) (↑u⁻¹)
      have h1e_unit : IsUnit (1 - e) := h1e_eq ▸ u.isUnit.mul hj_unit
      have h1e_one : 1 - e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit h1e_unit).mp he.one_sub
      have he0 : e = 0 := sub_eq_self.mp h1e_one
      simpa [he0] using hadd

/-- For any nontrivial ring `R`, the formal power series ring `R⟦X⟧` is not GWNC. -/
theorem not_isGWNCRing_powerSeries [Nontrivial R] : ¬ IsGWNCRing (PowerSeries R) := by
  intro hgwnc
  have hX_jac : (PowerSeries.X : PowerSeries R) ∈ Ring.jacobson (PowerSeries R) := by
    rw [PowerSeries.mem_jacobson_iff, PowerSeries.constantCoeff_X]
    exact (Ring.jacobson R).zero_mem
  obtain ⟨m, hm⟩ := isNilpotent_of_mem_jacobson_of_isGWNCRing hX_jac
  have h10 : (1 : R) = 0 := by
    have hcoeff := congrArg (PowerSeries.coeff m) hm
    simp at hcoeff
  exact one_ne_zero h10

private lemma cube_sub_add_factor {A : Type*} [Ring A] {q e : A} (hqe : Commute q e)
    (he : IsIdempotentElem e) :
    (q + e) ^ 3 - (q + e) = q * (q ^ 2 + 3 * q * e + 3 * e - 1) := by
  have h1 : (q + e) ^ 2 = q ^ 2 + 2 * q * e + e := by
    calc (q + e) ^ 2 = q * q + q * e + e * q + e * e := by rw [sq]; noncomm_ring
      _ = q ^ 2 + 2 * q * e + e := by rw [← sq, ← hqe.eq, he.eq]; noncomm_ring
  have h2 : (q + e) ^ 3 = q ^ 3 + 3 * q ^ 2 * e + 3 * q * e + e := by
    calc (q + e) ^ 3 = (q ^ 2 + 2 * q * e + e) * (q + e) := by rw [pow_succ, h1]
      _ = q ^ 2 * q + q ^ 2 * e + 2 * q * (e * q) + 2 * q * (e * e) + e * q + e * e := by
          noncomm_ring
      _ = q ^ 3 + q ^ 2 * e + 2 * q * (q * e) + 2 * q * e + q * e + e := by
          rw [← pow_succ, ← hqe.eq, he.eq]
      _ = q ^ 3 + q ^ 2 * e + 2 * (q ^ 2 * e) + 3 * q * e + e := by
          rw [← mul_assoc (2 * q) q e, mul_assoc 2 q q, ← sq]
          noncomm_ring
      _ = q ^ 3 + 3 * q ^ 2 * e + 3 * q * e + e := by noncomm_ring
  have hc3 : (3 : A) * q = q * 3 := (Commute.ofNat_left 3 q).eq
  rw [h2]
  calc q ^ 3 + 3 * q ^ 2 * e + 3 * q * e + e - (q + e)
      = q ^ 3 + 3 * q ^ 2 * e + 3 * q * e - q := by noncomm_ring
    _ = q * q ^ 2 + q * (3 * q * e) + q * (3 * e) - q * 1 := by
        rw [← pow_succ', mul_one]
        have ha : 3 * q ^ 2 * e = q * (3 * q * e) := by
          calc 3 * q ^ 2 * e = 3 * (q * q) * e := by rw [sq]
            _ = (3 * q) * q * e := by simp only [mul_assoc]
            _ = (q * 3) * q * e := by rw [hc3]
            _ = q * (3 * q * e) := by simp only [mul_assoc]
        have hb : 3 * q * e = q * (3 * e) := by rw [hc3, mul_assoc]
        rw [ha, hb]
    _ = q * (q ^ 2 + 3 * q * e + 3 * e - 1) := by noncomm_ring

private lemma cube_sub_sub_factor {A : Type*} [Ring A] {q e : A} (hqe : Commute q e)
    (he : IsIdempotentElem e) :
    (q - e) ^ 3 - (q - e) = q * (q ^ 2 - 3 * q * e + 3 * e - 1) := by
  have h1 : (q - e) ^ 2 = q ^ 2 - 2 * q * e + e := by
    calc (q - e) ^ 2 = q * q - q * e - e * q + e * e := by rw [sq]; noncomm_ring
      _ = q ^ 2 - 2 * q * e + e := by rw [← sq, ← hqe.eq, he.eq]; noncomm_ring
  have h2 : (q - e) ^ 3 = q ^ 3 - 3 * q ^ 2 * e + 3 * q * e - e := by
    calc (q - e) ^ 3 = (q ^ 2 - 2 * q * e + e) * (q - e) := by rw [pow_succ, h1]
      _ = q ^ 2 * q - q ^ 2 * e - 2 * q * (e * q) + 2 * q * (e * e) + e * q - e * e := by
          noncomm_ring
      _ = q ^ 3 - q ^ 2 * e - 2 * q * (q * e) + 2 * q * e + q * e - e := by
          rw [← pow_succ, ← hqe.eq, he.eq]
      _ = q ^ 3 - q ^ 2 * e - 2 * (q ^ 2 * e) + 3 * q * e - e := by
          rw [← mul_assoc (2 * q) q e, mul_assoc 2 q q, ← sq]
          noncomm_ring
      _ = q ^ 3 - 3 * q ^ 2 * e + 3 * q * e - e := by noncomm_ring
  have hc3 : (3 : A) * q = q * 3 := (Commute.ofNat_left 3 q).eq
  rw [h2]
  calc q ^ 3 - 3 * q ^ 2 * e + 3 * q * e - e - (q - e)
      = q ^ 3 - 3 * q ^ 2 * e + 3 * q * e - q := by noncomm_ring
    _ = q * q ^ 2 - q * (3 * q * e) + q * (3 * e) - q * 1 := by
        rw [← pow_succ', mul_one]
        have ha : 3 * q ^ 2 * e = q * (3 * q * e) := by
          calc 3 * q ^ 2 * e = 3 * (q * q) * e := by rw [sq]
            _ = (3 * q) * q * e := by simp only [mul_assoc]
            _ = (q * 3) * q * e := by rw [hc3]
            _ = q * (3 * q * e) := by simp only [mul_assoc]
        have hb : 3 * q * e = q * (3 * e) := by rw [hc3, mul_assoc]
        rw [ha, hb]
    _ = q * (q ^ 2 - 3 * q * e + 3 * e - 1) := by noncomm_ring

/-- For any nontrivial ring `R`, the polynomial ring `R[X]` is not GWNC. -/
theorem not_isGWNCRing_polynomial [Nontrivial R] : ¬ IsGWNCRing (Polynomial R) := by
  intro hgwnc
  have hX_nu : ¬ IsUnit (Polynomial.X : Polynomial R) := by
    rintro ⟨u, hu⟩
    have hmul : (↑u⁻¹ : Polynomial R) * Polynomial.X = 1 := by
      rw [← (Polynomial.commute_X (↑u⁻¹ : Polynomial R)).eq, ← hu, u.mul_inv]
    have h01 : (0 : R) = 1 := by
      have hcoeff := congrArg (fun p : Polynomial R ↦ p.coeff 0) hmul
      simp at hcoeff
    exact zero_ne_one h01
  obtain ⟨e, he, hsub | hadd⟩ := IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit hX_nu
  · set q : Polynomial R := Polynomial.X - e
    have hcomm_Xe : Polynomial.X * e = e * Polynomial.X := (Polynomial.commute_X e).eq
    have hqe : Commute q e := by
      change (Polynomial.X - e) * e = e * (Polynomial.X - e)
      rw [sub_mul, mul_sub, hcomm_Xe]
    have hX3 : Polynomial.X ^ 3 - Polynomial.X = q * (q ^ 2 + 3 * q * e + 3 * e - 1) := by
      rw [show (Polynomial.X : Polynomial R) = q + e from (sub_add_cancel Polynomial.X e).symm]
      exact cube_sub_add_factor hqe he
    have hcomm_factor : Commute q (q ^ 2 + 3 * q * e + 3 * e - 1) :=
      (((Commute.pow_right (Commute.refl q) 2).add_right
        (((Commute.ofNat_right q 3).mul_right (Commute.refl q)).mul_right hqe)).add_right
        ((Commute.ofNat_right q 3).mul_right hqe)).sub_right (Commute.one_right q)
    have hnil : IsNilpotent (Polynomial.X ^ 3 - Polynomial.X : Polynomial R) := by
      rw [hX3]
      exact hcomm_factor.isNilpotent_mul_right hsub
    obtain ⟨k, hk⟩ := hnil
    have hmonic : ((Polynomial.X ^ 3 - Polynomial.X : Polynomial R) ^ k).Monic :=
      (Polynomial.monic_X_pow_sub (by simp [Polynomial.degree_X] :
        (Polynomial.X : Polynomial R).degree < (3 : ℕ))).pow k
    rw [hk] at hmonic
    exact (Polynomial.not_monic_zero_iff.mpr zero_ne_one) hmonic
  · set q : Polynomial R := Polynomial.X + e
    have hcomm_Xe : Polynomial.X * e = e * Polynomial.X := (Polynomial.commute_X e).eq
    have hqe : Commute q e := by
      change (Polynomial.X + e) * e = e * (Polynomial.X + e)
      rw [add_mul, mul_add, hcomm_Xe]
    have hX3 : Polynomial.X ^ 3 - Polynomial.X = q * (q ^ 2 - 3 * q * e + 3 * e - 1) := by
      rw [show (Polynomial.X : Polynomial R) = q - e from
        (add_sub_cancel_right Polynomial.X e).symm]
      exact cube_sub_sub_factor hqe he
    have hcomm_factor : Commute q (q ^ 2 - 3 * q * e + 3 * e - 1) :=
      (((Commute.pow_right (Commute.refl q) 2).sub_right
        (((Commute.ofNat_right q 3).mul_right (Commute.refl q)).mul_right hqe)).add_right
        ((Commute.ofNat_right q 3).mul_right hqe)).sub_right (Commute.one_right q)
    have hnil : IsNilpotent (Polynomial.X ^ 3 - Polynomial.X : Polynomial R) := by
      rw [hX3]
      exact hcomm_factor.isNilpotent_mul_right hadd
    obtain ⟨k, hk⟩ := hnil
    have hmonic : ((Polynomial.X ^ 3 - Polynomial.X : Polynomial R) ^ k).Monic :=
      (Polynomial.monic_X_pow_sub (by simp [Polynomial.degree_X] :
        (Polynomial.X : Polynomial R).degree < (3 : ℕ))).pow k
    rw [hk] at hmonic
    exact (Polynomial.not_monic_zero_iff.mpr zero_ne_one) hmonic

/-- A ring with `2 ∈ U(R)` in which every unit squares to `1` is reduced. -/
theorem isReduced_of_isUnit_two_of_sq_eq_one
    (h2 : IsUnit (2 : R)) (hu : ∀ u : R, IsUnit u → u ^ 2 = 1) : IsReduced R where
  eq_zero q hq := by
    have hm : (1 - q) ^ 2 = 1 := hu (1 - q) hq.isUnit_one_sub
    have hp : (1 + q) ^ 2 = 1 := hu (1 + q) hq.isUnit_one_add
    have h4q : 4 * q = 0 := by
      calc 4 * q = (1 + q) ^ 2 - (1 - q) ^ 2 := by rw [sq, sq]; noncomm_ring
        _ = 0 := by rw [hp, hm, sub_self]
    have h4 : IsUnit (4 : R) := by
      have h4eq : (4 : R) = 2 * 2 := by norm_num
      exact h4eq ▸ h2.mul h2
    exact h4.mul_right_eq_zero.mp h4q

/-- A GWNC ring with `2 ∈ U(R)` in which every unit squares to `1` is commutative. -/
theorem mul_comm_of_isGWNCRing_of_isUnit_two_of_sq_eq_one [IsGWNCRing R]
    (h2 : IsUnit (2 : R)) (hu : ∀ u : R, IsUnit u → u ^ 2 = 1) (x y : R) : x * y = y * x := by
  have hred : IsReduced R := isReduced_of_isUnit_two_of_sq_eq_one h2 hu
  have hcentral : ∀ {e : R}, IsIdempotentElem e → ∀ z : R, e * z = z * e := fun {e} he z ↦
    (Subring.mem_center_iff.mp (IsIdempotentElem.mem_center_of_isReduced he) z).symm
  have hnonunit_central : ∀ {a : R}, ¬ IsUnit a → ∀ z : R, a * z = z * a := fun {a} ha z ↦ by
    obtain ⟨e, he, hsub | hadd⟩ := IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit ha
    · have hae : a = e := sub_eq_zero.mp (hred.eq_zero _ hsub)
      rw [hae, hcentral he z]
    · have hae : a = -e := eq_neg_of_add_eq_zero_left (hred.eq_zero _ hadd)
      rw [hae, neg_mul, mul_neg, hcentral he z]
  by_cases hx : IsUnit x
  · by_cases hy : IsUnit y
    · calc x * y = (x * y) * (x * x) := by rw [← sq, hu x hx, mul_one]
        _ = (x * y) * x * (y * y) * x := by
          rw [← sq y, hu y hy, mul_one]; simp only [mul_assoc]
        _ = ((x * y) * (x * y)) * (y * x) := by simp only [mul_assoc]
        _ = y * x := by rw [← sq (x * y), hu (x * y) (hx.mul hy), one_mul]
    · exact (hnonunit_central hy x).symm
  · exact hnonunit_central hx y

/-- A GWNC ring with `2 ∈ U(R)` in which every unit squares to `1` carries a `CommRing`
structure. -/
@[reducible]
def commRingOfIsGWNCRingOfIsUnitTwoOfSqEqOne [IsGWNCRing R] (h2 : IsUnit (2 : R))
    (hu : ∀ u : R, IsUnit u → u ^ 2 = 1) : CommRing R :=
  { (inferInstance : Ring R) with
    mul_comm := mul_comm_of_isGWNCRing_of_isUnit_two_of_sq_eq_one h2 hu }

/-- In a GWNC ring, the sum of a nilpotent element and an element of `Ring.jacobson R` is
nilpotent. -/
theorem isNilpotent_add_of_mem_jacobson [IsGWNCRing R] {x y : R} (hx : IsNilpotent x)
    (hy : y ∈ Ring.jacobson R) : IsNilpotent (x + y) := by
  obtain ⟨m, hm⟩ := hx
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  have hy0 : π y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have hpow0 : π ((x + y) ^ m) = 0 := by
    rw [map_pow, map_add, hy0, add_zero, ← map_pow, hm, map_zero]
  obtain ⟨k, hk⟩ :=
    isNilpotent_of_mem_jacobson_of_isGWNCRing (Ideal.Quotient.eq_zero_iff_mem.mp hpow0)
  exact ⟨m * k, by rw [pow_mul, hk]⟩

/-- In a GWNC ring, `\mathrm{Nil}(R) + J(R) = \mathrm{Nil}(R)`. -/
theorem nilpotent_add_jacobson_eq_nilpotent [IsGWNCRing R] :
    {z : R | ∃ x y : R, IsNilpotent x ∧ y ∈ Ring.jacobson R ∧ z = x + y} =
      {x : R | IsNilpotent x} := by
  ext z
  refine ⟨?_, fun hz ↦ ⟨z, 0, hz, (Ring.jacobson R).zero_mem, (add_zero z).symm⟩⟩
  rintro ⟨x, y, hx, hy, rfl⟩
  exact isNilpotent_add_of_mem_jacobson hx hy

/-- A ring `R` is weakly nil-clean if and only if `R ⧸ I` is weakly nil-clean, for any nil
two-sided ideal `I`. -/
theorem isWeaklyNilCleanRing_iff_quotient_of_isNil (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ x ∈ I, IsNilpotent x) : IsWeaklyNilCleanRing R ↔ IsWeaklyNilCleanRing (R ⧸ I) := by
  refine ⟨fun _ ↦ IsWeaklyNilCleanRing.of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective, fun hq ↦ ⟨fun a ↦ ?_⟩⟩
  obtain ⟨ebar, hebar, hsub | hadd⟩ :=
    @IsWeaklyNilCleanRing.isWeaklyNilCleanElem (R ⧸ I) _ hq (Ideal.Quotient.mk I a)
  · obtain ⟨e₀, rfl⟩ := Ideal.Quotient.mk_surjective ebar
    have he₀ : e₀ ^ 2 - e₀ ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sq, hebar.eq, sub_self]
    obtain ⟨e, he, _, he_mod⟩ := Ring.exists_isIdempotentElem_sub_mem_of_isNil I hI he₀
    have hmk_e : Ideal.Quotient.mk I e = Ideal.Quotient.mk I e₀ := Ideal.Quotient.eq.mpr he_mod
    obtain ⟨r, hr⟩ := hsub
    have hpow_mem : (a - e) ^ r ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_sub, hmk_e, hr]
    obtain ⟨s, hs⟩ := hI ((a - e) ^ r) hpow_mem
    exact ⟨e, he, Or.inl ⟨r * s, by rw [pow_mul, hs]⟩⟩
  · obtain ⟨e₀, rfl⟩ := Ideal.Quotient.mk_surjective ebar
    have he₀ : e₀ ^ 2 - e₀ ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sq, hebar.eq, sub_self]
    obtain ⟨e, he, _, he_mod⟩ := Ring.exists_isIdempotentElem_sub_mem_of_isNil I hI he₀
    have hmk_e : Ideal.Quotient.mk I e = Ideal.Quotient.mk I e₀ := Ideal.Quotient.eq.mpr he_mod
    obtain ⟨r, hr⟩ := hadd
    have hpow_mem : (a + e) ^ r ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_add, hmk_e, hr]
    obtain ⟨s, hs⟩ := hI ((a + e) ^ r) hpow_mem
    exact ⟨e, he, Or.inr ⟨r * s, by rw [pow_mul, hs]⟩⟩

/-- For any nil two-sided ideal `I` of `R`, `R` is GWNC if and only if `R ⧸ I` is GWNC. -/
theorem isGWNCRing_iff_quotient_of_isNil (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ x ∈ I, IsNilpotent x) : IsGWNCRing R ↔ IsGWNCRing (R ⧸ I) := by
  refine ⟨fun _ ↦ IsGWNCRing.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
    fun hq ↦ ⟨fun a ha ↦ ?_⟩⟩
  have hIJ : I ≤ Ring.jacobson R :=
    (Ring.le_upperNilradical_of_forall_isNilpotent hI).trans (Ring.upperNilradical_le_jacobson R)
  have habar : ¬ IsUnit (Ideal.Quotient.mk I a) :=
    (Ring.isUnit_quotient_mk_iff_of_le_jacobson hIJ).not.mpr ha
  obtain ⟨ebar, hebar, hsub | hadd⟩ :=
    @IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit (R ⧸ I) _ hq (Ideal.Quotient.mk I a) habar
  · obtain ⟨e₀, rfl⟩ := Ideal.Quotient.mk_surjective ebar
    have he₀ : e₀ ^ 2 - e₀ ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sq, hebar.eq, sub_self]
    obtain ⟨e, he, _, he_mod⟩ := Ring.exists_isIdempotentElem_sub_mem_of_isNil I hI he₀
    have hmk_e : Ideal.Quotient.mk I e = Ideal.Quotient.mk I e₀ := Ideal.Quotient.eq.mpr he_mod
    obtain ⟨r, hr⟩ := hsub
    have hpow_mem : (a - e) ^ r ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_sub, hmk_e, hr]
    obtain ⟨s, hs⟩ := hI ((a - e) ^ r) hpow_mem
    exact ⟨e, he, Or.inl ⟨r * s, by rw [pow_mul, hs]⟩⟩
  · obtain ⟨e₀, rfl⟩ := Ideal.Quotient.mk_surjective ebar
    have he₀ : e₀ ^ 2 - e₀ ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sq, hebar.eq, sub_self]
    obtain ⟨e, he, _, he_mod⟩ := Ring.exists_isIdempotentElem_sub_mem_of_isNil I hI he₀
    have hmk_e : Ideal.Quotient.mk I e = Ideal.Quotient.mk I e₀ := Ideal.Quotient.eq.mpr he_mod
    obtain ⟨r, hr⟩ := hadd
    have hpow_mem : (a + e) ^ r ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_add, hmk_e, hr]
    obtain ⟨s, hs⟩ := hI ((a + e) ^ r) hpow_mem
    exact ⟨e, he, Or.inr ⟨r * s, by rw [pow_mul, hs]⟩⟩

/-- A ring `R` is GWNC if and only if `Ring.jacobson R` is nil and `R ⧸ Ring.jacobson R` is
GWNC. -/
theorem isGWNCRing_iff_jacobson_isNil_and_quotient :
    IsGWNCRing R ↔ (∀ x ∈ Ring.jacobson R, IsNilpotent x) ∧ IsGWNCRing (R ⧸ Ring.jacobson R) :=
  ⟨fun _ ↦ ⟨fun _ hx ↦ isNilpotent_of_mem_jacobson_of_isGWNCRing hx,
      IsGWNCRing.of_surjective (Ideal.Quotient.mk (Ring.jacobson R)) Ideal.Quotient.mk_surjective⟩,
    fun ⟨hJ, hq⟩ ↦ (isGWNCRing_iff_quotient_of_isNil (Ring.jacobson R) hJ).mpr hq⟩

/-- For any two-sided ideal `I` of `R`, `R ⧸ I` is GWNC iff `R ⧸ I ^ n` is GWNC for every
`n ≥ 1`, iff `R ⧸ I ^ n` is GWNC for some `n ≥ 1`. -/
theorem isGWNCRing_quotient_pow_tfae (I : Ideal R) [I.IsTwoSided] :
    List.TFAE
      [IsGWNCRing (R ⧸ I),
        ∀ n : ℕ, 1 ≤ n → IsGWNCRing (R ⧸ I ^ n),
        ∃ n : ℕ, 1 ≤ n ∧ IsGWNCRing (R ⧸ I ^ n)] := by
  tfae_have 1 → 2 := fun h1 n hn ↦ by
    let φ : R ⧸ I ^ n →+* R ⧸ I := Ideal.Quotient.factor (Ideal.pow_le_self (by omega : n ≠ 0))
    have hφ : Function.Surjective φ := Ideal.Quotient.factor_surjective _
    have hker2 : (RingHom.ker φ).IsTwoSided := ⟨fun {x} b hx ↦ by
      change φ (x * b) = 0
      rw [map_mul, RingHom.mem_ker.mp hx, zero_mul]⟩
    have hker_nil : ∀ z ∈ RingHom.ker φ, IsNilpotent z := fun z hz ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hr : r ∈ I := by
        have h0 : φ (Ideal.Quotient.mk (I ^ n) r) = 0 := RingHom.mem_ker.mp hz
        simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using h0
      refine ⟨n, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow hr n
    have hq_gwnc : IsGWNCRing ((R ⧸ I ^ n) ⧸ RingHom.ker φ) :=
      (isGWNCRing_iff_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ)).mpr h1
    exact (isGWNCRing_iff_quotient_of_isNil (RingHom.ker φ) hker_nil).mpr hq_gwnc
  tfae_have 2 → 3 := fun h2 ↦ ⟨1, le_rfl, h2 1 le_rfl⟩
  tfae_have 3 → 1 := fun ⟨n, hn, hgn⟩ ↦ by
    let φ : R ⧸ I ^ n →+* R ⧸ I := Ideal.Quotient.factor (Ideal.pow_le_self (by omega : n ≠ 0))
    exact @IsGWNCRing.of_surjective (R ⧸ I ^ n) (R ⧸ I) _ _ hgn φ
      (Ideal.Quotient.factor_surjective _)
  tfae_finish

/-- A ring `R` is GWNC if and only if `R ⧸ Ring.primeRadical R` is GWNC. -/
theorem isGWNCRing_iff_quotient_primeRadical :
    IsGWNCRing R ↔ IsGWNCRing (R ⧸ Ring.primeRadical R) :=
  isGWNCRing_iff_quotient_of_isNil (Ring.primeRadical R) fun _ hx ↦
    (Ring.mem_primeRadical_iff_isStronglyNilpotent.mp hx).isNilpotent

/-- A nontrivial ring `R` with only trivial idempotents (`0` and `1`) is GWNC if and only if
`R` is a local ring with `Ring.jacobson R` nil. -/
theorem isGWNCRing_iff_isLocalRing_of_idempotent_eq_zero_or_one [Nontrivial R]
    (hidem : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    IsGWNCRing R ↔ IsLocalRing R ∧ ∀ x ∈ Ring.jacobson R, IsNilpotent x := by
  refine ⟨fun hR ↦ ⟨?_, fun _ hx ↦ isNilpotent_of_mem_jacobson_of_isGWNCRing hx⟩,
    fun ⟨hloc, hJ⟩ ↦ ⟨fun a ha ↦ ?_⟩⟩
  · refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
    by_cases ha : IsUnit a
    · exact Or.inl ha
    · obtain ⟨e, he, h⟩ := IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit ha
      rcases hidem e he with rfl | rfl
      · simp only [sub_zero, add_zero, or_self] at h
        exact Or.inr h.isUnit_one_sub
      · rcases h with hsub | hadd
        · exact absurd (by simpa using hsub.isUnit_one_add) ha
        · exact absurd ((IsUnit.neg_iff a).mp (by simpa using hadd.isUnit_one_sub)) ha
  · have haJ : a ∈ Ring.jacobson R :=
      TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr ha
    exact ⟨0, IsIdempotentElem.zero, Or.inl (by simpa using hJ a haJ)⟩

/-- If `2 ∈ Ring.jacobson R`, then `R` is GWNC if and only if `R` is GNC. -/
theorem isGWNCRing_iff_isGNCRing_of_two_mem_jacobson (h2 : (2 : R) ∈ Ring.jacobson R) :
    IsGWNCRing R ↔ IsGNCRing R := by
  refine ⟨fun hR ↦ ⟨fun a ha ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨e, he, hsub | hadd⟩ := IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit ha
  · exact ⟨e, a - e, he, hsub, (add_sub_cancel e a).symm⟩
  · have h2e : -(2 * e) ∈ Ring.jacobson R :=
      (Ring.jacobson R).neg_mem ((Ring.jacobson R).mul_mem_right e h2)
    have hnil : IsNilpotent (a - e) := by
      have heq : (a + e) + -(2 * e) = a - e := by rw [two_mul]; abel
      exact heq ▸ isNilpotent_add_of_mem_jacobson hadd h2e
    exact ⟨e, a - e, he, hnil, (add_sub_cancel e a).symm⟩

/-- Over a local ring `R`, `R` is GWNC if and only if `R` is GNC. -/
theorem isGWNCRing_iff_isGNCRing_of_isLocalRing [IsLocalRing R] :
    IsGWNCRing R ↔ IsGNCRing R := by
  refine ⟨fun hR ↦ ⟨fun a ha ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have haJ : a ∈ Ring.jacobson R := TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr ha
  exact (isNilpotent_of_mem_jacobson_of_isGWNCRing haJ).isStronglyNilCleanElement.isNilCleanElement

/-- If `R = S + K` for a subring `S : Subring R` and a nil two-sided ideal `K : Ideal R`, then
`S` is GWNC if and only if `R` is GWNC. -/
theorem isGWNCRing_subring_iff_of_sup_isNil (S : Subring R) (K : Ideal R) [K.IsTwoSided]
    (hK : ∀ x ∈ K, IsNilpotent x) (hsum : ∀ r : R, ∃ s ∈ S, ∃ k ∈ K, r = s + k) :
    IsGWNCRing S ↔ IsGWNCRing R := by
  let φ : S →+* R ⧸ K := (Ideal.Quotient.mk K).comp S.subtype
  have hφ : Function.Surjective φ := fun q ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨s, hs, k, hk, rfl⟩ := hsum r
    refine ⟨⟨s, hs⟩, ?_⟩
    change Ideal.Quotient.mk K s = Ideal.Quotient.mk K (s + k)
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hk, add_zero]
  have hker2 : (RingHom.ker φ).IsTwoSided := ⟨fun {x} b hx ↦ by
    change φ (x * b) = 0
    rw [map_mul, RingHom.mem_ker.mp hx, zero_mul]⟩
  have hker_nil : ∀ x ∈ RingHom.ker φ, IsNilpotent x := fun x hx ↦ by
    have hxK : (x : R) ∈ K :=
      Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hx)
    obtain ⟨n, hn⟩ := hK x hxK
    exact ⟨n, Subtype.ext (by simpa using hn)⟩
  calc IsGWNCRing S
      ↔ IsGWNCRing (S ⧸ RingHom.ker φ) :=
        isGWNCRing_iff_quotient_of_isNil (R := S) (RingHom.ker φ) hker_nil
    _ ↔ IsGWNCRing (R ⧸ K) :=
        isGWNCRing_iff_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ)
    _ ↔ IsGWNCRing R :=
        (isGWNCRing_iff_quotient_of_isNil K hK).symm

end CoreProperties

end Papers.arxiv_2407_10232

end
