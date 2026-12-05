module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Arash Javan, Omid
   Hasanzadeh, Ahmad Moussavi, "Rings with $u-1$ Quasinilpotent for Each Unit $u$",
   arXiv:2402.15455v1, https://arxiv.org/abs/2402.15455, DOI:
   https://doi.org/10.1142/s0219498825502470. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Idempotents.CleanExchange
public import PaperLib.RingTheory.Idempotents.UniquelyClean
public import PaperLib.RingTheory.Idempotents.UniquelyClean.UnipotentUnits
public import PaperLib.RingTheory.LocalRing.Semilocal.Semipotent
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Definitions and Basic API for Quasinilpotent Elements and UQ Rings

This module develops the paper-specific predicates, ring classes, and algebraic API for
`arXiv:2402.15455v1` (*Rings with $u - 1$ quasinilpotent for each unit $u$*, by Peter Danchev,
Arash Javan, Omid Hasanzadeh, and Ahmad Moussavi) on top of the canonical carriers
`Ring.IsQuasinilpotent`, `Ring.quasinilpotentSet`, `Ring.IsUURing`, `Ring.IsUniquelyCleanRing`,
`Ring.IsJCleanRing`, and `IsSemipotentRing`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_15455.IsUJRing`: $U(R) = 1 + J(R)$ (equivalently $u - 1 \in J(R)$ for
  every unit $u \in R$).
- `Papers.arxiv_2402_15455.IsUQRing`: $U(R) = 1 + QN(R)$ (equivalently $u - 1 \in QN(R)$ for
  every unit $u \in R$).
- `Papers.arxiv_2402_15455.IsGoodSubring`: a unital subring $S \le R$ satisfying
  $U(R) \cap S = U(S)$.
- `Papers.arxiv_2402_15455.IsQuasiNilCleanElem`,
  `Papers.arxiv_2402_15455.IsStronglyQuasiNilCleanElem`,
  `Papers.arxiv_2402_15455.IsStronglyQuasiNilCleanRing`,
  `Papers.arxiv_2402_15455.IsGSDrazinInvertible`,
  `Papers.arxiv_2402_15455.IsGSDrazinRing`: clean and generalized strongly Drazin variants
  built from `Ring.IsQuasinilpotent`, together with Gürgün's equivalence
  `Papers.arxiv_2402_15455.isStronglyQuasiNilCleanElem_iff_isGSDrazinInvertible`.
- `Papers.arxiv_2402_15455.IsPotentRing`: semipotent rings (`_root_.IsSemipotentRing`) in which
  idempotents lift modulo $J(R)$.

## Source correspondence

- `main.tex` Section 1 (lines 227–240): definitions of $QN(R)$, UU, UJ (JU), UQ, (strongly)
  quasi nil-clean, and gs-Drazin invertible elements and rings (`arXiv:2402.15455v1`).
- `main.tex` Section 2 (line 263): definition of a good subring (`arXiv:2402.15455v1`).
- `main.tex` Section 3 (lines 570, 586, 692, 768): uniquely clean, semipotent, potent, and
  $J$-clean rings (`arXiv:2402.15455v1`).

## Formalization Notes

- In `main.tex` Example 2.1(2) (line 258), $0 \in QN(R) \cap Id(R)$ for every ring $R$, so the
  intersection of $QN(R)$ with idempotents is $\{0\}$ rather than $\emptyset$ (and
  $QN(R) \cap U(R) = \emptyset$ holds for nontrivial rings). See `README.md#formalization-notes`.
-/

public section

namespace Ring

section QuasinilpotentCompat

variable {R : Type*} [Ring R]

/-- The commutant `{x ∈ R | a * x = x * a}` of an element `a` in a ring `R`. -/
def commutant (a : R) : Set R := {x : R | a * x = x * a}

@[simp]
theorem mem_commutant_iff {a x : R} : x ∈ commutant a ↔ a * x = x * a := Iff.rfl

theorem mem_commutant_iff_commute {a x : R} : x ∈ commutant a ↔ Commute a x := Iff.rfl

theorem commutant_neg (a : R) : commutant (-a) = commutant a := by
  ext x
  simp [commutant, neg_mul, mul_neg]

theorem mem_commutant_conj_units_iff (u : Rˣ) {a x : R} :
    x ∈ commutant (↑u⁻¹ * a * (u : R)) ↔ (u : R) * x * ↑u⁻¹ ∈ commutant a := by
  simp only [mem_commutant_iff]
  constructor
  · intro h
    calc a * ((u : R) * x * ↑u⁻¹)
        = (u : R) * ((↑u⁻¹ * a * (u : R)) * x) * ↑u⁻¹ := by simp [mul_assoc]
      _ = (u : R) * (x * (↑u⁻¹ * a * (u : R))) * ↑u⁻¹ := by rw [h]
      _ = (u : R) * x * ↑u⁻¹ * a := by simp [mul_assoc]
  · intro h
    calc (↑u⁻¹ * a * (u : R)) * x
        = ↑u⁻¹ * (a * ((u : R) * x * ↑u⁻¹)) * (u : R) := by simp [mul_assoc]
      _ = ↑u⁻¹ * (((u : R) * x * ↑u⁻¹) * a) * (u : R) := by rw [h]
      _ = x * (↑u⁻¹ * a * (u : R)) := by simp [mul_assoc]

/-- An element `a` of a ring `R` is *quasinilpotent* if `1 + a * x` is a unit for every
`x` commuting with `a`. -/
def IsQuasinilpotent (a : R) : Prop :=
  ∀ x ∈ commutant a, IsUnit (1 + a * x)

/-- The set `QN(R)` of all quasinilpotent elements of a ring `R`. -/
def quasinilpotentSet (R : Type*) [Ring R] : Set R :=
  {a : R | IsQuasinilpotent a}

@[simp]
theorem mem_quasinilpotentSet_iff {a : R} : a ∈ quasinilpotentSet R ↔ IsQuasinilpotent a :=
  Iff.rfl

theorem isQuasinilpotent_iff {a : R} :
    IsQuasinilpotent a ↔ ∀ x ∈ commutant a, IsUnit (1 + a * x) := Iff.rfl

theorem isQuasinilpotent_iff_one_sub {a : R} :
    IsQuasinilpotent a ↔ ∀ x ∈ commutant a, IsUnit (1 - a * x) := by
  constructor <;> intro ha x hx
  · have hnx : -x ∈ commutant a := by
      rw [mem_commutant_iff] at hx ⊢
      rw [mul_neg, neg_mul, hx]
    simpa [mul_neg, sub_eq_add_neg] using ha (-x) hnx
  · have hnx : -x ∈ commutant a := by
      rw [mem_commutant_iff] at hx ⊢
      rw [mul_neg, neg_mul, hx]
    simpa [mul_neg, sub_eq_add_neg] using ha (-x) hnx

theorem isQuasinilpotent_iff_mul_left {a : R} :
    IsQuasinilpotent a ↔ ∀ x ∈ commutant a, IsUnit (1 + x * a) := by
  constructor <;> intro ha x hx
  · rw [← mem_commutant_iff.mp hx]; exact ha x hx
  · rw [mem_commutant_iff.mp hx]; exact ha x hx

theorem isQuasinilpotent_of_isNilpotent {a : R} (ha : IsNilpotent a) : IsQuasinilpotent a := by
  intro x hx
  have hnil : IsNilpotent (a * x) := (mem_commutant_iff_commute.mp hx).isNilpotent_mul_right ha
  exact hnil.isUnit_one_add

theorem isQuasinilpotent_of_mem_jacobson {a : R} (ha : a ∈ Ring.jacobson R) :
    IsQuasinilpotent a :=
  fun x _ ↦ TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp ha x

/-- An element `a` of a ring `R` is *$J$-clean* if `a = e + j` for some idempotent `e` and
`j ∈ Ring.jacobson R`. -/
def IsJCleanElem (a : R) : Prop :=
  ∃ e j : R, IsIdempotentElem e ∧ j ∈ Ring.jacobson R ∧ a = e + j

@[simp]
theorem isJCleanElem_iff {a : R} :
    IsJCleanElem a ↔ ∃ e j : R, IsIdempotentElem e ∧ j ∈ Ring.jacobson R ∧ a = e + j := Iff.rfl

/-- A ring `R` is *$J$-clean* if every element of `R` is the sum of an idempotent and an element
of the Jacobson radical. -/
class IsJCleanRing (R : Type*) [Ring R] : Prop where
  /-- Every element of `R` is $J$-clean. -/
  isJCleanElem : ∀ a : R, IsJCleanElem a

end QuasinilpotentCompat

end Ring

theorem _root_.RingEquiv.mem_jacobson_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) {a : R} :
    e a ∈ Ring.jacobson S ↔ a ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  constructor
  · intro h y
    have hu : IsUnit (e (1 + y * a)) := by simpa [map_add, map_one, map_mul] using h (e y)
    simpa using hu.map e.symm
  · intro h y
    have hu := (h (e.symm y)).map e
    simpa [map_add, map_one, map_mul] using hu

theorem _root_.RingEquiv.isQuasinilpotent_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    {a : R} : Ring.IsQuasinilpotent (e a) ↔ Ring.IsQuasinilpotent a := by
  constructor
  · intro h x hx
    have hex : e x ∈ Ring.commutant (e a) := by
      rw [Ring.mem_commutant_iff, ← map_mul, ← map_mul, Ring.mem_commutant_iff.mp hx]
    have hu : IsUnit (e (1 + a * x)) := by
      simpa [map_add, map_one, map_mul] using h (e x) hex
    simpa using hu.map e.symm
  · intro h y hy
    have hy' : e.symm y ∈ Ring.commutant a := by
      rw [Ring.mem_commutant_iff]
      apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply, Ring.mem_commutant_iff.mp hy]
    have hu := (h (e.symm y) hy').map e
    simpa [map_add, map_one, map_mul] using hu

namespace Papers.arxiv_2402_15455

open PaperLib

section QuasinilpotentAPI

variable {R : Type*} [Ring R]

theorem isQuasinilpotent_zero : Ring.IsQuasinilpotent (0 : R) :=
  Ring.isQuasinilpotent_of_isNilpotent IsNilpotent.zero

theorem zero_mem_quasinilpotentSet : (0 : R) ∈ Ring.quasinilpotentSet R :=
  isQuasinilpotent_zero

theorem isQuasinilpotent_isUnit_one_sub_mul_left {a x : R}
    (ha : Ring.IsQuasinilpotent a) (hx : Commute x a) : IsUnit (1 - x * a) := by
  rw [hx.eq]
  exact Ring.isQuasinilpotent_iff_one_sub.mp ha x (Ring.mem_commutant_iff_commute.mpr hx.symm)

theorem isQuasinilpotent_isUnit_one_add_mul {a x : R}
    (ha : Ring.IsQuasinilpotent a) (hx : Commute x a) : IsUnit (1 + a * x) :=
  Ring.isQuasinilpotent_iff.mp ha x (Ring.mem_commutant_iff_commute.mpr hx.symm)

theorem isQuasinilpotent_isUnit_one_add_mul_left {a x : R}
    (ha : Ring.IsQuasinilpotent a) (hx : Commute x a) : IsUnit (1 + x * a) :=
  Ring.isQuasinilpotent_iff_mul_left.mp ha x (Ring.mem_commutant_iff_commute.mpr hx.symm)

theorem isQuasinilpotent_isUnit_one_sub {a : R} (ha : Ring.IsQuasinilpotent a) :
    IsUnit (1 - a) := by
  simpa using Ring.isQuasinilpotent_iff_one_sub.mp ha 1
    (Ring.mem_commutant_iff_commute.mpr (Commute.one_right a))

theorem isQuasinilpotent_isUnit_one_add {a : R} (ha : Ring.IsQuasinilpotent a) :
    IsUnit (1 + a) := by
  simpa using isQuasinilpotent_isUnit_one_add_mul ha (Commute.one_left a)

theorem isQuasinilpotent_neg {a : R} (ha : Ring.IsQuasinilpotent a) :
    Ring.IsQuasinilpotent (-a) := by
  rw [Ring.isQuasinilpotent_iff]
  intro x hx
  have hx' : x ∈ Ring.commutant a := by rwa [Ring.commutant_neg] at hx
  have hu := Ring.isQuasinilpotent_iff_one_sub.mp ha x hx'
  simpa [neg_mul, sub_eq_add_neg] using hu

theorem isQuasinilpotent_neg_iff {a : R} :
    Ring.IsQuasinilpotent (-a) ↔ Ring.IsQuasinilpotent a :=
  ⟨fun h ↦ by simpa using isQuasinilpotent_neg h, isQuasinilpotent_neg⟩

/-- A central quasinilpotent element belongs to the Jacobson radical $J(R)$. -/
theorem mem_jacobson_of_mem_center_of_isQuasinilpotent {a : R}
    (hc : a ∈ Subring.center R) (ha : Ring.IsQuasinilpotent a) :
    a ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  intro y
  have hcomm : y ∈ Ring.commutant a :=
    Ring.mem_commutant_iff_commute.mpr (Subring.mem_center_iff.mp hc y).symm
  exact Ring.isQuasinilpotent_iff.mp ha y hcomm

/-- Conjugation by a unit preserves quasinilpotency. -/
theorem isQuasinilpotent_conj_units (u : Rˣ) {a : R} (ha : Ring.IsQuasinilpotent a) :
    Ring.IsQuasinilpotent (↑u⁻¹ * a * u) := by
  rw [Ring.isQuasinilpotent_iff_one_sub]
  intro x hx
  rw [Ring.mem_commutant_conj_units_iff] at hx
  have hu := Ring.isQuasinilpotent_iff_one_sub.mp ha ((u : R) * x * ↑u⁻¹) hx
  have heq : 1 - ↑u⁻¹ * a * (u : R) * x = ↑u⁻¹ * (1 - a * ((u : R) * x * ↑u⁻¹)) * (u : R) := by
    simp [sub_mul, mul_sub, mul_assoc]
  rw [heq]
  exact (u⁻¹.isUnit.mul hu).mul u.isUnit

/-- In a nontrivial ring, no quasinilpotent element is a unit. -/
theorem not_isUnit_of_isQuasinilpotent [Nontrivial R] {a : R}
    (ha : Ring.IsQuasinilpotent a) : ¬ IsUnit a := by
  rintro ⟨u, rfl⟩
  have hcomm : (↑u⁻¹ : R) ∈ Ring.commutant (u : R) := by
    rw [Ring.mem_commutant_iff, Units.inv_mul, Units.mul_inv]
  have hu := Ring.isQuasinilpotent_iff_one_sub.mp ha ↑u⁻¹ hcomm
  rw [Units.mul_inv, sub_self] at hu
  exact not_isUnit_zero hu

/-- The only idempotent quasinilpotent element in any ring is $0$. -/
theorem eq_zero_of_isQuasinilpotent_of_isIdempotentElem {e : R}
    (hq : Ring.IsQuasinilpotent e) (he : IsIdempotentElem e) : e = 0 := by
  have hu : IsUnit (1 - e) := isQuasinilpotent_isUnit_one_sub hq
  rcases hu with ⟨u, hu⟩
  have hmul : e * (u : R) = 0 := by
    rw [hu, mul_sub, mul_one, he.eq, sub_self]
  calc
    e = e * ((u : R) * ↑u⁻¹) := by rw [Units.mul_inv, mul_one]
    _ = (e * (u : R)) * ↑u⁻¹ := by rw [mul_assoc]
    _ = 0 := by rw [hmul, zero_mul]

/-- If $j \in J(R)$ and $u$ is a unit, then $u + j$ is a unit. -/
theorem isUnit_add_of_mem_jacobson {u j : R} (hu : IsUnit u) (hj : j ∈ Ring.jacobson R) :
    IsUnit (u + j) := by
  rcases hu with ⟨v, rfl⟩
  have hmem : ↑v⁻¹ * j ∈ Ring.jacobson R := Ideal.mul_mem_left _ _ hj
  have h1 : IsUnit (1 + ↑v⁻¹ * j) := by
    have := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hmem) 1
    simpa using this
  have heq : (v : R) + j = v * (1 + ↑v⁻¹ * j) := by
    simp [mul_add, ← mul_assoc]
  rw [heq]
  exact v.isUnit.mul h1

/-- If $j \in J(R)$ and $u$ is a unit, then $j + u$ is a unit. -/
theorem isUnit_mem_jacobson_add {j u : R} (hj : j ∈ Ring.jacobson R) (hu : IsUnit u) :
    IsUnit (j + u) := by
  rw [add_comm]
  exact isUnit_add_of_mem_jacobson hu hj

/-- If $j \in J(R)$ and $u$ is a unit, then $u - j$ is a unit. -/
theorem isUnit_sub_of_mem_jacobson {u j : R} (hu : IsUnit u) (hj : j ∈ Ring.jacobson R) :
    IsUnit (u - j) := by
  rw [sub_eq_add_neg]
  exact isUnit_add_of_mem_jacobson hu (neg_mem hj)

end QuasinilpotentAPI

/-- A ring $R$ is a UJ ring (also called a JU ring) if $u - 1 \in J(R)$ for every unit $u \in R$
(equivalently $U(R) = 1 + J(R)$). -/
class IsUJRing (R : Type*) [Ring R] : Prop where
  /-- Every unit of $R$ differs from $1$ by an element of the Jacobson radical. -/
  sub_one_mem_jacobson : ∀ ⦃u : R⦄, IsUnit u → u - 1 ∈ Ring.jacobson R

/-- A ring $R$ is a UQ ring if $u - 1 \in QN(R)$ for every unit $u \in R$
(equivalently $U(R) = 1 + QN(R)$). -/
class IsUQRing (R : Type*) [Ring R] : Prop where
  /-- Every unit of $R$ differs from $1$ by a quasinilpotent element. -/
  isQuasinilpotent_sub_one : ∀ ⦃u : R⦄, IsUnit u → Ring.IsQuasinilpotent (u - 1)

section RingClasses

variable {R S : Type*} [Ring R] [Ring S]

@[simp]
theorem isUJRing_iff : IsUJRing R ↔ ∀ ⦃u : R⦄, IsUnit u → u - 1 ∈ Ring.jacobson R :=
  ⟨fun h ↦ h.sub_one_mem_jacobson, fun h ↦ ⟨h⟩⟩

/-- Characterization of UJ rings as $U(R) = 1 + J(R)$. -/
theorem isUJRing_iff_setOf_isUnit :
    IsUJRing R ↔ {u : R | IsUnit u} = (fun j ↦ 1 + j) '' (Ring.jacobson R : Set R) := by
  rw [isUJRing_iff]
  constructor
  · intro h
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
    constructor
    · intro hu
      exact ⟨u - 1, h hu, by abel⟩
    · rintro ⟨j, hj, rfl⟩
      exact isUnit_add_of_mem_jacobson isUnit_one hj
  · intro h u hu
    have hu' : u ∈ (fun j ↦ 1 + j) '' (Ring.jacobson R : Set R) := by
      rw [← h]
      exact hu
    rcases hu' with ⟨j, hj, rfl⟩
    simpa using hj

@[simp]
theorem isUQRing_iff : IsUQRing R ↔ ∀ ⦃u : R⦄, IsUnit u → Ring.IsQuasinilpotent (u - 1) :=
  ⟨fun h ↦ h.isQuasinilpotent_sub_one, fun h ↦ ⟨h⟩⟩

/-- Characterization of UQ rings as $U(R) = 1 + QN(R)$. -/
theorem isUQRing_iff_setOf_isUnit :
    IsUQRing R ↔ {u : R | IsUnit u} = (fun q ↦ 1 + q) '' Ring.quasinilpotentSet R := by
  rw [isUQRing_iff]
  constructor
  · intro h
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_image, Ring.mem_quasinilpotentSet_iff]
    constructor
    · intro hu
      exact ⟨u - 1, h hu, by abel⟩
    · rintro ⟨q, hq, rfl⟩
      exact isQuasinilpotent_isUnit_one_add hq
  · intro h u hu
    have hu' : u ∈ (fun q ↦ 1 + q) '' Ring.quasinilpotentSet R := by
      rw [← h]
      exact hu
    rcases hu' with ⟨q, hq, rfl⟩
    simpa using hq

/-- Every UU ring is a UQ ring. -/
theorem isUQRing_of_isUURing [Ring.IsUURing R] : IsUQRing R where
  isQuasinilpotent_sub_one _ hu :=
    Ring.isQuasinilpotent_of_isNilpotent (Ring.IsUURing.isNilpotent_sub_one_of_isUnit hu)

/-- Every UJ ring is a UQ ring. -/
theorem IsUJRing.toIsUQRing [IsUJRing R] : IsUQRing R where
  isQuasinilpotent_sub_one _ hu :=
    Ring.isQuasinilpotent_of_mem_jacobson (IsUJRing.sub_one_mem_jacobson hu)

theorem IsUQRing.isQuasinilpotent_one_sub [IsUQRing R] {u : R} (hu : IsUnit u) :
    Ring.IsQuasinilpotent (1 - u) := by
  simpa using isQuasinilpotent_neg (IsUQRing.isQuasinilpotent_sub_one hu)

theorem IsUQRing.isQuasinilpotent_one_add [IsUQRing R] {u : R} (hu : IsUnit u) :
    Ring.IsQuasinilpotent (1 + u) := by
  have hnu : IsUnit (-u) := hu.neg
  have hq := IsUQRing.isQuasinilpotent_sub_one hnu
  have hneg := isQuasinilpotent_neg hq
  simpa [sub_eq_add_neg, add_comm] using hneg

theorem IsUQRing.isQuasinilpotent_add_one [IsUQRing R] {u : R} (hu : IsUnit u) :
    Ring.IsQuasinilpotent (u + 1) := by
  rw [add_comm]
  exact IsUQRing.isQuasinilpotent_one_add hu

instance instIsUJRingOfSubsingleton [Subsingleton R] : IsUJRing R where
  sub_one_mem_jacobson u _ := by
    rw [Subsingleton.elim (u - 1) 0]
    exact zero_mem _

instance instIsUQRingOfSubsingleton [Subsingleton R] : IsUQRing R :=
  isUQRing_of_isUURing

/-- Every Boolean ring is a UU ring. -/
theorem isUURing_of_booleanRing (B : Type*) [BooleanRing B] : Ring.IsUURing B where
  isNilpotent_sub_one_of_isUnit u hu := by
    rcases hu with ⟨v, rfl⟩
    have hv : (v : B) = 1 := by
      have hsq : (v : B) * (v : B) = (v : B) := BooleanRing.mul_self (v : B)
      calc
        (v : B) = ↑v⁻¹ * ((v : B) * (v : B)) := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ↑v⁻¹ * (v : B) := by rw [hsq]
        _ = 1 := Units.inv_mul v
    rw [hv, sub_self]
    exact IsNilpotent.zero

/-- Every Boolean ring is a UJ ring. -/
instance instIsUJRingBooleanRing {B : Type*} [BooleanRing B] : IsUJRing B where
  sub_one_mem_jacobson u hu := by
    rcases hu with ⟨v, rfl⟩
    have hv : (v : B) = 1 := by
      have hsq : (v : B) * (v : B) = (v : B) := BooleanRing.mul_self (v : B)
      calc
        (v : B) = ↑v⁻¹ * ((v : B) * (v : B)) := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ↑v⁻¹ * (v : B) := by rw [hsq]
        _ = 1 := Units.inv_mul v
    rw [hv, sub_self]
    exact zero_mem _

theorem isUJRing_ringEquiv_iff (e : R ≃+* S) : IsUJRing R ↔ IsUJRing S := by
  rw [isUJRing_iff, isUJRing_iff]
  constructor
  · intro h s hs
    have hu : IsUnit (e.symm s) := hs.map e.symm
    have hm := (e.mem_jacobson_iff).mpr (h hu)
    simpa [map_sub, map_one] using hm
  · intro h r hr
    have hu : IsUnit (e r) := hr.map e
    have hm : e (r - 1) ∈ Ring.jacobson S := by simpa [map_sub, map_one] using h hu
    exact e.mem_jacobson_iff.mp hm

theorem isUQRing_ringEquiv_iff (e : R ≃+* S) : IsUQRing R ↔ IsUQRing S := by
  rw [isUQRing_iff, isUQRing_iff]
  constructor
  · intro h s hs
    have hu : IsUnit (e.symm s) := hs.map e.symm
    have hq' : Ring.IsQuasinilpotent (e (e.symm s - 1)) :=
      e.isQuasinilpotent_iff.mpr (h hu)
    simpa [map_sub, map_one] using hq'
  · intro h r hr
    have hu : IsUnit (e r) := hr.map e
    exact e.isQuasinilpotent_iff.mp (by simpa [map_sub, map_one] using h hu)

/-- A unital subring $S$ of $R$ is a good subring if $U(R) \cap S = U(S)$, i.e., every element of
$S$ that is a unit in $R$ is already a unit in $S$. -/
def IsGoodSubring (S : Subring R) : Prop :=
  ∀ s : S, IsUnit (s : R) → IsUnit s

theorem isGoodSubring_def (S : Subring R) :
    IsGoodSubring S = ∀ s : S, IsUnit (s : R) → IsUnit s := by
  rfl

@[simp]
theorem isGoodSubring_iff {S : Subring R} :
    IsGoodSubring S ↔ ∀ s : S, IsUnit (s : R) → IsUnit s := by
  rfl

/-- Set-theoretic formulation $U(R) \cap S = U(S)$ of a good subring. -/
theorem isGoodSubring_iff_inter_eq {S : Subring R} :
    IsGoodSubring S ↔ {r : R | IsUnit r} ∩ (S : Set R) = Subtype.val '' {s : S | IsUnit s} := by
  constructor
  · intro h
    ext r
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe, Set.mem_image]
    constructor
    · rintro ⟨hr, hs⟩
      exact ⟨⟨r, hs⟩, h ⟨r, hs⟩ hr, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨hs.map S.subtype, s.2⟩
  · intro h s hs
    have hmem : (s : R) ∈ Subtype.val '' {t : S | IsUnit t} := by
      rw [← h]
      exact ⟨hs, s.2⟩
    rcases hmem with ⟨t, ht, hts⟩
    have hst : t = s := Subtype.ext hts
    rwa [← hst]

end RingClasses

section CleanAndPotent

variable {R : Type*} [Ring R]

/-- An element $a \in R$ is quasi nil-clean if $a = e + q$ for some idempotent $e \in R$ and
quasinilpotent $q \in QN(R)$ (equivalently $a - e \in QN(R)$). -/
def IsQuasiNilCleanElem (a : R) : Prop :=
  ∃ e : R, IsIdempotentElem e ∧ Ring.IsQuasinilpotent (a - e)

theorem isQuasiNilCleanElem_def (a : R) :
    IsQuasiNilCleanElem a = ∃ e : R, IsIdempotentElem e ∧ Ring.IsQuasinilpotent (a - e) := by
  rfl

@[simp]
theorem isQuasiNilCleanElem_iff {a : R} :
    IsQuasiNilCleanElem a ↔ ∃ e : R, IsIdempotentElem e ∧ Ring.IsQuasinilpotent (a - e) := by
  rfl

theorem isQuasiNilCleanElem_iff_exists_add {a : R} :
    IsQuasiNilCleanElem a ↔
      ∃ e q : R, IsIdempotentElem e ∧ Ring.IsQuasinilpotent q ∧ a = e + q := by
  constructor
  · rintro ⟨e, he, hq⟩
    exact ⟨e, a - e, he, hq, by abel⟩
  · rintro ⟨e, q, he, hq, rfl⟩
    exact ⟨e, he, by simpa using hq⟩

/-- An element $a \in R$ is strongly quasi nil-clean if there exists an idempotent $e \in R$
commuting with $a$ such that $a - e \in QN(R)$. -/
def IsStronglyQuasiNilCleanElem (a : R) : Prop :=
  ∃ e : R, IsIdempotentElem e ∧ Commute e a ∧ Ring.IsQuasinilpotent (a - e)

theorem isStronglyQuasiNilCleanElem_def (a : R) :
    IsStronglyQuasiNilCleanElem a =
      ∃ e : R, IsIdempotentElem e ∧ Commute e a ∧ Ring.IsQuasinilpotent (a - e) := by
  rfl

@[simp]
theorem isStronglyQuasiNilCleanElem_iff {a : R} :
    IsStronglyQuasiNilCleanElem a ↔
      ∃ e : R, IsIdempotentElem e ∧ Commute e a ∧ Ring.IsQuasinilpotent (a - e) := by
  rfl

theorem isStronglyQuasiNilCleanElem_iff_exists_add {a : R} :
    IsStronglyQuasiNilCleanElem a ↔
      ∃ e q : R, IsIdempotentElem e ∧ Ring.IsQuasinilpotent q ∧ Commute e q ∧ a = e + q := by
  constructor
  · rintro ⟨e, he, hcomm, hq⟩
    refine ⟨e, a - e, he, hq, ?_, by abel⟩
    exact hcomm.sub_right (Commute.refl e)
  · rintro ⟨e, q, he, hq, hcomm, rfl⟩
    refine ⟨e, he, (Commute.refl e).add_right hcomm, by simpa using hq⟩

theorem IsStronglyQuasiNilCleanElem.isQuasiNilCleanElem {a : R}
    (ha : IsStronglyQuasiNilCleanElem a) : IsQuasiNilCleanElem a := by
  rcases ha with ⟨e, he, _, hq⟩
  exact ⟨e, he, hq⟩

end CleanAndPotent

/-- A ring $R$ is strongly quasi nil-clean if every element of $R$ is strongly quasi nil-clean. -/
class IsStronglyQuasiNilCleanRing (R : Type*) [Ring R] : Prop where
  /-- Every element of $R$ is strongly quasi nil-clean. -/
  isStronglyQuasiNilCleanElem : ∀ a : R, IsStronglyQuasiNilCleanElem a

section GSDrazinElem

variable {R : Type*} [Ring R]

@[simp]
theorem isStronglyQuasiNilCleanRing_iff :
    IsStronglyQuasiNilCleanRing R ↔ ∀ a : R, IsStronglyQuasiNilCleanElem a :=
  ⟨fun h ↦ h.isStronglyQuasiNilCleanElem, fun h ↦ ⟨h⟩⟩

/-- An element $a \in R$ is generalized strongly Drazin invertible (gs-Drazin invertible) if there
exists $x \in R$ with $x a x = x$, $a x = x a$, and $a - a x \in QN(R)$. -/
def IsGSDrazinInvertible (a : R) : Prop :=
  ∃ x : R, x * a * x = x ∧ Commute a x ∧ Ring.IsQuasinilpotent (a - a * x)

theorem isGSDrazinInvertible_def (a : R) :
    IsGSDrazinInvertible a =
      ∃ x : R, x * a * x = x ∧ Commute a x ∧ Ring.IsQuasinilpotent (a - a * x) := by
  rfl

@[simp]
theorem isGSDrazinInvertible_iff {a : R} :
    IsGSDrazinInvertible a ↔
      ∃ x : R, x * a * x = x ∧ Commute a x ∧ Ring.IsQuasinilpotent (a - a * x) := by
  rfl

end GSDrazinElem

/-- A ring $R$ is gs-Drazin invertible if every element of $R$ is gs-Drazin invertible. -/
class IsGSDrazinRing (R : Type*) [Ring R] : Prop where
  /-- Every element of $R$ is generalized strongly Drazin invertible. -/
  isGSDrazinInvertible : ∀ a : R, IsGSDrazinInvertible a

section GSDrazinEquiv

variable {R : Type*} [Ring R]

@[simp]
theorem isGSDrazinRing_iff : IsGSDrazinRing R ↔ ∀ a : R, IsGSDrazinInvertible a :=
  ⟨fun h ↦ h.isGSDrazinInvertible, fun h ↦ ⟨h⟩⟩

/-- Gürgün's equivalence recalled in Section 1: an element $a \in R$ is strongly quasi nil-clean
if and only if $a$ is gs-Drazin invertible. -/
theorem isStronglyQuasiNilCleanElem_iff_isGSDrazinInvertible {a : R} :
    IsStronglyQuasiNilCleanElem a ↔ IsGSDrazinInvertible a := by
  constructor
  · rintro ⟨e, he, hcomm, hq⟩
    have hqe : Commute (a - e) e := (hcomm.sub_right (Commute.refl e)).symm
    have hunit : IsUnit (1 + (a - e) * e) := isQuasinilpotent_isUnit_one_add_mul hq hqe.symm
    rcases hunit with ⟨u, hu⟩
    have hue : e + (a - e) * e = a * e := by
      rw [sub_mul, he.eq]
      abel
    have hu_mul_e : (u : R) * e = a * e := by
      calc
        (u : R) * e = (1 + (a - e) * e) * e := by rw [hu]
        _ = e + (a - e) * (e * e) := by noncomm_ring
        _ = a * e := by rw [he.eq, hue]
    have hcomm_u_a : Commute (u : R) a := by
      rw [hu]
      exact Commute.one_left a |>.add_left ((Commute.refl a |>.sub_left hcomm).mul_left hcomm)
    have hcomm_u_e : Commute (u : R) e := by
      rw [hu]
      exact Commute.one_left e |>.add_left (hqe.mul_left (Commute.refl e))
    have hcomm_uinv_a : Commute (↑u⁻¹ : R) a := hcomm_u_a.units_inv_left
    have hcomm_uinv_e : Commute (↑u⁻¹ : R) e := hcomm_u_e.units_inv_left
    refine ⟨↑u⁻¹ * e, ?_, ?_, ?_⟩
    · calc
        (↑u⁻¹ * e) * a * (↑u⁻¹ * e) = ↑u⁻¹ * (a * e) * ↑u⁻¹ * e := by
          rw [mul_assoc ↑u⁻¹ e a, hcomm.eq, ← mul_assoc]
        _ = ↑u⁻¹ * ((u : R) * e) * ↑u⁻¹ * e := by rw [hu_mul_e]
        _ = (↑u⁻¹ * (u : R)) * (e * ↑u⁻¹) * e := by noncomm_ring
        _ = (↑u⁻¹ * e) * e := by rw [Units.inv_mul, one_mul, hcomm_uinv_e.symm.eq]
        _ = ↑u⁻¹ * e := by rw [mul_assoc, he.eq]
    · exact (hcomm_uinv_a.mul_left hcomm).symm
    · have hax : a * (↑u⁻¹ * e) = e := by
        calc
          a * (↑u⁻¹ * e) = ↑u⁻¹ * (a * e) := by
            rw [← mul_assoc, hcomm_uinv_a.symm.eq, mul_assoc]
          _ = ↑u⁻¹ * ((u : R) * e) := by rw [hu_mul_e]
          _ = e := by rw [← mul_assoc, Units.inv_mul, one_mul]
      rwa [hax]
  · rintro ⟨x, hxax, hcomm, hq⟩
    have he : IsIdempotentElem (a * x) := by
      rw [IsIdempotentElem, mul_assoc, ← mul_assoc x a x, hxax]
    have hcomm_ax : Commute (a * x) a :=
      (Commute.refl a).mul_left hcomm.symm
    exact ⟨a * x, he, hcomm_ax, hq⟩

end GSDrazinEquiv

/-- A ring $R$ is potent (also called an $I$-ring when idempotents lift) if $R$ is semipotent and
every idempotent of $R / J(R)$ lifts to an idempotent of $R$. -/
class IsPotentRing (R : Type*) [Ring R] : Prop extends IsSemipotentRing R where
  /-- Idempotents lift modulo the Jacobson radical $J(R)$. -/
  exists_isIdempotentElem_mk_eq :
    ∀ e : R ⧸ Ring.jacobson R, IsIdempotentElem e →
      ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk (Ring.jacobson R) f = e

section PotentAPI

variable {R : Type*} [Ring R]

theorem isPotentRing_iff :
    IsPotentRing R ↔
      IsSemipotentRing R ∧
        ∀ e : R ⧸ Ring.jacobson R, IsIdempotentElem e →
          ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk (Ring.jacobson R) f = e :=
  ⟨fun h ↦ ⟨h.toIsSemipotentRing, h.exists_isIdempotentElem_mk_eq⟩,
   fun ⟨h1, h2⟩ ↦ { toIsSemipotentRing := h1, exists_isIdempotentElem_mk_eq := h2 }⟩

/-- Every exchange ring is potent. -/
instance instIsPotentRingOfIsExchangeRing [Ring.IsExchangeRing R] : IsPotentRing R where
  exists_isIdempotentElem_mk_eq _ he :=
    Ring.IsExchangeRing.exists_isIdempotentElem_mk_eq (Ring.jacobson R) he

end PotentAPI

end Papers.arxiv_2402_15455

end
