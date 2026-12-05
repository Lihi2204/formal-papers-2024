module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Omid Hasanzadeh, Arash
   Javan, Ahmad Moussavi, "Rings whose Non-Invertible Elements are Strongly Nil-Clean",
   arXiv:2404.10651, https://arxiv.org/abs/2404.10651. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NilClean.Ring
public import PaperLib.RingTheory.Artinian.StronglyPiRegular
public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import PaperLib.RingTheory.Idempotents.CleanExchange
public import PaperLib.RingTheory.Idempotents.UniquelyClean
public import PaperLib.RingTheory.Nilpotent.ReducedHierarchy
public import PaperLib.RingTheory.LocalRing.Semilocal.Semipotent
public import PaperLib.RingTheory.Idempotents.UniquelyClean.UnipotentUnits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.NonUnitalSubring.Defs
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.RingTheory.Idempotents.Jacobson
public import TauCeti.RingTheory.Jacobson.Basic
public import TauCeti.RingTheory.LocalRing.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NoncommRing

/-!
# Basic Definitions and Core Machinery for GUNC and GSNC Rings

This module formalizes the foundational ring-theoretic definitions and core structural lemmas
from Sections 1, 2, and 4 of Peter Danchev, Omid Hasanzadeh, Arash Javan, and Ahmad Moussavi,
*Rings whose Non-Invertible Elements are Strongly Nil-Clean* (`arXiv:2404.10651v1`), built on
the canonical shared carriers `Ring.IsIdempotentCentral`, `Ring.IsCleanElem`, `Ring.IsCleanRing`,
`Ring.IsStronglyCleanElem`, `Ring.IsStronglyCleanRing`, `Ring.IsExchangeElem`,
`Ring.IsExchangeRing`, `Ring.IsNilCleanElement`, `Ring.IsNilCleanRing`,
`Ring.IsStronglyNilCleanElement`, `Ring.IsStronglyNilCleanRing`, `Ring.IsTwoPrimal`,
`IsStronglyPiRegular`, `Ring.IsBoolean`, `IsSemipotentRing`, `IsSemilocalRing`,
`Ring.IsUniquelyCleanElem`, `Ring.IsUniquelyCleanRing`, `Ring.IsUniquelyNilCleanElement`,
`Ring.IsUniquelyNilCleanRing`, and `Ring.IsUURing`.

## Main declarations

- `Papers.arxiv_2404_10651.IsUniquelyStronglyCleanElem`, `IsUniquelyStronglyCleanRing`,
  `IsGUC`, `IsGUSC`: uniquely strongly clean (USC), generalized uniquely clean (GUC), and
  generalized uniquely strongly clean (GUSC) rings.
- `Papers.arxiv_2404_10651.IsGUNC`: generalized uniquely nil-clean rings.
- `Papers.arxiv_2404_10651.IsGSNC`: generalized strongly nil-clean rings.
- `Papers.arxiv_2404_10651.IsNRRing`, `IsPotentRing`: auxiliary ring-theoretic properties
  studied in the paper, together with non-degenerate witness theorems `isNRRing_zmod_four` and
  `isUniquelyStronglyCleanRing_zmod_two`.
- `Papers.arxiv_2404_10651.isGUNC_of_isUniquelyNilCleanRing`,
  `Papers.arxiv_2404_10651.isGUC_of_isUniquelyCleanRing`,
  `Papers.arxiv_2404_10651.isGSNC_of_isStronglyNilCleanRing`: implication arrows from the
  upstream uniquely nil-clean, uniquely clean, and strongly nil-clean classes.
- `Papers.arxiv_2404_10651.isExchangeElem_iff_exists_mul_right`,
  `isExchangeRing_iff_forall_exists_mul_right`: Nicholson's right-ideal characterization of
  exchange elements and rings (`e ∈ aR` and `1 - e ∈ (1 - a)R`).

## Source correspondence

- Section 1 (Introduction and Basic Concepts): clean, strongly clean, UC, USC, GUC, GUSC,
  nil-clean, strongly nil-clean, UNC, UU, abelian, boolean, directly finite, reduced, semi-potent,
  potent, semi-local, NR, and strongly $\pi$-regular rings.
- Section 2, Definition 2.1: `IsGUNC` and the implication arrows
  `isGUNC_of_isUniquelyNilCleanRing` (`UNC → GUNC`) and `isGUC_of_isUniquelyCleanRing`
  (`UC → GUC`).
- Section 4, Definition 4.1: `IsGSNC` and the implication arrow
  `isGSNC_of_isStronglyNilCleanRing` (`Strongly nil-clean → GSNC`), complementing the upstream
  instance `Ring.IsUniquelyNilCleanRing.toIsStronglyNilCleanRing` (`UNC → Strongly nil-clean`).

## Formalization notes

None.
-/

public section

/-- A ring is *semilocal* if its quotient by the Jacobson radical is semisimple. -/
class IsSemilocalRing (R : Type*) [Ring R] : Prop where
  isSemisimpleRing_quotient_jacobson : IsSemisimpleRing (R ⧸ Ring.jacobson R)

namespace Ring

/-- A ring is *Boolean* if every element is idempotent. -/
class IsBoolean (R : Type*) [_root_.Ring R] : Prop where
  isIdempotentElem : ∀ x : R, IsIdempotentElem x

/-- An element `a` of a ring `R` is *uniquely nil-clean* if there exists a unique idempotent
`e : R` such that `a - e` is nilpotent. -/
@[expose] def IsUniquelyNilCleanElement {R : Type*} [_root_.Ring R] (a : R) : Prop :=
  ∃! e : R, IsIdempotentElem e ∧ IsNilpotent (a - e)

/-- A ring `R` is *uniquely nil-clean* if every element is uniquely nil-clean. -/
class IsUniquelyNilCleanRing (R : Type*) [_root_.Ring R] : Prop where
  isUniquelyNilCleanElement : ∀ a : R, IsUniquelyNilCleanElement a

end Ring

theorem IsIdempotentElem.isUniquelyNilCleanElement_iff_mem_center {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) : Ring.IsUniquelyNilCleanElement e ↔ e ∈ Subring.center R := by
  constructor
  · rintro ⟨f, _, huniq⟩
    have hf : f = e := (huniq e ⟨he, by rw [sub_self]; exact IsNilpotent.zero⟩).symm
    subst f
    rw [Subring.mem_center_iff]
    intro r
    have h1 : IsIdempotentElem (e + e * r * (1 - e)) := by
      rw [IsIdempotentElem]
      have h0 : (1 - e) * e = 0 := he.one_sub_mul_self
      calc (e + e * r * (1 - e)) * (e + e * r * (1 - e))
          = e * e + e * (e * r * (1 - e)) + e * r * ((1 - e) * e) +
              e * r * ((1 - e) * e) * r * (1 - e) := by noncomm_ring
        _ = e + e * r * (1 - e) := by
              rw [he.eq, h0, mul_zero, zero_mul, zero_mul, add_zero, add_zero]
              calc e + e * (e * r * (1 - e))
                  = e + (e * e) * r * (1 - e) := by noncomm_ring
                _ = e + e * r * (1 - e) := by rw [he.eq]
    have h1nil : IsNilpotent (e - (e + e * r * (1 - e))) := by
      refine ⟨2, ?_⟩
      have h0 : (1 - e) * e = 0 := he.one_sub_mul_self
      calc (e - (e + e * r * (1 - e))) ^ 2
          = e * r * ((1 - e) * e) * r * (1 - e) := by noncomm_ring
        _ = 0 := by rw [h0, mul_zero, zero_mul, zero_mul]
    have he1 : e + e * r * (1 - e) = e := huniq _ ⟨h1, h1nil⟩
    have h2 : IsIdempotentElem (e + (1 - e) * r * e) := by
      rw [IsIdempotentElem]
      have h0 : e * (1 - e) = 0 := he.mul_one_sub_self
      calc (e + (1 - e) * r * e) * (e + (1 - e) * r * e)
          = e * e + (e * (1 - e)) * r * e + (1 - e) * r * (e * e) +
              (1 - e) * r * (e * (1 - e)) * r * e := by noncomm_ring
        _ = e + (1 - e) * r * e := by
              rw [he.eq, h0, zero_mul, zero_mul, mul_zero, zero_mul, zero_mul, add_zero, add_zero]
    have h2nil : IsNilpotent (e - (e + (1 - e) * r * e)) := by
      refine ⟨2, ?_⟩
      have h0 : e * (1 - e) = 0 := he.mul_one_sub_self
      calc (e - (e + (1 - e) * r * e)) ^ 2
          = (1 - e) * r * (e * (1 - e)) * r * e := by noncomm_ring
        _ = 0 := by rw [h0, mul_zero, zero_mul, zero_mul]
    have he2 : e + (1 - e) * r * e = e := huniq _ ⟨h2, h2nil⟩
    have hleft : e * r * (1 - e) = 0 := by
      have := congrArg (· - e) he1
      simpa using this
    have hright : (1 - e) * r * e = 0 := by
      have := congrArg (· - e) he2
      simpa using this
    calc r * e = (1 - e) * r * e + e * r * e := by noncomm_ring
      _ = e * r * e := by rw [hright, zero_add]
      _ = e * r - e * r * (1 - e) := by noncomm_ring
      _ = e * r := by rw [hleft, sub_zero]
  · intro hcent
    refine ⟨e, ⟨he, by rw [sub_self]; exact IsNilpotent.zero⟩, ?_⟩
    rintro f ⟨hf, ⟨k, hk⟩⟩
    have hcomm : f * e = e * f := Subring.mem_center_iff.mp hcent f
    have hsq : (e - f) ^ 2 = e - 2 * (e * f) + f := by
      calc (e - f) ^ 2 = e * e - e * f - f * e + f * f := by noncomm_ring
        _ = e - 2 * (e * f) + f := by rw [he.eq, hf.eq, hcomm]; noncomm_ring
    have heef : e * (e * f) = e * f := by rw [← mul_assoc, he.eq]
    have hcube : (e - f) ^ 3 = e - f := by
      calc (e - f) ^ 3 = (e - f) ^ 2 * (e - f) := by noncomm_ring
        _ = (e - 2 * (e * f) + f) * (e - f) := by rw [hsq]
        _ = e * e - e * f - 2 * (e * (f * e)) + 2 * (e * (f * f)) + f * e - f * f := by
              noncomm_ring
        _ = e - e * f - 2 * (e * f) + 2 * (e * f) + e * f - f := by
              rw [he.eq, hf.eq, hcomm, heef]
        _ = e - f := by noncomm_ring
    have hodd : ∀ m : ℕ, (e - f) ^ (2 * m + 1) = e - f := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, ih,
          show (e - f) * (e - f) ^ 2 = (e - f) ^ 3 by noncomm_ring, hcube]
    have hzero : e - f = 0 := by
      rw [← hodd k, show 2 * k + 1 = k + (k + 1) by omega, pow_add, hk, zero_mul]
    exact (sub_eq_zero.mp hzero).symm

namespace Ring

instance (priority := 100) IsUniquelyNilCleanRing.toIsIdempotentCentral {R : Type*} [_root_.Ring R]
    [IsUniquelyNilCleanRing R] : IsIdempotentCentral R :=
  ⟨fun {e} he ↦ Subsemiring.mem_center_iff.mpr <| Subring.mem_center_iff.mp
    (he.isUniquelyNilCleanElement_iff_mem_center.mp
      (IsUniquelyNilCleanRing.isUniquelyNilCleanElement e))⟩

instance (priority := 100) IsUniquelyNilCleanRing.toIsStronglyNilCleanRing {R : Type*}
    [_root_.Ring R] [IsUniquelyNilCleanRing R] : PaperLib.Ring.IsStronglyNilCleanRing R :=
  ⟨fun a ↦ by
    obtain ⟨e, ⟨he, hnil⟩, _⟩ := IsUniquelyNilCleanRing.isUniquelyNilCleanElement a
    exact ⟨e, a - e, he, hnil,
      IsIdempotentCentral.commute_of_isIdempotentElem (R := R) he (a - e),
      (add_sub_cancel e a).symm⟩⟩

instance (priority := 100) IsUniquelyNilCleanRing.toIsUniquelyCleanRing {R : Type*} [_root_.Ring R]
    [IsUniquelyNilCleanRing R] : IsUniquelyCleanRing R :=
  ⟨fun a ↦ by
    obtain ⟨e, ⟨he, hnil⟩, huniq⟩ := IsUniquelyNilCleanRing.isUniquelyNilCleanElement a
    have hcomm_e : Commute (a - e) (2 * e - 1) := by
      have hc := IsIdempotentCentral.commute_of_isIdempotentElem (R := R) he (a - e)
      rw [Commute, SemiconjBy]
      calc (a - e) * (2 * e - 1) = 2 * ((a - e) * e) - (a - e) := by noncomm_ring
        _ = 2 * (e * (a - e)) - (a - e) := by rw [hc.symm.eq]
        _ = (2 * e - 1) * (a - e) := by noncomm_ring
    have h2e1_unit : IsUnit (2 * e - 1) := by
      refine ⟨⟨2 * e - 1, 2 * e - 1, ?_, ?_⟩, rfl⟩ <;>
      · calc (2 * e - 1) * (2 * e - 1) = 4 * (e * e) - 4 * e + 1 := by noncomm_ring
          _ = 1 := by rw [he.eq]; noncomm_ring
    have hunit_add : ∀ {u r : R}, IsUnit u → IsNilpotent r → Commute r u → IsUnit (u + r) := by
      intro u r hu hr hc
      obtain ⟨u', rfl⟩ := hu
      have hnil' : IsNilpotent ((↑u'⁻¹ : R) * r) := hc.symm.units_inv_left.isNilpotent_mul_left hr
      have heq : (↑u' : R) + r = (↑u' : R) * (1 + (↑u'⁻¹ : R) * r) := by
        rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
      rw [heq]
      exact u'.isUnit.mul hnil'.isUnit_one_add
    have hunit : IsUnit (a - (1 - e)) := by
      have heq : a - (1 - e) = (2 * e - 1) + (a - e) := by noncomm_ring
      rw [heq]
      exact hunit_add h2e1_unit hnil hcomm_e
    refine ⟨1 - e, ⟨he.one_sub, hunit⟩, ?_⟩
    rintro f ⟨hf, hfu⟩
    obtain ⟨g, ⟨hg, hgnil⟩, _⟩ := IsUniquelyNilCleanRing.isUniquelyNilCleanElement (a - f)
    have hg_comm : Commute (-(a - f - g)) (a - f) := by
      have hc := IsIdempotentCentral.commute_of_isIdempotentElem (R := R) hg (a - f)
      rw [Commute, SemiconjBy]
      calc -(a - f - g) * (a - f) = -((a - f) * (a - f)) + g * (a - f) := by noncomm_ring
        _ = -((a - f) * (a - f)) + (a - f) * g := by rw [hc.eq]
        _ = (a - f) * -(a - f - g) := by noncomm_ring
    have hg_unit : IsUnit g := by
      have heq : g = (a - f) + -(a - f - g) := by noncomm_ring
      rw [heq]
      exact hunit_add hfu hgnil.neg hg_comm
    have hg1 : g = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit hg_unit).mp hg
    rw [hg1] at hgnil
    have h2nil : IsNilpotent (2 : R) := PaperLib.Ring.isNilpotent_two_of_isNilCleanRing
    have h2f_nil : IsNilpotent (2 * f) :=
      ((Nat.commute_cast f 2).symm.isNilpotent_mul_right (by simpa using h2nil))
    have hcomm_2f : Commute (a - f - 1) (2 * f) := by
      have hc := IsIdempotentCentral.commute_of_isIdempotentElem (R := R) hf (a - f - 1)
      rw [Commute, SemiconjBy]
      calc (a - f - 1) * (2 * f) = 2 * ((a - f - 1) * f) := by noncomm_ring
        _ = 2 * (f * (a - f - 1)) := by rw [hc.symm.eq]
        _ = (2 * f) * (a - f - 1) := by noncomm_ring
    have hfnil : IsNilpotent (a - (1 - f)) := by
      have heq : a - (1 - f) = (a - f - 1) + 2 * f := by noncomm_ring
      rw [heq]
      exact hcomm_2f.isNilpotent_add hgnil h2f_nil
    have h1f : 1 - f = e := huniq (1 - f) ⟨hf.one_sub, hfnil⟩
    calc f = 1 - (1 - f) := (sub_sub_cancel 1 f).symm
      _ = 1 - e := by rw [h1f]⟩

instance (priority := 100) IsBoolean.instIsUniquelyNilCleanRing {R : Type*} [_root_.Ring R]
    [IsBoolean R] : IsUniquelyNilCleanRing R :=
  ⟨fun a ↦ ⟨a, ⟨IsBoolean.isIdempotentElem a, by rw [sub_self]; exact IsNilpotent.zero⟩, by
    rintro f ⟨_, ⟨k, hk⟩⟩
    have hid : IsIdempotentElem (a - f) := IsBoolean.isIdempotentElem (a - f)
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [pow_zero] at hk
      have : Subsingleton R := subsingleton_of_zero_eq_one hk.symm
      exact Subsingleton.elim f a
    · have hpow : (a - f) ^ k = a - f := by
        rw [← Nat.sub_add_cancel hkpos]
        exact hid.pow_succ_eq (k - 1)
      rw [hpow] at hk
      exact (sub_eq_zero.mp hk).symm⟩⟩

instance (priority := 100) instIsUniquelyNilCleanRingOfSubsingleton {R : Type*} [_root_.Ring R]
    [Subsingleton R] : IsUniquelyNilCleanRing R :=
  ⟨fun a ↦ ⟨a, ⟨Subsingleton.elim _ _, ⟨0, Subsingleton.elim _ _⟩⟩,
    fun f _ ↦ Subsingleton.elim f a⟩⟩

end Ring

private theorem isUniquelyNilCleanRing_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (φ : A ≃+* B)
    (hA : Ring.IsUniquelyNilCleanRing A) : Ring.IsUniquelyNilCleanRing B := by
  refine ⟨fun b ↦ ?_⟩
  obtain ⟨f, ⟨hf, ⟨k, hk⟩⟩, huniq⟩ := hA.isUniquelyNilCleanElement (φ.symm b)
  refine ⟨φ f, ⟨by rw [IsIdempotentElem, ← map_mul, hf.eq],
    ⟨k, by rw [← φ.apply_symm_apply b, ← map_sub, ← map_pow, hk, map_zero]⟩⟩, ?_⟩
  rintro g ⟨hg, ⟨m, hm⟩⟩
  have hg' : φ.symm g = f := huniq (φ.symm g)
    ⟨by rw [IsIdempotentElem, ← map_mul, hg.eq],
     ⟨m, by rw [← map_sub, ← map_pow, hm, map_zero]⟩⟩
  rw [← φ.apply_symm_apply g, hg']

theorem RingEquiv.isUniquelyNilCleanRing_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.IsUniquelyNilCleanRing R ↔ Ring.IsUniquelyNilCleanRing S :=
  ⟨isUniquelyNilCleanRing_of_ringEquiv e, isUniquelyNilCleanRing_of_ringEquiv e.symm⟩

namespace Papers.arxiv_2404_10651

open PaperLib

universe u v

section RingDefs

/-! ### Auxiliary ring-theoretic properties -/

/-- A ring is an *NR ring* if its set of nilpotent elements forms a (non-unital) subring. -/
def IsNRRing (R : Type u) [Ring R] : Prop :=
  ∃ S : NonUnitalSubring R, (S : Set R) = {a : R | IsNilpotent a}

theorem isNRRing_def (R : Type u) [Ring R] :
    IsNRRing R = ∃ S : NonUnitalSubring R, (S : Set R) = {a : R | IsNilpotent a} := by
  rfl

/-- A ring is an NR ring if and only if its nilpotent elements are closed under addition and
multiplication. -/
theorem isNRRing_iff {R : Type u} [Ring R] :
    IsNRRing R ↔
      ∀ a b : R, IsNilpotent a → IsNilpotent b → IsNilpotent (a + b) ∧ IsNilpotent (a * b) := by
  constructor
  · rintro ⟨S, hS⟩ a b ha hb
    have haS : a ∈ S := SetLike.mem_coe.mp (hS.symm ▸ ha)
    have hbS : b ∈ S := SetLike.mem_coe.mp (hS.symm ▸ hb)
    have hadd : a + b ∈ (S : Set R) := S.add_mem haS hbS
    have hmul : a * b ∈ (S : Set R) := S.mul_mem haS hbS
    rw [hS] at hadd hmul
    exact ⟨hadd, hmul⟩
  · intro h
    refine ⟨{
      carrier := {a : R | IsNilpotent a}
      mul_mem' := fun {a b} ha hb ↦ (h a b ha hb).2
      add_mem' := fun {a b} ha hb ↦ (h a b ha hb).1
      zero_mem' := IsNilpotent.zero
      neg_mem' := fun {a} ⟨n, hn⟩ ↦ ⟨n, by rw [neg_pow, hn, mul_zero]⟩ }, rfl⟩

/-- A ring is *potent* ($I$-ring) if it is semi-potent and every idempotent of $R / J(R)$ lifts
to an idempotent of $R$. -/
def IsPotentRing (R : Type u) [Ring R] : Prop :=
  IsSemipotentRing R ∧ ∀ x : R ⧸ Ring.jacobson R, IsIdempotentElem x →
    ∃ e : R, IsIdempotentElem e ∧ Ideal.Quotient.mk (Ring.jacobson R) e = x

theorem isPotentRing_def (R : Type u) [Ring R] :
    IsPotentRing R = (IsSemipotentRing R ∧ ∀ x : R ⧸ Ring.jacobson R, IsIdempotentElem x →
      ∃ e : R, IsIdempotentElem e ∧ Ideal.Quotient.mk (Ring.jacobson R) e = x) := by
  rfl

@[simp]
theorem isPotentRing_iff {R : Type u} [Ring R] :
    IsPotentRing R ↔ IsSemipotentRing R ∧ ∀ x : R ⧸ Ring.jacobson R, IsIdempotentElem x →
      ∃ e : R, IsIdempotentElem e ∧ Ideal.Quotient.mk (Ring.jacobson R) e = x := by
  rfl

/-! ### Uniquely strongly clean, GUC, GUSC, GUNC, and GSNC predicates -/

/-- An element $a \in R$ is *uniquely strongly clean* if there is a unique idempotent $e \in R$
such that $a - e \in U(R)$ and $ae = ea$. -/
@[expose] def IsUniquelyStronglyCleanElem {R : Type u} [Ring R] (a : R) : Prop :=
  ∃! e : R, IsIdempotentElem e ∧ IsUnit (a - e) ∧ Commute a e

theorem isUniquelyStronglyCleanElem_def {R : Type u} [Ring R] (a : R) :
    IsUniquelyStronglyCleanElem a =
      (∃! e : R, IsIdempotentElem e ∧ IsUnit (a - e) ∧ Commute a e) :=
  rfl

@[simp]
theorem isUniquelyStronglyCleanElem_iff {R : Type u} [Ring R] {a : R} :
    IsUniquelyStronglyCleanElem a ↔
      ∃! e : R, IsIdempotentElem e ∧ IsUnit (a - e) ∧ Commute a e :=
  Iff.rfl

/-- A ring is *uniquely strongly clean* (USC) if every element is uniquely strongly clean. -/
@[expose] def IsUniquelyStronglyCleanRing (R : Type u) [Ring R] : Prop :=
  ∀ a : R, IsUniquelyStronglyCleanElem a

theorem isUniquelyStronglyCleanRing_def (R : Type u) [Ring R] :
    IsUniquelyStronglyCleanRing R = ∀ a : R, IsUniquelyStronglyCleanElem a :=
  rfl

@[simp]
theorem isUniquelyStronglyCleanRing_iff {R : Type u} [Ring R] :
    IsUniquelyStronglyCleanRing R ↔ ∀ a : R, IsUniquelyStronglyCleanElem a :=
  Iff.rfl

/-- A ring is *generalized uniquely clean* (GUC) if every non-unit is uniquely clean. -/
@[expose] def IsGUC (R : Type u) [Ring R] : Prop :=
  ∀ a : R, ¬ IsUnit a → Ring.IsUniquelyCleanElem a

theorem isGUC_def (R : Type u) [Ring R] :
    IsGUC R = ∀ a : R, ¬ IsUnit a → Ring.IsUniquelyCleanElem a :=
  rfl

@[simp]
theorem isGUC_iff {R : Type u} [Ring R] :
    IsGUC R ↔ ∀ a : R, ¬ IsUnit a → Ring.IsUniquelyCleanElem a :=
  Iff.rfl

/-- A ring is *generalized uniquely strongly clean* (GUSC) if every non-unit is uniquely
strongly clean. -/
@[expose] def IsGUSC (R : Type u) [Ring R] : Prop :=
  ∀ a : R, ¬ IsUnit a → IsUniquelyStronglyCleanElem a

theorem isGUSC_def (R : Type u) [Ring R] :
    IsGUSC R = ∀ a : R, ¬ IsUnit a → IsUniquelyStronglyCleanElem a :=
  rfl

@[simp]
theorem isGUSC_iff {R : Type u} [Ring R] :
    IsGUSC R ↔ ∀ a : R, ¬ IsUnit a → IsUniquelyStronglyCleanElem a :=
  Iff.rfl

/-- A ring $R$ is *generalized uniquely nil-clean* (GUNC) if every non-invertible element in $R$
is uniquely nil-clean. -/
@[expose] def IsGUNC (R : Type u) [Ring R] : Prop :=
  ∀ a : R, ¬ IsUnit a → Ring.IsUniquelyNilCleanElement a

theorem isGUNC_def (R : Type u) [Ring R] :
    IsGUNC R = ∀ a : R, ¬ IsUnit a → Ring.IsUniquelyNilCleanElement a :=
  rfl

@[simp]
theorem isGUNC_iff {R : Type u} [Ring R] :
    IsGUNC R ↔ ∀ a : R, ¬ IsUnit a → Ring.IsUniquelyNilCleanElement a :=
  Iff.rfl

/-- A ring $R$ is *generalized strongly nil-clean* (GSNC) if every non-invertible element in $R$
is strongly nil-clean. -/
@[expose] def IsGSNC (R : Type u) [Ring R] : Prop :=
  ∀ a : R, ¬ IsUnit a → Ring.IsStronglyNilCleanElement a

theorem isGSNC_def (R : Type u) [Ring R] :
    IsGSNC R = ∀ a : R, ¬ IsUnit a → Ring.IsStronglyNilCleanElement a :=
  rfl

@[simp]
theorem isGSNC_iff {R : Type u} [Ring R] :
    IsGSNC R ↔ ∀ a : R, ¬ IsUnit a → Ring.IsStronglyNilCleanElement a :=
  Iff.rfl

/-! ### Non-degenerate witness theorems for local ring predicates -/

/-- $\mathbb{Z}_4$ is a nontrivial NR ring possessing a nonzero nilpotent element ($2$). -/
theorem isNRRing_zmod_four :
    Nontrivial (ZMod 4) ∧ IsNRRing (ZMod 4) ∧ ∃ q : ZMod 4, q ≠ 0 ∧ IsNilpotent q := by
  refine ⟨⟨⟨0, 1, by decide⟩⟩, ?_, 2, by decide, ⟨2, by decide⟩⟩
  rw [isNRRing_iff]
  intro a b ha hb
  refine ⟨(Commute.all a b).isNilpotent_add ha hb, ?_⟩
  obtain ⟨n, hn⟩ := ha
  exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩

/-- $\mathbb{Z}_2$ is a nontrivial uniquely strongly clean ring. -/
theorem isUniquelyStronglyCleanRing_zmod_two :
    Nontrivial (ZMod 2) ∧ IsUniquelyStronglyCleanRing (ZMod 2) := by
  have : Nontrivial (ZMod 2) := ⟨⟨0, 1, by decide⟩⟩
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  refine ⟨this, fun a ↦ ?_⟩
  rcases hcases a with rfl | rfl
  · refine ⟨1, ⟨IsIdempotentElem.one, ?_, Commute.zero_left 1⟩, ?_⟩
    · exact ⟨⟨(0 : ZMod 2) - 1, -1, by decide, by decide⟩, rfl⟩
    · rintro e ⟨_, hu, _⟩
      rcases hcases e with rfl | rfl
      · exfalso; rw [sub_zero] at hu; exact not_isUnit_zero hu
      · rfl
  · refine ⟨0, ⟨IsIdempotentElem.zero, by simp, Commute.zero_right 1⟩, ?_⟩
    rintro e ⟨_, hu, _⟩
    rcases hcases e with rfl | rfl
    · rfl
    · exfalso; rw [sub_self] at hu; exact not_isUnit_zero hu

end RingDefs

/-! ### Foundational structural lemmas -/

section CoreLemmas

variable {R : Type u} [Ring R]

/-- Nicholson's left/right symmetry of exchange elements: an element $x \in R$ is an exchange
element (`e ∈ Rx` and `1 - e ∈ R(1 - x)`) if and only if there exists an idempotent $e \in R$
with $e \in xR$ and $1 - e \in (1 - x)R$. -/
theorem isExchangeElem_iff_exists_mul_right {x : R} :
    Ring.IsExchangeElem x ↔
      ∃ e r s : R, IsIdempotentElem e ∧ e = x * r ∧ 1 - e = (1 - x) * s := by
  rw [Ring.isExchangeElem_iff_exists_mul]
  constructor
  · rintro ⟨f, c₀, d₀, hf, hc₀, hd₀⟩
    let c : R := f * c₀
    let d : R := (1 - f) * d₀
    have hcx : c * x = f := by rw [mul_assoc, hc₀, hf.eq]
    have hfc : f * c = c := by simp only [c, ← mul_assoc, hf.eq]
    have hdu : d * (1 - x) = 1 - f := by rw [mul_assoc, hd₀, hf.one_sub.eq]
    have hfd : f * d = 0 := by simp only [d, ← mul_assoc, hf.mul_one_sub_self, zero_mul]
    let r : R := 1 - (1 - x) * (d - c)
    let s : R := 1 - x * (c - d)
    let e : R := x * r
    have h1e : 1 - e = (1 - x) * s := by
      dsimp only [e, r, s]
      noncomm_ring
    have hru : r * (1 - x) = (1 - x) * c := by
      have hcu : c * (1 - x) = c - f := by rw [mul_sub, mul_one, hcx]
      calc (1 - (1 - x) * (d - c)) * (1 - x)
          = (1 - x) - (1 - x) * (d * (1 - x)) + (1 - x) * (c * (1 - x)) := by noncomm_ring
        _ = (1 - x) - (1 - x) * (1 - f) + (1 - x) * (c - f) := by rw [hdu, hcu]
        _ = (1 - x) * c := by noncomm_ring
    have hxcs : x * c * s = 0 := by
      calc x * c * (1 - x * (c - d))
          = x * c - x * ((c * x) * c) + x * ((c * x) * d) := by noncomm_ring
        _ = x * c - x * c + 0 := by rw [hcx, hfc, hfd, mul_zero]
        _ = 0 := by noncomm_ring
    have he_idem : IsIdempotentElem e := by
      rw [isIdempotentElem_iff_mul_one_sub_self, h1e]
      calc (x * r) * ((1 - x) * s)
          = x * (r * (1 - x)) * s := by simp only [mul_assoc]
        _ = (x * (1 - x)) * c * s := by rw [hru]; simp only [mul_assoc]
        _ = (1 - x) * (x * c * s) := by noncomm_ring
        _ = 0 := by rw [hxcs, mul_zero]
    exact ⟨e, r, s, he_idem, rfl, h1e⟩
  · rintro ⟨f, c₀, d₀, hf, hc₀, hd₀⟩
    let c : R := c₀ * f
    let d : R := d₀ * (1 - f)
    have hxc : x * c = f := by rw [← mul_assoc, ← hc₀, hf.eq]
    have hcf : c * f = c := by simp only [c, mul_assoc, hf.eq]
    have hud : (1 - x) * d = 1 - f := by rw [← mul_assoc, ← hd₀, hf.one_sub.eq]
    have hdf : d * f = 0 := by simp only [d, mul_assoc, hf.one_sub_mul_self, mul_zero]
    let a : R := 1 - (d - c) * (1 - x)
    let b : R := 1 - (c - d) * x
    let e : R := a * x
    have h1e : b * (1 - x) = 1 - e := by
      dsimp only [e, a, b]
      noncomm_ring
    have hua : (1 - x) * a = c * (1 - x) := by
      have huc : (1 - x) * c = c - f := by rw [sub_mul, one_mul, hxc]
      calc (1 - x) * (1 - (d - c) * (1 - x))
          = (1 - x) - ((1 - x) * d) * (1 - x) + ((1 - x) * c) * (1 - x) := by noncomm_ring
        _ = (1 - x) - (1 - f) * (1 - x) + (c - f) * (1 - x) := by rw [hud, huc]
        _ = c * (1 - x) := by noncomm_ring
    have hbcx : b * (c * x) = 0 := by
      calc (1 - (c - d) * x) * (c * x)
          = c * x - (c * (x * c)) * x + (d * (x * c)) * x := by noncomm_ring
        _ = c * x - c * x + 0 := by rw [hxc, hcf, hdf, zero_mul]
        _ = 0 := by noncomm_ring
    have he_idem : IsIdempotentElem e := by
      rw [isIdempotentElem_iff_one_sub_mul_self, ← h1e]
      calc (b * (1 - x)) * (a * x)
          = b * ((1 - x) * a) * x := by simp only [mul_assoc]
        _ = b * c * ((1 - x) * x) := by rw [hua]; simp only [mul_assoc]
        _ = (b * (c * x)) * (1 - x) := by noncomm_ring
        _ = 0 := by rw [hbcx, zero_mul]
    exact ⟨e, a, b, he_idem, rfl, h1e⟩

/-- Right-ideal characterization of `Ring.IsExchangeRing`: for every $a \in R$, there exists an
idempotent $e \in aR$ with $1 - e \in (1 - a)R$. -/
theorem isExchangeRing_iff_forall_exists_mul_right :
    Ring.IsExchangeRing R ↔
      ∀ a : R, ∃ e r s : R, IsIdempotentElem e ∧ e = a * r ∧ 1 - e = (1 - a) * s := by
  simp only [Ring.isExchangeRing_iff, isExchangeElem_iff_exists_mul_right]

/-- Construct `Ring.IsIdempotentCentral R` from membership of all idempotents in
`Subring.center R`. -/
theorem isIdempotentCentral_of_forall_mem_subring_center
    (h : ∀ e : R, IsIdempotentElem e → e ∈ Subring.center R) :
    Ring.IsIdempotentCentral R :=
  ⟨fun _ he ↦ Subsemiring.mem_center_iff.mpr (Subring.mem_center_iff.mp (h _ he))⟩

/-- If $e$ and $f$ are commuting idempotents and $e - f$ is nilpotent, then $e = f$. -/
theorem IsIdempotentElem.eq_of_sub_isNilpotent_of_commute {e f : R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hc : Commute e f)
    (hnil : IsNilpotent (e - f)) : e = f := by
  have hcube : (e - f) ^ 3 = e - f := by
    have hef : e * (f * e) = e * f := by rw [← mul_assoc, hc.eq, mul_assoc, he.eq]
    have hfe : f * (e * f) = e * f := by rw [← mul_assoc, ← hc.eq, mul_assoc, hf.eq]
    have heef : e * (e * f) = e * f := by rw [← mul_assoc, he.eq]
    have hffe : f * (f * e) = f * e := by rw [← mul_assoc, hf.eq]
    calc (e - f) ^ 3
        = (e - f) * ((e - f) * (e - f)) := by rw [pow_succ', pow_two]
      _ = e * (e * e) - e * (e * f) - e * (f * e) + e * (f * f) -
          f * (e * e) + f * (e * f) + f * (f * e) - f * (f * f) := by noncomm_ring
      _ = e - e * f - e * f + e * f - f * e + e * f + f * e - f := by
          simp only [he.eq, hf.eq, heef, hef, hfe, hffe]
      _ = e - f := by noncomm_ring
  obtain ⟨k, hk⟩ := hnil
  have hodd : ∀ m : ℕ, (e - f) ^ (2 * m + 1) = e - f := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      calc (e - f) ^ (2 * (m + 1) + 1)
          = (e - f) ^ ((2 * m + 1) + 2) := by rw [hexp]
        _ = (e - f) ^ (2 * m + 1) * (e - f) ^ 2 := by rw [pow_add]
        _ = (e - f) * (e - f) ^ 2 := by rw [ih]
        _ = (e - f) ^ 3 := by rw [← pow_succ']
        _ = e - f := hcube
  have hpow : (e - f) ^ (2 * k + 1) = 0 := by
    have hle : k ≤ 2 * k + 1 := by omega
    rw [← Nat.add_sub_of_le hle, pow_add, hk, zero_mul]
  rw [hodd k] at hpow
  exact sub_eq_zero.mp hpow

/-- If $r \in R$ is nilpotent, then $1 - r$ is a unit. -/
theorem isUnit_one_sub_of_isNilpotent {r : R} (hr : IsNilpotent r) : IsUnit (1 - r) := by
  obtain ⟨n, hn⟩ := hr
  have hsum1 : ∀ m : ℕ, (1 - r) * ∑ i ∈ Finset.range m, r ^ i = 1 - r ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
      noncomm_ring
  have hsum2 : ∀ m : ℕ, (∑ i ∈ Finset.range m, r ^ i) * (1 - r) = 1 - r ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      noncomm_ring
  refine ⟨⟨1 - r, ∑ i ∈ Finset.range n, r ^ i, ?_, ?_⟩, rfl⟩
  · rw [hsum1, hn, sub_zero]
  · rw [hsum2, hn, sub_zero]

/-- If $r \in R$ is nilpotent, then $1 + r$ is a unit. -/
theorem isUnit_one_add_of_isNilpotent {r : R} (hr : IsNilpotent r) : IsUnit (1 + r) := by
  have hneg : IsNilpotent (-r) := by
    obtain ⟨n, hn⟩ := hr
    exact ⟨n, by rw [neg_pow, hn, mul_zero]⟩
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_isNilpotent hneg

/-- If $r \in R$ is nilpotent and commutes with a unit $u$, then $u + r$ is a unit. -/
theorem isUnit_add_of_isUnit_of_isNilpotent_of_commute {u r : R} (hu : IsUnit u)
    (hr : IsNilpotent r) (hcomm : Commute r u) : IsUnit (u + r) := by
  obtain ⟨u', rfl⟩ := hu
  have hcomm_inv : Commute r (↑u'⁻¹ : R) := by
    rw [Commute, SemiconjBy]
    calc r * ↑u'⁻¹ = ↑u'⁻¹ * (↑u' * r) * ↑u'⁻¹ := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u'⁻¹ * (r * ↑u') * ↑u'⁻¹ := by rw [hcomm.eq]
      _ = ↑u'⁻¹ * r := by rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  have hnil' : IsNilpotent (↑u'⁻¹ * r) := by
    obtain ⟨n, hn⟩ := hr
    exact ⟨n, by rw [hcomm_inv.symm.mul_pow, hn, mul_zero]⟩
  have h1 : IsUnit (1 + (↑u'⁻¹ : R) * r) := isUnit_one_add_of_isNilpotent hnil'
  have heq : (↑u' : R) + r = (↑u' : R) * (1 + ↑u'⁻¹ * r) := by
    rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
  rw [heq]
  exact u'.isUnit.mul h1

/-- Every strongly nil-clean element of a ring is strongly clean. -/
theorem isStronglyCleanElem_of_isStronglyNilCleanElement {a : R}
    (ha : Ring.IsStronglyNilCleanElement a) : Ring.IsStronglyCleanElem a := by
  obtain ⟨f, u, hf, hu, hcomm, hsum⟩ := ha.exists_isIdempotentElem_isUnit_commute_add
  exact ⟨f, u, hf, hu, hcomm, hsum⟩

/-- Every strongly nil-clean ring is strongly clean. -/
theorem isStronglyCleanRing_of_isStronglyNilCleanRing [Ring.IsStronglyNilCleanRing R] :
    Ring.IsStronglyCleanRing R :=
  ⟨fun a ↦ isStronglyCleanElem_of_isStronglyNilCleanElement
    (Ring.IsStronglyNilCleanRing.isStronglyNilCleanElement a)⟩

/-- Every uniquely nil-clean ring is GUNC. -/
theorem isGUNC_of_isUniquelyNilCleanRing [Ring.IsUniquelyNilCleanRing R] : IsGUNC R :=
  fun a _ ↦ Ring.IsUniquelyNilCleanRing.isUniquelyNilCleanElement a

/-- Every strongly nil-clean ring is GSNC. -/
theorem isGSNC_of_isStronglyNilCleanRing [Ring.IsStronglyNilCleanRing R] : IsGSNC R :=
  fun a _ ↦ Ring.IsStronglyNilCleanRing.isStronglyNilCleanElement a

/-- Every uniquely clean ring is GUC. -/
theorem isGUC_of_isUniquelyCleanRing [Ring.IsUniquelyCleanRing R] : IsGUC R :=
  fun a _ ↦ Ring.IsUniquelyCleanRing.isUniquelyCleanElem a

/-- Explicit binomial idempotent lift when $(a - a^2)^m = 0$: produces an idempotent $e$
commuting with $a$ such that $e - a = (a - a^2) w$ for some $w$ commuting with $a$. -/
private lemma exists_idempotent_lift_pow {a : R} {m : ℕ} (hm : (a - a ^ 2) ^ m = 0) :
    ∃ e w : R, IsIdempotentElem e ∧ Commute a e ∧ Commute a w ∧ e - a = (a - a ^ 2) * w := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [pow_zero] at hm
    have hsub : Subsingleton R := subsingleton_of_zero_eq_one hm.symm
    exact ⟨0, 0, IsIdempotentElem.zero, Commute.zero_right a, Commute.zero_right a,
      Subsingleton.elim _ _⟩
  · have hcomm_a_1a : Commute a (1 - a) := (Commute.one_right a).sub_right (Commute.refl a)
    let p : R :=
      ∑ k ∈ Finset.Ico m (2 * m),
        (Nat.choose (2 * m - 1) k : R) * a ^ (k - m) * (1 - a) ^ (2 * m - 1 - k)
    let q : R :=
      ∑ k ∈ Finset.range m,
        (Nat.choose (2 * m - 1) k : R) * a ^ k * (1 - a) ^ (m - 1 - k)
    have ha_p : Commute a p := by
      refine Commute.sum_right _ _ _ fun k _ ↦ ?_
      have h1 : Commute a (Nat.choose (2 * m - 1) k : R) := Nat.commute_cast a _
      have h2 : Commute a (a ^ (k - m)) := (Commute.refl a).pow_right _
      have h3 : Commute a ((1 - a) ^ (2 * m - 1 - k)) := hcomm_a_1a.pow_right _
      exact (h1.mul_right h2).mul_right h3
    have ha_q : Commute a q := by
      refine Commute.sum_right _ _ _ fun k _ ↦ ?_
      have h1 : Commute a (Nat.choose (2 * m - 1) k : R) := Nat.commute_cast a _
      have h2 : Commute a (a ^ k) := (Commute.refl a).pow_right k
      have h3 : Commute a ((1 - a) ^ (m - 1 - k)) := hcomm_a_1a.pow_right _
      exact (h1.mul_right h2).mul_right h3
    have hbezout : a ^ m * p + (1 - a) ^ m * q = 1 := by
      have hbin := hcomm_a_1a.add_pow (2 * m - 1)
      rw [add_sub_cancel, one_pow] at hbin
      have h2m : 2 * m - 1 + 1 = 2 * m := by omega
      rw [h2m, ← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ 2 * m), add_comm] at hbin
      conv_rhs => rw [hbin]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have hexp : m + (k - m) = k := by omega
        have hnat : Commute (a ^ m) (Nat.choose (2 * m - 1) k : R) :=
          Nat.commute_cast (a ^ m) _
        have hnat2 : Commute (Nat.choose (2 * m - 1) k : R)
            (a ^ k * (1 - a) ^ (2 * m - 1 - k)) :=
          (Nat.commute_cast (a ^ k * (1 - a) ^ (2 * m - 1 - k)) _).symm
        calc a ^ m * ((Nat.choose (2 * m - 1) k : R) * a ^ (k - m) * (1 - a) ^ (2 * m - 1 - k))
            = (a ^ m * (Nat.choose (2 * m - 1) k : R)) * a ^ (k - m) *
                (1 - a) ^ (2 * m - 1 - k) := by simp only [mul_assoc]
          _ = ((Nat.choose (2 * m - 1) k : R) * a ^ m) * a ^ (k - m) *
                (1 - a) ^ (2 * m - 1 - k) := by rw [hnat.eq]
          _ = (Nat.choose (2 * m - 1) k : R) * (a ^ m * a ^ (k - m)) *
                (1 - a) ^ (2 * m - 1 - k) := by simp only [mul_assoc]
          _ = (Nat.choose (2 * m - 1) k : R) * (a ^ k * (1 - a) ^ (2 * m - 1 - k)) := by
                rw [← pow_add, hexp, mul_assoc]
          _ = a ^ k * (1 - a) ^ (2 * m - 1 - k) * (Nat.choose (2 * m - 1) k : R) := hnat2.eq
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hexp : m + (m - 1 - k) = 2 * m - 1 - k := by omega
        have hnat : Commute ((1 - a) ^ m) (Nat.choose (2 * m - 1) k : R) :=
          Nat.commute_cast ((1 - a) ^ m) _
        have hcomm_1a_a : Commute ((1 - a) ^ m) (a ^ k) :=
          (hcomm_a_1a.symm.pow_left m).pow_right k
        have hnat2 : Commute (Nat.choose (2 * m - 1) k : R)
            (a ^ k * (1 - a) ^ (2 * m - 1 - k)) :=
          (Nat.commute_cast (a ^ k * (1 - a) ^ (2 * m - 1 - k)) _).symm
        calc (1 - a) ^ m * ((Nat.choose (2 * m - 1) k : R) * a ^ k * (1 - a) ^ (m - 1 - k))
            = ((1 - a) ^ m * (Nat.choose (2 * m - 1) k : R)) * a ^ k *
                (1 - a) ^ (m - 1 - k) := by simp only [mul_assoc]
          _ = ((Nat.choose (2 * m - 1) k : R) * (1 - a) ^ m) * a ^ k *
                (1 - a) ^ (m - 1 - k) := by rw [hnat.eq]
          _ = (Nat.choose (2 * m - 1) k : R) * ((1 - a) ^ m * a ^ k) *
                (1 - a) ^ (m - 1 - k) := by simp only [mul_assoc]
          _ = (Nat.choose (2 * m - 1) k : R) * (a ^ k * (1 - a) ^ m) *
                (1 - a) ^ (m - 1 - k) := by rw [hcomm_1a_a.eq]
          _ = (Nat.choose (2 * m - 1) k : R) * a ^ k *
                ((1 - a) ^ m * (1 - a) ^ (m - 1 - k)) := by simp only [mul_assoc]
          _ = (Nat.choose (2 * m - 1) k : R) * (a ^ k * (1 - a) ^ (2 * m - 1 - k)) := by
                rw [← pow_add, hexp, mul_assoc]
          _ = a ^ k * (1 - a) ^ (2 * m - 1 - k) * (Nat.choose (2 * m - 1) k : R) := hnat2.eq
    let e : R := a ^ m * p
    let w : R := a ^ (m - 1) * p - (1 - a) ^ (m - 1) * q
    have h1e : 1 - e = (1 - a) ^ m * q := by
      have hbezout' : (1 - a) ^ m * q + e = 1 := by rw [add_comm]; exact hbezout
      exact sub_eq_iff_eq_add.mpr hbezout'.symm
    have hcomm_p_1a : Commute p (1 - a) := (Commute.one_right p).sub_right ha_p.symm
    have hnil_eq : a ^ m * (1 - a) ^ m = 0 := by
      have hfac : a - a ^ 2 = a * (1 - a) := by noncomm_ring
      rw [hfac, hcomm_a_1a.mul_pow] at hm
      exact hm
    have he_idem : IsIdempotentElem e := by
      rw [isIdempotentElem_iff_mul_one_sub_self, h1e]
      calc (a ^ m * p) * ((1 - a) ^ m * q)
          = a ^ m * (p * (1 - a) ^ m) * q := by simp only [mul_assoc]
        _ = a ^ m * ((1 - a) ^ m * p) * q := by rw [(hcomm_p_1a.pow_right m).eq]
        _ = (a ^ m * (1 - a) ^ m) * p * q := by simp only [mul_assoc]
        _ = 0 := by rw [hnil_eq, zero_mul, zero_mul]
    have ha_e : Commute a e := ((Commute.refl a).pow_right m).mul_right ha_p
    have ha_w : Commute a w :=
      (((Commute.refl a).pow_right (m - 1)).mul_right ha_p).sub_right
        ((hcomm_a_1a.pow_right (m - 1)).mul_right ha_q)
    have hdiff : e - a = (a - a ^ 2) * w := by
      have hm1 : m = (m - 1) + 1 := by omega
      have h1a_comm : (1 - a) * a = a * (1 - a) := hcomm_a_1a.symm.eq
      have hsub_eq : a - a ^ 2 = a * (1 - a) := by noncomm_ring
      calc e - a = (1 - a) * e - a * (1 - e) := by noncomm_ring
        _ = (1 - a) * (a ^ m * p) - a * ((1 - a) ^ m * q) := by rw [h1e]
        _ = (1 - a) * (a ^ ((m - 1) + 1) * p) -
              a * ((1 - a) ^ ((m - 1) + 1) * q) := by rw [← hm1]
        _ = ((1 - a) * a) * (a ^ (m - 1) * p) -
              (a * (1 - a)) * ((1 - a) ^ (m - 1) * q) := by
              rw [pow_succ', pow_succ']; simp only [mul_assoc]
        _ = (a * (1 - a)) * (a ^ (m - 1) * p) -
              (a * (1 - a)) * ((1 - a) ^ (m - 1) * q) := by rw [h1a_comm]
        _ = (a - a ^ 2) * w := by rw [← mul_sub, ← hsub_eq]
    exact ⟨e, w, he_idem, ha_e, ha_w, hdiff⟩

/-- Diesl's polynomial idempotent characterization: $a \in R$ is strongly nil-clean if and only if
$a - a^2 \in \mathrm{Nil}(R)$. -/
theorem isStronglyNilCleanElem_iff_sub_sq_isNilpotent {a : R} :
    Ring.IsStronglyNilCleanElement a ↔ IsNilpotent (a - a ^ 2) := by
  rw [Ring.isStronglyNilCleanElement_iff]
  constructor
  · rintro ⟨e, q, he, ⟨k, hk⟩, hcomm, rfl⟩
    have hsub : e + q - (e + q) ^ 2 = q * (1 - 2 * e - q) := by
      calc e + q - (e + q) ^ 2
          = e + q - (e * e + e * q + q * e + q * q) := by noncomm_ring
        _ = e + q - (e + q * e + q * e + q * q) := by rw [he.eq, hcomm.eq]
        _ = q * (1 - 2 * e - q) := by noncomm_ring
    rw [hsub]
    have hcomm' : Commute q (1 - 2 * e - q) := by
      rw [Commute, SemiconjBy]
      calc q * (1 - 2 * e - q) = q - 2 * (q * e) - q * q := by noncomm_ring
        _ = q - 2 * (e * q) - q * q := by rw [hcomm.eq]
        _ = (1 - 2 * e - q) * q := by noncomm_ring
    exact ⟨k, by rw [hcomm'.mul_pow, hk, zero_mul]⟩
  · rintro ⟨m, hm⟩
    obtain ⟨e, w, he, ha_e, ha_w, hdiff⟩ := exists_idempotent_lift_pow hm
    have hcomm_sub : Commute (a - a ^ 2) w :=
      ha_w.sub_left (ha_w.pow_left 2)
    have hae_nil : IsNilpotent (a - e) := by
      refine ⟨m, ?_⟩
      have hae : a - e = -((a - a ^ 2) * w) := by rw [← hdiff]; noncomm_ring
      rw [hae, neg_pow, hcomm_sub.mul_pow, hm, zero_mul, mul_zero]
    exact ⟨e, a - e, he, hae_nil, ha_e.symm.sub_right (Commute.refl e), (add_sub_cancel e a).symm⟩

/-! ### Nil two-sided ideals: lifting idempotents and units -/

/-- If $I$ is a nil two-sided ideal of $R$ and $a - a^2 \in I$, then there exists an idempotent
$e \in R$ with $e - a \in I$. -/
theorem exists_isIdempotentElem_sub_mem_of_nil_ideal (I : TwoSidedIdeal R)
    (hI : ∀ x ∈ I, IsNilpotent x) {a : R} (ha : a - a ^ 2 ∈ I) :
    ∃ e : R, IsIdempotentElem e ∧ e - a ∈ I := by
  obtain ⟨m, hm⟩ := hI (a - a ^ 2) ha
  obtain ⟨e, w, he, _, _, hdiff⟩ := exists_idempotent_lift_pow hm
  refine ⟨e, he, ?_⟩
  rw [hdiff]
  exact TwoSidedIdeal.mul_mem_right I (a - a ^ 2) w ha

/-- Units lift modulo a nil two-sided ideal: if $I$ is nil and $\bar{a}$ is a unit in $R / I$,
then $a$ is a unit in $R$. -/
theorem isUnit_of_isUnit_mk_of_nil_ideal (I : TwoSidedIdeal R) (hI : ∀ x ∈ I, IsNilpotent x)
    {a : R} (hu : IsUnit (Ideal.Quotient.mk I.asIdeal a)) : IsUnit a := by
  obtain ⟨u, hu_eq⟩ := hu
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := I.asIdeal) (u.inv : R ⧸ I.asIdeal)
  have h1 : 1 - a * b ∈ I := by
    have hq : Ideal.Quotient.mk I.asIdeal (1 - a * b) = 0 := by
      rw [map_sub, map_one, map_mul, ← hu_eq, hb, u.val_inv, sub_self]
    exact TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  have h2 : 1 - b * a ∈ I := by
    have hq : Ideal.Quotient.mk I.asIdeal (1 - b * a) = 0 := by
      rw [map_sub, map_one, map_mul, ← hu_eq, hb, u.inv_val, sub_self]
    exact TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  obtain ⟨v1, hv1⟩ := isUnit_one_sub_of_isNilpotent (hI _ h1)
  obtain ⟨v2, hv2⟩ := isUnit_one_sub_of_isNilpotent (hI _ h2)
  have hab : a * b = ↑v1 := by rw [hv1, sub_sub_cancel]
  have hba : b * a = ↑v2 := by rw [hv2, sub_sub_cancel]
  refine ⟨⟨a, b * ↑v1⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← mul_assoc, hab, Units.mul_inv]
  · have hcomm : b * (a * b) = (b * a) * b := (mul_assoc b a b).symm
    rw [hab, hba] at hcomm
    have hcomm' : ↑v2⁻¹ * b = b * ↑v1⁻¹ := by
      calc ↑v2⁻¹ * b = ↑v2⁻¹ * (b * ↑v1) * ↑v1⁻¹ := by
              rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
        _ = ↑v2⁻¹ * (↑v2 * b) * ↑v1⁻¹ := by rw [hcomm]
        _ = b * ↑v1⁻¹ := by rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [← hcomm', mul_assoc, hba, Units.inv_mul]

/-- If $I$ is a nil two-sided ideal of $R$, then $a \in R$ is nilpotent if and only if
$\bar{a} \in R / I$ is nilpotent. -/
theorem isNilpotent_iff_isNilpotent_mk_of_nil_ideal (I : TwoSidedIdeal R)
    (hI : ∀ x ∈ I, IsNilpotent x) (a : R) :
    IsNilpotent a ↔ IsNilpotent (Ideal.Quotient.mk I.asIdeal a) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← map_pow, hk, map_zero]⟩
  · rintro ⟨k, hk⟩
    have hmem : a ^ k ∈ I :=
      TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hk)
    obtain ⟨m, hm⟩ := hI (a ^ k) hmem
    exact ⟨k * m, by rw [pow_mul, hm]⟩

/-- If $I$ is a nil two-sided ideal of $R$, then $R$ is strongly nil-clean if and only if
$R / I$ is strongly nil-clean. -/
theorem isStronglyNilCleanRing_iff_quotient_of_nil_ideal (I : TwoSidedIdeal R)
    (hI : ∀ x ∈ I, IsNilpotent x) :
    Ring.IsStronglyNilCleanRing R ↔ Ring.IsStronglyNilCleanRing (R ⧸ I.asIdeal) := by
  simp only [Ring.isStronglyNilCleanRing_iff, isStronglyNilCleanElem_iff_sub_sq_isNilpotent]
  constructor
  · intro hR x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, ← map_sub]
    exact (isNilpotent_iff_isNilpotent_mk_of_nil_ideal I hI (a - a ^ 2)).mp (hR a)
  · intro hQ a
    rw [isNilpotent_iff_isNilpotent_mk_of_nil_ideal I hI (a - a ^ 2), map_sub, map_pow]
    exact hQ (Ideal.Quotient.mk I.asIdeal a)

end CoreLemmas

end Papers.arxiv_2404_10651
