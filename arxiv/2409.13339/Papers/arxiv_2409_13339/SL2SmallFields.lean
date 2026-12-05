module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennett L. Dela Rosa, Juan Paolo C. Santos,
   "On commutators of unipotent matrices of index 2", arXiv:2409.13339,
   https://arxiv.org/abs/2409.13339, DOI: https://doi.org/10.1016/j.laa.2025.02.003. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2409_13339.Defs
public import Papers.arxiv_2409_13339.SL2Commutators

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Finite.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_13339.UnipotentPrelims
import TauCeti.LinearAlgebra.Matrix.Commute

/-!
# Special Linear Groups over Fields with at Most Three Elements

Formalizes Section 3.1 (`prop:|SL_n|`, `lem:normalF2`, `quatmat`, `lem:normalF3`, `thm:Z2Z3`) of
Dela Rosa and Santos (`arXiv:2409.13339`): the cardinality formula `card_sl_field` (with
specializations `card_sl_two_of_card_eq_two` and `card_sl_two_of_card_eq_three`), normal
subgroups containing `SL_2(F)'` over fields of order `2` and `3`, and sharp upper bounds on the
number of `U_2`-commutator factors for elements of `SL_2(F)'`. Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2409_13339

open Matrix
open scoped MatrixGroups

/-! ### 1. Cardinality of `SL_n(F)` (`prop:|SL_n|`) -/

section CardinalitySL

private lemma finite_of_enatCard_eq_nat {α : Type*} {q : ℕ} (h : ENat.card α = q) :
    Finite α :=
  ENat.card_lt_top.mp (by rw [h]; exact ENat.natCast_lt_top q)

private lemma natCard_eq_of_enatCard_eq_nat {α : Type*} {q : ℕ} (h : ENat.card α = q) :
    Nat.card α = q := by
  rw [← ENat.toNat_card, h, ENat.toNat_natCast]

private lemma exists_zmodRingEquiv {F : Type*} [Field F] {p : ℕ} (hp : Nat.Prime p)
    (hF : ENat.card F = p) : Nonempty (ZMod p ≃+* F) := by
  have : Finite F := finite_of_enatCard_eq_nat hF
  have : Fintype F := Fintype.ofFinite F
  exact ⟨ZMod.ringEquivOfPrime F hp
    (by rw [← Nat.card_eq_fintype_card]; exact natCard_eq_of_enatCard_eq_nat hF)⟩

private lemma natCast_eq_zero_of_enatCard {F : Type*} [Field F] {p : ℕ} (hp : Nat.Prime p)
    (hF : ENat.card F = p) : (p : F) = 0 := by
  obtain ⟨e⟩ := exists_zmodRingEquiv hp hF
  have h : (p : F) = e (p : ZMod p) := (map_natCast e p).symm
  rw [h, ZMod.natCast_self, map_zero]

private lemma one_mat2 {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 2) (Fin 2) R) = mat2 1 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma neg_mat2 {R : Type*} [Neg R] (a b c d : R) :
    -(mat2 a b c d) = mat2 (-a) (-b) (-c) (-d) := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Equation `prop:|SL_n|`**: cardinality of `SL_n(F)` over a finite field `F` of size `q`. -/
theorem card_sl_field {n q : ℕ} [NeZero n] {F : Type*} [Field F] (hF : ENat.card F = q) :
    Nat.card (SL(n, F)) = (∏ i : Fin n, (q ^ n - q ^ (i : ℕ))) / (q - 1) := by
  have : Finite F := finite_of_enatCard_eq_nat hF
  have : Fintype F := Fintype.ofFinite F
  have hq : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_eq_of_enatCard_eq_nat hF
  rw [Matrix.card_SL_field, hq]

/-- Specialization of `prop:|SL_n|`: `|SL_2(F)| = 6` when `|F| = 2`. -/
theorem card_sl_two_of_card_eq_two {F : Type*} [Field F] (hF : ENat.card F = 2) :
    Nat.card (SL(2, F)) = 6 := by rw [card_sl_field hF, Fin.prod_univ_two]; norm_num

/-- Specialization of `prop:|SL_n|`: `|SL_2(F)| = 24` when `|F| = 3`. -/
theorem card_sl_two_of_card_eq_three {F : Type*} [Field F] (hF : ENat.card F = 3) :
    Nat.card (SL(2, F)) = 24 := by rw [card_sl_field hF, Fin.prod_univ_two]; norm_num

end CardinalitySL

/-! ### 2. Normal subgroup of `SL_2(F)` when `|F| = 2` (`lem:normalF2`) -/

section FieldOrderTwo

private lemma two_eq_zero_of_card_eq_two {F : Type*} [Field F] (hF : ENat.card F = 2) :
    (2 : F) = 0 := by
  simpa using natCast_eq_zero_of_enatCard Nat.prime_two (by simpa using hF)

private lemma neg_one_eq_one_of_card_eq_two {F : Type*} [Field F] (hF : ENat.card F = 2) :
    (-1 : F) = 1 := by
  have h2 := two_eq_zero_of_card_eq_two hF; linear_combination -h2

/-- Order-3 generator `mat2 0 1 1 1` in `SL_2(F)` when `|F| = 2` (`lem:normalF2`). -/
def matF2 {F : Type*} [Field F] (hF : ENat.card F = 2) : SL(2, F) :=
  ⟨mat2 0 1 1 1, by
    rw [mat2_det]; have hneg := neg_one_eq_one_of_card_eq_two hF; linear_combination hneg⟩

theorem matF2_def {F : Type*} [Field F] (hF : ENat.card F = 2) :
    matF2 hF = ⟨mat2 0 1 1 1, by
      rw [mat2_det]; have hneg := neg_one_eq_one_of_card_eq_two hF
      linear_combination hneg⟩ := by rfl

@[simp] theorem coe_matF2 {F : Type*} [Field F] (hF : ENat.card F = 2) :
    ((matF2 hF : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = mat2 0 1 1 1 := by rfl

theorem coe_matF2_sq {F : Type*} [Field F] (hF : ENat.card F = 2) :
    (((matF2 hF) ^ 2 : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = mat2 1 1 1 0 := by
  have h2 := two_eq_zero_of_card_eq_two hF
  rw [sq, SpecialLinearGroup.coe_mul, coe_matF2, mat2_mul, mat2_eq_iff]
  exact ⟨by ring, by ring, by ring, by linear_combination h2⟩

theorem matF2_ne_one {F : Type*} [Field F] (hF : ENat.card F = 2) : matF2 hF ≠ 1 := fun h ↦ by
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  simp only [coe_matF2, mat2_zero_zero, SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at h00
  exact zero_ne_one h00

theorem matF2_sq_ne_one {F : Type*} [Field F] (hF : ENat.card F = 2) :
    (matF2 hF) ^ 2 ≠ 1 := fun h ↦ by
  have h01 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
  rw [coe_matF2_sq, mat2_zero_one, SpecialLinearGroup.coe_one,
    Matrix.one_apply_ne (by decide)] at h01; exact one_ne_zero h01

theorem matF2_cube {F : Type*} [Field F] (hF : ENat.card F = 2) : (matF2 hF) ^ 3 = 1 := by
  have h2 := two_eq_zero_of_card_eq_two hF; apply Subtype.ext
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matF2_sq, coe_matF2, mat2_mul,
    SpecialLinearGroup.coe_one, one_mat2, mat2_eq_iff]
  exact ⟨by ring, by linear_combination h2, by ring, by ring⟩

theorem orderOf_matF2 {F : Type*} [Field F] (hF : ENat.card F = 2) : orderOf (matF2 hF) = 3 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨matF2_cube hF, fun m hm hm0 ↦ ?_⟩
  interval_cases m
  · simpa using matF2_ne_one hF
  · exact matF2_sq_ne_one hF

theorem card_zpowers_matF2 {F : Type*} [Field F] (hF : ENat.card F = 2) :
    Nat.card (Subgroup.zpowers (matF2 hF)) = 3 := by rw [Nat.card_zpowers, orderOf_matF2 hF]

theorem index_zpowers_matF2 {F : Type*} [Field F] (hF : ENat.card F = 2) :
    (Subgroup.zpowers (matF2 hF)).index = 2 := by
  have hmul := Subgroup.card_mul_index (Subgroup.zpowers (matF2 hF))
  rw [card_zpowers_matF2 hF, card_sl_two_of_card_eq_two hF] at hmul; omega

/-- Normal subgroup property in `lem:normalF2`: `⟨matF2⟩ ⊴ SL_2(F)` when `|F| = 2`. -/
theorem normal_zpowers_matF2 {F : Type*} [Field F] (hF : ENat.card F = 2) :
    (Subgroup.zpowers (matF2 hF)).Normal :=
  Subgroup.normal_of_index_eq_two (index_zpowers_matF2 hF)

/-- **Lemma `lem:normalF2`**: when `|F| = 2`, `SL_2(F)' ≤ ⟨matF2⟩`. -/
theorem commutator_sl2_le_zpowers_matF2 {F : Type*} [Field F] (hF : ENat.card F = 2) :
    _root_.commutator (SL(2, F)) ≤ Subgroup.zpowers (matF2 hF) := by
  have : (Subgroup.zpowers (matF2 hF)).Normal := normal_zpowers_matF2 hF
  have hcard : Nat.card (SL(2, F) ⧸ Subgroup.zpowers (matF2 hF)) = 2 := by
    rw [← Subgroup.index_eq_card, index_zpowers_matF2 hF]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (SL(2, F) ⧸ Subgroup.zpowers (matF2 hF)) := isCyclic_of_prime_card hcard
  simpa [QuotientGroup.ker_mk'] using
    Group.Abelianization.commutator_le_ker (QuotientGroup.mk' (Subgroup.zpowers (matF2 hF)))

end FieldOrderTwo

/-! ### 3. Quaternion subgroup of `SL_2(F)` when `|F| = 3` (`quatmat`, `lem:normalF3`) -/

section FieldOrderThree

private lemma three_eq_zero_of_card_eq_three {F : Type*} [Field F] (hF : ENat.card F = 3) :
    (3 : F) = 0 := by
  simpa using natCast_eq_zero_of_enatCard Nat.prime_three (by simpa using hF)

private lemma two_ne_zero_of_card_eq_three {F : Type*} [Field F] (hF : ENat.card F = 3) :
    (2 : F) ≠ 0 := by
  obtain ⟨e⟩ := exists_zmodRingEquiv Nat.prime_three hF
  intro hz; apply (by decide : ((2 : ℕ) : ZMod 3) ≠ 0); apply e.injective
  rw [map_natCast, map_zero]; simpa using hz

private lemma neg_one_ne_one_of_card_eq_three {F : Type*} [Field F] (hF : ENat.card F = 3) :
    (-1 : F) ≠ 1 := fun h ↦ two_ne_zero_of_card_eq_three hF (by linear_combination -h)

/-- Quaternion generator `i = mat2 1 1 1 2` in `SL_2(F)` when `|F| = 3` (`quatmat`). -/
def quatI {F : Type*} [Field F] (_hF : ENat.card F = 3) : SL(2, F) :=
  ⟨mat2 1 1 1 2, by rw [mat2_det]; ring⟩

/-- Quaternion generator `j = mat2 0 1 2 0` in `SL_2(F)` when `|F| = 3` (`quatmat`). -/
def quatJ {F : Type*} [Field F] (hF : ENat.card F = 3) : SL(2, F) :=
  ⟨mat2 0 1 2 0, by
    rw [mat2_det]; have h3 := three_eq_zero_of_card_eq_three hF; linear_combination -h3⟩

/-- Quaternion generator `k = mat2 2 1 1 1` in `SL_2(F)` when `|F| = 3` (`quatmat`). -/
def quatK {F : Type*} [Field F] (_hF : ENat.card F = 3) : SL(2, F) :=
  ⟨mat2 2 1 1 1, by rw [mat2_det]; ring⟩

theorem quatI_def {F : Type*} [Field F] (hF : ENat.card F = 3) :
    quatI hF = ⟨mat2 1 1 1 2, by rw [mat2_det]; ring⟩ := by rfl

theorem quatJ_def {F : Type*} [Field F] (hF : ENat.card F = 3) :
    quatJ hF = ⟨mat2 0 1 2 0, by
      rw [mat2_det]; have h3 := three_eq_zero_of_card_eq_three hF
      linear_combination -h3⟩ := by rfl

theorem quatK_def {F : Type*} [Field F] (hF : ENat.card F = 3) :
    quatK hF = ⟨mat2 2 1 1 1, by rw [mat2_det]; ring⟩ := by rfl

@[simp] theorem coe_quatI {F : Type*} [Field F] (hF : ENat.card F = 3) :
    ((quatI hF : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = mat2 1 1 1 2 := by rfl

@[simp] theorem coe_quatJ {F : Type*} [Field F] (hF : ENat.card F = 3) :
    ((quatJ hF : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = mat2 0 1 2 0 := by rfl

@[simp] theorem coe_quatK {F : Type*} [Field F] (hF : ENat.card F = 3) :
    ((quatK hF : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = mat2 2 1 1 1 := by rfl

theorem quatI_sq {F : Type*} [Field F] (hF : ENat.card F = 3) : (quatI hF) ^ 2 = -1 := by
  have h3 := three_eq_zero_of_card_eq_three hF; apply Subtype.ext
  rw [sq, SpecialLinearGroup.coe_mul, coe_quatI, mat2_mul, SpecialLinearGroup.coe_neg,
    SpecialLinearGroup.coe_one, one_mat2, neg_mat2, mat2_eq_iff]
  exact ⟨by linear_combination h3, by linear_combination h3,
    by linear_combination h3, by linear_combination 2 * h3⟩

theorem quatJ_sq {F : Type*} [Field F] (hF : ENat.card F = 3) : (quatJ hF) ^ 2 = -1 := by
  have h3 := three_eq_zero_of_card_eq_three hF; apply Subtype.ext
  rw [sq, SpecialLinearGroup.coe_mul, coe_quatJ, mat2_mul, SpecialLinearGroup.coe_neg,
    SpecialLinearGroup.coe_one, one_mat2, neg_mat2, mat2_eq_iff]
  exact ⟨by linear_combination h3, by ring, by ring, by linear_combination h3⟩

theorem quatK_sq {F : Type*} [Field F] (hF : ENat.card F = 3) : (quatK hF) ^ 2 = -1 := by
  have h3 := three_eq_zero_of_card_eq_three hF; apply Subtype.ext
  rw [sq, SpecialLinearGroup.coe_mul, coe_quatK, mat2_mul, SpecialLinearGroup.coe_neg,
    SpecialLinearGroup.coe_one, one_mat2, neg_mat2, mat2_eq_iff]
  exact ⟨by linear_combination 2 * h3, by linear_combination h3,
    by linear_combination h3, by linear_combination h3⟩

theorem quatI_mul_quatJ {F : Type*} [Field F] (hF : ENat.card F = 3) :
    quatI hF * quatJ hF = quatK hF := by
  have h3 := three_eq_zero_of_card_eq_three hF; apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, coe_quatI, coe_quatJ, coe_quatK, mat2_mul, mat2_eq_iff]
  exact ⟨by ring, by ring, by linear_combination h3, by ring⟩

theorem quatJ_mul_quatI {F : Type*} [Field F] (hF : ENat.card F = 3) :
    quatJ hF * quatI hF = -(quatK hF) := by
  have h3 := three_eq_zero_of_card_eq_three hF; apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg, coe_quatJ, coe_quatI, coe_quatK,
    mat2_mul, neg_mat2, mat2_eq_iff]
  exact ⟨by linear_combination h3, by linear_combination h3,
    by linear_combination h3, by linear_combination h3⟩

theorem quatJ_mul_quatK {F : Type*} [Field F] (hF : ENat.card F = 3) :
    quatJ hF * quatK hF = quatI hF := by
  have h3 := three_eq_zero_of_card_eq_three hF; apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, coe_quatJ, coe_quatK, coe_quatI, mat2_mul, mat2_eq_iff]
  exact ⟨by ring, by ring, by linear_combination h3, by ring⟩

theorem quatK_mul_quatJ {F : Type*} [Field F] (hF : ENat.card F = 3) :
    quatK hF * quatJ hF = -(quatI hF) := by
  have h3 := three_eq_zero_of_card_eq_three hF; apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg, coe_quatK, coe_quatJ, coe_quatI,
    mat2_mul, neg_mat2, mat2_eq_iff]
  exact ⟨by linear_combination h3, by linear_combination h3,
    by linear_combination h3, by linear_combination h3⟩

theorem quatK_mul_quatI {F : Type*} [Field F] (hF : ENat.card F = 3) :
    quatK hF * quatI hF = quatJ hF := by
  have h3 := three_eq_zero_of_card_eq_three hF; apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, coe_quatK, coe_quatI, coe_quatJ, mat2_mul, mat2_eq_iff]
  exact ⟨by linear_combination h3, by linear_combination h3, by ring, by linear_combination h3⟩

theorem quatI_mul_quatK {F : Type*} [Field F] (hF : ENat.card F = 3) :
    quatI hF * quatK hF = -(quatJ hF) := by
  have h3 := three_eq_zero_of_card_eq_three hF; apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg, coe_quatI, coe_quatK, coe_quatJ,
    mat2_mul, neg_mat2, mat2_eq_iff]
  exact ⟨by linear_combination h3, by linear_combination h3,
    by linear_combination 2 * h3, by linear_combination h3⟩

theorem quatI_inv {F : Type*} [Field F] (hF : ENat.card F = 3) : (quatI hF)⁻¹ = -(quatI hF) :=
  inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, quatI_sq hF, neg_neg])

theorem quatJ_inv {F : Type*} [Field F] (hF : ENat.card F = 3) : (quatJ hF)⁻¹ = -(quatJ hF) :=
  inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, quatJ_sq hF, neg_neg])

theorem quatK_inv {F : Type*} [Field F] (hF : ENat.card F = 3) : (quatK hF)⁻¹ = -(quatK hF) :=
  inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, quatK_sq hF, neg_neg])

/-- Quaternion subgroup `Q = ⟨i, j, k⟩ ≤ SL_2(F)` when `|F| = 3` (`lem:normalF3`). -/
def quatSubgroup {F : Type*} [Field F] (hF : ENat.card F = 3) : Subgroup (SL(2, F)) :=
  Subgroup.closure {quatI hF, quatJ hF, quatK hF}

theorem quatSubgroup_def {F : Type*} [Field F] (hF : ENat.card F = 3) :
    quatSubgroup hF = Subgroup.closure {quatI hF, quatJ hF, quatK hF} := by rfl

private def quatSet {F : Type*} [Field F] (hF : ENat.card F = 3) : Set (SL(2, F)) :=
  {1, -1, quatI hF, -(quatI hF), quatJ hF, -(quatJ hF), quatK hF, -(quatK hF)}

private def quatSubgroupAux {F : Type*} [Field F] (hF : ENat.card F = 3) :
    Subgroup (SL(2, F)) where
  carrier := quatSet hF
  one_mem' := by simp [quatSet]
  mul_mem' {a b} ha hb := by
    simp only [quatSet, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [← pow_two, one_pow, neg_sq, mul_one, one_mul, neg_mul, mul_neg,
        neg_neg, quatI_sq, quatJ_sq, quatK_sq, quatI_mul_quatJ, quatJ_mul_quatI,
        quatJ_mul_quatK, quatK_mul_quatJ, quatK_mul_quatI, quatI_mul_quatK] <;>
      tauto
  inv_mem' {a} ha := by
    simp only [quatSet, Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [inv_one, inv_neg, quatI_inv, quatJ_inv, quatK_inv, neg_neg] <;> tauto

private lemma quatSubgroup_eq_aux {F : Type*} [Field F] (hF : ENat.card F = 3) :
    quatSubgroup hF = quatSubgroupAux hF := by
  apply le_antisymm
  · rw [quatSubgroup_def, Subgroup.closure_le]
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    change x ∈ quatSet hF; rcases hx with rfl | rfl | rfl <;> simp [quatSet]
  · intro x hx; change x ∈ quatSet hF at hx
    have hi : quatI hF ∈ quatSubgroup hF := Subgroup.subset_closure (by simp)
    have hj : quatJ hF ∈ quatSubgroup hF := Subgroup.subset_closure (by simp)
    have hk : quatK hF ∈ quatSubgroup hF := Subgroup.subset_closure (by simp)
    have hneg1 : (-1 : SL(2, F)) ∈ quatSubgroup hF := by
      rw [← quatI_sq hF, sq]; exact Subgroup.mul_mem _ hi hi
    have hneg : ∀ y, y ∈ quatSubgroup hF → -y ∈ quatSubgroup hF := fun y hy ↦ by
      rw [← neg_one_mul]; exact Subgroup.mul_mem _ hneg1 hy
    simp only [quatSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Subgroup.one_mem _ | exact hneg1 | exact hi | exact hj | exact hk |
        exact hneg _ hi | exact hneg _ hj | exact hneg _ hk

theorem mem_quatSubgroup_iff {F : Type*} [Field F] (hF : ENat.card F = 3) (g : SL(2, F)) :
    g ∈ quatSubgroup hF ↔
      g = 1 ∨ g = -1 ∨ g = quatI hF ∨ g = -(quatI hF) ∨
        g = quatJ hF ∨ g = -(quatJ hF) ∨ g = quatK hF ∨ g = -(quatK hF) := by
  rw [quatSubgroup_eq_aux hF]; rfl

private def quatList {F : Type*} [Field F] (hF : ENat.card F = 3) : List (SL(2, F)) :=
  [1, -1, quatI hF, -(quatI hF), quatJ hF, -(quatJ hF), quatK hF, -(quatK hF)]

private lemma quatList_nodup {F : Type*} [Field F] (hF : ENat.card F = 3) :
    (quatList hF).Nodup := by
  obtain ⟨e⟩ := exists_zmodRingEquiv Nat.prime_three hF
  let topRow : SL(2, F) → ZMod 3 × ZMod 3 := fun g ↦ (e.symm (g 0 0), e.symm (g 0 1))
  have hmap : (quatList hF).map topRow =
      [(1, 0), (-1, 0), (1, 1), (-1, -1), (0, 1), (0, -1), (2, 1), (-2, -1)] := by
    simp only [quatList, List.map_cons, List.map_nil, topRow, SpecialLinearGroup.coe_one,
      SpecialLinearGroup.coe_neg, coe_quatI, coe_quatJ, coe_quatK, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.neg_apply, mat2_zero_zero,
      mat2_zero_one, map_zero, map_one, map_neg, map_ofNat, neg_zero]
  exact (by rw [hmap]; decide : ((quatList hF).map topRow).Nodup).of_map topRow

theorem card_quatSubgroup {F : Type*} [Field F] (hF : ENat.card F = 3) :
    Nat.card (quatSubgroup hF) = 8 := by
  classical
  let fs : Finset (SL(2, F)) := (quatList hF).toFinset
  have hfs_card : fs.card = 8 := by rw [List.toFinset_card_of_nodup (quatList_nodup hF)]; rfl
  have heq : ↥(quatSubgroup hF) ≃ fs := Equiv.subtypeEquivRight fun g ↦ by
    simp [fs, mem_quatSubgroup_iff hF, quatList]
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, hfs_card]

theorem index_quatSubgroup {F : Type*} [Field F] (hF : ENat.card F = 3) :
    (quatSubgroup hF).index = 3 := by
  have hmul := Subgroup.card_mul_index (quatSubgroup hF)
  rw [card_quatSubgroup hF, card_sl_two_of_card_eq_three hF] at hmul; omega

private lemma finset_card_eq_natCard_of_mem_iff {G : Type*} [Group G]
    (s : Finset G) (H : Subgroup G) (hs : ∀ x, x ∈ s ↔ x ∈ H) : s.card = Nat.card H := by
  have heq : s ≃ ↥H := Equiv.subtypeEquivRight hs
  rw [← Fintype.card_coe s, ← Nat.card_eq_fintype_card, Nat.card_congr heq]

private lemma sl2_three_zpowers_order {F : Type*} [Field F] (hF : ENat.card F = 3)
    {X : SL(2, F)} (hX3 : X ^ 3 = 1) (hX1 : X ≠ 1) :
    orderOf X = 3 ∧ Nat.card (Subgroup.zpowers X) = 3 ∧ (Subgroup.zpowers X).index = 8 := by
  have hord : orderOf X = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_iff_pow_eq_one.mpr hX3) with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hX1
    · exact h3
  have hcard : Nat.card (Subgroup.zpowers X) = 3 := by rw [Nat.card_zpowers, hord]
  have hidx : (Subgroup.zpowers X).index = 8 := by
    have hm := Subgroup.card_mul_index (Subgroup.zpowers X)
    rw [hcard, card_sl_two_of_card_eq_three hF] at hm; omega
  exact ⟨hord, hcard, hidx⟩

private lemma sylow_inf_card_lt {G : Type*} [Group G] [Finite G] {p m : ℕ}
    (hcard : ∀ P : Sylow p G, Nat.card P = m) {A B : Sylow p G} (hne : A ≠ B) :
    Nat.card ↥((A : Subgroup G) ⊓ B) < m ∧ Nat.card ↥((A : Subgroup G) ⊓ B) ∣ m := by
  have hlt : (A : Subgroup G) ⊓ B < A := lt_of_le_of_ne inf_le_left fun heq ↦ hne <|
    Sylow.ext (Subgroup.eq_of_le_of_card_ge (heq ▸ inf_le_right) (by rw [hcard A, hcard B]))
  refine ⟨by simpa only [hcard A] using Subgroup.card_lt_of_lt hlt, ?_⟩
  have hsub := Subgroup.card_subgroup_dvd_card
    (((A : Subgroup G) ⊓ B).subgroupOf (A : Subgroup G))
  have heq := Nat.card_congr
    (Subgroup.subgroupOfEquivOfLe (inf_le_left : (A : Subgroup G) ⊓ B ≤ A)).toEquiv
  rwa [heq, hcard A] at hsub

private lemma sylow_biUnion_sdiff_card {G : Type*} [Group G] [DecidableEq G]
    {p : ℕ} (K : Subgroup G) [Fintype (Sylow p G)] (Pset : Sylow p G → Finset G) (Ks : Finset G)
    (hPset : ∀ P x, x ∈ Pset P ↔ x ∈ (P : Subgroup G)) (hKs : ∀ x, x ∈ Ks ↔ x ∈ K)
    (hK_le : ∀ P : Sylow p G, K ≤ P) (hinf : ∀ A B : Sylow p G, A ≠ B → (A : Subgroup G) ⊓ B ≤ K)
    {nP cP cK : ℕ} (hn : Fintype.card (Sylow p G) = nP)
    (hcP : ∀ P : Sylow p G, Nat.card P = cP) (hcK : Nat.card K = cK) :
    (Finset.univ.biUnion fun P ↦ Pset P \ Ks).card = nP * (cP - cK) := by
  rw [Finset.card_biUnion fun A _ B _ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hxA hxB
    rw [Finset.mem_sdiff, hPset, hKs] at hxA hxB
    exact hxA.2 (hinf A B hne ⟨hxA.1, hxB.1⟩)]
  have hs : ∀ P : Sylow p G, (Pset P \ Ks).card = cP - cK := fun P ↦ by
    have hsub : Ks ⊆ Pset P := fun x hx ↦ (hPset P x).mpr (hK_le P ((hKs x).mp hx))
    rw [Finset.card_sdiff_of_subset hsub, finset_card_eq_natCard_of_mem_iff _ _ (hPset P),
      finset_card_eq_natCard_of_mem_iff _ _ hKs, hcP P, hcK]
  simp_rw [hs]; rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hn]

private def upperJordanBlockTwoOneSL2 (F : Type*) [Field F] : SL(2, F) :=
  ⟨upperJordanBlock 2 1, by
    rw [← jordanFormBlock_eq_upperJordanBlock, Matrix.det_jordanFormBlock]; ring⟩

private lemma coe_upperJordanBlockTwoOneSL2 (F : Type*) [Field F] :
    (upperJordanBlockTwoOneSL2 F : Matrix (Fin 2) (Fin 2) F) = mat2 1 1 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [upperJordanBlockTwoOneSL2, upperJordanBlock_apply]

private lemma upperJordanBlockTwoOneSL2_cube {F : Type*} [Field F] (hF : ENat.card F = 3) :
    (upperJordanBlockTwoOneSL2 F) ^ 3 = 1 := by
  have h3 := three_eq_zero_of_card_eq_three hF; apply Subtype.ext
  rw [SpecialLinearGroup.coe_pow, pow_succ, sq, SpecialLinearGroup.coe_one, one_mat2,
    coe_upperJordanBlockTwoOneSL2, mat2_mul, mat2_mul, mat2_eq_iff]
  exact ⟨by ring, by linear_combination h3, by ring, by ring⟩

/-- Normality in `lem:normalF3`: `quatSubgroup ⊴ SL_2(F)` when `|F| = 3`, proved by the paper's
Sylow 2 / Sylow 3 counting argument. -/
theorem normal_quatSubgroup {F : Type*} [Field F] (hF : ENat.card F = 3) :
    (quatSubgroup hF).Normal := by
  classical
  have : Finite F := finite_of_enatCard_eq_nat hF
  have : Fintype (SL(2, F)) := Fintype.ofFinite (SL(2, F))
  have hGcard : Nat.card (SL(2, F)) = 24 := card_sl_two_of_card_eq_three hF
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hQcard : Nat.card (quatSubgroup hF) = 8 := card_quatSubgroup hF
  have hQp : IsPGroup 2 (quatSubgroup hF) :=
    IsPGroup.of_card (n := 3) (by rw [hQcard]; norm_num)
  have hQndvd : ¬ 2 ∣ (quatSubgroup hF).index := by rw [index_quatSubgroup hF]; norm_num
  let P₀ : Sylow 2 (SL(2, F)) := hQp.toSylow hQndvd
  have hP₀ : (P₀ : Subgroup (SL(2, F))) = quatSubgroup hF := IsPGroup.toSylow_coe hQp hQndvd
  suffices Subsingleton (Sylow 2 (SL(2, F))) by rw [← hP₀]; exact P₀.normal_of_subsingleton
  by_contra hnot
  have hS2_nontriv : Nontrivial (Sylow 2 (SL(2, F))) := not_subsingleton_iff_nontrivial.mp hnot
  have : Finite (Sylow 2 (SL(2, F))) := P₀.finite_of_finiteIndex
  have : Fintype (Sylow 2 (SL(2, F))) := Fintype.ofFinite _
  have hS2_card : Nat.card (Sylow 2 (SL(2, F))) = 3 := by
    have hgt : 1 < Nat.card (Sylow 2 (SL(2, F))) :=
      Finite.one_lt_card_iff_nontrivial.mpr hS2_nontriv
    have hdvd : Nat.card (Sylow 2 (SL(2, F))) ∣ 3 := by
      simpa [hP₀, index_quatSubgroup hF] using P₀.card_dvd_index
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3 <;> omega
  have hPcard : ∀ P : Sylow 2 (SL(2, F)), Nat.card P = 8 := fun P ↦ by
    rw [← Nat.card_congr (P₀.equiv P).toEquiv, hP₀, hQcard]
  have hPnorm : ∀ P : Sylow 2 (SL(2, F)), Subgroup.normalizer (P : Set (SL(2, F))) = P :=
    fun P ↦ by
      have hidx : (Subgroup.normalizer (P : Set (SL(2, F)))).index = 3 := by
        rw [← P.card_eq_index_normalizer, hS2_card]
      have hmul := Subgroup.card_mul_index (Subgroup.normalizer (P : Set (SL(2, F))))
      rw [hidx, hGcard] at hmul
      have hle : (P : Subgroup (SL(2, F))) ≤ Subgroup.normalizer (P : Set (SL(2, F))) :=
        Subgroup.le_normalizer
      exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hPcard P]; omega)).symm
  let φ := MulAction.toPermHom (SL(2, F)) (Sylow 2 (SL(2, F)))
  let K : Subgroup (SL(2, F)) := φ.ker
  have hK_le : ∀ P : Sylow 2 (SL(2, F)), K ≤ (P : Subgroup (SL(2, F))) := fun P g hg ↦ by
    rw [← hPnorm P]
    exact Sylow.smul_eq_iff_mem_normalizer.mp
      (Equiv.Perm.ext_iff.mp (MonoidHom.mem_ker.mp hg) P)
  have hK_ge : 4 ≤ Nat.card K := by
    have hmulK := Subgroup.card_mul_index K; rw [Subgroup.index_ker φ, hGcard] at hmulK
    have hdvd : Nat.card φ.range ∣ 6 := by
      have hs := Subgroup.card_subgroup_dvd_card φ.range
      rw [Nat.card_perm, hS2_card] at hs; exact hs
    have hle6 := Nat.le_of_dvd (by norm_num) hdvd
    have hpos : 0 < Nat.card φ.range := Nat.card_pos; nlinarith
  have hinf_le : ∀ P₁ P₂ : Sylow 2 (SL(2, F)), P₁ ≠ P₂ →
      Nat.card ↥((P₁ : Subgroup (SL(2, F))) ⊓ P₂) ≤ 4 := fun P₁ P₂ hne ↦ by
    obtain ⟨hlt, hdvd⟩ := sylow_inf_card_lt hPcard hne
    have hle8 : Nat.card ↥((P₁ : Subgroup (SL(2, F))) ⊓ P₂) ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases n : Nat.card ↥((P₁ : Subgroup (SL(2, F))) ⊓ P₂) <;> simp_all
  obtain ⟨P₁, P₂, hPne⟩ := hS2_nontriv.exists_pair_ne
  have hKcard : Nat.card K = 4 := by
    refine le_antisymm ?_ hK_ge
    have hsub := Subgroup.card_subgroup_dvd_card (K.subgroupOf ((P₁ : Subgroup (SL(2, F))) ⊓ P₂))
    have heq := Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (le_inf (hK_le P₁) (hK_le P₂))).toEquiv
    rw [heq] at hsub; exact (Nat.le_of_dvd Nat.card_pos hsub).trans (hinf_le P₁ P₂ hPne)
  have hK_eq_inf : ∀ A B : Sylow 2 (SL(2, F)), A ≠ B →
      K = (A : Subgroup (SL(2, F))) ⊓ B := fun A B hne ↦
    Subgroup.eq_of_le_of_card_ge (le_inf (hK_le A) (hK_le B))
      (by rw [hKcard]; exact hinf_le A B hne)
  let Ks : Finset (SL(2, F)) := (K : Set (SL(2, F))).toFinset
  let Pset : Sylow 2 (SL(2, F)) → Finset (SL(2, F)) :=
    fun P ↦ ((P : Subgroup (SL(2, F))) : Set (SL(2, F))).toFinset
  let U₂ : Finset (SL(2, F)) := Finset.univ.biUnion fun P ↦ Pset P \ Ks
  have hU₂_card : U₂.card = 12 := sylow_biUnion_sdiff_card K Pset Ks
    (fun P _ ↦ Set.mem_toFinset) (fun _ ↦ Set.mem_toFinset) hK_le
    (fun A B hne ↦ (hK_eq_inf A B hne).symm.le) (by rw [← Nat.card_eq_fintype_card, hS2_card])
    hPcard hKcard
  let S₂ : Finset (SL(2, F)) := Ks ∪ U₂
  have hS₂_card : S₂.card = 16 := by
    have hdisj : Disjoint Ks U₂ := by
      rw [Finset.disjoint_left]; intro x hxK hxU
      simp only [U₂, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_sdiff, true_and] at hxU
      exact hxU.choose_spec.2 hxK
    rw [Finset.card_union_of_disjoint hdisj,
      finset_card_eq_natCard_of_mem_iff Ks K (fun x ↦ by simp [Ks]), hKcard, hU₂_card]
  have hS₂_pow : ∀ x ∈ S₂, x ^ 8 = 1 := fun x hx ↦ by
    obtain ⟨P, hxP⟩ : ∃ P : Sylow 2 (SL(2, F)), x ∈ P := by
      rcases Finset.mem_union.mp hx with hxK | hxU
      · exact ⟨P₀, hK_le P₀ (by simpa [Ks] using hxK)⟩
      · simp only [U₂, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_sdiff,
          true_and, Pset] at hxU
        exact ⟨hxU.choose, Set.mem_toFinset.mp hxU.choose_spec.1⟩
    have hpow := pow_card_eq_one' (G := P) (x := ⟨x, hxP⟩)
    rw [hPcard P] at hpow; exact congrArg Subtype.val hpow
  let J₁ : SL(2, F) := upperJordanBlockTwoOneSL2 F
  let J₂ : SL(2, F) := ⟨mat2 1 0 1 1, by rw [mat2_det]; ring⟩
  have h3 := three_eq_zero_of_card_eq_three hF
  have hJ2_cube : J₂ ^ 3 = 1 := by
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_pow, pow_succ, sq, SpecialLinearGroup.coe_one, one_mat2]
    change mat2 (1 : F) 0 1 1 * mat2 1 0 1 1 * mat2 1 0 1 1 = mat2 1 0 0 1
    rw [mat2_mul, mat2_mul, mat2_eq_iff]
    exact ⟨by ring, by ring, by linear_combination h3, by ring⟩
  have hJ1_ne : J₁ ≠ 1 := fun h ↦ by
    have h01 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    rw [coe_upperJordanBlockTwoOneSL2, mat2_zero_one, SpecialLinearGroup.coe_one,
      Matrix.one_apply_ne (by decide)] at h01
    exact one_ne_zero h01
  have hJ2_ne : J₂ ≠ 1 := fun h ↦ by
    have h10 := congrFun (congrFun (congrArg Subtype.val h) 1) 0; simp [J₂] at h10
  obtain ⟨hJ1_ord, hZ1_card, hZ1_idx⟩ :=
    sl2_three_zpowers_order hF (upperJordanBlockTwoOneSL2_cube hF) hJ1_ne
  obtain ⟨_, hZ2_card, hZ2_idx⟩ := sl2_three_zpowers_order hF hJ2_cube hJ2_ne
  let R₁ : Sylow 3 (SL(2, F)) :=
    (IsPGroup.of_card (n := 1) (by rw [hZ1_card]; norm_num)).toSylow (by rw [hZ1_idx]; norm_num)
  let R₂ : Sylow 3 (SL(2, F)) :=
    (IsPGroup.of_card (n := 1) (by rw [hZ2_card]; norm_num)).toSylow (by rw [hZ2_idx]; norm_num)
  have hJ2_notMem : J₂ ∉ Subgroup.zpowers J₁ := fun hmem ↦ by
    rw [mem_zpowers_iff_mem_range_orderOf, hJ1_ord] at hmem
    simp only [Finset.mem_image, Finset.mem_range] at hmem
    obtain ⟨m, hm, hm_eq⟩ := hmem
    have h10 := congrFun (congrFun (congrArg Subtype.val hm_eq) 1) 0
    interval_cases m
    · rw [pow_zero, SpecialLinearGroup.coe_one] at h10; simp [J₂] at h10
    · rw [pow_one, coe_upperJordanBlockTwoOneSL2, mat2_one_zero] at h10; simp [J₂] at h10
    · rw [SpecialLinearGroup.coe_pow, sq, coe_upperJordanBlockTwoOneSL2, mat2_mul] at h10
      simp [J₂] at h10
  have hRne : R₁ ≠ R₂ := fun h ↦ hJ2_notMem (by
    change J₂ ∈ (R₁ : Subgroup (SL(2, F))); rw [h]; exact Subgroup.mem_zpowers J₂)
  have : Finite (Sylow 3 (SL(2, F))) := R₁.finite_of_finiteIndex
  have : Fintype (Sylow 3 (SL(2, F))) := Fintype.ofFinite _
  have hS3_card : Nat.card (Sylow 3 (SL(2, F))) = 4 := by
    have hgt : 1 < Nat.card (Sylow 3 (SL(2, F))) :=
      Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨R₁, R₂, hRne⟩⟩
    have hdvd : Nat.card (Sylow 3 (SL(2, F))) ∣ 8 := by
      simpa [R₁, hZ1_idx] using R₁.card_dvd_index
    have hmod : Nat.card (Sylow 3 (SL(2, F))) % 3 = 1 := card_sylow_modEq_one 3 (SL(2, F))
    have hle : Nat.card (Sylow 3 (SL(2, F))) ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases n : Nat.card (Sylow 3 (SL(2, F))) <;> simp_all
  have hRcard : ∀ R : Sylow 3 (SL(2, F)), Nat.card R = 3 := fun R ↦ by
    rw [← Nat.card_congr (R₁.equiv R).toEquiv]; exact hZ1_card
  have hR_inf_bot : ∀ R R' : Sylow 3 (SL(2, F)), R ≠ R' →
      (R : Subgroup (SL(2, F))) ⊓ R' = ⊥ := fun A B hne ↦ by
    obtain ⟨_, hdvd⟩ := sylow_inf_card_lt hRcard hne
    have hcard1 : Nat.card ↥((A : Subgroup (SL(2, F))) ⊓ B) = 1 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3c <;> omega
    exact (Subgroup.eq_of_le_of_card_ge bot_le (by rw [hcard1]; simp)).symm
  let Rset : Sylow 3 (SL(2, F)) → Finset (SL(2, F)) :=
    fun R ↦ ((R : Subgroup (SL(2, F))) : Set (SL(2, F))).toFinset
  let U₃ : Finset (SL(2, F)) := Finset.univ.biUnion fun R ↦ Rset R \ {1}
  have hU₃_card : U₃.card = 8 := sylow_biUnion_sdiff_card (⊥ : Subgroup (SL(2, F))) Rset {1}
    (fun R _ ↦ Set.mem_toFinset) (fun x ↦ by simp) (fun _ ↦ bot_le)
    (fun A B hne ↦ (hR_inf_bot A B hne).le) (by rw [← Nat.card_eq_fintype_card, hS3_card])
    hRcard Subgroup.card_bot
  let S₃ : Finset (SL(2, F)) := insert 1 U₃
  have hS₃_card : S₃.card = 9 := by rw [Finset.card_insert_of_notMem (by simp [U₃]), hU₃_card]
  have hS₃_pow : ∀ x ∈ S₃, x ^ 3 = 1 := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxU
    · simp
    · simp only [U₃, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_sdiff,
        true_and, Rset] at hxU
      have hpow := pow_card_eq_one' (G := hxU.choose)
        (x := ⟨x, Set.mem_toFinset.mp hxU.choose_spec.1⟩)
      rw [hRcard hxU.choose] at hpow; exact congrArg Subtype.val hpow
  have hinter : (S₂ ∩ S₃).card ≤ 1 := by
    refine (Finset.card_le_card (s := S₂ ∩ S₃) (t := ({1} : Finset (SL(2, F)))) fun x hx ↦ ?_).trans
      (by simp)
    rw [Finset.mem_inter] at hx; rw [Finset.mem_singleton]
    calc
      x = x * x ^ 8 := by rw [hS₂_pow x hx.1, mul_one]
      _ = x ^ 9 := (pow_succ' x 8).symm
      _ = (x ^ 3) ^ 3 := pow_mul x 3 3
      _ = 1 := by rw [hS₃_pow x hx.2, one_pow]
  have hunion_card : (S₂ ∪ S₃).card = Fintype.card (SL(2, F)) := by
    have hsum := Finset.card_union_add_card_inter S₂ S₃
    have huniv : Fintype.card (SL(2, F)) = 24 := by rw [← Nat.card_eq_fintype_card, hGcard]
    have hle := Finset.card_le_univ (S₂ ∪ S₃); omega
  let Jneg : SL(2, F) := ⟨mat2 (-1) 1 0 (-1), by rw [mat2_det]; ring⟩
  have hJneg_mem : Jneg ∈ S₂ ∪ S₃ := by
    rw [Finset.eq_univ_of_card (S₂ ∪ S₃) hunion_card]; exact Finset.mem_univ Jneg
  rcases Finset.mem_union.mp hJneg_mem with hJ2 | hJ3
  · have hJneg2 : ((Jneg ^ 2 : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = mat2 1 (-2) 0 1 := by
      rw [sq, SpecialLinearGroup.coe_mul]
      change mat2 (-1 : F) 1 0 (-1) * mat2 (-1) 1 0 (-1) = mat2 1 (-2) 0 1
      rw [mat2_mul, mat2_eq_iff]; exact ⟨by ring, by ring, by ring, by ring⟩
    have hJneg4 : ((Jneg ^ 4 : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = mat2 1 (-4) 0 1 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq, SpecialLinearGroup.coe_mul,
        hJneg2, mat2_mul, mat2_eq_iff]; exact ⟨by ring, by ring, by ring, by ring⟩
    have hJneg8 : ((Jneg ^ 8 : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = mat2 1 (-8) 0 1 := by
      rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, sq, SpecialLinearGroup.coe_mul,
        hJneg4, mat2_mul, mat2_eq_iff]; exact ⟨by ring, by ring, by ring, by ring⟩
    have h01 := congrFun (congrFun (congrArg Subtype.val (hS₂_pow Jneg hJ2)) 0) 1
    rw [hJneg8, SpecialLinearGroup.coe_one, mat2_zero_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
    exact (one_ne_zero : (1 : F) ≠ 0) (by linear_combination 3 * h3 + h01)
  · have h00 := congrFun (congrFun (congrArg Subtype.val (hS₃_pow Jneg hJ3)) 0) 0
    rw [pow_succ, sq, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_one] at h00
    change ((mat2 (-1 : F) 1 0 (-1) * mat2 (-1) 1 0 (-1) * mat2 (-1) 1 0 (-1)) :
        Matrix (Fin 2) (Fin 2) F) 0 0 = (1 : Matrix (Fin 2) (Fin 2) F) 0 0 at h00
    rw [mat2_mul, mat2_mul, mat2_zero_zero, Matrix.one_apply_eq] at h00
    exact neg_one_ne_one_of_card_eq_three hF (by linear_combination h00)

/-- **Lemma `lem:normalF3`**: when `|F| = 3`, `SL_2(F)' ≤ quatSubgroup`. -/
theorem commutator_sl2_le_quatSubgroup {F : Type*} [Field F] (hF : ENat.card F = 3) :
    _root_.commutator (SL(2, F)) ≤ quatSubgroup hF := by
  have : (quatSubgroup hF).Normal := normal_quatSubgroup hF
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic (SL(2, F) ⧸ quatSubgroup hF) :=
    isCyclic_of_prime_card (by rw [← Subgroup.index_eq_card, index_quatSubgroup hF])
  simpa [QuotientGroup.ker_mk'] using
    Group.Abelianization.commutator_le_ker (QuotientGroup.mk' (quatSubgroup hF))

end FieldOrderThree

/-! ### 4. Commutator length bounds for `SL_2(F)'` when `|F| ≤ 3` (`thm:Z2Z3`) -/

section SmallFieldsTheorem

private lemma card_eq_two_or_three_of_le_three {F : Type*} [Field F] (hF : ENat.card F ≤ 3) :
    ENat.card F = 2 ∨ ENat.card F = 3 := by
  have : Finite F := ENat.card_lt_top.mp (lt_of_le_of_lt hF (by decide))
  have heq := ENat.card_eq_coe_natCard F
  have hle : Nat.card F ≤ 3 := Nat.cast_le.mp (heq ▸ hF)
  have hgt : 1 < Nat.card F := Finite.one_lt_card
  rcases (by omega : Nat.card F = 2 ∨ Nat.card F = 3) with h2 | h3
  · left; rw [heq, h2]; norm_cast
  · right; rw [heq, h3]; norm_cast

private lemma mem_commutator_sl2_of_isUnipotentCommutator {F : Type*} [Field F] {A : SL(2, F)}
    (hA : IsUnipotentCommutator 2 (A : Matrix (Fin 2) (Fin 2) F)) :
    A ∈ _root_.commutator (SL(2, F)) := by
  obtain ⟨X, Y, hX, hY, hXY⟩ := isUnipotentCommutator_iff.mp hA
  let Xsl : SL(2, F) := ⟨X.val, hX.det_eq_one⟩
  let Ysl : SL(2, F) := ⟨Y.val, hY.det_eq_one⟩
  have hEq : A = Xsl * Ysl * Xsl⁻¹ * Ysl⁻¹ := Subtype.ext (by
    have hXgl : SpecialLinearGroup.toGL Xsl = X := Units.ext rfl
    have hYgl : SpecialLinearGroup.toGL Ysl = Y := Units.ext rfl
    have hval := congrArg Units.val (by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hXgl, hYgl] :
        SpecialLinearGroup.toGL (Xsl * Ysl * Xsl⁻¹ * Ysl⁻¹) = X * Y * X⁻¹ * Y⁻¹)
    exact hXY.trans hval.symm)
  exact hEq ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma isUnipotentCommutator_two_of_entry01_ne_of_trace_three {F : Type*} [Field F]
    {A : SL(2, F)} (h01 : A 0 1 ≠ 0) (htr : (A : Matrix (Fin 2) (Fin 2) F).trace = 3) :
    IsUnipotentCommutator 2 (A : Matrix (Fin 2) (Fin 2) F) := by
  have hns : (A : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rw [TauCeti.mem_range_scalar_fin_two_iff]; exact fun h ↦ h01 h.1
  refine (isUnipotentCommutator_two_sl2_iff_trace_eq hns).mpr ⟨1, one_ne_zero, ?_⟩
  rw [htr]; ring

/-- Equality in `thm:Z2Z3` when `|F| = 2`: `SL_2(F)' = ⟨matF2⟩`. -/
theorem commutator_sl2_eq_zpowers_matF2 {F : Type*} [Field F] (hF : ENat.card F = 2) :
    _root_.commutator (SL(2, F)) = Subgroup.zpowers (matF2 hF) := by
  refine le_antisymm (commutator_sl2_le_zpowers_matF2 hF) ?_
  rw [Subgroup.zpowers_le]
  apply mem_commutator_sl2_of_isUnipotentCommutator
  refine isUnipotentCommutator_two_of_entry01_ne_of_trace_three (by simp [coe_matF2]) ?_
  have h2 := two_eq_zero_of_card_eq_two hF
  rw [coe_matF2, mat2_trace]; linear_combination -h2

/-- Every matrix in `SL_2(F)'` is a single `U_2`-commutator when `|F| = 2` (`thm:Z2Z3`). -/
theorem isUnipotentCommutator_two_of_mem_commutator_sl2_of_card_eq_two {F : Type*} [Field F]
    (hF : ENat.card F = 2) {A : SL(2, F)} (hA : A ∈ _root_.commutator (SL(2, F))) :
    IsUnipotentCommutator 2 (A : Matrix (Fin 2) (Fin 2) F) := by
  have : Finite F := finite_of_enatCard_eq_nat hF
  classical
  have h2 := two_eq_zero_of_card_eq_two hF
  rw [commutator_sl2_eq_zpowers_matF2 hF, mem_zpowers_iff_mem_range_orderOf,
    orderOf_matF2 hF] at hA
  simp only [Finset.mem_image, Finset.mem_range] at hA
  obtain ⟨m, hm, rfl⟩ := hA
  interval_cases m
  · simpa using one_isUnipotentCommutator_of_le (F := F) (by omega) le_rfl
  · rw [pow_one]
    exact isUnipotentCommutator_two_of_entry01_ne_of_trace_three (by simp [coe_matF2])
      (by rw [coe_matF2, mat2_trace]; linear_combination -h2)
  · exact isUnipotentCommutator_two_of_entry01_ne_of_trace_three
      (by rw [coe_matF2_sq, mat2_zero_one]; exact one_ne_zero)
      (by rw [coe_matF2_sq, mat2_trace]; linear_combination -h2)

private lemma isUnipotentCommutator_two_quat_of_ne_neg_one {F : Type*} [Field F]
    (hF : ENat.card F = 3) {A : SL(2, F)} (hA : A ∈ quatSubgroup hF) (hne : A ≠ -1) :
    IsUnipotentCommutator 2 (A : Matrix (Fin 2) (Fin 2) F) := by
  have h3 := three_eq_zero_of_card_eq_three hF
  have mk2 : ∀ (B : SL(2, F)), B 0 1 ≠ 0 → (B : Matrix (Fin 2) (Fin 2) F).trace = 0 →
      IsUnipotentCommutator 2 (B : Matrix (Fin 2) (Fin 2) F) ∧
        IsUnipotentCommutator 2 ((-B : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) := fun B h01 ht ↦
    ⟨isUnipotentCommutator_two_of_entry01_ne_of_trace_three h01
        (by rw [ht]; linear_combination -h3),
      isUnipotentCommutator_two_of_entry01_ne_of_trace_three
        (by rw [SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_ne_zero]; exact h01)
        (by rw [SpecialLinearGroup.coe_neg, Matrix.trace_neg, ht]; linear_combination -h3)⟩
  have hi := mk2 (quatI hF) (by rw [coe_quatI, mat2_zero_one]; exact one_ne_zero)
    (by rw [coe_quatI, mat2_trace]; linear_combination h3)
  have hj := mk2 (quatJ hF) (by rw [coe_quatJ, mat2_zero_one]; exact one_ne_zero)
    (by rw [coe_quatJ, mat2_trace]; ring)
  have hk := mk2 (quatK hF) (by rw [coe_quatK, mat2_zero_one]; exact one_ne_zero)
    (by rw [coe_quatK, mat2_trace]; linear_combination h3)
  rw [mem_quatSubgroup_iff hF] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using one_isUnipotentCommutator_of_le (F := F) (by omega) le_rfl
  · exact absurd rfl hne
  · exact hi.1
  · exact hi.2
  · exact hj.1
  · exact hj.2
  · exact hk.1
  · exact hk.2

/-- Equality in `thm:Z2Z3` when `|F| = 3`: `SL_2(F)' = quatSubgroup`. -/
theorem commutator_sl2_eq_quatSubgroup {F : Type*} [Field F] (hF : ENat.card F = 3) :
    _root_.commutator (SL(2, F)) = quatSubgroup hF := by
  refine le_antisymm (commutator_sl2_le_quatSubgroup hF) ?_
  rw [quatSubgroup_def, Subgroup.closure_le]
  intro A hA
  have hne : A ≠ -1 := fun heq ↦ by
    have h01 := congrFun (congrFun (congrArg Subtype.val heq) 0) 1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl <;>
      simp [SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one] at h01
  exact mem_commutator_sl2_of_isUnipotentCommutator
    (isUnipotentCommutator_two_quat_of_ne_neg_one hF
      (by rw [quatSubgroup_def]; exact Subgroup.subset_closure hA) hne)

/-- Every matrix in `SL_2(F)'` is a product of at most `2` `U_2`-commutators when `|F| = 3`. -/
theorem isProdAtMostCommutators_two_of_mem_commutator_sl2_of_card_eq_three {F : Type*} [Field F]
    (hF : ENat.card F = 3) {A : SL(2, F)} (hA : A ∈ _root_.commutator (SL(2, F))) :
    IsProdAtMostCommutators 2 2 (A : Matrix (Fin 2) (Fin 2) F) := by
  rw [commutator_sl2_eq_quatSubgroup hF] at hA
  by_cases hneg : A = -1
  · subst hneg
    rw [SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one]
    refine (isProdAtMostCommutators_neg_one_fin_two_iff (two_ne_zero_of_card_eq_three hF)).mpr
      ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    have h3 := three_eq_zero_of_card_eq_three hF; linear_combination -h3
  · refine isProdAtMostCommutators_mono (by norm_num : 1 ≤ 2) ?_
    rw [isProdAtMostCommutators_iff]
    exact ⟨1, le_rfl, isProdOfCommutators_one_iff.mpr
      (isUnipotentCommutator_two_quat_of_ne_neg_one hF hA hneg)⟩

private lemma not_isProdAtMostCommutators_one_neg_one_of_card_eq_three {F : Type*} [Field F]
    (hF : ENat.card F = 3) :
    ¬ IsProdAtMostCommutators 2 1 (((-1 : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)) := by
  intro h
  obtain ⟨t, ht, hAt⟩ := isProdAtMostCommutators_iff.mp h
  rw [SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one] at hAt
  have hn1_ne_1 : (-1 : Matrix (Fin 2) (Fin 2) F) ≠ 1 := fun heq ↦ by
    have h00 := congrFun (congrFun heq 0) 0
    simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
    exact neg_one_ne_one_of_card_eq_three hF h00
  interval_cases t
  · exact hn1_ne_1 (isProdOfCommutators_zero_iff.mp hAt)
  · rw [isProdOfCommutators_one_iff] at hAt
    have hscal : (-1 : Matrix (Fin 2) (Fin 2) F) ∈ Set.range (Matrix.scalar (Fin 2)) :=
      ⟨-1, by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]⟩
    exact hn1_ne_1 (eq_one_of_mem_range_scalar_of_isUnipotentCommutator hscal hAt)

/-- **Theorem `thm:Z2Z3`**: when `|F| ≤ 3`, every element of `SL_2(F)'` is a product of at most
`|F| - 1` commutators of `U_2`-matrices, the bound `|F| - 1` is sharp, and `SL_2(F)' < SL_2(F)`. -/
theorem commutator_sl2_of_card_le_three {F : Type*} [Field F] (hF : ENat.card F ≤ 3) :
    (∀ A ∈ _root_.commutator (SL(2, F)),
      IsProdAtMostCommutators 2 (Nat.card F - 1) (A : Matrix (Fin 2) (Fin 2) F)) ∧
    (∀ r < Nat.card F - 1, ∃ A ∈ _root_.commutator (SL(2, F)),
      ¬ IsProdAtMostCommutators 2 r (A : Matrix (Fin 2) (Fin 2) F)) ∧
    _root_.commutator (SL(2, F)) < ⊤ := by
  rcases card_eq_two_or_three_of_le_three hF with h2 | h3
  · rw [natCard_eq_of_enatCard_eq_nat (q := 2) h2]
    refine ⟨fun A hA ↦ ?_, fun r hr ↦ ?_, lt_of_le_of_ne le_top fun htop ↦ ?_⟩
    · rw [isProdAtMostCommutators_iff]
      exact ⟨1, le_rfl, isProdOfCommutators_one_iff.mpr
        (isUnipotentCommutator_two_of_mem_commutator_sl2_of_card_eq_two h2 hA)⟩
    · obtain rfl : r = 0 := by norm_num at hr; omega
      refine ⟨matF2 h2, by rw [commutator_sl2_eq_zpowers_matF2 h2]; exact Subgroup.mem_zpowers _,
        by rw [isProdAtMostCommutators_zero_iff]; exact fun h ↦ matF2_ne_one h2 (Subtype.ext h)⟩
    · have hce := congrArg (fun H : Subgroup (SL(2, F)) ↦ Nat.card H) htop
      rw [commutator_sl2_eq_zpowers_matF2 h2, card_zpowers_matF2 h2, Subgroup.card_top,
        card_sl_two_of_card_eq_two h2] at hce
      omega
  · rw [natCard_eq_of_enatCard_eq_nat (q := 3) h3]
    refine ⟨fun A hA ↦ isProdAtMostCommutators_two_of_mem_commutator_sl2_of_card_eq_three h3 hA,
      fun r hr ↦ ?_, lt_of_le_of_ne le_top fun htop ↦ ?_⟩
    · refine ⟨-1, by rw [commutator_sl2_eq_quatSubgroup h3, mem_quatSubgroup_iff h3]; tauto,
        fun hbad ↦ not_isProdAtMostCommutators_one_neg_one_of_card_eq_three h3
          (isProdAtMostCommutators_mono (by norm_num at hr; omega : r ≤ 1) hbad)⟩
    · have hce := congrArg (fun H : Subgroup (SL(2, F)) ↦ Nat.card H) htop
      rw [commutator_sl2_eq_quatSubgroup h3, card_quatSubgroup h3, Subgroup.card_top,
        card_sl_two_of_card_eq_three h3] at hce
      omega

/-- Explicit non-member of `SL_2(F)'` when `|F| ≤ 3`: `J_2(1) ∉ SL_2(F)'`. -/
theorem upperJordanBlock_two_one_notMem_commutator_sl2 {F : Type*} [Field F]
    (hF : ENat.card F ≤ 3) :
    (⟨upperJordanBlock 2 (1 : F), by
      rw [← jordanFormBlock_eq_upperJordanBlock, Matrix.det_jordanFormBlock]
      ring⟩ : SL(2, F)) ∉ _root_.commutator (SL(2, F)) := by
  change upperJordanBlockTwoOneSL2 F ∉ _root_.commutator (SL(2, F))
  rcases card_eq_two_or_three_of_le_three hF with h2 | h3
  · exact fun hmem ↦ not_isUnipotentCommutator_two_upperJordanBlock_two_one
      (isUnipotentCommutator_two_of_mem_commutator_sl2_of_card_eq_two h2 hmem)
  · intro hmem
    rw [commutator_sl2_eq_quatSubgroup h3] at hmem
    have hpow := pow_card_eq_one' (G := quatSubgroup h3) (x := ⟨upperJordanBlockTwoOneSL2 F, hmem⟩)
    rw [card_quatSubgroup h3] at hpow
    have h8 : (upperJordanBlockTwoOneSL2 F) ^ 8 = (upperJordanBlockTwoOneSL2 F) ^ 2 := by
      rw [show (8 : ℕ) = 3 * 2 + 2 by norm_num, pow_add, pow_mul,
        upperJordanBlockTwoOneSL2_cube h3, one_pow, one_mul]
    have h01 := congrFun (congrFun
      (congrArg Subtype.val ((congrArg Subtype.val hpow).symm.trans h8)) 0) 1
    rw [Subgroup.coe_one, SpecialLinearGroup.coe_one, pow_two, SpecialLinearGroup.coe_mul,
      coe_upperJordanBlockTwoOneSL2, mat2_mul, mat2_zero_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
    exact two_ne_zero_of_card_eq_three h3 (by linear_combination -h01)

/-- Explicit non-member of `SL_2(F)'` when `|F| ≤ 3`: `J_2(1)ᵀ ∉ SL_2(F)'`. -/
theorem upperJordanBlock_two_one_transpose_notMem_commutator_sl2 {F : Type*} [Field F]
    (hF : ENat.card F ≤ 3) :
    (⟨(upperJordanBlock 2 (1 : F))ᵀ, by
      rw [Matrix.det_transpose, ← jordanFormBlock_eq_upperJordanBlock, Matrix.det_jordanFormBlock]
      ring⟩ : SL(2, F)) ∉ _root_.commutator (SL(2, F)) := by
  intro hmem
  let J := upperJordanBlockTwoOneSL2 F
  let Jt : SL(2, F) := ⟨(upperJordanBlock 2 (1 : F))ᵀ, by
    rw [Matrix.det_transpose, ← jordanFormBlock_eq_upperJordanBlock, Matrix.det_jordanFormBlock]
    ring⟩
  let P : SL(2, F) := ⟨mat2 0 1 (-1) 0, by rw [mat2_det]; ring⟩
  have hJt : (Jt : Matrix (Fin 2) (Fin 2) F) = mat2 1 0 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Jt, upperJordanBlock_apply]
  have hmul : J * P * Jt = P := by
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, coe_upperJordanBlockTwoOneSL2, hJt]
    change mat2 (1 : F) 1 0 1 * mat2 0 1 (-1) 0 * mat2 1 0 1 1 = mat2 0 1 (-1) 0
    rw [mat2_mul, mat2_mul, mat2_eq_iff]; exact ⟨by ring, by ring, by ring, by ring⟩
  have hconj : P * Jt * P⁻¹ = J⁻¹ := by
    calc P * Jt * P⁻¹ = J⁻¹ * (J * P * Jt) * P⁻¹ := by simp only [mul_assoc, inv_mul_cancel_left]
      _ = J⁻¹ := by rw [hmul]; simp only [mul_assoc, mul_inv_cancel, mul_one]
  have hnorm : (_root_.commutator (SL(2, F))).Normal := inferInstance
  have hmem' := hnorm.conj_mem Jt hmem P
  rw [hconj, Subgroup.inv_mem_iff] at hmem'
  exact upperJordanBlock_two_one_notMem_commutator_sl2 hF hmem'

end SmallFieldsTheorem

end Papers.arxiv_2409_13339
