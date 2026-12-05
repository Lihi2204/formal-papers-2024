module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Somphong Jitman, "Characterizations and Constructions of Linear Intersection Pairs of Cyclic
Codes over Finite Fields", arXiv:2401.02077 (v1, 2024), https://arxiv.org/abs/2401.02077v1.
Original paper copyright (c) 2024 Somphong Jitman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Papers.arxiv_2401_02077.Constructions

import Mathlib.Algebra.Field.ZMod
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Binary Polynomial Bitmasks over GF(2)

Computable bitmask arithmetic over `ℕ` (`polyOfMask`, `gf2MulMask`, `bitPopcount`, `gf2Mod`,
`checkTree`) and algebraic soundness bridges to `(ZMod 2)[X]` and `TauCeti.cyclicCodeOfGenPoly`,
supporting the verification of binary cyclic code pairs in Section 4 of Somphong Jitman,
*"Characterizations and Constructions of Linear Intersection Pairs of Cyclic Codes over Finite
Fields"* (`arXiv:2401.02077v1`).

## Main declarations

* `Papers.arxiv_2401_02077.polyOfMask`, `Papers.arxiv_2401_02077.polyOfMaskRec`,
  `Papers.arxiv_2401_02077.polyOfMask_eq_rec`: binary polynomial representation of 20-bit masks.
* `Papers.arxiv_2401_02077.gf2MulMask`, `Papers.arxiv_2401_02077.bitPopcount`,
  `Papers.arxiv_2401_02077.gf2Mod`, `Papers.arxiv_2401_02077.checkTree`: structural-recursion
  polynomial multiplication, Hamming weight, remainder, and binary-tree range verification over `ℕ`.
* `Papers.arxiv_2401_02077.polyOfMask_gf2MulMask_auto`,
  `Papers.arxiv_2401_02077.gf2Mod_eq_zero_of_dvd`,
  `Papers.arxiv_2401_02077.forall_Ico_of_checkTree`,
  `Papers.arxiv_2401_02077.word_to_polyOfMask`,
  `Papers.arxiv_2401_02077.polyOfMask_lt_pow_deg`: soundness lemmas bridging bitmask operations
  to `(ZMod 2)[X]` and codewords in `Fin n → ZMod 2`.

## Source correspondence

* Supports Section 4 (`\label{sec:Numer}`, lines 402–654) of
  `main.tex` (`arXiv:2401.02077v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2401_02077

section BinaryMaskArithmetic

/-- Polynomial in `(ZMod 2)[X]` encoded by the low 20 bits of `m : ℕ`. -/
noncomputable def polyOfMask (m : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range 20, if m.testBit i then X ^ i else 0

/-- Definitional unfolding of `polyOfMask`. -/
theorem polyOfMask_def (m : ℕ) :
    polyOfMask m = ∑ i ∈ Finset.range 20, if m.testBit i then X ^ i else 0 := rfl

/-- Recursive normal-form expansion of `polyOfMask` over `k` bits starting at exponent `i`. -/
noncomputable def polyOfMaskRec : ℕ → ℕ → ℕ → (ZMod 2)[X]
  | 0, _, _ => 0
  | k + 1, i, m =>
    (if m % 2 = 1 then X ^ i else 0) + polyOfMaskRec k (i + 1) (m / 2)

/-- Zero-step unfolding of `polyOfMaskRec`. -/
@[simp]
theorem polyOfMaskRec_zero (i m : ℕ) : polyOfMaskRec 0 i m = 0 := rfl

/-- Successor-step unfolding of `polyOfMaskRec`. -/
theorem polyOfMaskRec_succ (k i m : ℕ) :
    polyOfMaskRec (k + 1) i m =
      (if m % 2 = 1 then X ^ i else 0) + polyOfMaskRec k (i + 1) (m / 2) := rfl

/-- Helper loop for `gf2MulMask` computing `GF(2)` polynomial multiplication over `k` bits. -/
def gf2MulMaskLoop : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b =>
    if a == 0 then 0 else
      let rest := gf2MulMaskLoop k (a / 2) (b <<< 1)
      if a % 2 == 1 then b ^^^ rest else rest

/-- Zero-step unfolding of `gf2MulMaskLoop`. -/
@[simp]
theorem gf2MulMaskLoop_zero (a b : ℕ) : gf2MulMaskLoop 0 a b = 0 := rfl

/-- Successor-step unfolding of `gf2MulMaskLoop`. -/
theorem gf2MulMaskLoop_succ (k a b : ℕ) :
    gf2MulMaskLoop (k + 1) a b =
      if a == 0 then 0 else
        let rest := gf2MulMaskLoop k (a / 2) (b <<< 1)
        if a % 2 == 1 then b ^^^ rest else rest := rfl

/-- Bitmask multiplication over `GF(2)` for polynomials of degree `< 20`. -/
def gf2MulMask (a b : ℕ) : ℕ :=
  gf2MulMaskLoop 20 a b

/-- Definitional unfolding of `gf2MulMask`. -/
theorem gf2MulMask_def (a b : ℕ) : gf2MulMask a b = gf2MulMaskLoop 20 a b := rfl

/-- Hamming weight (number of set low `n` bits) of a bitmask `m : ℕ`. -/
def bitPopcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => (if m % 2 == 1 then 1 else 0) + bitPopcount k (m / 2)

/-- Zero-step unfolding of `bitPopcount`. -/
@[simp]
theorem bitPopcount_zero (m : ℕ) : bitPopcount 0 m = 0 := rfl

/-- Successor-step unfolding of `bitPopcount`. -/
theorem bitPopcount_succ (k m : ℕ) :
    bitPopcount (k + 1) m = (if m % 2 == 1 then 1 else 0) + bitPopcount k (m / 2) := rfl

/-- Helper loop for `gf2Mod` reducing a polynomial bitmask modulo a degree-`d` mask `g`. -/
def gf2ModLoop (d g : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r =>
    let r' := if r.testBit (d + k) then r ^^^ (g <<< k) else r
    gf2ModLoop d g k r'

/-- Zero-step unfolding of `gf2ModLoop`. -/
@[simp]
theorem gf2ModLoop_zero (d g r : ℕ) : gf2ModLoop d g 0 r = r := rfl

/-- Successor-step unfolding of `gf2ModLoop`. -/
theorem gf2ModLoop_succ (d g k r : ℕ) :
    gf2ModLoop d g (k + 1) r =
      gf2ModLoop d g k (if r.testBit (d + k) then r ^^^ (g <<< k) else r) := rfl

/-- Bitmask remainder of `r` modulo a degree-`d` polynomial mask `g` over `GF(2)`. -/
def gf2Mod (d g r : ℕ) : ℕ :=
  gf2ModLoop d g (20 - d) r

/-- Definitional unfolding of `gf2Mod`. -/
theorem gf2Mod_def (d g r : ℕ) : gf2Mod d g r = gf2ModLoop d g (20 - d) r := rfl

/-- Balanced binary-tree evaluation of `p` over `Finset.Ico lo (lo + 2 ^ d)`. -/
def checkTree : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, p => p lo
  | d + 1, lo, p => checkTree d lo p && checkTree d (lo + (1 <<< d)) p

/-- Zero-step unfolding of `checkTree`. -/
@[simp]
theorem checkTree_zero (lo : ℕ) (p : ℕ → Bool) : checkTree 0 lo p = p lo := rfl

/-- Successor-step unfolding of `checkTree`. -/
theorem checkTree_succ (d lo : ℕ) (p : ℕ → Bool) :
    checkTree (d + 1) lo p = (checkTree d lo p && checkTree d (lo + (1 <<< d)) p) := rfl

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma beq_nat_eq_true {a b : ℕ} (h : a = b) : (a == b) = true := by
  subst h; simp

private lemma beq_nat_eq_false {a b : ℕ} (h : a ≠ b) : (a == b) = false :=
  Bool.eq_false_iff.mpr fun hab ↦ h (eq_of_beq hab)

private lemma polyOfMaskRec_eq (k i m : ℕ) :
    polyOfMaskRec k i m =
      ∑ j ∈ Finset.range k, if m.testBit j then (X ^ (i + j) : (ZMod 2)[X]) else 0 := by
  induction k generalizing i m with
  | zero => rfl
  | succ k ih =>
    rw [polyOfMaskRec_succ, ih (i + 1) (m / 2), Finset.sum_range_succ']
    have h0 : (if m % 2 = 1 then (X ^ i : (ZMod 2)[X]) else 0) =
        if m.testBit 0 = true then X ^ (i + 0) else 0 := by
      by_cases hm : m % 2 = 1 <;> simp [hm, Nat.testBit_zero]
    have hsucc :
        (∑ x ∈ Finset.range k,
          if (m / 2).testBit x then (X ^ (i + 1 + x) : (ZMod 2)[X]) else 0) =
        ∑ x ∈ Finset.range k,
          if m.testBit (x + 1) then (X ^ (i + (x + 1)) : (ZMod 2)[X]) else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Nat.testBit_succ, add_assoc, add_comm 1 x]
    rw [h0, hsucc, add_comm]

/-- Equality between `polyOfMask m` and its structural expansion `polyOfMaskRec 20 0 m`. -/
theorem polyOfMask_eq_rec (m : ℕ) : polyOfMask m = polyOfMaskRec 20 0 m := by
  rw [polyOfMask_def, polyOfMaskRec_eq 20 0 m]; simp

lemma sub_one_eq_add_one_zmod2 (p : (ZMod 2)[X]) : p - 1 = p + 1 := by
  have hneg : (-1 : ZMod 2) = 1 := by decide
  rw [sub_eq_add_neg, ← C_1, ← map_neg, hneg]

@[simp]
theorem polyOfMask_zero : polyOfMask 0 = 0 := by
  simp [polyOfMask_def]

theorem polyOfMask_one : polyOfMask 1 = 1 := by
  rw [polyOfMask_eq_rec]
  simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]
  norm_num

theorem polyOfMask_three : polyOfMask 3 = X + 1 := by
  rw [polyOfMask_eq_rec]
  simp only [polyOfMaskRec_zero, polyOfMaskRec_succ]
  norm_num
  ring

private lemma polyOfMask_testBit_mul (a b : ℕ) :
    polyOfMask a * polyOfMask b =
      ∑ i ∈ Finset.range 20, ∑ j ∈ Finset.range 20,
        if a.testBit i ∧ b.testBit j then X ^ (i + j) else 0 := by
  rw [polyOfMask_def, polyOfMask_def]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hai : a.testBit i = true <;> by_cases hbj : b.testBit j = true <;>
    simp [hai, hbj, pow_add]

private lemma bitPopcount_eq_card_filter :
    ∀ (n m : ℕ), bitPopcount n m = ((Finset.range n).filter (fun i ↦ m.testBit i)).card
  | 0, _ => rfl
  | k + 1, m => by
    rw [bitPopcount_succ, bitPopcount_eq_card_filter k (m / 2)]
    have hsplit : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0not : 0 ∉ (Finset.Ico 1 (k + 1)).filter (fun i ↦ m.testBit i) := by simp
    have hshift :
        ((Finset.Ico 1 (k + 1)).filter (fun i ↦ m.testBit i)).card =
          ((Finset.range k).filter (fun i ↦ (m / 2).testBit i)).card := by
      refine Finset.card_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j hj ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hi ⊢
        obtain ⟨⟨hi1, hik⟩, hbit⟩ := hi
        have hsucc : i - 1 + 1 = i := by omega
        rw [← hsucc, Nat.testBit_succ] at hbit
        exact ⟨by omega, hbit⟩
      · simp only [Finset.mem_filter, Finset.mem_Ico] at hi₁ hi₂; omega
      · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
        refine ⟨j + 1, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rw [Nat.testBit_succ]; exact hj.2
    rw [hsplit, Finset.filter_insert]
    by_cases hm : m % 2 = 1
    · have hm_bit : m.testBit 0 = true := by rw [Nat.testBit_zero]; exact beq_nat_eq_true hm
      simp only [hm_bit, ite_true, beq_nat_eq_true hm,
        Finset.card_insert_of_notMem h0not, hshift]
      omega
    · have hm_bit : m.testBit 0 = false := by rw [Nat.testBit_zero]; exact beq_nat_eq_false hm
      simp only [hm_bit, Bool.false_eq_true, ite_false, beq_nat_eq_false hm, zero_add, hshift]

private lemma testBit_gf2MulMaskLoop :
    ∀ (d a b k : ℕ),
      (gf2MulMaskLoop d a b).testBit k =
        decide (((Finset.range d).filter
          (fun i ↦ a.testBit i ∧ i ≤ k ∧ b.testBit (k - i))).card % 2 = 1)
  | 0, _, _, _ => by simp [gf2MulMaskLoop_zero]
  | d + 1, a, b, k => by
    by_cases ha0 : a = 0
    · subst ha0; simp [gf2MulMaskLoop_succ]
    · rw [gf2MulMaskLoop_succ, beq_nat_eq_false ha0]
      simp only [Bool.false_eq_true, ite_false]
      have ih := testBit_gf2MulMaskLoop d (a / 2) (b <<< 1) k
      have hsplit : Finset.range (d + 1) = insert 0 (Finset.Ico 1 (d + 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hcard_shift :
          ((Finset.Ico 1 (d + 1)).filter
            (fun i ↦ a.testBit i ∧ i ≤ k ∧ b.testBit (k - i))).card =
          ((Finset.range d).filter
            (fun i ↦ (a / 2).testBit i ∧ i ≤ k ∧ (b <<< 1).testBit (k - i))).card := by
        refine Finset.card_bij (fun i _ ↦ i - 1)
          (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j hj ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hi ⊢
          obtain ⟨⟨hi1, hid⟩, hai, hik, hbk⟩ := hi
          have hsucc : i - 1 + 1 = i := by omega
          have hkj : k - (i - 1) = (k - i) + 1 := by omega
          rw [← hsucc, Nat.testBit_succ] at hai
          refine ⟨by omega, hai, by omega, ?_⟩
          rw [hkj, Nat.testBit_shiftLeft]; simpa using hbk
        · simp only [Finset.mem_filter, Finset.mem_Ico] at hi₁ hi₂; omega
        · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
          obtain ⟨hjd, haj, hjk, hbk⟩ := hj
          rw [Nat.testBit_shiftLeft] at hbk
          by_cases h1 : 1 ≤ k - j
          · have hsub : k - j - 1 = k - (j + 1) := by omega
            simp only [h1, decide_true, Bool.true_and, hsub] at hbk
            refine ⟨j + 1, ⟨⟨by omega, by omega⟩, ?_, by omega, hbk⟩, by omega⟩
            rw [Nat.testBit_succ]; exact haj
          · simp [h1] at hbk
      rw [hsplit, Finset.filter_insert]
      by_cases ha1 : a % 2 = 1
      · have ha_bit0 : a.testBit 0 = true := by rw [Nat.testBit_zero]; exact beq_nat_eq_true ha1
        have h0not : 0 ∉ (Finset.Ico 1 (d + 1)).filter
            (fun i ↦ a.testBit i ∧ i ≤ k ∧ b.testBit (k - i)) := by simp
        simp only [beq_nat_eq_true ha1, ite_true]
        rw [Nat.testBit_xor, ih]
        by_cases hbk : b.testBit k
        · have hprop0 : a.testBit 0 ∧ 0 ≤ k ∧ b.testBit (k - 0) :=
            ⟨ha_bit0, Nat.zero_le k, by simpa using hbk⟩
          rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hprop0 h'),
            Finset.card_insert_of_notMem h0not, hcard_shift, hbk]
          set c := ((Finset.range d).filter
            (fun i ↦ (a / 2).testBit i ∧ i ≤ k ∧ (b <<< 1).testBit (k - i))).card
          rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
          · simp [h0, Nat.add_mod]
          · simp [h1, Nat.add_mod]
        · simp [ha_bit0, hcard_shift, hbk]
      · have ha_bit0 : a.testBit 0 = false := by
          rw [Nat.testBit_zero]; exact beq_nat_eq_false ha1
        have hprop0 : ¬ (a.testBit 0 ∧ 0 ≤ k ∧ b.testBit (k - 0)) := by simp [ha_bit0]
        simp only [beq_nat_eq_false ha1, Bool.false_eq_true, ite_false]
        rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hprop0), hcard_shift, ih]

private lemma testBit_gf2MulMask (a b k : ℕ) :
    (gf2MulMask a b).testBit k =
      decide (((Finset.range 20).filter
        (fun i ↦ a.testBit i ∧ i ≤ k ∧ b.testBit (k - i))).card % 2 = 1) := by
  rw [gf2MulMask_def]
  exact testBit_gf2MulMaskLoop 20 a b k

private lemma coeff_finset_sum {R : Type*} [Semiring R] (s : Finset ℕ) (f : ℕ → Polynomial R)
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

private lemma coeff_polyOfMask (m k : ℕ) (hk : k < 20) :
    (polyOfMask m).coeff k = if m.testBit k then 1 else 0 := by
  rw [polyOfMask_def, coeff_finset_sum, Finset.sum_eq_single k]
  · split_ifs <;> simp [coeff_X_pow]
  · intro i _ hik; split_ifs <;> simp [coeff_X_pow, hik.symm]
  · intro hkmem; exact absurd (Finset.mem_range.mpr hk) hkmem

private lemma coeff_polyOfMask_of_ge (m k : ℕ) (hk : 20 ≤ k) :
    (polyOfMask m).coeff k = 0 := by
  rw [polyOfMask_def, coeff_finset_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik : i ≠ k := (lt_of_lt_of_le (Finset.mem_range.mp hi) hk).ne
  split_ifs <;> simp [coeff_X_pow, hik.symm]

lemma polyOfMask_gf2MulMask {da db a b : ℕ} (hsum : da + db ≤ 20)
    (ha : a < 2 ^ da) (hb : b < 2 ^ db) :
    polyOfMask (gf2MulMask a b) = polyOfMask a * polyOfMask b := by
  have ha_hi : ∀ i ≥ da, a.testBit i = false := fun i hi ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hi))
  have hb_hi : ∀ j ≥ db, b.testBit j = false := fun j hj ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hj))
  ext k
  by_cases hk : k < 20
  · rw [coeff_polyOfMask _ k hk, polyOfMask_testBit_mul a b, coeff_finset_sum]
    simp_rw [coeff_finset_sum]
    have hsum_eq :
        (∑ x ∈ Finset.range 20, ∑ y ∈ Finset.range 20,
          (if a.testBit x ∧ b.testBit y then (X ^ (x + y) : (ZMod 2)[X]) else 0).coeff k) =
        ∑ x ∈ (Finset.range 20).filter (fun i ↦ a.testBit i ∧ i ≤ k ∧ b.testBit (k - i)),
          (1 : ZMod 2) := by
      have hinner : ∀ x ∈ Finset.range 20,
          (∑ y ∈ Finset.range 20,
            (if a.testBit x ∧ b.testBit y then (X ^ (x + y) : (ZMod 2)[X]) else 0).coeff k) =
          if a.testBit x ∧ x ≤ k ∧ b.testBit (k - x) then (1 : ZMod 2) else 0 := by
        intro x _
        by_cases hax : a.testBit x
        · by_cases hxk : x ≤ k
          · have hkx_lt : k - x < 20 := by omega
            rw [Finset.sum_eq_single (k - x)]
            · by_cases hbkx : b.testBit (k - x) <;>
                simp [hax, hxk, hbkx, coeff_X_pow, Nat.add_sub_of_le hxk]
            · intro y _ hy
              have hne : k ≠ x + y := by omega
              split_ifs <;> simp [coeff_X_pow, hne]
            · intro hmem; exact absurd (Finset.mem_range.mpr hkx_lt) hmem
          · have hfalse : ¬ (a.testBit x ∧ x ≤ k ∧ b.testBit (k - x)) := fun h ↦ hxk h.2.1
            rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hfalse)]
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            have hne : k ≠ x + y := by omega
            split_ifs <;> simp [coeff_X_pow, hne]
        · simp [hax]
      rw [Finset.sum_congr rfl hinner, Finset.sum_filter]
    rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, mul_one, testBit_gf2MulMask]
    set c := ((Finset.range 20).filter (fun i ↦ a.testBit i ∧ i ≤ k ∧ b.testBit (k - i))).card
    have hc2 : (c : ZMod 2) = ((c % 2 : ℕ) : ZMod 2) := by
      conv_lhs => rw [← Nat.div_add_mod c 2]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, zero_add]
    rw [hc2]
    rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
    · simp [h0]
    · simp [h1]
  · have hk20 : 20 ≤ k := not_lt.mp hk
    rw [coeff_polyOfMask_of_ge _ k hk20, polyOfMask_testBit_mul a b, coeff_finset_sum]
    simp_rw [coeff_finset_sum]
    symm
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hax : a.testBit x
    · by_cases hby : b.testBit y
      · have hxa : x < da := by
          by_contra hx'
          have hf := ha_hi x (not_lt.mp hx')
          rw [hax] at hf
          exact Bool.noConfusion hf
        have hyb : y < db := by
          by_contra hy'
          have hf := hb_hi y (not_lt.mp hy')
          rw [hby] at hf
          exact Bool.noConfusion hf
        have hne : k ≠ x + y := by omega
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨hax, hby⟩ h'), coeff_X_pow,
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' hne)]
      · simp [hby]
    · simp [hax]

lemma polyOfMask_gf2MulMask_auto {a b : ℕ} (hdeg : a.log2 + b.log2 ≤ 18) :
    polyOfMask (gf2MulMask a b) = polyOfMask a * polyOfMask b :=
  polyOfMask_gf2MulMask (da := a.log2 + 1) (db := b.log2 + 1)
    (by omega) Nat.lt_log2_self Nat.lt_log2_self

private lemma eq_zero_of_forall_testBit_false :
    ∀ x : ℕ, (∀ j : ℕ, x.testBit j = false) → x = 0
  | 0, _ => rfl
  | x + 1, h => by
    have h0 := h 0
    rw [Nat.testBit_zero] at h0
    have hmod_ne : (x + 1) % 2 ≠ 1 := fun hm ↦ by
      simp [hm] at h0
    have hdiv : (x + 1) / 2 = 0 :=
      eq_zero_of_forall_testBit_false ((x + 1) / 2) fun j ↦ by
        simpa [Nat.testBit_succ] using h (j + 1)
    omega

private lemma lt_two_pow_of_testBit_eq_false :
    ∀ (n x : ℕ), (∀ j ≥ n, x.testBit j = false) → x < 2 ^ n
  | 0, x, h => by
    rw [eq_zero_of_forall_testBit_false x fun j ↦ h j (Nat.zero_le j)]
    decide
  | k + 1, x, h => by
    have hdiv : x / 2 < 2 ^ k :=
      lt_two_pow_of_testBit_eq_false k (x / 2) fun j hj ↦ by
        simpa [Nat.testBit_succ] using h (j + 1) (by omega)
    have hmod := Nat.div_add_mod x 2
    have hlt2 : x % 2 < 2 := Nat.mod_lt x (by decide)
    rw [pow_succ']
    omega

lemma gf2MulMask_lt_two_pow {a b da db : ℕ} (ha : a < 2 ^ da) (hb : b < 2 ^ db) :
    gf2MulMask a b < 2 ^ (da + db) := by
  refine lt_two_pow_of_testBit_eq_false (da + db) (gf2MulMask a b) fun k hk ↦ ?_
  rw [testBit_gf2MulMask, decide_eq_false_iff_not]
  have hempty : (Finset.range 20).filter
      (fun i ↦ a.testBit i ∧ i ≤ k ∧ b.testBit (k - i)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro i _ ⟨hai, hik, hbk⟩
    by_cases hi : i < da
    · have hdb : db ≤ k - i := by omega
      have hfb := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hdb))
      rw [hbk] at hfb
      exact Bool.noConfusion hfb
    · have hfa := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (not_lt.mp hi)))
      rw [hai] at hfa
      exact Bool.noConfusion hfa
  rw [hempty, Finset.card_empty]
  decide

lemma polyOfMask_inj_of_lt {x y : ℕ} (hx : x < 2 ^ 20) (hy : y < 2 ^ 20)
    (h : polyOfMask x = polyOfMask y) : x = y := by
  refine Nat.eq_of_testBit_eq fun j ↦ ?_
  by_cases hj : j < 20
  · have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff j) h
    rw [coeff_polyOfMask x j hj, coeff_polyOfMask y j hj] at hc
    cases hxj : x.testBit j <;> cases hyj : y.testBit j <;> simp_all
  · have hj20 : 20 ≤ j := not_lt.mp hj
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj20)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hj20))]

lemma polyOfMask_xor (a b : ℕ) :
    polyOfMask (a ^^^ b) = polyOfMask a + polyOfMask b := by
  ext k
  rw [coeff_add]
  by_cases hk : k < 20
  · rw [coeff_polyOfMask _ k hk, coeff_polyOfMask _ k hk, coeff_polyOfMask _ k hk,
      Nat.testBit_xor]
    cases a.testBit k <;> cases b.testBit k <;> decide
  · have hk20 : 20 ≤ k := not_lt.mp hk
    rw [coeff_polyOfMask_of_ge _ k hk20, coeff_polyOfMask_of_ge _ k hk20,
      coeff_polyOfMask_of_ge _ k hk20, add_zero]

private lemma polyOfMask_shiftLeft {g k : ℕ} (hk : k ≤ 20) (hg : g < 2 ^ (20 - k)) :
    polyOfMask (g <<< k) = X ^ k * polyOfMask g := by
  ext j
  rw [coeff_X_pow_mul']
  by_cases hj : j < 20
  · rw [coeff_polyOfMask _ j hj, Nat.testBit_shiftLeft]
    by_cases hkj : k ≤ j
    · simp [hkj, coeff_polyOfMask _ (j - k) (by omega)]
    · simp [hkj]
  · have hj20 : 20 ≤ j := not_lt.mp hj
    rw [coeff_polyOfMask_of_ge _ j hj20]
    by_cases hkj : k ≤ j
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hkj h')]
      by_cases hjk : j - k < 20
      · rw [coeff_polyOfMask _ (j - k) hjk,
          Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hg (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp
      · exact (coeff_polyOfMask_of_ge _ (j - k) (not_lt.mp hjk)).symm
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hkj)]

lemma polyOfMask_spec {m d : ℕ} (hd : d < 20) (hlo : 2 ^ d ≤ m) (hhi : m < 2 ^ (d + 1)) :
    (polyOfMask m).Monic ∧ (polyOfMask m).natDegree = d ∧ polyOfMask m ≠ 0 := by
  have hbit_d : m.testBit d = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have hdiv : m / 2 ^ d = 1 :=
      Nat.div_eq_of_lt_le (by simpa using hlo) (by simpa [pow_succ'] using hhi)
    rw [hdiv]
  have hcoeff_d : (polyOfMask m).coeff d = 1 := by
    rw [coeff_polyOfMask m d hd, ite_eq_left_iff.mpr (fun h' ↦ absurd hbit_d h')]
  have hcoeff_gt : ∀ j, d < j → (polyOfMask m).coeff j = 0 := fun j hj ↦ by
    by_cases hj20 : j < 20
    · rw [coeff_polyOfMask m j hj20,
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) hj)),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' Bool.false_ne_true)]
    · exact coeff_polyOfMask_of_ge m j (not_lt.mp hj20)
  have hdeg_le : (polyOfMask m).natDegree ≤ d :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt
  have hne : polyOfMask m ≠ 0 := fun h0 ↦ by
    rw [h0, coeff_zero] at hcoeff_d
    exact one_ne_zero hcoeff_d.symm
  have hle_deg : d ≤ (polyOfMask m).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact one_ne_zero)
  have hdeg : (polyOfMask m).natDegree = d := le_antisymm hdeg_le hle_deg
  have hmon : (polyOfMask m).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_d]
  exact ⟨hmon, hdeg, hne⟩

lemma degree_polyOfMask_lt {m d : ℕ} (hm : m < 2 ^ d) :
    (polyOfMask m).degree < (d : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  by_cases hk20 : k < 20
  · rw [coeff_polyOfMask m k hk20,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hk)),
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' Bool.false_ne_true)]
  · exact coeff_polyOfMask_of_ge m k (not_lt.mp hk20)

lemma X_pow_sub_one_eq_polyOfMask {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 18) :
    (X ^ n - 1 : (ZMod 2)[X]) = polyOfMask ((1 <<< n) + 1) := by
  rw [sub_one_eq_add_one_zmod2]
  have hXn : (X ^ n : (ZMod 2)[X]) = polyOfMask (1 <<< n) := by
    ext k
    rw [coeff_X_pow]
    by_cases hk20 : k < 20
    · rw [coeff_polyOfMask (1 <<< n) k hk20, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases hkn : k = n
      · subst hkn; simp
      · have hnk : n ≠ k := Ne.symm hkn
        simp [hkn, hnk]
    · have hk_ne : k ≠ n := by omega
      rw [coeff_polyOfMask_of_ge (1 <<< n) k (not_lt.mp hk20),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' hk_ne)]
  have hxor : (1 <<< n) + 1 = (1 <<< n) ^^^ 1 := by
    rw [Nat.shiftLeft_eq, one_mul]
    refine Nat.eq_of_testBit_eq fun j ↦ ?_
    rw [Nat.testBit_xor]
    cases j with
    | zero =>
      have heven : 2 ^ n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
      rw [Nat.testBit_zero, Nat.testBit_zero]
      have hmod1 : (2 ^ n + 1) % 2 = 1 := by omega
      simp [heven, hmod1]
    | succ m =>
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hdiv : (2 ^ (k + 1) + 1) / 2 = 2 ^ k := by
        rw [pow_succ', Nat.mul_add_div (by decide : 0 < 2)]
        simp
      have hpow2 : 2 ^ (k + 1) / 2 = 2 ^ k := by
        rw [pow_succ', Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      have h1m : Nat.testBit 1 (m + 1) = false :=
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hpow2, h1m, Bool.xor_false]
  rw [hxor, polyOfMask_xor, ← hXn, ← polyOfMask_one]

private lemma gf2ModLoop_spec {d g : ℕ} (hlo : 2 ^ d ≤ g) (hhi : g < 2 ^ (d + 1)) :
    ∀ s r : ℕ, d + s ≤ 20 → r < 2 ^ (d + s) →
      gf2ModLoop d g s r < 2 ^ d ∧
        (polyOfMask g ∣ polyOfMask r → polyOfMask g ∣ polyOfMask (gf2ModLoop d g s r))
  | 0, r, _, hr => ⟨hr, fun h ↦ h⟩
  | k + 1, r, hds, hr => by
    rw [gf2ModLoop_succ]
    set r' := if r.testBit (d + k) then r ^^^ (g <<< k) else r
    have hk20 : k ≤ 20 := by omega
    have hg_sh : g < 2 ^ (20 - k) :=
      lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega))
    have hr'_lt : r' < 2 ^ (d + k) := by
      refine lt_two_pow_of_testBit_eq_false (d + k) r' fun j hj ↦ ?_
      by_cases hbit : r.testBit (d + k)
      · have hr'_eq : r' = r ^^^ (g <<< k) :=
          ite_eq_left_iff.mpr (fun h' ↦ absurd hbit h')
        rw [hr'_eq, Nat.testBit_xor]
        rcases eq_or_lt_of_le hj with rfl | hjgt
        · rw [hbit, Nat.testBit_shiftLeft]
          have hgd : g.testBit d = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
            have hdiv : g / 2 ^ d = 1 :=
              Nat.div_eq_of_lt_le (by simpa using hlo) (by simpa [pow_succ'] using hhi)
            rw [hdiv]
          simp [hgd]
        · have hrj : r.testBit j = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hjgt))
          have hsh_lt : g <<< k < 2 ^ (d + k + 1) := by
            rw [Nat.shiftLeft_eq]
            calc g * 2 ^ k < 2 ^ (d + 1) * 2 ^ k :=
                  Nat.mul_lt_mul_of_pos_right hhi (pow_pos (by decide) k)
              _ = 2 ^ (d + k + 1) := by rw [← pow_add]; ring_nf
          have hgj : (g <<< k).testBit j = false :=
            Nat.testBit_lt_two_pow
              (lt_of_lt_of_le hsh_lt (Nat.pow_le_pow_right (by decide) hjgt))
          rw [hrj, hgj]
          rfl
      · have hr'_eq : r' = r := ite_eq_right_iff.mpr (fun h' ↦ absurd h' hbit)
        rw [hr'_eq]
        rcases eq_or_lt_of_le hj with rfl | hjgt
        · exact Bool.eq_false_iff.mpr hbit
        · exact Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hjgt))
    obtain ⟨ih_lt, ih_dvd⟩ := gf2ModLoop_spec hlo hhi k r' (by omega) hr'_lt
    refine ⟨ih_lt, fun hdvd ↦ ih_dvd ?_⟩
    by_cases hbit : r.testBit (d + k)
    · have hr'_eq : r' = r ^^^ (g <<< k) := ite_eq_left_iff.mpr (fun h' ↦ absurd hbit h')
      rw [hr'_eq, polyOfMask_xor, polyOfMask_shiftLeft hk20 hg_sh]
      exact dvd_add hdvd (dvd_mul_left _ _)
    · have hr'_eq : r' = r := ite_eq_right_iff.mpr (fun h' ↦ absurd h' hbit)
      rw [hr'_eq]
      exact hdvd

lemma gf2Mod_eq_zero_of_dvd {d g r : ℕ} (hd : d < 20)
    (hlo : 2 ^ d ≤ g) (hhi : g < 2 ^ (d + 1)) (hr : r < 2 ^ 20)
    (hdvd : polyOfMask g ∣ polyOfMask r) : gf2Mod d g r = 0 := by
  have h20 : d + (20 - d) = 20 := Nat.add_sub_cancel' (by omega)
  obtain ⟨hfin_lt, hfin_dvd⟩ :=
    gf2ModLoop_spec hlo hhi (20 - d) r (by omega) (by simpa [h20] using hr)
  rw [gf2Mod_def]
  have hdvd_fin := hfin_dvd hdvd
  obtain ⟨hg_mon, hg_deg, _⟩ := polyOfMask_spec hd hlo hhi
  have hg_degree : (polyOfMask g).degree = (d : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hg_mon.ne_zero, hg_deg]
  have hfin_deg : (polyOfMask (gf2ModLoop d g (20 - d) r)).degree < (polyOfMask g).degree := by
    rw [hg_degree]
    exact degree_polyOfMask_lt hfin_lt
  have hzero : polyOfMask (gf2ModLoop d g (20 - d) r) = 0 :=
    Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_fin hfin_deg
  have hfin20 : gf2ModLoop d g (20 - d) r < 2 ^ 20 :=
    lt_of_lt_of_le hfin_lt (Nat.pow_le_pow_right (by decide) (by omega))
  exact polyOfMask_inj_of_lt hfin20 (by decide) (hzero.trans polyOfMask_zero.symm)

lemma forall_Ico_of_checkTree :
    ∀ (d lo : ℕ) (p : ℕ → Bool),
      checkTree d lo p = true → ∀ q ∈ Finset.Ico lo (lo + 2 ^ d), p q = true
  | 0, lo, p, h, q, hq => by
    simp only [Finset.mem_Ico, pow_zero] at hq
    have hql : q = lo := by omega
    subst hql
    exact h
  | d + 1, lo, p, h, q, hq => by
    simp only [checkTree_succ, Bool.and_eq_true] at h
    simp only [Finset.mem_Ico, pow_succ'] at hq
    by_cases hlt : q < lo + 2 ^ d
    · exact forall_Ico_of_checkTree d lo p h.1 q (Finset.mem_Ico.mpr ⟨hq.1, hlt⟩)
    · have hsh : lo + (1 <<< d) = lo + 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
      rw [hsh] at h
      exact forall_Ico_of_checkTree d (lo + 2 ^ d) p h.2 q
        (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

private lemma testBit_sum_range_two_pow :
    ∀ (n : ℕ) (f : ℕ → Bool) (k : ℕ),
      (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0).testBit k =
        decide (k < n ∧ f k = true)
  | 0, _, _ => by simp
  | n + 1, f, k => by
    rw [Finset.sum_range_succ']
    have heven : 2 ∣ ∑ x ∈ Finset.range n, if f (x + 1) then 2 ^ (x + 1) else 0 := by
      refine Finset.dvd_sum fun x _ ↦ ?_
      split_ifs
      · exact ⟨2 ^ x, by rw [pow_succ']⟩
      · exact dvd_zero 2
    obtain ⟨M, hM⟩ := heven
    have hM_eq : M = ∑ x ∈ Finset.range n, if f (x + 1) then 2 ^ x else 0 := by
      have h2 : 2 * M = 2 * ∑ x ∈ Finset.range n, if f (x + 1) then 2 ^ x else 0 := by
        rw [← hM, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hfx : f (x + 1) = true
        · simp [hfx, pow_succ']
        · simp [hfx]
      omega
    cases k with
    | zero =>
      rw [Nat.testBit_zero, hM]
      cases hf0 : f 0 <;> simp
    | succ m =>
      rw [Nat.testBit_succ]
      have hdiv :
          ((∑ x ∈ Finset.range n, if f (x + 1) then 2 ^ (x + 1) else 0) +
            if f 0 then 2 ^ 0 else 0) / 2 = M := by
        rw [hM]
        cases f 0 <;> simp [Nat.mul_add_div (by decide : 0 < 2)]
      rw [hdiv, hM_eq, testBit_sum_range_two_pow n (fun x ↦ f (x + 1)) m]
      simp

private lemma sum_range_ite_two_pow_lt (n : ℕ) (f : ℕ → Bool) :
    (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hle : (if f k then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> simp
    omega

lemma word_to_polyOfMask {n : ℕ} (hn : n ≤ 20) (v : Fin n → ZMod 2) :
    ∃ m < 2 ^ n, TauCeti.codewordToPoly v = polyOfMask m ∧
      hammingNorm v = bitPopcount n m := by
  let f : ℕ → Bool := fun i ↦ if h : i < n then decide (v ⟨i, h⟩ = 1) else false
  let m : ℕ := ∑ i ∈ Finset.range n, if f i then 2 ^ i else 0
  have hm_lt : m < 2 ^ n := sum_range_ite_two_pow_lt n f
  have hm_bit : ∀ k : ℕ, m.testBit k = decide (k < n ∧ f k = true) :=
    testBit_sum_range_two_pow n f
  refine ⟨m, hm_lt, ?_, ?_⟩
  · ext k
    by_cases hk20 : k < 20
    · rw [coeff_polyOfMask m k hk20, hm_bit k]
      by_cases hkn : k < n
      · rw [TauCeti.coeff_codewordToPoly v ⟨k, hkn⟩]
        rcases zmod2_eq_zero_or_one (v ⟨k, hkn⟩) with h0 | h1
        · simp [f, hkn, h0]
        · simp [f, hkn, h1]
      · rw [TauCeti.coeff_codewordToPoly_of_ge v (not_lt.mp hkn)]
        simp [hkn]
    · have hkn : ¬ k < n := by omega
      rw [coeff_polyOfMask_of_ge m k (not_lt.mp hk20),
        TauCeti.coeff_codewordToPoly_of_ge v (not_lt.mp hkn)]
  · rw [hammingNorm, bitPopcount_eq_card_filter]
    refine Finset.card_bij (fun i _ ↦ (i : ℕ))
      (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_filter, Finset.mem_range, hm_bit i.1, decide_eq_true_eq]
      rcases zmod2_eq_zero_or_one (v i) with h0 | h1
      · exact absurd h0 hi
      · exact ⟨i.isLt, i.isLt, by simp [f, i.isLt, h1]⟩
    · simp only [Finset.mem_filter, Finset.mem_range, hm_bit k, decide_eq_true_eq] at hk
      have hvk : v ⟨k, hk.1⟩ = 1 := by simpa [f, hk.1] using hk.2.2
      exact ⟨⟨k, hk.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hvk]⟩, rfl⟩

lemma polyOfMask_lt_pow_deg {f : (ZMod 2)[X]} {d : ℕ} (hd : d ≤ 20)
    (hdeg : f.degree < (d : WithBot ℕ)) :
    ∃ m < 2 ^ d, f = polyOfMask m := by
  let b : ℕ → Bool := fun i ↦ decide (f.coeff i = 1)
  let m : ℕ := ∑ i ∈ Finset.range d, if b i then 2 ^ i else 0
  have hm_lt : m < 2 ^ d := sum_range_ite_two_pow_lt d b
  refine ⟨m, hm_lt, ?_⟩
  have hm_bit : ∀ k : ℕ, m.testBit k = decide (k < d ∧ b k = true) :=
    testBit_sum_range_two_pow d b
  ext k
  by_cases hk20 : k < 20
  · rw [coeff_polyOfMask m k hk20, hm_bit k]
    by_cases hkd : k < d
    · rcases zmod2_eq_zero_or_one (f.coeff k) with h0 | h1
      · simp [b, hkd, h0]
      · simp [b, hkd, h1]
    · have hf0 : f.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt (hdeg.trans_le (Nat.cast_le.mpr (not_lt.mp hkd)))
      simp [hkd, hf0]
  · have hkd : ¬ k < d := by omega
    rw [coeff_polyOfMask_of_ge m k (not_lt.mp hk20),
      Polynomial.coeff_eq_zero_of_degree_lt (hdeg.trans_le (Nat.cast_le.mpr (not_lt.mp hkd)))]

end BinaryMaskArithmetic

end Papers.arxiv_2401_02077
