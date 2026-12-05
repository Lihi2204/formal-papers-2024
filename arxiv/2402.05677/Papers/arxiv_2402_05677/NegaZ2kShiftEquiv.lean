module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_05677.NegaZ2kShift

/-!
# Dyadic Reduction, Lemma `\label{123}`, Theorem `\label{k-shift}`, and Odd-Dimension Obstruction

This module formalizes the dyadic reduction (Lemma `\label{123}`), the full `ℤ_{2^k}`-bent
shift correspondence (Theorem `\label{k-shift}`), the odd-dimension non-existence theorem
(Corollary 3.17), and the `k = 1` odd-dimension existence result from Section 3.2
(lines 903–1013) of Anbar, Kudin, Meidl, Pasalic, and Polujan (`arXiv:2402.05677v1`).

## Main declarations

* `isUnivariateZ2kBent_iff_gbent_and_sub`, `isUnivariateZ2kBent_iff_forall_two_pow_mul_gbent`,
  `isUnivariateZ2kBent_sub_iff_forall_two_pow_mul_gbent`,
  `isNegaZ2kBent_iff_gbent_and_sub_negaShift`, `isNegaZ2kBent_iff_gbent_and_sub`,
  `isNegaZ2kBent_iff_gbent_and_two_pow_mul`: dyadic reduction and Lemma `\label{123}` (lines
  903–944).
* `isNegaZ2kBent_iff_isUnivariateZ2kBent_negaShift`, `isNegaZ2kBent_iff_isUnivariateZ2kBent_shift`:
  Theorem `\label{k-shift}` (lines 976–999).
* `not_isNegaZ2kBent_of_odd`, `isNegaZ2kBent_one_zero`: Corollary 3.17 and `k = 1`
  odd-dimension existence (lines 1008–1013).

## Source correspondence

* Section 3.2, Lemma `\label{123}` (lines 903–944): `isNegaZ2kBent_iff_gbent_and_sub_negaShift`,
  `isNegaZ2kBent_iff_gbent_and_sub`, `isNegaZ2kBent_iff_gbent_and_two_pow_mul`.
* Section 3.2, Theorem `\label{k-shift}` (lines 976–999):
  `isNegaZ2kBent_iff_isUnivariateZ2kBent_negaShift`, `isNegaZ2kBent_iff_isUnivariateZ2kBent_shift`.
* Section 3.2, Corollary 3.17 (lines 1008–1013): `not_isNegaZ2kBent_of_odd`,
  `isNegaZ2kBent_one_zero`.

## Formalization Notes

See `Papers/arxiv_2402_05677/NegaZ2kShiftWitnesses.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_05677

open Finset

/-! ### Private Helpers -/

private lemma zmod2_cases_eqv : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

private lemma ite_eq_left_eqv {α : Type*} (p : Prop) [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

private lemma ite_eq_right_eqv {α : Type*} (p : Prop) [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private lemma neg_one_pow_zmod2_add_eqv (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_cases_eqv a with rfl | rfl <;> rcases zmod2_cases_eqv b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]

private lemma norm_eq_two_rpow_half_iff_sq_eqv (z : ℂ) (n : ℕ) :
    ‖z‖ = (2 : ℝ) ^ ((n : ℝ) / 2) ↔ ‖z‖ ^ 2 = (2 : ℝ) ^ n := by
  have hsq : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hpos : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  exact ⟨fun h ↦ by rw [h, hsq], fun h ↦ by nlinarith [norm_nonneg z, h.trans hsq.symm]⟩

private lemma val_one_zmod_two_pow_eqv {k : ℕ} (hk : 1 ≤ k) : (1 : ZMod (2 ^ k)).val = 1 := by
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]

private lemma zmod_two_pow_one_ne_zero_eqv {k : ℕ} (hk : 1 ≤ k) : (1 : ZMod (2 ^ k)) ≠ 0 :=
  fun h ↦ by
    have hv := congrArg ZMod.val h; rw [val_one_zmod_two_pow_eqv hk, ZMod.val_zero] at hv; omega

private lemma zetaTwoPow_pow_mod (m n : ℕ) :
    zetaTwoPow m ^ n = zetaTwoPow m ^ (n % 2 ^ m) := by
  conv_lhs => rw [← Nat.div_add_mod n (2 ^ m)]
  rw [pow_add, pow_mul, (isPrimitiveRoot_zetaTwoPow m).pow_eq_one, one_pow, one_mul]

private lemma two_mul_two_pow_sub_one_eqv (k : ℕ) :
    (2 : ZMod (2 ^ k)) * (2 ^ (k - 1) : ZMod (2 ^ k)) = 0 := by
  cases k with
  | zero => decide
  | succ k =>
    have hpow : (2 : ZMod (2 ^ (k + 1))) * 2 ^ k = ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) := by
      push_cast; ring
    simp [hpow]

private lemma zmod_eq_mul_div_add_mod_eqv {k : ℕ} (c : ZMod (2 ^ k)) (d : ℕ) :
    c = (d : ZMod (2 ^ k)) * ((c.val / d : ℕ) : ZMod (2 ^ k)) +
      ((c.val % d : ℕ) : ZMod (2 ^ k)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c, ← Nat.div_add_mod c.val d]
  push_cast; ring

/-! ### 1. Dyadic Truncation and Lemma `\label{123}` -/

section TruncBits

private lemma genBoolBitsEquiv_trunc_succ {E : Type*} {m : ℕ}
    (a : Fin (m + 1) → E → ZMod 2) (x : E) :
    ((genBoolBitsEquiv a x).val : ZMod (2 ^ m)) =
      genBoolBitsEquiv (fun j : Fin m ↦ a j.castSucc) x := by
  rw [genBoolBitsEquiv_apply, genBoolBitsEquiv_apply, val_zmodTwoPowFromBits,
    Fin.sum_univ_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_sum, Nat.cast_mul,
    ZMod.natCast_self (2 ^ m), zero_mul, add_zero, zmodTwoPowFromBits_def]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Nat.cast_mul, Nat.cast_pow]

private lemma genBoolBitsEquiv_trunc {E : Type*} {k : ℕ} (hk : 1 ≤ k) (a : Fin k → E → ZMod 2) :
    (fun x ↦ ((genBoolBitsEquiv a x).val : ZMod (2 ^ (k - 1)))) =
      genBoolBitsEquiv (fun j : Fin (k - 1) ↦ a ⟨j.val, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  exact funext fun x ↦ genBoolBitsEquiv_trunc_succ a x

end TruncBits

section Lemma123

variable {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]

private lemma univariateGenHadamard_norm_eq_iff_one_of_isUnit {k : ℕ} (g : E → ZMod (2 ^ k))
    {c : ZMod (2 ^ k)} (hc : IsUnit c) (u : E) :
    ‖univariateGenHadamard g c u‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) ↔
      ‖univariateGenHadamard g 1 u‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) := by
  let _ := Fintype.ofFinite E
  have hsum : ∀ d : ZMod (2 ^ k),
      univariateGenHadamard g d u =
        ∑ x : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * x)).val * ZMod.stdAddChar (d * g x) :=
    fun d ↦ by
      rw [univariateGenHadamard_eq_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [zetaTwoPow_pow_val_mul_val_eq_stdAddChar, mul_comm]
  rw [norm_eq_two_rpow_half_iff_sq_eqv, norm_eq_two_rpow_half_iff_sq_eqv, hsum c, hsum 1]
  simp_rw [one_mul]
  rw [show (2 : ℝ) ^ Module.finrank (ZMod 2) E = ((2 ^ Module.finrank (ZMod 2) E : ℕ) : ℝ) by
      push_cast; rfl]
  exact norm_sq_sum_neg_one_pow_mul_stdAddChar_mul_unit_iff
    (fun x : E ↦ Algebra.trace (ZMod 2) E (u * x)) g hc

private lemma isUnit_of_val_mod_two_eq_one {k : ℕ} (hk : 1 ≤ k) {c : ZMod (2 ^ k)}
    (hc : c.val % 2 = 1) : IsUnit c := by
  rw [← ZMod.natCast_zmod_val c]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (by omega)).mpr (by omega)

private lemma four_mul_two_pow_sub_two {k : ℕ} (hk : 2 ≤ k) :
    (4 : ZMod (2 ^ k)) * (2 ^ (k - 2) : ZMod (2 ^ k)) = 0 := by
  rw [show (4 : ZMod (2 ^ k)) * (2 ^ (k - 2) : ZMod (2 ^ k)) = ((2 ^ k : ℕ) : ZMod (2 ^ k)) by
    rw [show k = (k - 2) + 2 by omega, pow_add]; push_cast; ring, ZMod.natCast_self]

private lemma odd_mul_two_pow_sub_one {k : ℕ} {c : ZMod (2 ^ k)} (hc : c.val % 2 = 1) :
    c * (2 ^ (k - 1) : ZMod (2 ^ k)) = (2 ^ (k - 1) : ZMod (2 ^ k)) := by
  rw [show c = 2 * ((c.val / 2 : ℕ) : ZMod (2 ^ k)) + 1 by
    simpa [hc] using zmod_eq_mul_div_add_mod_eqv c 2]
  linear_combination ((c.val / 2 : ℕ) : ZMod (2 ^ k)) * two_mul_two_pow_sub_one_eqv k

private lemma mod_four_one_mul_two_pow_sub_two {k : ℕ} (hk : 2 ≤ k) {c : ZMod (2 ^ k)}
    (hc : c.val % 4 = 1) :
    c * (2 ^ (k - 2) : ZMod (2 ^ k)) = (2 ^ (k - 2) : ZMod (2 ^ k)) := by
  rw [show c = 4 * ((c.val / 4 : ℕ) : ZMod (2 ^ k)) + 1 by
    simpa [hc] using zmod_eq_mul_div_add_mod_eqv c 4]
  linear_combination ((c.val / 4 : ℕ) : ZMod (2 ^ k)) * four_mul_two_pow_sub_two hk

private lemma mod_four_three_mul_two_pow_sub_two {k : ℕ} (hk : 2 ≤ k) {c : ZMod (2 ^ k)}
    (hc : c.val % 4 = 3) :
    c * (2 ^ (k - 2) : ZMod (2 ^ k)) =
      (2 ^ (k - 2) : ZMod (2 ^ k)) + (2 ^ (k - 1) : ZMod (2 ^ k)) := by
  rw [show c = 4 * ((c.val / 4 : ℕ) : ZMod (2 ^ k)) + 3 by
    simpa [hc] using zmod_eq_mul_div_add_mod_eqv c 4]
  have h2pow : (2 : ZMod (2 ^ k)) * (2 ^ (k - 2) : ZMod (2 ^ k)) =
      (2 ^ (k - 1) : ZMod (2 ^ k)) := by rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  linear_combination ((c.val / 4 : ℕ) : ZMod (2 ^ k)) * four_mul_two_pow_sub_two hk + h2pow

private lemma negaZ2kTransform_of_mod_four_eq_one {k : ℕ} (hk : 2 ≤ k)
    (f : E → ZMod (2 ^ k)) {c : ZMod (2 ^ k)} (hc : c.val % 4 = 1) (u : E) :
    negaZ2kTransform f c u = univariateGenHadamard (negaShift f) c u :=
  negaZ2kTransform_of_odd_shift hk f (negaShift f) (by omega) (fun x ↦ by
    rw [negaShift_apply, mul_add, mul_add, ← mul_assoc, ← mul_assoc,
      mod_four_one_mul_two_pow_sub_two hk hc, odd_mul_two_pow_sub_one (by omega)]) u

private lemma negaZ2kTransform_of_mod_four_eq_three {k : ℕ} (hk : 2 ≤ k)
    (f : E → ZMod (2 ^ k)) {c : ZMod (2 ^ k)} (hc : c.val % 4 = 3) (u : E) :
    negaZ2kTransform f c u =
      univariateGenHadamard
        (fun x ↦ negaShift f x +
          (2 ^ (k - 1) : ZMod (2 ^ k)) * ((Algebra.trace (ZMod 2) E x).val : ZMod (2 ^ k)))
        c u :=
  negaZ2kTransform_of_odd_shift hk f _ (by omega) (fun x ↦ by
    rw [negaShift_apply, mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      mod_four_three_mul_two_pow_sub_two hk hc, odd_mul_two_pow_sub_one (by omega)]
    linear_combination ((Algebra.trace (ZMod 2) E x).val : ZMod (2 ^ k)) *
      two_mul_two_pow_sub_one_eqv k) u

private lemma negaZ2kTransform_of_even {k : ℕ} (f : E → ZMod (2 ^ k)) {c : ZMod (2 ^ k)}
    (hc : c.val % 2 = 0) (u : E) :
    negaZ2kTransform f c u = univariateGenHadamard f c u := by
  let _ := Fintype.ofFinite E
  rw [negaZ2kTransform_eq_sum, univariateGenHadamard_eq_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [sigmaZMod_of_even hc, add_zero, ite_eq_right_eqv _ (by omega), pow_zero, mul_one, mul_comm]

private lemma univariateGenHadamard_two_mul_cast {k : ℕ} (hk : 1 ≤ k) (f : E → ZMod (2 ^ k))
    (c' : ZMod (2 ^ (k - 1))) (u : E) :
    univariateGenHadamard f ((2 * c'.val : ℕ) : ZMod (2 ^ k)) u =
      univariateGenHadamard (fun x ↦ ((f x).val : ZMod (2 ^ (k - 1)))) c' u := by
  let _ := Fintype.ofFinite E
  have hlt : 2 * c'.val < 2 ^ k := by
    have := c'.val_lt
    calc 2 * c'.val < 2 * 2 ^ (k - 1) := by omega
      _ = 2 ^ k := by rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hzeta : zetaTwoPow k ^ 2 = zetaTwoPow (k - 1) := by
    simpa using zetaTwoPow_pow_two_pow (j := 1) (k := k) hk
  rw [univariateGenHadamard_eq_sum, univariateGenHadamard_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  rw [ZMod.val_natCast_of_lt hlt, mul_assoc, pow_mul, hzeta]
  conv_lhs => rw [zetaTwoPow_pow_mod]
  conv_rhs => rw [ZMod.val_natCast, zetaTwoPow_pow_mod]
  rw [Nat.mul_mod c'.val ((f x).val % 2 ^ (k - 1)), Nat.mod_mod, ← Nat.mul_mod]

private lemma univariateGenHadamard_two_pow_succ_one {k j : ℕ} (hk : 1 ≤ k)
    (f : E → ZMod (2 ^ (k + 1))) (u : E) :
    univariateGenHadamard (fun x ↦ (2 ^ (j + 1) : ZMod (2 ^ (k + 1))) * f x) 1 u =
      univariateGenHadamard
        (fun x ↦ (2 ^ j : ZMod (2 ^ k)) * ((f x).val : ZMod (2 ^ k))) 1 u := by
  let _ := Fintype.ofFinite E
  have hzeta : zetaTwoPow (k + 1) ^ 2 = zetaTwoPow k := by
    simpa using zetaTwoPow_pow_two_pow (j := 1) (k := k + 1) (by omega)
  rw [univariateGenHadamard_eq_sum, univariateGenHadamard_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  rw [zetaTwoPow_pow_val_mul_val_eq_stdAddChar, zetaTwoPow_pow_val_mul_val_eq_stdAddChar,
    one_mul, one_mul,
    show (2 ^ (j + 1) : ZMod (2 ^ (k + 1))) * f x =
        ((2 * (2 ^ j * (f x).val) : ℕ) : ZMod (2 ^ (k + 1))) by
      conv_lhs => rw [← ZMod.natCast_zmod_val (f x)]
      push_cast; ring,
    show (2 ^ j : ZMod (2 ^ k)) * ((f x).val : ZMod (2 ^ k)) =
        ((2 ^ j * (f x).val : ℕ) : ZMod (2 ^ k)) by push_cast; rfl,
    ← zetaTwoPow_pow_eq_stdAddChar_natCast, ← zetaTwoPow_pow_eq_stdAddChar_natCast,
    pow_mul, hzeta]

private lemma even_zmod_iff_exists_two_mul {k : ℕ} (hk : 1 ≤ k) (c : ZMod (2 ^ k)) :
    (c ≠ 0 ∧ c.val % 2 = 0) ↔
      ∃ c' : ZMod (2 ^ (k - 1)), c' ≠ 0 ∧ c = ((2 * c'.val : ℕ) : ZMod (2 ^ k)) := by
  have hk_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
  refine ⟨fun ⟨hc, hceven⟩ ↦ ?_, fun ⟨c', hc', hc_eq⟩ ↦ ?_⟩
  · let c' : ZMod (2 ^ (k - 1)) := ((c.val / 2 : ℕ) : ZMod (2 ^ (k - 1)))
    have hc'_val : c'.val = c.val / 2 :=
      ZMod.val_natCast_of_lt (by have := c.val_lt; omega)
    refine ⟨c', fun h0 ↦ hc ((ZMod.val_eq_zero c).mp (by rw [h0, ZMod.val_zero] at hc'_val; omega)),
      ?_⟩
    rw [hc'_val, show 2 * (c.val / 2) = c.val by omega, ZMod.natCast_zmod_val]
  · have hc_val : c.val = 2 * c'.val := by
      rw [hc_eq, ZMod.val_natCast_of_lt (by have := c'.val_lt; omega)]
    exact ⟨fun h0 ↦ hc' ((ZMod.val_eq_zero c').mp (by rw [h0, ZMod.val_zero] at hc_val; omega)),
      by omega⟩

/-- For `1 ≤ k`, `f : E → ZMod (2 ^ k)` is univariate `ℤ_{2^k}`-bent if and only if `f` is
univariate `gbent` and its modulo-`2^{k - 1}` truncation `x ↦ ((f x).val : ZMod (2 ^ (k - 1)))`
is univariate `ℤ_{2^{k - 1}}`-bent. -/
theorem isUnivariateZ2kBent_iff_gbent_and_sub {k : ℕ} (hk : 1 ≤ k) (f : E → ZMod (2 ^ k)) :
    IsUnivariateZ2kBent f ↔
      IsUnivariateGbent f ∧
        IsUnivariateZ2kBent (k := k - 1) (fun x ↦ ((f x).val : ZMod (2 ^ (k - 1)))) := by
  rw [isUnivariateZ2kBent_iff, isUnivariateGbent_iff, isUnivariateZ2kBent_iff]
  refine ⟨fun h ↦ ⟨fun u ↦ h 1 (zmod_two_pow_one_ne_zero_eqv hk) u, fun c' hc' u ↦ ?_⟩,
    fun ⟨hgb, hsub⟩ c hc u ↦ ?_⟩
  · rw [← univariateGenHadamard_two_mul_cast hk f c' u]
    exact h _ ((even_zmod_iff_exists_two_mul hk _).mpr ⟨c', hc', rfl⟩).1 u
  · rcases Nat.mod_two_eq_zero_or_one c.val with hceven | hcodd
    · obtain ⟨c', hc', hc_eq⟩ := (even_zmod_iff_exists_two_mul hk c).mp ⟨hc, hceven⟩
      rw [hc_eq, univariateGenHadamard_two_mul_cast hk f c' u]
      exact hsub c' hc' u
    · exact (univariateGenHadamard_norm_eq_iff_one_of_isUnit f
        (isUnit_of_val_mod_two_eq_one hk hcodd) u).mpr (hgb u)

/-- For `1 ≤ k`, `f : E → ZMod (2 ^ k)` is univariate `ℤ_{2^k}`-bent if and only if
`2 ^ j * f` is univariate `gbent` for every `j < k`. -/
theorem isUnivariateZ2kBent_iff_forall_two_pow_mul_gbent {k : ℕ} (hk : 1 ≤ k)
    (f : E → ZMod (2 ^ k)) :
    IsUnivariateZ2kBent f ↔
      ∀ j : ℕ, j < k → IsUnivariateGbent (fun x ↦ (2 ^ j : ZMod (2 ^ k)) * f x) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; rw [isUnivariateZ2kBent_iff]; simp_rw [isUnivariateGbent_iff]
      refine ⟨fun h j hj ↦ ?_, fun h c hc u ↦ ?_⟩
      · have hj0 : j = 0 := by omega
        subst hj0; simpa using fun u ↦ h 1 (by decide) u
      · have hc1 : c = 1 := (zmod2_cases_eqv c).resolve_left hc
        subst hc1; simpa using h 0 (by omega) u
    · have hm1 : 1 ≤ m := by omega
      rw [isUnivariateZ2kBent_iff_gbent_and_sub (by omega), Nat.add_sub_cancel, ih hm1]
      refine ⟨fun ⟨hgb, hsub⟩ j hj ↦ ?_, fun h ↦ ⟨by simpa using h 0 (by omega), fun j hj ↦ ?_⟩⟩
      · rcases j with _ | j
        · simpa using hgb
        · rw [isUnivariateGbent_iff]
          intro u
          rw [univariateGenHadamard_two_pow_succ_one hm1]
          exact isUnivariateGbent_iff.mp (hsub j (by omega)) u
      · rw [isUnivariateGbent_iff]
        intro u
        rw [← univariateGenHadamard_two_pow_succ_one hm1]
        exact isUnivariateGbent_iff.mp (h (j + 1) (by omega)) u

/-- For `1 ≤ k`, `x ↦ ((f x).val : ZMod (2 ^ (k - 1)))` is univariate `ℤ_{2^{k - 1}}`-bent if and
only if `2 ^ j * f` is univariate `gbent` for all `1 ≤ j < k`. -/
theorem isUnivariateZ2kBent_sub_iff_forall_two_pow_mul_gbent {k : ℕ} (hk : 1 ≤ k)
    (f : E → ZMod (2 ^ k)) :
    IsUnivariateZ2kBent (k := k - 1) (fun x ↦ ((f x).val : ZMod (2 ^ (k - 1)))) ↔
      ∀ j : ℕ, 1 ≤ j → j < k → IsUnivariateGbent (fun x ↦ (2 ^ j : ZMod (2 ^ k)) * f x) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [Nat.add_sub_cancel]
  by_cases hm : m = 0
  · subst hm; rw [isUnivariateZ2kBent_iff]
    exact ⟨fun _ j hj1 hj2 ↦ by omega,
      fun _ c hc ↦ False.elim (hc ((ZMod.val_eq_zero c).mp (by have := c.val_lt; omega)))⟩
  · have hm1 : 1 ≤ m := by omega
    rw [isUnivariateZ2kBent_iff_forall_two_pow_mul_gbent hm1]
    refine ⟨fun h j hj1 hj2 ↦ ?_, fun h j hj ↦ ?_⟩
    · obtain ⟨j', rfl⟩ : ∃ j' : ℕ, j = j' + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
      rw [isUnivariateGbent_iff]
      intro u
      rw [univariateGenHadamard_two_pow_succ_one hm1]
      exact isUnivariateGbent_iff.mp (h j' (by omega)) u
    · rw [isUnivariateGbent_iff]
      intro u
      rw [← univariateGenHadamard_two_pow_succ_one hm1]
      exact isUnivariateGbent_iff.mp (h (j + 1) (by omega) (by omega)) u

/-- **Lemma `\label{123}` (coordinate-free form)**: for `2 ≤ k`, `f : E → ZMod (2 ^ k)` is
nega-`ℤ_{2^k}`-bent if and only if `negaShift f` is `gbent`, `negaShift f + 2^{k-1} Tr` is `gbent`,
and `x ↦ ((f x).val : ZMod (2 ^ (k - 1)))` is `ℤ_{2^{k - 1}}`-bent. -/
theorem isNegaZ2kBent_iff_gbent_and_sub_negaShift {k : ℕ} (hk : 2 ≤ k)
    (f : E → ZMod (2 ^ k)) :
    IsNegaZ2kBent f ↔
      IsUnivariateGbent (negaShift f) ∧
        IsUnivariateGbent
          (fun x ↦ negaShift f x +
            (2 ^ (k - 1) : ZMod (2 ^ k)) * ((Algebra.trace (ZMod 2) E x).val : ZMod (2 ^ k))) ∧
        IsUnivariateZ2kBent (k := k - 1) (fun x ↦ ((f x).val : ZMod (2 ^ (k - 1)))) := by
  have h1_mod4 : (1 : ZMod (2 ^ k)).val % 4 = 1 := by rw [val_one_zmod_two_pow_eqv (by omega)]
  have h3_val : (3 : ZMod (2 ^ k)).val = 3 := ZMod.val_natCast_of_lt
    (lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk))
  have h3_ne : (3 : ZMod (2 ^ k)) ≠ 0 := fun h0 ↦ by
    have hv := congrArg ZMod.val h0; rw [h3_val, ZMod.val_zero] at hv; omega
  have h3_unit : IsUnit (3 : ZMod (2 ^ k)) :=
    isUnit_of_val_mod_two_eq_one (by omega) (by rw [h3_val])
  rw [isNegaZ2kBent_iff]
  refine ⟨fun hf ↦ ⟨isUnivariateGbent_iff.mpr fun u ↦ ?_, isUnivariateGbent_iff.mpr fun u ↦ ?_,
      isUnivariateZ2kBent_iff.mpr fun c' hc' u ↦ ?_⟩, fun ⟨hg, hh, hsub⟩ u c hc ↦ ?_⟩
  · rw [← negaZ2kTransform_of_mod_four_eq_one hk f h1_mod4 u]
    exact hf u 1 (zmod_two_pow_one_ne_zero_eqv (by omega))
  · have h3 := hf u 3 h3_ne
    rw [negaZ2kTransform_of_mod_four_eq_three hk f (by rw [h3_val]) u] at h3
    exact (univariateGenHadamard_norm_eq_iff_one_of_isUnit _ h3_unit u).mp h3
  · rw [← univariateGenHadamard_two_mul_cast (by omega) f c' u]
    have h2 := (even_zmod_iff_exists_two_mul (by omega : 1 ≤ k) _).mpr ⟨c', hc', rfl⟩
    rw [← negaZ2kTransform_of_even f h2.2 u]; exact hf u _ h2.1
  · rcases Nat.mod_two_eq_zero_or_one c.val with hceven | hcodd
    · obtain ⟨c', hc', hc_eq⟩ :=
        (even_zmod_iff_exists_two_mul (by omega : 1 ≤ k) c).mp ⟨hc, hceven⟩
      rw [negaZ2kTransform_of_even f hceven u, hc_eq,
        univariateGenHadamard_two_mul_cast (by omega) f c' u]
      exact isUnivariateZ2kBent_iff.mp hsub c' hc' u
    · have hc_unit := isUnit_of_val_mod_two_eq_one (by omega) hcodd
      rcases (by omega : c.val % 4 = 1 ∨ c.val % 4 = 3) with h41 | h43
      · rw [negaZ2kTransform_of_mod_four_eq_one hk f h41 u,
          univariateGenHadamard_norm_eq_iff_one_of_isUnit _ hc_unit u]
        exact isUnivariateGbent_iff.mp hg u
      · rw [negaZ2kTransform_of_mod_four_eq_three hk f h43 u,
          univariateGenHadamard_norm_eq_iff_one_of_isUnit _ hc_unit u]
        exact isUnivariateGbent_iff.mp hh u

/-- **Lemma `\label{123}` (base-`2` bit-expansion form with `(3')`, lines 903–916)**: for
`2 ≤ k` and `a : Fin k → E → ZMod 2`, `genBoolBitsEquiv a` is nega-`ℤ_{2^k}`-bent if and only if
`genBoolBitsEquiv (negaShiftBits a)` is `gbent`, `genBoolBitsEquiv (negaShiftTopTraceBits a)` is
`gbent`, and `genBoolBitsEquiv (fun j : Fin (k - 1) ↦ a ⟨j.val, by omega⟩)` is
`ℤ_{2^{k - 1}}`-bent. -/
theorem isNegaZ2kBent_iff_gbent_and_sub {k : ℕ} (hk : 2 ≤ k) (a : Fin k → E → ZMod 2) :
    IsNegaZ2kBent (genBoolBitsEquiv a) ↔
      IsUnivariateGbent (genBoolBitsEquiv (negaShiftBits a)) ∧
        IsUnivariateGbent (genBoolBitsEquiv (negaShiftTopTraceBits a)) ∧
        IsUnivariateZ2kBent (k := k - 1)
          (genBoolBitsEquiv (fun j : Fin (k - 1) ↦ a ⟨j.val, by omega⟩)) := by
  rw [isNegaZ2kBent_iff_gbent_and_sub_negaShift hk, genBoolBitsEquiv_negaShiftBits hk,
    ← genBoolBitsEquiv_trunc (by omega),
    show (fun x ↦ negaShift (genBoolBitsEquiv a) x +
      (2 ^ (k - 1) : ZMod (2 ^ k)) * ((Algebra.trace (ZMod 2) E x).val : ZMod (2 ^ k))) =
      genBoolBitsEquiv (negaShiftTopTraceBits a) from
        funext fun x ↦ (genBoolBitsEquiv_negaShiftTopTraceBits hk a x).symm]

/-- **Lemma `\label{123}` (dyadic multiple form `(3)`, lines 903–913)**: for `2 ≤ k` and
`a : Fin k → E → ZMod 2`, `genBoolBitsEquiv a` is nega-`ℤ_{2^k}`-bent if and only if
`genBoolBitsEquiv (negaShiftBits a)` is `gbent`, `genBoolBitsEquiv (negaShiftTopTraceBits a)` is
`gbent`, and `2 ^ j * genBoolBitsEquiv a` is `gbent` for all `1 ≤ j < k`. -/
theorem isNegaZ2kBent_iff_gbent_and_two_pow_mul {k : ℕ} (hk : 2 ≤ k)
    (a : Fin k → E → ZMod 2) :
    IsNegaZ2kBent (genBoolBitsEquiv a) ↔
      IsUnivariateGbent (genBoolBitsEquiv (negaShiftBits a)) ∧
        IsUnivariateGbent (genBoolBitsEquiv (negaShiftTopTraceBits a)) ∧
        ∀ j : ℕ, 1 ≤ j → j < k →
          IsUnivariateGbent (fun x ↦ (2 ^ j : ZMod (2 ^ k)) * genBoolBitsEquiv a x) := by
  rw [isNegaZ2kBent_iff_gbent_and_sub hk, ← genBoolBitsEquiv_trunc (by omega),
    isUnivariateZ2kBent_sub_iff_forall_two_pow_mul_gbent (by omega)]

end Lemma123

/-! ### 2. Theorem `\label{k-shift}` -/

section TruncNegaShift

variable {E : Type*} [Field E] [Algebra (ZMod 2) E]

private lemma trunc_negaShift {k : ℕ} (hk : 2 ≤ k) (f : E → ZMod (2 ^ k)) (x : E) :
    ((negaShift f x).val : ZMod (2 ^ (k - 1))) =
      ((f x).val : ZMod (2 ^ (k - 1))) +
        (2 ^ ((k - 1) - 1) : ZMod (2 ^ (k - 1))) *
          ((Algebra.trace (ZMod 2) E x).val : ZMod (2 ^ (k - 1))) := by
  let φ : ZMod (2 ^ k) →+* ZMod (2 ^ (k - 1)) :=
    ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le k 1)) (ZMod (2 ^ (k - 1)))
  have hφ_val : ∀ z : ZMod (2 ^ k), φ z = (z.val : ZMod (2 ^ (k - 1))) := fun z ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]; exact map_natCast φ z.val
  have hφ_pow : ∀ m : ℕ, φ (2 ^ m) = 2 ^ m := fun m ↦ by
    rw [show (2 ^ m : ZMod (2 ^ k)) = ((2 ^ m : ℕ) : ZMod (2 ^ k)) by push_cast; rfl, map_natCast]
    push_cast; rfl
  rw [← hφ_val, ← hφ_val, negaShift_apply, map_add, map_add, map_mul, map_mul, hφ_pow, hφ_pow,
    show (2 ^ (k - 1) : ZMod (2 ^ (k - 1))) = ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ (k - 1))) by
      push_cast; rfl, ZMod.natCast_self, zero_mul, add_zero, map_natCast,
    show k - 2 = (k - 1) - 1 by omega]

end TruncNegaShift

section TheoremKShift

variable {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]

/-- **Theorem `\label{k-shift}` (coordinate-free form)**: for `2 ≤ k`, `f : E → ZMod (2 ^ k)` is
nega-`ℤ_{2^k}`-bent if and only if `negaShift f` is univariate `ℤ_{2^k}`-bent. -/
theorem isNegaZ2kBent_iff_isUnivariateZ2kBent_negaShift {k : ℕ} (hk : 2 ≤ k)
    (f : E → ZMod (2 ^ k)) :
    IsNegaZ2kBent f ↔ IsUnivariateZ2kBent (negaShift f) := by
  have htr_sub :
      IsUnivariateZ2kBent (k := k - 1) (fun x ↦ ((negaShift f x).val : ZMod (2 ^ (k - 1)))) ↔
        IsUnivariateZ2kBent (k := k - 1) (fun x ↦ ((f x).val : ZMod (2 ^ (k - 1)))) := by
    rw [funext (trunc_negaShift hk f), isUnivariateZ2kBent_add_top_trace_iff]
  rw [isNegaZ2kBent_iff_gbent_and_sub_negaShift hk,
    isUnivariateGbent_add_top_trace_iff (by omega), ← htr_sub]
  conv_rhs => rw [isUnivariateZ2kBent_iff_gbent_and_sub (by omega)]
  tauto

/-- **Theorem `\label{k-shift}` (base-`2` bit-expansion form, lines 976–999)**: for `2 ≤ k` and
`a : Fin k → E → ZMod 2`, `genBoolBitsEquiv a` is nega-`ℤ_{2^k}`-bent if and only if
`genBoolBitsEquiv (negaShiftBits a)` is univariate `ℤ_{2^k}`-bent. -/
theorem isNegaZ2kBent_iff_isUnivariateZ2kBent_shift {k : ℕ} (hk : 2 ≤ k)
    (a : Fin k → E → ZMod 2) :
    IsNegaZ2kBent (genBoolBitsEquiv a) ↔
      IsUnivariateZ2kBent (genBoolBitsEquiv (negaShiftBits a)) := by
  rw [isNegaZ2kBent_iff_isUnivariateZ2kBent_negaShift hk, genBoolBitsEquiv_negaShiftBits hk]

end TheoremKShift

/-! ### 3. Corollary 3.17 and `k = 1` Odd-Dimension Contrast -/

section OddDimension

/-- **Corollary 3.17 (lines 1008–1011)**: for `2 ≤ k` and odd `[E : 𝔽₂]`, no nega-`ℤ_{2^k}`-bent
function `f : E → ZMod (2 ^ k)` exists. -/
theorem not_isNegaZ2kBent_of_odd {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ}
    (hk : 2 ≤ k) (hn : Odd (Module.finrank (ZMod 2) E)) (f : E → ZMod (2 ^ k)) :
    ¬ IsNegaZ2kBent f := by
  intro hf
  have hsub := ((isNegaZ2kBent_iff_gbent_and_sub_negaShift hk f).mp hf).2.2
  rw [isUnivariateZ2kBent_iff] at hsub
  let c : ZMod (2 ^ (k - 1)) := (2 ^ (k - 2) : ZMod (2 ^ (k - 1)))
  have hc_ne : c ≠ 0 := by
    simpa [c, show (k - 1) - 1 = k - 2 by omega] using
      two_pow_sub_one_zmod_ne_zero (by omega : 1 ≤ k - 1)
  have hc_val : c.val = 2 ^ (k - 2) := by
    rw [show c = ((2 ^ (k - 2) : ℕ) : ZMod (2 ^ (k - 1))) by push_cast; rfl,
      ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega))]
  let a₀ : E → ZMod 2 := fun x ↦ zmodTwoPowBit (f x) ⟨0, by omega⟩
  have ha₀_bent : IsUnivariateBent a₀ := by
    let _ := Fintype.ofFinite E
    rw [isUnivariateBent_iff]; intro u
    have hu := hsub c hc_ne u
    have hsum : univariateGenHadamard (fun x ↦ ((f x).val : ZMod (2 ^ (k - 1)))) c u =
        univariateWalsh a₀ u := by
      rw [univariateGenHadamard_eq_sum, univariateWalsh_eq_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hk1 : 2 ^ (k - 1) = 2 ^ (k - 2) * 2 := by
        rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
      have hmod : (c.val * ((f x).val : ZMod (2 ^ (k - 1))).val) % 2 ^ (k - 1) =
          2 ^ (k - 2) * (a₀ x).val := by
        conv_lhs => rw [hc_val, ZMod.val_natCast, hk1]
        rw [Nat.mul_mod_mul_left, Nat.mod_mod_of_dvd _ (dvd_mul_left 2 (2 ^ (k - 2)))]
        dsimp only [a₀]
        rw [val_zmodTwoPowBit, pow_zero, Nat.div_one]
      have hpow_half : zetaTwoPow (k - 1) ^ (2 ^ (k - 2)) = -1 := by
        simpa [show (k - 1) - 1 = k - 2 by omega] using
          zetaTwoPow_pow_half (k := k - 1) (by omega)
      rw [zetaTwoPow_pow_mod, hmod, pow_mul, hpow_half, ← neg_one_pow_zmod2_add_eqv]
    rwa [hsum] at hu
  exact (Nat.not_even_iff_odd.mpr hn) ha₀_bent.even

/-- **Remark (lines 1012–1013)**: at `k = 1`, the zero function `0 : E → ZMod 2` is
nega-`ℤ_{2^1}`-bent on every finite extension `E` of `𝔽₂` (regardless of the parity of
`[E : 𝔽₂]`). -/
theorem isNegaZ2kBent_one_zero {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] :
    IsNegaZ2kBent (k := 1) (0 : E → ZMod 2) := by
  rw [isNegaZ2kBent_iff_isBalanced_negaModifiedDeriv]
  intro z hz
  rw [show negaModifiedDeriv (k := 1) (0 : E → ZMod 2) z =
      fun x ↦ Algebra.trace (ZMod 2) E (z * x) from funext fun x ↦ by simp]
  let φ : E →+ ZMod 2 :=
    { toFun := fun x ↦ Algebra.trace (ZMod 2) E (z * x)
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [mul_add, map_add] }
  exact isBalanced_of_surjective_addMonoidHom (φ := φ) fun t ↦ by
    rcases zmod2_cases_eqv t with rfl | rfl
    · exact ⟨0, by simp [φ]⟩
    · obtain ⟨a, ha⟩ := exists_trace_eq_one E
      exact ⟨z⁻¹ * a, by simp [φ, ← mul_assoc, mul_inv_cancel₀ hz, ha]⟩

end OddDimension

end Papers.arxiv_2402_05677
