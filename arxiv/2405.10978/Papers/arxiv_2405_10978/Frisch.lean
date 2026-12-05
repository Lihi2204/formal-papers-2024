module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke and Robert Frontczak,
   "Some notes on an identity of Frisch", arXiv:2405.10978v1, https://arxiv.org/abs/2405.10978v1.
   Original paper copyright (c) 2024 Kunle Adegoke and Robert Frontczak, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexGammaBinomial
public import PaperLib.NumberTheory.Harmonic.ComplexHarmonic

import PaperLib.Combinatorics.Enumerative.BinomialTransform

/-!
# Frisch's Identity and Complex Harmonic-Binomial Sums (`arXiv:2405.10978v1`)

This module formalizes Frisch's complex binomial identity and its parameter-derivative
consequences with respect to both upper and lower arguments
(`main.tex`, Preliminaries and Results through the lower-parameter
derivative identities).

Starting from the multiplicative and normalized forms of Frisch's identity for
`b, c, b - c ∈ ℂ \ ℤ⁻` (written directly as `∀ m : ℕ, x + 1 ≠ -(m : ℂ)`), we establish open
domains of regularity, compute derivatives of reciprocal generalized binomial coefficients via
`Complex.digamma`, differentiate Frisch's identity with respect to `b` and `c` using
`HasDerivAt.congr_of_eventuallyEq`, invert via positive-index bounded binomial inversion
(`Combinatorics.sum_Icc_neg_one_pow_choose_eq`), and specialize to integer and rational
harmonic-number sums.

## Main declarations

- **Frisch's identity**: `frisch_identity_mul`, `frisch_identity`,
  `frisch_identity_of_ne_zero`.
- **Regularity domains and reciprocal-binomial derivatives**:
  `isOpen_forall_add_one_and_sub_add_one_ne_neg_nat`,
  `isOpen_forall_add_one_and_const_sub_add_one_ne_neg_nat`,
  `hasDerivAt_inv_gammaChoose_add_left`, `hasDerivAt_inv_gammaChoose_nat_add_left`,
  `hasDerivAt_inv_gammaChoose_add_right`.
- **Upper-parameter differentiation and inverse transforms**:
  `frisch_deriv_b`, `frisch_deriv_b_inv`, `frisch_deriv_b_nat`, `frisch_deriv_b_nat_inv`.
- **Quadratic-denominator specializations**:
  `sum_neg_one_pow_choose_div_add_sq`, `sum_neg_one_pow_choose_div_add_one_sq`,
  `sum_neg_one_pow_choose_div_add_one_sq_rat`.
- **Lower-parameter differentiation and harmonic-number binomial transforms**:
  `frisch_deriv_c`, `sum_neg_one_pow_succ_choose_mul_harmonicNumber_add`,
  `sum_neg_one_pow_choose_mul_harmonic`, `sum_neg_one_pow_choose_mul_harmonic_rat`.

## Source correspondence

- `main.tex` (all declarations in
  `namespace Papers.arxiv_2405_10978`):
  - Section 1, equation `\label{Id_Frisch}` (lines 139–144): `frisch_identity_mul`,
    `frisch_identity`, `frisch_identity_of_ne_zero`.
  - Section 2, derivative formulas `\label{eq.u72pdmn}` and `\label{eq.lilpf1k}` (lines 176–182):
    `hasDerivAt_inv_gammaChoose_add_left`, `hasDerivAt_inv_gammaChoose_nat_add_left`.
  - Section 2, `\label{thm1}` (`\label{main_id1}`, lines 153–185): `frisch_deriv_b`,
    `frisch_deriv_b_inv`,
    `frisch_deriv_b_nat`, `frisch_deriv_b_nat_inv`.
  - Section 2, Corollary (`\label{cor_id1}`, lines 187–204):
    `sum_neg_one_pow_choose_div_add_sq`, `sum_neg_one_pow_choose_div_add_one_sq`,
    `sum_neg_one_pow_choose_div_add_one_sq_rat`.
  - Section 2, `\label{thm2}` (`\label{main_id2}`, lines 206–228):
    `hasDerivAt_inv_gammaChoose_add_right`, `frisch_deriv_c`,
    `sum_neg_one_pow_succ_choose_mul_harmonicNumber_add`, `sum_neg_one_pow_choose_mul_harmonic`,
    `sum_neg_one_pow_choose_mul_harmonic_rat`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2405_10978

open Complex PaperLib

/-! ### Private pole-avoidance and algebraic helpers -/

private lemma add_natCast_add_one_ne_neg_nat {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ))
    (k : ℕ) : ∀ m : ℕ, x + k + 1 ≠ -(m : ℂ) := by
  intro m hm
  apply hx (m + k)
  push_cast
  linear_combination hm

private lemma natCast_add_add_one_ne_neg_nat {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ))
    (k : ℕ) : ∀ m : ℕ, (k : ℂ) + x + 1 ≠ -(m : ℂ) := by
  intro m hm
  rw [add_comm (k : ℂ) x] at hm
  exact add_natCast_add_one_ne_neg_nat hx k m hm

private lemma sub_add_natCast_add_one_ne_neg_nat {x y : ℂ}
    (hxy : ∀ m : ℕ, x - y + 1 ≠ -(m : ℂ)) (k : ℕ) : ∀ m : ℕ, x + k - y + 1 ≠ -(m : ℂ) := by
  intro m hm
  apply hxy (m + k)
  push_cast
  linear_combination hm

private lemma add_natCast_ne_neg_nat {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ))
    (hx0 : x ≠ 0) (k : ℕ) : ∀ m : ℕ, x + k ≠ -(m : ℂ) := by
  intro m hm
  rcases k with _ | k
  · rw [Nat.cast_zero, add_zero] at hm
    rcases m with _ | m
    · exact hx0 (by simpa using hm)
    · exact hx m (by push_cast at hm ⊢; linear_combination hm)
  · exact hx (m + k) (by push_cast at hm ⊢; linear_combination hm)

private lemma natCast_add_ne_zero_of_pos {c : ℂ} (hc : ∀ m : ℕ, c + 1 ≠ -(m : ℂ))
    {n : ℕ} (hn : 1 ≤ n) : (n : ℂ) + c ≠ 0 := by
  intro h
  apply hc (n - 1)
  have hn1 : (n : ℂ) = ((n - 1 : ℕ) : ℂ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hn).symm
  linear_combination h - hn1

private lemma zero_add_one_ne_neg_nat : ∀ m : ℕ, (0 : ℂ) + 1 ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg Complex.re hm
  simp only [zero_add, one_re, neg_re, natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma one_add_ne_neg_nat : ∀ m : ℕ, (1 : ℂ) + 1 ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg Complex.re hm
  simp only [add_re, one_re, neg_re, natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma isOpen_forall_ne_neg_nat {f : ℂ → ℂ} (hf : Continuous f) :
    IsOpen {w : ℂ | ∀ m : ℕ, f w ≠ -(m : ℂ)} := by
  have heq : {w : ℂ | ∀ m : ℕ, f w ≠ -(m : ℂ)} =
      f ⁻¹' {z : ℂ | ∀ k : ℕ, z + k ≠ 0} := by
    ext w
    simp [add_eq_zero_iff_eq_neg]
  rw [heq]
  exact isOpen_forall_add_natCast_ne_zero.preimage hf

private lemma gammaChoose_natCast_add_sub_natCast_add (n : ℕ) (b c : ℂ) :
    gammaChoose ((n : ℂ) + b) (b - c) = gammaChoose ((n : ℂ) + b) ((n : ℂ) + c) := by
  rw [← gammaChoose_sub ((n : ℂ) + b) ((n : ℂ) + c), add_sub_add_left_eq_sub]

private lemma frisch_sum_succ (n : ℕ) (b c : ℂ) :
    (∑ k ∈ Finset.range (n + 2),
        (-1 : ℂ) ^ k * (((n + 1).choose k : ℂ) / gammaChoose (b + k) c)) =
      (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) c)) -
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose ((b + 1) + k) c) := by
  rw [Finset.sum_range_succ']
  have hsplit :
      (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ (k + 1) * (((n + 1).choose (k + 1) : ℂ) / gammaChoose (b + (k + 1 : ℕ)) c)) =
        (∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ (k + 1) * ((n.choose (k + 1) : ℂ) / gammaChoose (b + (k + 1 : ℕ)) c)) -
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose ((b + 1) + k) c) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ n k, Nat.cast_add, add_comm (n.choose k : ℂ) (n.choose (k + 1) : ℂ),
      pow_succ', neg_one_mul, add_div, mul_add]
    push_cast
    rw [show b + ((k : ℂ) + 1) = (b + 1) + k by ring]
    ring
  rw [hsplit]
  have hfirst :
      (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ (k + 1) * ((n.choose (k + 1) : ℂ) / gammaChoose (b + (k + 1 : ℕ)) c)) +
          (-1 : ℂ) ^ 0 * (((n + 1).choose 0 : ℂ) / gammaChoose (b + (0 : ℕ)) c) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) c) := by
    have h1 := Finset.sum_range_succ'
      (fun k ↦ (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) c)) (n + 1)
    have h2 := Finset.sum_range_succ
      (fun k ↦ (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) c)) (n + 1)
    rw [Nat.choose_succ_self, Nat.cast_zero, zero_div, mul_zero, add_zero] at h2
    rw [← h2, h1]
    simp
  linear_combination hfirst

/-! ### Frisch's Identity -/

/-- **Frisch's identity in multiplicative form**: for every `n : ℕ` and all `b, c : ℂ` such that
`b`, `c`, and `b - c` avoid negative integers `{-1, -2, ...}`,
`(n + c) * ∑ k ∈ Finset.range (n + 1), (-1)^k * (n.choose k / gammaChoose (b + k) c) =
c / gammaChoose (n + b) (b - c)`. -/
theorem frisch_identity_mul (n : ℕ) {b c : ℂ} (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ))
    (hc : ∀ m : ℕ, c + 1 ≠ -(m : ℂ)) (hbc : ∀ m : ℕ, b - c + 1 ≠ -(m : ℂ)) :
    ((n : ℂ) + c) * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) c) =
      c / gammaChoose (n + b) (b - c) := by
  by_cases hc0 : c = 0
  · subst hc0
    rcases n with _ | n
    · simp
    · have hsum : (∑ k ∈ Finset.range (n + 2),
          (-1 : ℂ) ^ k * (((n + 1).choose k : ℂ) / gammaChoose (b + k) 0)) = 0 := by
        have hcongr : (∑ k ∈ Finset.range (n + 2),
            (-1 : ℂ) ^ k * (((n + 1).choose k : ℂ) / gammaChoose (b + k) 0)) =
            ∑ k ∈ Finset.range (n + 2), (-1 : ℂ) ^ k * ((n + 1).choose k : ℂ) * 1 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [gammaChoose_zero_right (Gamma_ne_zero (add_natCast_add_one_ne_neg_nat hb k)),
            div_one, mul_one]
        have hconst := Combinatorics.altBinomialTransform_const (1 : ℂ) (n + 1)
        rw [Combinatorics.altBinomialTransform_ring_apply,
          ite_eq_right (Nat.succ_ne_zero n)] at hconst
        rw [hcongr, hconst]
      rw [hsum, mul_zero, zero_div]
  · induction n generalizing b with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Finset.sum_range_one, pow_zero, Nat.choose_zero_right,
        Nat.cast_one, one_mul, add_zero]
      rw [gammaChoose_sub b c]
      ring
    | succ n ih =>
      have hb1 : ∀ m : ℕ, (b + 1) + 1 ≠ -(m : ℂ) := by
        simpa only [Nat.cast_one] using add_natCast_add_one_ne_neg_nat hb 1
      have hbc1 : ∀ m : ℕ, (b + 1) - c + 1 ≠ -(m : ℂ) := by
        simpa only [Nat.cast_one] using sub_add_natCast_add_one_ne_neg_nat hbc 1
      have hih0 := ih hb hbc
      have hih1 := ih hb1 hbc1
      have hnc : (n : ℂ) + c ≠ 0 := by
        rcases n with _ | n
        · simpa using hc0
        · exact natCast_add_ne_zero_of_pos hc (Nat.succ_pos n)
      have hnb1 : (n : ℂ) + b + 1 ≠ 0 := by
        simpa [add_comm] using add_natCast_add_one_ne_neg_nat hb n 0
      have hbc0 : b - c + 1 ≠ 0 := by simpa using hbc 0
      have hnc1 : (n : ℂ) + c + 1 ≠ 0 := by
        simpa [add_comm] using add_natCast_add_one_ne_neg_nat hc n 0
      have hgc_ne : gammaChoose ((n : ℂ) + b) (b - c) ≠ 0 := by
        refine gammaChoose_ne_zero ?_ hbc ?_
        · simpa [add_comm] using add_natCast_add_one_ne_neg_nat hb n
        · intro m hm
          apply hc (m + n)
          push_cast
          linear_combination hm
      have hshift1 : gammaChoose ((n : ℂ) + (b + 1)) ((b + 1) - c) =
          ((n : ℂ) + b + 1) / (b - c + 1) * gammaChoose ((n : ℂ) + b) (b - c) := by
        rw [show (n : ℂ) + (b + 1) = ((n : ℂ) + b) + 1 by ring,
          show (b + 1) - c = (b - c) + 1 by ring]
        exact gammaChoose_add_one_add_one hnb1 hbc0
      have hshift2 : gammaChoose (((n + 1 : ℕ) : ℂ) + b) (b - c) =
          ((n : ℂ) + b + 1) / ((n : ℂ) + c + 1) * gammaChoose ((n : ℂ) + b) (b - c) := by
        rw [Nat.cast_add, Nat.cast_one, show (n : ℂ) + 1 + b = ((n : ℂ) + b) + 1 by ring,
          gammaChoose_add_one_left hnb1 (by
            rw [show (n : ℂ) + b - (b - c) + 1 = (n : ℂ) + c + 1 by ring]
            exact hnc1),
          show (n : ℂ) + b - (b - c) + 1 = (n : ℂ) + c + 1 by ring]
      have hS0 : (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) c)) =
          (c / ((n : ℂ) + c)) / gammaChoose ((n : ℂ) + b) (b - c) := by
        rw [div_right_comm, ← hih0]
        field_simp [hnc]
      have hS1 : (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose ((b + 1) + k) c)) =
          (c / ((n : ℂ) + c)) / gammaChoose ((n : ℂ) + (b + 1)) ((b + 1) - c) := by
        rw [div_right_comm, ← hih1]
        field_simp [hnc]
      rw [show n + 1 + 1 = n + 2 by rfl, frisch_sum_succ, hS0, hS1, hshift1, hshift2]
      push_cast
      field_simp [hnc, hnb1, hbc0, hnc1, hgc_ne]
      ring

/-- **Frisch's identity**: for `1 ≤ n` and `b, c, b - c ∈ ℂ \ ℤ⁻`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * (n.choose k / gammaChoose (b + k) c) =
(c / (n + c)) * (gammaChoose (n + b) (b - c))⁻¹`. -/
theorem frisch_identity {n : ℕ} {b c : ℂ} (hn : 1 ≤ n)
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) (hc : ∀ m : ℕ, c + 1 ≠ -(m : ℂ))
    (hbc : ∀ m : ℕ, b - c + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) c) =
      (c / ((n : ℂ) + c)) * (gammaChoose ((n : ℂ) + b) (b - c))⁻¹ := by
  have hnc : (n : ℂ) + c ≠ 0 := natCast_add_ne_zero_of_pos hc hn
  have hmul := frisch_identity_mul n hb hc hbc
  calc
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) c)
        = (c / gammaChoose ((n : ℂ) + b) (b - c)) / ((n : ℂ) + c) :=
          (eq_div_iff hnc).mpr (by rw [mul_comm, hmul])
    _ = (c / ((n : ℂ) + c)) * (gammaChoose ((n : ℂ) + b) (b - c))⁻¹ := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
          ring

/-- **Frisch's identity for nonzero lower parameter**: when `c ≠ 0`, Frisch's identity holds for
every `n : ℕ` (including `n = 0`). -/
theorem frisch_identity_of_ne_zero (n : ℕ) {b c : ℂ} (hc0 : c ≠ 0)
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) (hc : ∀ m : ℕ, c + 1 ≠ -(m : ℂ))
    (hbc : ∀ m : ℕ, b - c + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) c) =
      (c / ((n : ℂ) + c)) * (gammaChoose ((n : ℂ) + b) (b - c))⁻¹ := by
  rcases n with _ | n
  · simp only [Nat.cast_zero, zero_add, Finset.sum_range_one, pow_zero, Nat.choose_zero_right,
      Nat.cast_one, one_mul, add_zero]
    rw [div_self hc0, one_mul, gammaChoose_sub b c, one_div]
  · exact frisch_identity (Nat.succ_pos n) hb hc hbc

/-! ### Open regularity domains and reciprocal-binomial derivatives -/

/-- For fixed `c : ℂ`, the domain `{w : ℂ | (∀ m : ℕ, w + 1 ≠ -(m : ℂ)) ∧
(∀ m : ℕ, w - c + 1 ≠ -(m : ℂ))}` on which `w` and `w - c` avoid negative integers is open in `ℂ`.
-/
theorem isOpen_forall_add_one_and_sub_add_one_ne_neg_nat (c : ℂ) :
    IsOpen {w : ℂ | (∀ m : ℕ, w + 1 ≠ -(m : ℂ)) ∧ (∀ m : ℕ, w - c + 1 ≠ -(m : ℂ))} :=
  (isOpen_forall_ne_neg_nat (continuous_id.add continuous_const)).inter
    (isOpen_forall_ne_neg_nat ((continuous_id.sub continuous_const).add continuous_const))

/-- For fixed `b : ℂ`, the domain `{w : ℂ | (∀ m : ℕ, w + 1 ≠ -(m : ℂ)) ∧
(∀ m : ℕ, b - w + 1 ≠ -(m : ℂ))}` on which `w` and `b - w` avoid negative integers is open in `ℂ`.
-/
theorem isOpen_forall_add_one_and_const_sub_add_one_ne_neg_nat (b : ℂ) :
    IsOpen {w : ℂ | (∀ m : ℕ, w + 1 ≠ -(m : ℂ)) ∧ (∀ m : ℕ, b - w + 1 ≠ -(m : ℂ))} :=
  (isOpen_forall_ne_neg_nat (continuous_id.add continuous_const)).inter
    (isOpen_forall_ne_neg_nat ((continuous_const.sub continuous_id).add continuous_const))

/-- Complex derivative of `w ↦ (gammaChoose (w + k) c)⁻¹` at `b` in terms of `Complex.digamma`,
whenever `b, c, b - c ∈ ℂ \ ℤ⁻`. -/
theorem hasDerivAt_inv_gammaChoose_add_left {b c : ℂ} (k : ℕ)
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) (hc : ∀ m : ℕ, c + 1 ≠ -(m : ℂ))
    (hbc : ∀ m : ℕ, b - c + 1 ≠ -(m : ℂ)) :
    HasDerivAt (fun w ↦ (gammaChoose (w + k) c)⁻¹)
      ((gammaChoose (b + k) c)⁻¹ * (digamma (b + k + 1 - c) - digamma (b + k + 1))) b := by
  have hd := (hasDerivAt_inv_gammaChoose_left (add_natCast_add_one_ne_neg_nat hb k) hc
    (sub_add_natCast_add_one_ne_neg_nat hbc k)).comp b
    ((hasDerivAt_id' b).add_const (k : ℂ))
  simpa only [Function.comp_def, mul_one, show b + k - c + 1 = b + k + 1 - c by ring] using hd

/-- Complex derivative of `w ↦ (gammaChoose (n + w) (n + c))⁻¹` at `b` in terms of
`Complex.digamma`, whenever `b, c, b - c ∈ ℂ \ ℤ⁻`. -/
theorem hasDerivAt_inv_gammaChoose_nat_add_left {b c : ℂ} (n : ℕ)
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) (hc : ∀ m : ℕ, c + 1 ≠ -(m : ℂ))
    (hbc : ∀ m : ℕ, b - c + 1 ≠ -(m : ℂ)) :
    HasDerivAt (fun w ↦ (gammaChoose ((n : ℂ) + w) ((n : ℂ) + c))⁻¹)
      ((gammaChoose ((n : ℂ) + b) ((n : ℂ) + c))⁻¹ *
        (digamma (b + 1 - c) - digamma (b + n + 1))) b := by
  have hnb : ∀ m : ℕ, ((n : ℂ) + b) + 1 ≠ -(m : ℂ) := natCast_add_add_one_ne_neg_nat hb n
  have hnc : ∀ m : ℕ, ((n : ℂ) + c) + 1 ≠ -(m : ℂ) := natCast_add_add_one_ne_neg_nat hc n
  have hnbc : ∀ m : ℕ, ((n : ℂ) + b) - ((n : ℂ) + c) + 1 ≠ -(m : ℂ) := by
    simpa only [add_sub_add_left_eq_sub] using hbc
  have hd := (hasDerivAt_inv_gammaChoose_left hnb hnc hnbc).comp b
    ((hasDerivAt_id' b).const_add (n : ℂ))
  simpa only [Function.comp_def, mul_one,
    show (n : ℂ) + b - ((n : ℂ) + c) + 1 = b + 1 - c by ring,
    show (n : ℂ) + b + 1 = b + n + 1 by ring] using hd

/-- Complex derivative of `w ↦ (gammaChoose (b + k) w)⁻¹` at `c` in terms of `Complex.digamma`,
whenever `b, c, b - c ∈ ℂ \ ℤ⁻`. -/
theorem hasDerivAt_inv_gammaChoose_add_right {b c : ℂ} (k : ℕ)
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) (hc : ∀ m : ℕ, c + 1 ≠ -(m : ℂ))
    (hbc : ∀ m : ℕ, b - c + 1 ≠ -(m : ℂ)) :
    HasDerivAt (fun w ↦ (gammaChoose (b + k) w)⁻¹)
      ((gammaChoose (b + k) c)⁻¹ * (digamma (c + 1) - digamma (b + k + 1 - c))) c := by
  have hd := hasDerivAt_inv_gammaChoose_right (add_natCast_add_one_ne_neg_nat hb k) hc
    (sub_add_natCast_add_one_ne_neg_nat hbc k)
  simpa only [show b + k - c + 1 = b + k + 1 - c by ring] using hd

/-! ### Differentiation with respect to the upper parameter and binomial inversion -/

/-- Differentiating Frisch's identity with respect to `b`: for `1 ≤ n` and `b, c, b - c ∈ ℂ \ ℤ⁻`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * (n.choose k / gammaChoose (b + k) c) *
(harmonicNumber (k + b) - harmonicNumber (k + b - c)) =
(c / (n + c)) * ((harmonicNumber (n + b) - harmonicNumber (b - c)) /
gammaChoose (n + b) (n + c))`. -/
theorem frisch_deriv_b {n : ℕ} {b c : ℂ} (hn : 1 ≤ n)
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) (hc : ∀ m : ℕ, c + 1 ≠ -(m : ℂ))
    (hbc : ∀ m : ℕ, b - c + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) c) *
          (harmonicNumber (k + b) - harmonicNumber (k + b - c)) =
      (c / ((n : ℂ) + c)) *
        ((harmonicNumber (n + b) - harmonicNumber (b - c)) / gammaChoose (n + b) (n + c)) := by
  have hev :
      (fun w ↦ ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (w + k) c)) =ᶠ[𝓝 b]
        fun w ↦ (c / ((n : ℂ) + c)) * (gammaChoose ((n : ℂ) + w) ((n : ℂ) + c))⁻¹ := by
    filter_upwards [(isOpen_forall_add_one_and_sub_add_one_ne_neg_nat c).mem_nhds ⟨hb, hbc⟩]
      with w hw
    rw [frisch_identity hn hw.1 hc hw.2, gammaChoose_natCast_add_sub_natCast_add]
  have hd_lhs : HasDerivAt
      (fun w ↦ ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (w + k) c))
      (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) *
          ((gammaChoose (b + k) c)⁻¹ * (digamma (b + k + 1 - c) - digamma (b + k + 1)))) b := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hterm := (hasDerivAt_inv_gammaChoose_add_left k hb hc hbc).const_mul
      ((-1 : ℂ) ^ k * (n.choose k : ℂ))
    simpa only [div_eq_mul_inv, mul_assoc] using hterm
  have hd_rhs : HasDerivAt
      (fun w ↦ (c / ((n : ℂ) + c)) * (gammaChoose ((n : ℂ) + w) ((n : ℂ) + c))⁻¹)
      ((c / ((n : ℂ) + c)) *
        ((gammaChoose ((n : ℂ) + b) ((n : ℂ) + c))⁻¹ *
          (digamma (b + 1 - c) - digamma (b + n + 1)))) b :=
    (hasDerivAt_inv_gammaChoose_nat_add_left n hb hc hbc).const_mul (c / ((n : ℂ) + c))
  have huniq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have hlhs_eq :
      (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (n.choose k : ℂ) *
            ((gammaChoose (b + k) c)⁻¹ * (digamma (b + k + 1 - c) - digamma (b + k + 1)))) =
        -∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) c) *
              (harmonicNumber (k + b) - harmonicNumber (k + b - c)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hhar : digamma (b + k + 1 - c) - digamma (b + k + 1) =
        -(harmonicNumber (k + b) - harmonicNumber (k + b - c)) := by
      rw [harmonicNumber_sub_harmonicNumber (k + b) (k + b - c)]
      rw [show b + (k : ℂ) + 1 - c = (k : ℂ) + b - c + 1 by ring,
        show b + (k : ℂ) + 1 = (k : ℂ) + b + 1 by ring]
      ring
    rw [hhar, div_eq_mul_inv]
    ring
  have hrhs_eq :
      (c / ((n : ℂ) + c)) *
          ((gammaChoose ((n : ℂ) + b) ((n : ℂ) + c))⁻¹ *
            (digamma (b + 1 - c) - digamma (b + n + 1))) =
        -((c / ((n : ℂ) + c)) *
            ((harmonicNumber (n + b) - harmonicNumber (b - c)) /
              gammaChoose (n + b) (n + c))) := by
    have hhar : digamma (b + 1 - c) - digamma (b + n + 1) =
        -(harmonicNumber (n + b) - harmonicNumber (b - c)) := by
      rw [harmonicNumber_sub_harmonicNumber (n + b) (b - c)]
      rw [show b + 1 - c = b - c + 1 by ring, show b + (n : ℂ) + 1 = (n : ℂ) + b + 1 by ring]
      ring
    rw [hhar, div_eq_mul_inv]
    ring
  rw [hlhs_eq, hrhs_eq] at huniq
  exact neg_inj.mp huniq

/-- Binomial-transform inversion of `frisch_deriv_b`: for `1 ≤ n` and
`b, c, b - c ∈ ℂ \ ℤ⁻`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * n.choose k * (c / (k + c)) *
((harmonicNumber (k + b) - harmonicNumber (b - c)) / gammaChoose (k + b) (k + c)) =
(harmonicNumber (n + b) - harmonicNumber (n + b - c)) / gammaChoose (b + n) c`. -/
theorem frisch_deriv_b_inv {n : ℕ} {b c : ℂ} (hn : 1 ≤ n)
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) (hc : ∀ m : ℕ, c + 1 ≠ -(m : ℂ))
    (hbc : ∀ m : ℕ, b - c + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) * (c / ((k : ℂ) + c)) *
          ((harmonicNumber (k + b) - harmonicNumber (b - c)) / gammaChoose (k + b) (k + c)) =
      (harmonicNumber (n + b) - harmonicNumber (n + b - c)) / gammaChoose (b + n) c := by
  by_cases hc0 : c = 0
  · subst hc0
    simp only [zero_div, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, sub_self]
  · let f : ℕ → ℂ := fun k ↦
      (harmonicNumber (k + b) - harmonicNumber (b - c + k)) / gammaChoose (b + k) c
    let g : ℕ → ℂ := fun k ↦
      (c / ((k : ℂ) + c)) *
        ((harmonicNumber (k + b) - harmonicNumber (b - c)) / gammaChoose (k + b) (k + c))
    have h0 : g 0 = f 0 := by simp [g, f, hc0]
    have hinv := Combinatorics.sum_Icc_neg_one_pow_choose_eq hn (f := f)
      (g := fun k ↦ g k - f 0) fun k _ hk1 ↦ by
        have hderiv := frisch_deriv_b hk1 hb hc hbc
        have hsum : (∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) * f j) =
            g k := by
          have hcongr : (∑ j ∈ Finset.range (k + 1),
              (-1 : ℂ) ^ j * (k.choose j : ℂ) * f j) =
              ∑ j ∈ Finset.range (k + 1),
                (-1 : ℂ) ^ j * ((k.choose j : ℂ) / gammaChoose (b + j) c) *
                  (harmonicNumber (j + b) - harmonicNumber (j + b - c)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [f, show b - c + (j : ℂ) = (j : ℂ) + b - c by ring]
            ring
          rw [hcongr, hderiv]
        rw [Combinatorics.sum_range_neg_one_pow_choose_eq_add_Icc] at hsum
        exact eq_sub_of_add_eq' hsum
    have hconst : ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (n.choose k : ℂ) * f 0 = -f 0 := by
      have hc1 := Combinatorics.altBinomialTransform_const (1 : ℂ) n
      rw [Combinatorics.altBinomialTransform_ring_apply,
        Combinatorics.sum_range_neg_one_pow_choose_eq_add_Icc,
        ite_eq_right (Nat.ne_of_gt hn)] at hc1
      have hc2 : ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (n.choose k : ℂ) = -1 := by
        simpa only [mul_one] using eq_neg_of_add_eq_zero_right hc1
      rw [← Finset.sum_mul, hc2, neg_one_mul]
    have hsplit : (∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (n.choose k : ℂ) * (g k - f 0)) =
        (∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (n.choose k : ℂ) * g k) -
          ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (n.choose k : ℂ) * f 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hconst, sub_neg_eq_add] at hinv
    have hcongr_lhs : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) * (c / ((k : ℂ) + c)) *
          ((harmonicNumber (k + b) - harmonicNumber (b - c)) / gammaChoose (k + b) (k + c))) =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * g k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [g, mul_assoc]
    rw [hcongr_lhs, Combinatorics.sum_range_neg_one_pow_choose_eq_add_Icc, h0, add_comm (f 0),
      hinv]
    simp only [f, show b - c + (n : ℂ) = (n : ℂ) + b - c by ring]

/-- Specialization of `frisch_deriv_b` at `c = b`: for `1 ≤ n` and `b ∈ ℂ \ ℤ⁻`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * (n.choose k / gammaChoose (b + k) k) *
(harmonicNumber (k + b) - harmonic k) = (b / (n + b)) * harmonicNumber (n + b)`. -/
theorem frisch_deriv_b_nat {n : ℕ} {b : ℂ} (hn : 1 ≤ n)
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) k) *
          (harmonicNumber (k + b) - (harmonic k : ℂ)) =
      (b / ((n : ℂ) + b)) * harmonicNumber (n + b) := by
  have hbb : ∀ m : ℕ, b - b + 1 ≠ -(m : ℂ) := by
    simpa only [sub_self] using zero_add_one_ne_neg_nat
  have h := frisch_deriv_b hn hb hb hbb
  have hlhs : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) k) *
        (harmonicNumber (k + b) - (harmonic k : ℂ))) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) b) *
          (harmonicNumber (k + b) - harmonicNumber (k + b - b)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← gammaChoose_sub (b + k) b, add_sub_cancel_left, add_sub_cancel_right,
      harmonicNumber_natCast]
  rw [hlhs, h, sub_self, harmonicNumber_zero, sub_zero,
    gammaChoose_self (Gamma_ne_zero (natCast_add_add_one_ne_neg_nat hb n)), div_one]

/-- Specialization of `frisch_deriv_b_inv` at `c = b` divided by `b`: for `1 ≤ n`,
`b ∈ ℂ \ ℤ⁻`, and `b ≠ 0`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * n.choose k * (harmonicNumber (k + b) / (k + b)) =
(harmonicNumber (n + b) - harmonic n) / (b * gammaChoose (b + n) b)`. -/
theorem frisch_deriv_b_nat_inv {n : ℕ} {b : ℂ} (hn : 1 ≤ n)
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) (hb0 : b ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) * (harmonicNumber (k + b) / ((k : ℂ) + b)) =
      (harmonicNumber (n + b) - (harmonic n : ℂ)) / (b * gammaChoose (b + n) b) := by
  have hbb : ∀ m : ℕ, b - b + 1 ≠ -(m : ℂ) := by
    simpa only [sub_self] using zero_add_one_ne_neg_nat
  have h := frisch_deriv_b_inv hn hb hb hbb
  have hmul : b * ∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ k * (n.choose k : ℂ) * (harmonicNumber (k + b) / ((k : ℂ) + b)) =
      (harmonicNumber (n + b) - (harmonic n : ℂ)) / gammaChoose (b + n) b := by
    rw [Finset.mul_sum]
    have hcongr : (∑ k ∈ Finset.range (n + 1),
        b * ((-1 : ℂ) ^ k * (n.choose k : ℂ) * (harmonicNumber (k + b) / ((k : ℂ) + b)))) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (n.choose k : ℂ) * (b / ((k : ℂ) + b)) *
            ((harmonicNumber (k + b) - harmonicNumber (b - b)) /
              gammaChoose (k + b) (k + b)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sub_self, harmonicNumber_zero, sub_zero,
        gammaChoose_self (Gamma_ne_zero (natCast_add_add_one_ne_neg_nat hb k)), div_one]
      ring
    rw [hcongr, h, add_sub_cancel_right, harmonicNumber_natCast]
  calc
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) * (harmonicNumber (k + b) / ((k : ℂ) + b))
        = ((harmonicNumber (n + b) - (harmonic n : ℂ)) / gammaChoose (b + n) b) / b :=
          (eq_div_iff hb0).mpr (by rw [mul_comm, hmul])
    _ = (harmonicNumber (n + b) - (harmonic n : ℂ)) / (b * gammaChoose (b + n) b) := by
          rw [div_div, mul_comm (gammaChoose (b + n) b) b]

/-! ### Quadratic-denominator specializations -/

/-- Quadratic-denominator alternating binomial sum: for every `n : ℕ` and all `b ∈ ℂ \ ℤ⁻` with
`b ≠ 0`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * (n.choose k / (b + k)^2) =
(1 / (n + 1)) * ((harmonicNumber (n + b) - harmonicNumber (b - 1)) /
gammaChoose (n + b) (n + 1))`. -/
theorem sum_neg_one_pow_choose_div_add_sq (n : ℕ) {b : ℂ}
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) (hb0 : b ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * ((n.choose k : ℂ) / (b + k) ^ 2) =
      (1 / ((n : ℂ) + 1)) *
        ((harmonicNumber (n + b) - harmonicNumber (b - 1)) / gammaChoose (n + b) (n + 1)) := by
  have hb_all : ∀ m : ℕ, b ≠ -(m : ℂ) := by
    simpa only [Nat.cast_zero, add_zero] using add_natCast_ne_neg_nat hb hb0 0
  rcases n with _ | n
  · simp only [Nat.cast_zero, zero_add, Finset.sum_range_one, pow_zero, Nat.choose_zero_right,
      Nat.cast_one, add_zero, one_mul, div_one]
    rw [harmonicNumber_sub_one hb_all, add_sub_cancel_left,
      gammaChoose_one_right (Gamma_ne_zero hb_all)]
    field_simp [hb0]
  · have hb1 : ∀ m : ℕ, b - 1 + 1 ≠ -(m : ℂ) := by
      simpa only [sub_add_cancel] using hb_all
    have h := frisch_deriv_b (Nat.succ_pos n) hb one_add_ne_neg_nat hb1
    have hlhs : (∑ k ∈ Finset.range (n + 2),
        (-1 : ℂ) ^ k * (((n + 1).choose k : ℂ) / (b + k) ^ 2)) =
        ∑ k ∈ Finset.range (n + 2),
          (-1 : ℂ) ^ k * (((n + 1).choose k : ℂ) / gammaChoose (b + k) 1) *
            (harmonicNumber (k + b) - harmonicNumber (k + b - 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hbk : ∀ m : ℕ, b + k ≠ -(m : ℂ) := add_natCast_ne_neg_nat hb hb0 k
      have hkb : ∀ m : ℕ, (k : ℂ) + b ≠ -(m : ℂ) := by
        simpa only [add_comm (k : ℂ) b] using hbk
      rw [gammaChoose_one_right (Gamma_ne_zero hbk), harmonicNumber_sub_one hkb,
        add_sub_cancel_left, add_comm (k : ℂ) b, one_div, div_eq_mul_inv, div_eq_mul_inv,
        ← inv_pow, sq]
      ring
    simpa only [Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one] using hlhs.trans h

/-- Classical integer-denominator quadratic binomial sum over `ℂ`: for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * (n.choose k / (k + 1)^2) = harmonic (n + 1) / (n + 1)`. -/
theorem sum_neg_one_pow_choose_div_add_one_sq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * ((n.choose k : ℂ) / ((k : ℂ) + 1) ^ 2) =
      (harmonic (n + 1) : ℂ) / ((n : ℂ) + 1) := by
  have h := sum_neg_one_pow_choose_div_add_sq n one_add_ne_neg_nat one_ne_zero
  have hlhs : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ k * ((n.choose k : ℂ) / ((k : ℂ) + 1) ^ 2)) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * ((n.choose k : ℂ) / (1 + k) ^ 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm (k : ℂ) 1]
  rw [hlhs, h, sub_self, harmonicNumber_zero, sub_zero,
    show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, harmonicNumber_natCast,
    gammaChoose_natCast, Nat.choose_self, Nat.cast_one, div_one, one_div_mul_eq_div]

/-- Classical integer-denominator quadratic binomial sum over `ℚ`: for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * (n.choose k / (k + 1)^2) = harmonic (n + 1) / (n + 1)`. -/
theorem sum_neg_one_pow_choose_div_add_one_sq_rat (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * ((n.choose k : ℚ) / ((k : ℚ) + 1) ^ 2) =
      harmonic (n + 1) / ((n : ℚ) + 1) := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  exact sum_neg_one_pow_choose_div_add_one_sq n

/-! ### Differentiation with respect to the lower parameter -/

/-- Differentiating Frisch's identity with respect to `c`: for `1 ≤ n` and `b, c, b - c ∈ ℂ \ ℤ⁻`,
`∑ k ∈ Finset.range (n + 1), (-1)^(k + 1) * (n.choose k / gammaChoose (b + k) c) *
(harmonicNumber (k + b - c) - harmonicNumber c) =
(1 / ((n + c) * gammaChoose (n + b) (n + c))) *
(n / (n + c) + c * (harmonicNumber (n + c) - harmonicNumber (b - c)))`. -/
theorem frisch_deriv_c {n : ℕ} {b c : ℂ} (hn : 1 ≤ n)
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) (hc : ∀ m : ℕ, c + 1 ≠ -(m : ℂ))
    (hbc : ∀ m : ℕ, b - c + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (k + 1) * ((n.choose k : ℂ) / gammaChoose (b + k) c) *
          (harmonicNumber (k + b - c) - harmonicNumber c) =
      (1 / (((n : ℂ) + c) * gammaChoose (n + b) (n + c))) *
        ((n : ℂ) / ((n : ℂ) + c) + c * (harmonicNumber (n + c) - harmonicNumber (b - c))) := by
  have hev :
      (fun w ↦ ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) w)) =ᶠ[𝓝 c]
        fun w ↦ (w / ((n : ℂ) + w)) * (gammaChoose ((n : ℂ) + b) ((n : ℂ) + w))⁻¹ := by
    filter_upwards [(isOpen_forall_add_one_and_const_sub_add_one_ne_neg_nat b).mem_nhds ⟨hc, hbc⟩]
      with w hw
    rw [frisch_identity hn hb hw.1 hw.2, gammaChoose_natCast_add_sub_natCast_add]
  have hd_lhs : HasDerivAt
      (fun w ↦ ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) w))
      (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) *
          ((gammaChoose (b + k) c)⁻¹ * (digamma (c + 1) - digamma (b + k + 1 - c)))) c := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hterm := (hasDerivAt_inv_gammaChoose_add_right k hb hc hbc).const_mul
      ((-1 : ℂ) ^ k * (n.choose k : ℂ))
    simpa only [div_eq_mul_inv, mul_assoc] using hterm
  have hnc : (n : ℂ) + c ≠ 0 := natCast_add_ne_zero_of_pos hc hn
  have hnb : ∀ m : ℕ, ((n : ℂ) + b) + 1 ≠ -(m : ℂ) := natCast_add_add_one_ne_neg_nat hb n
  have hnc_pole : ∀ m : ℕ, ((n : ℂ) + c) + 1 ≠ -(m : ℂ) := natCast_add_add_one_ne_neg_nat hc n
  have hnbc : ∀ m : ℕ, ((n : ℂ) + b) - ((n : ℂ) + c) + 1 ≠ -(m : ℂ) := by
    simpa only [add_sub_add_left_eq_sub] using hbc
  have hgc : gammaChoose ((n : ℂ) + b) ((n : ℂ) + c) ≠ 0 :=
    gammaChoose_ne_zero hnb hnc_pole hnbc
  have hd_quot : HasDerivAt (fun w : ℂ ↦ w / ((n : ℂ) + w))
      ((1 * ((n : ℂ) + c) - c * 1) / ((n : ℂ) + c) ^ 2) c :=
    (hasDerivAt_id' c).div ((hasDerivAt_id' c).const_add (n : ℂ)) hnc
  have hd_inv : HasDerivAt (fun w ↦ (gammaChoose ((n : ℂ) + b) ((n : ℂ) + w))⁻¹)
      ((gammaChoose ((n : ℂ) + b) ((n : ℂ) + c))⁻¹ *
        (digamma ((n : ℂ) + c + 1) - digamma (b - c + 1))) c := by
    have hd := (hasDerivAt_inv_gammaChoose_right hnb hnc_pole hnbc).comp c
      ((hasDerivAt_id' c).const_add (n : ℂ))
    simpa only [Function.comp_def, mul_one, add_sub_add_left_eq_sub] using hd
  have hd_rhs := hd_quot.mul hd_inv
  have huniq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have hlhs_eq :
      (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (n.choose k : ℂ) *
            ((gammaChoose (b + k) c)⁻¹ * (digamma (c + 1) - digamma (b + k + 1 - c)))) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ (k + 1) * ((n.choose k : ℂ) / gammaChoose (b + k) c) *
            (harmonicNumber (k + b - c) - harmonicNumber c) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hhar : digamma (c + 1) - digamma (b + k + 1 - c) =
        -(harmonicNumber (k + b - c) - harmonicNumber c) := by
      rw [harmonicNumber_sub_harmonicNumber (k + b - c) c,
        show b + (k : ℂ) + 1 - c = (k : ℂ) + b - c + 1 by ring]
      ring
    rw [hhar, pow_succ, div_eq_mul_inv]
    ring
  have hrhs_eq :
      ((1 * ((n : ℂ) + c) - c * 1) / ((n : ℂ) + c) ^ 2 *
          (gammaChoose ((n : ℂ) + b) ((n : ℂ) + c))⁻¹ +
        c / ((n : ℂ) + c) *
          ((gammaChoose ((n : ℂ) + b) ((n : ℂ) + c))⁻¹ *
            (digamma ((n : ℂ) + c + 1) - digamma (b - c + 1)))) =
        (1 / (((n : ℂ) + c) * gammaChoose (n + b) (n + c))) *
          ((n : ℂ) / ((n : ℂ) + c) + c * (harmonicNumber (n + c) - harmonicNumber (b - c))) := by
    rw [← harmonicNumber_sub_harmonicNumber (n + c) (b - c)]
    field_simp [hnc, hgc]
    ring
  rw [hlhs_eq, hrhs_eq] at huniq
  exact huniq

/-- Specialization of `Complex.frisch_deriv_c` at `c = 0`: for `1 ≤ n` and `b ∈ ℂ \ ℤ⁻`,
`∑ k ∈ Finset.range (n + 1), (-1)^(k + 1) * n.choose k * harmonicNumber (k + b) =
1 / (n * gammaChoose (n + b) n)`. -/
theorem sum_neg_one_pow_succ_choose_mul_harmonicNumber_add {n : ℕ} {b : ℂ} (hn : 1 ≤ n)
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) * harmonicNumber (k + b) =
      1 / ((n : ℂ) * gammaChoose (n + b) n) := by
  have hb0 : ∀ m : ℕ, b - 0 + 1 ≠ -(m : ℂ) := by
    simpa only [sub_zero] using hb
  have h := frisch_deriv_c hn hb zero_add_one_ne_neg_nat hb0
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hlhs : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) * harmonicNumber (k + b)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (k + 1) * ((n.choose k : ℂ) / gammaChoose (b + k) 0) *
          (harmonicNumber (k + b - 0) - harmonicNumber 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [gammaChoose_zero_right (Gamma_ne_zero (add_natCast_add_one_ne_neg_nat hb k)),
      div_one, sub_zero, harmonicNumber_zero, sub_zero]
  rw [hlhs, h]
  simp only [add_zero]
  rw [div_self hn0, zero_mul, add_zero, mul_one]

/-- Classical binomial transform of the harmonic numbers over `ℂ`: for `1 ≤ n`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * n.choose k * harmonic k = -1 / n`. -/
theorem sum_neg_one_pow_choose_mul_harmonic {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * (harmonic k : ℂ) =
      -1 / (n : ℂ) := by
  have h := sum_neg_one_pow_succ_choose_mul_harmonicNumber_add hn zero_add_one_ne_neg_nat
  have hlhs : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) * harmonicNumber (k + 0)) =
      -∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) * (harmonic k : ℂ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_zero, harmonicNumber_natCast, pow_succ]
    ring
  rw [hlhs, add_zero, gammaChoose_natCast, Nat.choose_self, Nat.cast_one, mul_one] at h
  linear_combination -h

/-- Classical binomial transform of the harmonic numbers over `ℚ`: for `1 ≤ n`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * n.choose k * harmonic k = -1 / n`. -/
theorem sum_neg_one_pow_choose_mul_harmonic_rat {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * harmonic k =
      -1 / (n : ℚ) := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  exact sum_neg_one_pow_choose_mul_harmonic hn

end Papers.arxiv_2405_10978
