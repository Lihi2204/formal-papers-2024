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

public import Papers.arxiv_2405_10978.Frisch

import PaperLib.Combinatorics.Enumerative.BinomialTransform

/-!
# Harmonic-Binomial Identities from Frisch's Identity (`arXiv:2405.10978v1`)

This module formalizes the first-order harmonic-number binomial identities derived from Frisch's
identity (`main.tex`, Section 2, lines 230–303).

Using bounded positive-index binomial inversion (`Combinatorics.sum_Icc_neg_one_pow_choose_eq`,
`Combinatorics.sum_Icc_neg_one_pow_choose_eq_of_zero`, and
`Combinatorics.sum_neg_one_pow_choose_eq_of_eq_on_pos`) together with specialization of the upper-
and lower-parameter derivative identities from `Papers.arxiv_2405_10978.Frisch`
(`frisch_identity`, `frisch_deriv_b_nat`, `frisch_deriv_c`, and
`sum_neg_one_pow_succ_choose_mul_harmonicNumber_add`), we obtain bounded reciprocal-binomial
harmonic sums for `Complex.gammaChoose` and `Complex.harmonicNumber`, linear- and
quadratic-denominator harmonic transforms, and the weighted `H_k` binomial transform.

## Main declarations

- **Bounded reciprocal-binomial sums**:
  `sum_Icc_neg_one_pow_choose_div_mul_gammaChoose`,
  `sum_Icc_neg_one_pow_choose_div_mul_add_choose`,
  `sum_Icc_neg_one_pow_choose_div_mul_add_choose_rat`.
- **Self-specialization of Frisch's identity and `H_{k+b}` transform**:
  `sum_neg_one_pow_choose_div_gammaChoose_nat`,
  `sum_neg_one_pow_choose_div_gammaChoose_mul_harmonicNumber`.
- **Linear- and quadratic-denominator harmonic transforms**:
  `sum_neg_one_pow_choose_div_add`,
  `sum_Icc_neg_one_pow_choose_mul_div_add_sq`,
  `sum_Icc_neg_one_pow_choose_mul_div_add_nat_sq`,
  `sum_Icc_neg_one_pow_choose_mul_div_add_nat_sq_rat`,
  `sum_neg_one_pow_choose_mul_div_add_sq`,
  `sum_neg_one_pow_choose_mul_nat_div_add_sq`.
- **Weighted `H_k` binomial transform**:
  `sum_neg_one_pow_sub_one_choose_div_gammaChoose_mul_harmonic`.

## Source correspondence

- `main.tex` (all declarations in
  `namespace Papers.arxiv_2405_10978`):
  - Section 2, Corollary (`\label{eq.auhzvb5}` and line 237, lines 230–239):
    `sum_Icc_neg_one_pow_choose_div_mul_gammaChoose`,
    `sum_Icc_neg_one_pow_choose_div_mul_add_choose`,
    `sum_Icc_neg_one_pow_choose_div_mul_add_choose_rat`.
  - Section 2, Corollary (`\label{cor_id2}` and `\label{eq.twi4acl}`, lines 241–258):
    `sum_neg_one_pow_choose_div_gammaChoose_nat`,
    `sum_neg_one_pow_choose_div_gammaChoose_mul_harmonicNumber`.
  - Section 2, Corollary (`\label{cor_id3}`, and line 267,
    lines 260–280) and Remark (lines 282–292):
    `sum_neg_one_pow_choose_div_add`,
    `sum_Icc_neg_one_pow_choose_mul_div_add_sq`,
    `sum_Icc_neg_one_pow_choose_mul_div_add_nat_sq`,
    `sum_Icc_neg_one_pow_choose_mul_div_add_nat_sq_rat`,
    `sum_neg_one_pow_choose_mul_div_add_sq`,
    `sum_neg_one_pow_choose_mul_nat_div_add_sq`.
  - Section 2, Theorem (`\label{eq.hzbwh6o}`, lines 294–303):
    `sum_neg_one_pow_sub_one_choose_div_gammaChoose_mul_harmonic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_10978

open Complex PaperLib

/-! ### Private pole-avoidance, sign, and inversion helpers -/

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

private lemma natCast_add_one_ne_neg_nat (n : ℕ) : ∀ m : ℕ, (n : ℂ) + 1 ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg Complex.re hm
  simp only [add_re, natCast_re, one_re, neg_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]

private lemma zero_add_one_ne_neg_nat : ∀ m : ℕ, (0 : ℂ) + 1 ≠ -(m : ℂ) := by
  simpa using natCast_add_one_ne_neg_nat 0

private lemma natCast_add_ne_zero_of_pos {b : ℂ} (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ))
    {n : ℕ} (hn : 1 ≤ n) : (n : ℂ) + b ≠ 0 := by
  intro h
  apply hb (n - 1)
  have hn1 : (n : ℂ) = ((n - 1 : ℕ) : ℂ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hn).symm
  linear_combination h - hn1

private lemma neg_one_zpow_sub_one (k : ℕ) : (-1 : ℂ) ^ ((k : ℤ) - 1) = (-1 : ℂ) ^ (k + 1) := by
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one, pow_succ]
  ring

private lemma sum_neg_one_pow_choose_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) = 0 := by
  have h := Combinatorics.altBinomialTransform_const (1 : ℂ) n
  rw [Combinatorics.altBinomialTransform_ring_apply, ite_eq_right (Nat.ne_of_gt hn)] at h
  simpa only [mul_one] using h

private lemma sum_Icc_neg_one_pow_succ_choose_eq_sub (φ g : ℕ → ℂ) (n : ℕ)
    (hpos : ∀ k ≤ n, 1 ≤ k →
      ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (j + 1) * (k.choose j : ℂ) * φ j = g k) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) * g k = φ n - φ 0 := by
  let f : ℕ → ℂ := fun j ↦ -(φ j - φ 0)
  have hf0 : f 0 = 0 := by simp [f]
  have hinv := Combinatorics.sum_Icc_neg_one_pow_choose_eq_of_zero (R := ℂ) (f := f) (g := g)
    hf0 (n := n) fun k hk hk1 ↦ by
      rw [← Combinatorics.sum_range_neg_one_pow_choose_eq_sum_Icc hf0]
      have hsplit : (∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) * f j) =
          (∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (j + 1) * (k.choose j : ℂ) * φ j) +
            φ 0 * ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [f, pow_succ]
        ring
      rw [hsplit, hpos k hk hk1, sum_neg_one_pow_choose_zero hk1, mul_zero, add_zero]
  have hneg : (∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) * g k) =
      -∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (n.choose k : ℂ) * g k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]
    ring
  rw [hneg, hinv]
  simp [f]

private lemma frisch_deriv_c_self {n : ℕ} {b : ℂ} (hn : 1 ≤ n)
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (k + 1) * ((n.choose k : ℂ) / gammaChoose (b + k) k) *
          ((harmonic k : ℂ) - harmonicNumber b) =
      (1 / ((n : ℂ) + b)) * ((n : ℂ) / ((n : ℂ) + b) + b * harmonicNumber (n + b)) := by
  have hbb : ∀ m : ℕ, b - b + 1 ≠ -(m : ℂ) := by
    simpa only [sub_self] using zero_add_one_ne_neg_nat
  have h := frisch_deriv_c hn hb hb hbb
  have hnb_ne : Gamma ((n : ℂ) + b + 1) ≠ 0 :=
    Gamma_ne_zero (natCast_add_add_one_ne_neg_nat hb n)
  have hlhs : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (k + 1) * ((n.choose k : ℂ) / gammaChoose (b + k) k) *
        ((harmonic k : ℂ) - harmonicNumber b)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (k + 1) * ((n.choose k : ℂ) / gammaChoose (b + k) b) *
          (harmonicNumber (k + b - b) - harmonicNumber b) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [gammaChoose_add_right_comm b k, add_sub_cancel_right, harmonicNumber_natCast]
  rw [hlhs, h, gammaChoose_self hnb_ne, mul_one, sub_self, harmonicNumber_zero, sub_zero]

/-! ### Bounded reciprocal-binomial sums and self-specialization of Frisch's identity -/

/-- Positive-index bounded reciprocal-binomial sum: for every `n : ℕ` and `b ∈ ℂ \ ℤ⁻`,
`∑ k ∈ Finset.Icc 1 n, (-1)^(k + 1) * (n.choose k / (k * gammaChoose (k + b) k)) =
harmonicNumber (n + b) - harmonicNumber b`. -/
theorem sum_Icc_neg_one_pow_choose_div_mul_gammaChoose (n : ℕ) {b : ℂ}
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ (k + 1) * ((n.choose k : ℂ) / ((k : ℂ) * gammaChoose (k + b) k)) =
      harmonicNumber (n + b) - harmonicNumber b := by
  have hinv := sum_Icc_neg_one_pow_succ_choose_eq_sub
    (fun j ↦ harmonicNumber (j + b))
    (fun k ↦ 1 / ((k : ℂ) * gammaChoose (k + b) k)) n fun k _ hk1 ↦ by
      simpa only [mul_assoc] using sum_neg_one_pow_succ_choose_mul_harmonicNumber_add hk1 hb
  have hcongr : (∑ k ∈ Finset.Icc 1 n,
      (-1 : ℂ) ^ (k + 1) * ((n.choose k : ℂ) / ((k : ℂ) * gammaChoose (k + b) k))) =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) * (1 / ((k : ℂ) * gammaChoose (k + b) k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hcongr, hinv, Nat.cast_zero, zero_add]

/-- Integer specialization of `sum_Icc_neg_one_pow_choose_div_mul_gammaChoose` at `b = n`
over `ℂ`:
`∑ k ∈ Finset.Icc 1 n, (-1)^(k + 1) * (n.choose k / (k * (k + n).choose k)) =
harmonic (2 * n) - harmonic n`. -/
theorem sum_Icc_neg_one_pow_choose_div_mul_add_choose (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ (k + 1) * ((n.choose k : ℂ) / ((k : ℂ) * ((k + n).choose k : ℂ))) =
      (harmonic (2 * n) : ℂ) - (harmonic n : ℂ) := by
  have h := sum_Icc_neg_one_pow_choose_div_mul_gammaChoose n (natCast_add_one_ne_neg_nat n)
  have hlhs : (∑ k ∈ Finset.Icc 1 n,
      (-1 : ℂ) ^ (k + 1) * ((n.choose k : ℂ) / ((k : ℂ) * ((k + n).choose k : ℂ)))) =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ (k + 1) * ((n.choose k : ℂ) / ((k : ℂ) * gammaChoose (k + n) k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (k : ℂ) + (n : ℂ) = ((k + n : ℕ) : ℂ) by push_cast; rfl, gammaChoose_natCast]
  rw [hlhs, h, show (n : ℂ) + (n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; ring,
    harmonicNumber_natCast, harmonicNumber_natCast]

/-- Integer specialization of `sum_Icc_neg_one_pow_choose_div_mul_gammaChoose` at `b = n`
over `ℚ`:
`∑ k ∈ Finset.Icc 1 n, (-1)^(k + 1) * (n.choose k / (k * (k + n).choose k)) =
harmonic (2 * n) - harmonic n`. -/
theorem sum_Icc_neg_one_pow_choose_div_mul_add_choose_rat (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ (k + 1) * ((n.choose k : ℚ) / ((k : ℚ) * ((k + n).choose k : ℚ))) =
      harmonic (2 * n) - harmonic n := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  exact sum_Icc_neg_one_pow_choose_div_mul_add_choose n

/-- Self-specialization of Frisch's identity at `c = b`: for `1 ≤ n` and `b ∈ ℂ \ ℤ⁻`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * (n.choose k / gammaChoose (b + k) k) = b / (n + b)`. -/
theorem sum_neg_one_pow_choose_div_gammaChoose_nat {n : ℕ} {b : ℂ} (hn : 1 ≤ n)
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) k) =
      b / ((n : ℂ) + b) := by
  have hbb : ∀ m : ℕ, b - b + 1 ≠ -(m : ℂ) := by
    simpa only [sub_self] using zero_add_one_ne_neg_nat
  have h := frisch_identity hn hb hb hbb
  have hnb_ne : Gamma ((n : ℂ) + b + 1) ≠ 0 :=
    Gamma_ne_zero (natCast_add_add_one_ne_neg_nat hb n)
  have hlhs : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) k)) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) b) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [gammaChoose_add_right_comm b k]
  rw [hlhs, h, sub_self, gammaChoose_zero_right hnb_ne, inv_one, mul_one]

/-- Weighted harmonic-number sum from `frisch_deriv_c`, `frisch_deriv_b_nat`, and
`sum_neg_one_pow_choose_div_gammaChoose_nat`: for `1 ≤ n` and `b ∈ ℂ \ ℤ⁻`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * (n.choose k / gammaChoose (k + b) k) *
harmonicNumber (k + b) = (b / (n + b)) * harmonicNumber b - n / (n + b)^2`. -/
theorem sum_neg_one_pow_choose_div_gammaChoose_mul_harmonicNumber {n : ℕ} {b : ℂ} (hn : 1 ≤ n)
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (k + b) k) * harmonicNumber (k + b) =
      (b / ((n : ℂ) + b)) * harmonicNumber b - (n : ℂ) / ((n : ℂ) + b) ^ 2 := by
  have hc := frisch_deriv_c_self hn hb
  have hb_deriv := frisch_deriv_b_nat hn hb
  have hsum_eq := sum_neg_one_pow_choose_div_gammaChoose_nat hn hb
  have hnb : (n : ℂ) + b ≠ 0 := natCast_add_ne_zero_of_pos hb hn
  have hSk : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) k) * (harmonic k : ℂ)) =
      (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (k + b) k) *
            harmonicNumber (k + b)) -
        (b / ((n : ℂ) + b)) * harmonicNumber (n + b) := by
    have hdiff : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) k) *
          (harmonicNumber (k + b) - (harmonic k : ℂ))) =
        (∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (k + b) k) *
              harmonicNumber (k + b)) -
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) k) * (harmonic k : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_comm (k : ℂ) b]
      ring
    rw [hb_deriv] at hdiff
    linear_combination hdiff
  have hsplit : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (k + 1) * ((n.choose k : ℂ) / gammaChoose (b + k) k) *
        ((harmonic k : ℂ) - harmonicNumber b)) =
      -(∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) k) * (harmonic k : ℂ)) +
        harmonicNumber b * (b / ((n : ℂ) + b)) := by
    rw [← hsum_eq, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]
    ring
  rw [hsplit, hSk] at hc
  have hcalc : (1 / ((n : ℂ) + b)) * ((n : ℂ) / ((n : ℂ) + b) + b * harmonicNumber (n + b)) =
      (b / ((n : ℂ) + b)) * harmonicNumber (n + b) + (n : ℂ) / ((n : ℂ) + b) ^ 2 := by
    field_simp [hnb]
    ring
  rw [hcalc] at hc
  linear_combination -hc

/-! ### Linear- and quadratic-denominator alternating harmonic sums -/

/-- Alternating binomial sum with linear denominator `1 / (k + b)`: for every `n : ℕ` and
`b ∈ ℂ \ ℤ⁻` with `b ≠ 0`,
`∑ k ∈ Finset.range (n + 1), n.choose k * (-1)^k * (1 / (k + b)) =
1 / (b * gammaChoose (n + b) b)`. -/
theorem sum_neg_one_pow_choose_div_add (n : ℕ) {b : ℂ}
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) (hb0 : b ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k * (1 / ((k : ℂ) + b)) =
      1 / (b * gammaChoose ((n : ℂ) + b) b) := by
  let f : ℕ → ℂ := fun k ↦ 1 / gammaChoose (b + k) k
  let g : ℕ → ℂ := fun k ↦ b / ((k : ℂ) + b)
  have hb_ne : Gamma (b + 1) ≠ 0 := Gamma_ne_zero hb
  have hnb_ne : gammaChoose ((n : ℂ) + b) b ≠ 0 :=
    gammaChoose_ne_zero (natCast_add_add_one_ne_neg_nat hb n) hb
      (by simpa only [add_sub_cancel_right] using natCast_add_one_ne_neg_nat n)
  have h0 : g 0 = f 0 := by
    simp only [g, f, Nat.cast_zero, zero_add, add_zero, gammaChoose_zero_right hb_ne, div_one,
      div_self hb0]
  have hinv := Combinatorics.sum_neg_one_pow_choose_eq_of_eq_on_pos (R := ℂ) h0 (n := n)
    fun k _ hk1 ↦ by
      have hsum := sum_neg_one_pow_choose_div_gammaChoose_nat hk1 hb
      dsimp only [g]
      rw [← hsum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [f]
      ring
  have hmul : b * ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * (-1 : ℂ) ^ k * (1 / ((k : ℂ) + b)) =
      1 / gammaChoose ((n : ℂ) + b) b := by
    rw [Finset.mul_sum]
    have hcongr : (∑ k ∈ Finset.range (n + 1),
        b * ((n.choose k : ℂ) * (-1 : ℂ) ^ k * (1 / ((k : ℂ) + b)))) =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * g k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [g]
      ring
    rw [hcongr, hinv]
    simp only [f, add_comm b (n : ℂ), gammaChoose_add_right_comm]
  calc
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k * (1 / ((k : ℂ) + b))
        = (1 / gammaChoose ((n : ℂ) + b) b) / b := (eq_div_iff hb0).mpr (by rw [mul_comm, hmul])
    _ = 1 / (b * gammaChoose ((n : ℂ) + b) b) := by
          rw [div_div, mul_comm (gammaChoose ((n : ℂ) + b) b) b]

/-- Positive-index alternating binomial sum with `k / (k + b)^2`: for every `n : ℕ` and
`b ∈ ℂ \ ℤ⁻`,
`∑ k ∈ Finset.Icc 1 n, n.choose k * (-1)^(k + 1) * (k / (k + b)^2) =
(harmonicNumber (n + b) - harmonicNumber b) / gammaChoose (n + b) n`. -/
theorem sum_Icc_neg_one_pow_choose_mul_div_add_sq (n : ℕ) {b : ℂ}
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * ((k : ℂ) / ((k : ℂ) + b) ^ 2) =
      (harmonicNumber (n + b) - harmonicNumber b) / gammaChoose (n + b) n := by
  by_cases hb0 : b = 0
  · subst hb0
    have h := sum_Icc_neg_one_pow_choose_div_mul_gammaChoose n hb
    have hnb_ne : Gamma ((n : ℂ) + 1) ≠ 0 := Gamma_ne_zero (natCast_add_one_ne_neg_nat n)
    have hlhs : (∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * ((k : ℂ) / ((k : ℂ) + 0) ^ 2)) =
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ (k + 1) * ((n.choose k : ℂ) / ((k : ℂ) * gammaChoose (k + 0) k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk_ne : Gamma ((k : ℂ) + 1) ≠ 0 := Gamma_ne_zero (natCast_add_one_ne_neg_nat k)
      rw [add_zero, gammaChoose_self hk_ne, mul_one, sq]
      field_simp [hk0]
    rw [hlhs, h, add_zero, gammaChoose_self hnb_ne, div_one]
  · let f : ℕ → ℂ := fun k ↦ harmonicNumber (k + b) / gammaChoose (k + b) k
    let g : ℕ → ℂ := fun k ↦
      (b / ((k : ℂ) + b)) * harmonicNumber b - (k : ℂ) / ((k : ℂ) + b) ^ 2
    have hb_ne : Gamma (b + 1) ≠ 0 := Gamma_ne_zero hb
    have h0 : g 0 = f 0 := by
      simp only [g, f, Nat.cast_zero, zero_add, div_self hb0, one_mul, zero_div, sub_zero,
        gammaChoose_zero_right hb_ne, div_one]
    have hinv := Combinatorics.sum_neg_one_pow_choose_eq_of_eq_on_pos (R := ℂ) h0 (n := n)
      fun k _ hk1 ↦ by
        have hsum := sum_neg_one_pow_choose_div_gammaChoose_mul_harmonicNumber hk1 hb
        dsimp only [g]
        rw [← hsum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [f]
        ring
    have hsplit : (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * g k) =
        b * harmonicNumber b *
            (∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℂ) * (-1 : ℂ) ^ k * (1 / ((k : ℂ) + b))) +
          ∑ k ∈ Finset.Icc 1 n,
            (n.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * ((k : ℂ) / ((k : ℂ) + b) ^ 2) := by
      have hterm1 : (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (n.choose k : ℂ) * ((b / ((k : ℂ) + b)) * harmonicNumber b)) =
          b * harmonicNumber b *
            ∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℂ) * (-1 : ℂ) ^ k * (1 / ((k : ℂ) + b)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have hterm2 : (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (n.choose k : ℂ) * ((k : ℂ) / ((k : ℂ) + b) ^ 2)) =
          -∑ k ∈ Finset.Icc 1 n,
            (n.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * ((k : ℂ) / ((k : ℂ) + b) ^ 2) := by
        rw [Combinatorics.sum_range_neg_one_pow_choose_eq_sum_Icc
          (f := fun k ↦ (k : ℂ) / ((k : ℂ) + b) ^ 2) (by simp), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ]
        ring
      have hsub : (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * g k) =
          (∑ k ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ k * (n.choose k : ℂ) * ((b / ((k : ℂ) + b)) * harmonicNumber b)) -
            ∑ k ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ k * (n.choose k : ℂ) * ((k : ℂ) / ((k : ℂ) + b) ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [g]
        ring
      rw [hsub, hterm1, hterm2]
      ring
    rw [hsplit, sum_neg_one_pow_choose_div_add n hb hb0] at hinv
    have hgc_ne : gammaChoose ((n : ℂ) + b) n ≠ 0 := by
      rw [← gammaChoose_add_right_comm n b]
      exact gammaChoose_ne_zero (natCast_add_add_one_ne_neg_nat hb n) hb
        (by simpa only [add_sub_cancel_right] using natCast_add_one_ne_neg_nat n)
    have hfrac : b * harmonicNumber b * (1 / (b * gammaChoose ((n : ℂ) + b) b)) =
        harmonicNumber b / gammaChoose ((n : ℂ) + b) n := by
      rw [gammaChoose_add_right_comm n b]
      field_simp [hb0, hgc_ne]
    rw [hfrac] at hinv
    simp only [f] at hinv
    rw [sub_div]
    linear_combination hinv

/-- Integer specialization of `sum_Icc_neg_one_pow_choose_mul_div_add_sq` at `b = n`
over `ℂ`:
`∑ k ∈ Finset.Icc 1 n, n.choose k * (-1)^(k + 1) * (k / (k + n)^2) =
(harmonic (2 * n) - harmonic n) / (2 * n).choose n`. -/
theorem sum_Icc_neg_one_pow_choose_mul_div_add_nat_sq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * ((k : ℂ) / ((k : ℂ) + n) ^ 2) =
      ((harmonic (2 * n) : ℂ) - (harmonic n : ℂ)) / ((2 * n).choose n : ℂ) := by
  have h := sum_Icc_neg_one_pow_choose_mul_div_add_sq n (natCast_add_one_ne_neg_nat n)
  rwa [show (n : ℂ) + (n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; ring,
    harmonicNumber_natCast, harmonicNumber_natCast, gammaChoose_natCast] at h

/-- Integer specialization of `sum_Icc_neg_one_pow_choose_mul_div_add_sq` at `b = n`
over `ℚ`:
`∑ k ∈ Finset.Icc 1 n, n.choose k * (-1)^(k + 1) * (k / (k + n)^2) =
(harmonic (2 * n) - harmonic n) / (2 * n).choose n`. -/
theorem sum_Icc_neg_one_pow_choose_mul_div_add_nat_sq_rat (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℚ) * (-1 : ℚ) ^ (k + 1) * ((k : ℚ) / ((k : ℚ) + n) ^ 2) =
      (harmonic (2 * n) - harmonic n) / ((2 * n).choose n : ℚ) := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  exact sum_Icc_neg_one_pow_choose_mul_div_add_nat_sq n

/-- Remark identity for `b / (b + k)^2`: for every `n : ℕ` and `b ∈ ℂ \ ℤ⁻` with `b ≠ 0`,
`∑ k ∈ Finset.range (n + 1), n.choose k * (-1)^k * (b / (b + k)^2) =
(harmonicNumber (n + b) - harmonicNumber (b - 1)) / gammaChoose (n + b) n`. -/
theorem sum_neg_one_pow_choose_mul_div_add_sq (n : ℕ) {b : ℂ}
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) (hb0 : b ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k * (b / (b + k) ^ 2) =
      (harmonicNumber (n + b) - harmonicNumber (b - 1)) / gammaChoose (n + b) n := by
  have h := sum_neg_one_pow_choose_div_add_sq n hb hb0
  have hshift := gammaChoose_add_one_right (r := (n : ℂ) + b) (s := (n : ℂ))
    (by exact_mod_cast Nat.succ_ne_zero n)
    (by rw [add_sub_cancel_left]; exact hb0)
  have hgc_ne : gammaChoose ((n : ℂ) + b) n ≠ 0 := by
    rw [← gammaChoose_add_right_comm n b]
    exact gammaChoose_ne_zero (natCast_add_add_one_ne_neg_nat hb n) hb
      (by simpa only [add_sub_cancel_right] using natCast_add_one_ne_neg_nat n)
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hmul : b * ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * ((n.choose k : ℂ) / (b + k) ^ 2) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k * (b / (b + k) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [← hmul, h]
  rw [show (n : ℂ) + b - n = b by ring] at hshift
  rw [hshift]
  field_simp [hb0, hn1, hgc_ne]

/-- Remark identity for `k / (b + k)^2`: for every `n : ℕ` and `b ∈ ℂ \ ℤ⁻`,
`∑ k ∈ Finset.range (n + 1), n.choose k * (-1)^k * (k / (b + k)^2) =
(-harmonicNumber (n + b) + harmonicNumber b) / gammaChoose (n + b) n`. -/
theorem sum_neg_one_pow_choose_mul_nat_div_add_sq (n : ℕ) {b : ℂ}
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k * ((k : ℂ) / (b + k) ^ 2) =
      (-harmonicNumber (n + b) + harmonicNumber b) / gammaChoose (n + b) n := by
  have h := sum_Icc_neg_one_pow_choose_mul_div_add_sq n hb
  have hlhs : (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * (-1 : ℂ) ^ k * ((k : ℂ) / (b + k) ^ 2)) =
      -∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * ((k : ℂ) / ((k : ℂ) + b) ^ 2) := by
    have hcongr : (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * (-1 : ℂ) ^ k * ((k : ℂ) / (b + k) ^ 2)) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (n.choose k : ℂ) * ((k : ℂ) / (b + k) ^ 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hcongr, Combinatorics.sum_range_neg_one_pow_choose_eq_sum_Icc
      (f := fun k ↦ (k : ℂ) / (b + k) ^ 2) (by simp), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ, add_comm b (k : ℂ)]
    ring
  rw [hlhs, h]
  ring

/-! ### Weighted `H_k` transform -/

/-- Weighted harmonic-number sum: for `1 ≤ n` and `b ∈ ℂ \ ℤ⁻`,
`∑ k ∈ Finset.range (n + 1), (-1)^((k : ℤ) - 1) * (n.choose k / gammaChoose (b + k) k) *
harmonic k = (b / (n + b)) * (harmonicNumber (n + b) - harmonicNumber b) + n / (n + b)^2`. -/
theorem sum_neg_one_pow_sub_one_choose_div_gammaChoose_mul_harmonic {n : ℕ} {b : ℂ}
    (hn : 1 ≤ n) (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ ((k : ℤ) - 1) * ((n.choose k : ℂ) / gammaChoose (b + k) k) *
          (harmonic k : ℂ) =
      (b / ((n : ℂ) + b)) * (harmonicNumber (n + b) - harmonicNumber b) +
        (n : ℂ) / ((n : ℂ) + b) ^ 2 := by
  have hc := frisch_deriv_c_self hn hb
  have hsum := sum_neg_one_pow_choose_div_gammaChoose_nat hn hb
  have hnb : (n : ℂ) + b ≠ 0 := natCast_add_ne_zero_of_pos hb hn
  have hsplit : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (k + 1) * ((n.choose k : ℂ) / gammaChoose (b + k) k) *
        ((harmonic k : ℂ) - harmonicNumber b)) =
      (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ ((k : ℤ) - 1) * ((n.choose k : ℂ) / gammaChoose (b + k) k) *
            (harmonic k : ℂ)) +
        harmonicNumber b *
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ k * ((n.choose k : ℂ) / gammaChoose (b + k) k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_one_zpow_sub_one, pow_succ]
    ring
  rw [hsplit, hsum] at hc
  have hrhs : (1 / ((n : ℂ) + b)) * ((n : ℂ) / ((n : ℂ) + b) + b * harmonicNumber (n + b)) -
      harmonicNumber b * (b / ((n : ℂ) + b)) =
      (b / ((n : ℂ) + b)) * (harmonicNumber (n + b) - harmonicNumber b) +
        (n : ℂ) / ((n : ℂ) + b) ^ 2 := by
    field_simp [hnb]
    ring
  rw [← hrhs, ← hc]
  ring

end Papers.arxiv_2405_10978
