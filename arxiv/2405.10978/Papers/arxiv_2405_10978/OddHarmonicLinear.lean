module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke and Robert Frontczak,
   "Some notes on an identity of Frisch", arXiv:2405.10978v3, https://arxiv.org/abs/2405.10978v3.
   Original paper copyright (c) 2024 Kunle Adegoke and Robert Frontczak, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2405_10978.Frisch
public import Papers.arxiv_2405_10978.HarmonicIdentities

import PaperLib.Combinatorics.Enumerative.BinomialTransform

/-!
# Linear Odd-Harmonic Binomial Identities (`arXiv:2405.10978v3`)

This module formalizes the first part of Section 3 ("Some identities involving odd harmonic
numbers") of Kunle Adegoke and Robert Frontczak, "Some notes on an identity of Frisch"
(`main.tex`, lines 412–551).

Working directly with canonical carriers (`harmonic`, `Harmonic.oddHarmonic`,
`Complex.harmonicNumber`, `Complex.gammaChoose`, and `Real.gammaChoose`), we record the even/odd
harmonic splitting relations, the half-integer complex harmonic-number evaluations on the domain
`n : ℕ` where `O_n` (`Harmonic.oddHarmonic n 1`) is defined together with the full integer shift
recurrence on `ℤ` and the boundary evaluation at `n = -1`, Gould's half-integer generalized
binomial identities, and four theorems of linear odd-harmonic alternating binomial transforms
obtained from `sum_neg_one_pow_choose_div_add_sq`, `sum_neg_one_pow_choose_div_add`,
`frisch_deriv_c`, `sum_neg_one_pow_succ_choose_mul_harmonicNumber_add`,
`sum_Icc_neg_one_pow_choose_mul_div_add_sq`, and bounded binomial inversion
(`Combinatorics.altBinomialTransform` / `Combinatorics.sum_Icc_neg_one_pow_choose_eq`).

## Main declarations

- **Harmonic and odd-harmonic splitting relations**:
  `harmonic_two_mul_eq_half_add_oddHarmonic`, `harmonic_two_mul_sub_one_eq_half_add_oddHarmonic`.
- **Half-integer harmonic-number identities**:
  `harmonicNumber_nat_sub_half_eq`, `harmonicNumber_nat_sub_half_sub_neg_half`,
  `harmonicNumber_nat_sub_half_sub_half`, `harmonicNumber_nat_add_half_sub_neg_half`,
  `harmonicNumber_nat_add_half_sub_half`, `harmonicNumber_int_add_half_sub_int_sub_half`,
  `harmonicNumber_nat_add_half_sub_nat_sub_half`, `harmonicNumber_nat_sub_half_sub_neg_three_half`,
  `harmonicNumber_nat_add_half_sub_neg_three_half`,
  `harmonicNumber_neg_one_sub_half_sub_neg_half_ne_zero`.
- **Gould's half-integer binomial identities**:
  `gould_gammaChoose_nat_add_half`, `gould_gammaChoose_nat_sub_half`,
  `gould_gammaChoose_nat_one_half`, `gould_gammaChoose_nat_neg_one_half`,
  `gould_gammaChoose_nat_sub_half_succ_eq_gamma`, `gould_gammaChoose_nat_sub_half_succ`.
- **Quadratic odd-denominator and inverse odd-harmonic sums**:
  `sum_neg_one_pow_choose_div_two_mul_add_one_sq`,
  `sum_neg_one_pow_choose_mul_oddHarmonic_succ_div_central`,
  `sum_neg_one_pow_sub_one_choose_div_two_mul_sub_one_sq`,
  `sum_neg_one_pow_sub_one_choose_two_pow_div_central`,
  `sum_neg_one_pow_sub_one_choose_two_pow_div_central_rat`,
  `sum_neg_one_pow_sub_one_choose_mul_oddHarmonic_div_central`.
- **Weighted central-binomial odd-harmonic sums**:
  `sum_neg_one_pow_succ_choose_mul_central_mul_oddHarmonic_succ`,
  `sum_neg_one_pow_succ_choose_mul_gammaChoose_mul_oddHarmonic`,
  `sum_Icc_neg_one_pow_succ_choose_mul_central_sub_one_mul_oddHarmonic`,
  `sum_neg_one_pow_succ_choose_mul_central_succ_mul_oddHarmonic_succ_sub_one`,
  `sum_neg_one_pow_succ_choose_mul_central_mul_oddHarmonic_sub_one`.
- **Pure odd-harmonic and inverse central-binomial transforms**:
  `sum_Icc_neg_one_pow_succ_choose_mul_oddHarmonic`,
  `sum_Icc_neg_one_pow_succ_choose_two_pow_div_mul_central`,
  `sum_neg_one_pow_succ_choose_mul_oddHarmonic_succ`,
  `sum_Icc_neg_one_pow_succ_choose_two_pow_div_odd_mul_central`.
- **Linear-numerator odd-denominator sums and transforms**:
  `sum_Icc_neg_one_pow_succ_choose_mul_div_two_mul_add_one_sq`,
  `sum_Icc_neg_one_pow_succ_choose_mul_div_two_mul_sub_one_sq`,
  `sum_Icc_neg_one_pow_sub_one_choose_mul_oddHarmonic_succ_sub_one_div`,
  `sum_Icc_neg_one_pow_succ_choose_mul_oddHarmonic_div_central`.

## Source correspondence

- `main.tex`, Section 3 (lines 412–551; all declarations in
  `namespace Papers.arxiv_2405_10978`):
  - Equation `\label{eq.h9wjxs0}` (lines 418–421):
    `harmonic_two_mul_eq_half_add_oddHarmonic`, `harmonic_two_mul_sub_one_eq_half_add_oddHarmonic`.
  - Lemma 1 `\label{lem.czxfdu7}` (`\label{eq.plh634k}`, lines 424–442):
    `harmonicNumber_nat_sub_half_eq`,
    `harmonicNumber_nat_sub_half_sub_neg_half`, `harmonicNumber_nat_sub_half_sub_half`,
    `harmonicNumber_nat_add_half_sub_neg_half`, `harmonicNumber_nat_add_half_sub_half`,
    `harmonicNumber_int_add_half_sub_int_sub_half`,
    `harmonicNumber_nat_add_half_sub_nat_sub_half`,
    `harmonicNumber_nat_sub_half_sub_neg_three_half`,
    `harmonicNumber_nat_add_half_sub_neg_three_half`,
    `harmonicNumber_neg_one_sub_half_sub_neg_half_ne_zero`.
  - Lemma 2 (Gould's identities, proof equation line 470,
    lines 444–472): `gould_gammaChoose_nat_add_half`, `gould_gammaChoose_nat_sub_half`,
    `gould_gammaChoose_nat_one_half`, `gould_gammaChoose_nat_neg_one_half`,
    `gould_gammaChoose_nat_sub_half_succ_eq_gamma`, `gould_gammaChoose_nat_sub_half_succ`.
  - Theorem `\label{main_odd1}` (`\label{eq.main_odd1_1}`, line 479, proof equation
    `\label{eq.xyz1}`, lines 474–501):
    `sum_neg_one_pow_choose_div_two_mul_add_one_sq`,
    `sum_neg_one_pow_choose_mul_oddHarmonic_succ_div_central`,
    `sum_neg_one_pow_sub_one_choose_div_two_mul_sub_one_sq`,
    `sum_neg_one_pow_sub_one_choose_two_pow_div_central`,
    `sum_neg_one_pow_sub_one_choose_two_pow_div_central_rat`,
    `sum_neg_one_pow_sub_one_choose_mul_oddHarmonic_div_central`.
  - Theorem `\label{main_odd2}` (`\label{eq.nh1vubi}`, lines 503–516):
    `sum_neg_one_pow_succ_choose_mul_central_mul_oddHarmonic_succ`,
    `sum_neg_one_pow_succ_choose_mul_gammaChoose_mul_oddHarmonic`,
    `sum_Icc_neg_one_pow_succ_choose_mul_central_sub_one_mul_oddHarmonic`,
    `sum_neg_one_pow_succ_choose_mul_central_succ_mul_oddHarmonic_succ_sub_one`,
    `sum_neg_one_pow_succ_choose_mul_central_mul_oddHarmonic_sub_one`.
  - Theorem `\label{main_odd3}` (`\label{eq.jm6rck7}`, lines 518–533):
    `sum_Icc_neg_one_pow_succ_choose_mul_oddHarmonic`,
    `sum_Icc_neg_one_pow_succ_choose_two_pow_div_mul_central`,
    `sum_neg_one_pow_succ_choose_mul_oddHarmonic_succ`,
    `sum_Icc_neg_one_pow_succ_choose_two_pow_div_odd_mul_central`.
  - Theorem `\label{main_odd4}` (lines 538, 540,
    and Remark lines 548–551, lines 535–551):
    `sum_Icc_neg_one_pow_succ_choose_mul_div_two_mul_add_one_sq`,
    `sum_Icc_neg_one_pow_succ_choose_mul_div_two_mul_sub_one_sq`,
    `sum_Icc_neg_one_pow_sub_one_choose_mul_oddHarmonic_succ_sub_one_div`,
    `sum_Icc_neg_one_pow_succ_choose_mul_oddHarmonic_div_central`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_10978

open Complex PaperLib

/-! ### Private pole-avoidance and algebraic helpers -/

private lemma half_add_one_ne_neg_nat : ∀ m : ℕ, (1 / 2 : ℂ) + 1 ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg Complex.re hm
  norm_num at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma neg_half_add_one_ne_neg_nat : ∀ m : ℕ, (-1 / 2 : ℂ) + 1 ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg Complex.re hm
  norm_num at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma zero_add_one_ne_neg_nat : ∀ m : ℕ, (0 : ℂ) + 1 ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg Complex.re hm
  norm_num at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma one_add_one_ne_neg_nat : ∀ m : ℕ, (1 : ℂ) + 1 ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg Complex.re hm
  norm_num at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma int_add_half_ne_neg_nat (n : ℤ) : ∀ m : ℕ, (n : ℂ) + 1 / 2 ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg Complex.re hm
  norm_num at hre
  have h2 : (2 * n + 1 : ℤ) = -(2 * (m : ℤ)) := by
    have : ((2 * n + 1 : ℤ) : ℝ) = (-(2 * (m : ℤ)) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  omega

private lemma neg_one_zpow_sub_one_real (k : ℕ) :
    (-1 : ℝ) ^ ((k : ℤ) - 1) = (-1 : ℝ) ^ (k + 1) := by
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one, pow_succ]
  ring

private lemma choose_two_mul_cast_ne_zero (n : ℕ) : (((2 * n).choose n : ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))

private lemma two_mul_nat_add_one_ne_zero_complex (n : ℕ) : (2 * (n : ℂ) + 1) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma two_mul_nat_sub_one_ne_zero_complex (n : ℕ) : (2 * (n : ℂ) - 1) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre
  have hn : (2 * n : ℤ) = 1 := by
    have : ((2 * n : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
    exact_mod_cast this
  omega

private lemma two_mul_nat_sub_one_ne_zero_real (n : ℕ) : (2 * (n : ℝ) - 1) ≠ 0 := by
  intro h
  have hn : (2 * n : ℤ) = 1 := by
    have : ((2 * n : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
    exact_mod_cast this
  omega

private lemma gammaChoose_nat_sub_half_self (n : ℕ) :
    gammaChoose ((n : ℂ) - 1 / 2) (n : ℂ) = ((2 * n).choose n : ℂ) / (2 : ℂ) ^ (2 * n) := by
  have hs := Complex.gammaChoose_nat_sub_half (r := n) (s := n) (le_refl n)
  rw [Nat.choose_self, Nat.sub_self, Nat.sub_self, Nat.choose_zero_right] at hs
  rw [hs]
  simp only [Nat.cast_one, div_one, one_div]
  ring

private lemma gammaChoose_nat_add_half_self (n : ℕ) :
    gammaChoose ((n : ℂ) + 1 / 2) (n : ℂ) =
      (2 * (n : ℂ) + 1) * ((2 * n).choose n : ℂ) / (2 : ℂ) ^ (2 * n) := by
  have hs := Complex.gammaChoose_nat_add_half (r := n) (s := n) (le_refl n)
  have h2n1 : (2 * n + 1).choose (2 * n) = 2 * n + 1 := by
    rw [← Nat.choose_symm (by omega : 2 * n ≤ 2 * n + 1), show 2 * n + 1 - 2 * n = 1 by omega,
      Nat.choose_one_right]
  rw [h2n1, Nat.choose_self] at hs
  rw [hs]
  push_cast
  ring

private lemma choose_two_mul_succ_cast_real (n : ℕ) :
    ((2 * (n + 1)).choose (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
  have hnat : (n + 1) * (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
    have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
      rw [← Nat.choose_symm (by omega : n ≤ 2 * n + 1), show 2 * n + 1 - n = n + 1 by omega]
    have h3 : (2 * n + 2).choose (n + 1) = 2 * (2 * n + 1).choose n := by
      rw [Nat.choose_succ_succ, hsym]
      omega
    have h4 : (n + 1) * (2 * n + 1).choose n = (2 * n + 1) * (2 * n).choose n := by
      have hmul := Nat.choose_mul_succ_eq (2 * n) n
      rw [show 2 * n + 1 - n = n + 1 by omega] at hmul
      linarith
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, h3]
    linarith
  have hcast : (((n : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ)) =
      2 * (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
    exact_mod_cast hnat
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]
  linarith

private lemma oddHarmonic_one_succ (n : ℕ) :
    Harmonic.oddHarmonic (n + 1) 1 = Harmonic.oddHarmonic n 1 + 1 / (2 * (n : ℝ) + 1) := by
  rw [Harmonic.oddHarmonic_succ, Real.rpow_neg_one, one_div]

private lemma sum_neg_one_pow_choose_zero_complex {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) = 0 := by
  have h := Combinatorics.altBinomialTransform_const (1 : ℂ) n
  rw [Combinatorics.altBinomialTransform_ring_apply] at h
  simp only [mul_one, show n ≠ 0 by omega, ↓reduceIte] at h
  exact h

private lemma sum_neg_one_pow_choose_zero_real {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) = 0 := by
  have h := Combinatorics.altBinomialTransform_const (1 : ℝ) n
  rw [Combinatorics.altBinomialTransform_ring_apply] at h
  simp only [mul_one, show n ≠ 0 by omega, ↓reduceIte] at h
  exact h

private lemma sum_Icc_neg_one_pow_succ_choose_eq_neg (n : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * g k =
      -∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k * (n.choose k : ℝ) * g k := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ]
  ring

private lemma sum_Icc_neg_one_pow_sub_one_choose_eq_neg (n : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (-1 : ℝ) ^ ((k : ℤ) - 1) * g k =
      -∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k * (n.choose k : ℝ) * g k := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_one_zpow_sub_one_real, pow_succ]
  ring

/-! ### Even/odd harmonic splitting relations -/

/-- Even-index harmonic splitting: for every `n : ℕ`,
`H_{2n} = (1 / 2) * H_n + O_n`. -/
theorem harmonic_two_mul_eq_half_add_oddHarmonic (n : ℕ) :
    (harmonic (2 * n) : ℝ) = (1 / 2 : ℝ) * (harmonic n : ℝ) + Harmonic.oddHarmonic n 1 := by
  rw [Harmonic.harmonic_two_mul]
  ring

/-- Odd-index harmonic splitting: for every `n ≥ 1`,
`H_{2n - 1} = (1 / 2) * H_{n - 1} + O_n`. -/
theorem harmonic_two_mul_sub_one_eq_half_add_oddHarmonic {n : ℕ} (hn : 1 ≤ n) :
    (harmonic (2 * n - 1) : ℝ) =
      (1 / 2 : ℝ) * (harmonic (n - 1) : ℝ) + Harmonic.oddHarmonic n 1 := by
  rw [Harmonic.harmonic_two_mul_sub_one hn]
  ring

/-! ### Half-integer complex harmonic-number identities -/

/-- Half-integer harmonic number `H_{n - 1/2} = 2 * O_n - 2 * log 2` for `n : ℕ`. -/
theorem harmonicNumber_nat_sub_half_eq (n : ℕ) :
    harmonicNumber ((n : ℂ) - 1 / 2) = 2 * (Harmonic.oddHarmonic n 1 : ℂ) - 2 * Complex.log 2 :=
  Complex.harmonicNumber_nat_sub_half n

/-- Half-integer harmonic difference `H_{n - 1/2} - H_{-1/2} = 2 * O_n` for `n : ℕ`. -/
theorem harmonicNumber_nat_sub_half_sub_neg_half (n : ℕ) :
    harmonicNumber ((n : ℂ) - 1 / 2) - harmonicNumber (-1 / 2) =
      2 * (Harmonic.oddHarmonic n 1 : ℂ) :=
  Complex.harmonicNumber_nat_sub_half_sub_neg_one_half n

/-- Half-integer harmonic difference `H_{n - 1/2} - H_{1/2} = 2 * (O_n - 1)` for `n : ℕ`. -/
theorem harmonicNumber_nat_sub_half_sub_half (n : ℕ) :
    harmonicNumber ((n : ℂ) - 1 / 2) - harmonicNumber (1 / 2) =
      2 * ((Harmonic.oddHarmonic n 1 : ℂ) - 1) :=
  Complex.harmonicNumber_nat_sub_half_sub_one_half n

/-- Half-integer harmonic difference `H_{n + 1/2} - H_{-1/2} = 2 * O_{n + 1}` for `n : ℕ`. -/
theorem harmonicNumber_nat_add_half_sub_neg_half (n : ℕ) :
    harmonicNumber ((n : ℂ) + 1 / 2) - harmonicNumber (-1 / 2) =
      2 * (Harmonic.oddHarmonic (n + 1) 1 : ℂ) :=
  Complex.harmonicNumber_nat_add_half_sub_neg_one_half n

/-- Half-integer harmonic difference `H_{n + 1/2} - H_{1/2} = 2 * (O_{n + 1} - 1)` for `n : ℕ`. -/
theorem harmonicNumber_nat_add_half_sub_half (n : ℕ) :
    harmonicNumber ((n : ℂ) + 1 / 2) - harmonicNumber (1 / 2) =
      2 * ((Harmonic.oddHarmonic (n + 1) 1 : ℂ) - 1) :=
  Complex.harmonicNumber_nat_add_half_sub_one_half n

/-- Full integer half-integer harmonic recurrence: for every `n : ℤ`,
`H_{n + 1/2} - H_{n - 1/2} = 2 / (2 * n + 1)`. -/
theorem harmonicNumber_int_add_half_sub_int_sub_half (n : ℤ) :
    harmonicNumber ((n : ℂ) + 1 / 2) - harmonicNumber ((n : ℂ) - 1 / 2) =
      2 / (2 * (n : ℂ) + 1) := by
  have hshift : ((n : ℂ) - 1 / 2) + 1 = (n : ℂ) + 1 / 2 := by ring
  have hpole : ∀ m : ℕ, ((n : ℂ) - 1 / 2) + 1 ≠ -(m : ℂ) := by
    rw [hshift]
    exact int_add_half_ne_neg_nat n
  have hrec := Complex.harmonicNumber_add_one hpole
  rw [hshift] at hrec
  rw [hrec, add_sub_cancel_left]
  have hden : 2 * (n : ℂ) + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
    have : (2 * n + 1 : ℤ) = 0 := by
      have : ((2 * n + 1 : ℤ) : ℝ) = (0 : ℤ) := by push_cast; linarith
      exact_mod_cast this
    omega
  field_simp [hden]

/-- Natural-number specialization of the half-integer harmonic recurrence:
`H_{n + 1/2} - H_{n - 1/2} = 2 / (2 * n + 1)` for `n : ℕ`. -/
theorem harmonicNumber_nat_add_half_sub_nat_sub_half (n : ℕ) :
    harmonicNumber ((n : ℂ) + 1 / 2) - harmonicNumber ((n : ℂ) - 1 / 2) =
      2 / (2 * (n : ℂ) + 1) :=
  Complex.harmonicNumber_nat_add_half_sub_nat_sub_half n

/-- Half-integer harmonic difference `H_{n - 1/2} - H_{-3/2} = 2 * (O_n - 1)` for `n : ℕ`. -/
theorem harmonicNumber_nat_sub_half_sub_neg_three_half (n : ℕ) :
    harmonicNumber ((n : ℂ) - 1 / 2) - harmonicNumber (-3 / 2) =
      2 * ((Harmonic.oddHarmonic n 1 : ℂ) - 1) :=
  Complex.harmonicNumber_nat_sub_half_sub_neg_three_halves n

/-- Half-integer harmonic difference `H_{n + 1/2} - H_{-3/2} = 2 * (O_{n + 1} - 1)`
for `n : ℕ`. -/
theorem harmonicNumber_nat_add_half_sub_neg_three_half (n : ℕ) :
    harmonicNumber ((n : ℂ) + 1 / 2) - harmonicNumber (-3 / 2) =
      2 * ((Harmonic.oddHarmonic (n + 1) 1 : ℂ) - 1) :=
  Complex.harmonicNumber_nat_add_half_sub_neg_three_halves n

/-- Sharpness witness at `n = -1`: `H_{-1 - 1/2} - H_{-1/2} = 2 ≠ 0`, showing that the
half-integer odd-harmonic identities require `n ≥ 0` under the standard empty-sum convention
`O_0 = 0`. -/
theorem harmonicNumber_neg_one_sub_half_sub_neg_half_ne_zero :
    harmonicNumber (((-1 : ℤ) : ℂ) - 1 / 2) - harmonicNumber (-1 / 2) = 2 ∧
      harmonicNumber (((-1 : ℤ) : ℂ) - 1 / 2) - harmonicNumber (-1 / 2) ≠ 0 := by
  have heq : harmonicNumber (((-1 : ℤ) : ℂ) - 1 / 2) - harmonicNumber (-1 / 2) = 2 := by
    rw [show ((-1 : ℤ) : ℂ) - 1 / 2 = (-3 / 2 : ℂ) by norm_num,
      Complex.harmonicNumber_neg_three_halves, Complex.harmonicNumber_neg_one_half]
    ring
  exact ⟨heq, by rw [heq]; norm_num⟩

/-! ### Gould's half-integer generalized binomial identities -/

/-- Gould's half-integer binomial identity for `gammaChoose (r + 1/2) s` (`0 ≤ s ≤ r`):
`gammaChoose (r + 1/2) s = (2r + 1).choose (2s) * (r.choose s)⁻¹ * 2 ^ (-(2s : ℤ)) *
(2s).choose s`. -/
theorem gould_gammaChoose_nat_add_half {r s : ℕ} (hsr : s ≤ r) :
    gammaChoose ((r : ℂ) + 1 / 2) (s : ℂ) =
      ((2 * r + 1).choose (2 * s) : ℂ) * ((r.choose s : ℂ))⁻¹ * (2 : ℂ) ^ (-(2 * s : ℤ)) *
        ((2 * s).choose s : ℂ) := by
  rw [Complex.gammaChoose_nat_add_half hsr,
    show -(2 * (s : ℤ)) = -((2 * s : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  simp only [div_eq_mul_inv]

/-- Gould's half-integer binomial identity for `gammaChoose (r - 1/2) s` (`0 ≤ s ≤ r`):
`gammaChoose (r - 1/2) s = r.choose s * ((2r - 2s).choose (r - s))⁻¹ * 2 ^ (-(2s : ℤ)) *
(2r).choose r`. -/
theorem gould_gammaChoose_nat_sub_half {r s : ℕ} (hsr : s ≤ r) :
    gammaChoose ((r : ℂ) - 1 / 2) (s : ℂ) =
      (r.choose s : ℂ) * (((2 * r - 2 * s).choose (r - s) : ℂ))⁻¹ * (2 : ℂ) ^ (-(2 * s : ℤ)) *
        ((2 * r).choose r : ℂ) := by
  rw [Complex.gammaChoose_nat_sub_half hsr,
    show -(2 * (s : ℤ)) = -((2 * s : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  simp only [div_eq_mul_inv]

/-- Gould's identity for `gammaChoose r (1/2)`:
`gammaChoose r (1/2) = 2 ^ (2r + 1) / (π * (2r).choose r)` for every `r : ℕ`. -/
theorem gould_gammaChoose_nat_one_half (r : ℕ) :
    gammaChoose (r : ℂ) (1 / 2) = 2 ^ (2 * r + 1) / ((Real.pi : ℂ) * ((2 * r).choose r : ℂ)) :=
  Complex.gammaChoose_nat_one_half r

/-- Gould's identity for `gammaChoose r (-1/2)`:
`gammaChoose r (-1/2) = 2 ^ (2r + 1) / (π * (2r + 1) * (2r).choose r)` for every `r : ℕ`. -/
theorem gould_gammaChoose_nat_neg_one_half (r : ℕ) :
    gammaChoose (r : ℂ) (-1 / 2) =
      2 ^ (2 * r + 1) / ((Real.pi : ℂ) * (2 * (r : ℂ) + 1) * ((2 * r).choose r : ℂ)) :=
  Complex.gammaChoose_nat_neg_one_half r

/-- Gamma-function representation of `gammaChoose (r - 1/2) (r + 1)`:
`gammaChoose (r - 1/2) (r + 1) = -(1 / 2) * (Gamma (r + 1/2) / ((r + 1)! * √π))`. -/
theorem gould_gammaChoose_nat_sub_half_succ_eq_gamma (r : ℕ) :
    gammaChoose ((r : ℂ) - 1 / 2) ((r : ℂ) + 1) =
      -(1 / 2 : ℂ) * (Complex.Gamma ((r : ℂ) + 1 / 2) /
        (((r + 1).factorial : ℂ) * (Real.sqrt Real.pi : ℂ))) := by
  rw [Complex.gammaChoose_def]
  have h1 : ((r : ℂ) - 1 / 2) + 1 = (r : ℂ) + 1 / 2 := by ring
  have h2 : ((r : ℂ) + 1) + 1 = ((r + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
  have h3 : ((r : ℂ) - 1 / 2) - ((r : ℂ) + 1) + 1 = (-1 / 2 : ℂ) := by ring
  have hGamma_half : Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    have h0 := Complex.Gamma_nat_add_half_eq_factorial 0
    simpa using h0
  have hGamma_neg_half : Complex.Gamma (-1 / 2 : ℂ) = -2 * (Real.sqrt Real.pi : ℂ) := by
    have hrec := Complex.Gamma_add_one (s := (-1 / 2 : ℂ)) (by norm_num)
    rw [show (-1 / 2 : ℂ) + 1 = (1 / 2 : ℂ) by ring, hGamma_half] at hrec
    linear_combination -2 * hrec.symm
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hfac : (((r + 1).factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (r + 1)
  rw [h1, h2, h3, Complex.Gamma_nat_eq_factorial, hGamma_neg_half]
  field_simp [hsqrt, hfac]

/-- Closed form of `gammaChoose (r - 1/2) (r + 1)`:
`gammaChoose (r - 1/2) (r + 1) = -(1 / (r + 1)) * (2r).choose r * (1 / 2 ^ (2r + 1))`. -/
theorem gould_gammaChoose_nat_sub_half_succ (r : ℕ) :
    gammaChoose ((r : ℂ) - 1 / 2) ((r : ℂ) + 1) =
      -(1 / ((r : ℂ) + 1)) * ((2 * r).choose r : ℂ) * (1 / 2 ^ (2 * r + 1)) := by
  rw [Complex.gammaChoose_nat_sub_half_succ]
  ring

/-! ### Quadratic odd-denominator and inverse odd-harmonic sums -/

/-- Alternating quadratic odd-denominator binomial sum: for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), n.choose k * ((-1)^k / (2k + 1)^2) =
(2 ^ (2n + 1) / (n + 1)) * (O_{n + 1} / (2(n + 1)).choose (n + 1))`. -/
theorem sum_neg_one_pow_choose_div_two_mul_add_one_sq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) =
      (2 ^ (2 * n + 1) / ((n : ℝ) + 1)) *
        (Harmonic.oddHarmonic (n + 1) 1 / ((2 * (n + 1)).choose (n + 1) : ℝ)) := by
  apply Complex.ofReal_injective
  push_cast
  have h := sum_neg_one_pow_choose_div_add_sq n half_add_one_ne_neg_nat (by norm_num)
  have hH : harmonicNumber ((n : ℂ) + 1 / 2) - harmonicNumber ((1 / 2 : ℂ) - 1) =
      2 * (Harmonic.oddHarmonic (n + 1) 1 : ℂ) := by
    rw [show (1 / 2 : ℂ) - 1 = (-1 / 2 : ℂ) by norm_num]
    exact harmonicNumber_nat_add_half_sub_neg_half n
  have hgc : gammaChoose ((n : ℂ) + 1 / 2) ((n : ℂ) + 1) =
      ((2 * (n + 1)).choose (n + 1) : ℂ) / (2 : ℂ) ^ (2 * (n + 1)) := by
    rw [show (n : ℂ) + 1 / 2 = (((n + 1 : ℕ) : ℂ) - 1 / 2) by push_cast; ring,
      show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl]
    exact gammaChoose_nat_sub_half_self (n + 1)
  have hsum : (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (2 * (k : ℂ) + 1) ^ 2)) =
      (1 / 4 : ℂ) * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * ((n.choose k : ℂ) / ((1 / 2 : ℂ) + (k : ℂ)) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ((1 / 2 : ℂ) + (k : ℂ)) = (2 * (k : ℂ) + 1) / 2 by ring, div_pow, div_div_eq_mul_div]
    ring
  rw [hsum, h, hH, hgc]
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hc : (((2 * (n + 1)).choose (n + 1) : ℕ) : ℂ) ≠ 0 := choose_two_mul_cast_ne_zero (n + 1)
  have hpow : (2 : ℂ) ^ (2 * (n + 1)) = 2 * (2 : ℂ) ^ (2 * n + 1) := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]
    ring
  rw [hpow]
  field_simp [hn1, hc]
  ring

/-- Inverse binomial transform of `sum_neg_one_pow_choose_div_two_mul_add_one_sq`:
for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), n.choose k * (-1)^k * (2 ^ (2k + 1) / (k + 1)) *
(O_{k + 1} / (2(k + 1)).choose (k + 1)) = 1 / (2n + 1)^2`. -/
theorem sum_neg_one_pow_choose_mul_oddHarmonic_succ_div_central (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k * (2 ^ (2 * k + 1) / ((k : ℝ) + 1)) *
          (Harmonic.oddHarmonic (k + 1) 1 / ((2 * (k + 1)).choose (k + 1) : ℝ)) =
      1 / (2 * (n : ℝ) + 1) ^ 2 := by
  let f : ℕ → ℝ := fun k ↦ 1 / (2 * (k : ℝ) + 1) ^ 2
  let g : ℕ → ℝ := fun k ↦
    (2 ^ (2 * k + 1) / ((k : ℝ) + 1)) *
      (Harmonic.oddHarmonic (k + 1) 1 / ((2 * (k + 1)).choose (k + 1) : ℝ))
  have hfwd : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * f k = g m := by
    intro m
    have h := sum_neg_one_pow_choose_div_two_mul_add_one_sq m
    dsimp only [g]
    rw [← h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [f]
    ring
  have hinv := (Combinatorics.sum_neg_one_pow_choose_eq_iff (R := ℝ)).mp hfwd n
  change _ = f n
  rw [← hinv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [g]
  ring

/-- Alternating quadratic `(2k - 1)^2` binomial sum: for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), n.choose k * ((-1)^((k : ℤ) - 1) / (2k - 1)^2) =
2 ^ (2n) * ((O_n - 1) / (2n).choose n)`. -/
theorem sum_neg_one_pow_sub_one_choose_div_two_mul_sub_one_sq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((-1 : ℝ) ^ ((k : ℤ) - 1) / (2 * (k : ℝ) - 1) ^ 2) =
      2 ^ (2 * n) * ((Harmonic.oddHarmonic n 1 - 1) / ((2 * n).choose n : ℝ)) := by
  apply Complex.ofReal_injective
  push_cast
  have h := sum_neg_one_pow_choose_div_add_sq n neg_half_add_one_ne_neg_nat (by norm_num)
  have hH : harmonicNumber ((n : ℂ) + (-1 / 2)) - harmonicNumber ((-1 / 2 : ℂ) - 1) =
      2 * ((Harmonic.oddHarmonic n 1 : ℂ) - 1) := by
    rw [show (n : ℂ) + (-1 / 2 : ℂ) = (n : ℂ) - 1 / 2 by ring,
      show (-1 / 2 : ℂ) - 1 = (-3 / 2 : ℂ) by norm_num]
    exact harmonicNumber_nat_sub_half_sub_neg_three_half n
  have hgc : gammaChoose ((n : ℂ) + (-1 / 2)) ((n : ℂ) + 1) =
      -(1 / ((n : ℂ) + 1)) * ((2 * n).choose n : ℂ) * (1 / 2 ^ (2 * n + 1)) := by
    rw [show (n : ℂ) + (-1 / 2 : ℂ) = (n : ℂ) - 1 / 2 by ring]
    exact gould_gammaChoose_nat_sub_half_succ n
  have hsum : (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * ((-1 : ℂ) ^ ((k : ℤ) - 1) / (2 * (k : ℂ) - 1) ^ 2)) =
      -(1 / 4 : ℂ) * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * ((n.choose k : ℂ) / ((-1 / 2 : ℂ) + (k : ℂ)) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsign : (-1 : ℂ) ^ ((k : ℤ) - 1) = -(-1 : ℂ) ^ k := by
      rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
      ring
    rw [hsign, show ((-1 / 2 : ℂ) + (k : ℂ)) = (2 * (k : ℂ) - 1) / 2 by ring, div_pow,
      div_div_eq_mul_div]
    ring
  rw [hsum, h, hH, hgc]
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hc : (((2 * n).choose n : ℕ) : ℂ) ≠ 0 := choose_two_mul_cast_ne_zero n
  rw [pow_succ]
  field_simp [hn1, hc]
  ring

/-- Auxiliary alternating central-binomial identity over `ℝ`: for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), n.choose k * (-1)^((k : ℤ) - 1) * (2 ^ (2k) / (2k).choose k) =
1 / (2n - 1)`. -/
theorem sum_neg_one_pow_sub_one_choose_two_pow_div_central (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ ((k : ℤ) - 1) * (2 ^ (2 * k) / ((2 * k).choose k : ℝ)) =
      1 / (2 * (n : ℝ) - 1) := by
  let f : ℕ → ℝ := fun k ↦ 1 / (2 * (k : ℝ) - 1)
  let g : ℕ → ℝ := fun k ↦ -(2 ^ (2 * k) / ((2 * k).choose k : ℝ))
  have hfwd : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * f k = g m := by
    intro m
    apply Complex.ofReal_injective
    push_cast
    have h := sum_neg_one_pow_choose_div_add m neg_half_add_one_ne_neg_nat (by norm_num)
    have hgc : gammaChoose ((m : ℂ) + (-1 / 2)) (-1 / 2) =
        ((2 * m).choose m : ℂ) / (2 : ℂ) ^ (2 * m) := by
      rw [← Complex.gammaChoose_sub ((m : ℂ) + (-1 / 2)) (-1 / 2), add_sub_cancel_right,
        show (m : ℂ) + (-1 / 2 : ℂ) = (m : ℂ) - 1 / 2 by ring]
      exact gammaChoose_nat_sub_half_self m
    have hsum : (∑ k ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ k * (m.choose k : ℂ) * (1 / (2 * (k : ℂ) - 1))) =
        (1 / 2 : ℂ) * ∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℂ) * (-1 : ℂ) ^ k * (1 / ((k : ℂ) + (-1 / 2))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show ((k : ℂ) + (-1 / 2 : ℂ)) = (2 * (k : ℂ) - 1) / 2 by ring, div_div_eq_mul_div]
      ring
    have hgoal : (∑ k ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ k * (m.choose k : ℂ) * (f k : ℂ)) = (g m : ℂ) := by
      simp only [f, g]
      push_cast
      rw [hsum, h, hgc]
      have hc : (((2 * m).choose m : ℕ) : ℂ) ≠ 0 := choose_two_mul_cast_ne_zero m
      field_simp [hc]
    simpa only [f, g, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_neg,
      Complex.ofReal_pow] using hgoal
  have hinv := (Combinatorics.sum_neg_one_pow_choose_eq_iff (R := ℝ)).mp hfwd n
  change _ = f n
  rw [← hinv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_one_zpow_sub_one_real, pow_succ]
  simp only [g]
  ring

/-- Auxiliary alternating central-binomial identity over `ℚ`: for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), n.choose k * (-1)^((k : ℤ) - 1) * (2 ^ (2k) / (2k).choose k) =
1 / (2n - 1)`. -/
theorem sum_neg_one_pow_sub_one_choose_two_pow_div_central_rat (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) * (-1 : ℚ) ^ ((k : ℤ) - 1) * (2 ^ (2 * k) / ((2 * k).choose k : ℚ)) =
      1 / (2 * (n : ℚ) - 1) := by
  apply Rat.cast_injective (α := ℝ)
  push_cast
  exact sum_neg_one_pow_sub_one_choose_two_pow_div_central n

/-- Alternating central-binomial odd-harmonic sum: for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), n.choose k * (-1)^((k : ℤ) - 1) * 2 ^ (2k) *
(O_k / (2k).choose k) = 2 * n / (2n - 1)^2`. -/
theorem sum_neg_one_pow_sub_one_choose_mul_oddHarmonic_div_central (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ ((k : ℤ) - 1) * 2 ^ (2 * k) *
          (Harmonic.oddHarmonic k 1 / ((2 * k).choose k : ℝ)) =
      2 * (n : ℝ) / (2 * (n : ℝ) - 1) ^ 2 := by
  let f : ℕ → ℝ := fun k ↦ -(1 / (2 * (k : ℝ) - 1) ^ 2)
  let g : ℕ → ℝ := fun k ↦ 2 ^ (2 * k) * ((Harmonic.oddHarmonic k 1 - 1) / ((2 * k).choose k : ℝ))
  have hfwd : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * f k = g m := by
    intro m
    have h := sum_neg_one_pow_sub_one_choose_div_two_mul_sub_one_sq m
    dsimp only [g]
    rw [← h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_one_zpow_sub_one_real, pow_succ]
    simp only [f]
    ring
  have hinv := (Combinatorics.sum_neg_one_pow_choose_eq_iff (R := ℝ)).mp hfwd n
  have hsub : (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (-1 : ℝ) ^ ((k : ℤ) - 1) * 2 ^ (2 * k) *
        (Harmonic.oddHarmonic k 1 / ((2 * k).choose k : ℝ))) -
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ ((k : ℤ) - 1) * (2 ^ (2 * k) / ((2 * k).choose k : ℝ))) =
      1 / (2 * (n : ℝ) - 1) ^ 2 := by
    have hcomb : (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ ((k : ℤ) - 1) * 2 ^ (2 * k) *
          (Harmonic.oddHarmonic k 1 / ((2 * k).choose k : ℝ))) -
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ ((k : ℤ) - 1) * (2 ^ (2 * k) / ((2 * k).choose k : ℝ))) =
        -∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * g k := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [neg_one_zpow_sub_one_real, pow_succ]
      simp only [g]
      ring
    rw [hcomb, hinv]
    simp only [f, neg_neg]
  rw [sum_neg_one_pow_sub_one_choose_two_pow_div_central n] at hsub
  have hn : 2 * (n : ℝ) - 1 ≠ 0 := two_mul_nat_sub_one_ne_zero_real n
  have halg : 1 / (2 * (n : ℝ) - 1) ^ 2 + 1 / (2 * (n : ℝ) - 1) =
      2 * (n : ℝ) / (2 * (n : ℝ) - 1) ^ 2 := by
    field_simp [hn]
    ring
  linarith

/-! ### Weighted central-binomial odd-harmonic sums -/

/-- Weighted central-binomial `O_{k + 1}` sum: for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), (-1)^(k + 1) * n.choose k * ((2k + 1) / 2 ^ (2k)) * (2k).choose k *
O_{k + 1} = (1 / (2n - 1)) * ((2n).choose n / 2 ^ (2n)) * ((4n - 1) / (2n - 1) - O_n)`. -/
theorem sum_neg_one_pow_succ_choose_mul_central_mul_oddHarmonic_succ (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (k + 1) * (n.choose k : ℝ) * ((2 * (k : ℝ) + 1) / 2 ^ (2 * k)) *
          ((2 * k).choose k : ℝ) * Harmonic.oddHarmonic (k + 1) 1 =
      (1 / (2 * (n : ℝ) - 1)) * (((2 * n).choose n : ℝ) / 2 ^ (2 * n)) *
        ((4 * (n : ℝ) - 1) / (2 * (n : ℝ) - 1) - Harmonic.oddHarmonic n 1) := by
  rcases n with _ | n
  · simp [Harmonic.oddHarmonic_one_left, Harmonic.oddHarmonic_zero_left]
  · apply Complex.ofReal_injective
    push_cast
    have hbc : ∀ m : ℕ, (0 : ℂ) - (-1 / 2 : ℂ) + 1 ≠ -(m : ℂ) := by
      simpa only [zero_sub, neg_div, neg_neg] using half_add_one_ne_neg_nat
    have h := frisch_deriv_c (n := n + 1) (Nat.succ_pos n) zero_add_one_ne_neg_nat
      neg_half_add_one_ne_neg_nat hbc
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hlhs : (∑ k ∈ Finset.range (n + 1 + 1),
        (-1 : ℂ) ^ (k + 1) * (((n + 1).choose k : ℂ) / gammaChoose ((0 : ℂ) + k) (-1 / 2)) *
          (harmonicNumber ((k : ℂ) + 0 - (-1 / 2)) - harmonicNumber (-1 / 2))) =
        (Real.pi : ℂ) * ∑ k ∈ Finset.range (n + 1 + 1),
          (-1 : ℂ) ^ (k + 1) * ((n + 1).choose k : ℂ) * ((2 * (k : ℂ) + 1) / 2 ^ (2 * k)) *
            ((2 * k).choose k : ℂ) * (Harmonic.oddHarmonic (k + 1) 1 : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [zero_add, add_zero, show (k : ℂ) - (-1 / 2 : ℂ) = (k : ℂ) + 1 / 2 by ring,
        harmonicNumber_nat_add_half_sub_neg_half k, gould_gammaChoose_nat_neg_one_half k,
        pow_succ (2 : ℂ) (2 * k)]
      have hk1 : 2 * (k : ℂ) + 1 ≠ 0 := two_mul_nat_add_one_ne_zero_complex k
      have hc : (((2 * k).choose k : ℕ) : ℂ) ≠ 0 := choose_two_mul_cast_ne_zero k
      field_simp [hpi, hk1, hc]
    have hgc_rhs : gammaChoose (((n + 1 : ℕ) : ℂ) + 0) (((n + 1 : ℕ) : ℂ) + (-1 / 2)) =
        2 ^ (2 * (n + 1) + 1) / ((Real.pi : ℂ) * ((2 * (n + 1)).choose (n + 1) : ℂ)) := by
      rw [add_zero, ← Complex.gammaChoose_sub (((n + 1 : ℕ) : ℂ)) (((n + 1 : ℕ) : ℂ) + (-1 / 2)),
        show (((n + 1 : ℕ) : ℂ) - (((n + 1 : ℕ) : ℂ) + (-1 / 2))) = (1 / 2 : ℂ) by ring]
      exact gould_gammaChoose_nat_one_half (n + 1)
    have hH_rhs : harmonicNumber (((n + 1 : ℕ) : ℂ) + (-1 / 2)) -
        harmonicNumber ((0 : ℂ) - (-1 / 2)) =
        2 * ((Harmonic.oddHarmonic (n + 1) 1 : ℂ) - 1) := by
      rw [show (((n + 1 : ℕ) : ℂ) + (-1 / 2)) = (((n + 1 : ℕ) : ℂ) - 1 / 2) by ring,
        show (0 : ℂ) - (-1 / 2 : ℂ) = (1 / 2 : ℂ) by ring]
      exact harmonicNumber_nat_sub_half_sub_half (n + 1)
    rw [hlhs, hgc_rhs, hH_rhs] at h
    have hden : 2 * ((n : ℂ) + 1) - 1 ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using two_mul_nat_sub_one_ne_zero_complex (n + 1)
    have hc : (((2 * (n + 1)).choose (n + 1) : ℕ) : ℂ) ≠ 0 := choose_two_mul_cast_ne_zero (n + 1)
    have hrhs : (1 / ((((n + 1 : ℕ) : ℂ) + (-1 / 2)) *
          (2 ^ (2 * (n + 1) + 1) / ((Real.pi : ℂ) * ((2 * (n + 1)).choose (n + 1) : ℂ))))) *
        ((((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) + (-1 / 2))) +
          (-1 / 2) * (2 * ((Harmonic.oddHarmonic (n + 1) 1 : ℂ) - 1))) =
        (Real.pi : ℂ) * ((1 / (2 * ((n : ℂ) + 1) - 1)) *
          (((2 * (n + 1)).choose (n + 1) : ℂ) / 2 ^ (2 * (n + 1))) *
          ((4 * ((n : ℂ) + 1) - 1) / (2 * ((n : ℂ) + 1) - 1) -
            (Harmonic.oddHarmonic (n + 1) 1 : ℂ))) := by
      rw [pow_succ (2 : ℂ) (2 * (n + 1)),
        show (((n + 1 : ℕ) : ℂ) + (-1 / 2 : ℂ)) = (2 * ((n : ℂ) + 1) - 1) / 2 by push_cast; ring]
      push_cast
      field_simp [hpi, hden, hc]
      ring
    rw [hrhs] at h
    exact mul_left_cancel₀ hpi (by simpa only [Nat.cast_add, Nat.cast_one] using h)

/-- Weighted central-binomial `O_k` sum for all `n : ℕ` using `Real.gammaChoose` (avoiding
natural-number truncation at `k = 0` and `n = 0`):
`∑ k ∈ Finset.range (n + 1), (-1)^(k + 1) * n.choose k * ((2k - 1) / 2 ^ (2 * ((k : ℤ) - 1))) *
Real.gammaChoose (2 * ((k : ℝ) - 1)) ((k : ℝ) - 1) * O_k =
(1 / 2 ^ (2 * ((n : ℤ) - 1))) * Real.gammaChoose (2 * ((n : ℝ) - 1)) ((n : ℝ) - 1) *
(2n / (2n - 1) - O_n)`. -/
theorem sum_neg_one_pow_succ_choose_mul_gammaChoose_mul_oddHarmonic (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (k + 1) * (n.choose k : ℝ) *
          ((2 * (k : ℝ) - 1) / (2 : ℝ) ^ (2 * ((k : ℤ) - 1))) *
          Real.gammaChoose (2 * ((k : ℝ) - 1)) ((k : ℝ) - 1) * Harmonic.oddHarmonic k 1 =
      (1 / (2 : ℝ) ^ (2 * ((n : ℤ) - 1))) *
        Real.gammaChoose (2 * ((n : ℝ) - 1)) ((n : ℝ) - 1) *
        (2 * (n : ℝ) / (2 * (n : ℝ) - 1) - Harmonic.oddHarmonic n 1) := by
  let a : ℕ → ℝ := fun k ↦
    ((2 * (k : ℝ) - 1) / (2 : ℝ) ^ (2 * ((k : ℤ) - 1))) *
      Real.gammaChoose (2 * ((k : ℝ) - 1)) ((k : ℝ) - 1) * Harmonic.oddHarmonic k 1
  have ha0 : a 0 = 0 := by
    simp only [a, Harmonic.oddHarmonic_zero_left, mul_zero]
  have ha_succ : ∀ j : ℕ, a (j + 1) =
      ((2 * (j : ℝ) + 1) / 2 ^ (2 * j)) * ((2 * j).choose j : ℝ) *
        Harmonic.oddHarmonic (j + 1) 1 := by
    intro j
    simp only [a]
    rw [show (2 : ℤ) * (((j + 1 : ℕ) : ℤ) - 1) = (2 * j : ℕ) by push_cast; omega, zpow_natCast,
      show (((j + 1 : ℕ) : ℝ) - 1) = (j : ℝ) by push_cast; ring,
      show 2 * (j : ℝ) = ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.gammaChoose_natCast]
    push_cast
    ring
  have hgoal_ind : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (k + 1) * (m.choose k : ℝ) * a k =
        (1 / (2 : ℝ) ^ (2 * ((m : ℤ) - 1))) *
          Real.gammaChoose (2 * ((m : ℝ) - 1)) ((m : ℝ) - 1) *
          (2 * (m : ℝ) / (2 * (m : ℝ) - 1) - Harmonic.oddHarmonic m 1) := by
    intro m
    induction m with
    | zero =>
      simp [ha0, Harmonic.oddHarmonic_zero_left]
    | succ m ih =>
      have hsplit : (∑ k ∈ Finset.range (m + 1 + 1),
          (-1 : ℝ) ^ (k + 1) * ((m + 1).choose k : ℝ) * a k) =
          (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (k + 1) * (m.choose k : ℝ) * a k) -
            ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (j + 1) * (m.choose j : ℝ) * a (j + 1) := by
        rw [Finset.sum_range_succ', Nat.choose_zero_right, ha0, mul_zero, add_zero]
        have hpas : (∑ j ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ (j + 1 + 1) * ((m + 1).choose (j + 1) : ℝ) * a (j + 1)) =
            (∑ j ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ (j + 1 + 1) * (m.choose (j + 1) : ℝ) * a (j + 1)) -
              ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (j + 1) * (m.choose j : ℝ) * a (j + 1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ (-1 : ℝ) (j + 1)]
          ring
        rw [hpas]
        have hshift : (∑ j ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ (j + 1 + 1) * (m.choose (j + 1) : ℝ) * a (j + 1)) =
            ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (k + 1) * (m.choose k : ℝ) * a k := by
          rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero,
            mul_zero, zero_mul, add_zero, Finset.sum_range_succ' _ m, ha0, mul_zero, add_zero]
        rw [hshift]
      have hstep : (∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (j + 1) * (m.choose j : ℝ) * a (j + 1)) =
          (1 / (2 * (m : ℝ) - 1)) * (((2 * m).choose m : ℝ) / 2 ^ (2 * m)) *
            ((4 * (m : ℝ) - 1) / (2 * (m : ℝ) - 1) - Harmonic.oddHarmonic m 1) := by
        rw [← sum_neg_one_pow_succ_choose_mul_central_mul_oddHarmonic_succ m]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ha_succ j]
        ring
      rw [hsplit, ih, hstep]
      rw [show (2 : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) = (2 * m : ℕ) by push_cast; omega, zpow_natCast,
        show (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) by push_cast; ring,
        show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.gammaChoose_natCast]
      rcases m with _ | r
      · simp [Harmonic.oddHarmonic_zero_left, Harmonic.oddHarmonic_one_left]
        norm_num
      · rw [show (2 : ℤ) * (((r + 1 : ℕ) : ℤ) - 1) = (2 * r : ℕ) by push_cast; omega,
          zpow_natCast, show (((r + 1 : ℕ) : ℝ) - 1) = (r : ℝ) by push_cast; ring,
          show 2 * (r : ℝ) = ((2 * r : ℕ) : ℝ) by push_cast; ring, Real.gammaChoose_natCast]
        rw [oddHarmonic_one_succ (r + 1), oddHarmonic_one_succ r, choose_two_mul_succ_cast_real r]
        have hr1 : 2 * (r : ℝ) + 1 ≠ 0 := by positivity
        have hr3 : 2 * (r : ℝ) + 3 ≠ 0 := by positivity
        have hr_succ : (r : ℝ) + 1 ≠ 0 := by positivity
        rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add (2 : ℝ) (2 * r) 2]
        push_cast
        rw [show 2 * (r : ℝ) + 2 - 1 = 2 * (r : ℝ) + 1 by ring,
          show 2 * ((r : ℝ) + 1 + 1) - 1 = 2 * (r : ℝ) + 3 by ring,
          show 2 * ((r : ℝ) + 1) + 1 = 2 * (r : ℝ) + 3 by ring]
        field_simp [hr1, hr3, hr_succ]
        ring
  rw [← hgoal_ind n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [a]
  ring

/-- Natural-binomial specialization of
`sum_neg_one_pow_succ_choose_mul_gammaChoose_mul_oddHarmonic` for `1 ≤ n`:
`∑ k ∈ Finset.Icc 1 n, (-1)^(k + 1) * n.choose k * ((2k - 1) / 2 ^ (2 * (k - 1))) *
(2 * (k - 1)).choose (k - 1) * O_k =
(1 / 2 ^ (2 * (n - 1))) * (2 * (n - 1)).choose (n - 1) * (2n / (2n - 1) - O_n)`. -/
theorem sum_Icc_neg_one_pow_succ_choose_mul_central_sub_one_mul_oddHarmonic {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k + 1) * (n.choose k : ℝ) * ((2 * (k : ℝ) - 1) / 2 ^ (2 * (k - 1))) *
          ((2 * (k - 1)).choose (k - 1) : ℝ) * Harmonic.oddHarmonic k 1 =
      (1 / 2 ^ (2 * (n - 1))) * ((2 * (n - 1)).choose (n - 1) : ℝ) *
        (2 * (n : ℝ) / (2 * (n : ℝ) - 1) - Harmonic.oddHarmonic n 1) := by
  have h := sum_neg_one_pow_succ_choose_mul_gammaChoose_mul_oddHarmonic n
  have hcast_eq : ∀ k : ℕ, 1 ≤ k →
      (2 : ℝ) ^ (2 * ((k : ℤ) - 1)) = (2 : ℝ) ^ (2 * (k - 1)) ∧
        Real.gammaChoose (2 * ((k : ℝ) - 1)) ((k : ℝ) - 1) =
          ((2 * (k - 1)).choose (k - 1) : ℝ) := by
    intro k hk
    have hzk : 2 * ((k : ℤ) - 1) = (2 * (k - 1) : ℕ) := by omega
    have hrk : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hk, Nat.cast_one]
    refine ⟨by rw [hzk, zpow_natCast], ?_⟩
    rw [hrk, show 2 * ((k - 1 : ℕ) : ℝ) = ((2 * (k - 1) : ℕ) : ℝ) by push_cast; ring,
      Real.gammaChoose_natCast]
  have hlhs : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (k + 1) * (n.choose k : ℝ) *
        ((2 * (k : ℝ) - 1) / (2 : ℝ) ^ (2 * ((k : ℤ) - 1))) *
        Real.gammaChoose (2 * ((k : ℝ) - 1)) ((k : ℝ) - 1) * Harmonic.oddHarmonic k 1) =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k + 1) * (n.choose k : ℝ) * ((2 * (k : ℝ) - 1) / 2 ^ (2 * (k - 1))) *
          ((2 * (k - 1)).choose (k - 1) : ℝ) * Harmonic.oddHarmonic k 1 := by
    have hIcc : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (k + 1) * (n.choose k : ℝ) *
          ((2 * (k : ℝ) - 1) / (2 : ℝ) ^ (2 * ((k : ℤ) - 1))) *
          Real.gammaChoose (2 * ((k : ℝ) - 1)) ((k : ℝ) - 1) * Harmonic.oddHarmonic k 1) =
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (k + 1) * (n.choose k : ℝ) *
            ((2 * (k : ℝ) - 1) / (2 : ℝ) ^ (2 * ((k : ℤ) - 1))) *
            Real.gammaChoose (2 * ((k : ℝ) - 1)) ((k : ℝ) - 1) * Harmonic.oddHarmonic k 1 := by
      have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hrange, Finset.sum_insert (by simp), Harmonic.oddHarmonic_zero_left, mul_zero, zero_add]
    rw [hIcc]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨h1, h2⟩ := hcast_eq k (Finset.mem_Icc.mp hk).1
    rw [h1, h2]
  obtain ⟨hn1, hn2⟩ := hcast_eq n hn
  rw [hlhs, hn1, hn2] at h
  exact h

/-- Weighted central-binomial `(O_{k + 1} - 1)` sum: for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), (-1)^(k + 1) * n.choose k * (2 : ℝ) ^ (-(2 * (k : ℤ)) - 2) *
(2 * (k + 1)).choose (k + 1) * (O_{k + 1} - 1) =
((2 : ℝ) ^ (-(2 * (n : ℤ)) - 2) / (2n + 1)) * (2 * (n + 1)).choose (n + 1) *
(O_{n + 1} - 1 / (2n + 1))`. -/
theorem sum_neg_one_pow_succ_choose_mul_central_succ_mul_oddHarmonic_succ_sub_one (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (k + 1) * (n.choose k : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℤ)) - 2) *
          ((2 * (k + 1)).choose (k + 1) : ℝ) * (Harmonic.oddHarmonic (k + 1) 1 - 1) =
      ((2 : ℝ) ^ (-(2 * (n : ℤ)) - 2) / (2 * (n : ℝ) + 1)) *
        ((2 * (n + 1)).choose (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 - 1 / (2 * (n : ℝ) + 1)) := by
  rcases n with _ | n
  · simp [Harmonic.oddHarmonic_one_left]
  · apply Complex.ofReal_injective
    push_cast
    have hbc : ∀ m : ℕ, (1 : ℂ) - (1 / 2 : ℂ) + 1 ≠ -(m : ℂ) := by
      simpa only [show (1 : ℂ) - 1 / 2 = 1 / 2 by ring] using half_add_one_ne_neg_nat
    have h := frisch_deriv_c (n := n + 1) (Nat.succ_pos n) one_add_one_ne_neg_nat
      half_add_one_ne_neg_nat hbc
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hzp : ∀ k : ℕ, (2 : ℂ) ^ (-(2 * (k : ℤ)) - 2) = 1 / (2 : ℂ) ^ (2 * k + 2) := by
      intro k
      rw [show -(2 * (k : ℤ)) - 2 = -((2 * k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast, one_div]
    have hlhs : (∑ k ∈ Finset.range (n + 1 + 1),
        (-1 : ℂ) ^ (k + 1) * (((n + 1).choose k : ℂ) / gammaChoose ((1 : ℂ) + k) (1 / 2)) *
          (harmonicNumber ((k : ℂ) + 1 - 1 / 2) - harmonicNumber (1 / 2))) =
        (Real.pi : ℂ) * ∑ k ∈ Finset.range (n + 1 + 1),
          (-1 : ℂ) ^ (k + 1) * ((n + 1).choose k : ℂ) * (2 : ℂ) ^ (-(2 * (k : ℤ)) - 2) *
            ((2 * (k + 1)).choose (k + 1) : ℂ) * ((Harmonic.oddHarmonic (k + 1) 1 : ℂ) - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (1 : ℂ) + (k : ℂ) = ((k + 1 : ℕ) : ℂ) by push_cast; ring,
        show (k : ℂ) + 1 - 1 / 2 = (k : ℂ) + 1 / 2 by ring,
        harmonicNumber_nat_add_half_sub_half k, gould_gammaChoose_nat_one_half (k + 1), hzp k]
      have hc : (((2 * (k + 1)).choose (k + 1) : ℕ) : ℂ) ≠ 0 :=
        choose_two_mul_cast_ne_zero (k + 1)
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ]
      field_simp [hpi, hc]
      ring
    have hgc_rhs : gammaChoose (((n + 1 : ℕ) : ℂ) + 1) (((n + 1 : ℕ) : ℂ) + 1 / 2) =
        2 ^ (2 * (n + 2) + 1) / ((Real.pi : ℂ) * ((2 * (n + 2)).choose (n + 2) : ℂ)) := by
      rw [show (((n + 1 : ℕ) : ℂ) + 1) = ((n + 2 : ℕ) : ℂ) by push_cast; ring,
        ← Complex.gammaChoose_sub ((n + 2 : ℕ) : ℂ) (((n + 1 : ℕ) : ℂ) + 1 / 2),
        show ((n + 2 : ℕ) : ℂ) - (((n + 1 : ℕ) : ℂ) + 1 / 2) = (1 / 2 : ℂ) by push_cast; ring]
      exact gould_gammaChoose_nat_one_half (n + 2)
    have hH_rhs : harmonicNumber (((n + 1 : ℕ) : ℂ) + 1 / 2) - harmonicNumber ((1 : ℂ) - 1 / 2) =
        2 * ((Harmonic.oddHarmonic (n + 2) 1 : ℂ) - 1) := by
      rw [show (1 : ℂ) - 1 / 2 = (1 / 2 : ℂ) by ring]
      exact harmonicNumber_nat_add_half_sub_half (n + 1)
    rw [hlhs, hgc_rhs, hH_rhs] at h
    have hden : 2 * ((n : ℂ) + 1) + 1 ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using two_mul_nat_add_one_ne_zero_complex (n + 1)
    have hc : (((2 * (n + 2)).choose (n + 2) : ℕ) : ℂ) ≠ 0 := choose_two_mul_cast_ne_zero (n + 2)
    have hrhs : (1 / ((((n + 1 : ℕ) : ℂ) + 1 / 2) *
          (2 ^ (2 * (n + 2) + 1) / ((Real.pi : ℂ) * ((2 * (n + 2)).choose (n + 2) : ℂ))))) *
        ((((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) + 1 / 2)) +
          (1 / 2) * (2 * ((Harmonic.oddHarmonic (n + 2) 1 : ℂ) - 1))) =
        (Real.pi : ℂ) * (((2 : ℂ) ^ (-(2 * (((n + 1 : ℕ) : ℤ))) - 2) / (2 * ((n : ℂ) + 1) + 1)) *
          ((2 * (n + 2)).choose (n + 2) : ℂ) *
          ((Harmonic.oddHarmonic (n + 2) 1 : ℂ) - 1 / (2 * ((n : ℂ) + 1) + 1))) := by
      rw [hzp (n + 1), show 2 * (n + 2) + 1 = (2 * (n + 1) + 2) + 1 by omega, pow_succ,
        show (((n + 1 : ℕ) : ℂ) + 1 / 2) = (2 * ((n : ℂ) + 1) + 1) / 2 by push_cast; ring]
      push_cast
      field_simp [hpi, hden, hc]
      ring
    rw [hrhs] at h
    exact mul_left_cancel₀ hpi (by simpa only [Nat.cast_add, Nat.cast_one] using h)

/-- Weighted central-binomial `(O_k - 1)` sum: for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), (-1)^(k + 1) * n.choose k * (2 : ℝ) ^ (-(2 * (k : ℤ))) *
(2k).choose k * (O_k - 1) =
(2 : ℝ) ^ (-(2 * (n : ℤ))) * (2n).choose n * (2n / (2n + 1) + O_{n + 1})`. -/
theorem sum_neg_one_pow_succ_choose_mul_central_mul_oddHarmonic_sub_one (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (k + 1) * (n.choose k : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℤ))) *
          ((2 * k).choose k : ℝ) * (Harmonic.oddHarmonic k 1 - 1) =
      (2 : ℝ) ^ (-(2 * (n : ℤ))) * ((2 * n).choose n : ℝ) *
        (2 * (n : ℝ) / (2 * (n : ℝ) + 1) + Harmonic.oddHarmonic (n + 1) 1) := by
  rcases n with _ | n
  · simp [Harmonic.oddHarmonic_zero_left, Harmonic.oddHarmonic_one_left]
  · apply Complex.ofReal_injective
    push_cast
    have hbc : ∀ m : ℕ, (0 : ℂ) - (1 / 2 : ℂ) + 1 ≠ -(m : ℂ) := by
      simpa only [zero_sub, show -(1 / 2 : ℂ) = (-1 / 2 : ℂ) by ring] using
        neg_half_add_one_ne_neg_nat
    have h := frisch_deriv_c (n := n + 1) (Nat.succ_pos n) zero_add_one_ne_neg_nat
      half_add_one_ne_neg_nat hbc
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hzp : ∀ k : ℕ, (2 : ℂ) ^ (-(2 * (k : ℤ))) = 1 / (2 : ℂ) ^ (2 * k) := by
      intro k
      rw [show -(2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        one_div]
    have hlhs : (∑ k ∈ Finset.range (n + 1 + 1),
        (-1 : ℂ) ^ (k + 1) * (((n + 1).choose k : ℂ) / gammaChoose ((0 : ℂ) + k) (1 / 2)) *
          (harmonicNumber ((k : ℂ) + 0 - 1 / 2) - harmonicNumber (1 / 2))) =
        (Real.pi : ℂ) * ∑ k ∈ Finset.range (n + 1 + 1),
          (-1 : ℂ) ^ (k + 1) * ((n + 1).choose k : ℂ) * (2 : ℂ) ^ (-(2 * (k : ℤ))) *
            ((2 * k).choose k : ℂ) * ((Harmonic.oddHarmonic k 1 : ℂ) - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [zero_add, add_zero, harmonicNumber_nat_sub_half_sub_half k,
        gould_gammaChoose_nat_one_half k, hzp k, pow_succ]
      have hc : (((2 * k).choose k : ℕ) : ℂ) ≠ 0 := choose_two_mul_cast_ne_zero k
      field_simp [hpi, hc]
      ring
    have hgc_rhs : gammaChoose (((n + 1 : ℕ) : ℂ) + 0) (((n + 1 : ℕ) : ℂ) + 1 / 2) =
        2 ^ (2 * (n + 1) + 1) /
          ((Real.pi : ℂ) * (2 * ((n + 1 : ℕ) : ℂ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℂ)) := by
      rw [add_zero, ← Complex.gammaChoose_sub (((n + 1 : ℕ) : ℂ)) (((n + 1 : ℕ) : ℂ) + 1 / 2),
        show (((n + 1 : ℕ) : ℂ) - (((n + 1 : ℕ) : ℂ) + 1 / 2)) = (-1 / 2 : ℂ) by ring]
      exact gould_gammaChoose_nat_neg_one_half (n + 1)
    have hH_rhs : harmonicNumber (((n + 1 : ℕ) : ℂ) + 1 / 2) - harmonicNumber ((0 : ℂ) - 1 / 2) =
        2 * (Harmonic.oddHarmonic (n + 2) 1 : ℂ) := by
      rw [show (0 : ℂ) - 1 / 2 = (-1 / 2 : ℂ) by ring]
      exact harmonicNumber_nat_add_half_sub_neg_half (n + 1)
    rw [hlhs, hgc_rhs, hH_rhs] at h
    have hden : 2 * ((n : ℂ) + 1) + 1 ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using two_mul_nat_add_one_ne_zero_complex (n + 1)
    have hc : (((2 * (n + 1)).choose (n + 1) : ℕ) : ℂ) ≠ 0 := choose_two_mul_cast_ne_zero (n + 1)
    have hrhs : (1 / ((((n + 1 : ℕ) : ℂ) + 1 / 2) *
          (2 ^ (2 * (n + 1) + 1) /
            ((Real.pi : ℂ) * (2 * ((n + 1 : ℕ) : ℂ) + 1) *
              ((2 * (n + 1)).choose (n + 1) : ℂ))))) *
        ((((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) + 1 / 2)) +
          (1 / 2) * (2 * (Harmonic.oddHarmonic (n + 2) 1 : ℂ))) =
        (Real.pi : ℂ) * ((2 : ℂ) ^ (-(2 * (((n + 1 : ℕ) : ℤ)))) *
          ((2 * (n + 1)).choose (n + 1) : ℂ) *
          (2 * ((n : ℂ) + 1) / (2 * ((n : ℂ) + 1) + 1) +
            (Harmonic.oddHarmonic (n + 2) 1 : ℂ))) := by
      rw [hzp (n + 1), pow_succ (2 : ℂ) (2 * (n + 1)),
        show (((n + 1 : ℕ) : ℂ) + 1 / 2) = (2 * ((n : ℂ) + 1) + 1) / 2 by push_cast; ring]
      push_cast
      field_simp [hpi, hden, hc]
    rw [hrhs] at h
    exact mul_left_cancel₀ hpi (by simpa only [Nat.cast_add, Nat.cast_one] using h)

/-! ### Pure odd-harmonic and inverse central-binomial transforms -/

/-- Alternating binomial transform of odd harmonic numbers: for every `1 ≤ n`,
`∑ k ∈ Finset.Icc 1 n, n.choose k * (-1)^(k + 1) * O_k =
2 ^ (2n - 1) / (n * (2n).choose n)`. -/
theorem sum_Icc_neg_one_pow_succ_choose_mul_oddHarmonic {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * Harmonic.oddHarmonic k 1 =
      2 ^ (2 * n - 1) / ((n : ℝ) * ((2 * n).choose n : ℝ)) := by
  apply Complex.ofReal_injective
  push_cast
  have h := sum_neg_one_pow_succ_choose_mul_harmonicNumber_add hn neg_half_add_one_ne_neg_nat
  have hzero := sum_neg_one_pow_choose_zero_complex hn
  have hdiff : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) *
        (harmonicNumber ((k : ℂ) + (-1 / 2)) - harmonicNumber (-1 / 2)) =
      1 / ((n : ℂ) * gammaChoose ((n : ℂ) + (-1 / 2)) (n : ℂ)) := by
    have hsplit : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) *
          (harmonicNumber ((k : ℂ) + (-1 / 2)) - harmonicNumber (-1 / 2))) =
        (∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) * harmonicNumber ((k : ℂ) + (-1 / 2))) +
          harmonicNumber (-1 / 2) *
            ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ]
      ring
    rw [hsplit, hzero, mul_zero, add_zero, h]
  have hlhs : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) *
        (harmonicNumber ((k : ℂ) + (-1 / 2)) - harmonicNumber (-1 / 2))) =
      2 * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * (Harmonic.oddHarmonic k 1 : ℂ) := by
    have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, zero_add, sub_self, mul_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (k : ℂ) + (-1 / 2 : ℂ) = (k : ℂ) - 1 / 2 by ring,
      harmonicNumber_nat_sub_half_sub_neg_half k]
    ring
  have hgc : gammaChoose ((n : ℂ) + (-1 / 2)) (n : ℂ) =
      ((2 * n).choose n : ℂ) / (2 : ℂ) ^ (2 * n) := by
    rw [show (n : ℂ) + (-1 / 2 : ℂ) = (n : ℂ) - 1 / 2 by ring]
    exact gammaChoose_nat_sub_half_self n
  rw [hlhs, hgc] at hdiff
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : (((2 * n).choose n : ℕ) : ℂ) ≠ 0 := choose_two_mul_cast_ne_zero n
  have hpow : (2 : ℂ) ^ (2 * n) = 2 * (2 : ℂ) ^ (2 * n - 1) := by
    rw [← pow_succ', show (2 * n - 1) + 1 = 2 * n by omega]
  have hrhs : 1 / ((n : ℂ) * (((2 * n).choose n : ℂ) / (2 : ℂ) ^ (2 * n))) =
      2 * ((2 : ℂ) ^ (2 * n - 1) / ((n : ℂ) * ((2 * n).choose n : ℂ))) := by
    rw [hpow]
    field_simp [hn0, hc]
  rw [hrhs] at hdiff
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hdiff

/-- Inverse binomial transform of `sum_Icc_neg_one_pow_succ_choose_mul_oddHarmonic`:
for every `1 ≤ n`,
`∑ k ∈ Finset.Icc 1 n, n.choose k * (-1)^(k + 1) * (2 ^ (2k - 1) / (k * (2k).choose k)) = O_n`. -/
theorem sum_Icc_neg_one_pow_succ_choose_two_pow_div_mul_central {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) *
          (2 ^ (2 * k - 1) / ((k : ℝ) * ((2 * k).choose k : ℝ))) =
      Harmonic.oddHarmonic n 1 := by
  let f : ℕ → ℝ := fun k ↦ -Harmonic.oddHarmonic k 1
  let g : ℕ → ℝ := fun k ↦ 2 ^ (2 * k - 1) / ((k : ℝ) * ((2 * k).choose k : ℝ))
  have hinv := Combinatorics.sum_Icc_neg_one_pow_choose_eq (R := ℝ) (f := f) (g := g) hn
    fun k _ hk1 ↦ by
      have h := sum_Icc_neg_one_pow_succ_choose_mul_oddHarmonic hk1
      dsimp only [g]
      rw [← h]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [f, pow_succ]
      ring
  rw [sum_Icc_neg_one_pow_succ_choose_eq_neg n g, hinv]
  simp only [f, neg_neg]

/-- Alternating binomial transform of shifted odd harmonic numbers `O_{k + 1}`: for every `1 ≤ n`,
`∑ k ∈ Finset.range (n + 1), n.choose k * (-1)^(k + 1) * O_{k + 1} =
2 ^ (2n - 1) / (n * (2n + 1) * (2n).choose n)`. -/
theorem sum_neg_one_pow_succ_choose_mul_oddHarmonic_succ {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * Harmonic.oddHarmonic (k + 1) 1 =
      2 ^ (2 * n - 1) / ((n : ℝ) * (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) := by
  apply Complex.ofReal_injective
  push_cast
  have h := sum_neg_one_pow_succ_choose_mul_harmonicNumber_add hn half_add_one_ne_neg_nat
  have hzero := sum_neg_one_pow_choose_zero_complex hn
  have hdiff : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) *
        (harmonicNumber ((k : ℂ) + 1 / 2) - harmonicNumber (-1 / 2)) =
      1 / ((n : ℂ) * gammaChoose ((n : ℂ) + 1 / 2) (n : ℂ)) := by
    have hsplit : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) *
          (harmonicNumber ((k : ℂ) + 1 / 2) - harmonicNumber (-1 / 2))) =
        (∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) * harmonicNumber ((k : ℂ) + 1 / 2)) +
          harmonicNumber (-1 / 2) *
            ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ]
      ring
    rw [hsplit, hzero, mul_zero, add_zero, h]
  have hlhs : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) *
        (harmonicNumber ((k : ℂ) + 1 / 2) - harmonicNumber (-1 / 2))) =
      2 * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * (Harmonic.oddHarmonic (k + 1) 1 : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [harmonicNumber_nat_add_half_sub_neg_half k]
    ring
  rw [hlhs, gammaChoose_nat_add_half_self n] at hdiff
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n1 : 2 * (n : ℂ) + 1 ≠ 0 := two_mul_nat_add_one_ne_zero_complex n
  have hc : (((2 * n).choose n : ℕ) : ℂ) ≠ 0 := choose_two_mul_cast_ne_zero n
  have hpow : (2 : ℂ) ^ (2 * n) = 2 * (2 : ℂ) ^ (2 * n - 1) := by
    rw [← pow_succ', show (2 * n - 1) + 1 = 2 * n by omega]
  have hrhs : 1 / ((n : ℂ) * ((2 * (n : ℂ) + 1) * ((2 * n).choose n : ℂ) / (2 : ℂ) ^ (2 * n))) =
      2 * ((2 : ℂ) ^ (2 * n - 1) / ((n : ℂ) * (2 * (n : ℂ) + 1) * ((2 * n).choose n : ℂ))) := by
    rw [hpow]
    field_simp [hn0, h2n1, hc]
  rw [hrhs] at hdiff
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hdiff

/-- Inverse binomial transform of `sum_neg_one_pow_succ_choose_mul_oddHarmonic_succ`:
for every `1 ≤ n`,
`∑ k ∈ Finset.Icc 1 n, n.choose k * (-1)^(k + 1) *
(2 ^ (2k - 1) / (k * (2k + 1) * (2k).choose k)) = O_{n + 1} - 1`. -/
theorem sum_Icc_neg_one_pow_succ_choose_two_pow_div_odd_mul_central {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) *
          (2 ^ (2 * k - 1) / ((k : ℝ) * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ))) =
      Harmonic.oddHarmonic (n + 1) 1 - 1 := by
  let f : ℕ → ℝ := fun k ↦ -(Harmonic.oddHarmonic (k + 1) 1 - 1)
  let g : ℕ → ℝ := fun k ↦
    2 ^ (2 * k - 1) / ((k : ℝ) * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ))
  have hinv := Combinatorics.sum_Icc_neg_one_pow_choose_eq (R := ℝ) (f := f) (g := g) hn
    fun k _ hk1 ↦ by
      have h := sum_neg_one_pow_succ_choose_mul_oddHarmonic_succ hk1
      have hzero := sum_neg_one_pow_choose_zero_real hk1
      have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have hsub : (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ j * (k.choose j : ℝ) * f j) =
          (∑ j ∈ Finset.range (k + 1),
              (k.choose j : ℝ) * (-1 : ℝ) ^ (j + 1) * Harmonic.oddHarmonic (j + 1) 1) +
            ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) := by
        rw [← Finset.sum_add_distrib, hrange, Finset.sum_insert (by simp)]
        simp only [Nat.choose_zero_right, Nat.cast_one, zero_add, pow_one, pow_zero,
          Harmonic.oddHarmonic_one_left, mul_one, mul_neg, neg_add_cancel]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [f, pow_succ]
        ring
      dsimp only [g]
      rw [hsub, h, hzero, add_zero]
  rw [sum_Icc_neg_one_pow_succ_choose_eq_neg n g, hinv]
  simp only [f, neg_neg]

/-! ### Linear-numerator odd-denominator sums and inverse transforms -/

/-- Alternating `k / (2k + 1)^2` binomial sum: for every `n : ℕ`,
`∑ k ∈ Finset.Icc 1 n, n.choose k * ((-1)^(k + 1) * k / (2k + 1)^2) =
(2 : ℝ) ^ (2 * (n : ℤ) - 1) * (O_{n + 1} - 1) / ((2n + 1) * (2n).choose n)`. -/
theorem sum_Icc_neg_one_pow_succ_choose_mul_div_two_mul_add_one_sq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * ((-1 : ℝ) ^ (k + 1) * (k : ℝ) / (2 * (k : ℝ) + 1) ^ 2) =
      (2 : ℝ) ^ (2 * (n : ℤ) - 1) * (Harmonic.oddHarmonic (n + 1) 1 - 1) /
        ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) := by
  apply Complex.ofReal_injective
  push_cast
  have h := sum_Icc_neg_one_pow_choose_mul_div_add_sq n half_add_one_ne_neg_nat
  have hH : harmonicNumber ((n : ℂ) + 1 / 2) - harmonicNumber (1 / 2) =
      2 * ((Harmonic.oddHarmonic (n + 1) 1 : ℂ) - 1) :=
    harmonicNumber_nat_add_half_sub_half n
  have hsum : (∑ k ∈ Finset.Icc 1 n,
      (n.choose k : ℂ) * ((-1 : ℂ) ^ (k + 1) * (k : ℂ) / (2 * (k : ℂ) + 1) ^ 2)) =
      (1 / 4 : ℂ) * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * ((k : ℂ) / ((k : ℂ) + 1 / 2) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ((k : ℂ) + 1 / 2) = (2 * (k : ℂ) + 1) / 2 by ring, div_pow, div_div_eq_mul_div]
    ring
  rw [hsum, h, hH, gammaChoose_nat_add_half_self n]
  have h2n1 : 2 * (n : ℂ) + 1 ≠ 0 := two_mul_nat_add_one_ne_zero_complex n
  have hc : (((2 * n).choose n : ℕ) : ℂ) ≠ 0 := choose_two_mul_cast_ne_zero n
  have hzp : (2 : ℂ) ^ (2 * (n : ℤ) - 1) = (2 : ℂ) ^ (2 * n) / 2 := by
    rw [zpow_sub₀ (by norm_num), zpow_one,
      show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [hzp]
  field_simp [h2n1, hc]
  ring

/-- Alternating `k / (2k - 1)^2` binomial sum: for every `n : ℕ`,
`∑ k ∈ Finset.Icc 1 n, n.choose k * ((-1)^(k + 1) * k / (2k - 1)^2) =
(2 : ℝ) ^ (2 * (n : ℤ) - 1) * O_n / (2n).choose n`. -/
theorem sum_Icc_neg_one_pow_succ_choose_mul_div_two_mul_sub_one_sq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * ((-1 : ℝ) ^ (k + 1) * (k : ℝ) / (2 * (k : ℝ) - 1) ^ 2) =
      (2 : ℝ) ^ (2 * (n : ℤ) - 1) * Harmonic.oddHarmonic n 1 / ((2 * n).choose n : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  have h := sum_Icc_neg_one_pow_choose_mul_div_add_sq n neg_half_add_one_ne_neg_nat
  have hH : harmonicNumber ((n : ℂ) + (-1 / 2)) - harmonicNumber (-1 / 2) =
      2 * (Harmonic.oddHarmonic n 1 : ℂ) := by
    rw [show (n : ℂ) + (-1 / 2 : ℂ) = (n : ℂ) - 1 / 2 by ring]
    exact harmonicNumber_nat_sub_half_sub_neg_half n
  have hgc : gammaChoose ((n : ℂ) + (-1 / 2)) (n : ℂ) =
      ((2 * n).choose n : ℂ) / (2 : ℂ) ^ (2 * n) := by
    rw [show (n : ℂ) + (-1 / 2 : ℂ) = (n : ℂ) - 1 / 2 by ring]
    exact gammaChoose_nat_sub_half_self n
  have hsum : (∑ k ∈ Finset.Icc 1 n,
      (n.choose k : ℂ) * ((-1 : ℂ) ^ (k + 1) * (k : ℂ) / (2 * (k : ℂ) - 1) ^ 2)) =
      (1 / 4 : ℂ) * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * ((k : ℂ) / ((k : ℂ) + (-1 / 2)) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ((k : ℂ) + (-1 / 2 : ℂ)) = (2 * (k : ℂ) - 1) / 2 by ring, div_pow,
      div_div_eq_mul_div]
    ring
  rw [hsum, h, hH, hgc]
  have hc : (((2 * n).choose n : ℕ) : ℂ) ≠ 0 := choose_two_mul_cast_ne_zero n
  have hzp : (2 : ℂ) ^ (2 * (n : ℤ) - 1) = (2 : ℂ) ^ (2 * n) / 2 := by
    rw [zpow_sub₀ (by norm_num), zpow_one,
      show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [hzp]
  field_simp [hc]
  ring

/-- Inverse binomial transform of `sum_Icc_neg_one_pow_succ_choose_mul_div_two_mul_add_one_sq`:
for every `n : ℕ`,
`∑ k ∈ Finset.Icc 1 n, n.choose k * (-1)^((k : ℤ) - 1) *
((2 : ℝ) ^ (2 * (k : ℤ) - 1) * (O_{k + 1} - 1) / ((2k + 1) * (2k).choose k)) =
n / (2n + 1)^2`. -/
theorem sum_Icc_neg_one_pow_sub_one_choose_mul_oddHarmonic_succ_sub_one_div (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ ((k : ℤ) - 1) *
          ((2 : ℝ) ^ (2 * (k : ℤ) - 1) * (Harmonic.oddHarmonic (k + 1) 1 - 1) /
            ((2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ))) =
      (n : ℝ) / (2 * (n : ℝ) + 1) ^ 2 := by
  let f : ℕ → ℝ := fun k ↦ -((k : ℝ) / (2 * (k : ℝ) + 1) ^ 2)
  let g : ℕ → ℝ := fun k ↦
    (2 : ℝ) ^ (2 * (k : ℤ) - 1) * (Harmonic.oddHarmonic (k + 1) 1 - 1) /
      ((2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ))
  have hinv := Combinatorics.sum_Icc_neg_one_pow_choose_eq_of_zero (R := ℝ) (f := f) (g := g)
    (by simp [f]) (n := n) fun k _ _ ↦ by
      have h := sum_Icc_neg_one_pow_succ_choose_mul_div_two_mul_add_one_sq k
      dsimp only [g]
      rw [← h]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [f, pow_succ]
      ring
  rw [sum_Icc_neg_one_pow_sub_one_choose_eq_neg n g, hinv]
  simp only [f, neg_neg]

/-- Inverse binomial transform of `sum_Icc_neg_one_pow_succ_choose_mul_div_two_mul_sub_one_sq`
(rediscovering `sum_neg_one_pow_sub_one_choose_mul_oddHarmonic_div_central` divided by `2`):
for every `n : ℕ`,
`∑ k ∈ Finset.Icc 1 n, n.choose k * (-1)^(k + 1) *
((2 : ℝ) ^ (2 * (k : ℤ) - 1) * O_k / (2k).choose k) = n / (2n - 1)^2`. -/
theorem sum_Icc_neg_one_pow_succ_choose_mul_oddHarmonic_div_central (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) *
          ((2 : ℝ) ^ (2 * (k : ℤ) - 1) * Harmonic.oddHarmonic k 1 / ((2 * k).choose k : ℝ)) =
      (n : ℝ) / (2 * (n : ℝ) - 1) ^ 2 := by
  let f : ℕ → ℝ := fun k ↦ -((k : ℝ) / (2 * (k : ℝ) - 1) ^ 2)
  let g : ℕ → ℝ := fun k ↦
    (2 : ℝ) ^ (2 * (k : ℤ) - 1) * Harmonic.oddHarmonic k 1 / ((2 * k).choose k : ℝ)
  have hinv := Combinatorics.sum_Icc_neg_one_pow_choose_eq_of_zero (R := ℝ) (f := f) (g := g)
    (by simp [f]) (n := n) fun k _ _ ↦ by
      have h := sum_Icc_neg_one_pow_succ_choose_mul_div_two_mul_sub_one_sq k
      dsimp only [g]
      rw [← h]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [f, pow_succ]
      ring
  rw [sum_Icc_neg_one_pow_succ_choose_eq_neg n g, hinv]
  simp only [f, neg_neg]

end Papers.arxiv_2405_10978
