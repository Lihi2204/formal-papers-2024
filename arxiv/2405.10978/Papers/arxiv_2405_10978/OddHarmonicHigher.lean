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
public import Papers.arxiv_2405_10978.HigherHarmonicIdentities

import PaperLib.Combinatorics.Enumerative.BinomialTransform

/-!
# Mixed, Cubic, and Second-Order Odd Harmonic Identities (`arXiv:2405.10978v3`)

This module formalizes the mixed harmonic and odd-harmonic binomial transforms, the
cubic-denominator alternating odd-harmonic sum, and the second-order odd-harmonic binomial
identities derived from Frisch's identity (`main.tex`, Section 3,
lines 553–611).

Evaluating the complex harmonic-binomial identities from `Papers.arxiv_2405_10978.Frisch`,
`Papers.arxiv_2405_10978.HarmonicIdentities`, and
`Papers.arxiv_2405_10978.HigherHarmonicIdentities` at the half-integer parameters `b = 1 / 2`
and `b = -1 / 2` via Gould's half-integer binomial evaluations
(`Complex.gammaChoose_nat_add_half`, `Complex.gammaChoose_nat_sub_half`, and
`Complex.gammaChoose_nat_sub_half_succ`) and half-integer harmonic specializations
(`Complex.harmonicNumber_nat_add_half_sub_one_half`,
`Complex.harmonicNumber_nat_sub_half_sub_neg_one_half`, `Complex.harmonicNumberTwo_nat_sub_half`,
and `Harmonic.harmonic_two_mul`), together with bounded binomial inversion
(`Combinatorics.sum_neg_one_pow_choose_eq_iff` and `Combinatorics.sum_Icc_neg_one_pow_choose_eq`),
establishes all identities under standard Lean axioms.

## Main declarations

- **Mixed harmonic and first-order odd-harmonic transforms**:
  `sum_choose_neg_one_zpow_sub_one_two_pow_harmonic_div_odd_central`,
  `sum_choose_neg_one_pow_two_pow_harmonic_div_central`,
  `sum_choose_neg_one_pow_oddHarmonic_succ_div_odd`,
  `sum_choose_neg_one_pow_oddHarmonic_div_two_mul_sub_one`,
  `sum_Icc_neg_one_zpow_sub_one_choose_two_pow_div_central_mul_harmonic_two_mul`.
- **Half-integer second-order harmonic relations and cubic odd-harmonic sum**:
  `harmonicNumberTwo_nat_sub_half_sub_neg_one_half`,
  `harmonicNumberTwo_neg_three_halves`,
  `sum_choose_neg_one_zpow_sub_one_div_two_mul_sub_one_cube`.
- **Second-order odd-harmonic binomial transforms**:
  `sum_Icc_neg_one_zpow_sub_one_choose_mul_oddHarmonic_two`,
  `sum_Icc_neg_one_zpow_sub_one_choose_two_pow_div_central_mul_oddHarmonic_div`.
- **Weighted `H_k O_k` and `H_k` central-binomial sums**:
  `sum_neg_one_zpow_sub_one_choose_two_pow_div_central_mul_harmonic_mul_oddHarmonic`,
  `sum_neg_one_pow_choose_two_pow_div_central_mul_harmonic`.

## Source correspondence

- `main.tex`, Section 3 (lines 553–611; all declarations in
  `namespace Papers.arxiv_2405_10978`):
  - Theorem `\label{main_odd5}` (`\label{eq.zmrbc4e}`, lines 553–569):
    `sum_choose_neg_one_zpow_sub_one_two_pow_harmonic_div_odd_central`,
    `sum_choose_neg_one_pow_two_pow_harmonic_div_central`,
    `sum_choose_neg_one_pow_oddHarmonic_succ_div_odd`,
    `sum_choose_neg_one_pow_oddHarmonic_div_two_mul_sub_one`,
    `sum_Icc_neg_one_zpow_sub_one_choose_two_pow_div_central_mul_harmonic_two_mul`.
  - Cubic odd-harmonic Theorem and relation `\label{eq.cqhkqwq}` (lines 571–590, using
    `Complex.harmonicNumberTwo_nat_sub_half` with `-2 * ζ(2) = -π² / 3`):
    `harmonicNumberTwo_nat_sub_half_sub_neg_one_half`,
    `harmonicNumberTwo_neg_three_halves`,
    `sum_choose_neg_one_zpow_sub_one_div_two_mul_sub_one_cube`.
  - Second-order odd-harmonic Theorem (`\label{eq.awov07j}`,
    lines 591–600):
    `sum_Icc_neg_one_zpow_sub_one_choose_mul_oddHarmonic_two`,
    `sum_Icc_neg_one_zpow_sub_one_choose_two_pow_div_central_mul_oddHarmonic_div`.
  - Mixed `H_k O_k` Theorem (line 604 and `\label{eq.wsi7oju}` line 605, lines 601–610):
    `sum_neg_one_zpow_sub_one_choose_two_pow_div_central_mul_harmonic_mul_oddHarmonic`,
    `sum_neg_one_pow_choose_two_pow_div_central_mul_harmonic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_10978

open Complex PaperLib

/-! ### Private pole-avoidance, half-integer binomial, and sign helpers -/

private lemma half_add_one_ne_neg_nat : ∀ m : ℕ, (1 / 2 : ℂ) + 1 ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg Complex.re hm
  norm_num [Complex.add_re, Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma neg_half_add_one_ne_neg_nat : ∀ m : ℕ, (-1 / 2 : ℂ) + 1 ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg Complex.re hm
  norm_num [Complex.add_re, Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma neg_half_ne_neg_nat : ∀ m : ℕ, (-1 / 2 : ℂ) ≠ -(m : ℂ) := by
  intro m hm
  have h1 : (-1 / 2 : ℝ) = -(m : ℝ) := by
    have hre := congrArg Complex.re hm
    simpa using hre
  have h2 : (2 * m : ℝ) = 1 := by linarith
  have h3 : 2 * m = 1 := by exact_mod_cast h2
  omega

private lemma central_choose_pos (k : ℕ) : 0 < (2 * k).choose k :=
  Nat.choose_pos (by omega)

private lemma central_choose_ne_zero_real (k : ℕ) : ((2 * k).choose k : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (central_choose_pos k))

private lemma central_choose_ne_zero_complex (k : ℕ) : ((2 * k).choose k : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (central_choose_pos k))

private lemma two_mul_add_one_ne_zero_real (k : ℕ) : 2 * (k : ℝ) + 1 ≠ 0 := by
  positivity

private lemma two_mul_add_one_ne_zero_complex (k : ℕ) : 2 * (k : ℂ) + 1 ≠ 0 := by
  exact_mod_cast (by omega : 2 * k + 1 ≠ 0)

private lemma two_mul_sub_one_ne_zero_real (k : ℕ) : 2 * (k : ℝ) - 1 ≠ 0 := by
  intro h
  have h2 : (2 * k : ℝ) = 1 := by linarith
  have h3 : 2 * k = 1 := by exact_mod_cast h2
  omega

private lemma two_mul_sub_one_ne_zero_complex (k : ℕ) : 2 * (k : ℂ) - 1 ≠ 0 := by
  intro h
  apply two_mul_sub_one_ne_zero_real k
  have hre := congrArg Complex.re h
  simpa using hre

private lemma neg_one_zpow_sub_one_real (k : ℕ) :
    (-1 : ℝ) ^ ((k : ℤ) - 1) = -((-1 : ℝ) ^ k) := by
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
  ring

private lemma neg_one_zpow_sub_one_complex (k : ℕ) :
    (-1 : ℂ) ^ ((k : ℤ) - 1) = -((-1 : ℂ) ^ k) := by
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
  ring

private lemma two_zpow_two_mul_sub_one_real (n : ℕ) :
    (2 : ℝ) ^ (2 * (n : ℤ) - 1) = (2 : ℝ) ^ (2 * n) / 2 := by
  rw [zpow_sub₀ (by norm_num), zpow_one,
    show (2 : ℤ) * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]

private lemma two_pow_two_mul_sub_one_real {n : ℕ} (hn : 1 ≤ n) :
    ((2 : ℝ) ^ (2 * n - 1)) = (2 : ℝ) ^ (2 * n) / 2 := by
  conv_rhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, pow_succ]
  ring

private lemma choose_two_mul_add_one_two_mul (k : ℕ) :
    (2 * k + 1).choose (2 * k) = 2 * k + 1 := by
  have hsymm := Nat.choose_symm (by omega : 2 * k ≤ 2 * k + 1)
  rw [show 2 * k + 1 - 2 * k = 1 by omega, Nat.choose_one_right] at hsymm
  exact hsymm.symm

private lemma gammaChoose_half_add_nat (k : ℕ) :
    gammaChoose ((1 / 2 : ℂ) + (k : ℂ)) (k : ℂ) =
      (2 * (k : ℂ) + 1) * ((2 * k).choose k : ℂ) / 2 ^ (2 * k) := by
  rw [add_comm, gammaChoose_nat_add_half (le_refl k), choose_two_mul_add_one_two_mul,
    Nat.choose_self, Nat.cast_one, div_one]
  push_cast
  ring

private lemma gammaChoose_neg_half_add_nat (k : ℕ) :
    gammaChoose ((-1 / 2 : ℂ) + (k : ℂ)) (k : ℂ) =
      ((2 * k).choose k : ℂ) / 2 ^ (2 * k) := by
  rw [show (-1 / 2 : ℂ) + (k : ℂ) = (k : ℂ) - 1 / 2 by ring,
    gammaChoose_nat_sub_half (le_refl k)]
  simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, div_one]
  ring

private lemma gammaChoose_nat_add_half_succ (n : ℕ) :
    gammaChoose ((n : ℂ) + 1 / 2) ((n : ℂ) + 1) =
      ((2 * n + 2).choose (n + 1) : ℂ) / 2 ^ (2 * n + 2) := by
  have hr : (n : ℂ) + 1 / 2 + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num [Complex.add_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrs : (n : ℂ) + 1 / 2 - ((n : ℂ) + 1) + 1 ≠ 0 := by norm_num
  have hstep := gammaChoose_add_one_left (r := (n : ℂ) + 1 / 2) (s := (n : ℂ) + 1) hr hrs
  have h1 : (n : ℂ) + 1 / 2 + 1 = (1 / 2 : ℂ) + ((n + 1 : ℕ) : ℂ) := by
    push_cast
    ring
  have h2 : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
  rw [h1, h2, gammaChoose_half_add_nat (n + 1)] at hstep
  have h3 : ((1 / 2 : ℂ) + ((n + 1 : ℕ) : ℂ)) /
      ((n : ℂ) + 1 / 2 - ((n + 1 : ℕ) : ℂ) + 1) =
      2 * ((n + 1 : ℕ) : ℂ) + 1 := by
    push_cast
    ring
  rw [h3] at hstep
  have hne : 2 * ((n + 1 : ℕ) : ℂ) + 1 ≠ 0 := two_mul_add_one_ne_zero_complex (n + 1)
  have h4 : 2 * (n + 1) = 2 * n + 2 := by ring
  rw [h4] at hstep
  have hcancel : gammaChoose ((n : ℂ) + 1 / 2) ((n + 1 : ℕ) : ℂ) =
      ((2 * n + 2).choose (n + 1) : ℂ) / 2 ^ (2 * n + 2) :=
    mul_left_cancel₀ hne (by linear_combination -hstep)
  rwa [← h2] at hcancel

private lemma sum_choose_neg_one_pow_div_odd_sq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) =
      2 ^ (2 * n + 1) / ((n : ℝ) + 1) *
        (Harmonic.oddHarmonic (n + 1) 1 / ((2 * n + 2).choose (n + 1) : ℝ)) := by
  apply Complex.ofReal_injective
  push_cast
  have h := sum_neg_one_pow_choose_div_add_sq n half_add_one_ne_neg_nat (by norm_num)
  have hlhs : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ k * ((n.choose k : ℂ) / ((1 / 2 : ℂ) + (k : ℂ)) ^ 2)) =
      4 * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (2 * (k : ℂ) + 1) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : 2 * (k : ℂ) + 1 ≠ 0 := two_mul_add_one_ne_zero_complex k
    have hk2 : (1 / 2 : ℂ) + (k : ℂ) = (2 * (k : ℂ) + 1) / 2 := by ring
    rw [hk2]
    field_simp [hk]
    ring
  rw [hlhs, show (1 / 2 : ℂ) - 1 = -1 / 2 by norm_num,
    harmonicNumber_nat_add_half_sub_neg_one_half, gammaChoose_nat_add_half_succ] at h
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hch : ((2 * n + 2).choose (n + 1) : ℂ) ≠ 0 := by
    simpa [show 2 * (n + 1) = 2 * n + 2 by ring] using central_choose_ne_zero_complex (n + 1)
  have hrhs : (1 / ((n : ℂ) + 1)) *
      (2 * (Harmonic.oddHarmonic (n + 1) 1 : ℂ) /
        (((2 * n + 2).choose (n + 1) : ℂ) / 2 ^ (2 * n + 2))) =
      4 * (2 ^ (2 * n + 1) / ((n : ℂ) + 1) *
        ((Harmonic.oddHarmonic (n + 1) 1 : ℂ) / ((2 * n + 2).choose (n + 1) : ℂ))) := by
    have hpow : (2 : ℂ) ^ (2 * n + 2) = 2 * 2 ^ (2 * n + 1) := by
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by ring, pow_succ]
      ring
    rw [hpow]
    field_simp [hn1, hch]
    ring
  rw [hrhs] at h
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h

private lemma sum_Icc_choose_neg_one_pow_succ_mul_div_two_mul_sub_one_sq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * ((k : ℝ) / (2 * (k : ℝ) - 1) ^ 2) =
      (2 : ℝ) ^ (2 * (n : ℤ) - 1) * Harmonic.oddHarmonic n 1 / ((2 * n).choose n : ℝ) := by
  apply Complex.ofReal_injective
  rw [two_zpow_two_mul_sub_one_real]
  push_cast
  have h := sum_Icc_neg_one_pow_choose_mul_div_add_sq n neg_half_add_one_ne_neg_nat
  have hlhs : (∑ k ∈ Finset.Icc 1 n,
      (n.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * ((k : ℂ) / ((k : ℂ) + (-1 / 2 : ℂ)) ^ 2)) =
      4 * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * ((k : ℂ) / (2 * (k : ℂ) - 1) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : 2 * (k : ℂ) - 1 ≠ 0 := two_mul_sub_one_ne_zero_complex k
    have hk2 : (k : ℂ) + (-1 / 2 : ℂ) = (2 * (k : ℂ) - 1) / 2 := by ring
    rw [hk2]
    field_simp [hk]
    ring
  have hsub : (n : ℂ) + (-1 / 2 : ℂ) = (n : ℂ) - 1 / 2 := by ring
  have hgc : gammaChoose ((n : ℂ) - 1 / 2) (n : ℂ) =
      ((2 * n).choose n : ℂ) / 2 ^ (2 * n) := by
    simpa [show (-1 / 2 : ℂ) + (n : ℂ) = (n : ℂ) - 1 / 2 by ring] using
      gammaChoose_neg_half_add_nat n
  rw [hlhs, hsub, harmonicNumber_nat_sub_half_sub_neg_one_half, hgc] at h
  have hch : ((2 * n).choose n : ℂ) ≠ 0 := central_choose_ne_zero_complex n
  have hrhs : 2 * (Harmonic.oddHarmonic n 1 : ℂ) /
      (((2 * n).choose n : ℂ) / 2 ^ (2 * n)) =
      4 * (2 ^ (2 * n) / 2 * (Harmonic.oddHarmonic n 1 : ℂ) / ((2 * n).choose n : ℂ)) := by
    field_simp [hch]
    ring
  rw [hrhs] at h
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h

private lemma sum_Icc_neg_one_zpow_sub_one_choose_two_pow_div_central_mul_oddHarmonic (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ ((k : ℤ) - 1) * (n.choose k : ℝ) *
          (2 ^ (2 * k) / ((2 * k).choose k : ℝ)) * Harmonic.oddHarmonic k 1 =
      2 * (n : ℝ) / (2 * (n : ℝ) - 1) ^ 2 := by
  let f : ℕ → ℝ := fun k ↦ -2 * (k : ℝ) / (2 * (k : ℝ) - 1) ^ 2
  let g : ℕ → ℝ := fun k ↦ 2 ^ (2 * k) / ((2 * k).choose k : ℝ) * Harmonic.oddHarmonic k 1
  have hf0 : f 0 = 0 := by simp [f]
  have hinv := Combinatorics.sum_Icc_neg_one_pow_choose_eq_of_zero (R := ℝ) (f := f) (g := g)
    hf0 (n := n) fun k _ _ ↦ by
      have hk := sum_Icc_choose_neg_one_pow_succ_mul_div_two_mul_sub_one_sq k
      rw [two_zpow_two_mul_sub_one_real] at hk
      have hmul : (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ j * (k.choose j : ℝ) * f j) =
          2 * ∑ j ∈ Finset.Icc 1 k,
            (k.choose j : ℝ) * (-1 : ℝ) ^ (j + 1) * ((j : ℝ) / (2 * (j : ℝ) - 1) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [f, pow_succ]
        ring
      rw [hmul, hk]
      simp only [g]
      ring
  have hneg : (∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ ((k : ℤ) - 1) * (n.choose k : ℝ) *
        (2 ^ (2 * k) / ((2 * k).choose k : ℝ)) * Harmonic.oddHarmonic k 1) =
      -∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k * (n.choose k : ℝ) * g k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_one_zpow_sub_one_real]
    simp only [g]
    ring
  rw [hneg, hinv]
  simp only [f]
  ring

/-! ### Mixed harmonic and first-order odd-harmonic transforms -/

/-- Alternating binomial transform of `2^(2 * k) * harmonic k / ((2 * k + 1) * (2 * k).choose k)`
in terms of the first-order odd harmonic number `Harmonic.oddHarmonic (n + 1) 1`: for every
`n : ℕ`,
`∑ k ∈ Finset.range (n + 1), n.choose k * (-1)^((k : ℤ) - 1) *
(2^(2 * k) * harmonic k / ((2 * k + 1) * (2 * k).choose k)) =
2 * oddHarmonic (n + 1) 1 / (2 * n + 1) - 2 / (2 * n + 1)^2`. -/
theorem sum_choose_neg_one_zpow_sub_one_two_pow_harmonic_div_odd_central (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ ((k : ℤ) - 1) *
          (2 ^ (2 * k) * (harmonic k : ℝ) /
            ((2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ))) =
      2 * Harmonic.oddHarmonic (n + 1) 1 / (2 * (n : ℝ) + 1) -
        2 / (2 * (n : ℝ) + 1) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Harmonic.oddHarmonic_one_left]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    apply Complex.ofReal_injective
    push_cast
    have h := sum_neg_one_pow_sub_one_choose_div_gammaChoose_mul_harmonic hn
      half_add_one_ne_neg_nat
    have hlhs : (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * (-1 : ℂ) ^ ((k : ℤ) - 1) *
          (2 ^ (2 * k) * (harmonic k : ℂ) /
            ((2 * (k : ℂ) + 1) * ((2 * k).choose k : ℂ)))) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ ((k : ℤ) - 1) *
            ((n.choose k : ℂ) / gammaChoose ((1 / 2 : ℂ) + (k : ℂ)) (k : ℂ)) *
              (harmonic k : ℂ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [gammaChoose_half_add_nat]
      have hk1 : 2 * (k : ℂ) + 1 ≠ 0 := two_mul_add_one_ne_zero_complex k
      have hk2 : ((2 * k).choose k : ℂ) ≠ 0 := central_choose_ne_zero_complex k
      field_simp [hk1, hk2]
    rw [hlhs, h, harmonicNumber_nat_add_half_sub_one_half]
    have hn1 : 2 * (n : ℂ) + 1 ≠ 0 := two_mul_add_one_ne_zero_complex n
    have hn2 : (n : ℂ) + (1 / 2 : ℂ) = (2 * (n : ℂ) + 1) / 2 := by ring
    rw [hn2]
    field_simp [hn1]
    ring

/-- Alternating binomial transform of `2^(2 * k) * harmonic k / (2 * k).choose k` in terms of
`Harmonic.oddHarmonic n 1`: for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), n.choose k * (-1)^k * (2^(2 * k) * harmonic k / (2 * k).choose k) =
2 * oddHarmonic n 1 / (2 * n - 1) - 4 * n / (2 * n - 1)^2`. -/
theorem sum_choose_neg_one_pow_two_pow_harmonic_div_central (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          (2 ^ (2 * k) * (harmonic k : ℝ) / ((2 * k).choose k : ℝ)) =
      2 * Harmonic.oddHarmonic n 1 / (2 * (n : ℝ) - 1) -
        4 * (n : ℝ) / (2 * (n : ℝ) - 1) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Harmonic.oddHarmonic_zero_left]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    apply Complex.ofReal_injective
    push_cast
    have h := sum_neg_one_pow_sub_one_choose_div_gammaChoose_mul_harmonic hn
      neg_half_add_one_ne_neg_nat
    have hlhs : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ ((k : ℤ) - 1) *
          ((n.choose k : ℂ) / gammaChoose ((-1 / 2 : ℂ) + (k : ℂ)) (k : ℂ)) *
            (harmonic k : ℂ)) =
        -∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * (-1 : ℂ) ^ k *
            (2 ^ (2 * k) * (harmonic k : ℂ) / ((2 * k).choose k : ℂ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [gammaChoose_neg_half_add_nat, neg_one_zpow_sub_one_complex]
      have hk : ((2 * k).choose k : ℂ) ≠ 0 := central_choose_ne_zero_complex k
      field_simp [hk]
    have hsub : (n : ℂ) + (-1 / 2 : ℂ) = (n : ℂ) - 1 / 2 := by ring
    rw [hlhs, hsub, harmonicNumber_nat_sub_half_sub_neg_one_half] at h
    have hn1 : 2 * (n : ℂ) - 1 ≠ 0 := two_mul_sub_one_ne_zero_complex n
    have hn2 : (n : ℂ) - 1 / 2 = (2 * (n : ℂ) - 1) / 2 := by ring
    rw [hn2] at h
    have hrhs : (-1 / 2 : ℂ) / ((2 * (n : ℂ) - 1) / 2) *
          (2 * (Harmonic.oddHarmonic n 1 : ℂ)) +
        (n : ℂ) / ((2 * (n : ℂ) - 1) / 2) ^ 2 =
        -(2 * (Harmonic.oddHarmonic n 1 : ℂ) / (2 * (n : ℂ) - 1) -
          4 * (n : ℂ) / (2 * (n : ℂ) - 1) ^ 2) := by
      field_simp [hn1]
      ring
    rw [hrhs] at h
    exact neg_inj.mp h

/-- Alternating binomial transform of `Harmonic.oddHarmonic (k + 1) 1 / (2 * k + 1)`: for every
`n : ℕ`,
`∑ k ∈ Finset.range (n + 1), n.choose k * (-1)^k * (oddHarmonic (k + 1) 1 / (2 * k + 1)) =
2^(2 * n + 1) / (n + 1) * (oddHarmonic (n + 1) 1 / (2 * n + 2).choose (n + 1)) -
2^(2 * (n : ℤ) - 1) / (2 * n + 1) * (harmonic n / (2 * n).choose n)`. -/
theorem sum_choose_neg_one_pow_oddHarmonic_succ_div_odd (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          (Harmonic.oddHarmonic (k + 1) 1 / (2 * (k : ℝ) + 1)) =
      2 ^ (2 * n + 1) / ((n : ℝ) + 1) *
          (Harmonic.oddHarmonic (n + 1) 1 / ((2 * n + 2).choose (n + 1) : ℝ)) -
        (2 : ℝ) ^ (2 * (n : ℤ) - 1) / (2 * (n : ℝ) + 1) *
          ((harmonic n : ℝ) / ((2 * n).choose n : ℝ)) := by
  let f : ℕ → ℝ := fun k ↦
    -(2 ^ (2 * k) * (harmonic k : ℝ) / ((2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ)))
  let g : ℕ → ℝ := fun k ↦
    2 * Harmonic.oddHarmonic (k + 1) 1 / (2 * (k : ℝ) + 1) - 2 / (2 * (k : ℝ) + 1) ^ 2
  have hfg : ∀ k : ℕ,
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * f j = g k := by
    intro k
    rw [show g k = _ from
      (sum_choose_neg_one_zpow_sub_one_two_pow_harmonic_div_odd_central k).symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_one_zpow_sub_one_real]
    simp only [f]
    ring
  have hinv := (Combinatorics.sum_neg_one_pow_choose_eq_iff.mp hfg) n
  have hsplit : (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * g k) =
      2 * (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ k *
            (Harmonic.oddHarmonic (k + 1) 1 / (2 * (k : ℝ) + 1))) -
        2 * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [g]
    ring
  rw [hsplit, sum_choose_neg_one_pow_div_odd_sq] at hinv
  simp only [f] at hinv
  rw [two_zpow_two_mul_sub_one_real]
  have hn1 : 2 * (n : ℝ) + 1 ≠ 0 := two_mul_add_one_ne_zero_real n
  have hch : ((2 * n).choose n : ℝ) ≠ 0 := central_choose_ne_zero_real n
  have hrhs : -(2 ^ (2 * n) * (harmonic n : ℝ) /
      ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) =
      -2 * ((2 : ℝ) ^ (2 * n) / 2 / (2 * (n : ℝ) + 1) *
        ((harmonic n : ℝ) / ((2 * n).choose n : ℝ))) := by
    field_simp [hn1, hch]
  rw [hrhs] at hinv
  linear_combination (1 / 2 : ℝ) * hinv

/-- Alternating binomial transform of `Harmonic.oddHarmonic k 1 / (2 * k - 1)`: for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), n.choose k * (-1)^k * (oddHarmonic k 1 / (2 * k - 1)) =
2^(2 * (n : ℤ) - 1) / (2 * n).choose n * (harmonic n - 2 * oddHarmonic n 1)`. -/
theorem sum_choose_neg_one_pow_oddHarmonic_div_two_mul_sub_one (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          (Harmonic.oddHarmonic k 1 / (2 * (k : ℝ) - 1)) =
      (2 : ℝ) ^ (2 * (n : ℤ) - 1) / ((2 * n).choose n : ℝ) *
        ((harmonic n : ℝ) - 2 * Harmonic.oddHarmonic n 1) := by
  let f : ℕ → ℝ := fun k ↦ 2 ^ (2 * k) * (harmonic k : ℝ) / ((2 * k).choose k : ℝ)
  let g : ℕ → ℝ := fun k ↦
    2 * Harmonic.oddHarmonic k 1 / (2 * (k : ℝ) - 1) - 4 * (k : ℝ) / (2 * (k : ℝ) - 1) ^ 2
  have hfg : ∀ k : ℕ,
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * f j = g k := by
    intro k
    rw [show g k = _ from (sum_choose_neg_one_pow_two_pow_harmonic_div_central k).symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f]
    ring
  have hinv := (Combinatorics.sum_neg_one_pow_choose_eq_iff.mp hfg) n
  have hterm1 : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (n.choose k : ℝ) *
        (2 * Harmonic.oddHarmonic k 1 / (2 * (k : ℝ) - 1))) =
      2 * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          (Harmonic.oddHarmonic k 1 / (2 * (k : ℝ) - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm2 : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (n.choose k : ℝ) * (4 * (k : ℝ) / (2 * (k : ℝ) - 1) ^ 2)) =
      -4 * ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * ((k : ℝ) / (2 * (k : ℝ) - 1) ^ 2) := by
    rw [Combinatorics.sum_range_neg_one_pow_choose_eq_sum_Icc
      (f := fun k ↦ 4 * (k : ℝ) / (2 * (k : ℝ) - 1) ^ 2) (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]
    ring
  have hsplit : (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * g k) =
      2 * (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ k *
            (Harmonic.oddHarmonic k 1 / (2 * (k : ℝ) - 1))) +
        4 * ∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * ((k : ℝ) / (2 * (k : ℝ) - 1) ^ 2) := by
    have hsub : (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * g k) =
        (∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * (n.choose k : ℝ) *
              (2 * Harmonic.oddHarmonic k 1 / (2 * (k : ℝ) - 1))) -
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * (n.choose k : ℝ) * (4 * (k : ℝ) / (2 * (k : ℝ) - 1) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [g]
      ring
    rw [hsub, hterm1, hterm2]
    ring
  rw [hsplit, sum_Icc_choose_neg_one_pow_succ_mul_div_two_mul_sub_one_sq] at hinv
  simp only [f] at hinv
  rw [two_zpow_two_mul_sub_one_real] at hinv ⊢
  linear_combination (1 / 2 : ℝ) * hinv

/-- Positive-index alternating central-binomial transform of `harmonic (2 * k)`: for every
`n : ℕ`,
`∑ k ∈ Finset.Icc 1 n, (-1)^((k : ℤ) - 1) * n.choose k * (2^(2 * k) / (2 * k).choose k) *
harmonic (2 * k) = 4 * n / (2 * n - 1)^2 - oddHarmonic n 1 / (2 * n - 1)`. -/
theorem sum_Icc_neg_one_zpow_sub_one_choose_two_pow_div_central_mul_harmonic_two_mul (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ ((k : ℤ) - 1) * (n.choose k : ℝ) *
          (2 ^ (2 * k) / ((2 * k).choose k : ℝ)) * (harmonic (2 * k) : ℝ) =
      4 * (n : ℝ) / (2 * (n : ℝ) - 1) ^ 2 -
        Harmonic.oddHarmonic n 1 / (2 * (n : ℝ) - 1) := by
  have h1 := sum_choose_neg_one_pow_two_pow_harmonic_div_central n
  have h2 := sum_Icc_neg_one_zpow_sub_one_choose_two_pow_div_central_mul_oddHarmonic n
  have h1_Icc : (∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ ((k : ℤ) - 1) * (n.choose k : ℝ) *
        (2 ^ (2 * k) / ((2 * k).choose k : ℝ)) * ((harmonic k : ℝ) / 2)) =
      -(1 / 2 : ℝ) * (2 * Harmonic.oddHarmonic n 1 / (2 * (n : ℝ) - 1) -
        4 * (n : ℝ) / (2 * (n : ℝ) - 1) ^ 2) := by
    rw [← h1, Finset.mul_sum]
    have h0 : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) *
          (-(1 / 2 : ℝ) * (2 ^ (2 * k) * (harmonic k : ℝ) / ((2 * k).choose k : ℝ)))) =
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ k * (n.choose k : ℝ) *
            (-(1 / 2 : ℝ) * (2 ^ (2 * k) * (harmonic k : ℝ) / ((2 * k).choose k : ℝ))) :=
      Combinatorics.sum_range_neg_one_pow_choose_eq_sum_Icc (by simp) n
    have hcongr1 : (∑ k ∈ Finset.range (n + 1),
        -(1 / 2 : ℝ) * ((n.choose k : ℝ) * (-1 : ℝ) ^ k *
          (2 ^ (2 * k) * (harmonic k : ℝ) / ((2 * k).choose k : ℝ)))) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (n.choose k : ℝ) *
            (-(1 / 2 : ℝ) * (2 ^ (2 * k) * (harmonic k : ℝ) / ((2 * k).choose k : ℝ))) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcongr1, h0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_one_zpow_sub_one_real]
    ring
  have hsplit : (∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ ((k : ℤ) - 1) * (n.choose k : ℝ) *
        (2 ^ (2 * k) / ((2 * k).choose k : ℝ)) * (harmonic (2 * k) : ℝ)) =
      (∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ ((k : ℤ) - 1) * (n.choose k : ℝ) *
            (2 ^ (2 * k) / ((2 * k).choose k : ℝ)) * ((harmonic k : ℝ) / 2)) +
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ ((k : ℤ) - 1) * (n.choose k : ℝ) *
            (2 ^ (2 * k) / ((2 * k).choose k : ℝ)) * Harmonic.oddHarmonic k 1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Harmonic.harmonic_two_mul]
    ring
  rw [hsplit, h1_Icc, h2]
  ring

/-! ### Half-integer second-order harmonic relations and cubic odd-harmonic sum -/

/-- Second-order half-integer harmonic difference: for every `n : ℕ`,
`Complex.harmonicNumberTwo (n - 1 / 2) - Complex.harmonicNumberTwo (-1 / 2) =
4 * Harmonic.oddHarmonic n 2`. -/
theorem harmonicNumberTwo_nat_sub_half_sub_neg_one_half (n : ℕ) :
    harmonicNumberTwo ((n : ℂ) - 1 / 2) - harmonicNumberTwo (-1 / 2) =
      4 * (Harmonic.oddHarmonic n 2 : ℂ) := by
  rw [harmonicNumberTwo_nat_sub_half, harmonicNumberTwo_neg_one_half]
  ring

/-- Second-order complex harmonic number at `-3 / 2`:
`Complex.harmonicNumberTwo (-3 / 2) = -((Real.pi : ℂ)^2 / 3) - 4`. -/
theorem harmonicNumberTwo_neg_three_halves :
    harmonicNumberTwo (-3 / 2) = -((Real.pi : ℂ) ^ 2 / 3) - 4 := by
  have h := harmonicNumberTwo_sub_one neg_half_ne_neg_nat
  rw [show (-1 / 2 : ℂ) - 1 = -3 / 2 by norm_num, harmonicNumberTwo_neg_one_half,
    show (1 : ℂ) / (-1 / 2 : ℂ) ^ 2 = 4 by norm_num] at h
  linear_combination -h

/-- Cubic-denominator alternating binomial sum in terms of first- and second-order odd harmonic
numbers: for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), n.choose k * ((-1)^((k : ℤ) - 1) / (2 * k - 1)^3) =
2^(2 * (n : ℤ) - 1) / (2 * n).choose n *
((oddHarmonic n 1 - 1)^2 + oddHarmonic n 2 + 1)`. -/
theorem sum_choose_neg_one_zpow_sub_one_div_two_mul_sub_one_cube (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((-1 : ℝ) ^ ((k : ℤ) - 1) / (2 * (k : ℝ) - 1) ^ 3) =
      (2 : ℝ) ^ (2 * (n : ℤ) - 1) / ((2 * n).choose n : ℝ) *
        ((Harmonic.oddHarmonic n 1 - 1) ^ 2 + Harmonic.oddHarmonic n 2 + 1) := by
  apply Complex.ofReal_injective
  rw [two_zpow_two_mul_sub_one_real]
  push_cast
  have h := sum_neg_one_pow_choose_div_add_cube n neg_half_add_one_ne_neg_nat (by norm_num)
  have hlhs : (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * ((-1 : ℂ) ^ k / ((k : ℂ) + (-1 / 2 : ℂ)) ^ 3)) =
      -8 * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((-1 : ℂ) ^ ((k : ℤ) - 1) / (2 * (k : ℂ) - 1) ^ 3) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_one_zpow_sub_one_complex]
    have hk : 2 * (k : ℂ) - 1 ≠ 0 := two_mul_sub_one_ne_zero_complex k
    have hk2 : (k : ℂ) + (-1 / 2 : ℂ) = (2 * (k : ℂ) - 1) / 2 := by ring
    rw [hk2]
    field_simp [hk]
    ring
  have hsub1 : (n : ℂ) + (-1 / 2 : ℂ) = (n : ℂ) - 1 / 2 := by ring
  have hsub2 : (-1 / 2 : ℂ) - 1 = -3 / 2 := by norm_num
  have hh2_diff : -harmonicNumberTwo (-3 / 2) + harmonicNumberTwo ((n : ℂ) - 1 / 2) =
      4 * (Harmonic.oddHarmonic n 2 : ℂ) + 4 := by
    rw [harmonicNumberTwo_neg_three_halves, harmonicNumberTwo_nat_sub_half]
    ring
  rw [hlhs, hsub1, hsub2, gammaChoose_nat_sub_half_succ,
    harmonicNumber_nat_sub_half_sub_neg_three_halves] at h
  have hbracket : (2 * ((Harmonic.oddHarmonic n 1 : ℂ) - 1)) ^ 2 -
      harmonicNumberTwo (-3 / 2) + harmonicNumberTwo ((n : ℂ) - 1 / 2) =
      4 * (((Harmonic.oddHarmonic n 1 : ℂ) - 1) ^ 2 +
        (Harmonic.oddHarmonic n 2 : ℂ) + 1) := by
    linear_combination hh2_diff
  rw [hbracket] at h
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2n2 : 2 * (n : ℂ) + 2 ≠ 0 := by
    have : 2 * (n : ℂ) + 2 = 2 * ((n : ℂ) + 1) := by ring
    rw [this]
    exact mul_ne_zero (by norm_num) hn1
  have hch : ((2 * n).choose n : ℂ) ≠ 0 := central_choose_ne_zero_complex n
  have hrhs : 1 / (2 * (n : ℂ) + 2) *
      (-(1 / ((n : ℂ) + 1)) * ((2 * n).choose n : ℂ) / 2 ^ (2 * n + 1))⁻¹ *
      (4 * (((Harmonic.oddHarmonic n 1 : ℂ) - 1) ^ 2 +
        (Harmonic.oddHarmonic n 2 : ℂ) + 1)) =
      -8 * (2 ^ (2 * n) / 2 / ((2 * n).choose n : ℂ) *
        (((Harmonic.oddHarmonic n 1 : ℂ) - 1) ^ 2 +
          (Harmonic.oddHarmonic n 2 : ℂ) + 1)) := by
    rw [pow_succ]
    field_simp [hn1, h2n2, hch]
    ring
  rw [hrhs] at h
  exact mul_left_cancel₀ (by norm_num : (-8 : ℂ) ≠ 0) h

/-! ### Second-order odd-harmonic binomial transforms -/

/-- Positive-index alternating binomial transform of `Harmonic.oddHarmonic k 2`: for `1 ≤ n`,
`∑ k ∈ Finset.Icc 1 n, (-1)^((k : ℤ) - 1) * n.choose k * oddHarmonic k 2 =
2^(2 * n - 1) / (2 * n).choose n * (oddHarmonic n 1 / n)`. -/
theorem sum_Icc_neg_one_zpow_sub_one_choose_mul_oddHarmonic_two {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ ((k : ℤ) - 1) * (n.choose k : ℝ) * Harmonic.oddHarmonic k 2 =
      2 ^ (2 * n - 1) / ((2 * n).choose n : ℝ) *
        (Harmonic.oddHarmonic n 1 / (n : ℝ)) := by
  apply Complex.ofReal_injective
  rw [two_pow_two_mul_sub_one_real hn]
  push_cast
  have h := sum_neg_one_pow_sub_one_choose_mul_harmonicNumberTwo hn neg_half_add_one_ne_neg_nat
  have hconst : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * (-((Real.pi : ℂ) ^ 2 / 3)) = 0 := by
    have hzero := Combinatorics.altBinomialTransform_const (-((Real.pi : ℂ) ^ 2 / 3)) n
    rw [Combinatorics.altBinomialTransform_ring_apply, ite_eq_right (Nat.ne_of_gt hn)] at hzero
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← hzero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_one_zpow_sub_one_complex]
    ring
  have hlhs_range : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) *
        harmonicNumberTwo ((k : ℂ) + (-1 / 2 : ℂ))) =
      4 * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * (Harmonic.oddHarmonic k 2 : ℂ) := by
    have hsplit : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) *
          harmonicNumberTwo ((k : ℂ) + (-1 / 2 : ℂ))) =
        (∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * (-((Real.pi : ℂ) ^ 2 / 3))) +
          4 * ∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * (Harmonic.oddHarmonic k 2 : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (k : ℂ) + (-1 / 2 : ℂ) = (k : ℂ) - 1 / 2 by ring, harmonicNumberTwo_nat_sub_half]
      ring
    rw [hsplit, hconst, zero_add]
  have hlhs_Icc : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * (Harmonic.oddHarmonic k 2 : ℂ)) =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * (Harmonic.oddHarmonic k 2 : ℂ) := by
    have h0 := Combinatorics.sum_range_neg_one_pow_choose_eq_sum_Icc
      (f := fun k ↦ -(Harmonic.oddHarmonic k 2 : ℂ))
      (by simp [Harmonic.oddHarmonic_zero_left]) n
    have hc1 : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * (Harmonic.oddHarmonic k 2 : ℂ)) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (n.choose k : ℂ) * -(Harmonic.oddHarmonic k 2 : ℂ) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [neg_one_zpow_sub_one_complex]; ring
    have hc2 : (∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ k * (n.choose k : ℂ) * -(Harmonic.oddHarmonic k 2 : ℂ)) =
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * (Harmonic.oddHarmonic k 2 : ℂ) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [neg_one_zpow_sub_one_complex]; ring
    rw [hc1, h0, hc2]
  have hsub : (n : ℂ) + (-1 / 2 : ℂ) = (n : ℂ) - 1 / 2 := by ring
  have hgc : gammaChoose ((n : ℂ) - 1 / 2) (n : ℂ) =
      ((2 * n).choose n : ℂ) / 2 ^ (2 * n) := by
    simpa [show (-1 / 2 : ℂ) + (n : ℂ) = (n : ℂ) - 1 / 2 by ring] using
      gammaChoose_neg_half_add_nat n
  rw [hlhs_range, hlhs_Icc, hsub, harmonicNumber_nat_sub_half_sub_neg_one_half, hgc] at h
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hch : ((2 * n).choose n : ℂ) ≠ 0 := central_choose_ne_zero_complex n
  have hrhs : 2 * (Harmonic.oddHarmonic n 1 : ℂ) /
      ((n : ℂ) * (((2 * n).choose n : ℂ) / 2 ^ (2 * n))) =
      4 * (2 ^ (2 * n) / 2 / ((2 * n).choose n : ℂ) *
        ((Harmonic.oddHarmonic n 1 : ℂ) / (n : ℂ))) := by
    field_simp [hn0, hch]
    ring
  rw [hrhs] at h
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h

/-- Positive-index alternating binomial inverse of
`sum_Icc_neg_one_zpow_sub_one_choose_mul_oddHarmonic_two`: for `1 ≤ n`,
`∑ k ∈ Finset.Icc 1 n, (-1)^((k : ℤ) - 1) * n.choose k * (2^(2 * k - 1) / (2 * k).choose k) *
(oddHarmonic k 1 / k) = oddHarmonic n 2`. -/
theorem sum_Icc_neg_one_zpow_sub_one_choose_two_pow_div_central_mul_oddHarmonic_div
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ ((k : ℤ) - 1) * (n.choose k : ℝ) *
          (2 ^ (2 * k - 1) / ((2 * k).choose k : ℝ)) *
          (Harmonic.oddHarmonic k 1 / (k : ℝ)) =
      Harmonic.oddHarmonic n 2 := by
  let f : ℕ → ℝ := fun k ↦ -Harmonic.oddHarmonic k 2
  let g : ℕ → ℝ := fun k ↦
    2 ^ (2 * k - 1) / ((2 * k).choose k : ℝ) * (Harmonic.oddHarmonic k 1 / (k : ℝ))
  have hinv := Combinatorics.sum_Icc_neg_one_pow_choose_eq (R := ℝ) (f := f) (g := g) hn
    fun k _ hk1 ↦ by
      rw [show g k = _ from (sum_Icc_neg_one_zpow_sub_one_choose_mul_oddHarmonic_two hk1).symm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_one_zpow_sub_one_real]
      simp only [f]
      ring
  have hneg : (∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ ((k : ℤ) - 1) * (n.choose k : ℝ) *
        (2 ^ (2 * k - 1) / ((2 * k).choose k : ℝ)) *
        (Harmonic.oddHarmonic k 1 / (k : ℝ))) =
      -∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k * (n.choose k : ℝ) * g k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_one_zpow_sub_one_real]
    simp only [g]
    ring
  rw [hneg, hinv]
  simp [f]

/-! ### Weighted `H_k O_k` and `H_k` central-binomial sums -/

/-- Alternating central-binomial transform of `harmonic k` in terms of `Harmonic.oddHarmonic n 1`:
for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * n.choose k * (2^(2 * k) / (2 * k).choose k) * harmonic k =
2 * oddHarmonic n 1 / (2 * n - 1) - 4 * n / (2 * n - 1)^2`. -/
theorem sum_neg_one_pow_choose_two_pow_div_central_mul_harmonic (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) *
          (2 ^ (2 * k) / ((2 * k).choose k : ℝ)) * (harmonic k : ℝ) =
      2 * Harmonic.oddHarmonic n 1 / (2 * (n : ℝ) - 1) -
        4 * (n : ℝ) / (2 * (n : ℝ) - 1) ^ 2 := by
  rw [← sum_choose_neg_one_pow_two_pow_harmonic_div_central n]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Alternating central-binomial transform of the product `harmonic k * Harmonic.oddHarmonic k 1`:
for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), (-1)^((k : ℤ) - 1) * n.choose k * (2^(2 * k) / (2 * k).choose k) *
harmonic k * oddHarmonic k 1 =
8 * n / (2 * n - 1)^3 - 4 * n * oddHarmonic n 1 / (2 * n - 1)^2 -
2 * oddHarmonic n 2 / (2 * n - 1)`. -/
theorem sum_neg_one_zpow_sub_one_choose_two_pow_div_central_mul_harmonic_mul_oddHarmonic
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ ((k : ℤ) - 1) * (n.choose k : ℝ) *
          (2 ^ (2 * k) / ((2 * k).choose k : ℝ)) * (harmonic k : ℝ) *
          Harmonic.oddHarmonic k 1 =
      8 * (n : ℝ) / (2 * (n : ℝ) - 1) ^ 3 -
        4 * (n : ℝ) * Harmonic.oddHarmonic n 1 / (2 * (n : ℝ) - 1) ^ 2 -
        2 * Harmonic.oddHarmonic n 2 / (2 * (n : ℝ) - 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Harmonic.oddHarmonic_zero_left]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    apply Complex.ofReal_injective
    push_cast
    have h := sum_neg_one_pow_sub_one_choose_div_gammaChoose_mul_harmonic_mul hn
      neg_half_add_one_ne_neg_nat
    have hwsi : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) *
          (2 ^ (2 * k) / ((2 * k).choose k : ℂ)) * (harmonic k : ℂ)) =
        2 * (Harmonic.oddHarmonic n 1 : ℂ) / (2 * (n : ℂ) - 1) -
          4 * (n : ℂ) / (2 * (n : ℂ) - 1) ^ 2 := by
      have hw := congrArg (Complex.ofReal : ℝ → ℂ)
        (sum_neg_one_pow_choose_two_pow_div_central_mul_harmonic n)
      push_cast at hw
      exact hw
    have hlhs : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ ((k : ℤ) - 1) *
          ((n.choose k : ℂ) / gammaChoose ((-1 / 2 : ℂ) + (k : ℂ)) (-1 / 2 : ℂ)) *
          (harmonic k : ℂ) * harmonicNumber ((k : ℂ) + (-1 / 2 : ℂ))) =
        2 * (∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) *
              (2 ^ (2 * k) / ((2 * k).choose k : ℂ)) * (harmonic k : ℂ) *
              (Harmonic.oddHarmonic k 1 : ℂ)) +
          2 * Complex.log 2 *
            (2 * (Harmonic.oddHarmonic n 1 : ℂ) / (2 * (n : ℂ) - 1) -
              4 * (n : ℂ) / (2 * (n : ℂ) - 1) ^ 2) := by
      rw [← hwsi, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← gammaChoose_add_right_comm (-1 / 2 : ℂ) (k : ℂ), gammaChoose_neg_half_add_nat,
        show (k : ℂ) + (-1 / 2 : ℂ) = (k : ℂ) - 1 / 2 by ring,
        harmonicNumber_nat_sub_half, neg_one_zpow_sub_one_complex]
      have hk : ((2 * k).choose k : ℂ) ≠ 0 := central_choose_ne_zero_complex k
      field_simp [hk]
      ring
    have hsub : (n : ℂ) + (-1 / 2 : ℂ) = (n : ℂ) - 1 / 2 := by ring
    rw [hlhs, hsub, harmonicNumber_nat_sub_half_sub_neg_one_half,
      harmonicNumberTwo_nat_sub_half_sub_neg_one_half, harmonicNumber_neg_one_half] at h
    have hn1 : 2 * (n : ℂ) - 1 ≠ 0 := two_mul_sub_one_ne_zero_complex n
    have hn2 : (n : ℂ) - 1 / 2 = (2 * (n : ℂ) - 1) / 2 := by ring
    rw [hn2] at h
    have hrhs : 1 / ((2 * (n : ℂ) - 1) / 2) *
          ((-1 / 2 : ℂ) * (-2 * Complex.log 2) - (n : ℂ) / ((2 * (n : ℂ) - 1) / 2)) *
          (2 * (Harmonic.oddHarmonic n 1 : ℂ)) +
        (-1 / 2 : ℂ) / ((2 * (n : ℂ) - 1) / 2) *
          (4 * (Harmonic.oddHarmonic n 2 : ℂ)) +
        (n : ℂ) / ((2 * (n : ℂ) - 1) / 2) ^ 2 *
          (2 / ((2 * (n : ℂ) - 1) / 2) + -2 * Complex.log 2) =
        2 * (8 * (n : ℂ) / (2 * (n : ℂ) - 1) ^ 3 -
            4 * (n : ℂ) * (Harmonic.oddHarmonic n 1 : ℂ) / (2 * (n : ℂ) - 1) ^ 2 -
            2 * (Harmonic.oddHarmonic n 2 : ℂ) / (2 * (n : ℂ) - 1)) +
          2 * Complex.log 2 *
            (2 * (Harmonic.oddHarmonic n 1 : ℂ) / (2 * (n : ℂ) - 1) -
              4 * (n : ℂ) / (2 * (n : ℂ) - 1) ^ 2) := by
      field_simp [hn1]
      ring
    rw [hrhs] at h
    linear_combination (1 / 2 : ℂ) * h

end Papers.arxiv_2405_10978
