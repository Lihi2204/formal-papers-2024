module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, "Series
   associated with a forgotten identity of N\"orlund", arXiv:2410.22343 (v1),
   https://arxiv.org/abs/2410.22343. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexHarmonic
public import PaperLib.NumberTheory.Bernoulli.Hyperharmonic.Analytic
public import PaperLib.NumberTheory.Harmonic.OddHarmonic

import PaperLib.Analysis.SpecialFunctions.NorlundTrigamma
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Papers.arxiv_2410_22343.Defs
import PaperLib.Analysis.SpecialFunctions.ComplexGammaBinomial

/-!
# Catalan-Binomial and Harmonic Series from Nörlund's Identity (`arXiv:2410.22343v1`)

This module formalizes Theorems `Cat_series1`–`Cat_series3`, Corollary `Cat_series4`, and the
Remark following `Cat_series4` from Section 2 (`main.tex:271–358`) of Kunle Adegoke and Robert
Frontczak, *Series associated with a forgotten identity of Nörlund* (`arXiv:2410.22343v1`).

## Main declarations

* `Papers.arxiv_2410_22343.cat_series1_general`, `cat_series1_general_tsum`,
  `cat_series1_one`, `cat_series1_one_tsum`, `cat_series1_two`, `cat_series1_two_tsum`:
  Theorem `Cat_series1` (`\eqref{eq.n0r1wj4}` and `z = 1, 2` specializations).
* `Papers.arxiv_2410_22343.cat_series2_diff`, `cat_series2_diff_tsum`,
  `cat_series2_general`, `cat_series2_general_tsum`, `cat_series2_oddHarmonic`,
  `cat_series2_oddHarmonic_tsum`, `cat_series2_harmonic`, `cat_series2_harmonic_tsum`:
  Theorem `Cat_series2` (`\eqref{eq.ue5hg8p}` via termwise differentiation, plus `z = 1/2` and
  `z = 1` specializations).
* `Papers.arxiv_2410_22343.cat_series3_general`, `cat_series3_general_tsum`,
  `cat_series3_one`, `cat_series3_one_tsum`, `cat_series3_two`, `cat_series3_two_tsum`:
  Theorem `Cat_series3` (`\eqref{eq.cat_series3}` and `z = 1, 2` specializations).
* `Papers.arxiv_2410_22343.cat_series4_general`, `cat_series4_general_tsum`,
  `cat_series4_remark`, `cat_series4_remark_tsum`, `cat_series4_remark_eq_cat_series3_two`:
  Corollary `Cat_series4` (`\eqref{eq.cat_series4}`) and the Remark at `main.tex:353–358`.

## Source correspondence

* `main.tex`:
  - Theorem `Cat_series1` (L271–300, Eq. `\eqref{eq.n0r1wj4}`): `cat_series1_general`,
    `cat_series1_one`, `cat_series1_two` (and `*_tsum`).
  - Theorem `Cat_series2` (L302–324, Eqs. `\eqref{eq.nruaw64}`, `\eqref{eq.osdi1i1}`,
    `\eqref{eq.ue5hg8p}`): `cat_series2_diff`, `cat_series2_general`, `cat_series2_oddHarmonic`,
    `cat_series2_harmonic` (and `*_tsum`).
  - Theorem `Cat_series3` (L326–341, Eq. `\eqref{eq.cat_series3}`): `cat_series3_general`,
    `cat_series3_one`, `cat_series3_two` (and `*_tsum`).
  - Corollary `Cat_series4` (L343–351, Eq. `\eqref{eq.cat_series4}`): `cat_series4_general`
    (and `cat_series4_general_tsum`).
  - Remark (L353–358, Eq. (356)): `cat_series4_remark`, `cat_series4_remark_tsum`,
    `cat_series4_remark_eq_cat_series3_two`.

## Formalization Notes

* Theorems `Cat_series1` (`main.tex:279–282`) and `Cat_series2` (`main.tex:310–314`) state
  `0 ≠ z ∈ ℂ \ ℤ⁻` and `2z ∉ ℤ⁻`, omitting the convergence condition `Re(z) > -1/2` (the series
  diverge e.g. at `z = -7/4`). `cat_series1_general`, `cat_series2_diff`, and
  `cat_series2_general` require `-(1 / 2 : ℝ) < z.re` and `z ≠ 0`.
* Theorem `Cat_series3` (`main.tex:334–337`) and Corollary `Cat_series4` (`main.tex:344–347`)
  state `z - 3/2 ∉ ℤ⁻`, omitting the convergence condition `Re(z) > 1/2` (the series diverge
  e.g. at `z = -3/4`, and `Cat_series3` also diverges at `z = 0`). `cat_series3_general` and
  `cat_series4_general` require `(1 / 2 : ℝ) < z.re`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Finset PaperLib
open scoped Nat Real Topology

namespace Papers.arxiv_2410_22343

/-! ### Private Algebraic and Special-Value Helpers -/

private lemma prod_range_succ_add (z : ℂ) (n : ℕ) :
    ∏ j ∈ Finset.range (n + 1), (z + j) = z * ∏ j ∈ Finset.range n, (z + j + 1) := by
  rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by push_cast; ring

private lemma centralBinom_succ_cast (n : ℕ) :
    ((n : ℂ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℂ) =
      2 * (2 * (n : ℂ) + 1) * ((2 * n).choose n : ℂ) := by
  have h0 := gammaChoose_nat_add_half n
  have h1 := gammaChoose_nat_sub_half (n + 1)
  have hsucc : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := Nat.cast_succ n
  rw [hsucc] at h1
  have h12 : Complex.Gamma (1 / 2 : ℂ) ≠ 0 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h32 : Complex.Gamma (3 / 2 : ℂ) = (1 / 2 : ℂ) * Complex.Gamma (1 / 2 : ℂ) := by
    have h := Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num)
    rwa [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num] at h
  have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2n : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hrel : ((n : ℂ) + 1) * Complex.gammaChoose ((n : ℂ) + 1 - 1 / 2) ((n : ℂ) + 1) =
      (1 / 2 : ℂ) * Complex.gammaChoose ((n : ℂ) + 1 / 2) n := by
    rw [Complex.gammaChoose_def, Complex.gammaChoose_def,
      show (n : ℂ) + 1 - 1 / 2 + 1 = (n : ℂ) + 3 / 2 by ring,
      show (n : ℂ) + 1 - 1 / 2 - ((n : ℂ) + 1) + 1 = 1 / 2 by ring,
      show (n : ℂ) + 1 / 2 + 1 = (n : ℂ) + 3 / 2 by ring,
      show (n : ℂ) + 1 / 2 - (n : ℂ) + 1 = 3 / 2 by ring,
      show (n : ℂ) + 1 + 1 = ((n + 1 : ℕ) : ℂ) + 1 by rw [hsucc],
      Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
      Nat.factorial_succ, Nat.cast_mul, hsucc, h32]
    field_simp [h12, hfac, hn1]
  rw [h0, h1, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add] at hrel
  norm_num at hrel
  rw [show 2 * n + 2 = 2 * (n + 1) by omega] at hrel
  field_simp [h2n] at hrel ⊢
  linear_combination hrel / 2

private lemma prod_range_half_sub (n : ℕ) :
    (-1 : ℂ) ^ n * ∏ j ∈ Finset.range (n + 1), ((1 / 2 : ℂ) - j) =
      (n ! : ℂ) * ((2 * n).choose n : ℂ) / (2 * (2 : ℂ) ^ (2 * n)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpow : (2 : ℂ) ^ (2 * (n + 1)) = 4 * (2 : ℂ) ^ (2 * n) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; norm_num; ring
    have h2n : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [Finset.prod_range_succ, pow_succ]
    calc
      (-1 : ℂ) ^ n * (-1 : ℂ) *
          ((∏ j ∈ Finset.range (n + 1), ((1 / 2 : ℂ) - j)) *
            ((1 / 2 : ℂ) - ((n + 1 : ℕ) : ℂ)))
        = ((-1 : ℂ) ^ n * ∏ j ∈ Finset.range (n + 1), ((1 / 2 : ℂ) - j)) *
            ((2 * (n : ℂ) + 1) / 2) := by push_cast; ring
      _ = ((n ! : ℂ) * ((2 * n).choose n : ℂ) / (2 * (2 : ℂ) ^ (2 * n))) *
            ((2 * (n : ℂ) + 1) / 2) := by rw [ih]
      _ = (n ! : ℂ) * (2 * (2 * (n : ℂ) + 1) * ((2 * n).choose n : ℂ)) /
            (2 * (4 * (2 : ℂ) ^ (2 * n))) := by field_simp [h2n]; ring
      _ = ((n + 1)! : ℂ) * ((2 * (n + 1)).choose (n + 1) : ℂ) /
            (2 * (2 : ℂ) ^ (2 * (n + 1))) := by
          rw [← centralBinom_succ_cast n, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, hpow]
          ring

private lemma prod_range_neg_half_sub (n : ℕ) :
    (-1 : ℂ) ^ n * ∏ j ∈ Finset.range (n + 1), ((-1 / 2 : ℂ) - j) =
      -(2 * (n : ℂ) + 1) * (n ! : ℂ) * ((2 * n).choose n : ℂ) / (2 * (2 : ℂ) ^ (2 * n)) := by
  have hshift :
      ∏ j ∈ Finset.range (n + 2), ((1 / 2 : ℂ) - j) =
        (1 / 2 : ℂ) * ∏ j ∈ Finset.range (n + 1), ((-1 / 2 : ℂ) - j) := by
    rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
  have hhalf := prod_range_half_sub (n + 1)
  rw [hshift, pow_succ] at hhalf
  have hpow : (2 : ℂ) ^ (2 * (n + 1)) = 4 * (2 : ℂ) ^ (2 * n) := by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; norm_num; ring
  have h2n : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  calc
    (-1 : ℂ) ^ n * ∏ j ∈ Finset.range (n + 1), ((-1 / 2 : ℂ) - j)
      = -2 * (((-1 : ℂ) ^ n * (-1 : ℂ)) *
          ((1 / 2 : ℂ) * ∏ j ∈ Finset.range (n + 1), ((-1 / 2 : ℂ) - j))) := by ring
    _ = -2 * (((n + 1)! : ℂ) * ((2 * (n + 1)).choose (n + 1) : ℂ) /
          (2 * (2 : ℂ) ^ (2 * (n + 1)))) := by rw [hhalf]
    _ = -2 * ((n ! : ℂ) * (((n : ℂ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℂ)) /
          (2 * (4 * (2 : ℂ) ^ (2 * n)))) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, hpow]; ring
    _ = -(2 * (n : ℂ) + 1) * (n ! : ℂ) * ((2 * n).choose n : ℂ) /
          (2 * (2 : ℂ) ^ (2 * n)) := by
        rw [centralBinom_succ_cast n]; field_simp [h2n]; ring

private lemma cat_series1_term_eq {z : ℂ} (hre : -(1 / 2 : ℝ) < z.re) (hz : z ≠ 0) (n : ℕ) :
    (catalan n : ℂ) / ((2 : ℂ) ^ (2 * n) * Complex.gammaChoose ((n : ℂ) + z) n) =
      2 * z * Complex.norlundDigammaTerm z (1 / 2) n := by
  have hz1 : ∀ k : ℕ, z + 1 + k ≠ 0 := add_one_add_natCast_ne_zero_of_re_gt_neg_half hre
  have hinv := Complex.inv_gammaChoose_add_nat_right hz1 n
  have hprod_ne : ∏ j ∈ Finset.range n, (z + j + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by rw [add_right_comm]; exact hz1 j
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2n : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [add_comm (n : ℂ) z, div_eq_mul_inv, mul_inv, hinv, catalan_cast_eq,
    Complex.norlundDigammaTerm_def, prod_range_succ_add, prod_range_half_sub n]
  field_simp [hz, hprod_ne, hn1, h2n]

private lemma cat_series3_term_eq {z : ℂ} (hre : (1 / 2 : ℝ) < z.re) (n : ℕ) :
    (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
        ((catalan n : ℂ) / Complex.gammaChoose ((n : ℂ) + z) n) =
      -2 * z * Complex.norlundDigammaTerm z (-1 / 2) n := by
  have hre' : -(1 / 2 : ℝ) < z.re := by linarith
  have hz : z ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hre; norm_num at hre
  have hz1 : ∀ k : ℕ, z + 1 + k ≠ 0 := add_one_add_natCast_ne_zero_of_re_gt_neg_half hre'
  have hinv := Complex.inv_gammaChoose_add_nat_right hz1 n
  have hprod_ne : ∏ j ∈ Finset.range n, (z + j + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by rw [add_right_comm]; exact hz1 j
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2n : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [add_comm (n : ℂ) z, div_eq_mul_inv (catalan n : ℂ), hinv, catalan_cast_eq,
    Complex.norlundDigammaTerm_def, prod_range_succ_add, prod_range_neg_half_sub n]
  field_simp [hz, hprod_ne, hn1, h2n]

private lemma gammaChoose_add_one_nat (n : ℕ) :
    Complex.gammaChoose ((n : ℂ) + 1) n = (n : ℂ) + 1 := by
  rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.gammaChoose_natCast,
    ← Nat.choose_symm (Nat.le_succ n), show n.succ - n = 1 by omega, Nat.choose_one_right]

private lemma gammaChoose_add_two_nat (n : ℕ) :
    Complex.gammaChoose ((n : ℂ) + 2) n = ((n : ℂ) + 1) * ((n : ℂ) + 2) / 2 := by
  have hdesc := (Nat.descFactorial_eq_factorial_mul_choose (n + 2) 2).symm
  rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two,
    show n + 2 - 1 = n + 1 by omega] at hdesc
  have hc : 2 * (((n + 2).choose 2 : ℕ) : ℂ) = ((n : ℂ) + 1) * ((n : ℂ) + 2) := by
    exact_mod_cast hdesc
  rw [show (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) by push_cast; ring, Complex.gammaChoose_natCast,
    ← Nat.choose_symm (by omega : n ≤ n + 2), show n + 2 - n = 2 by omega]
  push_cast
  linear_combination hc / 2

private lemma complex_harmonic_one : Complex.analyticHarmonic 1 = 1 := by
  rw [show (1 : ℂ) = ((1 : ℕ) : ℂ) by norm_num, Complex.analyticHarmonic_natCast 1]
  norm_num [harmonic]

/-! ### Theorem `Cat_series1` (`main.tex:271–300`) -/

/-- **Theorem `Cat_series1`, general identity** (`main.tex:279–282`, `\eqref{eq.n0r1wj4}`):
for `z : ℂ` with `-(1 / 2 : ℝ) < z.re` and `z ≠ 0`,
`∑_{n=0}^∞ C_n / (2^(2n) * gammaChoose (n + z) n) = -2 * z * (H_{z - 1} - H_{z - 1/2})`. -/
theorem cat_series1_general {z : ℂ} (hre : -(1 / 2 : ℝ) < z.re) (hz : z ≠ 0) :
    HasSum (fun n : ℕ ↦ (catalan n : ℂ) / ((2 : ℂ) ^ (2 * n) * Complex.gammaChoose (n + z) n))
      (-2 * z * (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 1 / 2))) := by
  have hz_reg : ∀ k : ℕ, z + k ≠ 0 := add_natCast_ne_zero_of_re_gt_neg_half hre hz
  have hre_half : 0 < (z + 1 / 2).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]; norm_num; linarith
  have hs := (Complex.hasSum_norlundDigamma hz_reg hre_half).mul_left (2 * z)
  have hrhs :
      2 * z * (Complex.digamma (z + 1 / 2) - Complex.digamma z) =
        -2 * z * (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 1 / 2)) := by
    rw [Complex.analyticHarmonic_def (z - 1), Complex.analyticHarmonic_def (z - 1 / 2),
      show z - 1 + 1 = z by ring, show z - 1 / 2 + 1 = z + 1 / 2 by ring]
    ring
  rw [hrhs] at hs
  exact hs.congr_fun fun n ↦ cat_series1_term_eq hre hz n

/-- `tsum` form of `cat_series1_general` (`main.tex:281`, `\eqref{eq.n0r1wj4}`). -/
theorem cat_series1_general_tsum {z : ℂ} (hre : -(1 / 2 : ℝ) < z.re) (hz : z ≠ 0) :
    (∑' n : ℕ, (catalan n : ℂ) / ((2 : ℂ) ^ (2 * n) * Complex.gammaChoose (n + z) n)) =
      -2 * z * (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 1 / 2)) :=
  (cat_series1_general hre hz).tsum_eq

/-- **Theorem `Cat_series1`, `z = 1` specialization** (`main.tex:274`):
`∑_{n=0}^∞ C_n / (2^(2n) * (n + 1)) = 4 * (1 - Real.log 2)`. -/
theorem cat_series1_one :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) / ((2 : ℝ) ^ (2 * n) * ((n : ℝ) + 1)))
      (4 * (1 - Real.log 2)) := by
  have hc := Complex.hasSum_re
    (cat_series1_general (z := (1 : ℂ)) (by norm_num) one_ne_zero)
  have hrhs_c :
      -2 * (1 : ℂ) * (Complex.analyticHarmonic (1 - 1) - Complex.analyticHarmonic (1 - 1 / 2)) =
        ((4 * (1 - Real.log 2) : ℝ) : ℂ) := by
    have hh := harmonic_nat_sub_half 1
    rw [Nat.cast_one, Harmonic.oddHarmonic_one_left, Complex.ofReal_one] at hh
    rw [sub_self, Complex.analyticHarmonic_zero, hh]; push_cast; ring
  rw [hrhs_c, Complex.ofReal_re] at hc
  refine hc.congr_fun fun n ↦ ?_
  rw [gammaChoose_add_one_nat n]
  have hcast :
      (catalan n : ℂ) / ((2 : ℂ) ^ (2 * n) * ((n : ℂ) + 1)) =
        (((catalan n : ℝ) / ((2 : ℝ) ^ (2 * n) * ((n : ℝ) + 1)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-- `tsum` form of `cat_series1_one` (`main.tex:274`). -/
theorem cat_series1_one_tsum :
    (∑' n : ℕ, (catalan n : ℝ) / ((2 : ℝ) ^ (2 * n) * ((n : ℝ) + 1))) = 4 * (1 - Real.log 2) :=
  cat_series1_one.tsum_eq

/-- **Theorem `Cat_series1`, `z = 2` specialization** (`main.tex:277`):
`∑_{n=0}^∞ C_n / (2^(2n) * (n + 1) * (n + 2)) = 10 / 3 - 4 * Real.log 2`. -/
theorem cat_series1_two :
    HasSum
      (fun n : ℕ ↦
        (catalan n : ℝ) / ((2 : ℝ) ^ (2 * n) * (((n : ℝ) + 1) * ((n : ℝ) + 2))))
      (10 / 3 - 4 * Real.log 2) := by
  have hc := Complex.hasSum_re
    ((cat_series1_general (z := (2 : ℂ)) (by norm_num) (by norm_num)).mul_left (1 / 2 : ℂ))
  have hrhs_c :
      (1 / 2 : ℂ) *
          (-2 * (2 : ℂ) *
            (Complex.analyticHarmonic (2 - 1) - Complex.analyticHarmonic (2 - 1 / 2))) =
        ((10 / 3 - 4 * Real.log 2 : ℝ) : ℂ) := by
    have hh := harmonic_nat_sub_half 2
    have hodd : Harmonic.oddHarmonic 2 1 = 4 / 3 := by
      change Harmonic.oddHarmonic (1 + 1) 1 = 4 / 3
      rw [Harmonic.oddHarmonic_succ, Harmonic.oddHarmonic_one_left]; norm_num
    rw [Nat.cast_ofNat, hodd] at hh
    rw [show (2 : ℂ) - 1 = 1 by norm_num, complex_harmonic_one, hh]; push_cast; ring
  rw [hrhs_c, Complex.ofReal_re] at hc
  refine hc.congr_fun fun n ↦ ?_
  rw [gammaChoose_add_two_nat n]
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  have h2n : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hcast :
      (1 / 2 : ℂ) *
          ((catalan n : ℂ) / ((2 : ℂ) ^ (2 * n) * (((n : ℂ) + 1) * ((n : ℂ) + 2) / 2))) =
        (((catalan n : ℝ) /
            ((2 : ℝ) ^ (2 * n) * (((n : ℝ) + 1) * ((n : ℝ) + 2))) : ℝ) : ℂ) := by
    push_cast; field_simp [hn1, hn2, h2n]
  rw [hcast, Complex.ofReal_re]

/-- `tsum` form of `cat_series1_two` (`main.tex:277`). -/
theorem cat_series1_two_tsum :
    (∑' n : ℕ, (catalan n : ℝ) / ((2 : ℝ) ^ (2 * n) * (((n : ℝ) + 1) * ((n : ℝ) + 2)))) =
      10 / 3 - 4 * Real.log 2 :=
  cat_series1_two.tsum_eq

/-! ### Theorem `Cat_series2` (`main.tex:302–324`) -/

/-- **Theorem `Cat_series2`, differentiated intermediate identity** (`main.tex:319–320`):
for `z : ℂ` with `-(1 / 2 : ℝ) < z.re` and `z ≠ 0`,
`∑_{n=0}^∞ C_n / 2^(2n) * (H_{n + z} - H_z) / gammaChoose (n + z) n =
  2 * H_{z - 1} - 2 * H_{z - 1/2} + 2 * z * (-H_{z - 1}^(2) + H_{z - 1/2}^(2))`. -/
theorem cat_series2_diff {z : ℂ} (hre : -(1 / 2 : ℝ) < z.re) (hz : z ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        (catalan n : ℂ) / (2 : ℂ) ^ (2 * n) *
          ((Complex.analyticHarmonic (n + z) - Complex.analyticHarmonic z) /
            Complex.gammaChoose (n + z) n))
      (2 * Complex.analyticHarmonic (z - 1) - 2 * Complex.analyticHarmonic (z - 1 / 2) +
        2 * z * (-Complex.genHarmonic 2 (z - 1) + Complex.genHarmonic 2 (z - 1 / 2))) := by
  have hz_reg : ∀ k : ℕ, z + k ≠ 0 := add_natCast_ne_zero_of_re_gt_neg_half hre hz
  have hre_half : 0 < (z + 1 / 2).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]; norm_num; linarith
  have h1 := (Complex.hasSum_norlundDigamma hz_reg hre_half).mul_left 2
  have h2 := (Complex.hasSum_deriv_norlundDigamma_left hz_reg hre_half).mul_left (-2 * z)
  have hsub := h2.sub h1
  have hz_pred : ∀ m : ℕ, (z - 1) + 1 ≠ -(m : ℂ) := fun m hm ↦ hz_reg m (by linear_combination hm)
  have hharm_shift : Complex.analyticHarmonic (z - 1) = Complex.analyticHarmonic z - z⁻¹ := by
    have h := Complex.analyticHarmonic_add_one hz_pred
    rw [show z - 1 + 1 = z by ring] at h
    linear_combination -h
  have hrhs :
      (-2 * z) * (Complex.polygamma 1 (z + 1 / 2) - Complex.polygamma 1 z) -
          2 * (Complex.digamma (z + 1 / 2) - Complex.digamma z) =
        2 * Complex.analyticHarmonic (z - 1) - 2 * Complex.analyticHarmonic (z - 1 / 2) +
          2 * z * (-Complex.genHarmonic 2 (z - 1) + Complex.genHarmonic 2 (z - 1 / 2)) := by
    have hg1 := Complex.genHarmonic_def 0 (z - 1)
    have hg2 := Complex.genHarmonic_def 0 (z - 1 / 2)
    rw [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, show (2 : ℕ) = (2 : ℂ) by rfl]
      at hg1 hg2
    rw [show z - 1 + 1 = z by ring] at hg1
    rw [show z - 1 / 2 + 1 = z + 1 / 2 by ring] at hg2
    rw [Complex.analyticHarmonic_def (z - 1), Complex.analyticHarmonic_def (z - 1 / 2),
      show z - 1 + 1 = z by ring, show z - 1 / 2 + 1 = z + 1 / 2 by ring]
    linear_combination (-2 * z) * (hg2 - hg1)
  rw [hrhs] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  have hterm := cat_series1_term_eq hre hz n
  rw [add_comm z (n : ℂ), hharm_shift]
  have halg :
      (-2 * z) *
            (-Complex.norlundDigammaTerm z (1 / 2) n *
              (Complex.analyticHarmonic ((n : ℂ) + z) - (Complex.analyticHarmonic z - z⁻¹))) -
          2 * Complex.norlundDigammaTerm z (1 / 2) n =
        (2 * z * Complex.norlundDigammaTerm z (1 / 2) n) *
          (Complex.analyticHarmonic ((n : ℂ) + z) - Complex.analyticHarmonic z) := by
    field_simp [hz]; ring
  rw [halg, ← hterm]; ring

/-- `tsum` form of `cat_series2_diff` (`main.tex:319–320`). -/
theorem cat_series2_diff_tsum {z : ℂ} (hre : -(1 / 2 : ℝ) < z.re) (hz : z ≠ 0) :
    (∑' n : ℕ,
        (catalan n : ℂ) / (2 : ℂ) ^ (2 * n) *
          ((Complex.analyticHarmonic (n + z) - Complex.analyticHarmonic z) /
            Complex.gammaChoose (n + z) n)) =
      2 * Complex.analyticHarmonic (z - 1) - 2 * Complex.analyticHarmonic (z - 1 / 2) +
        2 * z * (-Complex.genHarmonic 2 (z - 1) + Complex.genHarmonic 2 (z - 1 / 2)) :=
  (cat_series2_diff hre hz).tsum_eq

/-- **Theorem `Cat_series2`, general identity** (`main.tex:310–314`, `\eqref{eq.ue5hg8p}`):
for `z : ℂ` with `-(1 / 2 : ℝ) < z.re` and `z ≠ 0`,
`∑_{n=0}^∞ C_n / 2^(2n) * H_{n + z} / gammaChoose (n + z) n =
  2 * (H_{z - 1} - H_{z - 1/2}) * (1 - z * H_z) + 2 * z * (-H_{z - 1}^(2) + H_{z - 1/2}^(2))`. -/
theorem cat_series2_general {z : ℂ} (hre : -(1 / 2 : ℝ) < z.re) (hz : z ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        (catalan n : ℂ) / (2 : ℂ) ^ (2 * n) *
          (Complex.analyticHarmonic (n + z) / Complex.gammaChoose (n + z) n))
      (2 * (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 1 / 2)) *
          (1 - z * Complex.analyticHarmonic z) +
        2 * z * (-Complex.genHarmonic 2 (z - 1) + Complex.genHarmonic 2 (z - 1 / 2))) := by
  have hcomb := (cat_series2_diff hre hz).add ((cat_series1_general hre hz).mul_left
    (Complex.analyticHarmonic z))
  have hrhs :
      2 * Complex.analyticHarmonic (z - 1) - 2 * Complex.analyticHarmonic (z - 1 / 2) +
          2 * z * (-Complex.genHarmonic 2 (z - 1) + Complex.genHarmonic 2 (z - 1 / 2)) +
          Complex.analyticHarmonic z *
            (-2 * z * (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 1 / 2))) =
        2 * (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 1 / 2)) *
            (1 - z * Complex.analyticHarmonic z) +
          2 * z * (-Complex.genHarmonic 2 (z - 1) + Complex.genHarmonic 2 (z - 1 / 2)) := by
    ring
  rw [hrhs] at hcomb
  exact hcomb.congr_fun fun n ↦ by ring

/-- `tsum` form of `cat_series2_general` (`main.tex:312–313`, `\eqref{eq.ue5hg8p}`). -/
theorem cat_series2_general_tsum {z : ℂ} (hre : -(1 / 2 : ℝ) < z.re) (hz : z ≠ 0) :
    (∑' n : ℕ,
        (catalan n : ℂ) / (2 : ℂ) ^ (2 * n) *
          (Complex.analyticHarmonic (n + z) / Complex.gammaChoose (n + z) n)) =
      2 * (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 1 / 2)) *
          (1 - z * Complex.analyticHarmonic z) +
        2 * z * (-Complex.genHarmonic 2 (z - 1) + Complex.genHarmonic 2 (z - 1 / 2)) :=
  (cat_series2_general hre hz).tsum_eq

/-- **Theorem `Cat_series2`, `z = 1/2` odd harmonic series** (`main.tex:305`, `\eqref{eq.nruaw64}`):
`∑_{n=0}^∞ O_{n + 1} / ((n + 1) * (2n + 1)) = π² / 6`. -/
theorem cat_series2_oddHarmonic :
    HasSum (fun n : ℕ ↦ Harmonic.oddHarmonic (n + 1) 1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1)))
      (Real.pi ^ 2 / 6) := by
  have hc := Complex.hasSum_re
    (cat_series2_general (z := (1 / 2 : ℂ)) (by norm_num) (by norm_num))
  have hrhs_c :
      2 * (Complex.analyticHarmonic ((1 / 2 : ℂ) - 1) -
            Complex.analyticHarmonic ((1 / 2 : ℂ) - 1 / 2)) *
            (1 - (1 / 2 : ℂ) * Complex.analyticHarmonic (1 / 2)) +
          2 * (1 / 2 : ℂ) *
            (-Complex.genHarmonic 2 ((1 / 2 : ℂ) - 1) +
              Complex.genHarmonic 2 ((1 / 2 : ℂ) - 1 / 2)) =
        ((Real.pi ^ 2 / 3 - 4 * (Real.log 2) ^ 2 : ℝ) : ℂ) := by
    have hh1 := harmonic_nat_sub_half 1
    rw [Nat.cast_one, Harmonic.oddHarmonic_one_left, Complex.ofReal_one] at hh1
    rw [show (1 / 2 : ℂ) - 1 = -1 / 2 by norm_num, show (1 / 2 : ℂ) - 1 / 2 = 0 by norm_num,
      show (1 / 2 : ℂ) = (1 : ℂ) - 1 / 2 by norm_num, harmonic_neg_half,
      Complex.analyticHarmonic_zero, hh1, genHarmonic_two_neg_half,
      Complex.genHarmonic_zero_right, riemannZeta_two]
    push_cast; ring
  rw [hrhs_c, Complex.ofReal_re] at hc
  have hc_real :
      HasSum
        (fun n : ℕ ↦
          2 * (Harmonic.oddHarmonic (n + 1) 1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1))) -
            2 * Real.log 2 * (1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1))))
        (Real.pi ^ 2 / 3 - 4 * (Real.log 2) ^ 2) := by
    refine hc.congr_fun fun n ↦ ?_
    have hch := gammaChoose_nat_add_half n
    have hh := harmonic_nat_sub_half (n + 1)
    have hcat := catalan_cast_eq (K := ℂ) n
    have hcb_ne : ((2 * n).choose n : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_eq_two_mul_choose n ▸ Nat.centralBinom_pos n).ne'
    have h2n : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2n1 : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_pos (2 * n)).ne'
    rw [hch, hcat, show (n : ℂ) + 1 / 2 = ((n + 1 : ℕ) : ℂ) - 1 / 2 by push_cast; ring, hh]
    have hsimp :
        ((2 * n).choose n : ℂ) / ((n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
            ((2 * (Harmonic.oddHarmonic (n + 1) 1 : ℂ) - 2 * (Real.log 2 : ℂ)) /
              ((2 * (n : ℂ) + 1) * ((2 * n).choose n : ℂ) / (2 : ℂ) ^ (2 * n))) =
          (((2 * (Harmonic.oddHarmonic (n + 1) 1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1))) -
              2 * Real.log 2 * (1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1)))) : ℝ) : ℂ) := by
      push_cast; field_simp [hcb_ne, h2n, hn1, h2n1]
    rw [hsimp, Complex.ofReal_re]
  have hlog := Harmonic.hasSum_one_div_nat_add_one_mul_two_mul_add_one.mul_left (2 * Real.log 2)
  have hcomb := (hc_real.add hlog).mul_left (1 / 2 : ℝ)
  rw [show 1 / 2 * (Real.pi ^ 2 / 3 - 4 * (Real.log 2) ^ 2 +
      2 * Real.log 2 * (2 * Real.log 2)) = Real.pi ^ 2 / 6 by ring] at hcomb
  exact hcomb.congr_fun fun n ↦ by ring

/-- `tsum` form of `cat_series2_oddHarmonic` (`main.tex:305`, `\eqref{eq.nruaw64}`). -/
theorem cat_series2_oddHarmonic_tsum :
    (∑' n : ℕ, Harmonic.oddHarmonic (n + 1) 1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1))) =
      Real.pi ^ 2 / 6 :=
  cat_series2_oddHarmonic.tsum_eq

/-- **Theorem `Cat_series2`, `z = 1` harmonic-Catalan series** (`main.tex:308`,
`\eqref{eq.osdi1i1}`): `∑_{n=0}^∞ C_n / 2^(2n) * H_{n + 1} / (n + 1) = 8 - 2 * π² / 3`. -/
theorem cat_series2_harmonic :
    HasSum
      (fun n : ℕ ↦
        (catalan n : ℝ) / (2 : ℝ) ^ (2 * n) *
          ((_root_.harmonic (n + 1) : ℝ) / ((n : ℝ) + 1)))
      (8 - 2 * Real.pi ^ 2 / 3) := by
  have hc := Complex.hasSum_re
    (cat_series2_general (z := (1 : ℂ)) (by norm_num) one_ne_zero)
  have hrhs_c :
      2 * (Complex.analyticHarmonic ((1 : ℂ) - 1) - Complex.analyticHarmonic ((1 : ℂ) - 1 / 2)) *
            (1 - (1 : ℂ) * Complex.analyticHarmonic 1) +
          2 * (1 : ℂ) *
            (-Complex.genHarmonic 2 ((1 : ℂ) - 1) +
              Complex.genHarmonic 2 ((1 : ℂ) - 1 / 2)) =
        ((8 - 2 * Real.pi ^ 2 / 3 : ℝ) : ℂ) := by
    have hg := genHarmonic_two_nat_sub_half 1
    rw [Nat.cast_one, Harmonic.oddHarmonic_one_left, Complex.ofReal_one, riemannZeta_two] at hg
    rw [sub_self, complex_harmonic_one, Complex.genHarmonic_zero_right, hg]; push_cast; ring
  rw [hrhs_c, Complex.ofReal_re] at hc
  refine hc.congr_fun fun n ↦ ?_
  rw [gammaChoose_add_one_nat n,
    show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
    Complex.analyticHarmonic_natCast (n + 1)]
  have hcast :
      (catalan n : ℂ) / (2 : ℂ) ^ (2 * n) *
          ((_root_.harmonic (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) =
        (((catalan n : ℝ) / (2 : ℝ) ^ (2 * n) *
            ((_root_.harmonic (n + 1) : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-- `tsum` form of `cat_series2_harmonic` (`main.tex:308`, `\eqref{eq.osdi1i1}`). -/
theorem cat_series2_harmonic_tsum :
    (∑' n : ℕ,
        (catalan n : ℝ) / (2 : ℝ) ^ (2 * n) *
          ((_root_.harmonic (n + 1) : ℝ) / ((n : ℝ) + 1))) =
      8 - 2 * Real.pi ^ 2 / 3 :=
  cat_series2_harmonic.tsum_eq

/-! ### Theorem `Cat_series3` (`main.tex:326–341`) -/

/-- **Theorem `Cat_series3`, general identity** (`main.tex:334–337`, `\eqref{eq.cat_series3}`):
for `z : ℂ` with `(1 / 2 : ℝ) < z.re`,
`∑_{n=0}^∞ (2n + 1) / 2^(2n) * (C_n / gammaChoose (n + z) n) = 2 * z * (H_{z - 1} - H_{z - 3/2})`.
-/
theorem cat_series3_general {z : ℂ} (hre : (1 / 2 : ℝ) < z.re) :
    HasSum
      (fun n : ℕ ↦
        (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
          ((catalan n : ℂ) / Complex.gammaChoose (n + z) n))
      (2 * z * (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 3 / 2))) := by
  have hz_reg : ∀ k : ℕ, z + k ≠ 0 :=
    add_natCast_ne_zero_of_re_gt_neg_half (by linarith) (by
      intro h0; rw [h0, Complex.zero_re] at hre; norm_num at hre)
  have hre_half : 0 < (z + (-1 / 2 : ℂ)).re := by
    simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re]
    norm_num; linarith
  have hs := (Complex.hasSum_norlundDigamma hz_reg hre_half).mul_left (-2 * z)
  have hrhs :
      -2 * z * (Complex.digamma (z + (-1 / 2 : ℂ)) - Complex.digamma z) =
        2 * z * (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 3 / 2)) := by
    rw [Complex.analyticHarmonic_def (z - 1), Complex.analyticHarmonic_def (z - 3 / 2),
      show z - 1 + 1 = z by ring, show z - 3 / 2 + 1 = z + (-1 / 2 : ℂ) by ring]
    ring
  rw [hrhs] at hs
  exact hs.congr_fun fun n ↦ cat_series3_term_eq hre n

/-- `tsum` form of `cat_series3_general` (`main.tex:336`, `\eqref{eq.cat_series3}`). -/
theorem cat_series3_general_tsum {z : ℂ} (hre : (1 / 2 : ℝ) < z.re) :
    (∑' n : ℕ,
        (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
          ((catalan n : ℂ) / Complex.gammaChoose (n + z) n)) =
      2 * z * (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 3 / 2)) :=
  (cat_series3_general hre).tsum_eq

/-- **Theorem `Cat_series3`, `z = 1` specialization** (`main.tex:329`):
`∑_{n=0}^∞ (2n + 1) / (n + 1) * (C_n / 2^(2n)) = 4 * Real.log 2`. -/
theorem cat_series3_one :
    HasSum
      (fun n : ℕ ↦ (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * ((catalan n : ℝ) / (2 : ℝ) ^ (2 * n)))
      (4 * Real.log 2) := by
  have hc := Complex.hasSum_re (cat_series3_general (z := (1 : ℂ)) (by norm_num))
  have hrhs_c :
      2 * (1 : ℂ) *
          (Complex.analyticHarmonic ((1 : ℂ) - 1) - Complex.analyticHarmonic ((1 : ℂ) - 3 / 2)) =
        ((4 * Real.log 2 : ℝ) : ℂ) := by
    rw [sub_self, Complex.analyticHarmonic_zero, show (1 : ℂ) - 3 / 2 = -1 / 2 by norm_num,
      harmonic_neg_half]
    push_cast; ring
  rw [hrhs_c, Complex.ofReal_re] at hc
  refine hc.congr_fun fun n ↦ ?_
  rw [gammaChoose_add_one_nat n]
  have hcast :
      (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) * ((catalan n : ℂ) / ((n : ℂ) + 1)) =
        (((2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * ((catalan n : ℝ) / (2 : ℝ) ^ (2 * n)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- `tsum` form of `cat_series3_one` (`main.tex:329`). -/
theorem cat_series3_one_tsum :
    (∑' n : ℕ, (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * ((catalan n : ℝ) / (2 : ℝ) ^ (2 * n))) =
      4 * Real.log 2 :=
  cat_series3_one.tsum_eq

/-- **Theorem `Cat_series3`, `z = 2` specialization** (`main.tex:332`):
`∑_{n=0}^∞ (2n + 1) / ((n + 1) * (n + 2)) * (C_n / 2^(2n)) = 4 * Real.log 2 - 2`. -/
theorem cat_series3_two :
    HasSum
      (fun n : ℕ ↦
        (2 * (n : ℝ) + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) *
          ((catalan n : ℝ) / (2 : ℝ) ^ (2 * n)))
      (4 * Real.log 2 - 2) := by
  have hc := Complex.hasSum_re
    ((cat_series3_general (z := (2 : ℂ)) (by norm_num)).mul_left (1 / 2 : ℂ))
  have hrhs_c :
      (1 / 2 : ℂ) *
          (2 * (2 : ℂ) *
            (Complex.analyticHarmonic ((2 : ℂ) - 1) -
              Complex.analyticHarmonic ((2 : ℂ) - 3 / 2))) =
        ((4 * Real.log 2 - 2 : ℝ) : ℂ) := by
    have hh := harmonic_nat_sub_half 1
    rw [Nat.cast_one, Harmonic.oddHarmonic_one_left, Complex.ofReal_one] at hh
    rw [show (2 : ℂ) - 1 = 1 by norm_num, show (2 : ℂ) - 3 / 2 = (1 : ℂ) - 1 / 2 by norm_num,
      complex_harmonic_one, hh]
    push_cast; ring
  rw [hrhs_c, Complex.ofReal_re] at hc
  refine hc.congr_fun fun n ↦ ?_
  rw [gammaChoose_add_two_nat n]
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  have h2n : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hcast :
      (1 / 2 : ℂ) *
          ((2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
            ((catalan n : ℂ) / (((n : ℂ) + 1) * ((n : ℂ) + 2) / 2))) =
        (((2 * (n : ℝ) + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) *
            ((catalan n : ℝ) / (2 : ℝ) ^ (2 * n)) : ℝ) : ℂ) := by
    push_cast; field_simp [hn1, hn2, h2n]
  rw [hcast, Complex.ofReal_re]

/-- `tsum` form of `cat_series3_two` (`main.tex:332`). -/
theorem cat_series3_two_tsum :
    (∑' n : ℕ,
        (2 * (n : ℝ) + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) *
          ((catalan n : ℝ) / (2 : ℝ) ^ (2 * n))) =
      4 * Real.log 2 - 2 :=
  cat_series3_two.tsum_eq

/-! ### Corollary `Cat_series4` and Remark (`main.tex:343–358`) -/

/-- **Corollary `Cat_series4`** (`main.tex:343–347`, `\eqref{eq.cat_series4}`):
for `z : ℂ` with `(1 / 2 : ℝ) < z.re`,
`∑_{n=0}^∞ n / 2^(2n) * (C_n / gammaChoose (n + z) n) =
  2 * z * H_{z - 1} - z * (H_{z - 1/2} + H_{z - 3/2})`. -/
theorem cat_series4_general {z : ℂ} (hre : (1 / 2 : ℝ) < z.re) :
    HasSum
      (fun n : ℕ ↦
        (n : ℂ) / (2 : ℂ) ^ (2 * n) * ((catalan n : ℂ) / Complex.gammaChoose (n + z) n))
      (2 * z * Complex.analyticHarmonic (z - 1) -
        z * (Complex.analyticHarmonic (z - 1 / 2) + Complex.analyticHarmonic (z - 3 / 2))) := by
  have hz : z ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hre; norm_num at hre
  have hcomb := ((cat_series3_general hre).sub
    (cat_series1_general (by linarith) hz)).mul_left (1 / 2 : ℂ)
  have hrhs :
      1 / 2 *
          (2 * z * (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 3 / 2)) -
            -2 * z * (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 1 / 2))) =
        2 * z * Complex.analyticHarmonic (z - 1) -
          z * (Complex.analyticHarmonic (z - 1 / 2) + Complex.analyticHarmonic (z - 3 / 2)) := by
    ring
  rw [hrhs] at hcomb
  exact hcomb.congr_fun fun n ↦ by ring

/-- `tsum` form of `cat_series4_general` (`main.tex:346`, `\eqref{eq.cat_series4}`). -/
theorem cat_series4_general_tsum {z : ℂ} (hre : (1 / 2 : ℝ) < z.re) :
    (∑' n : ℕ,
        (n : ℂ) / (2 : ℂ) ^ (2 * n) * ((catalan n : ℂ) / Complex.gammaChoose (n + z) n)) =
      2 * z * Complex.analyticHarmonic (z - 1) -
        z * (Complex.analyticHarmonic (z - 1 / 2) + Complex.analyticHarmonic (z - 3 / 2)) :=
  (cat_series4_general hre).tsum_eq

/-- **Remark following `Cat_series4`** (`main.tex:353–358`):
`∑_{n=0}^∞ n / (n + 1) * (C_n / 2^(2n)) = 4 * Real.log 2 - 2`. -/
theorem cat_series4_remark :
    HasSum (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1) * ((catalan n : ℝ) / (2 : ℝ) ^ (2 * n)))
      (4 * Real.log 2 - 2) := by
  have hc := Complex.hasSum_re (cat_series4_general (z := (1 : ℂ)) (by norm_num))
  have hrhs_c :
      2 * (1 : ℂ) * Complex.analyticHarmonic ((1 : ℂ) - 1) -
          (1 : ℂ) *
            (Complex.analyticHarmonic ((1 : ℂ) - 1 / 2) +
              Complex.analyticHarmonic ((1 : ℂ) - 3 / 2)) =
        ((4 * Real.log 2 - 2 : ℝ) : ℂ) := by
    have hh := harmonic_nat_sub_half 1
    rw [Nat.cast_one, Harmonic.oddHarmonic_one_left, Complex.ofReal_one] at hh
    rw [sub_self, Complex.analyticHarmonic_zero, show (1 : ℂ) - 3 / 2 = -1 / 2 by norm_num, hh,
      harmonic_neg_half]
    push_cast; ring
  rw [hrhs_c, Complex.ofReal_re] at hc
  refine hc.congr_fun fun n ↦ ?_
  rw [gammaChoose_add_one_nat n]
  have hcast :
      (n : ℂ) / (2 : ℂ) ^ (2 * n) * ((catalan n : ℂ) / ((n : ℂ) + 1)) =
        (((n : ℝ) / ((n : ℝ) + 1) * ((catalan n : ℝ) / (2 : ℝ) ^ (2 * n)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- `tsum` form of `cat_series4_remark` (`main.tex:356`). -/
theorem cat_series4_remark_tsum :
    (∑' n : ℕ, (n : ℝ) / ((n : ℝ) + 1) * ((catalan n : ℝ) / (2 : ℝ) ^ (2 * n))) =
      4 * Real.log 2 - 2 :=
  cat_series4_remark.tsum_eq

/-- **Remark equality** (`main.tex:356`):
`∑_{n=0}^∞ n / (n + 1) * (C_n / 2^(2n)) = ∑_{n=0}^∞ (2n + 1) / ((n + 1)(n + 2)) * (C_n / 2^(2n))`.
-/
theorem cat_series4_remark_eq_cat_series3_two :
    (∑' n : ℕ, (n : ℝ) / ((n : ℝ) + 1) * ((catalan n : ℝ) / (2 : ℝ) ^ (2 * n))) =
      ∑' n : ℕ,
        (2 * (n : ℝ) + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) *
          ((catalan n : ℝ) / (2 : ℝ) ^ (2 * n)) :=
  cat_series4_remark_tsum.trans cat_series3_two_tsum.symm

end Papers.arxiv_2410_22343
