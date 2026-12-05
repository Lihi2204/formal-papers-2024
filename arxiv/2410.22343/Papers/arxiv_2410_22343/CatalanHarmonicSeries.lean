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
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Papers.arxiv_2410_22343.CatalanSeries
import Papers.arxiv_2410_22343.Defs
import TauCeti.Combinatorics.Enumerative.Catalan
import PaperLib.Analysis.SpecialFunctions.ComplexGammaBinomial

/-!
# Catalan-Harmonic and Odd-Harmonic Series from Nörlund's Identity (`arXiv:2410.22343v1`)

This module formalizes Theorems `Cat_series5` and `Cat_series6` and their specializations from
Section 2 (`main.tex:360–406`) of Kunle Adegoke and Robert Frontczak, *Series associated with a
forgotten identity of Nörlund* (`arXiv:2410.22343v1`).

## Main declarations

* `Papers.arxiv_2410_22343.cat_series5_general`, `cat_series5_general_tsum`,
  `cat_series5_one`, `cat_series5_one_tsum`, `cat_series5_two`, `cat_series5_two_tsum`,
  `cat_series5_oddHarmonic`, `cat_series5_oddHarmonic_tsum`:
  Theorem `Cat_series5` (`\eqref{eq.cat_series5}`), `z = 1, 2` specializations, and the
  `z = 3/2` odd harmonic series (`\eqref{eq.nr7v570}`).
* `Papers.arxiv_2410_22343.cat_series6_general`, `cat_series6_general_tsum`,
  `cat_series6_one`, `cat_series6_one_tsum`, `cat_series6_one_shift`,
  `cat_series6_one_shift_tsum`, `cat_series6_oddHarmonic`, `cat_series6_oddHarmonic_tsum`,
  `cat_series6_oddHarmonic_nat`, `cat_series6_oddHarmonic_nat_tsum`:
  Theorem `Cat_series6` (`\eqref{eq.cat_series6}`) and its `z = 1` and `z = 3/2`
  specializations in both `n ≥ 1` (`n + 1` shifted) and `n : ℕ` forms.

## Source correspondence

* `main.tex`:
  - Theorem `Cat_series5` (L360–381, Eq. `\eqref{eq.cat_series5}`, `\eqref{eq.nr7v570}`):
    `cat_series5_general`, `cat_series5_one`, `cat_series5_two`, `cat_series5_oddHarmonic`
    (and `*_tsum`).
  - Theorem `Cat_series6` (L383–401, Eq. `\eqref{eq.cat_series6}`): `cat_series6_general`,
    `cat_series6_one`, `cat_series6_one_shift`, `cat_series6_oddHarmonic`,
    `cat_series6_oddHarmonic_nat` (and `*_tsum`).
  - Half-integer binomial note (L403–406): uses `gammaChoose_nat_add_three_halves` from
    `Papers/arxiv_2410_22343/Defs.lean`.

## Formalization Notes

* Theorems `Cat_series5` (`main.tex:361–365`) and `Cat_series6` (`main.tex:384–389`) state
  `z - 3/2 ∉ ℤ⁻`, omitting the convergence condition `Re(z) > 1/2` (the series diverge e.g. at
  `z = -3/4` and `z = 0`). `cat_series5_general` and `cat_series6_general` require
  `(1 / 2 : ℝ) < z.re`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22343

open Filter Finset PaperLib
open scoped Nat Real Topology

/-! ### Private Algebraic and Special-Value Helpers -/

private lemma prod_range_succ_add (z : ℂ) (n : ℕ) :
    ∏ j ∈ Finset.range (n + 1), (z + j) = z * ∏ j ∈ Finset.range n, (z + j + 1) := by
  rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by push_cast; ring

private lemma centralBinom_succ_cast (n : ℕ) :
    ((n : ℂ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℂ) =
      2 * (2 * (n : ℂ) + 1) * ((2 * n).choose n : ℂ) := by
  have h1 := Nat.add_two_mul_catalan_succ n
  have h2 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h3 := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h2 h3
  have hnat : (n + 1) * (2 * (n + 1)).choose (n + 1) =
      2 * (2 * n + 1) * (2 * n).choose n := by
    calc
      (n + 1) * (2 * (n + 1)).choose (n + 1)
        = (n + 1) * ((n + 2) * catalan (n + 1)) := by rw [← h2]
      _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by rw [h1]
      _ = 2 * (2 * n + 1) * ((n + 1) * catalan n) := by ring
      _ = 2 * (2 * n + 1) * (2 * n).choose n := by rw [h3]
  exact_mod_cast hnat

private lemma prod_range_neg_half_sub (n : ℕ) :
    (-1 : ℂ) ^ n * ∏ j ∈ Finset.range (n + 1), ((-1 / 2 : ℂ) - j) =
      -(2 * (n : ℂ) + 1) * (n ! : ℂ) * ((2 * n).choose n : ℂ) / (2 * (2 : ℂ) ^ (2 * n)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpow : (2 : ℂ) ^ (2 * (n + 1)) = 4 * (2 : ℂ) ^ (2 * n) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; norm_num; ring
    have h2n : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [Finset.prod_range_succ, pow_succ]
    calc
      (-1 : ℂ) ^ n * (-1 : ℂ) *
          ((∏ j ∈ Finset.range (n + 1), ((-1 / 2 : ℂ) - j)) *
            ((-1 / 2 : ℂ) - ((n + 1 : ℕ) : ℂ)))
        = ((-1 : ℂ) ^ n * ∏ j ∈ Finset.range (n + 1), ((-1 / 2 : ℂ) - j)) *
            ((2 * (n : ℂ) + 3) / 2) := by push_cast; ring
      _ = (-(2 * (n : ℂ) + 1) * (n ! : ℂ) * ((2 * n).choose n : ℂ) /
            (2 * (2 : ℂ) ^ (2 * n))) * ((2 * (n : ℂ) + 3) / 2) := by rw [ih]
      _ = -(2 * (n : ℂ) + 3) * (n ! : ℂ) *
            (2 * (2 * (n : ℂ) + 1) * ((2 * n).choose n : ℂ)) /
            (2 * (4 * (2 : ℂ) ^ (2 * n))) := by field_simp [h2n]; ring
      _ = -(2 * ((n + 1 : ℕ) : ℂ) + 1) * ((n + 1)! : ℂ) *
            ((2 * (n + 1)).choose (n + 1) : ℂ) / (2 * (2 : ℂ) ^ (2 * (n + 1))) := by
          rw [← centralBinom_succ_cast n, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, hpow]
          ring

private lemma cat_series5_base_term_eq {z : ℂ} (hre : (1 / 2 : ℝ) < z.re) (n : ℕ) :
    (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
        ((catalan n : ℂ) / Complex.gammaChoose (n + z) n) =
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

private lemma complex_harmonic_two : Complex.analyticHarmonic 2 = 3 / 2 := by
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.analyticHarmonic_natCast 2]
  simp [harmonic_succ, harmonic_zero]
  norm_num

private lemma complex_genHarmonic_two_one : Complex.genHarmonic 2 1 = 1 := by
  rw [show (1 : ℂ) = ((1 : ℕ) : ℂ) by norm_num, Complex.genHarmonic_natCast 2 1]
  simp

private lemma complex_harmonic_half :
    Complex.analyticHarmonic (1 / 2) = 2 - 2 * (Real.log 2 : ℂ) := by
  rw [Complex.analyticHarmonic_half, ← Complex.ofReal_ofNat,
    Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]

private lemma complex_harmonic_three_halves :
    Complex.analyticHarmonic (3 / 2) = 8 / 3 - 2 * (Real.log 2 : ℂ) := by
  have hh := harmonic_nat_sub_half 2
  have hodd : Harmonic.oddHarmonic 2 1 = 4 / 3 := by
    change Harmonic.oddHarmonic (1 + 1) 1 = 4 / 3
    rw [Harmonic.oddHarmonic_succ, Harmonic.oddHarmonic_one_left]
    norm_num
  rw [Nat.cast_ofNat, hodd] at hh
  rw [show (3 / 2 : ℂ) = (2 : ℂ) - 1 / 2 by norm_num, hh]
  push_cast; ring

private lemma complex_genHarmonic_two_half :
    Complex.genHarmonic 2 (1 / 2) = -2 * riemannZeta 2 + 4 := by
  have hg := genHarmonic_two_nat_sub_half 1
  rw [Nat.cast_one, Harmonic.oddHarmonic_one_left, Complex.ofReal_one] at hg
  rw [show (1 / 2 : ℂ) = (1 : ℂ) - 1 / 2 by norm_num, hg]; ring

private lemma cat_three_halves_factor (n : ℕ) :
    (catalan n : ℂ) * Complex.analyticHarmonic ((n : ℂ) + 3 / 2) /
        Complex.gammaChoose ((n : ℂ) + 3 / 2) n / (2 : ℂ) ^ (2 * n) =
      6 * ((Harmonic.oddHarmonic (n + 2) 1 : ℂ) - (Real.log 2 : ℂ)) /
        (((n : ℂ) + 1) * (2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 3)) := by
  have hch := gammaChoose_nat_add_three_halves n
  have hh := harmonic_nat_sub_half (n + 2)
  have hcat := catalan_cast_eq (K := ℂ) n
  have hcb_ne : ((2 * n).choose n : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_eq_two_mul_choose n ▸ Nat.centralBinom_pos n).ne'
  have h2n : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2n1 : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_pos (2 * n)).ne'
  have h2n3 : 2 * (n : ℂ) + 3 ≠ 0 := by exact_mod_cast (Nat.succ_pos (2 * n + 2)).ne'
  rw [hch, hcat, show (n : ℂ) + 3 / 2 = ((n + 2 : ℕ) : ℂ) - 1 / 2 by push_cast; ring, hh]
  field_simp [hcb_ne, h2n, hn1, h2n1, h2n3]
  ring

/-! ### Theorem `Cat_series5` (`main.tex:360–381`) -/

/-- **Theorem `Cat_series5`, general identity** (`main.tex:361–365`, `\eqref{eq.cat_series5}`):
for `z : ℂ` with `(1 / 2 : ℝ) < z.re`,
`∑_{n=0}^∞ (2n + 1) / 2^(2n) * (C_n * H_{n + z} / gammaChoose (n + z) n) =
  2 * (z * H_z - 1) * (H_{z - 1} - H_{z - 3/2}) + 2 * z * (H_{z - 1}^(2) - H_{z - 3/2}^(2))`. -/
theorem cat_series5_general {z : ℂ} (hre : (1 / 2 : ℝ) < z.re) :
    HasSum
      (fun n : ℕ ↦
        (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
          ((catalan n : ℂ) * Complex.analyticHarmonic (n + z) / Complex.gammaChoose (n + z) n))
      (2 * (z * Complex.analyticHarmonic z - 1) *
          (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 3 / 2)) +
        2 * z * (Complex.genHarmonic 2 (z - 1) - Complex.genHarmonic 2 (z - 3 / 2))) := by
  have hre' : -(1 / 2 : ℝ) < z.re := by linarith
  have hz : z ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hre; norm_num at hre
  have hz_reg : ∀ k : ℕ, z + k ≠ 0 := add_natCast_ne_zero_of_re_gt_neg_half hre' hz
  have hre_half : 0 < (z + (-1 / 2 : ℂ)).re := by
    simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re]
    norm_num; linarith
  have hd := (Complex.hasSum_deriv_norlundDigamma_left hz_reg hre_half).mul_left (2 * z)
  have hs := (Complex.hasSum_norlundDigamma hz_reg hre_half).mul_left
    (2 - 2 * z * Complex.analyticHarmonic z)
  have hcomb := hd.add hs
  have hz_pred : ∀ m : ℕ, (z - 1) + 1 ≠ -(m : ℂ) := fun m hm ↦ hz_reg m (by linear_combination hm)
  have hharm_shift : Complex.analyticHarmonic (z - 1) = Complex.analyticHarmonic z - z⁻¹ := by
    have h := Complex.analyticHarmonic_add_one hz_pred
    rw [show z - 1 + 1 = z by ring] at h
    linear_combination -h
  have hrhs :
      2 * z * (Complex.polygamma 1 (z + (-1 / 2 : ℂ)) - Complex.polygamma 1 z) +
          (2 - 2 * z * Complex.analyticHarmonic z) *
            (Complex.digamma (z + (-1 / 2 : ℂ)) - Complex.digamma z) =
        2 * (z * Complex.analyticHarmonic z - 1) *
            (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 3 / 2)) +
          2 * z * (Complex.genHarmonic 2 (z - 1) - Complex.genHarmonic 2 (z - 3 / 2)) := by
    have hg1 := Complex.genHarmonic_def 0 (z - 1)
    have hg2 := Complex.genHarmonic_def 0 (z - 3 / 2)
    rw [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, show (2 : ℕ) = (2 : ℂ) by rfl]
      at hg1 hg2
    rw [show z - 1 + 1 = z by ring] at hg1
    rw [show z - 3 / 2 + 1 = z + (-1 / 2 : ℂ) by ring] at hg2
    rw [Complex.analyticHarmonic_def (z - 1), Complex.analyticHarmonic_def (z - 3 / 2),
      show z - 1 + 1 = z by ring, show z - 3 / 2 + 1 = z + (-1 / 2 : ℂ) by ring]
    linear_combination 2 * z * (hg2 - hg1)
  rw [hrhs] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  have hterm := cat_series5_base_term_eq hre n
  rw [add_comm z (n : ℂ), hharm_shift]
  have halg :
      2 * z *
            (-Complex.norlundDigammaTerm z (-1 / 2) n *
              (Complex.analyticHarmonic ((n : ℂ) + z) - (Complex.analyticHarmonic z - z⁻¹))) +
          (2 - 2 * z * Complex.analyticHarmonic z) * Complex.norlundDigammaTerm z (-1 / 2) n =
        (-2 * z * Complex.norlundDigammaTerm z (-1 / 2) n) *
          Complex.analyticHarmonic ((n : ℂ) + z) := by
    field_simp [hz]; ring
  rw [halg, ← hterm]
  ring

/-- `tsum` form of `cat_series5_general` (`main.tex:362–364`, `\eqref{eq.cat_series5}`). -/
theorem cat_series5_general_tsum {z : ℂ} (hre : (1 / 2 : ℝ) < z.re) :
    (∑' n : ℕ,
        (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
          ((catalan n : ℂ) * Complex.analyticHarmonic (n + z) / Complex.gammaChoose (n + z) n)) =
      2 * (z * Complex.analyticHarmonic z - 1) *
          (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 3 / 2)) +
        2 * z * (Complex.genHarmonic 2 (z - 1) - Complex.genHarmonic 2 (z - 3 / 2)) :=
  (cat_series5_general hre).tsum_eq

/-- **Theorem `Cat_series5`, `z = 1` specialization** (`main.tex:368`):
`∑_{n=0}^∞ (2n + 1) / (n + 1) * (C_n * H_{n + 1} / 2^(2n)) = 2 * π² / 3`. -/
theorem cat_series5_one :
    HasSum
      (fun n : ℕ ↦
        (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) *
          ((catalan n : ℝ) * (_root_.harmonic (n + 1) : ℝ) / (2 : ℝ) ^ (2 * n)))
      (2 * Real.pi ^ 2 / 3) := by
  have hc := Complex.hasSum_re (cat_series5_general (z := (1 : ℂ)) (by norm_num))
  have hrhs_c :
      2 * ((1 : ℂ) * Complex.analyticHarmonic 1 - 1) *
            (Complex.analyticHarmonic ((1 : ℂ) - 1) - Complex.analyticHarmonic ((1 : ℂ) - 3 / 2)) +
          2 * (1 : ℂ) *
            (Complex.genHarmonic 2 ((1 : ℂ) - 1) - Complex.genHarmonic 2 ((1 : ℂ) - 3 / 2)) =
        ((2 * Real.pi ^ 2 / 3 : ℝ) : ℂ) := by
    rw [sub_self, Complex.analyticHarmonic_zero, show (1 : ℂ) - 3 / 2 = -1 / 2 by norm_num,
      complex_harmonic_one, harmonic_neg_half, Complex.genHarmonic_zero_right,
      genHarmonic_two_neg_half, riemannZeta_two]
    push_cast; ring
  rw [hrhs_c, Complex.ofReal_re] at hc
  refine hc.congr_fun fun n ↦ ?_
  rw [gammaChoose_add_one_nat n,
    show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
    Complex.analyticHarmonic_natCast (n + 1)]
  have hcast :
      (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
          ((catalan n : ℂ) * (_root_.harmonic (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) =
        (((2 * (n : ℝ) + 1) / ((n : ℝ) + 1) *
            ((catalan n : ℝ) * (_root_.harmonic (n + 1) : ℝ) / (2 : ℝ) ^ (2 * n)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- `tsum` form of `cat_series5_one` (`main.tex:368`). -/
theorem cat_series5_one_tsum :
    (∑' n : ℕ,
        (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) *
          ((catalan n : ℝ) * (_root_.harmonic (n + 1) : ℝ) / (2 : ℝ) ^ (2 * n))) =
      2 * Real.pi ^ 2 / 3 :=
  cat_series5_one.tsum_eq

/-- **Theorem `Cat_series5`, `z = 2` specialization** (`main.tex:371`):
`∑_{n=0}^∞ (2n + 1) / ((n + 2)(n + 1)) * (C_n * H_{n + 2} / 2^(2n)) = 2 * π² / 3 + 4 * ln 2 - 8`. -/
theorem cat_series5_two :
    HasSum
      (fun n : ℕ ↦
        (2 * (n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) *
          ((catalan n : ℝ) * (_root_.harmonic (n + 2) : ℝ) / (2 : ℝ) ^ (2 * n)))
      (2 * Real.pi ^ 2 / 3 + 4 * Real.log 2 - 8) := by
  have hc := Complex.hasSum_re
    ((cat_series5_general (z := (2 : ℂ)) (by norm_num)).mul_left (1 / 2 : ℂ))
  have hrhs_c :
      (1 / 2 : ℂ) *
          (2 * ((2 : ℂ) * Complex.analyticHarmonic 2 - 1) *
              (Complex.analyticHarmonic ((2 : ℂ) - 1) -
                Complex.analyticHarmonic ((2 : ℂ) - 3 / 2)) +
            2 * (2 : ℂ) *
              (Complex.genHarmonic 2 ((2 : ℂ) - 1) - Complex.genHarmonic 2 ((2 : ℂ) - 3 / 2))) =
        ((2 * Real.pi ^ 2 / 3 + 4 * Real.log 2 - 8 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) - 1 = 1 by norm_num, show (2 : ℂ) - 3 / 2 = 1 / 2 by norm_num,
      complex_harmonic_two, complex_harmonic_one, complex_harmonic_half,
      complex_genHarmonic_two_one, complex_genHarmonic_two_half, riemannZeta_two]
    push_cast; ring
  rw [hrhs_c, Complex.ofReal_re] at hc
  refine hc.congr_fun fun n ↦ ?_
  rw [gammaChoose_add_two_nat n,
    show (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) by push_cast; ring,
    Complex.analyticHarmonic_natCast (n + 2)]
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  have h2n : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hcast :
      (1 / 2 : ℂ) *
          ((2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
            ((catalan n : ℂ) * (_root_.harmonic (n + 2) : ℂ) /
              (((n : ℂ) + 1) * ((n + 2 : ℕ) : ℂ) / 2))) =
        (((2 * (n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) *
            ((catalan n : ℝ) * (_root_.harmonic (n + 2) : ℝ) / (2 : ℝ) ^ (2 * n)) : ℝ) : ℂ) := by
    push_cast; field_simp [hn1, hn2, h2n]
  rw [hcast, Complex.ofReal_re]

/-- `tsum` form of `cat_series5_two` (`main.tex:371`). -/
theorem cat_series5_two_tsum :
    (∑' n : ℕ,
        (2 * (n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) *
          ((catalan n : ℝ) * (_root_.harmonic (n + 2) : ℝ) / (2 : ℝ) ^ (2 * n))) =
      2 * Real.pi ^ 2 / 3 + 4 * Real.log 2 - 8 :=
  cat_series5_two.tsum_eq

/-- **Theorem `Cat_series5`, `z = 3/2` odd harmonic series** (`main.tex:375`, `\eqref{eq.nr7v570}`):
`∑_{n=0}^∞ O_{n + 2} / ((n + 1) * (2n + 3)) = 4 - 2 * ln 2 - π² / 6`. -/
theorem cat_series5_oddHarmonic :
    HasSum
      (fun n : ℕ ↦
        Harmonic.oddHarmonic (n + 2) 1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 3)))
      (4 - 2 * Real.log 2 - Real.pi ^ 2 / 6) := by
  have hc := Complex.hasSum_re (cat_series5_general (z := (3 / 2 : ℂ)) (by norm_num))
  have hrhs_c :
      2 * ((3 / 2 : ℂ) * Complex.analyticHarmonic (3 / 2) - 1) *
            (Complex.analyticHarmonic ((3 / 2 : ℂ) - 1) -
              Complex.analyticHarmonic ((3 / 2 : ℂ) - 3 / 2)) +
          2 * (3 / 2 : ℂ) *
            (Complex.genHarmonic 2 ((3 / 2 : ℂ) - 1) -
              Complex.genHarmonic 2 ((3 / 2 : ℂ) - 3 / 2)) =
        ((24 - 24 * Real.log 2 + 12 * (Real.log 2) ^ 2 - Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [show (3 / 2 : ℂ) - 1 = 1 / 2 by norm_num, show (3 / 2 : ℂ) - 3 / 2 = 0 by norm_num,
      Complex.analyticHarmonic_zero, Complex.genHarmonic_zero_right, complex_harmonic_half,
      complex_genHarmonic_two_half, complex_harmonic_three_halves, riemannZeta_two]
    push_cast; ring
  rw [hrhs_c, Complex.ofReal_re] at hc
  have hc_real :
      HasSum
        (fun n : ℕ ↦
          6 * (Harmonic.oddHarmonic (n + 2) 1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 3))) -
            6 * Real.log 2 * (1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 3))))
        (24 - 24 * Real.log 2 + 12 * (Real.log 2) ^ 2 - Real.pi ^ 2) := by
    refine hc.congr_fun fun n ↦ ?_
    have h2n1 : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_pos (2 * n)).ne'
    have hsimp :
        (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
            ((catalan n : ℂ) * Complex.analyticHarmonic ((n : ℂ) + 3 / 2) /
              Complex.gammaChoose ((n : ℂ) + 3 / 2) n) =
          (((6 * (Harmonic.oddHarmonic (n + 2) 1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 3))) -
              6 * Real.log 2 * (1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 3)))) : ℝ) : ℂ) := by
      have hrew :
          (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
              ((catalan n : ℂ) * Complex.analyticHarmonic ((n : ℂ) + 3 / 2) /
                Complex.gammaChoose ((n : ℂ) + 3 / 2) n) =
            (2 * (n : ℂ) + 1) *
              ((catalan n : ℂ) * Complex.analyticHarmonic ((n : ℂ) + 3 / 2) /
                Complex.gammaChoose ((n : ℂ) + 3 / 2) n / (2 : ℂ) ^ (2 * n)) := by
        ring
      rw [hrew, cat_three_halves_factor]
      push_cast; field_simp [h2n1]
    rw [hsimp, Complex.ofReal_re]
  have hlog := (Harmonic.hasSum_one_div_nat_add_one_mul_two_mul_add 1).mul_left (6 * Real.log 2)
  have hlog' :
      HasSum (fun n : ℕ ↦ 6 * Real.log 2 * (1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 3))))
        (12 * Real.log 2 * (1 - Real.log 2)) := by
    rw [Nat.cast_one, Harmonic.oddHarmonic_one_left] at hlog
    convert hlog using 1
    · ext n; ring
    · ring
  have hcomb := (hc_real.add hlog').mul_left (1 / 6 : ℝ)
  rw [show 1 / 6 * (24 - 24 * Real.log 2 + 12 * (Real.log 2) ^ 2 - Real.pi ^ 2 +
      12 * Real.log 2 * (1 - Real.log 2)) = 4 - 2 * Real.log 2 - Real.pi ^ 2 / 6 by ring] at hcomb
  exact hcomb.congr_fun fun n ↦ by ring

/-- `tsum` form of `cat_series5_oddHarmonic` (`main.tex:375`, `\eqref{eq.nr7v570}`). -/
theorem cat_series5_oddHarmonic_tsum :
    (∑' n : ℕ, Harmonic.oddHarmonic (n + 2) 1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 3))) =
      4 - 2 * Real.log 2 - Real.pi ^ 2 / 6 :=
  cat_series5_oddHarmonic.tsum_eq

/-! ### Theorem `Cat_series6` (`main.tex:383–406`) -/

/-- **Theorem `Cat_series6`, general identity** (`main.tex:384–389`, `\eqref{eq.cat_series6}`):
for `z : ℂ` with `(1 / 2 : ℝ) < z.re`,
`∑_{n=0}^∞ n / 2^(2n) * (C_n * H_{n + z} / gammaChoose (n + z) n) =
  (z * H_z - 1) * (2 * H_{z - 1} - H_{z - 1/2} - H_{z - 3/2}) +
    z * (2 * H_{z - 1}^(2) - H_{z - 1/2}^(2) - H_{z - 3/2}^(2))`. -/
theorem cat_series6_general {z : ℂ} (hre : (1 / 2 : ℝ) < z.re) :
    HasSum
      (fun n : ℕ ↦
        (n : ℂ) / (2 : ℂ) ^ (2 * n) *
          ((catalan n : ℂ) * Complex.analyticHarmonic (n + z) / Complex.gammaChoose (n + z) n))
      ((z * Complex.analyticHarmonic z - 1) *
          (2 * Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 1 / 2) -
            Complex.analyticHarmonic (z - 3 / 2)) +
        z * (2 * Complex.genHarmonic 2 (z - 1) - Complex.genHarmonic 2 (z - 1 / 2) -
          Complex.genHarmonic 2 (z - 3 / 2))) := by
  have hre' : -(1 / 2 : ℝ) < z.re := by linarith
  have hz : z ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hre; norm_num at hre
  have hcomb := ((cat_series5_general hre).sub (cat_series2_general hre' hz)).mul_left (1 / 2 : ℂ)
  have hrhs :
      1 / 2 *
          (2 * (z * Complex.analyticHarmonic z - 1) *
              (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 3 / 2)) +
            2 * z * (Complex.genHarmonic 2 (z - 1) - Complex.genHarmonic 2 (z - 3 / 2)) -
            (2 * (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 1 / 2)) *
                (1 - z * Complex.analyticHarmonic z) +
              2 * z * (-Complex.genHarmonic 2 (z - 1) + Complex.genHarmonic 2 (z - 1 / 2)))) =
        (z * Complex.analyticHarmonic z - 1) *
            (2 * Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 1 / 2) -
              Complex.analyticHarmonic (z - 3 / 2)) +
          z * (2 * Complex.genHarmonic 2 (z - 1) - Complex.genHarmonic 2 (z - 1 / 2) -
            Complex.genHarmonic 2 (z - 3 / 2)) := by
    ring
  rw [hrhs] at hcomb
  exact hcomb.congr_fun fun n ↦ by ring

/-- `tsum` form of `cat_series6_general` (`main.tex:386–388`, `\eqref{eq.cat_series6}`). -/
theorem cat_series6_general_tsum {z : ℂ} (hre : (1 / 2 : ℝ) < z.re) :
    (∑' n : ℕ,
        (n : ℂ) / (2 : ℂ) ^ (2 * n) *
          ((catalan n : ℂ) * Complex.analyticHarmonic (n + z) / Complex.gammaChoose (n + z) n)) =
      (z * Complex.analyticHarmonic z - 1) *
          (2 * Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 1 / 2) -
            Complex.analyticHarmonic (z - 3 / 2)) +
        z * (2 * Complex.genHarmonic 2 (z - 1) - Complex.genHarmonic 2 (z - 1 / 2) -
          Complex.genHarmonic 2 (z - 3 / 2)) :=
  (cat_series6_general hre).tsum_eq

/-- **Theorem `Cat_series6`, `z = 1` specialization (`n : ℕ` form)** (`main.tex:392`):
`∑_{n=0}^∞ (n * C_n / 2^(2n)) * (H_{n + 1} / (n + 1)) = 2 * π² / 3 - 4`. -/
theorem cat_series6_one :
    HasSum
      (fun n : ℕ ↦
        (n : ℝ) * (catalan n : ℝ) / (2 : ℝ) ^ (2 * n) *
          ((_root_.harmonic (n + 1) : ℝ) / ((n : ℝ) + 1)))
      (2 * Real.pi ^ 2 / 3 - 4) := by
  have hc := Complex.hasSum_re (cat_series6_general (z := (1 : ℂ)) (by norm_num))
  have hrhs_c :
      ((1 : ℂ) * Complex.analyticHarmonic 1 - 1) *
            (2 * Complex.analyticHarmonic ((1 : ℂ) - 1) -
              Complex.analyticHarmonic ((1 : ℂ) - 1 / 2) -
              Complex.analyticHarmonic ((1 : ℂ) - 3 / 2)) +
          (1 : ℂ) *
            (2 * Complex.genHarmonic 2 ((1 : ℂ) - 1) - Complex.genHarmonic 2 ((1 : ℂ) - 1 / 2) -
              Complex.genHarmonic 2 ((1 : ℂ) - 3 / 2)) =
        ((2 * Real.pi ^ 2 / 3 - 4 : ℝ) : ℂ) := by
    rw [sub_self, Complex.analyticHarmonic_zero, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 : ℂ) - 3 / 2 = -1 / 2 by norm_num, complex_harmonic_one, complex_harmonic_half,
      harmonic_neg_half, Complex.genHarmonic_zero_right, complex_genHarmonic_two_half,
      genHarmonic_two_neg_half, riemannZeta_two]
    push_cast; ring
  rw [hrhs_c, Complex.ofReal_re] at hc
  refine hc.congr_fun fun n ↦ ?_
  rw [gammaChoose_add_one_nat n,
    show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
    Complex.analyticHarmonic_natCast (n + 1)]
  have hcast :
      (n : ℂ) / (2 : ℂ) ^ (2 * n) *
          ((catalan n : ℂ) * (_root_.harmonic (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) =
        (((n : ℝ) * (catalan n : ℝ) / (2 : ℝ) ^ (2 * n) *
            ((_root_.harmonic (n + 1) : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- `tsum` form of `cat_series6_one` (`main.tex:392`). -/
theorem cat_series6_one_tsum :
    (∑' n : ℕ,
        (n : ℝ) * (catalan n : ℝ) / (2 : ℝ) ^ (2 * n) *
          ((_root_.harmonic (n + 1) : ℝ) / ((n : ℝ) + 1))) =
      2 * Real.pi ^ 2 / 3 - 4 :=
  cat_series6_one.tsum_eq

/-- **Theorem `Cat_series6`, `z = 1` specialization (`n ≥ 1` shifted form)** (`main.tex:392`):
`∑_{n=1}^∞ (n * C_n / 2^(2n)) * (H_{n + 1} / (n + 1)) = 2 * π² / 3 - 4`. -/
theorem cat_series6_one_shift :
    HasSum
      (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ) * (catalan (n + 1) : ℝ) / (2 : ℝ) ^ (2 * (n + 1)) *
          ((_root_.harmonic (n + 2) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)))
      (2 * Real.pi ^ 2 / 3 - 4) := by
  have hs := (hasSum_nat_add_iff' 1).mpr cat_series6_one
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero] at hs
  exact hs.congr_fun fun n ↦ by rfl

/-- `tsum` form of `cat_series6_one_shift` (`main.tex:392`). -/
theorem cat_series6_one_shift_tsum :
    (∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) * (catalan (n + 1) : ℝ) / (2 : ℝ) ^ (2 * (n + 1)) *
          ((_root_.harmonic (n + 2) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1))) =
      2 * Real.pi ^ 2 / 3 - 4 :=
  cat_series6_one_shift.tsum_eq

/-- **Theorem `Cat_series6`, `z = 3/2` odd harmonic series (`n : ℕ` form)** (`main.tex:396`):
`∑_{n=0}^∞ n * O_{n + 2} / ((n + 1)(2n + 1)(2n + 3)) = 13 / 4 - 2 * ln 2 - π² / 6`. -/
theorem cat_series6_oddHarmonic_nat :
    HasSum
      (fun n : ℕ ↦
        (n : ℝ) * Harmonic.oddHarmonic (n + 2) 1 /
          (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)))
      (13 / 4 - 2 * Real.log 2 - Real.pi ^ 2 / 6) := by
  have hc := Complex.hasSum_re (cat_series6_general (z := (3 / 2 : ℂ)) (by norm_num))
  have hrhs_c :
      ((3 / 2 : ℂ) * Complex.analyticHarmonic (3 / 2) - 1) *
            (2 * Complex.analyticHarmonic ((3 / 2 : ℂ) - 1) -
              Complex.analyticHarmonic ((3 / 2 : ℂ) - 1 / 2) -
              Complex.analyticHarmonic ((3 / 2 : ℂ) - 3 / 2)) +
          (3 / 2 : ℂ) *
            (2 * Complex.genHarmonic 2 ((3 / 2 : ℂ) - 1) -
              Complex.genHarmonic 2 ((3 / 2 : ℂ) - 1 / 2) -
              Complex.genHarmonic 2 ((3 / 2 : ℂ) - 3 / 2)) =
        ((39 / 2 - 21 * Real.log 2 + 12 * (Real.log 2) ^ 2 - Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [show (3 / 2 : ℂ) - 1 = 1 / 2 by norm_num, show (3 / 2 : ℂ) - 1 / 2 = 1 by norm_num,
      show (3 / 2 : ℂ) - 3 / 2 = 0 by norm_num, complex_harmonic_one, Complex.analyticHarmonic_zero,
      complex_genHarmonic_two_one, Complex.genHarmonic_zero_right, complex_harmonic_half,
      complex_genHarmonic_two_half, complex_harmonic_three_halves, riemannZeta_two]
    push_cast; ring
  rw [hrhs_c, Complex.ofReal_re] at hc
  have hc_real :
      HasSum
        (fun n : ℕ ↦
          6 * ((n : ℝ) * Harmonic.oddHarmonic (n + 2) 1 /
              (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) -
            6 * Real.log 2 *
              ((n : ℝ) / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))))
        (39 / 2 - 21 * Real.log 2 + 12 * (Real.log 2) ^ 2 - Real.pi ^ 2) := by
    refine hc.congr_fun fun n ↦ ?_
    have hsimp :
        (n : ℂ) / (2 : ℂ) ^ (2 * n) *
            ((catalan n : ℂ) * Complex.analyticHarmonic ((n : ℂ) + 3 / 2) /
              Complex.gammaChoose ((n : ℂ) + 3 / 2) n) =
          (((6 * ((n : ℝ) * Harmonic.oddHarmonic (n + 2) 1 /
                (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) -
              6 * Real.log 2 *
                ((n : ℝ) / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)))) : ℝ) : ℂ) := by
      have hrew :
          (n : ℂ) / (2 : ℂ) ^ (2 * n) *
              ((catalan n : ℂ) * Complex.analyticHarmonic ((n : ℂ) + 3 / 2) /
                Complex.gammaChoose ((n : ℂ) + 3 / 2) n) =
            (n : ℂ) *
              ((catalan n : ℂ) * Complex.analyticHarmonic ((n : ℂ) + 3 / 2) /
                Complex.gammaChoose ((n : ℂ) + 3 / 2) n / (2 : ℂ) ^ (2 * n)) := by
        ring
      rw [hrew, cat_three_halves_factor]
      push_cast; ring
    rw [hsimp, Complex.ofReal_re]
  have hp1 := (Harmonic.hasSum_one_div_nat_add_one_mul_two_mul_add 1).mul_left (3 / 4 : ℝ)
  have hp2 := Harmonic.hasSum_one_div_nat_add_one_mul_two_mul_add_one.mul_left (1 / 4 : ℝ)
  have hp :
      HasSum (fun n : ℕ ↦ (n : ℝ) / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)))
        (3 / 2 - 2 * Real.log 2) := by
    rw [Nat.cast_one, Harmonic.oddHarmonic_one_left] at hp1
    convert hp1.sub hp2 using 1
    · ext n
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
      field_simp [hn1, h2n1, h2n3]; ring
    · ring
  have hlog := hp.mul_left (6 * Real.log 2)
  have hcomb := (hc_real.add hlog).mul_left (1 / 6 : ℝ)
  rw [show 1 / 6 * (39 / 2 - 21 * Real.log 2 + 12 * (Real.log 2) ^ 2 - Real.pi ^ 2 +
      6 * Real.log 2 * (3 / 2 - 2 * Real.log 2)) =
    13 / 4 - 2 * Real.log 2 - Real.pi ^ 2 / 6 by ring] at hcomb
  exact hcomb.congr_fun fun n ↦ by ring

/-- `tsum` form of `cat_series6_oddHarmonic_nat` (`main.tex:396`). -/
theorem cat_series6_oddHarmonic_nat_tsum :
    (∑' n : ℕ,
        (n : ℝ) * Harmonic.oddHarmonic (n + 2) 1 /
          (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) =
      13 / 4 - 2 * Real.log 2 - Real.pi ^ 2 / 6 :=
  cat_series6_oddHarmonic_nat.tsum_eq

/-- **Theorem `Cat_series6`, `z = 3/2` odd harmonic series (`n ≥ 1` shifted form)**
(`main.tex:396`):
`∑_{n=1}^∞ n * O_{n + 2} / ((n + 1)(2n + 1)(2n + 3)) = 13 / 4 - 2 * ln 2 - π² / 6`. -/
theorem cat_series6_oddHarmonic :
    HasSum
      (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ) * Harmonic.oddHarmonic (n + 3) 1 /
          (((n + 1 : ℕ) + 1) * (2 * (n + 1 : ℕ) + 1) * (2 * (n + 1 : ℕ) + 3)))
      (13 / 4 - 2 * Real.log 2 - Real.pi ^ 2 / 6) := by
  have hs := (hasSum_nat_add_iff' 1).mpr cat_series6_oddHarmonic_nat
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero] at hs
  refine hs.congr_fun fun n ↦ ?_
  push_cast
  congr 1

/-- `tsum` form of `cat_series6_oddHarmonic` (`main.tex:396`). -/
theorem cat_series6_oddHarmonic_tsum :
    (∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) * Harmonic.oddHarmonic (n + 3) 1 /
          (((n + 1 : ℕ) + 1) * (2 * (n + 1 : ℕ) + 1) * (2 * (n + 1 : ℕ) + 3))) =
      13 / 4 - 2 * Real.log 2 - Real.pi ^ 2 / 6 :=
  cat_series6_oddHarmonic.tsum_eq

end Papers.arxiv_2410_22343
