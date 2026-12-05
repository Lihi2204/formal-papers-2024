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
import Papers.arxiv_2410_22343.CatalanSeries
import Papers.arxiv_2410_22343.Defs
import PaperLib.Analysis.SpecialFunctions.ComplexGammaBinomial

/-!
# Central Binomial, Harmonic, and Catalan Inverse Series (`arXiv:2410.22343v1`)

Formalization of Section 3 (`main.tex:501–605`) of Kunle Adegoke and Robert Frontczak, *Series
associated with a forgotten identity of Nörlund* (`arXiv:2410.22343v1`).

## Main declarations & source correspondence (`main.tex`)

* `\eqref{eq.z7cdm1p}` (L532–535) & `\eqref{eq.alvbeou}` (L501–511): `eq_z7cdm1p`,
  `centralBinom_inv_series`, `centralBinom_inv_series_one` (and `*_tsum`).
* Display (L558–563) & `\eqref{eq.np2sv9u}` (L542–554): `centralBinom_oddHarmonic_series_diff`,
  `centralBinom_oddHarmonic_series`, `centralBinom_oddHarmonic_series_one` (and `*_tsum`).
* `\eqref{eq.pp9z2ev}` (L575–578) & `\eqref{eq.tu5lpx7}` (L567–572): `eq_pp9z2ev`,
  `catalan_centralBinom_series` (and `*_tsum`).
* Display (L595–598), `thm_CO_xyz` `\eqref{eq.h4z23f1}` (L582–591), & Remark (L603–605):
  `thm_CO_xyz_diff`, `thm_CO_xyz`, `thm_CO_xyz_one`, `thm_CO_xyz_one_oddHarmonic`,
  `thm_CO_xyz_one_eq_cat_series2_oddHarmonic` (and `*_tsum`).

## Formalization Notes

* `\eqref{eq.z7cdm1p}` (`main.tex:532–535`) omits `(1 / 2 : ℝ) < z.re` (diverges e.g. at
  `z = -3/4`); `eq_z7cdm1p` and `centralBinom_oddHarmonic_series_diff` require `(1 / 2 : ℝ) < z.re`.
* `\eqref{eq.pp9z2ev}` (`main.tex:575–578`) omits `(0 : ℝ) < z.re` and `z ≠ 1 / 2` (at `z = 1/2`,
  `H_{z - 3/2} = H_{-1}` has a pole and `\binom{-1}{-1/2}_Γ = 0`, while the series sums to `π`).
* Displays `main.tex:558–563` and `main.tex:595–598` have cancelling `H_{z - 1}` terms;
  `centralBinom_oddHarmonic_series_diff` and `thm_CO_xyz_diff` state the simplified forms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22343

open Filter Finset PaperLib
open scoped Nat Real Topology

/-! ### Private Domain, Gamma-Binomial, and Harmonic Helpers -/

private lemma add_natCast_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) (k : ℕ) : w + k ≠ 0 :=
  fun hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma sub_half_add_natCast_ne_zero_of_re_pos {z : ℂ}
    (hre : (0 : ℝ) < z.re) (hz : z ≠ 1 / 2) : ∀ k : ℕ, z - 1 / 2 + k ≠ 0
  | 0, hk => hz (by rw [Nat.cast_zero, add_zero] at hk; linear_combination hk)
  | k + 1, hk => by
    have hr := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.natCast_re, Complex.zero_re] at hr
    push_cast at hr; norm_num at hr; linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma gamma_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) : Complex.Gamma w ≠ 0 :=
  Complex.Gamma_ne_zero fun k hk ↦ add_natCast_ne_zero_of_re_pos hw k (by linear_combination hk)

private lemma two_pow_two_mul_ne (k : ℕ) : (2 : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero

private lemma centralBinom_cast_ne (k : ℕ) : ((2 * k).choose k : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.centralBinom_eq_two_mul_choose k ▸ Nat.centralBinom_pos k).ne'

private lemma natCast_sub_one {m : ℕ} (hm : 1 ≤ m) : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
  rw [Nat.cast_sub hm, Nat.cast_one]

private lemma centralBinom_succ_cast {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ((n : K) + 1) * ((2 * (n + 1)).choose (n + 1) : K) =
      2 * (2 * (n : K) + 1) * ((2 * n).choose n : K) := by
  have h1 := Nat.catalan_succ_cast_eq (K := K) n
  have hn1 : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2 : (n : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  rw [catalan_cast_eq (K := K) (n + 1), catalan_cast_eq (K := K) n] at h1
  push_cast at h1; rw [show (n : K) + 1 + 1 = (n : K) + 2 by ring] at h1
  field_simp [hn1, hn2] at h1; linear_combination h1

private lemma choose_two_mul_succ_eq_catalan (n : ℕ) :
    ((2 * (n + 1)).choose (n + 1) : ℝ) = 2 * (2 * (n : ℝ) + 1) * (catalan n : ℝ) := by
  have h1 := Nat.catalan_succ_cast_eq (K := ℝ) n
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [catalan_cast_eq (K := ℝ) (n + 1)] at h1; push_cast at h1
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring, div_eq_iff hn2] at h1
  field_simp [hn2] at h1; linear_combination h1

private lemma prod_range_half_sub (n : ℕ) :
    (-1 : ℂ) ^ n * ∏ j ∈ Finset.range (n + 1), ((1 / 2 : ℂ) - j) =
      (n ! : ℂ) * ((2 * n).choose n : ℂ) / (2 * (2 : ℂ) ^ (2 * n)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpow : (2 : ℂ) ^ (2 * (n + 1)) = 4 * (2 : ℂ) ^ (2 * n) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; norm_num; ring
    have h2n := two_pow_two_mul_ne n
    rw [Finset.prod_range_succ, pow_succ,
      show (-1 : ℂ) ^ n * (-1 : ℂ) *
          ((∏ j ∈ Finset.range (n + 1), ((1 / 2 : ℂ) - j)) *
            ((1 / 2 : ℂ) - ((n + 1 : ℕ) : ℂ))) =
        ((-1 : ℂ) ^ n * ∏ j ∈ Finset.range (n + 1), ((1 / 2 : ℂ) - j)) *
          ((2 * (n : ℂ) + 1) / 2) by push_cast; ring,
      ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, hpow]
    have hcb := centralBinom_succ_cast (K := ℂ) n
    field_simp [h2n]; linear_combination -2 * (n ! : ℂ) * hcb

private lemma gammaChoose_pair_eq_mul_norlundTrigammaTerm {z : ℂ}
    (hre : (0 : ℝ) < z.re) (hz : z ≠ 1 / 2) (n : ℕ) :
    1 / (((n : ℂ) + 1) * Complex.gammaChoose (n + z) z *
        Complex.gammaChoose (n + z - 1 / 2) (n + z)) =
      (z / Complex.gammaChoose (z - 3 / 2) (z - 1)) *
        Complex.norlundTrigammaTerm (z - 1 / 2) n := by
  have hz_half : ∀ k : ℕ, z - 1 / 2 + k ≠ 0 := sub_half_add_natCast_ne_zero_of_re_pos hre hz
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hzh : z - 1 / 2 ≠ 0 := sub_ne_zero.mpr hz
  have hΓ_zh : Complex.Gamma (z - 1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hz_half k (by linear_combination hk)
  have hΓ_z : Complex.Gamma z ≠ 0 := gamma_ne_zero_of_re_pos hre
  have hΓ_nz1 : Complex.Gamma ((n : ℂ) + z + 1) ≠ 0 :=
    gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hΓ_nz12 : Complex.Gamma ((n : ℂ) + z + 1 / 2) ≠ 0 :=
    gamma_ne_zero_of_re_pos (by simp; norm_num; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hΓ_n1 : Complex.Gamma ((n : ℂ) + 1) ≠ 0 :=
    gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hΓ_12 : Complex.Gamma (1 / 2 : ℂ) ≠ 0 := gamma_ne_zero_of_re_pos (by norm_num)
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Complex.norlundTrigammaTerm_eq_inv_mul_gammaChoose hz_half n,
    ← Complex.gammaChoose_sub ((n : ℂ) + z) z, show ((n : ℂ) + z) - z = (n : ℂ) by ring,
    Complex.gammaChoose_def, Complex.gammaChoose_def, Complex.gammaChoose_def,
    Complex.gammaChoose_def, show (n : ℂ) + z - (n : ℂ) + 1 = z + 1 by ring,
    show (n : ℂ) + z - 1 / 2 + 1 = (n : ℂ) + z + 1 / 2 by ring,
    show (n : ℂ) + z - 1 / 2 - ((n : ℂ) + z) + 1 = 1 / 2 by ring,
    show z - 3 / 2 + 1 = z - 1 / 2 by ring, show z - 1 + 1 = z by ring,
    show z - 3 / 2 - (z - 1) + 1 = 1 / 2 by ring,
    show z - 1 / 2 + (n : ℂ) + 1 = (n : ℂ) + z + 1 / 2 by ring,
    show z - 1 / 2 + (n : ℂ) - (n : ℂ) + 1 = (z - 1 / 2) + 1 by ring,
    Complex.Gamma_add_one z hz0, Complex.Gamma_add_one (z - 1 / 2) hzh]
  set gnz := Complex.Gamma ((n : ℂ) + z + 1 / 2)
  set gzh := Complex.Gamma (z - 1 / 2)
  set w := z - 1 / 2
  have hgnz : gnz ≠ 0 := hΓ_nz12; have hgzh : gzh ≠ 0 := hΓ_zh; have hw : w ≠ 0 := hzh
  field_simp [hz0, hw, hgzh, hΓ_z, hΓ_nz1, hgnz, hΓ_n1, hΓ_12, hn1]

private lemma eq_pp9z2ev_term_eq {z : ℂ} (hre : (0 : ℝ) < z.re) (hz : z ≠ 1 / 2) (n : ℕ) :
    Complex.gammaChoose ((n : ℂ) - 1 / 2) n /
        (((n : ℂ) + 1) * Complex.gammaChoose (n + z) z *
          Complex.gammaChoose (n + z - 1 / 2) (n + z)) =
      (2 * z / Complex.gammaChoose (z - 3 / 2) (z - 1)) *
        Complex.norlundDigammaTerm (z - 1 / 2) (1 / 2) n := by
  have hz_half := sub_half_add_natCast_ne_zero_of_re_pos hre hz
  have hden_ne : ((n : ℂ) + 1) * ∏ j ∈ Finset.range (n + 1), (z - 1 / 2 + j) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hz_half j)
  have h2n := two_pow_two_mul_ne n
  have htrig :
      Complex.gammaChoose ((n : ℂ) - 1 / 2) n * Complex.norlundTrigammaTerm (z - 1 / 2) n =
        2 * Complex.norlundDigammaTerm (z - 1 / 2) (1 / 2) n := by
    rw [gammaChoose_nat_sub_half n, Complex.norlundTrigammaTerm_def,
      Complex.norlundDigammaTerm_def,
      show (2 : ℂ) * ((-1 : ℂ) ^ n * (∏ j ∈ Finset.range (n + 1), ((1 / 2 : ℂ) - j)) /
        (((n : ℂ) + 1) * ∏ j ∈ Finset.range (n + 1), (z - 1 / 2 + j))) =
        2 * ((-1 : ℂ) ^ n * ∏ j ∈ Finset.range (n + 1), ((1 / 2 : ℂ) - j)) /
          (((n : ℂ) + 1) * ∏ j ∈ Finset.range (n + 1), (z - 1 / 2 + j)) by ring,
      prod_range_half_sub n]
    field_simp [hden_ne, h2n]
  rw [div_eq_mul_one_div, gammaChoose_pair_eq_mul_norlundTrigammaTerm hre hz n,
    mul_left_comm, htrig]
  ring

private lemma riemannZeta_two_eq_ofReal : riemannZeta 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
    ← Harmonic.coe_re_riemannZeta_nat (by decide : 2 ≤ 2)]
  simp only [Nat.cast_ofNat, Harmonic.riemannZeta_two_re]

private lemma riemannZeta_three_eq_ofReal : riemannZeta 3 = (((riemannZeta 3).re : ℝ) : ℂ) := by
  conv_lhs =>
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
      ← Harmonic.coe_re_riemannZeta_nat (by decide : 2 ≤ 3)]
  simp only [Nat.cast_ofNat]

private lemma gammaChoose_nat_sub_three_halves {m : ℕ} (hm : 1 ≤ m) :
    Complex.gammaChoose ((m : ℂ) - 3 / 2) ((m : ℂ) - 1) =
      ((2 * (m - 1)).choose (m - 1) : ℂ) / (2 : ℂ) ^ (2 * (m - 1)) := by
  rw [show (m : ℂ) - 3 / 2 = ((m - 1 : ℕ) : ℂ) - 1 / 2 by rw [natCast_sub_one hm]; ring,
    ← natCast_sub_one hm]
  exact gammaChoose_nat_sub_half (m - 1)

private lemma complex_genHarmonic_natCast_two (k : ℕ) :
    Complex.genHarmonic 2 (k : ℂ) = (Harmonic.genHarmonic k 2 : ℂ) := by
  rw [Complex.genHarmonic_natCast 2 k,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Harmonic.genHarmonic_natCast, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by push_cast; rw [one_div, inv_pow]

private lemma complex_genHarmonic_two_sub_three_halves {m : ℕ} (hm : 1 ≤ m) :
    Complex.genHarmonic 2 ((m : ℂ) - 3 / 2) =
      -2 * riemannZeta 2 + 4 * (Harmonic.oddHarmonic (m - 1) 2 : ℂ) := by
  rw [show (m : ℂ) - 3 / 2 = ((m - 1 : ℕ) : ℂ) - 1 / 2 by rw [natCast_sub_one hm]; ring]
  exact genHarmonic_two_nat_sub_half (m - 1)

private lemma complex_genHarmonic_three_sub_three_halves {m : ℕ} (hm : 1 ≤ m) :
    Complex.genHarmonic 3 ((m : ℂ) - 3 / 2) =
      -6 * riemannZeta 3 + 8 * (Harmonic.oddHarmonic (m - 1) 3 : ℂ) := by
  have hdiff := genHarmonic_succ_nat_sub_half_sub (m - 1) 2
  rw [show (2 + 1 : ℕ) = 3 by omega, genHarmonic_three_neg_half] at hdiff
  norm_num at hdiff
  rw [show (m : ℂ) - 3 / 2 = ((m - 1 : ℕ) : ℂ) - 1 / 2 by rw [natCast_sub_one hm]; ring]
  linear_combination hdiff

private lemma complex_harmonic_sub_three_halves {m : ℕ} (hm : 1 ≤ m) :
    Complex.analyticHarmonic ((m : ℂ) - 3 / 2) =
      2 * (Harmonic.oddHarmonic (m - 1) 1 : ℂ) - 2 * (Real.log 2 : ℂ) := by
  rw [show (m : ℂ) - 3 / 2 = ((m - 1 : ℕ) : ℂ) - 1 / 2 by rw [natCast_sub_one hm]; ring]
  exact harmonic_nat_sub_half (m - 1)

private lemma pow_two_mul_sub_one_eq {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℂ) ^ (2 * m) = 4 * (2 : ℂ) ^ (2 * (m - 1)) := by
  rw [show 2 * m = 2 * (m - 1) + 2 by omega, pow_add]; norm_num; ring

private lemma inv_pow_two_mul_div_gammaChoose_pair (n m : ℕ) :
    ((2 : ℂ) ^ (2 * m))⁻¹ *
        (1 / (((n : ℂ) + 1) * Complex.gammaChoose (n + m) m *
          Complex.gammaChoose (n + m - 1 / 2) (n + m))) =
      (((2 : ℝ) ^ (2 * n) /
        (((n : ℝ) + 1) * ((n + m).choose m : ℝ) *
          ((2 * (n + m)).choose (n + m) : ℝ)) : ℝ) : ℂ) := by
  rw [show (n : ℂ) + (m : ℂ) = ((n + m : ℕ) : ℂ) by push_cast; ring,
    Complex.gammaChoose_natCast, gammaChoose_nat_sub_half (n + m),
    show (2 : ℂ) ^ (2 * (n + m)) = (2 : ℂ) ^ (2 * n) * (2 : ℂ) ^ (2 * m) by
      rw [show 2 * (n + m) = 2 * n + 2 * m by omega, pow_add]]
  have h2m := two_pow_two_mul_ne m; have h2n := two_pow_two_mul_ne n
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hch : ((n + m).choose m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : m ≤ n + m)).ne'
  have hcb := centralBinom_cast_ne (n + m)
  push_cast; field_simp [h2m, h2n, hn1, hch, hcb]

private lemma inv_pow_two_mul_gammaChoose_half_div_pair (n m : ℕ) :
    ((2 : ℂ) ^ (2 * m))⁻¹ *
        (Complex.gammaChoose ((n : ℂ) - 1 / 2) n /
          (((n : ℂ) + 1) * Complex.gammaChoose (n + m) m *
            Complex.gammaChoose (n + m - 1 / 2) (n + m))) =
      (((catalan n : ℝ) /
        (((n + m).choose n : ℝ) * ((2 * (n + m)).choose (n + m) : ℝ)) : ℝ) : ℂ) := by
  rw [div_eq_mul_one_div (Complex.gammaChoose ((n : ℂ) - 1 / 2) n), mul_left_comm,
    inv_pow_two_mul_div_gammaChoose_pair n m, gammaChoose_nat_sub_half n,
    show (n + m).choose m = (n + m).choose n by rw [Nat.add_comm n m, Nat.choose_symm_add],
    catalan_cast_eq (K := ℝ) n]
  have h2n := two_pow_two_mul_ne n
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hch : ((n + m).choose n : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : n ≤ n + m)).ne'
  have hcb := centralBinom_cast_ne (n + m)
  push_cast; field_simp [h2n, hn1, hch, hcb]

private lemma re_gt_half_of_one_le (m : ℕ) (hm : 1 ≤ m) : (1 / 2 : ℝ) < (m : ℂ).re := by
  simp only [Complex.natCast_re]
  exact lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 1) (by exact_mod_cast hm)

private lemma natCast_ne_half (m : ℕ) : (m : ℂ) ≠ 1 / 2 := fun h ↦ by
  have hr := congrArg Complex.re h
  simp only [Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re] at hr
  norm_num at hr
  have : 2 * m = 1 := by exact_mod_cast (by linarith : (2 * (m : ℝ) = 1))
  omega

/-! ### Equations `\eqref{eq.z7cdm1p}` and `\eqref{eq.alvbeou}` (`main.tex:501–540`) -/

/-- **Complex inverse Gamma-binomial trigamma identity** (`main.tex:532–535`, `\eqref{eq.z7cdm1p}`),
for `(1 / 2 : ℝ) < z.re`. -/
theorem eq_z7cdm1p {z : ℂ} (hre : (1 / 2 : ℝ) < z.re) :
    HasSum
      (fun n : ℕ ↦
        1 / (((n : ℂ) + 1) * Complex.gammaChoose (n + z) z *
          Complex.gammaChoose (n + z - 1 / 2) (n + z)))
      (z / Complex.gammaChoose (z - 3 / 2) (z - 1) *
        (riemannZeta 2 - Complex.genHarmonic 2 (z - 3 / 2))) := by
  have hz_pos : (0 : ℝ) < z.re := by linarith
  have hz_half : z ≠ 1 / 2 := fun h ↦ by rw [h] at hre; norm_num at hre
  have hw_pos : (0 : ℝ) < (z - 1 / 2).re := by
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]; norm_num; linarith
  have hs := (Complex.hasSum_norlundTrigamma hw_pos).mul_left
    (z / Complex.gammaChoose (z - 3 / 2) (z - 1))
  have hpoly : Complex.polygamma 1 (z - 1 / 2) =
      riemannZeta 2 - Complex.genHarmonic 2 (z - 3 / 2) := by
    have hg := Complex.genHarmonic_def 0 (z - 3 / 2)
    rw [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      show ((0 + 2 : ℕ) : ℂ) = 2 by norm_num, show z - 3 / 2 + 1 = z - 1 / 2 by ring] at hg
    linear_combination hg
  rw [hpoly] at hs
  exact hs.congr_fun fun n ↦ gammaChoose_pair_eq_mul_norlundTrigammaTerm hz_pos hz_half n

/-- `tsum` form of `eq_z7cdm1p` (`main.tex:533`, `\eqref{eq.z7cdm1p}`). -/
theorem eq_z7cdm1p_tsum {z : ℂ} (hre : (1 / 2 : ℝ) < z.re) :
    (∑' n : ℕ,
        1 / (((n : ℂ) + 1) * Complex.gammaChoose (n + z) z *
          Complex.gammaChoose (n + z - 1 / 2) (n + z))) =
      z / Complex.gammaChoose (z - 3 / 2) (z - 1) *
        (riemannZeta 2 - Complex.genHarmonic 2 (z - 3 / 2)) :=
  (eq_z7cdm1p hre).tsum_eq

/-- **Central binomial inverse series** (`main.tex:503–506`, `\eqref{eq.alvbeou}`), for `1 ≤ m`. -/
theorem centralBinom_inv_series {m : ℕ} (hm : 1 ≤ m) :
    HasSum
      (fun n : ℕ ↦
        (2 : ℝ) ^ (2 * n) /
          (((n : ℝ) + 1) * ((n + m).choose m : ℝ) * ((2 * (n + m)).choose (n + m) : ℝ)))
      ((m : ℝ) / 4 * (3 * (Real.pi ^ 2 / 6) - 4 * Harmonic.oddHarmonic (m - 1) 2) /
        ((2 * (m - 1)).choose (m - 1) : ℝ)) := by
  have hc := Complex.hasSum_re
    ((eq_z7cdm1p (z := (m : ℂ)) (re_gt_half_of_one_le m hm)).mul_left (((2 : ℂ) ^ (2 * m))⁻¹))
  have hrhs :
      ((2 : ℂ) ^ (2 * m))⁻¹ *
          ((m : ℂ) / Complex.gammaChoose ((m : ℂ) - 3 / 2) ((m : ℂ) - 1) *
            (riemannZeta 2 - Complex.genHarmonic 2 ((m : ℂ) - 3 / 2))) =
        (((m : ℝ) / 4 * (3 * (Real.pi ^ 2 / 6) - 4 * Harmonic.oddHarmonic (m - 1) 2) /
          ((2 * (m - 1)).choose (m - 1) : ℝ) : ℝ) : ℂ) := by
    rw [gammaChoose_nat_sub_three_halves hm, complex_genHarmonic_two_sub_three_halves hm,
      pow_two_mul_sub_one_eq hm, riemannZeta_two_eq_ofReal]
    push_cast; field_simp [two_pow_two_mul_ne (m - 1), centralBinom_cast_ne (m - 1)]; ring
  rw [hrhs, Complex.ofReal_re] at hc
  exact hc.congr_fun fun n ↦ by rw [inv_pow_two_mul_div_gammaChoose_pair n m, Complex.ofReal_re]

/-- `tsum` form of `centralBinom_inv_series` (`main.tex:504–505`, `\eqref{eq.alvbeou}`). -/
theorem centralBinom_inv_series_tsum {m : ℕ} (hm : 1 ≤ m) :
    (∑' n : ℕ,
        (2 : ℝ) ^ (2 * n) /
          (((n : ℝ) + 1) * ((n + m).choose m : ℝ) * ((2 * (n + m)).choose (n + m) : ℝ))) =
      (m : ℝ) / 4 * (3 * (Real.pi ^ 2 / 6) - 4 * Harmonic.oddHarmonic (m - 1) 2) /
        ((2 * (m - 1)).choose (m - 1) : ℝ) :=
  (centralBinom_inv_series hm).tsum_eq

/-- **`m = 1` specialization of `centralBinom_inv_series`** (`main.tex:509`). -/
theorem centralBinom_inv_series_one :
    HasSum
      (fun n : ℕ ↦ (2 : ℝ) ^ (2 * n) / (((n : ℝ) + 1) ^ 2 * ((2 * (n + 1)).choose (n + 1) : ℝ)))
      (Real.pi ^ 2 / 8) := by
  have h := centralBinom_inv_series (m := 1) le_rfl
  simp only [Nat.sub_self, mul_zero, Nat.choose_zero_right, Nat.cast_one,
    Harmonic.oddHarmonic_zero_left, sub_zero, div_one, Nat.choose_one_right, Nat.cast_add] at h
  rw [show (1 : ℝ) / 4 * (3 * (Real.pi ^ 2 / 6)) = Real.pi ^ 2 / 8 by ring] at h
  exact h.congr_fun fun n ↦ by ring

/-- `tsum` form of `centralBinom_inv_series_one` (`main.tex:509`). -/
theorem centralBinom_inv_series_one_tsum :
    (∑' n : ℕ, (2 : ℝ) ^ (2 * n) / (((n : ℝ) + 1) ^ 2 * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
      Real.pi ^ 2 / 8 :=
  centralBinom_inv_series_one.tsum_eq

/-! ### Equation `\eqref{eq.np2sv9u}` via Termwise Differentiation (`main.tex:542–565`) -/

/-- **Differentiated inverse Gamma-binomial identity** (`main.tex:558–563`) for
`(1 / 2 : ℝ) < z.re`, simplifying the cancelling `H_{z - 1}` terms in `main.tex:560–561`. -/
theorem centralBinom_oddHarmonic_series_diff {z : ℂ} (hre : (1 / 2 : ℝ) < z.re) :
    HasSum
      (fun n : ℕ ↦
        Complex.analyticHarmonic (n + z - 1 / 2) /
          (((n : ℂ) + 1) * Complex.gammaChoose (n + z) z *
            Complex.gammaChoose (n + z - 1 / 2) (n + z)))
      (z / Complex.gammaChoose (z - 3 / 2) (z - 1) *
        ((riemannZeta 2 - Complex.genHarmonic 2 (z - 3 / 2)) *
            Complex.analyticHarmonic (z - 3 / 2) +
          2 * (riemannZeta 3 - Complex.genHarmonic 3 (z - 3 / 2)))) := by
  have hz_pos : (0 : ℝ) < z.re := by linarith
  have hz_half : z ≠ 1 / 2 := fun h ↦ by rw [h] at hre; norm_num at hre
  have hw_pos : (0 : ℝ) < (z - 1 / 2).re := by
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]; norm_num; linarith
  have hd := (Complex.hasSum_deriv_norlundTrigamma hw_pos).neg.mul_left
    (z / Complex.gammaChoose (z - 3 / 2) (z - 1))
  have hpoly2 : -Complex.polygamma 2 (z - 1 / 2) =
      2 * (riemannZeta 3 - Complex.genHarmonic 3 (z - 3 / 2)) := by
    have hg := Complex.genHarmonic_def 1 (z - 3 / 2)
    rw [show (1 + 2 : ℕ) = 3 by omega, show (1 + 1 : ℕ) = 2 by omega,
      show z - 3 / 2 + 1 = z - 1 / 2 by ring] at hg
    norm_num [Nat.factorial] at hg; linear_combination 2 * hg
  rw [hpoly2] at hd
  have hcomb := hd.add ((eq_z7cdm1p hre).mul_right (Complex.analyticHarmonic (z - 3 / 2)))
  rw [mul_assoc (z / _), ← mul_add, add_comm (2 * _)] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  rw [show z - 1 / 2 + (n : ℂ) = (n : ℂ) + z - 1 / 2 by ring,
    show z - 1 / 2 - 1 = z - 3 / 2 by ring,
    show z / Complex.gammaChoose (z - 3 / 2) (z - 1) *
        -(-Complex.norlundTrigammaTerm (z - 1 / 2) n *
          (Complex.analyticHarmonic ((n : ℂ) + z - 1 / 2) -
            Complex.analyticHarmonic (z - 3 / 2))) =
      (z / Complex.gammaChoose (z - 3 / 2) (z - 1) *
          Complex.norlundTrigammaTerm (z - 1 / 2) n) *
        (Complex.analyticHarmonic ((n : ℂ) + z - 1 / 2) -
          Complex.analyticHarmonic (z - 3 / 2)) by ring,
    ← gammaChoose_pair_eq_mul_norlundTrigammaTerm hz_pos hz_half n]
  ring

/-- `tsum` form of `centralBinom_oddHarmonic_series_diff` (`main.tex:558–563`). -/
theorem centralBinom_oddHarmonic_series_diff_tsum {z : ℂ} (hre : (1 / 2 : ℝ) < z.re) :
    (∑' n : ℕ,
        Complex.analyticHarmonic (n + z - 1 / 2) /
          (((n : ℂ) + 1) * Complex.gammaChoose (n + z) z *
            Complex.gammaChoose (n + z - 1 / 2) (n + z))) =
      z / Complex.gammaChoose (z - 3 / 2) (z - 1) *
        ((riemannZeta 2 - Complex.genHarmonic 2 (z - 3 / 2)) *
            Complex.analyticHarmonic (z - 3 / 2) +
          2 * (riemannZeta 3 - Complex.genHarmonic 3 (z - 3 / 2))) :=
  (centralBinom_oddHarmonic_series_diff hre).tsum_eq

/-- **Central binomial odd-harmonic series** (`main.tex:544–549`, `\eqref{eq.np2sv9u}`), `1 ≤ m`. -/
theorem centralBinom_oddHarmonic_series {m : ℕ} (hm : 1 ≤ m) :
    HasSum
      (fun n : ℕ ↦
        (2 : ℝ) ^ (2 * n) * Harmonic.oddHarmonic (n + m) 1 /
          (((n : ℝ) + 1) * ((n + m).choose m : ℝ) * ((2 * (n + m)).choose (n + m) : ℝ)))
      ((m : ℝ) / 4 *
        (((2 * (m - 1)).choose (m - 1) : ℝ)⁻¹ *
          (7 * (riemannZeta 3).re - 8 * Harmonic.oddHarmonic (m - 1) 3 +
            Harmonic.oddHarmonic (m - 1) 1 *
              (3 * (Real.pi ^ 2 / 6) - 4 * Harmonic.oddHarmonic (m - 1) 2)))) := by
  have hc := Complex.hasSum_re
    ((centralBinom_oddHarmonic_series_diff (z := (m : ℂ))
      (re_gt_half_of_one_le m hm)).mul_left (((2 : ℂ) ^ (2 * m))⁻¹))
  let R1 : ℝ := (m : ℝ) / 4 * (((2 * (m - 1)).choose (m - 1) : ℝ)⁻¹ *
    (7 * (riemannZeta 3).re - 8 * Harmonic.oddHarmonic (m - 1) 3 +
      Harmonic.oddHarmonic (m - 1) 1 *
        (3 * (Real.pi ^ 2 / 6) - 4 * Harmonic.oddHarmonic (m - 1) 2)))
  let R0 : ℝ := (m : ℝ) / 4 * (3 * (Real.pi ^ 2 / 6) - 4 * Harmonic.oddHarmonic (m - 1) 2) /
    ((2 * (m - 1)).choose (m - 1) : ℝ)
  have hrhs :
      ((2 : ℂ) ^ (2 * m))⁻¹ * ((m : ℂ) / Complex.gammaChoose ((m : ℂ) - 3 / 2) ((m : ℂ) - 1) *
        ((riemannZeta 2 - Complex.genHarmonic 2 ((m : ℂ) - 3 / 2)) *
            Complex.analyticHarmonic ((m : ℂ) - 3 / 2) +
          2 * (riemannZeta 3 - Complex.genHarmonic 3 ((m : ℂ) - 3 / 2)))) =
        ((2 * R1 - 2 * Real.log 2 * R0 : ℝ) : ℂ) := by
    rw [gammaChoose_nat_sub_three_halves hm, complex_genHarmonic_two_sub_three_halves hm,
      complex_genHarmonic_three_sub_three_halves hm, complex_harmonic_sub_three_halves hm,
      pow_two_mul_sub_one_eq hm, riemannZeta_two_eq_ofReal, riemannZeta_three_eq_ofReal]
    dsimp [R1, R0]; push_cast
    field_simp [two_pow_two_mul_ne (m - 1), centralBinom_cast_ne (m - 1)]; ring
  rw [hrhs, Complex.ofReal_re] at hc
  have hcomb := (hc.add ((centralBinom_inv_series hm).mul_left (2 * Real.log 2))).mul_left (1 / 2)
  rw [show (1 / 2 : ℝ) * (2 * R1 - 2 * Real.log 2 * R0 + 2 * Real.log 2 * R0) = R1 by ring] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  rw [show ((2 : ℂ) ^ (2 * m))⁻¹ * (Complex.analyticHarmonic (n + m - 1 / 2) /
        (((n : ℂ) + 1) * Complex.gammaChoose (n + m) m *
          Complex.gammaChoose (n + m - 1 / 2) (n + m))) =
      Complex.analyticHarmonic (((n + m : ℕ) : ℂ) - 1 / 2) * (((2 : ℂ) ^ (2 * m))⁻¹ *
        (1 / (((n : ℂ) + 1) * Complex.gammaChoose (n + m) m *
          Complex.gammaChoose (n + m - 1 / 2) (n + m)))) by push_cast; ring,
    inv_pow_two_mul_div_gammaChoose_pair n m, harmonic_nat_sub_half (n + m)]
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]
  ring

/-- `tsum` form of `centralBinom_oddHarmonic_series` (`main.tex:546–547`, `\eqref{eq.np2sv9u}`). -/
theorem centralBinom_oddHarmonic_series_tsum {m : ℕ} (hm : 1 ≤ m) :
    (∑' n : ℕ,
        (2 : ℝ) ^ (2 * n) * Harmonic.oddHarmonic (n + m) 1 /
          (((n : ℝ) + 1) * ((n + m).choose m : ℝ) * ((2 * (n + m)).choose (n + m) : ℝ))) =
      (m : ℝ) / 4 *
        (((2 * (m - 1)).choose (m - 1) : ℝ)⁻¹ *
          (7 * (riemannZeta 3).re - 8 * Harmonic.oddHarmonic (m - 1) 3 +
            Harmonic.oddHarmonic (m - 1) 1 *
              (3 * (Real.pi ^ 2 / 6) - 4 * Harmonic.oddHarmonic (m - 1) 2))) :=
  (centralBinom_oddHarmonic_series hm).tsum_eq

/-- **`m = 1` specialization of `centralBinom_oddHarmonic_series`** (`main.tex:552`). -/
theorem centralBinom_oddHarmonic_series_one :
    HasSum
      (fun n : ℕ ↦
        (2 : ℝ) ^ (2 * n) * Harmonic.oddHarmonic (n + 1) 1 /
          (((2 * (n + 1)).choose (n + 1) : ℝ) * ((n : ℝ) + 1) ^ 2))
      (7 / 4 * (riemannZeta 3).re) := by
  have h := centralBinom_oddHarmonic_series (m := 1) le_rfl
  simp only [Nat.sub_self, mul_zero, Nat.choose_zero_right, Nat.cast_one, inv_one,
    Harmonic.oddHarmonic_zero_left, zero_mul, sub_zero, add_zero, one_mul,
    Nat.choose_one_right, Nat.cast_add] at h
  rw [show (1 : ℝ) / 4 * (7 * (riemannZeta 3).re) = 7 / 4 * (riemannZeta 3).re by ring] at h
  exact h.congr_fun fun n ↦ by ring

/-- `tsum` form of `centralBinom_oddHarmonic_series_one` (`main.tex:552`). -/
theorem centralBinom_oddHarmonic_series_one_tsum :
    (∑' n : ℕ,
        (2 : ℝ) ^ (2 * n) * Harmonic.oddHarmonic (n + 1) 1 /
          (((2 * (n + 1)).choose (n + 1) : ℝ) * ((n : ℝ) + 1) ^ 2)) =
      7 / 4 * (riemannZeta 3).re :=
  centralBinom_oddHarmonic_series_one.tsum_eq

/-! ### Equations `\eqref{eq.pp9z2ev}` and `\eqref{eq.tu5lpx7}` (`main.tex:567–580`) -/

/-- **Complex Catalan-binomial digamma identity** (`main.tex:575–578`, `\eqref{eq.pp9z2ev}`),
for `(0 : ℝ) < z.re` and `z ≠ 1 / 2`. -/
theorem eq_pp9z2ev {z : ℂ} (hre : (0 : ℝ) < z.re) (hz : z ≠ 1 / 2) :
    HasSum
      (fun n : ℕ ↦
        Complex.gammaChoose ((n : ℂ) - 1 / 2) n /
          (((n : ℂ) + 1) * Complex.gammaChoose (n + z) z *
            Complex.gammaChoose (n + z - 1 / 2) (n + z)))
      (2 * z / Complex.gammaChoose (z - 3 / 2) (z - 1) *
        (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 3 / 2))) := by
  have hz_half : ∀ k : ℕ, z - 1 / 2 + k ≠ 0 := sub_half_add_natCast_ne_zero_of_re_pos hre hz
  have hz_sum_re : (0 : ℝ) < (z - 1 / 2 + 1 / 2).re := by
    rw [show z - 1 / 2 + 1 / 2 = z by ring]; exact hre
  have hs := (Complex.hasSum_norlundDigamma hz_half hz_sum_re).mul_left
    (2 * z / Complex.gammaChoose (z - 3 / 2) (z - 1))
  have hrhs :
      Complex.digamma (z - 1 / 2 + 1 / 2) - Complex.digamma (z - 1 / 2) =
        Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 3 / 2) := by
    rw [Complex.analyticHarmonic_def (z - 1), Complex.analyticHarmonic_def (z - 3 / 2),
      show z - 1 / 2 + 1 / 2 = z by ring, show z - 1 + 1 = z by ring,
      show z - 3 / 2 + 1 = z - 1 / 2 by ring]
    ring
  rw [hrhs] at hs
  exact hs.congr_fun fun n ↦ eq_pp9z2ev_term_eq hre hz n

/-- `tsum` form of `eq_pp9z2ev` (`main.tex:576–577`, `\eqref{eq.pp9z2ev}`). -/
theorem eq_pp9z2ev_tsum {z : ℂ} (hre : (0 : ℝ) < z.re) (hz : z ≠ 1 / 2) :
    (∑' n : ℕ,
        Complex.gammaChoose ((n : ℂ) - 1 / 2) n /
          (((n : ℂ) + 1) * Complex.gammaChoose (n + z) z *
            Complex.gammaChoose (n + z - 1 / 2) (n + z))) =
      2 * z / Complex.gammaChoose (z - 3 / 2) (z - 1) *
        (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 3 / 2)) :=
  (eq_pp9z2ev hre hz).tsum_eq

/-- **Catalan central binomial series** (`main.tex:569–571`, `\eqref{eq.tu5lpx7}`), `1 ≤ m`. -/
theorem catalan_centralBinom_series {m : ℕ} (hm : 1 ≤ m) :
    HasSum
      (fun n : ℕ ↦
        (catalan n : ℝ) / (((n + m).choose n : ℝ) * ((2 * (n + m)).choose (n + m) : ℝ)))
      ((m : ℝ) / 2 *
        ((_root_.harmonic (m - 1) : ℝ) - 2 * Harmonic.oddHarmonic (m - 1) 1 + 2 * Real.log 2) /
        ((2 * (m - 1)).choose (m - 1) : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℂ).re := by linarith [re_gt_half_of_one_le m hm]
  have hc := Complex.hasSum_re
    ((eq_pp9z2ev (z := (m : ℂ)) hm_pos (natCast_ne_half m)).mul_left (((2 : ℂ) ^ (2 * m))⁻¹))
  have hrhs :
      ((2 : ℂ) ^ (2 * m))⁻¹ *
          (2 * (m : ℂ) / Complex.gammaChoose ((m : ℂ) - 3 / 2) ((m : ℂ) - 1) *
            (Complex.analyticHarmonic ((m : ℂ) - 1) - Complex.analyticHarmonic ((m : ℂ) - 3 / 2))) =
        (((m : ℝ) / 2 *
          ((_root_.harmonic (m - 1) : ℝ) - 2 * Harmonic.oddHarmonic (m - 1) 1 + 2 * Real.log 2) /
          ((2 * (m - 1)).choose (m - 1) : ℝ) : ℝ) : ℂ) := by
    rw [gammaChoose_nat_sub_three_halves hm, complex_harmonic_sub_three_halves hm,
      ← natCast_sub_one hm, Complex.analyticHarmonic_natCast (m - 1), pow_two_mul_sub_one_eq hm]
    push_cast; field_simp [two_pow_two_mul_ne (m - 1), centralBinom_cast_ne (m - 1)]; ring
  rw [hrhs, Complex.ofReal_re] at hc
  exact hc.congr_fun fun n ↦ by
    rw [inv_pow_two_mul_gammaChoose_half_div_pair n m, Complex.ofReal_re]

/-- `tsum` form of `catalan_centralBinom_series` (`main.tex:570`, `\eqref{eq.tu5lpx7}`). -/
theorem catalan_centralBinom_series_tsum {m : ℕ} (hm : 1 ≤ m) :
    (∑' n : ℕ,
        (catalan n : ℝ) / (((n + m).choose n : ℝ) * ((2 * (n + m)).choose (n + m) : ℝ))) =
      (m : ℝ) / 2 *
        ((_root_.harmonic (m - 1) : ℝ) - 2 * Harmonic.oddHarmonic (m - 1) 1 + 2 * Real.log 2) /
        ((2 * (m - 1)).choose (m - 1) : ℝ) :=
  (catalan_centralBinom_series hm).tsum_eq

/-! ### Theorem `thm_CO_xyz` (`\eqref{eq.h4z23f1}`) and Remark (`main.tex:582–605`) -/

/-- **Differentiated Catalan-binomial digamma identity** (`main.tex:595–598`), for
`(0 : ℝ) < z.re` and `z ≠ 1 / 2`, simplifying the cancelling `H_{z - 1}` terms in
`main.tex:596–597`. -/
theorem thm_CO_xyz_diff {z : ℂ} (hre : (0 : ℝ) < z.re) (hz : z ≠ 1 / 2) :
    HasSum
      (fun n : ℕ ↦
        Complex.gammaChoose ((n : ℂ) - 1 / 2) n * Complex.analyticHarmonic (n + z - 1 / 2) /
          (((n : ℂ) + 1) * Complex.gammaChoose (n + z) z *
            Complex.gammaChoose (n + z - 1 / 2) (n + z)))
      (2 * z / Complex.gammaChoose (z - 3 / 2) (z - 1) *
        (Complex.genHarmonic 2 (z - 1) - Complex.genHarmonic 2 (z - 3 / 2) +
          Complex.analyticHarmonic (z - 3 / 2) *
            (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 3 / 2)))) := by
  have hz_half := sub_half_add_natCast_ne_zero_of_re_pos hre hz
  have hz_sum_re : (0 : ℝ) < (z - 1 / 2 + 1 / 2).re := by
    rw [show z - 1 / 2 + 1 / 2 = z by ring]; exact hre
  have hd := (Complex.hasSum_deriv_norlundDigamma_left hz_half hz_sum_re).neg.mul_left
    (2 * z / Complex.gammaChoose (z - 3 / 2) (z - 1))
  have hpoly :
      -(Complex.polygamma 1 (z - 1 / 2 + 1 / 2) - Complex.polygamma 1 (z - 1 / 2)) =
        Complex.genHarmonic 2 (z - 1) - Complex.genHarmonic 2 (z - 3 / 2) := by
    have hg1 := Complex.genHarmonic_def 0 (z - 1)
    have hg2 := Complex.genHarmonic_def 0 (z - 3 / 2)
    rw [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      show ((0 + 2 : ℕ) : ℂ) = 2 by norm_num, show z - 1 + 1 = z by ring] at hg1
    rw [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      show ((0 + 2 : ℕ) : ℂ) = 2 by norm_num, show z - 3 / 2 + 1 = z - 1 / 2 by ring] at hg2
    rw [show z - 1 / 2 + 1 / 2 = z by ring]; linear_combination hg2 - hg1
  rw [hpoly] at hd
  have hcomb := hd.add ((eq_pp9z2ev hre hz).mul_right (Complex.analyticHarmonic (z - 3 / 2)))
  rw [mul_assoc (2 * z / _), ← mul_add,
    mul_comm (_ - _) (Complex.analyticHarmonic (z - 3 / 2))] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  rw [show z - 1 / 2 + (n : ℂ) = (n : ℂ) + z - 1 / 2 by ring,
    show z - 1 / 2 - 1 = z - 3 / 2 by ring,
    show 2 * z / Complex.gammaChoose (z - 3 / 2) (z - 1) *
        -(-Complex.norlundDigammaTerm (z - 1 / 2) (1 / 2) n *
          (Complex.analyticHarmonic ((n : ℂ) + z - 1 / 2) -
            Complex.analyticHarmonic (z - 3 / 2))) =
      (2 * z / Complex.gammaChoose (z - 3 / 2) (z - 1) *
          Complex.norlundDigammaTerm (z - 1 / 2) (1 / 2) n) *
        (Complex.analyticHarmonic ((n : ℂ) + z - 1 / 2) -
          Complex.analyticHarmonic (z - 3 / 2)) by ring,
    ← eq_pp9z2ev_term_eq hre hz n]
  ring

/-- `tsum` form of `thm_CO_xyz_diff` (`main.tex:595–598`). -/
theorem thm_CO_xyz_diff_tsum {z : ℂ} (hre : (0 : ℝ) < z.re) (hz : z ≠ 1 / 2) :
    (∑' n : ℕ,
        Complex.gammaChoose ((n : ℂ) - 1 / 2) n * Complex.analyticHarmonic (n + z - 1 / 2) /
          (((n : ℂ) + 1) * Complex.gammaChoose (n + z) z *
            Complex.gammaChoose (n + z - 1 / 2) (n + z))) =
      2 * z / Complex.gammaChoose (z - 3 / 2) (z - 1) *
        (Complex.genHarmonic 2 (z - 1) - Complex.genHarmonic 2 (z - 3 / 2) +
          Complex.analyticHarmonic (z - 3 / 2) *
            (Complex.analyticHarmonic (z - 1) - Complex.analyticHarmonic (z - 3 / 2))) :=
  (thm_CO_xyz_diff hre hz).tsum_eq

/-- **Theorem `thm_CO_xyz`** (`main.tex:582–591`, `\eqref{eq.h4z23f1}`), `1 ≤ m`. -/
theorem thm_CO_xyz {m : ℕ} (hm : 1 ≤ m) :
    HasSum
      (fun n : ℕ ↦
        (catalan n : ℝ) * Harmonic.oddHarmonic (n + m) 1 /
          (((n + m).choose m : ℝ) * ((2 * (n + m)).choose (n + m) : ℝ)))
      ((m : ℝ) / 4 * ((2 * (m - 1)).choose (m - 1) : ℝ)⁻¹ *
        (Harmonic.genHarmonic (m - 1) 2 + 2 * (Real.pi ^ 2 / 6) -
          4 * Harmonic.oddHarmonic (m - 1) 2 +
          2 * Harmonic.oddHarmonic (m - 1) 1 *
            ((_root_.harmonic (m - 1) : ℝ) - 2 * Harmonic.oddHarmonic (m - 1) 1 +
              2 * Real.log 2))) := by
  have hm_pos : (0 : ℝ) < (m : ℂ).re := by linarith [re_gt_half_of_one_le m hm]
  have hc := Complex.hasSum_re
    ((thm_CO_xyz_diff (z := (m : ℂ)) hm_pos (natCast_ne_half m)).mul_left (((2 : ℂ) ^ (2 * m))⁻¹))
  let R1 : ℝ := (m : ℝ) / 4 * ((2 * (m - 1)).choose (m - 1) : ℝ)⁻¹ *
    (Harmonic.genHarmonic (m - 1) 2 + 2 * (Real.pi ^ 2 / 6) - 4 * Harmonic.oddHarmonic (m - 1) 2 +
      2 * Harmonic.oddHarmonic (m - 1) 1 *
        ((_root_.harmonic (m - 1) : ℝ) - 2 * Harmonic.oddHarmonic (m - 1) 1 + 2 * Real.log 2))
  let R0 : ℝ := (m : ℝ) / 2 * ((_root_.harmonic (m - 1) : ℝ) -
    2 * Harmonic.oddHarmonic (m - 1) 1 + 2 * Real.log 2) / ((2 * (m - 1)).choose (m - 1) : ℝ)
  have hrhs :
      ((2 : ℂ) ^ (2 * m))⁻¹ *
          (2 * (m : ℂ) / Complex.gammaChoose ((m : ℂ) - 3 / 2) ((m : ℂ) - 1) *
            (Complex.genHarmonic 2 ((m : ℂ) - 1) - Complex.genHarmonic 2 ((m : ℂ) - 3 / 2) +
              Complex.analyticHarmonic ((m : ℂ) - 3 / 2) *
                (Complex.analyticHarmonic ((m : ℂ) - 1) -
                  Complex.analyticHarmonic ((m : ℂ) - 3 / 2)))) =
        ((2 * R1 - 2 * Real.log 2 * R0 : ℝ) : ℂ) := by
    rw [gammaChoose_nat_sub_three_halves hm, complex_genHarmonic_two_sub_three_halves hm,
      complex_harmonic_sub_three_halves hm, ← natCast_sub_one hm,
      complex_genHarmonic_natCast_two (m - 1), Complex.analyticHarmonic_natCast (m - 1),
      pow_two_mul_sub_one_eq hm, riemannZeta_two_eq_ofReal]
    dsimp [R1, R0]; push_cast
    field_simp [two_pow_two_mul_ne (m - 1), centralBinom_cast_ne (m - 1)]; ring
  rw [hrhs, Complex.ofReal_re] at hc
  have hcomb := (hc.add ((catalan_centralBinom_series hm).mul_left (2 * Real.log 2))).mul_left
    (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * (2 * R1 - 2 * Real.log 2 * R0 + 2 * Real.log 2 * R0) = R1 by ring] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  rw [show ((2 : ℂ) ^ (2 * m))⁻¹ *
        (Complex.gammaChoose ((n : ℂ) - 1 / 2) n * Complex.analyticHarmonic (n + m - 1 / 2) /
          (((n : ℂ) + 1) * Complex.gammaChoose (n + m) m *
            Complex.gammaChoose (n + m - 1 / 2) (n + m))) =
      Complex.analyticHarmonic (((n + m : ℕ) : ℂ) - 1 / 2) * (((2 : ℂ) ^ (2 * m))⁻¹ *
        (Complex.gammaChoose ((n : ℂ) - 1 / 2) n /
          (((n : ℂ) + 1) * Complex.gammaChoose (n + m) m *
            Complex.gammaChoose (n + m - 1 / 2) (n + m)))) by push_cast; ring,
    inv_pow_two_mul_gammaChoose_half_div_pair n m, harmonic_nat_sub_half (n + m),
    show (n + m).choose n = (n + m).choose m by rw [Nat.add_comm n m, Nat.choose_symm_add]]
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]
  ring

/-- `tsum` form of `thm_CO_xyz` (`main.tex:586–588`, `\eqref{eq.h4z23f1}`). -/
theorem thm_CO_xyz_tsum {m : ℕ} (hm : 1 ≤ m) :
    (∑' n : ℕ,
        (catalan n : ℝ) * Harmonic.oddHarmonic (n + m) 1 /
          (((n + m).choose m : ℝ) * ((2 * (n + m)).choose (n + m) : ℝ))) =
      (m : ℝ) / 4 * ((2 * (m - 1)).choose (m - 1) : ℝ)⁻¹ *
        (Harmonic.genHarmonic (m - 1) 2 + 2 * (Real.pi ^ 2 / 6) -
          4 * Harmonic.oddHarmonic (m - 1) 2 +
          2 * Harmonic.oddHarmonic (m - 1) 1 *
            ((_root_.harmonic (m - 1) : ℝ) - 2 * Harmonic.oddHarmonic (m - 1) 1 +
              2 * Real.log 2)) :=
  (thm_CO_xyz hm).tsum_eq

/-- **`m = 1` specialization of `thm_CO_xyz`** (`main.tex:603–605`). -/
theorem thm_CO_xyz_one :
    HasSum
      (fun n : ℕ ↦
        (catalan n : ℝ) * Harmonic.oddHarmonic (n + 1) 1 /
          (((n + 1).choose 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ)))
      (Real.pi ^ 2 / 12) := by
  have h := thm_CO_xyz (m := 1) le_rfl
  simp only [Nat.sub_self, mul_zero, Nat.choose_zero_right, Nat.cast_one, inv_one,
    Harmonic.genHarmonic_zero_left, Harmonic.oddHarmonic_zero_left, harmonic_zero, Rat.cast_zero,
    zero_add, zero_mul, add_zero, sub_zero] at h
  rwa [show (1 : ℝ) / 4 * 1 * (2 * (Real.pi ^ 2 / 6)) = Real.pi ^ 2 / 12 by ring] at h

/-- `tsum` form of `thm_CO_xyz_one` (`main.tex:603–605`). -/
theorem thm_CO_xyz_one_tsum :
    (∑' n : ℕ,
        (catalan n : ℝ) * Harmonic.oddHarmonic (n + 1) 1 /
          (((n + 1).choose 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
      Real.pi ^ 2 / 12 :=
  thm_CO_xyz_one.tsum_eq

/-- **Remark at `main.tex:603–605`**: multiplying `thm_CO_xyz_one` by `2` directly recovers
`\eqref{eq.nruaw64}` (`∑_{n=0}^∞ O_{n + 1} / ((n + 1)(2n + 1)) = π² / 6`). -/
theorem thm_CO_xyz_one_oddHarmonic :
    HasSum (fun n : ℕ ↦ Harmonic.oddHarmonic (n + 1) 1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1)))
      (Real.pi ^ 2 / 6) := by
  have h := thm_CO_xyz_one.mul_left 2
  rw [show 2 * (Real.pi ^ 2 / 12) = Real.pi ^ 2 / 6 by ring] at h
  refine h.congr_fun fun n ↦ ?_
  have hcat_ne : (catalan n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.catalan_pos n).ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, choose_two_mul_succ_eq_catalan n]
  field_simp [hcat_ne, hn1, h2n1]

/-- **Remark equality** (`main.tex:603–605`): twice the `m = 1` specialization of `thm_CO_xyz`
equals `cat_series2_oddHarmonic_tsum` (`\eqref{eq.nruaw64}`). -/
theorem thm_CO_xyz_one_eq_cat_series2_oddHarmonic :
    2 * (∑' n : ℕ,
        (catalan n : ℝ) * Harmonic.oddHarmonic (n + 1) 1 /
          (((n + 1).choose 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
      ∑' n : ℕ, Harmonic.oddHarmonic (n + 1) 1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) := by
  rw [thm_CO_xyz_one_tsum, cat_series2_oddHarmonic_tsum]; ring

end Papers.arxiv_2410_22343
