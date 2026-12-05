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

import PaperLib.Analysis.SpecialFunctions.NorlundDigamma
import PaperLib.Analysis.SpecialFunctions.NorlundTrigamma
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Papers.arxiv_2410_22343.Defs
import TauCeti.Combinatorics.Enumerative.Catalan
import PaperLib.Analysis.SpecialFunctions.ComplexGammaBinomial

/-!
# Binomial and Odd Harmonic Series for `arXiv:2410.22343v1`

Formalizes Section 3 (`main.tex:410–499`, previewed at `main.tex:176–185`) of Kunle Adegoke and
Robert Frontczak, *Series associated with a forgotten identity of Nörlund* (`arXiv:2410.22343v1`):
`\eqref{eq.pm4exox}`, `\eqref{eq.gujh5lu}`, `\eqref{eq.giggzhv}` (repaired with
`-(1 / 2 : ℝ) < h.re`), half-integer binomials `\eqref{eq.ii21j6e}`, `\eqref{eq.t7z1d41}`, the
`h`-differentiated series (`main.tex:482–483`), `\eqref{last_eq}`, and `h = 0, 1` specializations.

## Main declarations

* `Papers.arxiv_2410_22343.inv_centralBinom_sq_series`, `tsum_inv_centralBinom_sq`
* `Papers.arxiv_2410_22343.inv_odd_mul_succ_series`, `tsum_inv_odd_mul_succ`
* `Papers.arxiv_2410_22343.binomial_centralBinom_series`, `tsum_binomial_centralBinom`
* `Papers.arxiv_2410_22343.gammaChoose_nat_add_half_eq_of_ge`,
  `Papers.arxiv_2410_22343.gammaChoose_nat_add_half_eq_of_le`
* `Papers.arxiv_2410_22343.binomial_oddHarmonic_const_series`, `tsum_binomial_oddHarmonic_const`
* `Papers.arxiv_2410_22343.binomial_oddHarmonic_series_diff`
* `Papers.arxiv_2410_22343.binomial_oddHarmonic_series`, `tsum_binomial_oddHarmonic`
* `Papers.arxiv_2410_22343.oddHarmonic_div_succ_mul_two_mul_add_one_series`,
  `tsum_oddHarmonic_div_succ_mul_two_mul_add_one`
* `Papers.arxiv_2410_22343.inv_succ_mul_two_mul_add_one_sq_series`,
  `tsum_inv_succ_mul_two_mul_add_one_sq`
* `Papers.arxiv_2410_22343.oddHarmonic_sub_one_div_series_shift`,
  `oddHarmonic_sub_one_div_series`, `tsum_oddHarmonic_sub_one_div`

## Source correspondence

* `main.tex`:
  - `\eqref{eq.pm4exox}` (L413): `inv_centralBinom_sq_series`, `tsum_inv_centralBinom_sq`.
  - `\eqref{eq.gujh5lu}` (L416): `inv_odd_mul_succ_series`, `tsum_inv_odd_mul_succ`.
  - `\eqref{eq.giggzhv}` (L418–422, L176–177): `binomial_centralBinom_series`,
    `tsum_binomial_centralBinom`.
  - `\eqref{eq.ii21j6e}` (L453–460): `gammaChoose_nat_add_half_eq_of_ge`,
    `gammaChoose_nat_add_half_eq_of_le`.
  - `\eqref{eq.t7z1d41}` (L446–449): `binomial_oddHarmonic_const_series`,
    `tsum_binomial_oddHarmonic_const`.
  - Differentiated identity (L482–483): `binomial_oddHarmonic_series_diff`.
  - `\eqref{last_eq}` (L472–477, L181–184): `binomial_oddHarmonic_series`,
    `tsum_binomial_oddHarmonic`.
  - `h = 0` (L490, L494) & `h = 1` (L498): `oddHarmonic_div_succ_mul_two_mul_add_one_series`,
    `inv_succ_mul_two_mul_add_one_sq_series`, `oddHarmonic_sub_one_div_series_shift`,
    `oddHarmonic_sub_one_div_series`.

## Formalization Notes

* `\eqref{eq.giggzhv}` (`main.tex:418–422`, `176–177`) omits `-(1 / 2 : ℝ) < h.re` (diverging for
  `Re(h) ≤ -1 / 2`, e.g. `h = -9 / 4`), supplied in `binomial_centralBinom_series` and
  `binomial_oddHarmonic_series_diff`.
* Preview (`main.tex:183`) writes `O_{n - h}` inside `0 ≤ n ≤ h - 1`, whereas `\eqref{last_eq}`
  (`main.tex:475`) has `O_{h - n}`; `binomial_oddHarmonic_series` follows `main.tex:475`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22343

open Filter Finset PaperLib Set
open scoped Nat Real Topology

/-! ### Private Algebraic and Domain Helpers -/

private lemma succ_mul_choose_two_mul_succ (n : ℕ) :
    (n + 1) * (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
  have h1 := Nat.add_two_mul_catalan_succ n
  have h2 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h3 := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h2 h3
  rw [← h2, h1]; linear_combination 2 * (2 * n + 1) * h3

private lemma choose_two_mul_ne_zero (n : ℕ) : ((2 * n).choose n : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.centralBinom_eq_two_mul_choose n ▸ Nat.centralBinom_pos n).ne'

private lemma half_add_natCast_ne_zero (k : ℕ) : (1 / 2 : ℂ) + k ≠ 0 := by
  simpa using add_half_add_natCast_ne_zero_of_re_gt_neg_half (z := 0) (by norm_num) k

private lemma gamma_half : Complex.Gamma (1 / 2 : ℂ) = (Real.pi.sqrt : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
    Real.Gamma_one_half_eq]

private lemma pi_sqrt_sq : (Real.pi.sqrt : ℂ) ^ 2 = (Real.pi : ℂ) := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]

private lemma neg_one_pow_sq_c (k : ℕ) : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

private lemma gamma_nat_add_half (m : ℕ) :
    Complex.Gamma ((m : ℂ) + 1 / 2) =
      ((2 * m).choose m : ℂ) / (2 : ℂ) ^ (2 * m) * (m ! : ℂ) * (Real.pi.sqrt : ℂ) := by
  have hgc := gammaChoose_nat_sub_half m
  rw [Complex.gammaChoose_def, show (m : ℂ) - 1 / 2 + 1 = (m : ℂ) + 1 / 2 by ring,
    show (m : ℂ) - 1 / 2 - (m : ℂ) + 1 = 1 / 2 by ring, Complex.Gamma_nat_eq_factorial,
    gamma_half] at hgc
  have hpi : (Real.pi.sqrt : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m), hpi] at hgc ⊢
  linear_combination hgc

private lemma sin_pi_mul_ne_zero {h : ℂ} (hh : ∀ k : ℤ, h ≠ k) :
    Complex.sin (Real.pi * h) ≠ 0 := by
  intro h0; rw [Complex.sin_eq_zero_iff] at h0; rcases h0 with ⟨k, hk⟩
  exact hh k (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (by linear_combination hk))

private lemma nat_add_half_ne_int (h : ℕ) (k : ℤ) : (h : ℂ) + 1 / 2 ≠ k := by
  intro heq; have hre := congrArg Complex.re heq
  simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re,
    Complex.intCast_re] at hre
  have hint : (2 * (h : ℤ) + 1 : ℤ) = 2 * k := by
    exact_mod_cast (by linarith : 2 * (h : ℝ) + 1 = 2 * (k : ℝ))
  omega

private lemma sin_pi_nat_add_half (h : ℕ) :
    Complex.sin (Real.pi * ((h : ℂ) + 1 / 2)) = (-1 : ℂ) ^ h := by
  rw [show (Real.pi : ℂ) * ((h : ℂ) + 1 / 2) = ((Real.pi * ((h : ℝ) + 1 / 2) : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_sin,
    show Real.pi * ((h : ℝ) + 1 / 2) = (h : ℝ) * Real.pi + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
  push_cast; rfl

private lemma cos_pi_nat_add_half (h : ℕ) :
    Complex.cos (Real.pi * ((h : ℂ) + 1 / 2)) = 0 := by
  rw [show (Real.pi : ℂ) * ((h : ℂ) + 1 / 2) = ((Real.pi * ((h : ℝ) + 1 / 2) : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_cos,
    show Real.pi * ((h : ℝ) + 1 / 2) = (h : ℝ) * Real.pi + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
  simp

private lemma complex_genHarmonic_two_natCast (h : ℕ) :
    Complex.genHarmonic 2 (h : ℂ) = (Harmonic.genHarmonic h 2 : ℂ) := by
  rw [Complex.genHarmonic_natCast 2 h,
    show Harmonic.genHarmonic h 2 = Harmonic.genHarmonic h ((2 : ℕ) : ℝ) by norm_num,
    Harmonic.genHarmonic_natCast h 2, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by push_cast; rw [one_div, inv_pow]

private lemma neg_one_zpow_sub_eq_pow {n h : ℕ} (hn : n ≤ h) :
    (-1 : ℝ) ^ ((n : ℤ) - h) = (-1 : ℝ) ^ (h - n) := by
  rw [show ((n : ℤ) - h) = -((h - n : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]

private lemma Gamma_add_nat_eq_prod_mul_Gamma {w : ℂ} (hw : ∀ k : ℕ, w + k ≠ 0) (n : ℕ) :
    Complex.Gamma (w + n) = (∏ j ∈ Finset.range n, (w + j)) * Complex.Gamma w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ (hw n), ih, Finset.prod_range_succ]
    ring

private lemma binomial_centralBinom_term_eq {h : ℂ} (hh : ∀ k : ℤ, h ≠ k) (n : ℕ) :
    (2 : ℂ) ^ (2 * n) /
        (Complex.gammaChoose n h * ((2 * (n + 1)).choose (n + 1) : ℂ) * ((n : ℂ) + 1) ^ 2) =
      (Real.pi : ℂ) / (4 * Complex.sin (Real.pi * h)) *
        Complex.norlundDigammaTerm (1 / 2) h n := by
  have hneg_h : ∀ k : ℕ, -h + k ≠ 0 := fun k hk ↦ hh k (by linear_combination -hk)
  have hΓ_neg_h : Complex.Gamma (-h) ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hh k (by linear_combination -hk)
  have hprod_h : (-1 : ℂ) ^ n * ∏ j ∈ Finset.range (n + 1), (h - j) =
      -Complex.Gamma ((n : ℂ) - h + 1) / Complex.Gamma (-h) := by
    have hprod_eq : ∏ j ∈ Finset.range (n + 1), (-h + j) =
        (-1 : ℂ) ^ (n + 1) * ∏ j ∈ Finset.range (n + 1), (h - j) := by
      simp_rw [show ∀ j : ℕ, -h + (j : ℂ) = (-1 : ℂ) * (h - j) from fun j ↦ by ring,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hG := Gamma_add_nat_eq_prod_mul_Gamma hneg_h (n + 1)
    rw [show -h + ((n + 1 : ℕ) : ℂ) = (n : ℂ) - h + 1 by push_cast; ring, hprod_eq,
      pow_succ'] at hG
    field_simp [hΓ_neg_h]; rw [hG]; ring
  have hprod_half : ∏ j ∈ Finset.range (n + 1), ((1 / 2 : ℂ) + j) =
      (((n + 1)! : ℕ) : ℂ) * ((2 * (n + 1)).choose (n + 1) : ℂ) / (2 : ℂ) ^ (2 * (n + 1)) := by
    have hG := Gamma_add_nat_eq_prod_mul_Gamma half_add_natCast_ne_zero (n + 1)
    rw [show (1 / 2 : ℂ) + ((n + 1 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) + 1 / 2 by ring,
      gamma_nat_add_half (n + 1), gamma_half] at hG
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
      (by linear_combination hG.symm)
  set s : ℂ := Complex.sin (Real.pi * h)
  have hs : s ≠ 0 := sin_pi_mul_ne_zero hh
  have h0 : h ≠ 0 := by simpa using hh 0
  have href : Complex.Gamma (h + 1) * Complex.Gamma (-h) * s = -(Real.pi : ℂ) := by
    have hmul : Complex.Gamma h * Complex.Gamma (1 - h) * s = (Real.pi : ℂ) := by
      rw [show s = Complex.sin (Real.pi * h) by rfl, Complex.Gamma_mul_Gamma_one_sub h,
        div_mul_cancel₀ _ hs]
    have hneg_rec := Complex.Gamma_add_one (-h) (neg_ne_zero.mpr h0)
    rw [show -h + 1 = 1 - h by ring] at hneg_rec
    rw [Complex.Gamma_add_one h h0]
    linear_combination -hmul + Complex.Gamma h * s * hneg_rec
  have hfac_n1 : (((n + 1)! : ℕ) : ℂ) = ((n : ℂ) + 1) * (n ! : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpow2 : (2 : ℂ) ^ (2 * (n + 1)) = 4 * (2 : ℂ) ^ (2 * n) := by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; norm_num; ring
  rw [Complex.norlundDigammaTerm_def, hprod_h, hprod_half, hfac_n1, hpow2,
    div_eq_mul_inv, mul_inv, mul_inv, Complex.inv_gammaChoose_nat_eq_Gamma_div n h]
  field_simp [hs, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), hΓ_neg_h,
    choose_two_mul_ne_zero (n + 1), (by exact_mod_cast Nat.succ_ne_zero n : (n : ℂ) + 1 ≠ 0)]
  linear_combination Complex.Gamma ((n : ℂ) - h + 1) * href

/-! ### Section 3.1: `\eqref{eq.pm4exox}`, `\eqref{eq.gujh5lu}`, and `\eqref{eq.giggzhv}` -/

/-- **Equation `\eqref{eq.pm4exox}`** (`main.tex:413`):
`∑_{n=0}^∞ 2^(2n) / (choose(2(n + 1), n + 1) * (n + 1)^2) = π² / 8`. -/
theorem inv_centralBinom_sq_series :
    HasSum (fun n : ℕ ↦ (2 : ℝ) ^ (2 * n) /
        (((2 * (n + 1)).choose (n + 1) : ℝ) * ((n : ℝ) + 1) ^ 2))
      (Real.pi ^ 2 / 8) := by
  have hs := (Complex.hasSum_norlundTrigamma (z := (1 / 2 : ℂ)) (by norm_num)).mul_left (1 / 4 : ℂ)
  rw [Complex.polygamma_one_one_half] at hs
  have hs' : HasSum (fun n : ℕ ↦ (((2 : ℝ) ^ (2 * n) /
        (((2 * (n + 1)).choose (n + 1) : ℝ) * ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ))
      ((Real.pi ^ 2 / 8 : ℝ) : ℂ) := by
    rw [show ((Real.pi ^ 2 / 8 : ℝ) : ℂ) = (1 / 4 : ℂ) * ((Real.pi : ℂ) ^ 2 / 2) by
      push_cast; ring]
    refine hs.congr_fun fun n ↦ ?_
    rw [Complex.norlundTrigammaTerm_eq_inv_mul_gammaChoose half_add_natCast_ne_zero n,
      show (1 / 2 : ℂ) + (n : ℂ) = (n : ℂ) + 1 / 2 by ring, gammaChoose_nat_add_half n]
    set t : ℂ := 2 * (n : ℂ) + 1
    have ht : t ≠ 0 := by dsimp [t]; exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
    have hnat : ((n : ℂ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℂ) =
        2 * t * ((2 * n).choose n : ℂ) := by
      dsimp [t]; exact_mod_cast succ_mul_choose_two_mul_succ n
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast
    field_simp [choose_two_mul_ne_zero n, choose_two_mul_ne_zero (n + 1), hn1, ht]
    linear_combination -2 * hnat
  simpa only [Complex.ofReal_re] using Complex.hasSum_re hs'

/-- `tsum` form of **Equation `\eqref{eq.pm4exox}`** (`main.tex:413`). -/
theorem tsum_inv_centralBinom_sq :
    (∑' n : ℕ, (2 : ℝ) ^ (2 * n) /
        (((2 * (n + 1)).choose (n + 1) : ℝ) * ((n : ℝ) + 1) ^ 2)) = Real.pi ^ 2 / 8 :=
  inv_centralBinom_sq_series.tsum_eq

/-- **Equation `\eqref{eq.gujh5lu}`** (`main.tex:416`):
`∑_{n=0}^∞ 1 / ((2n + 1)(n + 1)) = 2 ln 2`. -/
theorem inv_odd_mul_succ_series :
    HasSum (fun n : ℕ ↦ 1 / ((2 * (n : ℝ) + 1) * ((n : ℝ) + 1))) (2 * Real.log 2) :=
  Harmonic.hasSum_one_div_nat_add_one_mul_two_mul_add_one.congr_fun fun n ↦ by rw [mul_comm]

/-- `tsum` form of **Equation `\eqref{eq.gujh5lu}`** (`main.tex:416`). -/
theorem tsum_inv_odd_mul_succ :
    (∑' n : ℕ, 1 / ((2 * (n : ℝ) + 1) * ((n : ℝ) + 1))) = 2 * Real.log 2 :=
  inv_odd_mul_succ_series.tsum_eq

/-- **Equation `\eqref{eq.giggzhv}`** (`main.tex:418–422` and `176–177`, with the convergence
condition `-(1 / 2 : ℝ) < h.re` and `∀ k : ℤ, h ≠ k`). -/
theorem binomial_centralBinom_series {h : ℂ} (hre : -(1 / 2 : ℝ) < h.re)
    (hh : ∀ k : ℤ, h ≠ k) :
    HasSum (fun n : ℕ ↦ (2 : ℂ) ^ (2 * n) /
        (Complex.gammaChoose n h * ((2 * (n + 1)).choose (n + 1) : ℂ) * ((n : ℂ) + 1) ^ 2))
      ((Real.pi : ℂ) / 4 *
        ((Complex.analyticHarmonic (h - 1 / 2) - Complex.analyticHarmonic (-1 / 2)) /
          Complex.sin (Real.pi * h))) := by
  have hre_pos : 0 < ((1 / 2 : ℂ) + h).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]; linarith
  have hs := (Complex.hasSum_norlundDigamma half_add_natCast_ne_zero hre_pos).mul_left
    ((Real.pi : ℂ) / (4 * Complex.sin (Real.pi * h)))
  rw [show (Real.pi : ℂ) / (4 * Complex.sin (Real.pi * h)) *
        (Complex.digamma (1 / 2 + h) - Complex.digamma (1 / 2)) =
      (Real.pi : ℂ) / 4 *
        ((Complex.analyticHarmonic (h - 1 / 2) - Complex.analyticHarmonic (-1 / 2)) /
          Complex.sin (Real.pi * h)) by
    rw [Complex.analyticHarmonic_def, Complex.analyticHarmonic_def,
      show h - 1 / 2 + 1 = 1 / 2 + h by ring, show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num]; ring]
    at hs
  exact hs.congr_fun fun n ↦ binomial_centralBinom_term_eq hh n

/-- `tsum` form of **Equation `\eqref{eq.giggzhv}`** (`main.tex:418–422`). -/
theorem tsum_binomial_centralBinom {h : ℂ} (hre : -(1 / 2 : ℝ) < h.re)
    (hh : ∀ k : ℤ, h ≠ k) :
    (∑' n : ℕ, (2 : ℂ) ^ (2 * n) /
        (Complex.gammaChoose n h * ((2 * (n + 1)).choose (n + 1) : ℂ) * ((n : ℂ) + 1) ^ 2)) =
      (Real.pi : ℂ) / 4 *
        ((Complex.analyticHarmonic (h - 1 / 2) - Complex.analyticHarmonic (-1 / 2)) /
          Complex.sin (Real.pi * h)) :=
  (binomial_centralBinom_series hre hh).tsum_eq

/-! ### Section 3.2: Half-Integer Binomials `\eqref{eq.ii21j6e}` and `\eqref{eq.t7z1d41}` -/

/-- **Equation `\eqref{eq.ii21j6e}`, part 1** (`main.tex:453–456`): `h ≤ n` case. -/
theorem gammaChoose_nat_add_half_eq_of_ge {n h : ℕ} (hn : h ≤ n) :
    Complex.gammaChoose (n : ℂ) ((h : ℂ) + 1 / 2) =
      (2 : ℂ) ^ (2 * n + 2) / ((Real.pi : ℂ) * ((h : ℂ) + 1)) *
        ((n.choose h : ℂ) * ((2 * (n - h)).choose (n - h) : ℂ)⁻¹ *
          ((2 * (h + 1)).choose (h + 1) : ℂ)⁻¹) := by
  have hΓnh : Complex.Gamma ((n : ℂ) - ((h : ℂ) + 1 / 2) + 1) =
      ((2 * (n - h)).choose (n - h) : ℂ) / (2 : ℂ) ^ (2 * (n - h)) *
        (((n - h)! : ℕ) : ℂ) * (Real.pi.sqrt : ℂ) := by
    rw [show (n : ℂ) - ((h : ℂ) + 1 / 2) + 1 = ((n - h : ℕ) : ℂ) + 1 / 2 by
      rw [Nat.cast_sub hn]; ring]
    exact gamma_nat_add_half (n - h)
  have hfac_rel : ((n.choose h : ℂ) * (h ! : ℂ) * ((n - h)! : ℂ)) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn
  have hfac_h1 : (((h + 1)! : ℕ) : ℂ) = ((h : ℂ) + 1) * (h ! : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpow : (2 : ℂ) ^ (2 * (h + 1)) * (2 : ℂ) ^ (2 * (n - h)) = (2 : ℂ) ^ (2 * n + 2) := by
    rw [← pow_add, show 2 * (h + 1) + 2 * (n - h) = 2 * n + 2 by omega]
  rw [Complex.gammaChoose_def, Complex.Gamma_nat_eq_factorial,
    show (h : ℂ) + 1 / 2 + 1 = ((h + 1 : ℕ) : ℂ) + 1 / 2 by push_cast; ring,
    gamma_nat_add_half (h + 1), hΓnh, hfac_h1]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    (by exact_mod_cast Nat.succ_ne_zero h : (h : ℂ) + 1 ≠ 0),
    choose_two_mul_ne_zero (h + 1), choose_two_mul_ne_zero (n - h),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - h)),
    pow_ne_zero (2 * (h + 1)) (two_ne_zero (α := ℂ)),
    pow_ne_zero (2 * (n - h)) (two_ne_zero (α := ℂ))]
  rw [pi_sqrt_sq, mul_assoc (n ! : ℂ), hpow, ← hfac_rel]; ring

/-- **Equation `\eqref{eq.ii21j6e}`, part 2** (`main.tex:453–459`): `n ≤ h` case. -/
theorem gammaChoose_nat_add_half_eq_of_le {n h : ℕ} (hn : n ≤ h) :
    Complex.gammaChoose (n : ℂ) ((h : ℂ) + 1 / 2) =
      (2 : ℂ) ^ (2 * n + 2) / ((Real.pi : ℂ) * ((h : ℂ) + 1)) *
        ((-1 : ℂ) ^ (h - n) * ((2 * (h - n)).choose (h - n) : ℂ) *
          (h.choose n : ℂ)⁻¹ * ((2 * (h + 1)).choose (h + 1) : ℂ)⁻¹) := by
  have hΓneg : Complex.Gamma ((n : ℂ) - ((h : ℂ) + 1 / 2) + 1) =
      (Real.pi.sqrt : ℂ) * ((-1 : ℂ) ^ (h - n) / (((h - n)! : ℕ) : ℂ)) *
        ((2 : ℂ) ^ (2 * (h - n)) / ((2 * (h - n)).choose (h - n) : ℂ)) := by
    rw [show (n : ℂ) - ((h : ℂ) + 1 / 2) + 1 = -((h - n : ℕ) : ℂ) + 1 / 2 by
      rw [Nat.cast_sub hn]; ring]
    exact gamma_neg_nat_sub_half (h - n)
  have hfac_rel : ((h.choose n : ℂ) * (n ! : ℂ) * ((h - n)! : ℂ)) = (h ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn
  have hfac_h1 : (((h + 1)! : ℕ) : ℂ) = ((h : ℂ) + 1) * (h ! : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpow : (2 : ℂ) ^ (2 * (h + 1)) = (2 : ℂ) ^ (2 * n + 2) * (2 : ℂ) ^ (2 * (h - n)) := by
    rw [← pow_add, show 2 * n + 2 + 2 * (h - n) = 2 * (h + 1) by omega]
  rw [Complex.gammaChoose_def, Complex.Gamma_nat_eq_factorial,
    show (h : ℂ) + 1 / 2 + 1 = ((h + 1 : ℕ) : ℂ) + 1 / 2 by push_cast; ring,
    gamma_nat_add_half (h + 1), hΓneg, hfac_h1]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    (by exact_mod_cast Nat.succ_ne_zero h : (h : ℂ) + 1 ≠ 0),
    choose_two_mul_ne_zero (h + 1), choose_two_mul_ne_zero (h - n),
    Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne',
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (h - n)),
    pow_ne_zero (2 * (h + 1)) (two_ne_zero (α := ℂ)),
    pow_ne_zero (2 * (h - n)) (two_ne_zero (α := ℂ))]
  rw [pi_sqrt_sq, neg_one_pow_sq_c, mul_assoc (n ! : ℂ), hpow, ← hfac_rel]; ring

private lemma term_at_add_half_of_ge {n h : ℕ} (hn : h ≤ n) :
    (2 : ℂ) ^ (2 * n) /
        (Complex.gammaChoose n ((h : ℂ) + 1 / 2) * ((2 * (n + 1)).choose (n + 1) : ℂ) *
          ((n : ℂ) + 1) ^ 2) =
      (Real.pi : ℂ) / 4 * (((h : ℂ) + 1) * ((2 * (h + 1)).choose (h + 1) : ℂ)) *
        (((2 * (n - h)).choose (n - h) : ℂ) /
          ((n.choose h : ℂ) * ((2 * (n + 1)).choose (n + 1) : ℂ) * ((n : ℂ) + 1) ^ 2)) := by
  rw [gammaChoose_nat_add_half_eq_of_ge hn, show (2 : ℂ) ^ (2 * n + 2) = 4 * (2 : ℂ) ^ (2 * n) by
    rw [pow_add]; norm_num; ring]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    (by exact_mod_cast Nat.succ_ne_zero h : (h : ℂ) + 1 ≠ 0),
    (by exact_mod_cast Nat.succ_ne_zero n : (n : ℂ) + 1 ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne',
    choose_two_mul_ne_zero (h + 1), choose_two_mul_ne_zero (n - h), choose_two_mul_ne_zero (n + 1)]

private lemma term_at_add_half_of_le {n h : ℕ} (hn : n ≤ h) :
    (2 : ℂ) ^ (2 * n) /
        (Complex.gammaChoose n ((h : ℂ) + 1 / 2) * ((2 * (n + 1)).choose (n + 1) : ℂ) *
          ((n : ℂ) + 1) ^ 2) =
      (Real.pi : ℂ) / 4 * (((h : ℂ) + 1) * ((2 * (h + 1)).choose (h + 1) : ℂ)) *
        ((-1 : ℂ) ^ (h - n) * (h.choose n : ℂ) /
          (((2 * (h - n)).choose (h - n) : ℂ) * ((2 * (n + 1)).choose (n + 1) : ℂ) *
            ((n : ℂ) + 1) ^ 2)) := by
  rw [gammaChoose_nat_add_half_eq_of_le hn, show (2 : ℂ) ^ (2 * n + 2) = 4 * (2 : ℂ) ^ (2 * n) by
    rw [pow_add]; norm_num; ring]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    (by exact_mod_cast Nat.succ_ne_zero h : (h : ℂ) + 1 ≠ 0),
    (by exact_mod_cast Nat.succ_ne_zero n : (n : ℂ) + 1 ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne',
    choose_two_mul_ne_zero (h + 1), choose_two_mul_ne_zero (h - n), choose_two_mul_ne_zero (n + 1)]
  rw [neg_one_pow_sq_c]

/-- **Equation `\eqref{eq.t7z1d41}`** (`main.tex:446–449`): for every `h : ℕ`,
`∑_{n=h}^∞ choose(2(n - h), n - h) / (choose(n, h) * choose(2(n + 1), n + 1) * (n + 1)^2)`
`= (-1)^h (H_h + 2 ln 2) / ((h + 1) choose(2(h + 1), h + 1)) - ∑_{n=0}^{h-1} ...`. -/
theorem binomial_oddHarmonic_const_series (h : ℕ) :
    HasSum (fun m : ℕ ↦ ((2 * m).choose m : ℝ) /
        (((m + h).choose h : ℝ) * ((2 * (m + h + 1)).choose (m + h + 1) : ℝ) *
          ((m + h : ℝ) + 1) ^ 2))
      ((-1 : ℝ) ^ h * ((_root_.harmonic h : ℝ) + 2 * Real.log 2) /
          (((h : ℝ) + 1) * ((2 * (h + 1)).choose (h + 1) : ℝ)) -
        ∑ n ∈ Finset.range h, (-1 : ℝ) ^ ((n : ℤ) - h) * (h.choose n : ℝ) /
          (((2 * (h - n)).choose (h - n) : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ) *
            ((n : ℝ) + 1) ^ 2)) := by
  have hre : -(1 / 2 : ℝ) < ((h : ℂ) + 1 / 2).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re]
    linarith [Nat.cast_nonneg (α := ℝ) h]
  have hs := binomial_centralBinom_series hre (nat_add_half_ne_int h)
  rw [show (h : ℂ) + 1 / 2 - 1 / 2 = (h : ℂ) by ring, Complex.analyticHarmonic_natCast,
    harmonic_neg_half, sin_pi_nat_add_half] at hs
  let C : ℂ := (Real.pi : ℂ) / 4 * (((h : ℂ) + 1) * ((2 * (h + 1)).choose (h + 1) : ℂ))
  have hC : C ≠ 0 := mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (by norm_num)) (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero h)
      (choose_two_mul_ne_zero (h + 1)))
  let a : ℕ → ℝ := fun m ↦ ((2 * m).choose m : ℝ) /
    (((m + h).choose h : ℝ) * ((2 * (m + h + 1)).choose (m + h + 1) : ℝ) *
      ((m + h : ℝ) + 1) ^ 2)
  let b : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ ((n : ℤ) - h) * (h.choose n : ℝ) /
    (((2 * (h - n)).choose (h - n) : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ) *
      ((n : ℝ) + 1) ^ 2)
  have hs_shift := (((hasSum_nat_add_iff' h).mpr hs).mul_left C⁻¹).congr_fun
    (g := fun m : ℕ ↦ (a m : ℂ)) fun m ↦ by
      have hm_eq := term_at_add_half_of_ge (show h ≤ m + h by omega)
      rw [Nat.add_sub_cancel] at hm_eq
      rw [hm_eq, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]; dsimp [a]; push_cast; rfl
  have hsum_eq : ∑ n ∈ Finset.range h, (2 : ℂ) ^ (2 * n) /
        (Complex.gammaChoose n ((h : ℂ) + 1 / 2) * ((2 * (n + 1)).choose (n + 1) : ℂ) *
          ((n : ℂ) + 1) ^ 2) =
      C * ∑ n ∈ Finset.range h, (b n : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [term_at_add_half_of_le (Finset.mem_range.mp hn).le]
    dsimp [b]; rw [neg_one_zpow_sub_eq_pow (Finset.mem_range.mp hn).le]; push_cast; rfl
  have hfirst : C⁻¹ * ((Real.pi : ℂ) / 4 *
        (((_root_.harmonic h : ℂ) - -2 * (Real.log 2 : ℂ)) / (-1 : ℂ) ^ h)) =
      (-1 : ℂ) ^ h * ((_root_.harmonic h : ℂ) + 2 * (Real.log 2 : ℂ)) /
        (((h : ℂ) + 1) * ((2 * (h + 1)).choose (h + 1) : ℂ)) := by
    dsimp [C]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      (by exact_mod_cast Nat.succ_ne_zero h : (h : ℂ) + 1 ≠ 0),
      choose_two_mul_ne_zero (h + 1), (pow_ne_zero h (by norm_num) : (-1 : ℂ) ^ h ≠ 0)]
    rw [neg_one_pow_sq_c]; ring
  convert Complex.hasSum_re hs_shift using 1
  refine Eq.trans (Complex.ofReal_re _).symm (congrArg Complex.re ?_)
  rw [hsum_eq, mul_sub, inv_mul_cancel_left₀ hC, hfirst, ← Complex.ofReal_sum]
  dsimp [b]; push_cast; rfl

/-- `tsum` form of **Equation `\eqref{eq.t7z1d41}`** (`main.tex:446–449`). -/
theorem tsum_binomial_oddHarmonic_const (h : ℕ) :
    (∑' m : ℕ, ((2 * m).choose m : ℝ) /
        (((m + h).choose h : ℝ) * ((2 * (m + h + 1)).choose (m + h + 1) : ℝ) *
          ((m + h : ℝ) + 1) ^ 2)) =
      (-1 : ℝ) ^ h * ((_root_.harmonic h : ℝ) + 2 * Real.log 2) /
          (((h : ℝ) + 1) * ((2 * (h + 1)).choose (h + 1) : ℝ)) -
        ∑ n ∈ Finset.range h, (-1 : ℝ) ^ ((n : ℤ) - h) * (h.choose n : ℝ) /
          (((2 * (h - n)).choose (h - n) : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ) *
            ((n : ℝ) + 1) ^ 2) :=
  (binomial_oddHarmonic_const_series h).tsum_eq

/-! ### Section 3.3: Differentiated Series (`main.tex:482–483`) and `\eqref{last_eq}` -/

/-- Complex `h`-derivative of `\eqref{eq.giggzhv}` (`main.tex:482–483`), for `-(1 / 2 : ℝ) < h.re`
and `∀ k : ℤ, h ≠ k`. -/
theorem binomial_oddHarmonic_series_diff {h : ℂ} (hre : -(1 / 2 : ℝ) < h.re)
    (hh : ∀ k : ℤ, h ≠ k) :
    HasSum
      (fun n : ℕ ↦
        (2 : ℂ) ^ (2 * n) * (Complex.analyticHarmonic (n - h) - Complex.analyticHarmonic h) /
          (Complex.gammaChoose n h * ((2 * (n + 1)).choose (n + 1) : ℂ) * ((n : ℂ) + 1) ^ 2))
      ((Real.pi : ℂ) ^ 2 * Complex.cos (Real.pi * h) / (4 * Complex.sin (Real.pi * h) ^ 2) *
          (Complex.analyticHarmonic (h - 1 / 2) - Complex.analyticHarmonic (-1 / 2)) -
        (Real.pi : ℂ) / (4 * Complex.sin (Real.pi * h)) *
          (riemannZeta 2 - Complex.genHarmonic 2 (h - 1 / 2))) := by
  have hre_pos : 0 < ((1 / 2 : ℂ) + h).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]; linarith
  have hd := Complex.hasSum_deriv_norlundDigamma_right half_add_natCast_ne_zero hre_pos
    fun k ↦ hh k
  have hs := Complex.hasSum_norlundDigamma half_add_natCast_ne_zero hre_pos
  have hcot_eq : Complex.analyticHarmonic (-h - 1) =
      Complex.analyticHarmonic h + Real.pi * Complex.cot (Real.pi * h) := by
    have href := Complex.analyticHarmonic_one_sub_neg (z := h + 1) fun k hk ↦
      hh (k - 1) (by push_cast; linear_combination hk)
    have hcot : Complex.cot (Real.pi * (h + 1)) = Complex.cot (Real.pi * h) := by
      rw [Complex.cot, Complex.cot, show (Real.pi : ℂ) * (h + 1) = Real.pi * h + Real.pi by ring,
        Complex.cos_add_pi, Complex.sin_add_pi]; ring
    rwa [show -(h + 1) = -h - 1 by ring, show h + 1 - 1 = h by ring, hcot] at href
  have hcomb := ((hs.mul_left ((Real.pi : ℂ) * Complex.cot (Real.pi * h))).sub hd).mul_left
    ((Real.pi : ℂ) / (4 * Complex.sin (Real.pi * h)))
  have hpoly : Complex.polygamma 1 (1 / 2 + h) =
      riemannZeta 2 - Complex.genHarmonic 2 (h - 1 / 2) := by
    rw [show (2 : ℕ) = 0 + 2 by omega, Complex.genHarmonic_def]
    simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, neg_one_mul,
      Nat.cast_ofNat, show h - 1 / 2 + 1 = 1 / 2 + h by ring]; ring
  convert hcomb using 1
  · ext n; rw [hcot_eq]
    have hsub : (Real.pi : ℂ) * Complex.cot (Real.pi * h) *
          Complex.norlundDigammaTerm (1 / 2) h n -
        Complex.norlundDigammaTerm (1 / 2) h n *
          (Complex.analyticHarmonic h + Real.pi * Complex.cot (Real.pi * h) -
            Complex.analyticHarmonic ((n : ℂ) - h)) =
        Complex.norlundDigammaTerm (1 / 2) h n *
          (Complex.analyticHarmonic ((n : ℂ) - h) - Complex.analyticHarmonic h) := by ring
    rw [hsub, ← mul_assoc, ← binomial_centralBinom_term_eq hh n]; ring
  · rw [hpoly, Complex.analyticHarmonic_def, Complex.analyticHarmonic_def,
      show h - 1 / 2 + 1 = 1 / 2 + h by ring, show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num,
      Complex.cot]
    set s : ℂ := Complex.sin (Real.pi * h)
    have hs_ne : s ≠ 0 := sin_pi_mul_ne_zero hh
    field_simp [hs_ne]; ring

private lemma harmonic_nat_sub_add_half_of_le {n h : ℕ} (hn : n ≤ h) :
    Complex.analyticHarmonic ((n : ℂ) - ((h : ℂ) + 1 / 2)) -
        Complex.analyticHarmonic ((h : ℂ) + 1 / 2) =
      2 * ((Harmonic.oddHarmonic (h - n) 1 : ℂ) - (Harmonic.oddHarmonic (h + 1) 1 : ℂ)) := by
  have hrefl := Complex.analyticHarmonic_one_sub_neg (z := ((h - n : ℕ) : ℂ) + 1 / 2)
    (nat_add_half_ne_int (h - n))
  have hcot0 : Complex.cot (Real.pi * (((h - n : ℕ) : ℂ) + 1 / 2)) = 0 := by
    rw [Complex.cot, cos_pi_nat_add_half, zero_div]
  rw [show -(((h - n : ℕ) : ℂ) + 1 / 2) = (n : ℂ) - ((h : ℂ) + 1 / 2) by
      rw [Nat.cast_sub hn]; ring,
    show (((h - n : ℕ) : ℂ) + 1 / 2) - 1 = ((h - n : ℕ) : ℂ) - 1 / 2 by ring,
    hcot0, mul_zero, add_zero] at hrefl
  rw [hrefl, harmonic_nat_sub_half (h - n),
    show (h : ℂ) + 1 / 2 = ((h + 1 : ℕ) : ℂ) - 1 / 2 by push_cast; ring,
    harmonic_nat_sub_half (h + 1)]; ring

/-- **Equation `\eqref{last_eq}`** (`main.tex:472–477`, also L181–184):
for every `h : ℕ`, expresses `∑_{n=h}^∞ choose(2(n-h), n-h) O_{n-h} / ...` in terms of
`ζ(2) - H_h^(2)`, `(H_h + 2 ln 2) O_{h+1}`, and the finite `Finset.range h` sum with `O_{h-n}`. -/
theorem binomial_oddHarmonic_series (h : ℕ) :
    HasSum (fun m : ℕ ↦ ((2 * m).choose m : ℝ) * Harmonic.oddHarmonic m 1 /
        (((m + h).choose h : ℝ) * ((2 * (m + h + 1)).choose (m + h + 1) : ℝ) *
          ((m + h : ℝ) + 1) ^ 2))
      (-(-1 : ℝ) ^ h * ((riemannZeta 2).re - Harmonic.genHarmonic h 2) /
          (2 * ((h : ℝ) + 1) * ((2 * (h + 1)).choose (h + 1) : ℝ)) +
        (-1 : ℝ) ^ h * ((_root_.harmonic h : ℝ) + 2 * Real.log 2) *
          Harmonic.oddHarmonic (h + 1) 1 /
          (((h : ℝ) + 1) * ((2 * (h + 1)).choose (h + 1) : ℝ)) -
        ∑ n ∈ Finset.range h, (-1 : ℝ) ^ ((n : ℤ) - h) * (h.choose n : ℝ) *
          Harmonic.oddHarmonic (h - n) 1 /
          (((2 * (h - n)).choose (h - n) : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ) *
            ((n : ℝ) + 1) ^ 2)) := by
  have hre : -(1 / 2 : ℝ) < ((h : ℂ) + 1 / 2).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re]
    linarith [Nat.cast_nonneg (α := ℝ) h]
  have hd := binomial_oddHarmonic_series_diff hre (nat_add_half_ne_int h)
  rw [show (Real.pi : ℂ) ^ 2 * Complex.cos (Real.pi * ((h : ℂ) + 1 / 2)) /
          (4 * Complex.sin (Real.pi * ((h : ℂ) + 1 / 2)) ^ 2) *
          (Complex.analyticHarmonic ((h : ℂ) + 1 / 2 - 1 / 2) - Complex.analyticHarmonic (-1 / 2)) -
        (Real.pi : ℂ) / (4 * Complex.sin (Real.pi * ((h : ℂ) + 1 / 2))) *
          (riemannZeta 2 - Complex.genHarmonic 2 ((h : ℂ) + 1 / 2 - 1 / 2)) =
      -(Real.pi : ℂ) / 4 * (-1 : ℂ) ^ h *
        (((riemannZeta 2).re : ℂ) - (Harmonic.genHarmonic h 2 : ℂ)) by
    rw [cos_pi_nat_add_half, sin_pi_nat_add_half,
      show (h : ℂ) + 1 / 2 - 1 / 2 = (h : ℂ) by ring, complex_genHarmonic_two_natCast]
    conv_lhs => rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
      ← Harmonic.coe_re_riemannZeta_nat (by decide : 2 ≤ 2), show ((2 : ℕ) : ℂ) = 2 by norm_num]
    simp only [mul_zero, zero_div, zero_mul, zero_sub]
    field_simp [(pow_ne_zero h (by norm_num) : (-1 : ℂ) ^ h ≠ 0)]
    rw [neg_one_pow_sq_c]; ring] at hd
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh1 : (h : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero h
  let D : ℂ := (Real.pi : ℂ) / 2 * (((h : ℂ) + 1) * ((2 * (h + 1)).choose (h + 1) : ℂ))
  have hD : D ≠ 0 := mul_ne_zero (div_ne_zero hpi (by norm_num))
    (mul_ne_zero hh1 (choose_two_mul_ne_zero (h + 1)))
  let a : ℕ → ℝ := fun m ↦ ((2 * m).choose m : ℝ) /
    (((m + h).choose h : ℝ) * ((2 * (m + h + 1)).choose (m + h + 1) : ℝ) *
      ((m + h : ℝ) + 1) ^ 2)
  let b : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ ((n : ℤ) - h) * (h.choose n : ℝ) /
    (((2 * (h - n)).choose (h - n) : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ) *
      ((n : ℝ) + 1) ^ 2)
  let F : ℝ := -(-1 : ℝ) ^ h * ((riemannZeta 2).re - Harmonic.genHarmonic h 2) /
    (2 * ((h : ℝ) + 1) * ((2 * (h + 1)).choose (h + 1) : ℝ))
  let S : ℝ := ∑ n ∈ Finset.range h,
    b n * (Harmonic.oddHarmonic (h - n) 1 - Harmonic.oddHarmonic (h + 1) 1)
  have hd_shift : HasSum
      (fun m : ℕ ↦ ((a m * (Harmonic.oddHarmonic m 1 - Harmonic.oddHarmonic (h + 1) 1) :
        ℝ) : ℂ)) ((F - S : ℝ) : ℂ) := by
    have hsum_eq : ∑ n ∈ Finset.range h, (2 : ℂ) ^ (2 * n) *
            (Complex.analyticHarmonic (n - ((h : ℂ) + 1 / 2)) -
              Complex.analyticHarmonic ((h : ℂ) + 1 / 2)) /
          (Complex.gammaChoose n ((h : ℂ) + 1 / 2) * ((2 * (n + 1)).choose (n + 1) : ℂ) *
            ((n : ℂ) + 1) ^ 2) = D * (S : ℂ) := by
      dsimp [S]; rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_le : n ≤ h := (Finset.mem_range.mp hn).le
      rw [mul_div_right_comm, term_at_add_half_of_le hn_le, harmonic_nat_sub_add_half_of_le hn_le]
      dsimp [b]; rw [neg_one_zpow_sub_eq_pow hn_le]; dsimp [D]; push_cast; ring
    have hfirst : D⁻¹ * (-(Real.pi : ℂ) / 4 * (-1 : ℂ) ^ h *
          (((riemannZeta 2).re : ℂ) - (Harmonic.genHarmonic h 2 : ℂ))) = (F : ℂ) := by
      dsimp [D, F]; push_cast; field_simp [hpi, hh1, choose_two_mul_ne_zero (h + 1)]; ring
    convert ((hasSum_nat_add_iff' h).mpr hd).mul_left D⁻¹ using 1
    · ext m
      have hm_eq := term_at_add_half_of_ge (show h ≤ m + h by omega)
      rw [Nat.add_sub_cancel] at hm_eq
      have hharm : Complex.analyticHarmonic (((m + h : ℕ) : ℂ) - ((h : ℂ) + 1 / 2)) -
            Complex.analyticHarmonic ((h : ℂ) + 1 / 2) =
          2 * ((Harmonic.oddHarmonic m 1 : ℂ) - (Harmonic.oddHarmonic (h + 1) 1 : ℂ)) := by
        rw [show ((m + h : ℕ) : ℂ) - ((h : ℂ) + 1 / 2) = (m : ℂ) - 1 / 2 by push_cast; ring,
          show (h : ℂ) + 1 / 2 = ((h + 1 : ℕ) : ℂ) - 1 / 2 by push_cast; ring,
          harmonic_nat_sub_half m, harmonic_nat_sub_half (h + 1)]; ring
      rw [mul_div_right_comm, hm_eq, hharm]
      dsimp [a, D]; push_cast; field_simp [hpi, hh1, choose_two_mul_ne_zero (h + 1)]; ring
    · rw [hsum_eq, mul_sub, inv_mul_cancel_left₀ hD, hfirst, Complex.ofReal_sub]
  have hd_re : HasSum
      (fun m : ℕ ↦ a m * (Harmonic.oddHarmonic m 1 - Harmonic.oddHarmonic (h + 1) 1)) (F - S) := by
    simpa only [Complex.ofReal_re] using Complex.hasSum_re hd_shift
  have hconst := (binomial_oddHarmonic_const_series h).mul_right (Harmonic.oddHarmonic (h + 1) 1)
  have hsum_split : S + (∑ n ∈ Finset.range h, b n) * Harmonic.oddHarmonic (h + 1) 1 =
      ∑ n ∈ Finset.range h, (-1 : ℝ) ^ ((n : ℤ) - h) * (h.choose n : ℝ) *
        Harmonic.oddHarmonic (h - n) 1 /
        (((2 * (h - n)).choose (h - n) : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ) *
          ((n : ℝ) + 1) ^ 2) := by
    dsimp [S]; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by dsimp [b]; ring
  convert hd_re.add hconst using 1
  · ext m; dsimp [a]; ring
  · dsimp [F]; rw [sub_mul, ← hsum_split]; ring

/-- `tsum` form of **Equation `\eqref{last_eq}`** (`main.tex:472–477`). -/
theorem tsum_binomial_oddHarmonic (h : ℕ) :
    (∑' m : ℕ, ((2 * m).choose m : ℝ) * Harmonic.oddHarmonic m 1 /
        (((m + h).choose h : ℝ) * ((2 * (m + h + 1)).choose (m + h + 1) : ℝ) *
          ((m + h : ℝ) + 1) ^ 2)) =
      -(-1 : ℝ) ^ h * ((riemannZeta 2).re - Harmonic.genHarmonic h 2) /
          (2 * ((h : ℝ) + 1) * ((2 * (h + 1)).choose (h + 1) : ℝ)) +
        (-1 : ℝ) ^ h * ((_root_.harmonic h : ℝ) + 2 * Real.log 2) *
          Harmonic.oddHarmonic (h + 1) 1 /
          (((h : ℝ) + 1) * ((2 * (h + 1)).choose (h + 1) : ℝ)) -
        ∑ n ∈ Finset.range h, (-1 : ℝ) ^ ((n : ℤ) - h) * (h.choose n : ℝ) *
          Harmonic.oddHarmonic (h - n) 1 /
          (((2 * (h - n)).choose (h - n) : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ) *
            ((n : ℝ) + 1) ^ 2) :=
  (binomial_oddHarmonic_series h).tsum_eq

/-! ### Section 3.4: Specializations at `h = 0` (`main.tex:490, 494`) and `h = 1` (`498`) -/

/-- Specialization of `\eqref{last_eq}` at `h = 0` (`main.tex:490`):
`∑_{n=0}^∞ O_n / ((n + 1)(2n + 1)) = -π² / 12 + 2 ln 2`. -/
theorem oddHarmonic_div_succ_mul_two_mul_add_one_series :
    HasSum (fun n : ℕ ↦ Harmonic.oddHarmonic n 1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1)))
      (-(Real.pi ^ 2 / 12) + 2 * Real.log 2) := by
  convert (binomial_oddHarmonic_series 0).mul_left 2 using 1
  · ext n
    have hnat : ((n : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
      exact_mod_cast succ_mul_choose_two_mul_succ n
    have hcb1 : ((2 * (n + 1)).choose (n + 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.centralBinom_eq_two_mul_choose (n + 1) ▸
        Nat.centralBinom_pos (n + 1)).ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero]
    rw [mul_div_assoc',
      div_eq_div_iff (mul_ne_zero hn1 h2n1) (mul_ne_zero hcb1 (pow_ne_zero 2 hn1))]
    linear_combination Harmonic.oddHarmonic n 1 * ((n : ℝ) + 1) * hnat
  · simp only [pow_zero, zero_add, harmonic_zero, Rat.cast_zero, Harmonic.genHarmonic_zero_left,
      sub_zero, Harmonic.oddHarmonic_one_left, Finset.range_zero, Finset.sum_empty,
      Harmonic.riemannZeta_two_re, Nat.cast_zero]
    norm_num [Nat.choose]; ring

/-- `tsum` form of `main.tex:490`: `∑_{n=0}^∞ O_n / ((n + 1)(2n + 1)) = -π² / 12 + 2 ln 2`. -/
theorem tsum_oddHarmonic_div_succ_mul_two_mul_add_one :
    (∑' n : ℕ, Harmonic.oddHarmonic n 1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1))) =
      -(Real.pi ^ 2 / 12) + 2 * Real.log 2 :=
  oddHarmonic_div_succ_mul_two_mul_add_one_series.tsum_eq

/-- Consequence of `main.tex:490` and `\eqref{eq.nruaw64}` (`main.tex:494`):
`∑_{n=0}^∞ 1 / ((n + 1)(2n + 1)^2) = π² / 4 - 2 ln 2`. -/
theorem inv_succ_mul_two_mul_add_one_sq_series :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ 2))
      (Real.pi ^ 2 / 4 - 2 * Real.log 2) := by
  have h1 : ∑ j ∈ Finset.Icc (2 : ℕ) 1, (-1 : ℝ) ^ 2 * (2 : ℝ) ^ (1 - j) *
      ((1 + 2 - 1 - j).choose (2 - 1) : ℝ) * (riemannZeta (j : ℂ)).re = 0 := by
    rw [Finset.Icc_eq_empty_of_lt (by decide : 1 < 2), Finset.sum_empty]
  have h2 : ∑ i ∈ Finset.Icc (2 : ℕ) 2, (-1 : ℝ) ^ (2 - i) * (2 : ℝ) ^ 1 *
      ((1 + 2 - 1 - i).choose (1 - 1) : ℝ) * (1 - 1 / (2 : ℝ) ^ i) *
      (riemannZeta (i : ℂ)).re = Real.pi ^ 2 / 4 := by
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_ofNat, Harmonic.riemannZeta_two_re]
    norm_num [Nat.choose]; ring
  convert Harmonic.hasSum_one_div_pow_mul_two_mul_add_one_pow
      (r := 1) (s := 2) (le_refl 1) (by decide : 1 ≤ 2) using 1
  · ext n; rw [pow_one]
  · rw [h1, h2]; norm_num [Nat.choose]; ring

/-- `tsum` form of `main.tex:494`: `∑_{n=0}^∞ 1 / ((n + 1)(2n + 1)^2) = π² / 4 - 2 ln 2`. -/
theorem tsum_inv_succ_mul_two_mul_add_one_sq :
    (∑' n : ℕ, 1 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ 2)) =
      Real.pi ^ 2 / 4 - 2 * Real.log 2 :=
  inv_succ_mul_two_mul_add_one_sq_series.tsum_eq

/-- Specialization of `\eqref{last_eq}` at `h = 1` (`main.tex:498`, shifted `n = m + 1` form):
`∑_{m=0}^∞ O_m / ((m + 2)(2m + 3)(2m + 1)) = π² / 36 - 8 / 9 * ln 2 + 7 / 18`. -/
theorem oddHarmonic_sub_one_div_series_shift :
    HasSum (fun m : ℕ ↦ Harmonic.oddHarmonic m 1 /
        (((m : ℝ) + 2) * (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 1)))
      (Real.pi ^ 2 / 36 - 8 / 9 * Real.log 2 + 7 / 18) := by
  have hodd2 : Harmonic.oddHarmonic 2 1 = 4 / 3 := by
    rw [Harmonic.oddHarmonic_succ, Harmonic.oddHarmonic_one_left, Real.rpow_neg_one]; norm_num
  have hharm1 : _root_.harmonic 1 = 1 := by simp [harmonic_succ, harmonic_zero]
  convert (binomial_oddHarmonic_series 1).mul_left 4 using 1
  · ext m
    have hnat1 : ((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ) =
        2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
      exact_mod_cast succ_mul_choose_two_mul_succ m
    have hnat2 : ((m : ℝ) + 2) * ((2 * (m + 2)).choose (m + 2) : ℝ) =
        2 * (2 * (m : ℝ) + 3) * ((2 * (m + 1)).choose (m + 1) : ℝ) := by
      have hc : (((m + 1 + 1 : ℕ) : ℝ) * ((2 * (m + 1 + 1)).choose (m + 1 + 1) : ℝ)) =
          (2 * (2 * (m + 1 : ℕ) + 1) : ℕ) * ((2 * (m + 1)).choose (m + 1) : ℝ) := by
        exact_mod_cast succ_mul_choose_two_mul_succ (m + 1)
      push_cast at hc; linarith
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    have h2m3 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
    have hcb2 : ((2 * (m + 2)).choose (m + 2) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.centralBinom_eq_two_mul_choose (m + 2) ▸
        Nat.centralBinom_pos (m + 2)).ne'
    have hden : ((m + 1).choose 1 : ℝ) * ((2 * (m + 1 + 1)).choose (m + 1 + 1) : ℝ) *
          ((m : ℝ) + 2) ^ 2 =
        4 * ((m : ℝ) + 2) * (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
      rw [Nat.choose_one_right, show m + 1 + 1 = m + 2 by omega]; push_cast
      rw [show (m : ℝ) + 2 = (m : ℝ) + 1 + 1 by ring]
      linear_combination ((m : ℝ) + 1) * ((m : ℝ) + 1 + 1) * hnat2 +
        2 * ((m : ℝ) + 1 + 1) * (2 * (m : ℝ) + 3) * hnat1
    rw [Nat.cast_one, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
    have hden_ne : ((m + 1).choose 1 : ℝ) * ((2 * (m + 1 + 1)).choose (m + 1 + 1) : ℝ) *
        ((m : ℝ) + 2) ^ 2 ≠ 0 := by
      rw [Nat.choose_one_right, show m + 1 + 1 = m + 2 by omega]
      exact mul_ne_zero (mul_ne_zero (by positivity) hcb2) (pow_ne_zero 2 hm2)
    rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero (mul_ne_zero hm2 h2m3) h2m1) hden_ne, hden]
    ring
  · simp only [pow_one, Nat.cast_one, Harmonic.riemannZeta_two_re, Harmonic.genHarmonic_one_left,
      hharm1, Rat.cast_one, hodd2, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
      zero_sub, zpow_neg, zpow_one, inv_neg, inv_one, Nat.choose_zero_right, Nat.sub_zero,
      Harmonic.oddHarmonic_one_left, zero_add, mul_one, one_pow]
    norm_num [Nat.choose]; ring

/-- Specialization of `\eqref{last_eq}` at `h = 1` (`main.tex:498`, `n : ℕ` form where `n = 0`
vanishes):
`∑_{n=0}^∞ O_{n - 1} / ((n + 1)(2n + 1)(2n - 1)) = π² / 36 - 8 / 9 * ln 2 + 7 / 18`. -/
theorem oddHarmonic_sub_one_div_series :
    HasSum (fun n : ℕ ↦ Harmonic.oddHarmonic (n - 1) 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) - 1)))
      (Real.pi ^ 2 / 36 - 8 / 9 * Real.log 2 + 7 / 18) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.zero_sub, Harmonic.oddHarmonic_zero_left, zero_div, sub_zero]
  refine oddHarmonic_sub_one_div_series_shift.congr_fun fun m ↦ ?_
  rw [Nat.add_sub_cancel]; push_cast; congr 1; ring

/-- `tsum` form of `main.tex:498`:
`∑_{n=0}^∞ O_{n - 1} / ((n + 1)(2n + 1)(2n - 1)) = π² / 36 - 8 / 9 * ln 2 + 7 / 18`. -/
theorem tsum_oddHarmonic_sub_one_div :
    (∑' n : ℕ, Harmonic.oddHarmonic (n - 1) 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) - 1))) =
      Real.pi ^ 2 / 36 - 8 / 9 * Real.log 2 + 7 / 18 :=
  oddHarmonic_sub_one_div_series.tsum_eq

end Papers.arxiv_2410_22343
