module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janani Sundaresan, "Optimal Communication
   Complexity of Chained Index", arXiv:2404.07026, https://arxiv.org/abs/2404.07026. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.Entropy.Fano
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Optimal Communication Complexity of Chained Index

This module formalizes Section 2 (`prelim.tex`) of Janani Sundaresan,
*Optimal Communication Complexity of Chained Index* (`arXiv:2404.07026`), together with the
supporting binary entropy, Stirling binomial approximation, finite Shannon entropy, Fano's
inequality, and Kraft–Gibbs prefix-code bounds used throughout the lower-bound proofs.

## Main definitions

* `Papers.arxiv_2404_07026.binEntropyBits`: the base-2 binary entropy function `H₂(x)`.
* `Papers.arxiv_2404_07026.condEntropyOnEvent`: Shannon entropy conditioned on a positive-mass
  event (`def:entropy`).
* `Papers.arxiv_2404_07026.AreIndep`: independence of the two coordinates of a joint `PMF`.

## Main results

* `Papers.arxiv_2404_07026.choose_bounds_stirling_sharp`,
  `Papers.arxiv_2404_07026.choose_bounds_stirling`: two-sided Stirling / MacWilliams–Sloane
  bounds on binomial coefficients (`fact:binom-lower-bound`, correcting the `n` vs. `p` typo in the
  numerator of `prelim.tex:22`).
* `Papers.arxiv_2404_07026.entropy_bounds`,
  `Papers.arxiv_2404_07026.condEntropy_le_entropy`,
  `Papers.arxiv_2404_07026.condEntropy_eq_entropy_iff_indep`,
  `Papers.arxiv_2404_07026.entropy_chain_rule`,
  `Papers.arxiv_2404_07026.entropy_subadditive`: the four entropy identities and inequalities of
  `fact:en-mi-facts` (with equality characterization for conditioning).
* `Papers.arxiv_2404_07026.fano_binary`: Fano's inequality for binary random variables
  (`prop:fanos`).
* `Papers.arxiv_2404_07026.entropy_le_expect_len_of_kraft`: Kraft–Gibbs entropy bound for
  prefix-free codes / binary protocol trees.
-/

public section

namespace Papers.arxiv_2404_07026

open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Binary entropy in bits -/

/-- Binary entropy in bits: `H₂(x) = (-x log x - (1 - x) log (1 - x)) / log 2`. -/
noncomputable def binEntropyBits (x : ℝ) : ℝ :=
  Real.binEntropy x / Real.log 2

/-- Conversion between binary entropy in bits and natural-logarithm binary entropy. -/
theorem binEntropyBits_mul_log_two (x : ℝ) :
    binEntropyBits x * Real.log 2 = Real.binEntropy x :=
  div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne'

@[simp] theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits]

@[simp] theorem binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits]

theorem binEntropyBits_half : binEntropyBits (1 / 2) = 1 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [binEntropyBits, one_div, Real.binEntropy_two_inv, div_self hlog]

theorem binEntropyBits_one_sub (x : ℝ) : binEntropyBits (1 - x) = binEntropyBits x := by
  simp [binEntropyBits]

theorem binEntropyBits_half_add (θ : ℝ) :
    binEntropyBits (1 / 2 + θ) = binEntropyBits (1 / 2 - θ) := by
  rw [binEntropyBits, binEntropyBits, one_div, Real.binEntropy_two_inv_add]

theorem binEntropyBits_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binEntropyBits x :=
  div_nonneg (Real.binEntropy_nonneg hx0 hx1) (Real.log_nonneg one_le_two)

theorem binEntropyBits_le_one (x : ℝ) : binEntropyBits x ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).mpr Real.binEntropy_le_log_two

theorem binEntropyBits_monoOn : MonotoneOn binEntropyBits (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx' : x ∈ Set.Icc (0 : ℝ) 2⁻¹ := by simpa [one_div] using hx
  have hy' : y ∈ Set.Icc (0 : ℝ) 2⁻¹ := by simpa [one_div] using hy
  exact div_le_div_of_nonneg_right (Real.binEntropy_strictMonoOn.monotoneOn hx' hy' hxy) hlog.le

theorem binEntropyBits_antiOn : AntitoneOn binEntropyBits (Set.Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx' : x ∈ Set.Icc (2⁻¹ : ℝ) 1 := by simpa [one_div] using hx
  have hy' : y ∈ Set.Icc (2⁻¹ : ℝ) 1 := by simpa [one_div] using hy
  exact div_le_div_of_nonneg_right (Real.binEntropy_strictAntiOn.antitoneOn hx' hy' hxy) hlog.le

theorem entropy_bool_eq_binEntropyBits (q : PMF Bool) :
    entropy q = binEntropyBits (q true).toReal :=
  entropy_bool q

/-- `H₂(1 / 3) ≤ 24 / 25` (used in `clm:entropy-low`). -/
theorem binEntropyBits_one_third_le : binEntropyBits (1 / 3) ≤ 24 / 25 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
  have hlog3 : Real.log 3 < (8 / 5 : ℝ) * Real.log 2 := by
    have h1 := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hbin : Real.binEntropy (1 / 3) = Real.log 3 - (2 / 3 : ℝ) * Real.log 2 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    have h1 : (1 - (1 / 3 : ℝ)) = 2 / 3 := by norm_num
    rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one]
    ring
  rw [binEntropyBits, div_le_iff₀ hlog2, hbin]
  linarith

theorem binEntropyBits_two_thirds_le : binEntropyBits (2 / 3) ≤ 24 / 25 := by
  rw [← binEntropyBits_one_sub (2 / 3)]
  norm_num
  exact binEntropyBits_one_third_le

/-- `2 ^ (p * H₂(q / p)) = p ^ p / (q ^ q * (p - q) ^ (p - q))` for `0 < q < p`. -/
theorem two_rpow_mul_binEntropyBits_eq {p q : ℕ} (hq0 : 0 < q) (hqp : q < p) :
    (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p)) =
      (p : ℝ) ^ p / ((q : ℝ) ^ q * ((p - q : ℕ) : ℝ) ^ (p - q)) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (hq0.trans hqp)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq0
  have hpq_nat : 0 < p - q := Nat.sub_pos_of_lt hqp
  have hpq_pos : (0 : ℝ) < (p - q : ℕ) := by exact_mod_cast hpq_nat
  have hsub : 1 - (q : ℝ) / p = ((p - q : ℕ) : ℝ) / p := by
    rw [Nat.cast_sub hqp.le]
    field_simp
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [Real.rpow_def_of_pos two_pos, binEntropyBits]
  have hexp : Real.log 2 * ((p : ℝ) * (Real.binEntropy ((q : ℝ) / p) / Real.log 2)) =
      Real.log ((p : ℝ) ^ p / ((q : ℝ) ^ q * ((p - q : ℕ) : ℝ) ^ (p - q))) := by
    have hcancel : Real.log 2 * ((p : ℝ) * (Real.binEntropy ((q : ℝ) / p) / Real.log 2)) =
        (p : ℝ) * Real.binEntropy ((q : ℝ) / p) := by
      field_simp
    rw [hcancel, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      hsub, Real.log_div hq_pos.ne' hp_pos.ne', Real.log_div hpq_pos.ne' hp_pos.ne',
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    have hcast : ((p - q : ℕ) : ℝ) = (p : ℝ) - (q : ℝ) := Nat.cast_sub hqp.le
    rw [hcast]
    field_simp
    ring
  rw [hexp, Real.exp_log (by positivity)]

/-! ### Fact 2.1: Stirling / MacWilliams–Sloane binomial coefficient bounds -/

private theorem stirlingSeq_two_eq :
    Stirling.stirlingSeq 2 = Real.exp 1 ^ 2 / 4 := by
  rw [Stirling.stirlingSeq]
  have hsqrt : Real.sqrt (2 * (2 : ℕ)) = 2 := by
    rw [show (2 : ℝ) * (2 : ℕ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num [Nat.factorial]
  field_simp
  rw [← Real.exp_nat_mul]
  norm_num
  ring

private theorem stirlingSeq_two_sq_le :
    Stirling.stirlingSeq 2 ^ 2 ≤ 2 * Real.sqrt Real.pi := by
  rw [stirlingSeq_two_eq]
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpi : (3.14 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d4
  have h1 : (Real.exp 1 ^ 2 / 4) ^ 2 < 3.43 := by
    have he2 : Real.exp 1 ^ 2 < 2.72 ^ 2 := by nlinarith [Real.exp_pos 1]
    have he4 : (Real.exp 1 ^ 2) ^ 2 < (2.72 ^ 2) ^ 2 := by nlinarith [sq_nonneg (Real.exp 1)]
    nlinarith
  have h2 : (3.43 : ℝ) ≤ 2 * Real.sqrt Real.pi := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.43)]
    have h4 : (2 : ℝ) * Real.sqrt Real.pi = Real.sqrt (4 * Real.pi) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

private theorem choose_eq_stirling_ratio {p q : ℕ} (hq0 : 0 < q) (hqp : q < p) :
    (p.choose q : ℝ) =
      (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p)) *
        Real.sqrt ((p : ℝ) / (2 * (q : ℝ) * ((p - q : ℕ) : ℝ))) *
        (Stirling.stirlingSeq p / (Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q))) := by
  have hp0 : 0 < p := hq0.trans hqp
  have hpq0 : 0 < p - q := Nat.sub_pos_of_lt hqp
  have hchoose : (p.choose q : ℝ) = (Nat.factorial p : ℝ) /
      ((Nat.factorial q : ℝ) * (Nat.factorial (p - q) : ℝ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial hqp.le
    have h' : (p.choose q : ℝ) * ((Nat.factorial q : ℝ) * (Nat.factorial (p - q) : ℝ)) =
        (Nat.factorial p : ℝ) := by
      exact_mod_cast (by simpa [mul_assoc] using h)
    exact eq_div_of_mul_eq (by positivity) h'
  have hst (n : ℕ) (hn : 0 < n) :
      (Nat.factorial n : ℝ) =
        Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀]
    positivity
  rw [hchoose, hst p hp0, hst q hq0, hst (p - q) hpq0, two_rpow_mul_binEntropyBits_eq hq0 hqp]
  have hexp_cancel :
      ((p : ℝ) / Real.exp 1) ^ p /
        (((q : ℝ) / Real.exp 1) ^ q * (((p - q : ℕ) : ℝ) / Real.exp 1) ^ (p - q)) =
      (p : ℝ) ^ p / ((q : ℝ) ^ q * ((p - q : ℕ) : ℝ) ^ (p - q)) := by
    rw [div_pow, div_pow, div_pow]
    have hadd : Real.exp 1 ^ q * Real.exp 1 ^ (p - q) = Real.exp 1 ^ p := by
      rw [← pow_add, Nat.add_sub_cancel' hqp.le]
    field_simp
    exact hadd
  have hsqrt_eq :
      Real.sqrt (2 * (p : ℝ)) / (Real.sqrt (2 * (q : ℝ)) * Real.sqrt (2 * ((p - q : ℕ) : ℝ))) =
        Real.sqrt ((p : ℝ) / (2 * (q : ℝ) * ((p - q : ℕ) : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  calc
    Stirling.stirlingSeq p * (Real.sqrt (2 * (p : ℝ)) * ((p : ℝ) / Real.exp 1) ^ p) /
        (Stirling.stirlingSeq q * (Real.sqrt (2 * (q : ℝ)) * ((q : ℝ) / Real.exp 1) ^ q) *
          (Stirling.stirlingSeq (p - q) *
            (Real.sqrt (2 * ((p - q : ℕ) : ℝ)) * (((p - q : ℕ) : ℝ) / Real.exp 1) ^ (p - q))))
      = (((p : ℝ) / Real.exp 1) ^ p /
          (((q : ℝ) / Real.exp 1) ^ q * (((p - q : ℕ) : ℝ) / Real.exp 1) ^ (p - q))) *
        (Real.sqrt (2 * (p : ℝ)) / (Real.sqrt (2 * (q : ℝ)) * Real.sqrt (2 * ((p - q : ℕ) : ℝ)))) *
        (Stirling.stirlingSeq p / (Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q))) := by
          ring
    _ = _ := by rw [hexp_cancel, hsqrt_eq]

private theorem choose_one_lower_bound {p : ℕ} (hp : 2 ≤ p) :
    (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((1 : ℝ) / p)) *
      Real.sqrt ((p : ℝ) / (8 * (1 : ℝ) * ((p - 1 : ℕ) : ℝ))) ≤ (p.choose 1 : ℝ) := by
  have h1p : 1 < p := Nat.lt_of_lt_of_le one_lt_two hp
  have htwo := two_rpow_mul_binEntropyBits_eq (p := p) (q := 1) one_pos h1p
  norm_num at htwo
  rw [one_div, htwo, Nat.choose_one_right, mul_one]
  by_cases hp2 : p = 2
  · subst hp2
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hp3 : 3 ≤ p := by omega
  set m : ℕ := p - 1 with hm_def
  have hm2 : 2 ≤ m := by omega
  have hp_eq : (p : ℝ) = (m : ℝ) + 1 := by
    rw [hm_def, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    ring
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hstep := Stirling.log_stirlingSeq_sdiff_le m
  have hsdiff : Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + 1)) =
      ((m : ℝ) + 1 / 2) * Real.log (((m : ℝ) + 1) / (m : ℝ)) - 1 := by
    rw [Stirling.log_stirlingSeq_formula m, Stirling.log_stirlingSeq_formula (m + 1)]
    have hm1 : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
    rw [hm1, Nat.cast_mul]
    push_cast
    rw [Real.log_mul hm1_pos.ne' (by positivity : (Nat.factorial m : ℝ) ≠ 0),
      Real.log_div hm_pos.ne' (Real.exp_pos 1).ne',
      Real.log_div hm1_pos.ne' (Real.exp_pos 1).ne',
      Real.log_div hm1_pos.ne' hm_pos.ne',
      Real.log_mul (by norm_num) hm_pos.ne',
      Real.log_mul (by norm_num) hm1_pos.ne',
      Real.log_exp]
    ring
  have hlog_ub : ((m : ℝ) + 1 / 2) * Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤ 73 / 72 := by
    have hfrac : (1 : ℝ) / (12 * (m : ℝ) * ((m : ℝ) + 1)) ≤ 1 / 72 := by
      have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      nlinarith
    linarith
  have h73 : (73 / 72 : ℝ) ≤ Real.log (Real.sqrt 8) := by
    rw [Real.log_sqrt (by norm_num), le_div_iff₀ (by norm_num)]
    have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [h8]
    have hlog2_lb : (0.693 : ℝ) < Real.log 2 := by
      have he : Real.exp (0.693 : ℝ) < 2 := by
        have h := Real.exp_bound (x := (0.693 : ℝ)) (n := 5) (by norm_num) (by norm_num)
        rw [abs_le] at h
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      rwa [← Real.exp_lt_exp, Real.exp_log two_pos]
    linarith
  have hpow_le : (((m : ℝ) + 1) / (m : ℝ)) ^ ((m : ℝ) + 1 / 2) ≤ Real.sqrt 8 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow (by positivity)]
    linarith
  have h1 : (p : ℝ) ^ p / (m : ℝ) ^ m * Real.sqrt ((p : ℝ) / (8 * (m : ℝ))) =
      (p : ℝ) * ((((m : ℝ) + 1) / (m : ℝ)) ^ ((m : ℝ) + 1 / 2) / Real.sqrt 8) := by
    have hpm : p = m + 1 := by omega
    rw [hp_eq]
    have hdiv : ((m : ℝ) + 1) ^ p / (m : ℝ) ^ m =
        ((m : ℝ) + 1) * (((m : ℝ) + 1) / (m : ℝ)) ^ m := by
      rw [hpm, pow_succ', div_pow]
      ring
    rw [hdiv, Real.rpow_add (by positivity), Real.rpow_natCast,
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul (by norm_num)]
    field_simp
  rw [h1]
  have hrat : (((m : ℝ) + 1) / (m : ℝ)) ^ ((m : ℝ) + 1 / 2) / Real.sqrt 8 ≤ 1 :=
    (div_le_one (by positivity)).mpr hpow_le
  nlinarith

/-- Sharp MacWilliams–Sloane binomial bounds (`fact:binom-lower-bound`, sharper `8` lower bound
used in `lb.tex:334`): for all `1 ≤ q ≤ p - 1`,
`2^(p H₂(q/p)) √(p / (8 q (p - q))) ≤ C(p, q) ≤ 2^(p H₂(q/p)) √(p / (2 π q (p - q)))`. -/
theorem choose_bounds_stirling_sharp {p q : ℕ} (hq0 : 1 ≤ q) (hqp : q ≤ p - 1) :
    (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p)) *
        Real.sqrt ((p : ℝ) / (8 * (q : ℝ) * ((p - q : ℕ) : ℝ))) ≤ (p.choose q : ℝ) ∧
      (p.choose q : ℝ) ≤
        (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p)) *
          Real.sqrt ((p : ℝ) / (2 * Real.pi * (q : ℝ) * ((p - q : ℕ) : ℝ))) := by
  have hqp_lt : q < p := by omega
  have hp2 : 2 ≤ p := by omega
  have hpq0 : 0 < p - q := Nat.sub_pos_of_lt hqp_lt
  constructor
  · by_cases hq1 : q = 1
    · subst hq1
      simpa using choose_one_lower_bound hp2
    · by_cases hpq1 : p - q = 1
      · have hsym : p.choose q = p.choose 1 := by
          rw [← Nat.choose_symm hqp_lt.le, hpq1]
        have hbin : binEntropyBits ((q : ℝ) / p) = binEntropyBits ((1 : ℝ) / p) := by
          rw [← binEntropyBits_one_sub]
          congr 1
          have hcast : (q : ℝ) = (p : ℝ) - 1 := by
            have : q = p - 1 := by omega
            rw [this, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          rw [hcast]
          field_simp
          ring
        rw [hsym, hbin, hpq1, Nat.cast_one]
        have hq_eq : (q : ℝ) = ((p - 1 : ℕ) : ℝ) := by
          congr 1; omega
        rw [hq_eq]
        convert choose_one_lower_bound hp2 using 2
        ring_nf
      · have hq2 : 2 ≤ q := by omega
        have hpq2 : 2 ≤ p - q := by omega
        rw [choose_eq_stirling_ratio hq0 hqp_lt]
        have hsp : Real.sqrt Real.pi ≤ Stirling.stirlingSeq p :=
          Stirling.sqrt_pi_le_stirlingSeq (by omega)
        have hsq : Stirling.stirlingSeq q ≤ Stirling.stirlingSeq 2 := by
          have := Stirling.stirlingSeq'_antitone (a := 1) (b := q - 1) (by omega)
          simpa [Nat.sub_add_cancel hq0] using this
        have hspq : Stirling.stirlingSeq (p - q) ≤ Stirling.stirlingSeq 2 := by
          have := Stirling.stirlingSeq'_antitone (a := 1) (b := p - q - 1) (by omega)
          simpa [Nat.sub_add_cancel hpq0] using this
        have hsq_pos : 0 < Stirling.stirlingSeq q := by
          simpa [Nat.sub_add_cancel hq0] using Stirling.stirlingSeq'_pos (q - 1)
        have hspq_pos : 0 < Stirling.stirlingSeq (p - q) := by
          simpa [Nat.sub_add_cancel hpq0] using Stirling.stirlingSeq'_pos (p - q - 1)
        have hprod_le : Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q) ≤
            2 * Real.sqrt Real.pi := by
          calc
            Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q)
              ≤ Stirling.stirlingSeq 2 * Stirling.stirlingSeq 2 :=
                mul_le_mul hsq hspq hspq_pos.le (by linarith)
            _ = Stirling.stirlingSeq 2 ^ 2 := (sq _).symm
            _ ≤ 2 * Real.sqrt Real.pi := stirlingSeq_two_sq_le
        have hratio : (1 / 2 : ℝ) ≤
            Stirling.stirlingSeq p / (Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q)) := by
          rw [div_le_div_iff₀ two_pos (mul_pos hsq_pos hspq_pos)]
          linarith
        have hsqrt : Real.sqrt ((p : ℝ) / (8 * (q : ℝ) * ((p - q : ℕ) : ℝ))) =
            Real.sqrt ((p : ℝ) / (2 * (q : ℝ) * ((p - q : ℕ) : ℝ))) * (1 / 2) := by
          have hden : 8 * (q : ℝ) * ((p - q : ℕ) : ℝ) =
              (2 * (q : ℝ) * ((p - q : ℕ) : ℝ)) * 4 := by ring
          rw [hden, ← div_div, Real.sqrt_div (by positivity),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          ring
        rw [hsqrt]
        simp only [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg _))
          (Real.rpow_nonneg two_pos.le _)
  · rw [choose_eq_stirling_ratio hq0 hqp_lt]
    have hsp_le : Stirling.stirlingSeq p ≤ Stirling.stirlingSeq q := by
      have := Stirling.stirlingSeq'_antitone (a := q - 1) (b := p - 1) (by omega)
      simpa [Nat.sub_add_cancel hq0, Nat.sub_add_cancel (hq0.trans hqp_lt.le)] using this
    have hspq_ge : Real.sqrt Real.pi ≤ Stirling.stirlingSeq (p - q) :=
      Stirling.sqrt_pi_le_stirlingSeq hpq0.ne'
    have hsq_pos : 0 < Stirling.stirlingSeq q := by
      simpa [Nat.sub_add_cancel hq0] using Stirling.stirlingSeq'_pos (q - 1)
    have hspq_pos : 0 < Stirling.stirlingSeq (p - q) := by
      simpa [Nat.sub_add_cancel hpq0] using Stirling.stirlingSeq'_pos (p - q - 1)
    have hratio :
        Stirling.stirlingSeq p / (Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q)) ≤
          1 / Real.sqrt Real.pi := by
      rw [div_le_div_iff₀ (mul_pos hsq_pos hspq_pos) (by positivity)]
      have hmul := mul_le_mul hsp_le hspq_ge (Real.sqrt_nonneg _) hsq_pos.le
      linarith
    have hsqrt : Real.sqrt ((p : ℝ) / (2 * Real.pi * (q : ℝ) * ((p - q : ℕ) : ℝ))) =
        Real.sqrt ((p : ℝ) / (2 * (q : ℝ) * ((p - q : ℕ) : ℝ))) * (1 / Real.sqrt Real.pi) := by
      rw [show (2 * Real.pi * (q : ℝ) * ((p - q : ℕ) : ℝ)) =
            (2 * (q : ℝ) * ((p - q : ℕ) : ℝ)) * Real.pi by ring,
        ← div_div, Real.sqrt_div (by positivity)]
      ring
    rw [hsqrt]
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg _))
      (Real.rpow_nonneg two_pos.le _)

/-- **Fact 2.1** (`fact:binom-lower-bound`, `prelim.tex:19-24`, with `n` corrected to `p`):
for `p ≥ 1` and `1 ≤ q ≤ p - 1`,
`2^(p H₂(q/p)) √(p / (8 π q (p - q))) ≤ C(p, q) ≤ 2^(p H₂(q/p)) √(p / (2 π q (p - q)))`. -/
theorem choose_bounds_stirling {p q : ℕ} (hq0 : 1 ≤ q) (hqp : q ≤ p - 1) :
    (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p)) *
        Real.sqrt ((p : ℝ) / (8 * Real.pi * (q : ℝ) * ((p - q : ℕ) : ℝ))) ≤ (p.choose q : ℝ) ∧
      (p.choose q : ℝ) ≤
        (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p)) *
          Real.sqrt ((p : ℝ) / (2 * Real.pi * (q : ℝ) * ((p - q : ℕ) : ℝ))) := by
  have ⟨hlb, hub⟩ := choose_bounds_stirling_sharp hq0 hqp
  refine ⟨le_trans ?_ hlb, hub⟩
  have hpi : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.pi_gt_d4.le
  have hpq0 : 0 < p - q := by omega
  have hden_pos : (0 : ℝ) < 8 * (q : ℝ) * ((p - q : ℕ) : ℝ) := by positivity
  have h1 : 8 * (q : ℝ) * ((p - q : ℕ) : ℝ) ≤ 8 * Real.pi * (q : ℝ) * ((p - q : ℕ) : ℝ) := by
    nlinarith
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (Nat.cast_nonneg p) hden_pos h1))
    (Real.rpow_nonneg two_pos.le _)

/-- Upper bound on the central binomial coefficient (used in `index-ub.tex:44` and
`clm:anti-conc-bin`): for all `t ≥ 2`, `C(t, t / 2) ≤ 2^t * √(2 / (π * t))`. -/
theorem choose_middle_le_sqrt_two_div_pi {t : ℕ} (ht : 2 ≤ t) :
    (t.choose (t / 2) : ℝ) ≤ (2 : ℝ) ^ t * Real.sqrt (2 / (Real.pi * (t : ℝ))) := by
  have hq0 : 1 ≤ t / 2 := by omega
  have hqp : t / 2 ≤ t - 1 := by omega
  have hub := (choose_bounds_stirling_sharp hq0 hqp).2
  have hH : binEntropyBits ((t / 2 : ℕ) / (t : ℝ)) ≤ 1 := binEntropyBits_le_one _
  have hpow : (2 : ℝ) ^ ((t : ℝ) * binEntropyBits ((t / 2 : ℕ) / (t : ℝ))) ≤ (2 : ℝ) ^ t := by
    calc
      (2 : ℝ) ^ ((t : ℝ) * binEntropyBits ((t / 2 : ℕ) / (t : ℝ)))
        ≤ (2 : ℝ) ^ ((t : ℝ) * 1) := by
          gcongr; norm_num
      _ = (2 : ℝ) ^ t := by rw [mul_one, Real.rpow_natCast]
  rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have hdiv : (2 * m) / 2 = m := Nat.mul_div_cancel_left m two_pos
    have hsub : 2 * m - m = m := by omega
    rw [hdiv, hsub] at hub
    rw [hdiv]
    refine hub.trans ?_
    have hsq : Real.sqrt ((2 * m : ℕ) / (2 * Real.pi * (m : ℝ) * (m : ℝ))) =
        Real.sqrt (2 / (Real.pi * (2 * m : ℕ))) := by
      congr 1
      push_cast
      field_simp
    rw [hsq]
    exact mul_le_mul_of_nonneg_right (by simpa [hdiv] using hpow) (Real.sqrt_nonneg _)
  · -- For odd `t = 2m + 1`, `C(2m+1, m) = C(2m+2, m+1) / 2`.
    have hm : 1 ≤ m := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    have hmid : (2 * m + 1).choose m * 2 = (2 * m + 2).choose (m + 1) := by
      have h1 := Nat.choose_succ_succ (2 * m + 1) m
      have h2 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
        congr 1; omega
      linarith
    have hq0' : 1 ≤ m + 1 := by omega
    have hqp' : m + 1 ≤ (2 * m + 2) - 1 := by omega
    have hub' := (choose_bounds_stirling_sharp hq0' hqp').2
    have hsub' : 2 * m + 2 - (m + 1) = m + 1 := by omega
    have hH' : binEntropyBits (((m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ)) = 1 := by
      have : ((m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ) = 1 / 2 := by
        push_cast; field_simp
      rw [this, binEntropyBits_half]
    rw [hsub', hH', mul_one, Real.rpow_natCast] at hub'
    rw [hdiv]
    have hcast : ((2 * m + 1).choose m : ℝ) = ((2 * m + 2).choose (m + 1) : ℝ) / 2 := by
      have : ((2 * m + 1).choose m : ℝ) * 2 = ((2 * m + 2).choose (m + 1) : ℝ) := by
        exact_mod_cast hmid
      linarith
    rw [hcast]
    have hpow2 : (2 : ℝ) ^ (2 * m + 2) / 2 = (2 : ℝ) ^ (2 * m + 1) := by
      rw [pow_succ]; ring
    calc
      ((2 * m + 2).choose (m + 1) : ℝ) / 2
        ≤ (2 : ℝ) ^ (2 * m + 2) *
            Real.sqrt (((2 * m + 2 : ℕ) : ℝ) /
              (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) / 2 := by
            gcongr
      _ = (2 : ℝ) ^ (2 * m + 1) * Real.sqrt (2 / (Real.pi * ((2 * m + 2 : ℕ) : ℝ))) := by
            rw [mul_div_right_comm, hpow2]
            congr 2
            push_cast
            field_simp
      _ ≤ (2 : ℝ) ^ (2 * m + 1) * Real.sqrt (2 / (Real.pi * ((2 * m + 1 : ℕ) : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ (2 * m + 1))
                Real.pi_pos.le)

theorem choose_middle_le_two_pow_div_sqrt {t : ℕ} (ht : 1 ≤ t) :
    (t.choose (t / 2) : ℝ) ≤ (2 : ℝ) ^ t / Real.sqrt t := by
  by_cases ht1 : t = 1
  · subst ht1; norm_num
  have ht2 : 2 ≤ t := by omega
  refine (choose_middle_le_sqrt_two_div_pi ht2).trans ?_
  rw [show (2 : ℝ) ^ t / Real.sqrt t = (2 : ℝ) ^ t * (Real.sqrt t)⁻¹ by rw [div_eq_mul_inv]]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.sqrt_div (by norm_num), Real.sqrt_mul Real.pi_pos.le,
    div_le_iff₀ (by positivity)]
  have h1 : Real.sqrt 2 ≤ Real.sqrt Real.pi :=
    Real.sqrt_le_sqrt (le_trans (by norm_num) Real.pi_gt_d4.le)
  have h2 : (Real.sqrt t)⁻¹ * (Real.sqrt Real.pi * Real.sqrt t) = Real.sqrt Real.pi := by
    field_simp
  linarith

/-! ### Definition 2.3 & Fact 2.4: Entropy, conditional entropy, chain rule, subadditivity -/

/-- Shannon entropy of `X` conditioned on a positive-probability event `E` (`def:entropy`). -/
noncomputable def condEntropyOnEvent {α : Type*} [Finite α] (p : PMF α) (E : Set α)
    (hE : ∃ a ∈ E, a ∈ p.support) : ℝ :=
  entropy (p.filter E hE)

/-- Two random variables with joint law `joint : PMF (α × β)` are independent when the joint mass
factors as the product of its marginals. -/
def AreIndep {α β : Type*} (joint : PMF (α × β)) : Prop :=
  ∀ a b, joint (a, b) = (joint.map Prod.fst) a * (joint.map Prod.snd) b

theorem areIndep_iff {α β : Type*} {joint : PMF (α × β)} :
    AreIndep joint ↔ ∀ a b, joint (a, b) = (joint.map Prod.fst) a * (joint.map Prod.snd) b :=
  Iff.rfl

/-- **Fact 2.4(1)** (`fact:en-mi-facts`, `part:entropy-bounds`):
`0 ≤ H(X) ≤ log₂ |α|` (and `H(X) ≤ log₂ |supp(X)|`). -/
theorem entropy_bounds {α : Type*} [Fintype α] (p : PMF α) :
    0 ≤ entropy p ∧ entropy p ≤ Real.logb 2 (Fintype.card α) :=
  ⟨entropy_nonneg p, entropy_le_log_card p⟩

/-- `H(X) ≤ log₂ |S|` whenever the support of `p` is contained in a `Finset S`. -/
theorem entropy_le_log_card_of_support_subset {α : Type*} [Finite α] (p : PMF α)
    {S : Finset α} (hS : ∀ a ∈ p.support, a ∈ S) :
    entropy p ≤ Real.logb 2 S.card := by
  classical
  let := Fintype.ofFinite α
  let q : PMF S := PMF.ofFintype (fun s => p s.1) (by
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun a => p a)]
    have hsum : ∑ a ∈ S, p a = ∑ a : α, p a := by
      refine Finset.sum_subset (Finset.subset_univ S) fun a _ ha => ?_
      exact (PMF.apply_eq_zero_iff p a).mpr fun hsupp => ha (hS a hsupp)
    have htsum : (∑ a : α, p a) = ∑' a : α, p a := (tsum_fintype _).symm
    rw [hsum, htsum, p.tsum_coe])
  have hmap : q.map Subtype.val = p := by
    ext a
    rw [PMF.map_apply, tsum_fintype]
    by_cases ha : a ∈ S
    · rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp [q]
      · intro s _ hs
        simp [show a ≠ s.1 from fun h => hs (Subtype.ext h.symm)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · exact ((PMF.apply_eq_zero_iff p a).mpr fun hsupp => ha (hS a hsupp)).symm
      · intro s _
        simp [show a ≠ s.1 from fun h => ha (h ▸ s.2)]
  rw [← Fintype.card_coe S, ← hmap, entropy_map_of_injective q Subtype.val_injective]
  exact entropy_le_log_card q

/-- Conditioning reduces entropy: `H(X | Y) ≤ H(X)` (`fact:en-mi-facts`,
`part:cond-reduce-entropy`, inequality direction). -/
theorem condEntropy_le_entropy {α β : Type*} [Finite α] [Finite β] (joint : PMF (β × α)) :
    conditionalEntropy joint ≤ entropy (joint.map Prod.snd) := by
  let := Fintype.ofFinite β
  rw [conditionalEntropy_eq_sum]
  have hbind : (joint.map Prod.fst).bind (conditionalSnd joint) = joint.map Prod.snd := by
    have h := congrArg (PMF.map Prod.snd) (bind_conditionalSnd joint)
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def,
      show (fun x : α => x) = id from rfl, PMF.map_id] at h
    exact h
  rw [← hbind]
  exact sum_mul_entropy_le_entropy_bind (joint.map Prod.fst) (conditionalSnd joint)

/-- **Fact 2.4(2)** (`fact:en-mi-facts`, `part:cond-reduce-entropy`):
`H(X | Y) ≤ H(X)`, with equality iff `X` and `Y` are independent. -/
theorem condEntropy_eq_entropy_iff_indep {α β : Type*} [Finite α] [Finite β]
    (joint : PMF (β × α)) :
    conditionalEntropy joint = entropy (joint.map Prod.snd) ↔ AreIndep joint := by
  classical
  let := Fintype.ofFinite β
  let := Fintype.ofFinite α
  set pY := joint.map Prod.fst with hpY
  set pX := joint.map Prod.snd with hpX
  constructor
  · intro heq
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    -- Write `(H(X) - H(X | Y)) * log 2` as KL divergence `∑ p(y, x) log(p(y, x) / (pY(y) pX(x)))`.
    have hdiff : (entropy pX - conditionalEntropy joint) * Real.log 2 =
        ∑ pair : β × α,
          if (joint pair).toReal = 0 then 0
          else (joint pair).toReal *
            Real.log ((joint pair).toReal / ((pY pair.1).toReal * (pX pair.2).toReal)) := by
      have hH : entropy pX * Real.log 2 = ∑ x : α, Real.negMulLog (pX x).toReal := by
        rw [entropy_eq_sum, div_mul_cancel₀ _ hlog2.ne']
      have hHC : conditionalEntropy joint * Real.log 2 =
          ∑ y : β, (pY y).toReal * ∑ x : α, Real.negMulLog (conditionalSnd joint y x).toReal := by
        rw [conditionalEntropy_eq_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [entropy_eq_sum, mul_div_assoc', div_mul_cancel₀ _ hlog2.ne']
      rw [sub_mul, hH, hHC]
      have hXsum : ∑ x : α, Real.negMulLog (pX x).toReal =
          ∑ pair : β × α, -(joint pair).toReal * Real.log (pX pair.2).toReal := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hmx : ∑ y : β, (joint (y, x)).toReal = (pX x).toReal := by
          have h := map_apply_toReal joint Prod.snd x
          rw [hpX, h, Fintype.sum_prod_type_right, Finset.sum_eq_single x]
          · simp
          · intro x' _ hx'
            exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx']
          · intro hx; exact (hx (Finset.mem_univ x)).elim
        dsimp only
        simp_rw [neg_mul]
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hmx, Real.negMulLog, neg_mul]
      have hCsum :
          ∑ y : β, (pY y).toReal * ∑ x : α, Real.negMulLog (conditionalSnd joint y x).toReal =
          ∑ pair : β × α,
            if (joint pair).toReal = 0 then 0
            else -(joint pair).toReal * Real.log ((joint pair).toReal / (pY pair.1).toReal) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h0 : (joint (y, x)).toReal = 0
        · simp only [h0, ↓reduceIte]
          have hmul : (pY y).toReal * (conditionalSnd joint y x).toReal = 0 := by
            rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd, h0]
          rcases mul_eq_zero.mp hmul with hy0 | hcx0
          · simp [hy0]
          · simp [hcx0]
        · simp only [h0, ↓reduceIte]
          have hne0 : joint (y, x) ≠ 0 := fun h => h0 (by simp [h])
          have hyne0 : pY y ≠ 0 := by
            intro hy0
            have hle := apply_le_map_fst joint y x
            rw [← hpY, hy0] at hle
            exact hne0 (le_antisymm hle bot_le)
          have hcond : (conditionalSnd joint y x).toReal =
              (joint (y, x)).toReal / (pY y).toReal := by
            rw [conditionalSnd_apply joint y ((PMF.mem_support_iff _ _).mpr hyne0),
              ENNReal.toReal_div]
          rw [Real.negMulLog, hcond]
          have hy_pos : (pY y).toReal ≠ 0 :=
            (ENNReal.toReal_pos hyne0 (PMF.apply_ne_top _ _)).ne'
          field_simp
      rw [hXsum, hCsum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun pair _ => ?_
      by_cases h0 : (joint pair).toReal = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hne0 : joint pair ≠ 0 := fun h => h0 (by simp [h])
        have hyne0 : pY pair.1 ≠ 0 := by
          intro hy0
          exact hne0 (le_antisymm (hy0 ▸ apply_le_map_fst joint pair.1 pair.2) bot_le)
        have hxne0 : pX pair.2 ≠ 0 := by
          intro hx0
          have hle : joint pair ≤ pX pair.2 := le_map_apply joint Prod.snd pair
          rw [hx0] at hle
          exact hne0 (le_antisymm hle bot_le)
        have hjpos : 0 < (joint pair).toReal := ENNReal.toReal_pos hne0 (PMF.apply_ne_top _ _)
        have hypos : 0 < (pY pair.1).toReal := ENNReal.toReal_pos hyne0 (PMF.apply_ne_top _ _)
        have hxpos : 0 < (pX pair.2).toReal := ENNReal.toReal_pos hxne0 (PMF.apply_ne_top _ _)
        rw [Real.log_div hjpos.ne' (mul_pos hypos hxpos).ne',
          Real.log_mul hypos.ne' hxpos.ne',
          Real.log_div hjpos.ne' hypos.ne']
        ring
    -- Gibbs' inequality termwise: `p log(p / (pY * pX)) + pY * pX - p ≥ 0`.
    have hsum_prod : ∑ pair : β × α, (pY pair.1).toReal * (pX pair.2).toReal = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, sum_toReal, mul_one, sum_toReal]
    have hsum_joint : ∑ pair : β × α, (joint pair).toReal = 1 := sum_toReal joint
    let term (pair : β × α) : ℝ :=
      (if (joint pair).toReal = 0 then 0
       else (joint pair).toReal *
         Real.log ((joint pair).toReal / ((pY pair.1).toReal * (pX pair.2).toReal))) +
        ((pY pair.1).toReal * (pX pair.2).toReal - (joint pair).toReal)
    have hterm_nonneg : ∀ pair : β × α, 0 ≤ term pair := by
      intro pair
      dsimp only [term]
      by_cases h0 : (joint pair).toReal = 0
      · simp only [h0, ↓reduceIte, zero_add, sub_zero]
        exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      · simp only [h0, ↓reduceIte]
        have hne0 : joint pair ≠ 0 := fun h => h0 (by simp [h])
        have hyne0 : pY pair.1 ≠ 0 := fun hy0 =>
          hne0 (le_antisymm (hy0 ▸ apply_le_map_fst joint pair.1 pair.2) bot_le)
        have hxne0 : pX pair.2 ≠ 0 := fun hx0 =>
          hne0 (le_antisymm (hx0 ▸ le_map_apply joint Prod.snd pair) bot_le)
        have hjpos : 0 < (joint pair).toReal := ENNReal.toReal_pos hne0 (PMF.apply_ne_top _ _)
        have hprod_pos : 0 < (pY pair.1).toReal * (pX pair.2).toReal :=
          mul_pos (ENNReal.toReal_pos hyne0 (PMF.apply_ne_top _ _))
            (ENNReal.toReal_pos hxne0 (PMF.apply_ne_top _ _))
        have hlog := Real.log_le_sub_one_of_pos (div_pos hprod_pos hjpos)
        rw [Real.log_div hprod_pos.ne' hjpos.ne', ← neg_sub,
          ← Real.log_div hjpos.ne' hprod_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hjpos.le
        rw [mul_sub, mul_div_cancel₀ _ hjpos.ne', mul_one] at hmul
        linarith
    have hsum_term : ∑ pair : β × α, term pair = 0 := by
      simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_prod, hsum_joint,
        sub_self, add_zero, ← hdiff, heq, sub_self, zero_mul]
    have hterm_zero : ∀ pair : β × α, term pair = 0 := fun pair =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hterm_nonneg x)).mp hsum_term pair
        (Finset.mem_univ pair)
    intro y x
    have ht := hterm_zero (y, x)
    dsimp only [term] at ht
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))).mp
    rw [ENNReal.toReal_mul]
    by_cases h0 : (joint (y, x)).toReal = 0
    · simp only [h0, ↓reduceIte] at ht
      linarith
    · simp only [h0, ↓reduceIte] at ht
      have hne0 : joint (y, x) ≠ 0 := fun h => h0 (by simp [h])
      have hyne0 : pY y ≠ 0 := fun hy0 =>
        hne0 (le_antisymm (hy0 ▸ apply_le_map_fst joint y x) bot_le)
      have hxne0 : pX x ≠ 0 := fun hx0 =>
        hne0 (le_antisymm (hx0 ▸ le_map_apply joint Prod.snd (y, x)) bot_le)
      have hjpos : 0 < (joint (y, x)).toReal := ENNReal.toReal_pos hne0 (PMF.apply_ne_top _ _)
      have hprod_pos : 0 < (pY y).toReal * (pX x).toReal :=
        mul_pos (ENNReal.toReal_pos hyne0 (PMF.apply_ne_top _ _))
          (ENNReal.toReal_pos hxne0 (PMF.apply_ne_top _ _))
      set r := (pY y).toReal * (pX x).toReal / (joint (y, x)).toReal
      have hr_pos : 0 < r := div_pos hprod_pos hjpos
      have hlog_eq : Real.log r = r - 1 := by
        have h1 :
            Real.log ((joint (y, x)).toReal / ((pY y).toReal * (pX x).toReal)) = -Real.log r := by
          rw [Real.log_div hjpos.ne' hprod_pos.ne', Real.log_div hprod_pos.ne' hjpos.ne']; ring
        rw [h1] at ht
        have h2 : (joint (y, x)).toReal * (r - 1) =
            (pY y).toReal * (pX x).toReal - (joint (y, x)).toReal := by
          dsimp only [r]; field_simp
        nlinarith
      have hr1 : r = 1 := by
        by_contra hr
        have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hr)
        rw [sub_add_cancel] at hlt
        have hexp := congrArg Real.exp hlog_eq
        rw [Real.exp_log hr_pos] at hexp
        linarith
      dsimp only [r] at hr1
      exact ((div_eq_one_iff_eq hjpos.ne').mp hr1).symm
  · intro hind
    have hprod : joint = pY.bind (fun y => pX.map (y, ·)) := by
      ext ⟨y, x⟩
      rw [bind_map_prodMk_apply]
      exact hind y x
    rw [hprod, conditionalEntropy_bind_pair, ← Finset.sum_mul, sum_toReal, one_mul]

/-- Conditioning on an additional observation cannot increase conditional entropy:
`H(X | Y, Z) ≤ H(X | Y)`. -/
theorem condEntropy_pair_le {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF ((α × β) × γ)) :
    conditionalEntropy joint ≤ conditionalEntropy (joint.map fun x => (x.1.1, x.2)) :=
  conditionalEntropy_map_fst_ge joint Prod.fst

/-- Conditional entropy is invariant under an injective map on the conditioning variable. -/
theorem condEntropy_map_fst_of_injective {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β)) {f : α → γ} (hf : Function.Injective f) :
    conditionalEntropy (joint.map fun x => (f x.1, x.2)) = conditionalEntropy joint := by
  have h1 : Function.Injective (fun x : α × β => (f x.1, x.2)) := fun _ _ h =>
    Prod.ext (hf (Prod.mk.inj h).1) (Prod.mk.inj h).2
  simp only [conditionalEntropy, entropy_map_of_injective _ h1, PMF.map_comp, Function.comp_def]
  have h2 : (joint.map fun x => f x.1) = (joint.map Prod.fst).map f := by
    simp [PMF.map_comp, Function.comp_def]
  rw [h2, entropy_map_of_injective _ hf]

/-- Conditional entropy is invariant under applying an injective map to the target variable. -/
theorem condEntropy_map_snd_of_injective {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β)) {g : β → γ} (hg : Function.Injective g) :
    conditionalEntropy (joint.map fun x => (x.1, g x.2)) = conditionalEntropy joint := by
  have h1 : Function.Injective (fun x : α × β => (x.1, g x.2)) := fun _ _ h =>
    Prod.ext (Prod.mk.inj h).1 (hg (Prod.mk.inj h).2)
  simp only [conditionalEntropy, entropy_map_of_injective _ h1, PMF.map_comp, Function.comp_def]

/-- Conditional chain rule for two variables: `H(X, Y | Z) = H(X | Z) + H(Y | Z, X)`. -/
theorem condEntropy_pair_snd {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (p : PMF (α × (β × γ))) :
    conditionalEntropy p =
      conditionalEntropy (p.map fun t => (t.1, t.2.1)) +
        conditionalEntropy (p.map fun t => ((t.1, t.2.1), t.2.2)) := by
  have hbij : Function.Injective (fun t : α × (β × γ) => ((t.1, t.2.1), t.2.2)) := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)
  simp only [conditionalEntropy, entropy_map_of_injective p hbij, PMF.map_comp, Function.comp_def]
  ring

/-- Conditional subadditivity for a pair: `H(X, Y | Z) ≤ H(X | Z) + H(Y | Z)`. -/
theorem condEntropy_pair_snd_le {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (p : PMF (α × (β × γ))) :
    conditionalEntropy p ≤
      conditionalEntropy (p.map fun t => (t.1, t.2.1)) +
        conditionalEntropy (p.map fun t => (t.1, t.2.2)) := by
  rw [condEntropy_pair_snd p]
  have h := condEntropy_pair_le (p.map fun t => ((t.1, t.2.1), t.2.2))
  simp only [PMF.map_comp, Function.comp_def] at h
  linarith

/-- Prefix projection `(X_0, ..., X_{i-1})` of a tuple `x : ∀ j : Fin m, α j`. -/
def tuplePrefix {m : ℕ} {α : Fin m → Type*} (x : ∀ j, α j) (i : Fin m) :
    ∀ j : Fin i.1, α ⟨j.1, j.2.trans i.2⟩ :=
  fun j => x ⟨j.1, j.2.trans i.2⟩

@[simp] theorem tuplePrefix_apply {m : ℕ} {α : Fin m → Type*} (x : ∀ j, α j) (i : Fin m)
    (j : Fin i.1) : tuplePrefix x i j = x ⟨j.1, j.2.trans i.2⟩ := by
  simp [tuplePrefix]

/-- **Fact 2.4(3)** (`fact:en-mi-facts`, `part:chain-rule-entropy`): Chain rule of Shannon entropy
for a tuple of `m` random variables, `H(X₀, …, X_{m-1}) = ∑ i, H(Xᵢ | X_{< i})`. -/
theorem entropy_chain_rule :
    ∀ {m : ℕ} {α : Fin m → Type*} [∀ i, Finite (α i)] (p : PMF (∀ i, α i)),
      entropy p = ∑ i : Fin m, conditionalEntropy (p.map fun x => (tuplePrefix x i, x i))
  | 0, α, _, p => by
    have hsub : p.support.Subsingleton := fun x _ y _ => funext fun i => i.elim0
    simp [entropy_eq_zero_of_subsingleton_support p hsub]
  | m + 1, α, _, p => by
    let split : (∀ i : Fin (m + 1), α i) → (∀ j : Fin m, α j.castSucc) × α (Fin.last m) :=
      fun x => (fun j => x j.castSucc, x (Fin.last m))
    have hsplit_inj : Function.Injective split := by
      intro x y h
      funext i
      rcases Fin.lastCases (motive := fun i => x i = y i)
        (congrArg Prod.snd h) (fun j => congrFun (congrArg Prod.fst h) j) i with hi
      exact hi
    have hstep : entropy p =
        entropy (p.map fun x => fun j : Fin m => x j.castSucc) +
          conditionalEntropy (p.map split) := by
      have hc : conditionalEntropy (p.map split) =
          entropy (p.map split) - entropy ((p.map split).map Prod.fst) := rfl
      rw [entropy_map_of_injective p hsplit_inj, PMF.map_comp] at hc
      have hfst : Prod.fst ∘ split = fun x (j : Fin m) => x j.castSucc := rfl
      rw [hfst] at hc
      linarith
    rw [hstep, entropy_chain_rule (p.map fun x => fun j : Fin m => x j.castSucc),
      Fin.sum_univ_castSucc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PMF.map_comp]
    rfl

/-- Conditional chain rule for a tuple of `m` random variables given an observation `Z`:
`H(X₀, …, X_{m-1} | Z) = ∑ i, H(Xᵢ | Z, X_{< i})`. -/
theorem condEntropy_chain_rule :
    ∀ {m : ℕ} {γ : Type*} {α : Fin m → Type*} [Finite γ] [∀ i, Finite (α i)]
      (p : PMF (γ × ∀ i, α i)),
      conditionalEntropy p =
        ∑ i : Fin m, conditionalEntropy (p.map fun t => ((t.1, tuplePrefix t.2 i), t.2 i))
  | 0, γ, α, _, _, p => by
    have hbij : Function.Injective (Prod.fst : γ × (∀ i : Fin 0, α i) → γ) := by
      rintro ⟨z₁, x₁⟩ ⟨z₂, x₂⟩ h
      exact Prod.ext h (funext fun i => i.elim0)
    simp [conditionalEntropy, entropy_map_of_injective p hbij]
  | m + 1, γ, α, _, _, p => by
    have hsplit_inj : Function.Injective (fun x : ∀ i : Fin (m + 1), α i =>
        (fun j : Fin m => x j.castSucc, x (Fin.last m))) := by
      intro x y h
      funext i
      exact Fin.lastCases (congrArg Prod.snd h) (fun j => congrFun (congrArg Prod.fst h) j) i
    have h0 := condEntropy_map_snd_of_injective p hsplit_inj
    rw [← h0, condEntropy_pair_snd]
    simp only [PMF.map_comp, Function.comp_def]
    rw [condEntropy_chain_rule (p.map fun t => (t.1, fun j : Fin m => t.2 j.castSucc)),
      Fin.sum_univ_castSucc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PMF.map_comp, Function.comp_def]
    rfl

/-- **Fact 2.4(4)** (`fact:en-mi-facts`, `part:entropy-subadditive`): Subadditivity of entropy,
`H(X₀, …, X_{m-1}) ≤ ∑ i, H(Xᵢ)`. -/
theorem entropy_subadditive {m : ℕ} {α : Fin m → Type*} [∀ i, Finite (α i)]
    (p : PMF (∀ i, α i)) :
    entropy p ≤ ∑ i : Fin m, entropy (p.map fun x => x i) := by
  rw [entropy_chain_rule p]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [PMF.map_comp, Function.comp_def] using
    condEntropy_le_entropy (p.map fun x => (tuplePrefix x i, x i))

/-- Conditional subadditivity of entropy: `H(X₀, …, X_{m-1} | Z) ≤ ∑ i, H(Xᵢ | Z)`. -/
theorem condEntropy_subadditive {m : ℕ} {γ : Type*} {α : Fin m → Type*}
    [Finite γ] [∀ i, Finite (α i)] (p : PMF (γ × ∀ i, α i)) :
    conditionalEntropy p ≤ ∑ i : Fin m, conditionalEntropy (p.map fun t => (t.1, t.2 i)) := by
  rw [condEntropy_chain_rule p]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [PMF.map_comp, Function.comp_def] using
    condEntropy_pair_le (p.map fun t => ((t.1, tuplePrefix t.2 i), t.2 i))

/-! ### Proposition 2.5: Fano's inequality for binary random variables -/

/-- **Proposition 2.5** (`prop:fanos`, `prelim.tex:138-143`): Fano's inequality for a binary random
variable `X : Ω → Bool` and estimator `Y : Ω → β`. If `g (Y ω) = X ω` with probability at least
`1 - δ` for `0 ≤ δ ≤ 1 / 2`, then `H(X | Y) ≤ H₂(δ)`. -/
theorem fano_binary {Ω β : Type*} [Finite β] (ν : PMF Ω) (X : Ω → Bool) (Y : Ω → β)
    (g : β → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hsucc : 1 - δ ≤ (ν.toOuterMeasure {ω | g (Y ω) = X ω}).toReal) :
    conditionalEntropy (ν.map fun ω => (Y ω, X ω)) ≤ binEntropyBits δ := by
  have hfano := conditionalEntropy_map_le_binEntropy_add_mul_logb ν X Y g
  simp only [Fintype.card_bool, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, Real.logb_one,
    mul_zero, add_zero] at hfano
  have herr_le : (ν.toOuterMeasure {ω | g (Y ω) ≠ X ω}).toReal ≤ δ := by
    have hcomp : {ω | g (Y ω) ≠ X ω} = {ω | g (Y ω) = X ω}ᶜ := rfl
    have hsum := toOuterMeasure_toReal_add_compl ν {ω | g (Y ω) = X ω}
    rw [← hcomp] at hsum
    linarith
  have herr_nonneg : 0 ≤ (ν.toOuterMeasure {ω | g (Y ω) ≠ X ω}).toReal := ENNReal.toReal_nonneg
  exact hfano.trans (binEntropyBits_monoOn ⟨herr_nonneg, herr_le.trans hδ1⟩ ⟨hδ0, hδ1⟩ herr_le)

/-! ### Kraft–Gibbs entropy-length bound for prefix-free codes / protocol trees -/

/-- **Kraft–Gibbs bound**: if a length assignment `len : α → ℕ` satisfies Kraft's inequality
`∑ a, 2 ^ (-(len a : ℝ)) ≤ 1`, then every finite distribution `p : PMF α` satisfies
`H(p) ≤ ∑ a, (p a).toReal * len a`. -/
theorem entropy_le_expect_len_of_kraft {α : Type*} [Fintype α] (p : PMF α) (len : α → ℕ)
    (hkraft : ∑ a : α, (2 : ℝ) ^ (-(len a : ℝ)) ≤ 1) :
    entropy p ≤ ∑ a : α, (p a).toReal * (len a : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [entropy_eq_sum, div_le_iff₀ hlog2]
  have hterm : ∀ a : α, Real.negMulLog (p a).toReal - (p a).toReal * (len a : ℝ) * Real.log 2 ≤
      (2 : ℝ) ^ (-(len a : ℝ)) - (p a).toReal := by
    intro a
    by_cases h0 : (p a).toReal = 0
    · simp only [h0, Real.negMulLog_zero, zero_mul, sub_zero]
      positivity
    · have hp_pos : 0 < (p a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
      have hq_pos : 0 < (2 : ℝ) ^ (-(len a : ℝ)) := Real.rpow_pos_of_pos two_pos _
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.log_rpow two_pos] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp_pos.ne', mul_one] at hmul
      rw [Real.negMulLog]
      linarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_toReal, ← Finset.sum_mul] at hsum
  linarith

end Papers.arxiv_2404_07026
