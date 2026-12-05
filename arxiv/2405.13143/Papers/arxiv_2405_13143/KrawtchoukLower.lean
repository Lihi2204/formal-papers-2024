module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, symmetry, smoothing: I", arXiv:2405.13143,
   https://arxiv.org/abs/2405.13143. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13143.KrawtchoukBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stirling Binomial Lower Bounds and Krasikov Lower Bounds on Krawtchouk Polynomials

This module provides Stirling binomial lower bounds (`choose_ge_div_sqrt_mul_two_rpow`,
`choose_ge_div_three_sqrt_left`, `choose_ge_two_div_three_sqrt`) and formalizes Section 6.2 of
`arXiv:2405.13143` (weight recurrence, Krasikov ratio bound, `claim:K-lb`, `claim:sK-lb`, and
boundary counterexamples).
-/

public section

namespace Papers.arxiv_2405_13143

open Finset Cslib Cslib.BitString
open scoped BigOperators

/-! ### Stirling lower bound on binomial coefficients -/

/-- Stirling lower bound on binomial coefficients: for `1 ≤ ℓ < n`,
`(1 / (3 * √(ℓ * (n - ℓ) / n))) * 2^(n * H(ℓ / n)) ≤ C(n, ℓ)`. -/
theorem choose_ge_div_sqrt_mul_two_rpow {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ < n) :
    (1 / (3 * Real.sqrt ((ℓ : ℝ) * ((n : ℝ) - ℓ) / n))) *
        (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyReal 2 ((ℓ : ℝ) / n)) ≤
      (n.choose ℓ : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ1
  have hnl1 : 1 ≤ n - ℓ := by omega
  have hnl_pos : (0 : ℝ) < (n - ℓ : ℕ) := Nat.cast_pos.2 hnl1
  have hnl_cast : ((n - ℓ : ℕ) : ℝ) = (n : ℝ) - ℓ := Nat.cast_sub hℓn.le
  -- Express `C(n, ℓ)` via `Stirling.stirlingSeq`
  have hfact (m : ℕ) (hm : 1 ≤ m) :
      (m.factorial : ℝ) =
        Stirling.stirlingSeq m * Real.sqrt (2 * m) * ((m : ℝ) / Real.exp 1) ^ m := by
    have hden : Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by
      have : (0 : ℝ) < m := Nat.cast_pos.2 hm
      positivity
    rw [Stirling.stirlingSeq, mul_assoc, div_mul_cancel₀ _ hden]
  have hchoose_eq : (n.choose ℓ : ℝ) * ((ℓ.factorial : ℝ) * ((n - ℓ).factorial : ℝ)) =
      (n.factorial : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hℓn.le
  -- Entropy factor `2^(n * H(ℓ / n)) = n^n / (ℓ^ℓ * (n - ℓ)^(n - ℓ))`
  have hent_eq : (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyReal 2 ((ℓ : ℝ) / n)) =
      (n : ℝ) ^ n / ((ℓ : ℝ) ^ ℓ * ((n - ℓ : ℕ) : ℝ) ^ (n - ℓ)) := by
    set p : ℝ := (ℓ : ℝ) / n
    have hp0 : 0 < p := div_pos hℓ_pos hn_pos
    have hp1 : 0 < 1 - p := by
      have : 1 - p = ((n - ℓ : ℕ) : ℝ) / n := by rw [hnl_cast]; simp [p]; field_simp [hn_pos.ne']
      rw [this]; exact div_pos hnl_pos hn_pos
    rw [Real.qaryEntropyReal_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, mul_zero,
      zero_add, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    rw [Real.rpow_def_of_pos two_pos]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have h1mp : 1 - p = ((n - ℓ : ℕ) : ℝ) / n := by
      rw [hnl_cast]; simp [p]; field_simp [hn_pos.ne']
    have hexp : Real.log 2 * ((n : ℝ) * ((-p * Real.log p + -(1 - p) * Real.log (1 - p)) /
        Real.log 2)) =
        -((ℓ : ℝ) * Real.log p + ((n - ℓ : ℕ) : ℝ) * Real.log (1 - p)) := by
      have hk1 : (n : ℝ) * p = ℓ := by simp [p, mul_div_cancel₀ _ hn_pos.ne']
      have hk2 : (n : ℝ) * (1 - p) = ((n - ℓ : ℕ) : ℝ) := by
        rw [h1mp, mul_div_cancel₀ _ hn_pos.ne']
      field_simp [hlog2]
      linear_combination -Real.log p * hk1 - Real.log (1 - p) * hk2
    rw [hexp, Real.exp_neg, Real.exp_add, mul_comm (ℓ : ℝ), mul_comm ((n - ℓ : ℕ) : ℝ),
      ← Real.rpow_def_of_pos hp0, ← Real.rpow_def_of_pos hp1, Real.rpow_natCast, Real.rpow_natCast]
    rw [show p = (ℓ : ℝ) / n from rfl, h1mp, div_pow, div_pow, div_mul_div_comm,
      ← pow_add, Nat.add_sub_of_le hℓn.le, inv_div]
  -- Stirling ratio bound: `stirlingSeq n / (stirlingSeq ℓ * stirlingSeq (n - ℓ)) ≥ 2 √π / e^2`
  have hsn : Real.sqrt Real.pi ≤ Stirling.stirlingSeq n :=
    Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hsl : Stirling.stirlingSeq ℓ ≤ Real.exp 1 / Real.sqrt 2 := by
    have h := Stirling.stirlingSeq'_antitone (show 0 ≤ ℓ - 1 by omega)
    simpa [Nat.sub_add_cancel hℓ1, Stirling.stirlingSeq_one] using h
  have hsnl : Stirling.stirlingSeq (n - ℓ) ≤ Real.exp 1 / Real.sqrt 2 := by
    have h := Stirling.stirlingSeq'_antitone (show 0 ≤ (n - ℓ) - 1 by omega)
    simpa [Nat.sub_add_cancel hnl1, Stirling.stirlingSeq_one] using h
  have hstirling_pos (m : ℕ) (hm : 1 ≤ m) : 0 < Stirling.stirlingSeq m := by
    have := Stirling.stirlingSeq'_pos (m - 1)
    rwa [Nat.sub_add_cancel hm] at this
  have hconst_ge : (1 : ℝ) / 3 ≤ Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he2 : Real.exp 1 ^ 2 < 7.39 := by nlinarith [Real.exp_pos 1]
    have hsq : Real.exp 1 ^ 2 < 3 * Real.sqrt (2 * Real.pi) := by
      have h1 : (7.39 : ℝ) ^ 2 < (3 * Real.sqrt (2 * Real.pi)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      have h2 : (7.39 : ℝ) < 3 * Real.sqrt (2 * Real.pi) := by
        nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
      linarith
    linarith
  -- Combine into `C(n, ℓ)`
  have hden_fact : (0 : ℝ) < (ℓ.factorial : ℝ) * ((n - ℓ).factorial : ℝ) := by positivity
  rw [show (n.choose ℓ : ℝ) = (n.factorial : ℝ) / ((ℓ.factorial : ℝ) * ((n - ℓ).factorial : ℝ)) by
    rw [eq_div_iff hden_fact.ne', hchoose_eq]]
  rw [hfact n hn1, hfact ℓ hℓ1, hfact (n - ℓ) hnl1, hent_eq]
  have hpow_cancel : ((n : ℝ) / Real.exp 1) ^ n /
      (((ℓ : ℝ) / Real.exp 1) ^ ℓ * (((n - ℓ : ℕ) : ℝ) / Real.exp 1) ^ (n - ℓ)) =
      (n : ℝ) ^ n / ((ℓ : ℝ) ^ ℓ * ((n - ℓ : ℕ) : ℝ) ^ (n - ℓ)) := by
    rw [div_pow, div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hℓn.le]
    have hexp_ne : Real.exp 1 ^ n ≠ 0 := by positivity
    field_simp [hexp_ne]
  have hsqrt_cancel : Real.sqrt (2 * (n : ℝ)) /
      (Real.sqrt (2 * (ℓ : ℝ)) * Real.sqrt (2 * ((n - ℓ : ℕ) : ℝ))) =
      1 / (Real.sqrt 2 * Real.sqrt ((ℓ : ℝ) * ((n : ℝ) - ℓ) / n)) := by
    rw [hnl_cast]
    have hnl_pos' : 0 < (n : ℝ) - ℓ := by rw [← hnl_cast]; exact hnl_pos
    have h1 : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt n := Real.sqrt_mul zero_le_two _
    have h2 : Real.sqrt (2 * (ℓ : ℝ)) = Real.sqrt 2 * Real.sqrt ℓ := Real.sqrt_mul zero_le_two _
    have h3 : Real.sqrt (2 * ((n : ℝ) - ℓ)) = Real.sqrt 2 * Real.sqrt ((n : ℝ) - ℓ) :=
      Real.sqrt_mul zero_le_two _
    have h4 : Real.sqrt ((ℓ : ℝ) * ((n : ℝ) - ℓ) / n) =
        Real.sqrt ℓ * Real.sqrt ((n : ℝ) - ℓ) / Real.sqrt n := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hℓ_pos.le]
    rw [h1, h2, h3, h4]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsn' : Real.sqrt n ≠ 0 := by positivity
    have hsl' : Real.sqrt ℓ ≠ 0 := by positivity
    have hsnl' : Real.sqrt ((n : ℝ) - ℓ) ≠ 0 := by positivity
    field_simp [hs2, hsn', hsl', hsnl']
  have hsplit :
      Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n /
        (Stirling.stirlingSeq ℓ * Real.sqrt (2 * (ℓ : ℝ)) * ((ℓ : ℝ) / Real.exp 1) ^ ℓ *
          (Stirling.stirlingSeq (n - ℓ) * Real.sqrt (2 * ((n - ℓ : ℕ) : ℝ)) *
            (((n - ℓ : ℕ) : ℝ) / Real.exp 1) ^ (n - ℓ))) =
      (Stirling.stirlingSeq n / (Stirling.stirlingSeq ℓ * Stirling.stirlingSeq (n - ℓ))) *
        (Real.sqrt (2 * (n : ℝ)) /
          (Real.sqrt (2 * (ℓ : ℝ)) * Real.sqrt (2 * ((n - ℓ : ℕ) : ℝ)))) *
        (((n : ℝ) / Real.exp 1) ^ n /
          (((ℓ : ℝ) / Real.exp 1) ^ ℓ * (((n - ℓ : ℕ) : ℝ) / Real.exp 1) ^ (n - ℓ))) := by
    ring
  rw [hsplit, hpow_cancel, hsqrt_cancel]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hratio : Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2 ≤
      (Stirling.stirlingSeq n / (Stirling.stirlingSeq ℓ * Stirling.stirlingSeq (n - ℓ))) /
        Real.sqrt 2 := by
    have hprod_le : Stirling.stirlingSeq ℓ * Stirling.stirlingSeq (n - ℓ) ≤
        Real.exp 1 ^ 2 / 2 := by
      calc Stirling.stirlingSeq ℓ * Stirling.stirlingSeq (n - ℓ)
          ≤ (Real.exp 1 / Real.sqrt 2) * (Real.exp 1 / Real.sqrt 2) :=
            mul_le_mul hsl hsnl (hstirling_pos _ hnl1).le (by positivity)
        _ = Real.exp 1 ^ 2 / 2 := by rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt zero_le_two]
    have hdiv_ge : Real.sqrt Real.pi / (Real.exp 1 ^ 2 / 2) ≤
        Stirling.stirlingSeq n / (Stirling.stirlingSeq ℓ * Stirling.stirlingSeq (n - ℓ)) :=
      div_le_div₀ (hstirling_pos _ hn1).le hsn
        (mul_pos (hstirling_pos _ hℓ1) (hstirling_pos _ hnl1)) hprod_le
    have hsimp : Real.sqrt Real.pi / (Real.exp 1 ^ 2 / 2) / Real.sqrt 2 =
        Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2 := by
      rw [Real.sqrt_mul zero_le_two]
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      have he2 : Real.exp 1 ^ 2 ≠ 0 := by positivity
      field_simp [hs2, he2]
      exact (Real.sq_sqrt zero_le_two).symm
    rw [← hsimp]
    exact div_le_div_of_nonneg_right hdiv_ge (Real.sqrt_nonneg 2)
  have h1 : (1 : ℝ) / (3 * Real.sqrt ((ℓ : ℝ) * ((n : ℝ) - ℓ) / n)) =
      (1 / 3) * (1 / Real.sqrt ((ℓ : ℝ) * ((n : ℝ) - ℓ) / n)) := by ring
  have h2 : Stirling.stirlingSeq n / (Stirling.stirlingSeq ℓ * Stirling.stirlingSeq (n - ℓ)) *
      (1 / (Real.sqrt 2 * Real.sqrt ((ℓ : ℝ) * ((n : ℝ) - ℓ) / n))) =
      ((Stirling.stirlingSeq n / (Stirling.stirlingSeq ℓ * Stirling.stirlingSeq (n - ℓ))) /
        Real.sqrt 2) * (1 / Real.sqrt ((ℓ : ℝ) * ((n : ℝ) - ℓ) / n)) := by ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_right (hconst_ge.trans hratio) (by positivity)

/-- Simplified Stirling lower bound `(1 / (3 √ℓ)) * 2^(n * H(ℓ / n)) ≤ C(n, ℓ)` for `1 ≤ ℓ < n`. -/
theorem choose_ge_div_three_sqrt_left {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ < n) :
    (1 / (3 * Real.sqrt ℓ)) * (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyReal 2 ((ℓ : ℝ) / n)) ≤
      (n.choose ℓ : ℝ) := by
  refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans
    (choose_ge_div_sqrt_mul_two_rpow hℓ1 hℓn)
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (hℓ1.trans hℓn.le)
  have hnl_pos : 0 < (n : ℝ) - ℓ := by
    have : (ℓ : ℝ) < n := Nat.cast_lt.2 hℓn
    linarith
  have hle : (ℓ : ℝ) * ((n : ℝ) - ℓ) / n ≤ ℓ := by
    rw [div_le_iff₀ hn_pos]
    nlinarith
  have hsqrt_le : Real.sqrt ((ℓ : ℝ) * ((n : ℝ) - ℓ) / n) ≤ Real.sqrt ℓ :=
    Real.sqrt_le_sqrt hle
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Uniform Stirling lower bound `(2 / (3 √n)) * 2^(n * H(ℓ / n)) ≤ C(n, ℓ)` for `1 ≤ ℓ < n`. -/
theorem choose_ge_two_div_three_sqrt {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ < n) :
    (2 / (3 * Real.sqrt n)) * (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyReal 2 ((ℓ : ℝ) / n)) ≤
      (n.choose ℓ : ℝ) := by
  refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans
    (choose_ge_div_sqrt_mul_two_rpow hℓ1 hℓn)
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (hℓ1.trans hℓn.le)
  have hnl_pos : 0 < (n : ℝ) - ℓ := by
    have : (ℓ : ℝ) < n := Nat.cast_lt.2 hℓn
    linarith
  have hle : (ℓ : ℝ) * ((n : ℝ) - ℓ) / n ≤ (n : ℝ) / 4 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    nlinarith [sq_nonneg ((n : ℝ) - 2 * ℓ)]
  have hsqrt_le : Real.sqrt ((ℓ : ℝ) * ((n : ℝ) - ℓ) / n) ≤ Real.sqrt n / 2 := by
    calc Real.sqrt ((ℓ : ℝ) * ((n : ℝ) - ℓ) / n)
        ≤ Real.sqrt ((n : ℝ) / 4) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt n / 2 := by
          rw [Real.sqrt_div hn_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith


/-! ### Part 3: Krasikov's lemma and Krawtchouk lower bounds (`claim:K-lb`, `claim:sK-lb`) -/

/-- Three-term difference recurrence for binary Krawtchouk evaluations in the weight argument:
`(n - 2 i) K(i, x) = (n - x) K(i, x + 1) + (if x = 0 then 0 else x K(i, x - 1))`. -/
theorem krawtchoukEval_two_weight_recurrence {n i x : ℕ} (hi : i ≤ n) (hx : x < n) :
    ((n : ℝ) - 2 * i) * Real.krawtchoukEval 2 n i x =
      ((n : ℝ) - x) * Real.krawtchoukEval 2 n i (x + 1) +
        if x = 0 then 0 else (x : ℝ) * Real.krawtchoukEval 2 n i (x - 1) := by
  have hrec := Real.krawtchoukEval_three_term 2 (n := n) (j := x) (w := i) hx.le hi
  norm_num at hrec
  -- Multiply by `C(n, i)` and transfer via duality `C(n, i) K(y, i) = C(n, y) K(i, y)`
  have hci_pos : (0 : ℝ) < (n.choose i : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hi)
  have hcx_pos : (0 : ℝ) < (n.choose x : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hx.le)
  have h1 := krawtchoukEval_two_duality (n := n) (ℓ := x) (w := i)
  have h2 := krawtchoukEval_two_duality (n := n) (ℓ := x + 1) (w := i)
  have hmul_succ : ((x + 1 : ℕ) : ℝ) * (n.choose (x + 1) : ℝ) =
      ((n - x : ℕ) : ℝ) * (n.choose x : ℝ) := by
    exact_mod_cast (by
      have := Nat.choose_succ_right_eq n x
      linarith)
  have hscale := congrArg (fun v => (n.choose i : ℝ) * v) hrec
  have hlhs_eq : (n.choose i : ℝ) * (((n : ℝ) - 2 * i) * Real.krawtchoukEval 2 n x i) =
      (n.choose x : ℝ) * (((n : ℝ) - 2 * i) * Real.krawtchoukEval 2 n i x) := by
    calc (n.choose i : ℝ) * (((n : ℝ) - 2 * i) * Real.krawtchoukEval 2 n x i)
        = ((n : ℝ) - 2 * i) * ((n.choose i : ℝ) * Real.krawtchoukEval 2 n x i) := by ring
      _ = ((n : ℝ) - 2 * i) * ((n.choose x : ℝ) * Real.krawtchoukEval 2 n i x) := by rw [h1]
      _ = (n.choose x : ℝ) * (((n : ℝ) - 2 * i) * Real.krawtchoukEval 2 n i x) := by ring
  have hrhs1 : (n.choose i : ℝ) * (((x : ℝ) + 1) * Real.krawtchoukEval 2 n (x + 1) i) =
      (n.choose x : ℝ) * (((n : ℝ) - x) * Real.krawtchoukEval 2 n i (x + 1)) := by
    calc (n.choose i : ℝ) * (((x : ℝ) + 1) * Real.krawtchoukEval 2 n (x + 1) i)
        = ((x + 1 : ℕ) : ℝ) * ((n.choose i : ℝ) * Real.krawtchoukEval 2 n (x + 1) i) := by
          push_cast; ring
      _ = ((x + 1 : ℕ) : ℝ) * ((n.choose (x + 1) : ℝ) * Real.krawtchoukEval 2 n i (x + 1)) := by
          rw [h2]
      _ = (((x + 1 : ℕ) : ℝ) * (n.choose (x + 1) : ℝ)) * Real.krawtchoukEval 2 n i (x + 1) := by
          ring
      _ = ((n - x : ℕ) : ℝ) * (n.choose x : ℝ) * Real.krawtchoukEval 2 n i (x + 1) := by
          rw [hmul_succ]
      _ = (n.choose x : ℝ) * (((n : ℝ) - x) * Real.krawtchoukEval 2 n i (x + 1)) := by
          rw [Nat.cast_sub hx.le]; ring
  have hrhs2 : (n.choose i : ℝ) *
      (if x = 0 then 0 else (((n - x : ℕ) : ℝ) + 1) * Real.krawtchoukEval 2 n (x - 1) i) =
      (n.choose x : ℝ) *
        (if x = 0 then 0 else (x : ℝ) * Real.krawtchoukEval 2 n i (x - 1)) := by
    split_ifs with hx0
    · simp
    · have h3 := krawtchoukEval_two_duality (n := n) (ℓ := x - 1) (w := i)
      have hmul_pred : (((n - x : ℕ) : ℝ) + 1) * (n.choose (x - 1) : ℝ) =
          (x : ℝ) * (n.choose x : ℝ) := by
        exact_mod_cast (by
          have h := Nat.choose_succ_right_eq n (x - 1)
          have h1' : x - 1 + 1 = x := Nat.sub_add_cancel (Nat.pos_of_ne_zero hx0)
          have h2' : n - (x - 1) = n - x + 1 := by omega
          rw [h1', h2'] at h
          linarith)
      calc (n.choose i : ℝ) * ((((n - x : ℕ) : ℝ) + 1) * Real.krawtchoukEval 2 n (x - 1) i)
          = (((n - x : ℕ) : ℝ) + 1) *
              ((n.choose i : ℝ) * Real.krawtchoukEval 2 n (x - 1) i) := by ring
        _ = (((n - x : ℕ) : ℝ) + 1) *
              ((n.choose (x - 1) : ℝ) * Real.krawtchoukEval 2 n i (x - 1)) := by rw [h3]
        _ = ((((n - x : ℕ) : ℝ) + 1) * (n.choose (x - 1) : ℝ)) *
              Real.krawtchoukEval 2 n i (x - 1) := by ring
        _ = (x : ℝ) * (n.choose x : ℝ) * Real.krawtchoukEval 2 n i (x - 1) := by rw [hmul_pred]
        _ = (n.choose x : ℝ) * ((x : ℝ) * Real.krawtchoukEval 2 n i (x - 1)) := by ring
  rw [mul_add, hlhs_eq, hrhs1, hrhs2, ← mul_add] at hscale
  exact mul_left_cancel₀ hcx_pos.ne' hscale

/-- Auxiliary Krasikov lower root `L(n, i, x) = (d + √(d^2 - 4x(n-x))) / (2(n-x))` where
`d = n - 2i`. -/
noncomputable def krasikovL (n i x : ℕ) : ℝ :=
  (((n : ℝ) - 2 * i) + Real.sqrt (((n : ℝ) - 2 * i) ^ 2 - 4 * (x : ℝ) * ((n : ℝ) - x))) /
    (2 * ((n : ℝ) - x))

private theorem krasikovL_pos {n i x : ℕ} (hi : 2 * i < n) (hx : x < n) :
    0 < krasikovL n i x := by
  have hd : 0 < (n : ℝ) - 2 * i := by
    have : (2 * i : ℝ) < n := by exact_mod_cast hi
    linarith
  have hnx : 0 < (n : ℝ) - x := by
    have : (x : ℝ) < n := Nat.cast_lt.2 hx
    linarith
  exact div_pos (add_pos_of_pos_of_nonneg hd (Real.sqrt_nonneg _)) (by positivity)

private theorem krasikovL_quad {n i x : ℕ} (hx : x < n)
    (hdisc : 4 * (x : ℝ) * ((n : ℝ) - x) ≤ ((n : ℝ) - 2 * i) ^ 2) :
    ((n : ℝ) - x) * krasikovL n i x ^ 2 - ((n : ℝ) - 2 * i) * krasikovL n i x + x = 0 := by
  have hnx : (n : ℝ) - x ≠ 0 := by
    have : (x : ℝ) < n := Nat.cast_lt.2 hx
    linarith
  set s : ℝ := Real.sqrt (((n : ℝ) - 2 * i) ^ 2 - 4 * (x : ℝ) * ((n : ℝ) - x))
  have hsq : s ^ 2 = ((n : ℝ) - 2 * i) ^ 2 - 4 * (x : ℝ) * ((n : ℝ) - x) :=
    Real.sq_sqrt (sub_nonneg.2 hdisc)
  have hs : krasikovL n i x = (((n : ℝ) - 2 * i) + s) / (2 * ((n : ℝ) - x)) := rfl
  rw [hs]
  field_simp [hnx]
  nlinarith [hsq]

private theorem krasikovL_le_one {n i x : ℕ} (hi : 2 * i < n) (hx : 2 * x ≤ n) :
    krasikovL n i x ≤ 1 := by
  have hnx : 0 < (n : ℝ) - x := by
    have : (2 * x : ℝ) ≤ n := by exact_mod_cast hx
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith
  rw [krasikovL, div_le_one (by positivity)]
  have hrhs : 0 ≤ 2 * ((n : ℝ) - x) - ((n : ℝ) - 2 * i) := by
    have : (2 * x : ℝ) ≤ n := by exact_mod_cast hx
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  have hsq : ((n : ℝ) - 2 * i) ^ 2 - 4 * (x : ℝ) * ((n : ℝ) - x) ≤
      (2 * ((n : ℝ) - x) - ((n : ℝ) - 2 * i)) ^ 2 := by
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    nlinarith
  linarith [Real.sqrt_le_iff.2 ⟨hrhs, hsq⟩]

private theorem krasikovL_lt_one {n i x : ℕ} (hi1 : 1 ≤ i) (hi : 2 * i < n) (hx : 2 * x ≤ n) :
    krasikovL n i x < 1 := by
  have hnx : 0 < (n : ℝ) - x := by
    have : (2 * x : ℝ) ≤ n := by exact_mod_cast hx
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith
  rw [krasikovL, div_lt_one (by positivity)]
  have hrhs : 0 < 2 * ((n : ℝ) - x) - ((n : ℝ) - 2 * i) := by
    have : (2 * x : ℝ) ≤ n := by exact_mod_cast hx
    have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    linarith
  have hsq : ((n : ℝ) - 2 * i) ^ 2 - 4 * (x : ℝ) * ((n : ℝ) - x) <
      (2 * ((n : ℝ) - x) - ((n : ℝ) - 2 * i)) ^ 2 := by
    have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    nlinarith
  linarith [(Real.sqrt_lt' hrhs).2 hsq]

private theorem krasikovL_anti_step {n i x : ℕ} (hi : 2 * i < n) (hx1 : 1 ≤ x) (hx2 : 2 * x ≤ n)
    (hdisc : 4 * (x : ℝ) * ((n : ℝ) - x) ≤ ((n : ℝ) - 2 * i) ^ 2) :
    krasikovL n i x ≤ krasikovL n i (x - 1) ∧
      (1 ≤ i → krasikovL n i x < krasikovL n i (x - 1)) := by
  have hx_lt : x < n := by omega
  have hxm_lt : x - 1 < n := by omega
  have hxm_disc : 4 * ((x - 1 : ℕ) : ℝ) * ((n : ℝ) - (x - 1 : ℕ)) ≤ ((n : ℝ) - 2 * i) ^ 2 := by
    rw [Nat.cast_sub hx1, Nat.cast_one]
    have : (2 * x : ℝ) ≤ n := by exact_mod_cast hx2
    nlinarith
  have hquad_x := krasikovL_quad hx_lt hdisc
  have hle1 := krasikovL_le_one hi hx2
  -- Evaluate quadratic for `x - 1` at `λ = L(x)`: it equals `λ^2 - 1 ≤ 0`!
  set lam := krasikovL n i x
  set a : ℝ := (n : ℝ) - ((x - 1 : ℕ) : ℝ)
  set d : ℝ := (n : ℝ) - 2 * i
  have ha : 0 < a := by
    have : ((x - 1 : ℕ) : ℝ) < n := Nat.cast_lt.2 hxm_lt
    linarith
  have hval : a * lam ^ 2 - d * lam + ((x - 1 : ℕ) : ℝ) = lam ^ 2 - 1 := by
    have hxsub : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by rw [Nat.cast_sub hx1, Nat.cast_one]
    simp only [a, hxsub, d, lam]
    linarith [hquad_x]
  have hLprev : krasikovL n i (x - 1) =
    (d + Real.sqrt (d ^ 2 - 4 * ((x - 1 : ℕ) : ℝ) * a)) / (2 * a) := rfl
  have hcomp : (2 * a * lam - d) ^ 2 =
      d ^ 2 - 4 * ((x - 1 : ℕ) : ℝ) * a + 4 * a * (lam ^ 2 - 1) := by
    nlinarith [hval]
  have hlam_pos : 0 < lam := krasikovL_pos hi hx_lt
  constructor
  · rw [hLprev, le_div_iff₀ (by positivity)]
    have hsq_le : (2 * a * lam - d) ^ 2 ≤ d ^ 2 - 4 * ((x - 1 : ℕ) : ℝ) * a := by
      nlinarith [sq_le_one_iff_abs_le_one lam |>.2 (by rw [abs_of_pos hlam_pos]; exact hle1)]
    have hle_sqrt : 2 * a * lam - d ≤ Real.sqrt (d ^ 2 - 4 * ((x - 1 : ℕ) : ℝ) * a) :=
      (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le)
    linarith
  · intro hi1
    have hlt1 := krasikovL_lt_one hi1 hi hx2
    rw [hLprev, lt_div_iff₀ (by positivity)]
    have hsq_lt : (2 * a * lam - d) ^ 2 < d ^ 2 - 4 * ((x - 1 : ℕ) : ℝ) * a := by
      have : lam ^ 2 < 1 := by nlinarith
      nlinarith
    have hlt_sqrt : 2 * a * lam - d < Real.sqrt (d ^ 2 - 4 * ((x - 1 : ℕ) : ℝ) * a) := by
      rcases le_or_gt (2 * a * lam - d) 0 with hle | hgt
      · exact hle.trans_lt (Real.sqrt_pos.2 (by nlinarith [sq_nonneg (2 * a * lam - d)]))
      · exact (Real.lt_sqrt hgt.le).2 hsq_lt
    linarith

/-- **Krasikov's ratio bound (sharp non-strict form, Theorem 8 of [Kra01])**:
for `2 i < n`, `2 ℓ ≤ n`, and `4 ℓ (n - ℓ) ≤ (n - 2 i)^2`, we have `0 < K(i, ℓ)` and
`K(i, ℓ + 1) / K(i, ℓ) ≥ (n - 2i + √((n - 2i)^2 - 4 ℓ (n - ℓ))) / (2(n - ℓ)) ≥ (n - 2i) / (2n)`. -/
theorem krasikov_ratio_ge {n i ℓ : ℕ} (hi : 2 * i < n) (hℓ : 2 * ℓ ≤ n)
    (hdisc : 4 * (ℓ : ℝ) * ((n : ℝ) - ℓ) ≤ ((n : ℝ) - 2 * i) ^ 2) :
    0 < Real.krawtchoukEval 2 n i ℓ ∧
      ((n : ℝ) - 2 * i) / (2 * n) ≤ krasikovL n i ℓ ∧
      krasikovL n i ℓ ≤ Real.krawtchoukEval 2 n i (ℓ + 1) / Real.krawtchoukEval 2 n i ℓ ∧
      (1 ≤ i → 1 ≤ ℓ →
        krasikovL n i ℓ < Real.krawtchoukEval 2 n i (ℓ + 1) / Real.krawtchoukEval 2 n i ℓ) := by
  have hsecond : ∀ x : ℕ, 2 * x ≤ n → ((n : ℝ) - 2 * i) / (2 * n) ≤ krasikovL n i x := by
    intro x hx
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnx : 0 < (n : ℝ) - x := by
      have : (2 * x : ℝ) ≤ n := by exact_mod_cast hx
      linarith
    have hd : 0 < (n : ℝ) - 2 * i := by
      have : (2 * i : ℝ) < n := by exact_mod_cast hi
      linarith
    rw [krasikovL, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ Real.sqrt (((n : ℝ) - 2 * i) ^ 2 - 4 * (x : ℝ) * ((n : ℝ) - x)) :=
      Real.sqrt_nonneg _
    nlinarith [Nat.cast_nonneg (α := ℝ) x]
  -- Induct on `x ≤ ℓ`
  suffices hind : ∀ x ≤ ℓ,
      0 < Real.krawtchoukEval 2 n i x ∧
        krasikovL n i x ≤ Real.krawtchoukEval 2 n i (x + 1) / Real.krawtchoukEval 2 n i x ∧
        (1 ≤ i → 1 ≤ x →
          krasikovL n i x < Real.krawtchoukEval 2 n i (x + 1) / Real.krawtchoukEval 2 n i x) by
    obtain ⟨hpos, hge, hgt⟩ := hind ℓ le_rfl
    exact ⟨hpos, hsecond ℓ hℓ, hge, hgt⟩
  intro x
  induction x with
  | zero =>
    intro _
    have hK0 : Real.krawtchoukEval 2 n i 0 = (n.choose i : ℝ) := by
      rw [Real.krawtchoukEval_zero_wt]; norm_num
    have hK0_pos : 0 < Real.krawtchoukEval 2 n i 0 := by
      rw [hK0]; exact Nat.cast_pos.2 (Nat.choose_pos (by omega))
    have hrec := krawtchoukEval_two_weight_recurrence (n := n) (i := i) (x := 0) (by omega)
      (by omega)
    simp only [Nat.cast_zero, sub_zero, ↓reduceIte, add_zero] at hrec
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hrat : Real.krawtchoukEval 2 n i 1 / Real.krawtchoukEval 2 n i 0 =
        ((n : ℝ) - 2 * i) / n := by
      rw [div_eq_div_iff hK0_pos.ne' hn_pos.ne']
      linarith
    have hL0 : krasikovL n i 0 = ((n : ℝ) - 2 * i) / n := by
      have hd : 0 ≤ (n : ℝ) - 2 * i := by
        have : (2 * i : ℝ) < n := by exact_mod_cast hi
        linarith
      simp only [krasikovL, Nat.cast_zero, mul_zero, zero_mul, sub_zero, Real.sqrt_sq hd]
      ring
    exact ⟨hK0_pos, by rw [hrat, hL0], fun _ h => by omega⟩
  | succ x ih =>
    intro hx_le
    obtain ⟨hKx_pos, hKx_ge, _⟩ := ih (by omega)
    have hLx_pos : 0 < krasikovL n i x := krasikovL_pos hi (by omega)
    have hKx1_pos : 0 < Real.krawtchoukEval 2 n i (x + 1) := by
      have h := hLx_pos.trans_le hKx_ge
      rwa [lt_div_iff₀ hKx_pos, zero_mul] at h
    have hx1_2 : 2 * (x + 1) ≤ n := by omega
    have hdisc_x1 : 4 * ((x + 1 : ℕ) : ℝ) * ((n : ℝ) - (x + 1 : ℕ)) ≤ ((n : ℝ) - 2 * i) ^ 2 := by
      have h1 : ((x + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.2 hx_le
      have h2 : (2 * ℓ : ℝ) ≤ n := by exact_mod_cast hℓ
      nlinarith
    have hrec := krawtchoukEval_two_weight_recurrence (n := n) (i := i) (x := x + 1) (by omega)
      (by omega)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hrec
    have hnx1 : 0 < (n : ℝ) - (x + 1 : ℕ) := by
      have : ((x + 1 : ℕ) : ℝ) < n := Nat.cast_lt.2 (by omega)
      linarith
    have hL_x1_pos : 0 < krasikovL n i (x + 1) := krasikovL_pos hi (by omega)
    have hquad := krasikovL_quad (n := n) (i := i) (x := x + 1) (by omega) hdisc_x1
    have hanti := krasikovL_anti_step (n := n) (i := i) (x := x + 1) hi (by omega) hx1_2 hdisc_x1
    rw [Nat.add_sub_cancel] at hanti
    -- From `K(i, x+1) / K(i, x) ≥ L(x) ≥ L(x+1)`, we get `K(i, x) / K(i, x+1) ≤ 1 / L(x+1)`
    have hinv_le : Real.krawtchoukEval 2 n i x / Real.krawtchoukEval 2 n i (x + 1) ≤
        (krasikovL n i (x + 1))⁻¹ := by
      rw [div_le_iff₀ hKx1_pos, inv_mul_eq_div, le_div_iff₀ hL_x1_pos, mul_comm,
        ← le_div_iff₀ hKx_pos]
      exact hanti.1.trans hKx_ge
    have hratio_eq : Real.krawtchoukEval 2 n i (x + 2) / Real.krawtchoukEval 2 n i (x + 1) =
        (((n : ℝ) - 2 * i) - ((x + 1 : ℕ) : ℝ) *
          (Real.krawtchoukEval 2 n i x / Real.krawtchoukEval 2 n i (x + 1))) /
          ((n : ℝ) - (x + 1 : ℕ)) := by
      rw [eq_div_iff hnx1.ne']
      have hdiv := congrArg (fun v => v / Real.krawtchoukEval 2 n i (x + 1)) hrec
      simp only [Nat.cast_add, Nat.cast_one] at hdiv ⊢
      field_simp [hKx1_pos.ne'] at hdiv ⊢
      linarith
    have hL_eq : krasikovL n i (x + 1) =
        (((n : ℝ) - 2 * i) - ((x + 1 : ℕ) : ℝ) * (krasikovL n i (x + 1))⁻¹) /
          ((n : ℝ) - (x + 1 : ℕ)) := by
      rw [eq_div_iff hnx1.ne']
      have := congrArg (fun v => v / krasikovL n i (x + 1)) hquad
      field_simp [hL_x1_pos.ne'] at this ⊢
      linarith
    refine ⟨hKx1_pos, ?_, ?_⟩
    · rw [hratio_eq, hL_eq]
      refine div_le_div_of_nonneg_right ?_ hnx1.le
      nlinarith [Nat.cast_nonneg (α := ℝ) (x + 1)]
    · intro hi1 _
      have hinv_lt : Real.krawtchoukEval 2 n i x / Real.krawtchoukEval 2 n i (x + 1) <
          (krasikovL n i (x + 1))⁻¹ := by
        rw [div_lt_iff₀ hKx1_pos, inv_mul_eq_div, lt_div_iff₀ hL_x1_pos, mul_comm,
          ← lt_div_iff₀ hKx_pos]
        exact (hanti.2 hi1).trans_le hKx_ge
      rw [hratio_eq, hL_eq]
      refine div_lt_div_of_pos_right ?_ hnx1
      have hx1_pos : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos x)
      nlinarith

/-- **Claim (`claim:K-lb`, sharp form)**: for `2 i ≤ n`, `2 ℓ ≤ n`, and
`4 ℓ (n - ℓ) ≤ (n - 2 i)^2`, `K(i, ℓ) ≥ C(n, i) * ((n - 2 i) / (2 n))^ℓ`. -/
theorem krawtchoukEval_two_ge_choose_mul_pow {n i ℓ : ℕ} (hi : 2 * i ≤ n) (hℓ : 2 * ℓ ≤ n)
    (hdisc : 4 * (ℓ : ℝ) * ((n : ℝ) - ℓ) ≤ ((n : ℝ) - 2 * i) ^ 2) :
    (n.choose i : ℝ) * (((n : ℝ) - 2 * i) / (2 * n)) ^ ℓ ≤ Real.krawtchoukEval 2 n i ℓ := by
  by_cases hi_eq : 2 * i = n
  · have hzero : (n : ℝ) - 2 * i = 0 := by
      have : (2 * i : ℝ) = n := by exact_mod_cast hi_eq
      linarith
    have hℓ0 : ℓ = 0 := by
      rw [hzero] at hdisc
      have h1 : 4 * (ℓ : ℝ) * ((n : ℝ) - ℓ) ≤ 0 := by linarith
      have h2 : (2 * ℓ : ℝ) ≤ n := by exact_mod_cast hℓ
      have h3 : (ℓ : ℝ) = 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
      exact_mod_cast h3
    subst hℓ0
    rw [Real.krawtchoukEval_zero_wt, pow_zero, mul_one]
    norm_num
  · have hi_lt : 2 * i < n := lt_of_le_of_ne hi hi_eq
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hd_nn : 0 ≤ ((n : ℝ) - 2 * i) / (2 * n) := by
      have : (2 * i : ℝ) < n := by exact_mod_cast hi_lt
      positivity
    suffices hind : ∀ x ≤ ℓ,
        (n.choose i : ℝ) * (((n : ℝ) - 2 * i) / (2 * n)) ^ x ≤ Real.krawtchoukEval 2 n i x from
      hind ℓ le_rfl
    intro x
    induction x with
    | zero =>
      intro _
      rw [Real.krawtchoukEval_zero_wt, pow_zero, mul_one]
      norm_num
    | succ x ih =>
      intro hx_le
      have hx2 : 2 * x ≤ n := by omega
      have hdisc_x : 4 * (x : ℝ) * ((n : ℝ) - x) ≤ ((n : ℝ) - 2 * i) ^ 2 := by
        have h1 : (x : ℝ) ≤ ℓ := Nat.cast_le.2 (by omega)
        have h2 : (2 * ℓ : ℝ) ≤ n := by exact_mod_cast hℓ
        nlinarith
      obtain ⟨hKx_pos, hL_ge, hrat_ge, _⟩ := krasikov_ratio_ge hi_lt hx2 hdisc_x
      have hstep : (((n : ℝ) - 2 * i) / (2 * n)) * Real.krawtchoukEval 2 n i x ≤
          Real.krawtchoukEval 2 n i (x + 1) := by
        have h := (hL_ge.trans hrat_ge)
        rwa [le_div_iff₀ hKx_pos] at h
      calc (n.choose i : ℝ) * (((n : ℝ) - 2 * i) / (2 * n)) ^ (x + 1)
          = (((n : ℝ) - 2 * i) / (2 * n)) *
              ((n.choose i : ℝ) * (((n : ℝ) - 2 * i) / (2 * n)) ^ x) := by rw [pow_succ]; ring
        _ ≤ (((n : ℝ) - 2 * i) / (2 * n)) * Real.krawtchoukEval 2 n i x :=
            mul_le_mul_of_nonneg_left (ih (by omega)) hd_nn
        _ ≤ Real.krawtchoukEval 2 n i (x + 1) := hstep

/-- **Claim (`claim:sK-lb`, sharp form)**: for `2 k ≤ n`, `2 w ≤ n` (so `t = n - 2 w ≥ 0`), and
`t ≥ 2 √(k (n - k))`, `N\sK_n(k, t) ≥ (t / (2 n))^k`. -/
theorem normKrawtchouk_ge_pow {n k w : ℕ} (hk : 2 * k ≤ n) (hw : 2 * w ≤ n)
    (ht : 2 * Real.sqrt ((k : ℝ) * ((n : ℝ) - k)) ≤ (n : ℝ) - 2 * w) :
    (((n : ℝ) - 2 * w) / (2 * n)) ^ k ≤ normKrawtchouk n k w := by
  have hdisc : 4 * (k : ℝ) * ((n : ℝ) - k) ≤ ((n : ℝ) - 2 * w) ^ 2 := by
    have hkn : 0 ≤ (k : ℝ) * ((n : ℝ) - k) := by
      have : (k : ℝ) ≤ n := Nat.cast_le.2 (by omega)
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hsq := pow_le_pow_left₀ (by positivity) ht 2
    rw [mul_pow, Real.sq_sqrt hkn] at hsq
    linarith
  have hK := krawtchoukEval_two_ge_choose_mul_pow hw hk hdisc
  have hdual := krawtchoukEval_two_duality (n := n) (ℓ := k) (w := w)
  have hcw : (0 : ℝ) < (n.choose w : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hck : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  rw [normKrawtchouk_eq_div, le_div_iff₀ hck]
  have hmul := mul_le_mul_of_nonneg_left hK hck.le
  rw [← hdual] at hmul
  have : (n.choose w : ℝ) * ((((n : ℝ) - 2 * w) / (2 * n)) ^ k * (n.choose k : ℝ)) ≤
      (n.choose w : ℝ) * Real.krawtchoukEval 2 n k w := by linarith
  exact le_of_mul_le_mul_left this hcw

/-- **Even-degree two-sided version of `claim:sK-lb`**: for even degree `2 k ≤ n` and ANY `w ≤ n`
with `|n - 2 w| ≥ 2 √(2 k (n - 2 k))`, `N\sK_n(2k, n - 2w) ≥ (|n - 2 w| / (2 n))^(2 k)`. -/
theorem normKrawtchouk_even_ge_pow {n k w : ℕ} (hk : 4 * k ≤ n) (hw : w ≤ n)
    (ht : 2 * Real.sqrt ((2 * k : ℝ) * ((n : ℝ) - 2 * k)) ≤ |(n : ℝ) - 2 * w|) :
    (|(n : ℝ) - 2 * w| / (2 * n)) ^ (2 * k) ≤ normKrawtchouk n (2 * k) w := by
  by_cases h2w : 2 * w ≤ n
  · have hnn : 0 ≤ (n : ℝ) - 2 * w := by
      have : (2 * w : ℝ) ≤ n := by exact_mod_cast h2w
      linarith
    rw [abs_of_nonneg hnn] at ht ⊢
    exact normKrawtchouk_ge_pow (by omega) h2w (by simpa [Nat.cast_mul, Nat.cast_ofNat] using ht)
  · have h2w' : 2 * (n - w) ≤ n := by omega
    have hneg : (n : ℝ) - 2 * w ≤ 0 := by
      have : (n : ℝ) < 2 * w := by exact_mod_cast (not_le.1 h2w)
      linarith
    have hsub : (n : ℝ) - 2 * ((n - w : ℕ) : ℝ) = |(n : ℝ) - 2 * w| := by
      rw [Nat.cast_sub hw, abs_of_nonpos hneg]; ring
    rw [normKrawtchouk_eq_div, ← krawtchoukEval_two_sub_of_even hw (even_two_mul k),
      ← normKrawtchouk_eq_div]
    rw [← hsub] at ht ⊢
    exact normKrawtchouk_ge_pow (by omega) h2w' (by simpa [Nat.cast_mul, Nat.cast_ofNat] using ht)

/-! ### Explicit counterexamples to unguarded Krasikov / `claim:K-lb` / `claim:sK-lb` -/

/-- Counterexample showing Krasikov's strict inequality fails at `ℓ = 0` (`n = 4, i = 1, ℓ = 0`),
where both sides equal `1 / 2`. -/
theorem krasikov_strict_zero_counterexample :
    let n : ℕ := 4; let i : ℕ := 1; let ℓ : ℕ := 0
    ((n : ℝ) - 2 * i) ^ 2 ≥ 4 * (ℓ : ℝ) * ((n : ℝ) - ℓ) ∧
      ¬(Real.krawtchoukEval 2 n i (ℓ + 1) / Real.krawtchoukEval 2 n i ℓ > krasikovL n i ℓ) := by
  have hk0 : Real.krawtchoukEval 2 4 1 0 = 4 := by
    rw [Real.krawtchoukEval_def]; norm_num [Finset.sum_range_succ]
  have hk1 : Real.krawtchoukEval 2 4 1 1 = 2 := by
    rw [Real.krawtchoukEval_def]; norm_num [Finset.sum_range_succ]
  simp only [krasikovL, hk0, hk1]
  constructor
  · norm_num
  · rw [not_lt]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num

/-- Counterexample showing `claim:sK-lb` fails without the `2 k ≤ n` guard:
at `n = 10, k = 8, w = 1` (`t = 8 ≥ 2 √(8 * 2) = 8`), `N\sK_10(8, 8) = -3 / 5 < 0`. -/
theorem claim_sK_lb_unguarded_counterexample :
    2 * Real.sqrt ((8 : ℝ) * ((10 : ℝ) - 8)) ≤ (10 : ℝ) - 2 * 1 ∧
      normKrawtchouk 10 8 1 < (((10 : ℝ) - 2 * 1) / (2 * 10)) ^ 8 := by
  have hK : Real.krawtchoukEval 2 10 8 1 = -27 := by
    rw [Real.krawtchoukEval_def]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have hC : (10 : ℕ).choose 8 = 45 := by decide
  constructor
  · have hsqrt : Real.sqrt ((8 : ℝ) * ((10 : ℝ) - 8)) = 4 := by
      rw [show (8 : ℝ) * ((10 : ℝ) - 8) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  · rw [normKrawtchouk_eq_div, hK, hC]
    norm_num

/-- Counterexample showing `claim:K-lb` fails without the `2 ℓ ≤ n` guard:
at `n = 10, i = 1, ℓ = 8` (`t = 4 ≥ √(8 * 2) = 4`), `K(1, 8) = -6 < 0`. -/
theorem claim_K_lb_unguarded_counterexample :
    Real.sqrt ((8 : ℝ) * ((10 : ℝ) - 8)) ≤ (4 : ℝ) ∧
      Real.krawtchoukEval 2 10 1 8 < ((10 : ℕ).choose 1 : ℝ) * ((4 : ℝ) / 10) ^ 8 := by
  have hK : Real.krawtchoukEval 2 10 1 8 = -6 := by
    rw [Real.krawtchoukEval_def]
    norm_num [Finset.sum_range_succ]
  constructor
  · rw [show (8 : ℝ) * ((10 : ℝ) - 8) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [hK]
    norm_num

end Papers.arxiv_2405_13143
