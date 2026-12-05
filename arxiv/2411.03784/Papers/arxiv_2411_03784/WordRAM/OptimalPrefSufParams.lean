module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Optimal prefix-suffix
   queries with applications", arXiv:2411.03784, https://arxiv.org/abs/2411.03784. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03784.WordRAM.LinearPrefSuf
public import Papers.arxiv_2411_03784.WordRAM.PackedZBuild

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Optimal Prefix-Suffix Space Budget, Parameters, and Frame Lemmas

This module defines the exact word-space budget `optimalPrefSufSpace`, the unified two-regime
memory representation predicate `OptimalPrefSufRep`, and the Word-RAM parameter computation
subroutine `optBuildParamsCode` used by `optimalPrefSufBuildCode` for Theorem 1
(`\label{the:main}`, `main.tex:55-58`).

## Main definitions

* `Papers.arxiv_2411_03784.optimalPrefSufSpace`: exact word-space budget `O(n / log_σ n)`.
* `Papers.arxiv_2411_03784.OptimalPrefSufRep`: unified two-regime Word-RAM memory invariant.
* `Papers.arxiv_2411_03784.OptBuildReg`, `Papers.arxiv_2411_03784.optBuildParamsCode`:
  register convention and `O(log σ + log n)`-step parameter computation subroutine.

## Main results

* `Papers.arxiv_2411_03784.optimalPrefSufSpace_le`:
  `optimalPrefSufSpace n σ ≤ 2000 * (n / log_σ n)`.
* `Papers.arxiv_2411_03784.optBuildTime_regime1_le`,
  `Papers.arxiv_2411_03784.optBuildTime_regime2_le`: `≤ 500000 * (n / log_σ n)` time bounds.
* `Papers.arxiv_2411_03784.optBuildParamsCode_exec`: computes `charBits σ`, `tauParam n σ`,
  and `(n + K - 1) / K` without modifying memory.
* `Papers.arxiv_2411_03784.packedZRep_frame`: memory framing lemma for `PackedZRep` and
  `PackedZFits`.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.Algorithms.Lean.KMP

/-! ## Asymptotic helper lemmas -/

private theorem one_le_div_logb {n σ : ℕ} (hn : 2 ≤ n) (hσ : 2 ≤ σ) :
    (1 : ℝ) ≤ (n : ℝ) / Real.logb (σ : ℝ) (n : ℝ) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogσ_pos : (0 : ℝ) < Real.log (σ : ℝ) := Real.log_pos (by exact_mod_cast hσ)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlogb_pos : (0 : ℝ) < Real.logb (σ : ℝ) (n : ℝ) := by rw [Real.logb]; positivity
  have hlogbσ_ge1 : (1 : ℝ) ≤ Real.logb 2 (σ : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num; exact_mod_cast hσ
  have hlogbn_le_n : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  have hlogb_eq : Real.logb (σ : ℝ) (n : ℝ) = Real.logb 2 (n : ℝ) / Real.logb 2 (σ : ℝ) := by
    simp only [Real.logb]; field_simp
  have hlogb_le : Real.logb (σ : ℝ) (n : ℝ) ≤ (n : ℝ) := by
    rw [hlogb_eq, div_le_iff₀ (by linarith)]
    have : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  rwa [le_div_iff₀ hlogb_pos, one_mul]

private theorem charBits_le_two_mul_div_logb {n σ : ℕ} (hn : 2 ≤ n) (hσ : 2 ≤ σ) :
    (charBits σ : ℝ) ≤ 2 * ((n : ℝ) / Real.logb (σ : ℝ) (n : ℝ)) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogσ_pos : (0 : ℝ) < Real.log (σ : ℝ) := Real.log_pos (by exact_mod_cast hσ)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlogb2σ_pos : (0 : ℝ) < Real.logb 2 (σ : ℝ) := by rw [Real.logb]; positivity
  have hlogb2n_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by rw [Real.logb]; positivity
  have hlogb_pos : (0 : ℝ) < Real.logb (σ : ℝ) (n : ℝ) := by rw [Real.logb]; positivity
  have hclog_ge1 : 1 ≤ Nat.clog 2 σ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have := Nat.le_pow_clog (b := 2) (by decide) σ; rw [h0, pow_zero] at this; omega)
  have hb_eq : charBits σ = Nat.clog 2 σ := max_eq_right hclog_ge1
  have hpow_lt : (2 : ℝ) ^ (Nat.clog 2 σ - 1 : ℕ) < (σ : ℝ) := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 (by omega : 1 < σ)
  have h1_le_logb : (1 : ℝ) ≤ Real.logb 2 (σ : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num; exact_mod_cast hσ
  have hpred_le : ((Nat.clog 2 σ - 1 : ℕ) : ℝ) ≤ Real.logb 2 (σ : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact le_of_lt hpow_lt
  have hcast : ((Nat.clog 2 σ - 1 : ℕ) : ℝ) = (Nat.clog 2 σ : ℝ) - 1 := by
    rw [Nat.cast_sub hclog_ge1, Nat.cast_one]
  have hb_le : (charBits σ : ℝ) ≤ 2 * Real.logb 2 (σ : ℝ) := by rw [hb_eq]; linarith
  have hlogbn_le_n : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  have hlogb_eq : Real.logb (σ : ℝ) (n : ℝ) = Real.logb 2 (n : ℝ) / Real.logb 2 (σ : ℝ) := by
    simp only [Real.logb]; field_simp
  have hprod : (charBits σ : ℝ) * Real.logb (σ : ℝ) (n : ℝ) ≤ 2 * (n : ℝ) := by
    rw [hlogb_eq]
    have h1 : (charBits σ : ℝ) * (Real.logb 2 (n : ℝ) / Real.logb 2 (σ : ℝ)) ≤
        (2 * Real.logb 2 (σ : ℝ)) * (Real.logb 2 (n : ℝ) / Real.logb 2 (σ : ℝ)) :=
      mul_le_mul_of_nonneg_right hb_le (by positivity)
    have h2 : (2 * Real.logb 2 (σ : ℝ)) * (Real.logb 2 (n : ℝ) / Real.logb 2 (σ : ℝ)) =
        2 * Real.logb 2 (n : ℝ) := by field_simp
    linarith
  rw [mul_div_assoc', le_div_iff₀ hlogb_pos]
  exact hprod

private theorem sq_le_two_mul_two_pow (k : ℕ) : k * k ≤ 2 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _ | _ | _ | _ | k
    · decide
    · decide
    · decide
    · decide
    · have h2k : 2 * (k + 4) + 1 ≤ (k + 4) * (k + 4) := by nlinarith
      rw [pow_succ]
      nlinarith

private theorem natLog_le_four_mul_div_logb {n σ : ℕ} (hn : 2 ≤ n) (hσ : 2 ≤ σ) :
    (Nat.log 2 n : ℝ) ≤ 4 * ((n : ℝ) / Real.logb (σ : ℝ) (n : ℝ)) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogσ_pos : (0 : ℝ) < Real.log (σ : ℝ) := Real.log_pos (by exact_mod_cast hσ)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlogb_pos : (0 : ℝ) < Real.logb (σ : ℝ) (n : ℝ) := by rw [Real.logb]; positivity
  have h1_le_logbσ : (1 : ℝ) ≤ Real.logb 2 (σ : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num; exact_mod_cast hσ
  have hlog_ge1 : 1 ≤ Nat.log 2 n := Nat.log_pos (by decide) hn
  have hlt_real : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1 : ℕ) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide) n
  have hlog2n_le : Real.logb 2 (n : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) := by
    have hle : Real.logb 2 (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
      exact le_of_lt hlt_real
    have h1 : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlog_ge1
    push_cast at hle; linarith
  have hlogb_eq : Real.logb (σ : ℝ) (n : ℝ) = Real.logb 2 (n : ℝ) / Real.logb 2 (σ : ℝ) := by
    simp only [Real.logb]; field_simp
  have hlogb_le : Real.logb (σ : ℝ) (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [hlogb_eq, div_le_iff₀ (by linarith)]
    have hnn : (0 : ℝ) ≤ Real.logb 2 (n : ℝ) := by rw [Real.logb]; positivity
    nlinarith
  have hsq : Nat.log 2 n * Nat.log 2 n ≤ 2 * n := by
    have h1 := sq_le_two_mul_two_pow (Nat.log 2 n)
    have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    omega
  have hsq_real : (Nat.log 2 n : ℝ) * (Nat.log 2 n : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hsq
  have hprod : (Nat.log 2 n : ℝ) * Real.logb (σ : ℝ) (n : ℝ) ≤ 4 * (n : ℝ) := by
    have h1 : (Nat.log 2 n : ℝ) * Real.logb (σ : ℝ) (n : ℝ) ≤
        (Nat.log 2 n : ℝ) * (2 * (Nat.log 2 n : ℝ)) :=
      mul_le_mul_of_nonneg_left (hlogb_le.trans hlog2n_le) (by positivity)
    linarith
  rw [mul_div_assoc', le_div_iff₀ hlogb_pos]
  exact hprod

private theorem numBlk_le_five_div_tau {n τ : ℕ} (hτ : 3 ≤ τ) :
    (n + τ / 3 - 1) / (τ / 3) ≤ 5 * (n / τ) + 5 := by
  set s := τ / 3
  have hs_pos : 0 < s := by omega
  have hτ_le_5s : τ ≤ 5 * s := by omega
  have hn_lt : n < (n / τ + 1) * τ := by
    rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ n (by omega)
  have hmul : (n / τ + 1) * τ ≤ (n / τ + 1) * (5 * s) := Nat.mul_le_mul_left _ hτ_le_5s
  have hsum : n + s - 1 < (5 * (n / τ) + 6) * s := by
    have : (n / τ + 1) * (5 * s) + s = (5 * (n / τ) + 6) * s := by ring
    omega
  have hdiv := (Nat.div_lt_iff_lt_mul hs_pos).mpr hsum
  omega

private theorem numW_le_div_tau_add_one {n τ : ℕ} (hτ : 1 ≤ τ) :
    (n + τ - 1) / τ ≤ n / τ + 1 := by
  have hn_lt : n < (n / τ + 1) * τ := by
    rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ n hτ
  have hsum : n + τ - 1 < (n / τ + 2) * τ := by
    have : (n / τ + 1) * τ + τ = (n / τ + 2) * τ := by ring
    omega
  have hdiv := (Nat.div_lt_iff_lt_mul hτ).mpr hsum
  omega

/-! ## Space budget and unified representation predicate -/

/-- Exact word-space budget `optimalPrefSufSpace n σ` used by `optimalPrefSufBuildCode`
(including temporary build scratch):
* Regime 1 (`tauParam n σ < 3`): `4 * n + 3` words (`1` tag + `3 * n + 2` for `LinearPrefSufRep`
  + `n` scratch words for unpacking `T`).
* Regime 2 (`3 ≤ tauParam n σ`): `27 + 2 * numW + 2 ^ (τ * b) + 5 * numBlk + 2 * τ +
  2 ^ ((τ + τ / 3) * b)` words. -/
@[expose] def optimalPrefSufSpace (n σ : ℕ) : ℕ :=
  let b := charBits σ
  let τ := tauParam n σ
  if τ < 3 then
    4 * n + 3
  else
    let s := τ / 3
    let numW := (n + τ - 1) / τ
    let numBlk := (n + s - 1) / s
    27 + 2 * numW + 2 ^ (τ * b) + 5 * numBlk + 2 * τ + 2 ^ ((τ + s) * b)

/-- Closed-form value of `optimalPrefSufSpace n σ` in Regime 1 (`tauParam n σ < 3`). -/
theorem optimalPrefSufSpace_of_lt {n σ : ℕ} (hlt : tauParam n σ < 3) :
    optimalPrefSufSpace n σ = 4 * n + 3 := by
  unfold optimalPrefSufSpace; dsimp only; simp only [hlt, ↓reduceIte]

/-- Closed-form value of `optimalPrefSufSpace n σ` in Regime 2 (`3 ≤ tauParam n σ`). -/
theorem optimalPrefSufSpace_of_ge {n σ : ℕ} (hge : 3 ≤ tauParam n σ) :
    let b := charBits σ
    let τ := tauParam n σ
    let s := τ / 3
    optimalPrefSufSpace n σ =
      27 + 2 * ((n + τ - 1) / τ) + 2 ^ (τ * b) + 5 * ((n + s - 1) / s) + 2 * τ +
        2 ^ ((τ + s) * b) := by
  unfold optimalPrefSufSpace; dsimp only
  simp only [show ¬ (tauParam n σ < 3) by omega, ↓reduceIte]

/-- `optimalPrefSufSpace n σ ≤ 2000 * (n / log_σ n)` for all `n ≥ 2` and `σ ≥ 2`. -/
theorem optimalPrefSufSpace_le {n σ : ℕ} (hn : 2 ≤ n) (hσ : 2 ≤ σ) :
    (optimalPrefSufSpace n σ : ℝ) ≤ 2000 * ((n : ℝ) / Real.logb (σ : ℝ) (n : ℝ)) := by
  set R := (n : ℝ) / Real.logb (σ : ℝ) (n : ℝ)
  have h1R : (1 : ℝ) ≤ R := one_le_div_logb hn hσ
  have hdt := div_tau_le_mul_div_logb hn hσ
  by_cases hlt : tauParam n σ < 3
  · rw [optimalPrefSufSpace_of_lt hlt]
    have hnR : (n : ℝ) ≤ 96 * R := hdt.1 hlt
    push_cast
    linarith
  · have hτ3 : 3 ≤ tauParam n σ := Nat.le_of_not_lt hlt
    rw [optimalPrefSufSpace_of_ge hτ3]
    set b := charBits σ
    set τ := tauParam n σ
    set s := τ / 3
    set D := n / τ
    have hpow := pow_table_le_div_tau hτ3
    change 2 ^ ((τ + s) * b) ≤ D ∧ 2 ^ (τ * b) ≤ D ∧ τ ≤ D at hpow
    have hnw : (n + τ - 1) / τ ≤ D + 1 := numW_le_div_tau_add_one (by omega)
    have hnb : (n + s - 1) / s ≤ 5 * D + 5 := numBlk_le_five_div_tau hτ3
    have hsp_nat : 27 + 2 * ((n + τ - 1) / τ) + 2 ^ (τ * b) + 5 * ((n + s - 1) / s) + 2 * τ +
        2 ^ ((τ + s) * b) ≤ 31 * D + 54 := by
      have h1 := hpow.1; have h2 := hpow.2.1; have h3 := hpow.2.2; omega
    have hsp_real : ((27 + 2 * ((n + τ - 1) / τ) + 2 ^ (τ * b) + 5 * ((n + s - 1) / s) + 2 * τ +
        2 ^ ((τ + s) * b) : ℕ) : ℝ) ≤ 31 * (D : ℝ) + 54 := by exact_mod_cast hsp_nat
    have hD_le : (D : ℝ) ≤ (n : ℝ) / (τ : ℝ) := Nat.cast_div_le
    have hnt_R : (n : ℝ) / (τ : ℝ) ≤ 48 * R := hdt.2 hτ3
    linarith

/-- Asymptotic preprocessing time bound for Regime 1 (`tauParam n σ < 3`). -/
theorem optBuildTime_regime1_le {n σ : ℕ} (hn : 2 ≤ n) (hσ : 2 ≤ σ) (hlt : tauParam n σ < 3) :
    ((5 * charBits σ + 5 * Nat.log 2 n + 200 * n + 120 : ℕ) : ℝ) ≤
      500000 * ((n : ℝ) / Real.logb (σ : ℝ) (n : ℝ)) := by
  set R := (n : ℝ) / Real.logb (σ : ℝ) (n : ℝ)
  have h1R : (1 : ℝ) ≤ R := one_le_div_logb hn hσ
  have hbR : (charBits σ : ℝ) ≤ 2 * R := charBits_le_two_mul_div_logb hn hσ
  have hLR : (Nat.log 2 n : ℝ) ≤ 4 * R := natLog_le_four_mul_div_logb hn hσ
  have hnR : (n : ℝ) ≤ 96 * R := (div_tau_le_mul_div_logb hn hσ).1 hlt
  push_cast
  linarith

/-- Asymptotic preprocessing time bound for Regime 2 (`3 ≤ tauParam n σ`). -/
theorem optBuildTime_regime2_le {n σ : ℕ} (hn : 2 ≤ n) (hσ : 2 ≤ σ) (hτ3 : 3 ≤ tauParam n σ) :
    let b := charBits σ
    let τ := tauParam n σ
    let s := τ / 3
    ((5 * b + 5 * Nat.log 2 n + 50 * 2 ^ ((τ + s) * b) + 32 * 2 ^ (τ * b) +
        1640 * ((n + s - 1) / s) + 120 * ((n + τ - 1) / τ) + 500 * (n / τ) + 500 * τ + 1330 :
        ℕ) : ℝ) ≤
      500000 * ((n : ℝ) / Real.logb (σ : ℝ) (n : ℝ)) := by
  set b := charBits σ
  set τ := tauParam n σ
  set s := τ / 3
  set D := n / τ
  set R := (n : ℝ) / Real.logb (σ : ℝ) (n : ℝ)
  have h1R : (1 : ℝ) ≤ R := one_le_div_logb hn hσ
  have hbR : (b : ℝ) ≤ 2 * R := charBits_le_two_mul_div_logb hn hσ
  have hLR : (Nat.log 2 n : ℝ) ≤ 4 * R := natLog_le_four_mul_div_logb hn hσ
  have hpow := pow_table_le_div_tau hτ3
  change 2 ^ ((τ + s) * b) ≤ D ∧ 2 ^ (τ * b) ≤ D ∧ τ ≤ D at hpow
  have hnw : (n + τ - 1) / τ ≤ D + 1 := numW_le_div_tau_add_one (by omega)
  have hnb : (n + s - 1) / s ≤ 5 * D + 5 := numBlk_le_five_div_tau hτ3
  have ht_nat : 5 * b + 5 * Nat.log 2 n + 50 * 2 ^ ((τ + s) * b) + 32 * 2 ^ (τ * b) +
      1640 * ((n + s - 1) / s) + 120 * ((n + τ - 1) / τ) + 500 * D + 500 * τ + 1330 ≤
      5 * b + 5 * Nat.log 2 n + 9402 * D + 9650 := by
    have h1 := hpow.1; have h2 := hpow.2.1; have h3 := hpow.2.2; omega
  have ht_r1 : ((5 * b + 5 * Nat.log 2 n + 50 * 2 ^ ((τ + s) * b) + 32 * 2 ^ (τ * b) +
      1640 * ((n + s - 1) / s) + 120 * ((n + τ - 1) / τ) + 500 * D + 500 * τ + 1330 : ℕ) : ℝ) ≤
      5 * (b : ℝ) + 5 * (Nat.log 2 n : ℝ) + 9402 * (D : ℝ) + 9650 := by
    exact_mod_cast ht_nat
  have hD_le : (D : ℝ) ≤ (n : ℝ) / (τ : ℝ) := Nat.cast_div_le
  have hnt_R : (n : ℝ) / (τ : ℝ) ≤ 48 * R := (div_tau_le_mul_div_logb hn hσ).2 hτ3
  linarith

/-- Unified Word-RAM memory representation predicate for Theorem 1 (`optimalPrefSufBuildCode` /
`optimalPrefSufQueryCode`). -/
@[expose] def OptimalPrefSufRep (w dsBase σ : ℕ) (T : List ℕ) (mem : ℕ → ℕ) : Prop :=
  2 ≤ T.length ∧ 2 ≤ σ ∧
  let b := charBits σ
  let τ := tauParam T.length σ
  if τ < 3 then
    mem dsBase = 0 ∧
    LinearPrefSufRep (dsBase + 1) T mem ∧
    Fits w (dsBase + 3 * T.length + 3)
  else
    mem dsBase = 1 ∧
    PackedZRep (mem (dsBase + 1)) b τ T mem ∧
    PackedZFits w (mem (dsBase + 1)) b τ T mem ∧
    PackedZRep (mem (dsBase + 2)) b τ T.reverse mem ∧
    PackedZFits w (mem (dsBase + 2)) b τ T.reverse mem ∧
    Fits w (dsBase + 3) ∧
    Fits w (2 * T.length + 2)

/-- Constructor for `OptimalPrefSufRep` in Regime 1 (`tauParam |T| σ < 3`). -/
theorem OptimalPrefSufRep.mk_regime1 {w dsBase σ : ℕ} {T : List ℕ} {mem : ℕ → ℕ}
    (hn : 2 ≤ T.length) (hσ : 2 ≤ σ) (hlt : tauParam T.length σ < 3)
    (htag : mem dsBase = 0) (hlin : LinearPrefSufRep (dsBase + 1) T mem)
    (hfit : Fits w (dsBase + 3 * T.length + 3)) :
    OptimalPrefSufRep w dsBase σ T mem := by
  unfold OptimalPrefSufRep; refine ⟨hn, hσ, ?_⟩; dsimp only; simp only [hlt, ↓reduceIte]
  exact ⟨htag, hlin, hfit⟩

/-- Constructor for `OptimalPrefSufRep` in Regime 2 (`3 ≤ tauParam |T| σ`). -/
theorem OptimalPrefSufRep.mk_regime2 {w dsBase σ : ℕ} {T : List ℕ} {mem : ℕ → ℕ}
    (hn : 2 ≤ T.length) (hσ : 2 ≤ σ) (hge : 3 ≤ tauParam T.length σ)
    (htag : mem dsBase = 1)
    (hrepF : PackedZRep (mem (dsBase + 1)) (charBits σ) (tauParam T.length σ) T mem)
    (hfitF : PackedZFits w (mem (dsBase + 1)) (charBits σ) (tauParam T.length σ) T mem)
    (hrepR : PackedZRep (mem (dsBase + 2)) (charBits σ) (tauParam T.length σ) T.reverse mem)
    (hfitR : PackedZFits w (mem (dsBase + 2)) (charBits σ) (tauParam T.length σ) T.reverse mem)
    (hfit3 : Fits w (dsBase + 3)) (hfitN : Fits w (2 * T.length + 2)) :
    OptimalPrefSufRep w dsBase σ T mem := by
  unfold OptimalPrefSufRep; refine ⟨hn, hσ, ?_⟩; dsimp only
  simp only [show ¬ (tauParam T.length σ < 3) by omega, ↓reduceIte]
  exact ⟨htag, hrepF, hfitF, hrepR, hfitR, hfit3, hfitN⟩

/-- Eliminator for `OptimalPrefSufRep` in Regime 1 (`tauParam |T| σ < 3`). -/
theorem OptimalPrefSufRep.elim_regime1 {w dsBase σ : ℕ} {T : List ℕ} {mem : ℕ → ℕ}
    (h : OptimalPrefSufRep w dsBase σ T mem) (hlt : tauParam T.length σ < 3) :
    2 ≤ T.length ∧ 2 ≤ σ ∧ mem dsBase = 0 ∧
      LinearPrefSufRep (dsBase + 1) T mem ∧ Fits w (dsBase + 3 * T.length + 3) := by
  obtain ⟨hn, hσ, hbody⟩ := h
  dsimp only at hbody; simp only [hlt, ↓reduceIte] at hbody
  exact ⟨hn, hσ, hbody⟩

/-- Eliminator for `OptimalPrefSufRep` in Regime 2 (`3 ≤ tauParam |T| σ`). -/
theorem OptimalPrefSufRep.elim_regime2 {w dsBase σ : ℕ} {T : List ℕ} {mem : ℕ → ℕ}
    (h : OptimalPrefSufRep w dsBase σ T mem) (hge : 3 ≤ tauParam T.length σ) :
    2 ≤ T.length ∧ 2 ≤ σ ∧ mem dsBase = 1 ∧
      PackedZRep (mem (dsBase + 1)) (charBits σ) (tauParam T.length σ) T mem ∧
      PackedZFits w (mem (dsBase + 1)) (charBits σ) (tauParam T.length σ) T mem ∧
      PackedZRep (mem (dsBase + 2)) (charBits σ) (tauParam T.length σ) T.reverse mem ∧
      PackedZFits w (mem (dsBase + 2)) (charBits σ) (tauParam T.length σ) T.reverse mem ∧
      Fits w (dsBase + 3) ∧ Fits w (2 * T.length + 2) := by
  obtain ⟨hn, hσ, hbody⟩ := h
  dsimp only at hbody; simp only [show ¬ (tauParam T.length σ < 3) by omega, ↓reduceIte] at hbody
  exact ⟨hn, hσ, hbody⟩

/-! ## Small bit-width and integer-log Word-RAM subroutines -/

namespace BitLogReg
private abbrev rIn : Fin 5 := 0
private abbrev rOut : Fin 5 := 1
private abbrev rCur : Fin 5 := 2
private abbrev rLim : Fin 5 := 3
private abbrev rOne : Fin 5 := 4
end BitLogReg

private def computeCharBitsCode : Code .standard 5 :=
  open BitLogReg in
  .seq (ram[ rOne ← #1; rLim ← #0; rCur ← rIn - rOne; rOut ← #0 ])
    (.loop (.lt rLim rCur) (ram[ rCur ← rCur >>> rOne; rOut ← rOut + rOne ]))

private def computeLog2Code : Code .standard 5 :=
  open BitLogReg in
  .seq (ram[ rOne ← #1; rCur ← rIn; rOut ← #0 ])
    (.loop (.lt rOne rCur) (ram[ rCur ← rCur >>> rOne; rOut ← rOut + rOne ]))

private theorem computeCharBitsCode_exec {w σ : ℕ} (x : Data 5)
    (hσ : 2 ≤ σ) (hIn : x.regs BitLogReg.rIn = σ) (hf_σ : Fits w σ) :
    ∃ y, ExecWithin w computeCharBitsCode x y (5 * charBits σ + 6) ∧
      y.regs BitLogReg.rOut = charBits σ ∧ y.mem = x.mem := by
  have hclog_ge1 : 1 ≤ Nat.clog 2 σ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have := Nat.le_pow_clog (b := 2) (by decide) σ; rw [h0, pow_zero] at this; omega)
  have hb_eq : charBits σ = Nat.clog 2 σ := max_eq_right hclog_ge1
  have hf0 : Fits w 0 := hf_σ.of_le (by omega)
  have hf1 : Fits w 1 := hf_σ.of_le (by omega)
  have hcb_le_σ : Nat.clog 2 σ ≤ σ :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  let I (z : Data 5) : Prop :=
    z.regs BitLogReg.rOne = 1 ∧ z.regs BitLogReg.rLim = 0 ∧
    z.regs BitLogReg.rOut ≤ Nat.clog 2 σ ∧
    z.regs BitLogReg.rCur = (σ - 1) / 2 ^ (z.regs BitLogReg.rOut) ∧
    z.mem = x.mem
  let Φ (z : Data 5) : ℕ := 5 * (Nat.clog 2 σ - z.regs BitLogReg.rOut)
  have hi : ∃ x₀, ExecWithin (B := .standard) w
      (ram[ BitLogReg.rOne ← #1; BitLogReg.rLim ← #0;
            BitLogReg.rCur ← BitLogReg.rIn - BitLogReg.rOne; BitLogReg.rOut ← #0 ]) x x₀ 4 ∧
      I x₀ ∧ x₀.regs BitLogReg.rOut = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [hIn, hf0, hf1, hf_σ.of_le (by omega : σ - 1 ≤ _)]
    exact ⟨⟨by wram_simp, by wram_simp, by wram_simp; exact Nat.zero_le _,
      by wram_simp; simp, rfl⟩, by wram_simp⟩
  obtain ⟨x₀, he_i, hIx₀, hx₀_out⟩ := hi
  have hstep : ∀ z, I z → (Cond.lt BitLogReg.rLim BitLogReg.rCur).Holds z →
      ∃ z' T, ExecWithin w
        (ram[ BitLogReg.rCur ← BitLogReg.rCur >>> BitLogReg.rOne;
              BitLogReg.rOut ← BitLogReg.rOut + BitLogReg.rOne ]) z z' T ∧
        I z' ∧ T + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨hz1, hz0, hzle, hzcur, hzmem⟩ hc
    set k := z.regs BitLogReg.rOut
    have hcur_pos : 0 < (σ - 1) / 2 ^ k := by simpa only [Cond.holds_lt, hz0, hzcur] using hc
    have hnot_le : ¬ (σ ≤ 2 ^ k) := by
      intro hle
      have h0 : (σ - 1) / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
      omega
    have hk_lt : k < Nat.clog 2 σ := by
      by_contra hge
      exact hnot_le ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (Nat.le_of_not_lt hge))
    have hdiv_step : ((σ - 1) / 2 ^ k) / 2 = (σ - 1) / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    have hsh : ((σ - 1) / 2 ^ k) >>> 1 = (σ - 1) / 2 ^ (k + 1) := by
      rw [Nat.shiftRight_eq_div_pow, pow_one]; exact hdiv_step
    have hcur_le : (σ - 1) / 2 ^ (k + 1) ≤ σ := (Nat.div_le_self _ _).trans (by omega)
    have hzk : z.regs BitLogReg.rOut = k := rfl
    have hsub : ∃ z', ExecWithin (B := .standard) w
        (ram[ BitLogReg.rCur ← BitLogReg.rCur >>> BitLogReg.rOne;
              BitLogReg.rOut ← BitLogReg.rOut + BitLogReg.rOne ]) z z' 2 ∧
        I z' ∧ z'.regs BitLogReg.rOut = k + 1 := by
      refine WP.exists_execWithin ?_
      wram_exec [hz1, hzcur, hzk,
        hf_σ.of_le (show ((σ - 1) / 2 ^ k) >>> 1 ≤ σ by rw [hsh]; exact hcur_le),
        hf_σ.of_le (by omega : k + 1 ≤ _)]
      exact ⟨⟨by wram_simp [hz1], by wram_simp [hz0], by wram_simp; omega,
        by wram_simp [hsh], hzmem⟩, by wram_simp⟩
    obtain ⟨z', he_s, hIz', hz'k⟩ := hsub
    exact ⟨z', 2, he_s, hIz', by dsimp only [Φ]; rw [hz'k, hzk]; omega⟩
  obtain ⟨y, hloop, ⟨_, hy0, hyle, hycur, hymem⟩, hstop⟩ :=
    execWithin_loop_potential I Φ hstep hIx₀
  have hcur0 : (σ - 1) / 2 ^ (y.regs BitLogReg.rOut) = 0 := by
    simp only [Cond.holds_lt, hy0, hycur, not_lt] at hstop; omega
  have hσ_le : σ ≤ 2 ^ (y.regs BitLogReg.rOut) := by
    by_contra hgt
    have : 1 ≤ (σ - 1) / 2 ^ (y.regs BitLogReg.rOut) :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    omega
  have hclog_le : Nat.clog 2 σ ≤ y.regs BitLogReg.rOut :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hσ_le
  have hΦ0 : Φ x₀ = 5 * charBits σ := by dsimp only [Φ]; rw [hx₀_out, hb_eq]; omega
  exact ⟨y, (he_i.seq hloop).mono (by omega), by omega, hymem⟩

private theorem computeLog2Code_exec {w n : ℕ} (x : Data 5)
    (hn : 2 ≤ n) (hIn : x.regs BitLogReg.rIn = n) (hf_n : Fits w n) :
    ∃ y, ExecWithin w computeLog2Code x y (5 * Nat.log 2 n + 5) ∧
      y.regs BitLogReg.rOut = Nat.log 2 n ∧ y.mem = x.mem := by
  have hf0 : Fits w 0 := hf_n.of_le (by omega)
  have hf1 : Fits w 1 := hf_n.of_le (by omega)
  have hlog_le_n : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  let I (z : Data 5) : Prop :=
    z.regs BitLogReg.rOne = 1 ∧
    z.regs BitLogReg.rOut ≤ Nat.log 2 n ∧
    z.regs BitLogReg.rCur = n / 2 ^ (z.regs BitLogReg.rOut) ∧
    z.mem = x.mem
  let Φ (z : Data 5) : ℕ := 5 * (Nat.log 2 n - z.regs BitLogReg.rOut)
  have hi : ∃ x₀, ExecWithin (B := .standard) w
      (ram[ BitLogReg.rOne ← #1; BitLogReg.rCur ← BitLogReg.rIn; BitLogReg.rOut ← #0 ]) x x₀ 3 ∧
      I x₀ ∧ x₀.regs BitLogReg.rOut = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [hIn, hf0, hf1]
    exact ⟨⟨by wram_simp, by wram_simp; exact Nat.zero_le _, by wram_simp; simp, rfl⟩, by wram_simp⟩
  obtain ⟨x₀, he_i, hIx₀, hx₀_out⟩ := hi
  have hstep : ∀ z, I z → (Cond.lt BitLogReg.rOne BitLogReg.rCur).Holds z →
      ∃ z' T, ExecWithin w
        (ram[ BitLogReg.rCur ← BitLogReg.rCur >>> BitLogReg.rOne;
              BitLogReg.rOut ← BitLogReg.rOut + BitLogReg.rOne ]) z z' T ∧
        I z' ∧ T + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨hz1, hzle, hzcur, hzmem⟩ hc
    set k := z.regs BitLogReg.rOut
    have hcur_gt1 : 1 < n / 2 ^ k := by simpa only [Cond.holds_lt, hz1, hzcur] using hc
    have hpow_le : 2 ^ (k + 1) ≤ n := by
      have h2 := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ k)).mp (by omega : 2 ≤ n / 2 ^ k)
      rw [pow_succ]; omega
    have hk1_le : k + 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow_le
    have hsh : (n / 2 ^ k) >>> 1 = n / 2 ^ (k + 1) := by
      rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.div_div_eq_div_mul, ← pow_succ]
    have hzk : z.regs BitLogReg.rOut = k := rfl
    have hsub : ∃ z', ExecWithin (B := .standard) w
        (ram[ BitLogReg.rCur ← BitLogReg.rCur >>> BitLogReg.rOne;
              BitLogReg.rOut ← BitLogReg.rOut + BitLogReg.rOne ]) z z' 2 ∧
        I z' ∧ z'.regs BitLogReg.rOut = k + 1 := by
      refine WP.exists_execWithin ?_
      wram_exec [hz1, hzcur, hzk,
        hf_n.of_le (show (n / 2 ^ k) >>> 1 ≤ n by rw [hsh]; exact Nat.div_le_self _ _),
        hf_n.of_le (by omega : k + 1 ≤ _)]
      exact ⟨⟨by wram_simp [hz1], by wram_simp; omega, by wram_simp [hsh], hzmem⟩, by wram_simp⟩
    obtain ⟨z', he_s, hIz', hz'k⟩ := hsub
    exact ⟨z', 2, he_s, hIz', by dsimp only [Φ]; rw [hz'k, hzk]; omega⟩
  obtain ⟨y, hloop, ⟨hy1, hyle, hycur, hymem⟩, hstop⟩ :=
    execWithin_loop_potential I Φ hstep hIx₀
  have hcur_le1 : n / 2 ^ (y.regs BitLogReg.rOut) ≤ 1 := by
    simp only [Cond.holds_lt, hy1, hycur, not_lt] at hstop; omega
  have hn_lt : n < 2 ^ (y.regs BitLogReg.rOut + 1) := by
    by_contra hge
    have h2 : 2 ≤ n / 2 ^ (y.regs BitLogReg.rOut) :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [pow_succ] at hge; omega)
    omega
  have hlog_lt : Nat.log 2 n < y.regs BitLogReg.rOut + 1 :=
    Nat.log_lt_of_lt_pow (by omega) hn_lt
  have hΦ0 : Φ x₀ = 5 * Nat.log 2 n := by dsimp only [Φ]; rw [hx₀_out]; omega
  exact ⟨y, (he_i.seq hloop).mono (by omega), by omega, hymem⟩

/-! ## Register map, parameter computation, and `PackedZRep` framing -/

/- Register convention for `optimalPrefSufBuildCode` (`Fin 70`, callees shifted `+17`). -/
namespace OptBuildReg
/-- Input: base address of `K`-packed string `T`. -/
abbrev rSrc : Fin 70 := 0
/-- Input: string length `n = |T|`. -/
abbrev rN : Fin 70 := 1
/-- Input: alphabet size `σ`. -/
abbrev rSig : Fin 70 := 2
/-- Input: packing factor `K` (letters per word). -/
abbrev rK : Fin 70 := 3
/-- Input: output data structure base address `dsBase`. -/
abbrev rDs : Fin 70 := 4
/-- Internal: number of packed input words `⌈n / K⌉`. -/
abbrev rSrcW : Fin 70 := 5
/-- Internal: character bit-width `b = charBits σ`. -/
abbrev rB : Fin 70 := 6
/-- Internal: block size `τ = tauParam n σ`. -/
abbrev rTau : Fin 70 := 7
/-- Internal: base address of `τ`-packed forward array `A`. -/
abbrev rPtrA : Fin 70 := 8
/-- Internal: base address of `τ`-packed reversed array `A_R`. -/
abbrev rPtrAR : Fin 70 := 9
/-- Internal: base address of `firstDiff` table. -/
abbrev rPtrFd : Fin 70 := 10
/-- Internal: base address of forward `PackedZRep` array. -/
abbrev rPtrArrF : Fin 70 := 11
/-- Internal: base address of reversed `PackedZRep` array. -/
abbrev rPtrArrR : Fin 70 := 12
/-- Internal: base address of build scratch area. -/
abbrev rPtrScr : Fin 70 := 13
/-- Internal: forward `PackedZRep` header base `dsBase + 3`. -/
abbrev rDsFwd : Fin 70 := 14
/-- Internal: reversed `PackedZRep` header base `dsBase + 15`. -/
abbrev rDsRev : Fin 70 := 15
/-- Internal: scratch temporary register. -/
abbrev rTmp : Fin 70 := 16
/-- Callee argument register 0. -/
abbrev c0 : Fin 70 := 17
/-- Callee argument register 1. -/
abbrev c1 : Fin 70 := 18
/-- Callee argument register 2. -/
abbrev c2 : Fin 70 := 19
/-- Callee argument register 3. -/
abbrev c3 : Fin 70 := 20
/-- Callee argument register 4. -/
abbrev c4 : Fin 70 := 21
/-- Callee argument register 5. -/
abbrev c5 : Fin 70 := 22
/-- Callee argument register 6. -/
abbrev c6 : Fin 70 := 23
/-- Callee argument register 7. -/
abbrev c7 : Fin 70 := 24
/-- Callee argument register 8. -/
abbrev c8 : Fin 70 := 25
end OptBuildReg

/-- Register embedding shifting callee registers `0..k-1` (`k ≤ 53`) to `17..17+k-1`. -/
@[expose] def optSubMap {k : ℕ} (hk : k ≤ 53) (r : Fin k) : Fin 70 :=
  ⟨17 + r.val, by omega⟩

/-- Injectivity of `optSubMap`. -/
theorem optSubMap_inj {k : ℕ} (hk : k ≤ 53) : (optSubMap hk).Injective := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [optSubMap] at hv
  exact Fin.ext (by omega)

/-- `optSubMap` never lands in caller-preserved registers `0..16`. -/
theorem optSubMap_ne_low {k : ℕ} (hk : k ≤ 53) (r : Fin 70) (hr : r.val < 17)
    (j : Fin k) : optSubMap hk j ≠ r := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [optSubMap] at hv
  omega

/-- Word-RAM subroutine computing `rB := charBits σ`, `rTau := tauParam n σ`, and
`rSrcW := (n + K - 1) / K`. -/
def optBuildParamsCode : Code .standard 70 :=
  open OptBuildReg in
  .seq (ram[ c0 ← rSig ])
    (.seq (computeCharBitsCode.rename (optSubMap (by decide)))
      (.seq (ram[ rB ← c1; c0 ← rN ])
        (.seq (computeLog2Code.rename (optSubMap (by decide)))
          (ram[ c2 ← #3; c1 ← c1 >>> c2; rTau ← c1 / rB;
                c0 ← #1; rSrcW ← rN + rK; rSrcW ← rSrcW - c0; rSrcW ← rSrcW / rK ]))))

/-- `optBuildParamsCode` computes `charBits σ`, `tauParam n σ`, and `(n + K - 1) / K` in
`≤ 5 * charBits σ + 5 * Nat.log 2 n + 25` instructions without modifying memory. -/
theorem optBuildParamsCode_exec {w src n σ K dsBase : ℕ} (x : Data 70)
    (hn : 2 ≤ n) (hσ : 2 ≤ σ) (hK : 1 ≤ K)
    (hSrc : x.regs OptBuildReg.rSrc = src) (hN : x.regs OptBuildReg.rN = n)
    (hSig : x.regs OptBuildReg.rSig = σ) (hK_r : x.regs OptBuildReg.rK = K)
    (hDs : x.regs OptBuildReg.rDs = dsBase)
    (hf_n : Fits w (2 * n + K)) (hf_σ : Fits w σ) :
    ∃ y, ExecWithin w optBuildParamsCode x y (5 * charBits σ + 5 * Nat.log 2 n + 25) ∧
      y.regs OptBuildReg.rSrc = src ∧ y.regs OptBuildReg.rN = n ∧
      y.regs OptBuildReg.rSig = σ ∧ y.regs OptBuildReg.rK = K ∧
      y.regs OptBuildReg.rDs = dsBase ∧ y.regs OptBuildReg.rSrcW = (n + K - 1) / K ∧
      y.regs OptBuildReg.rB = charBits σ ∧ y.regs OptBuildReg.rTau = tauParam n σ ∧
      y.mem = x.mem := by
  have hb_pos : 0 < charBits σ := charBits_pos σ
  have hf3 : Fits w 3 := hf_n.of_le (by omega)
  have hf1 : Fits w 1 := hf_n.of_le (by omega)
  have h1 : ExecWithin (B := .standard) w (ram[ OptBuildReg.c0 ← OptBuildReg.rSig ]) x
      (x.set OptBuildReg.c0 σ) 1 := by
    simpa only [hSig] using (Exec.copy (B := .standard) (w := w) (x := x)
      (d := OptBuildReg.c0) (s := OptBuildReg.rSig)).within
  set x₁ := x.set OptBuildReg.c0 σ
  have h1_low : ∀ r : Fin 70, r.val < 17 → x₁.regs r = x.regs r := fun r hr ↦ by
    rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr)]
  obtain ⟨x₂, h2, ⟨h2_b, h2_mem⟩, h2_rfr⟩ :=
    ExecWithin.rename_post (optSubMap_inj (k := 5) (by decide))
      (computeCharBitsCode_exec (x₁.comap (optSubMap (by decide))) hσ
        (by change x₁.regs OptBuildReg.c0 = σ; simp +decide [x₁]) hf_σ)
  change x₂.regs OptBuildReg.c1 = charBits σ at h2_b
  have h2_low : ∀ r : Fin 70, r.val < 17 → x₂.regs r = x.regs r := fun r hr ↦
    (h2_rfr r (optSubMap_ne_low (by decide) r hr)).trans (h1_low r hr)
  have h2_mem' : x₂.mem = x.mem := h2_mem
  have hp3 : ∃ x₃, ExecWithin (B := .standard) w
      (ram[ OptBuildReg.rB ← OptBuildReg.c1; OptBuildReg.c0 ← OptBuildReg.rN ]) x₂ x₃ 2 ∧
      (∀ r : Fin 70, r.val < 5 → x₃.regs r = x.regs r) ∧
      x₃.regs OptBuildReg.rB = charBits σ ∧ x₃.regs OptBuildReg.c0 = n ∧ x₃.mem = x.mem := by
    have h2_n := (h2_low _ (by decide)).trans hN
    refine WP.exists_execWithin ?_
    wram_exec [h2_b, h2_n]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, h2_mem'⟩
    have h := h2_low r (by omega)
    rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr),
      Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
    exact h
  obtain ⟨x₃, h3, h3_low, h3_b, h3_c0, h3_mem⟩ := hp3
  obtain ⟨x₄, h4, ⟨h4_L, h4_mem⟩, h4_rfr⟩ :=
    ExecWithin.rename_post (optSubMap_inj (k := 5) (by decide))
      (computeLog2Code_exec (x₃.comap (optSubMap (by decide))) hn
        (by change x₃.regs OptBuildReg.c0 = n; exact h3_c0) (hf_n.of_le (by omega)))
  change x₄.regs OptBuildReg.c1 = Nat.log 2 n at h4_L
  have h4_low : ∀ r : Fin 70, r.val < 5 → x₄.regs r = x.regs r := fun r hr ↦
    (h4_rfr r (optSubMap_ne_low (by decide) r (by omega))).trans (h3_low r hr)
  have h4_b : x₄.regs OptBuildReg.rB = charBits σ :=
    (h4_rfr _ (optSubMap_ne_low (by decide) _ (by decide))).trans h3_b
  have h4_mem' : x₄.mem = x.mem := h4_mem.trans h3_mem
  have hsh3 : Nat.log 2 n >>> 3 = Nat.log 2 n / 8 := by rw [Nat.shiftRight_eq_div_pow]
  have htau_eq : (Nat.log 2 n / 8) / charBits σ = tauParam n σ := by
    rw [Nat.div_div_eq_div_mul]; rfl
  have h4_n := (h4_low _ (by decide)).trans hN
  have h4_k := (h4_low _ (by decide)).trans hK_r
  have hp5 : ∃ y, ExecWithin (B := .standard) w (ram[
      OptBuildReg.c2 ← #3; OptBuildReg.c1 ← OptBuildReg.c1 >>> OptBuildReg.c2;
      OptBuildReg.rTau ← OptBuildReg.c1 / OptBuildReg.rB;
      OptBuildReg.c0 ← #1; OptBuildReg.rSrcW ← OptBuildReg.rN + OptBuildReg.rK;
      OptBuildReg.rSrcW ← OptBuildReg.rSrcW - OptBuildReg.c0;
      OptBuildReg.rSrcW ← OptBuildReg.rSrcW / OptBuildReg.rK ]) x₄ y 7 ∧
      y.regs OptBuildReg.rSrc = src ∧ y.regs OptBuildReg.rN = n ∧
      y.regs OptBuildReg.rSig = σ ∧ y.regs OptBuildReg.rK = K ∧
      y.regs OptBuildReg.rDs = dsBase ∧ y.regs OptBuildReg.rSrcW = (n + K - 1) / K ∧
      y.regs OptBuildReg.rB = charBits σ ∧ y.regs OptBuildReg.rTau = tauParam n σ ∧
      y.mem = x.mem := by
    clear h1 h2 h3 h4 h2_rfr h4_rfr
    have hlog_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    have hL8_le : Nat.log 2 n >>> 3 ≤ n := by rw [hsh3]; exact (Nat.div_le_self _ _).trans hlog_le
    have htau_le : (Nat.log 2 n >>> 3) / charBits σ ≤ n := (Nat.div_le_self _ _).trans hL8_le
    refine WP.exists_execWithin ?_
    wram_exec [h4_L, h4_b, h4_n, h4_k, hf3, hf1, hf_n.of_le (by omega : Nat.log 2 n >>> 3 ≤ _),
      hf_n.of_le (by omega : (Nat.log 2 n >>> 3) / charBits σ ≤ _),
      hf_n.of_le (by omega : n + K ≤ _), hf_n.of_le (by omega : n + K - 1 ≤ _),
      hf_n.of_le (by have := Nat.div_le_self (n + K - 1) K; omega : (n + K - 1) / K ≤ _)]
    exact ⟨by wram_simp [(h4_low _ (by decide)).trans hSrc], by wram_simp [h4_n],
      by wram_simp [(h4_low _ (by decide)).trans hSig], by wram_simp [h4_k],
      by wram_simp [(h4_low _ (by decide)).trans hDs], by wram_simp, by wram_simp [h4_b],
      by wram_simp [hsh3, htau_eq], h4_mem'⟩
  obtain ⟨y, h5, rest⟩ := hp5
  exact ⟨y, (h1.seq (h2.seq (h3.seq (h4.seq h5)))).mono (by omega), rest⟩

/-- Memory framing lemma preserving `PackedZRep` and `PackedZFits` when the header, packed array,
`firstDiff` table, and auxiliary array are untouched. -/
theorem packedZRep_frame {w ds b τ ptrA ptrFd ptrArr : ℕ} {S : List ℕ}
    {mem₁ mem₂ : ℕ → ℕ}
    (hrep : PackedZRep ds b τ S mem₁) (hfit : PackedZFits w ds b τ S mem₁)
    (hm9 : mem₁ (ds + 9) = ptrA) (hm10 : mem₁ (ds + 10) = ptrFd) (hm11 : mem₁ (ds + 11) = ptrArr)
    (hhdr : ∀ d < 12, mem₂ (ds + d) = mem₁ (ds + d))
    (hA_eq : ∀ a, ptrA ≤ a → a < ptrA + (S.length + τ - 1) / τ → mem₂ a = mem₁ a)
    (hFd_eq : ∀ d < 2 ^ (τ * b), mem₂ (ptrFd + d) = mem₁ (ptrFd + d))
    (hArr_eq : ∀ j < 2 * ((S.length + τ / 3 - 1) / (τ / 3)),
      mem₂ (ptrArr + j) = mem₁ (ptrArr + j)) :
    PackedZRep ds b τ S mem₂ ∧ PackedZFits w ds b τ S mem₂ := by
  obtain ⟨⟨hτ, h2τ, hb, hS, h0, h1, h2, h3, h4, h5, h6, h7, hA, hFd, hArr0, hArr2⟩, h8⟩ := hrep
  have hs_pos : 0 < τ / 3 := by omega
  have h9 : mem₂ (ds + 9) = ptrA := (hhdr 9 (by omega)).trans hm9
  have h10 : mem₂ (ds + 10) = ptrFd := (hhdr 10 (by omega)).trans hm10
  have h11 : mem₂ (ds + 11) = ptrArr := (hhdr 11 (by omega)).trans hm11
  refine ⟨⟨⟨hτ, h2τ, hb, hS, (hhdr 0 (by omega)).trans h0, (hhdr 1 (by omega)).trans h1,
    (hhdr 2 (by omega)).trans h2, (hhdr 3 (by omega)).trans h3, (hhdr 4 (by omega)).trans h4,
    (hhdr 5 (by omega)).trans h5, (hhdr 6 (by omega)).trans h6, (hhdr 7 (by omega)).trans h7,
    ?_, ?_, ?_, ?_⟩, (hhdr 8 (by omega)).trans h8⟩,
    ⟨hfit.fit_ds, hfit.fit_n,
     (hhdr 9 (by omega)).symm ▸ hfit.fit_A,
     (hhdr 10 (by omega)).symm ▸ hfit.fit_fd,
     (hhdr 11 (by omega)).symm ▸ hfit.fit_arr⟩⟩
  · rw [h9]; rw [hm9] at hA
    exact hA.frame fun a ha1 ha2 ↦ by rw [length_packString] at ha2; exact hA_eq a ha1 ha2
  · intro d hd; rw [h10, hFd_eq d hd, ← hm10]; exact hFd d hd
  · intro hm0 L hL1 hLn hLτ hp
    have hdiv_lt : L / (τ / 3) < (S.length + τ / 3 - 1) / (τ / 3) := by
      have h1' : L + τ / 3 ≤ S.length + τ / 3 - 1 := by omega
      have h2' := Nat.div_le_div_right (c := τ / 3) h1'
      rw [Nat.add_div_right L hs_pos] at h2'; omega
    rw [h11, hArr_eq (L / (τ / 3)) (by omega), ← hm11]; exact hArr0 hm0 L hL1 hLn hLτ hp
  · intro hm2
    obtain ⟨hnb, hsp⟩ := hArr2 hm2
    refine ⟨fun k hk ↦ by rw [h11, hArr_eq k (by omega), ← hm11]; exact hnb k hk,
      fun L hL1 hLn hLτ hp hm ↦ ?_⟩
    have hdiv_lt : L / (τ / 3) < (S.length + τ / 3 - 1) / (τ / 3) := by
      have h1' : L + τ / 3 ≤ S.length + τ / 3 - 1 := by omega
      have h2' := Nat.div_le_div_right (c := τ / 3) h1'
      rw [Nat.add_div_right L hs_pos] at h2'; omega
    rw [h11, Nat.add_assoc, hArr_eq _ (by omega), ← Nat.add_assoc, ← hm11]
    exact hsp L hL1 hLn hLτ hp hm

end Papers.arxiv_2411_03784
