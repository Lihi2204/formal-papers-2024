/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Aldous, Madelyn Cruz, Shi Feng,
   "Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures",
   arXiv:2403.18153, https://arxiv.org/abs/2403.18153. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.IntervalCases

/-!
# Extremal Multinomial Threshold Factor on $[0, 1]$

Defines and analyzes the multinomial extremal threshold factor `unitIntervalDensityFactor`
governing the non-existence of $\pi_{j,k}$-invariant densities on `[0, 1]` in Section 7.3, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_18153.unitIntervalDensityFactor`,
  `Papers.arxiv_2403_18153.unitIntervalDensityFactor_def`,
  `Papers.arxiv_2403_18153.unitIntervalDensityFactor_nonneg`,
  `Papers.arxiv_2403_18153.unitIntervalDensityFactor_symm`,
  `Papers.arxiv_2403_18153.unitIntervalDensityFactor_one`,
  `Papers.arxiv_2403_18153.unitIntervalDensityFactor_self`: definition, symmetry, and
  boundary values of the multinomial threshold factor.
* `Papers.arxiv_2403_18153.multinomial_coef_eq_mul_choose`,
  `Papers.arxiv_2403_18153.pow_mul_one_sub_pow_le_extremal`: binomial factorization and global
  extremal polynomial upper bound on `[0, 1]`.
* `Papers.arxiv_2403_18153.unitIntervalDensityFactor_lt_two_of_le_two`: strict sub-threshold
  bound `unitIntervalDensityFactor j k < 2` whenever `1 < j < k` and the factor is `≤ 2`.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 7.3
  (`\label{sec:rig}`, lines 1143–1154).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18153

section DensityFactor

/-- The multinomial extremal threshold factor
$\binom{k}{j - 1,\, 1,\, k - j} \frac{(j - 1)^{j - 1} (k - j)^{k - j}}{(k - 1)^{k - 1}}$
governing non-existence of $\pi_{j,k}$-invariant densities on $[0, 1]$. -/
@[expose] def unitIntervalDensityFactor (j k : ℕ) : ℝ :=
  (Nat.factorial k / (Nat.factorial (j - 1) * Nat.factorial (k - j)) : ℝ) *
    ((j - 1 : ℝ) ^ (j - 1) * (k - j : ℝ) ^ (k - j) / (k - 1 : ℝ) ^ (k - 1))

/-- Definitional unfolding of `unitIntervalDensityFactor`. -/
theorem unitIntervalDensityFactor_def (j k : ℕ) :
    unitIntervalDensityFactor j k =
      (Nat.factorial k / (Nat.factorial (j - 1) * Nat.factorial (k - j)) : ℝ) *
        ((j - 1 : ℝ) ^ (j - 1) * (k - j : ℝ) ^ (k - j) / (k - 1 : ℝ) ^ (k - 1)) := rfl

/-- For `1 ≤ j ≤ k` and `2 ≤ k`, `unitIntervalDensityFactor j k` is non-negative. -/
theorem unitIntervalDensityFactor_nonneg {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) :
    0 ≤ unitIntervalDensityFactor j k := by
  rw [unitIntervalDensityFactor_def]
  have h1 : (0 : ℝ) ≤ (j - 1 : ℝ) := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    linarith
  have h2 : (0 : ℝ) ≤ (k - j : ℝ) := by
    have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    linarith
  have h3 : (0 : ℝ) < (k - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  positivity

/-- Reflection symmetry `unitIntervalDensityFactor (k + 1 - j) k = unitIntervalDensityFactor j k`
for `1 ≤ j ≤ k`. -/
theorem unitIntervalDensityFactor_symm {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    unitIntervalDensityFactor (k + 1 - j) k = unitIntervalDensityFactor j k := by
  rw [unitIntervalDensityFactor_def, unitIntervalDensityFactor_def]
  have heq1 : k + 1 - j - 1 = k - j := by omega
  have heq2 : k - (k + 1 - j) = j - 1 := by omega
  have hcast1 : ((k + 1 - j : ℕ) : ℝ) - 1 = (k : ℝ) - (j : ℝ) := by
    have : (k + 1 - j : ℕ) + j = k + 1 := by omega
    have h := congrArg (fun n : ℕ ↦ (n : ℝ)) this
    push_cast at h
    linarith
  have hcast2 : (k : ℝ) - ((k + 1 - j : ℕ) : ℝ) = (j : ℝ) - 1 := by linarith
  rw [heq1, heq2, hcast1, hcast2]
  ring

/-- Boundary value `unitIntervalDensityFactor 1 k = k` for `2 ≤ k`. -/
@[simp]
theorem unitIntervalDensityFactor_one {k : ℕ} (hk : 2 ≤ k) :
    unitIntervalDensityFactor 1 k = (k : ℝ) := by
  rw [unitIntervalDensityFactor_def]
  have hk_sub : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hfac : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
    have hk_eq : k - 1 + 1 = k := by omega
    have hnat : Nat.factorial k = k * Nat.factorial (k - 1) := by
      conv_lhs => rw [← hk_eq, Nat.factorial_succ, hk_eq]
    exact_mod_cast hnat
  have hfac_ne : (Nat.factorial (k - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (k - 1)).ne'
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero]
  rw [hfac, mul_div_cancel_right₀ _ hfac_ne, div_self (pow_ne_zero _ hk_sub), mul_one]

/-- Boundary value `unitIntervalDensityFactor k k = k` for `2 ≤ k`. -/
@[simp]
theorem unitIntervalDensityFactor_self {k : ℕ} (hk : 2 ≤ k) :
    unitIntervalDensityFactor k k = (k : ℝ) := by
  have h := unitIntervalDensityFactor_symm (j := 1) (k := k) (by omega) (by omega)
  rw [show k + 1 - 1 = k by omega] at h
  rw [h, unitIntervalDensityFactor_one hk]

/-- Multinomial coefficient identity `k! / ((j - 1)! * (k - j)!) = k * choose (k - 1) (j - 1)`
in `ℝ` for `1 ≤ j ≤ k`. -/
theorem multinomial_coef_eq_mul_choose {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    (Nat.factorial k / (Nat.factorial (j - 1) * Nat.factorial (k - j)) : ℝ) =
      (k : ℝ) * (Nat.choose (k - 1) (j - 1) : ℝ) := by
  have hsub : k - 1 - (j - 1) = k - j := by omega
  have hch : Nat.choose (k - 1) (j - 1) * (Nat.factorial (j - 1) * Nat.factorial (k - j)) =
      Nat.factorial (k - 1) := by
    rw [← hsub, ← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have hk_eq : k - 1 + 1 = k := by omega
  have hfac : Nat.factorial k = k * Nat.factorial (k - 1) := by
    conv_lhs => rw [← hk_eq, Nat.factorial_succ, hk_eq]
  have hden_ne : ((Nat.factorial (j - 1) : ℝ) * (Nat.factorial (k - j) : ℝ)) ≠ 0 := by
    have h1 : (Nat.factorial (j - 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have h2 : (Nat.factorial (k - j) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    exact mul_ne_zero h1 h2
  rw [div_eq_iff hden_ne]
  have hnat : Nat.factorial k =
      k * Nat.choose (k - 1) (j - 1) * (Nat.factorial (j - 1) * Nat.factorial (k - j)) := by
    rw [mul_assoc, hch, hfac]
  exact_mod_cast hnat

/-- Global extremal polynomial upper bound `u ^ (j - 1) * (1 - u) ^ (k - j) ≤ ...` for
`u ∈ [0, 1]`, `1 ≤ j ≤ k`, and `2 ≤ k`. -/
theorem pow_mul_one_sub_pow_le_extremal {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ (j - 1) * (1 - u) ^ (k - j) ≤
      ((j - 1 : ℝ) ^ (j - 1) * (k - j : ℝ) ^ (k - j) / (k - 1 : ℝ) ^ (k - 1)) := by
  by_cases hj_eq1 : j = 1
  · subst hj_eq1
    have hk_sub : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one]
    rw [div_self (pow_ne_zero _ hk_sub)]
    exact pow_le_one₀ (sub_nonneg.mpr hu1) (by linarith)
  · by_cases hj_eqk : j = k
    · subst hj_eqk
      have hj_sub : (j : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hk
        linarith
      simp only [Nat.sub_self, pow_zero, mul_one]
      rw [div_self (pow_ne_zero _ hj_sub)]
      exact pow_le_one₀ hu0 hu1
    · have hj_gt1 : 1 < j := by omega
      have hj_ltk : j < k := by omega
      let a : ℝ := (j : ℝ) - 1
      let b : ℝ := (k : ℝ) - (j : ℝ)
      let N : ℝ := (k : ℝ) - 1
      have ha : 0 < a := by
        have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_gt1
        dsimp [a]; linarith
      have hb : 0 < b := by
        have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj_ltk
        dsimp [b]; linarith
      have hN : 0 < N := by linarith [show N = a + b by dsimp [N, a, b]; ring]
      have hNab : N = a + b := by dsimp [N, a, b]; ring
      let w₁ : ℝ := a / N
      let w₂ : ℝ := b / N
      have hw₁ : 0 < w₁ := div_pos ha hN
      have hw₂ : 0 < w₂ := div_pos hb hN
      have hw_sum : w₁ + w₂ = 1 := by
        dsimp [w₁, w₂]
        rw [← add_div, ← hNab, div_self hN.ne']
      let z₁ : ℝ := u / w₁
      let z₂ : ℝ := (1 - u) / w₂
      have hz₁ : 0 ≤ z₁ := div_nonneg hu0 hw₁.le
      have hz₂ : 0 ≤ z₂ := div_nonneg (sub_nonneg.mpr hu1) hw₂.le
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le hz₁ hz₂ hw_sum
      have harith : w₁ * z₁ + w₂ * z₂ = 1 := by
        dsimp [z₁, z₂]
        rw [mul_div_cancel₀ _ hw₁.ne', mul_div_cancel₀ _ hw₂.ne']
        ring
      rw [harith] at hamgm
      have hpowN : (z₁ ^ w₁ * z₂ ^ w₂) ^ N ≤ (1 : ℝ) ^ N :=
        Real.rpow_le_rpow (by positivity) hamgm hN.le
      rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hz₁ _) (Real.rpow_nonneg hz₂ _),
        ← Real.rpow_mul hz₁, ← Real.rpow_mul hz₂] at hpowN
      have hw₁N : w₁ * N = ((j - 1 : ℕ) : ℝ) := by
        dsimp [w₁, a]
        rw [div_mul_cancel₀ _ hN.ne', Nat.cast_sub hj1, Nat.cast_one]
      have hw₂N : w₂ * N = ((k - j : ℕ) : ℝ) := by
        dsimp [w₂, b]
        rw [div_mul_cancel₀ _ hN.ne', Nat.cast_sub hjk]
      rw [hw₁N, hw₂N, Real.rpow_natCast, Real.rpow_natCast] at hpowN
      have hdiv_le : (u ^ (j - 1) * (1 - u) ^ (k - j)) /
          (w₁ ^ (j - 1) * w₂ ^ (k - j)) ≤ 1 := by
        have hrew : z₁ ^ (j - 1) * z₂ ^ (k - j) =
            (u ^ (j - 1) * (1 - u) ^ (k - j)) / (w₁ ^ (j - 1) * w₂ ^ (k - j)) := by
          dsimp only [z₁, z₂, w₁, w₂]
          rw [div_pow, div_pow, div_pow, div_pow, div_mul_div_comm]
        rwa [hrew] at hpowN
      have hden_pos : 0 < w₁ ^ (j - 1) * w₂ ^ (k - j) := by positivity
      have hmul : u ^ (j - 1) * (1 - u) ^ (k - j) ≤ w₁ ^ (j - 1) * w₂ ^ (k - j) :=
        (div_le_one hden_pos).mp hdiv_le
      have hrhs : w₁ ^ (j - 1) * w₂ ^ (k - j) =
          a ^ (j - 1) * b ^ (k - j) / N ^ (k - 1) := by
        dsimp [w₁, w₂]
        rw [div_pow, div_pow, div_mul_div_comm, ← pow_add,
          show j - 1 + (k - j) = k - 1 by omega]
      exact hmul.trans_eq hrhs

private lemma bernoulli_ratio_monotone {t : ℝ} (ht : 0 < t) {m : ℕ} (hmt : (m : ℝ) ≤ t) :
    ((t + 1) / t) ^ m ≤ ((t + 2) / (t + 1)) ^ (m + 1) := by
  have ht1 : 0 < t + 1 := by linarith
  have hstep : ((t + 2) / (t + 1)) / ((t + 1) / t) = 1 + (-1 / (t + 1) ^ 2) := by
    field_simp
    ring
  have hneg_ge : (-2 : ℝ) ≤ -1 / (t + 1) ^ 2 := by
    have h1 : 1 / (t + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    linarith [show -1 / (t + 1) ^ 2 = -(1 / (t + 1) ^ 2) by ring]
  have hbern := one_add_mul_le_pow hneg_ge (m + 1)
  rw [← hstep, div_pow] at hbern
  have hlin : t / (t + 1) ≤ 1 + ((m + 1 : ℕ) : ℝ) * (-1 / (t + 1) ^ 2) := by
    have h1 : t / (t + 1) + ((m : ℝ) + 1) / (t + 1) ^ 2 ≤ 1 := by
      rw [div_add_div _ _ ht1.ne' (pow_ne_zero 2 ht1.ne'), div_le_one (by positivity)]
      nlinarith
    rw [Nat.cast_add, Nat.cast_one]
    linarith [show ((m : ℝ) + 1) * (-1 / (t + 1) ^ 2) = -(((m : ℝ) + 1) / (t + 1) ^ 2) by ring]
  have hdiv_le : t / (t + 1) ≤ ((t + 2) / (t + 1)) ^ (m + 1) / ((t + 1) / t) ^ (m + 1) :=
    hlin.trans hbern
  have hpow_pos : 0 < ((t + 1) / t) ^ (m + 1) := by positivity
  rw [div_le_div_iff₀ ht1 hpow_pos] at hdiv_le
  have hmul : t * ((t + 1) / t) ^ (m + 1) = (t + 1) * ((t + 1) / t) ^ m := by
    rw [pow_succ']
    field_simp
  rw [hmul, mul_comm _ (t + 1)] at hdiv_le
  exact le_of_mul_le_mul_left hdiv_le ht1

private lemma bernoulli_ratio_le_of_le {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    ((r + 1 : ℝ) / (r : ℝ)) ^ r ≤ ((s + 1 : ℝ) / (s : ℝ)) ^ s := by
  induction hrs with
  | refl => exact le_rfl
  | @step m hm ih =>
    refine ih.trans ?_
    have hm1 : 1 ≤ m := le_trans hr hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hstep := bernoulli_ratio_monotone hm_pos (le_rfl : (m : ℝ) ≤ (m : ℝ))
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    calc (((m : ℝ) + 1) / (m : ℝ)) ^ m
      _ ≤ (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ (m + 1) := hstep
      _ = (((m : ℝ) + 1 + 1) / ((m : ℝ) + 1)) ^ (m + 1) := by ring

private lemma factor_step_ge_of_le_half {n r : ℕ} (hr1 : 1 ≤ r) (hrn : 2 * r + 1 ≤ n) :
    unitIntervalDensityFactor (r + 2) (n + 1) ≤
      unitIntervalDensityFactor (r + 1) (n + 1) := by
  rw [unitIntervalDensityFactor_def, unitIntervalDensityFactor_def]
  have hch : (Nat.choose n (r + 1) : ℝ) * ((r : ℝ) + 1) =
      (Nat.choose n r : ℝ) * ((n : ℝ) - (r : ℝ)) := by
    have hnat : Nat.choose n (r + 1) * (r + 1) = Nat.choose n r * (n - r) :=
      Nat.choose_succ_right_eq n r
    have hreal : ((Nat.choose n (r + 1) * (r + 1) : ℕ) : ℝ) =
        ((Nat.choose n r * (n - r) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : r ≤ n)] at hreal
    exact hreal
  have hcoef1 : (Nat.factorial (n + 1) /
      (Nat.factorial (r + 1 - 1) * Nat.factorial (n + 1 - (r + 1))) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (Nat.choose n r : ℝ) :=
    multinomial_coef_eq_mul_choose (by omega) (by omega)
  have hcoef2 : (Nat.factorial (n + 1) /
      (Nat.factorial (r + 2 - 1) * Nat.factorial (n + 1 - (r + 2))) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (Nat.choose n (r + 1) : ℝ) :=
    multinomial_coef_eq_mul_choose (by omega) (by omega)
  rw [hcoef1, hcoef2]
  simp only [Nat.add_sub_cancel]
  have hsub1 : n + 1 - (r + 1) = n - r := by omega
  have hsub2 : n + 1 - (r + 2) = n - r - 1 := by omega
  rw [hsub1, hsub2]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hnr_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by
    have : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ n)
    linarith
  have hnr1_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) - 1 := by
    have : (r : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : r + 2 ≤ n)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hcast_r1 : ((r + 1 : ℕ) : ℝ) - 1 = (r : ℝ) := by push_cast; ring
  have hcast_r2 : ((r + 2 : ℕ) : ℝ) - 1 = (r : ℝ) + 1 := by push_cast; ring
  have hcast_nr1 : ((n + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := by
    push_cast; ring
  have hcast_nr2 : ((n + 1 : ℕ) : ℝ) - ((r + 2 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) - 1 := by
    push_cast; ring
  have hcast_n : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  rw [hcast_r1, hcast_r2, hcast_nr1, hcast_nr2, hcast_n]
  have hbern := bernoulli_ratio_le_of_le hr1 (by omega : r ≤ n - r - 1)
  have hcast_s : ((n - r - 1 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n - r), Nat.cast_sub (by omega : r ≤ n), Nat.cast_one]
  rw [hcast_s] at hbern
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at hbern
  have hpow_split1 : ((r : ℝ) + 1) ^ (r + 1) = ((r : ℝ) + 1) ^ r * ((r : ℝ) + 1) := pow_succ _ _
  have hpow_split2 : ((n : ℝ) - (r : ℝ)) ^ (n - r) =
      ((n : ℝ) - (r : ℝ)) ^ (n - r - 1) * ((n : ℝ) - (r : ℝ)) := by
    conv_lhs => rw [show n - r = (n - r - 1) + 1 by omega, pow_succ]
  have hnum : (Nat.choose n (r + 1) : ℝ) * (((r : ℝ) + 1) ^ (r + 1) *
        ((n : ℝ) - (r : ℝ) - 1) ^ (n - r - 1)) ≤
      (Nat.choose n r : ℝ) * ((r : ℝ) ^ r * ((n : ℝ) - (r : ℝ)) ^ (n - r)) := by
    have hnonneg : 0 ≤ (Nat.choose n (r + 1) : ℝ) * ((r : ℝ) + 1) := by positivity
    calc (Nat.choose n (r + 1) : ℝ) *
          (((r : ℝ) + 1) ^ (r + 1) * ((n : ℝ) - (r : ℝ) - 1) ^ (n - r - 1))
      _ = ((Nat.choose n (r + 1) : ℝ) * ((r : ℝ) + 1)) *
            (((r : ℝ) + 1) ^ r * ((n : ℝ) - (r : ℝ) - 1) ^ (n - r - 1)) := by
          rw [hpow_split1]; ring
      _ ≤ ((Nat.choose n (r + 1) : ℝ) * ((r : ℝ) + 1)) *
            (((n : ℝ) - (r : ℝ)) ^ (n - r - 1) * (r : ℝ) ^ r) := by
          refine mul_le_mul_of_nonneg_left ?_ hnonneg
          have hsub_add : (n : ℝ) - (r : ℝ) - 1 + 1 = (n : ℝ) - (r : ℝ) := by ring
          rwa [hsub_add] at hbern
      _ = ((Nat.choose n r : ℝ) * ((n : ℝ) - (r : ℝ))) *
            (((n : ℝ) - (r : ℝ)) ^ (n - r - 1) * (r : ℝ) ^ r) := by rw [hch]
      _ = (Nat.choose n r : ℝ) * ((r : ℝ) ^ r * ((n : ℝ) - (r : ℝ)) ^ (n - r)) := by
          rw [hpow_split2]; ring
  have hnn_pos : 0 ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  have hpow_n_pos : 0 ≤ (n : ℝ) ^ n := by positivity
  calc ((n + 1 : ℕ) : ℝ) * (Nat.choose n (r + 1) : ℝ) *
          (((r : ℝ) + 1) ^ (r + 1) * ((n : ℝ) - (r : ℝ) - 1) ^ (n - r - 1) / (n : ℝ) ^ n)
    _ = ((n + 1 : ℕ) : ℝ) * ((Nat.choose n (r + 1) : ℝ) *
          (((r : ℝ) + 1) ^ (r + 1) * ((n : ℝ) - (r : ℝ) - 1) ^ (n - r - 1))) / (n : ℝ) ^ n := by
        ring
    _ ≤ ((n + 1 : ℕ) : ℝ) * ((Nat.choose n r : ℝ) *
          ((r : ℝ) ^ r * ((n : ℝ) - (r : ℝ)) ^ (n - r))) / (n : ℝ) ^ n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hnn_pos) hpow_n_pos
    _ = ((n + 1 : ℕ) : ℝ) * (Nat.choose n r : ℝ) *
          ((r : ℝ) ^ r * ((n : ℝ) - (r : ℝ)) ^ (n - r) / (n : ℝ) ^ n) := by ring

private lemma factor_add_le_of_le_half {n r d : ℕ} (hr1 : 1 ≤ r) (hrd : 2 * (r + d) ≤ n) :
    unitIntervalDensityFactor (r + d + 1) (n + 1) ≤
      unitIntervalDensityFactor (r + 1) (n + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : unitIntervalDensityFactor (r + (d + 1) + 1) (n + 1) ≤
        unitIntervalDensityFactor (r + d + 1) (n + 1) := by
      simpa [Nat.add_assoc] using
        factor_step_ge_of_le_half (n := n) (r := r + d) (by omega) (by omega)
    exact hstep.trans (ih (by omega))

private lemma factor_mid_le_of_interior {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    unitIntervalDensityFactor (n / 2 + 1) (n + 1) ≤
      unitIntervalDensityFactor (r + 1) (n + 1) := by
  by_cases hhalf : r ≤ n / 2
  · obtain ⟨d, hd⟩ : ∃ d, n / 2 = r + d := ⟨n / 2 - r, by omega⟩
    rw [hd]
    exact factor_add_le_of_le_half hr1 (by omega)
  · have hsymm := unitIntervalDensityFactor_symm (j := r + 1) (k := n + 1) (by omega) (by omega)
    have heq : n + 1 + 1 - (r + 1) = (n - r) + 1 := by omega
    rw [heq] at hsymm
    rw [← hsymm]
    obtain ⟨d, hd⟩ : ∃ d, n / 2 = (n - r) + d := ⟨n / 2 - (n - r), by omega⟩
    rw [hd]
    exact factor_add_le_of_le_half (by omega) (by omega)

private lemma factor_mid_even_le_odd {m : ℕ} (hm : 1 ≤ m) :
    unitIntervalDensityFactor (m + 1) (2 * m + 1) ≤
      unitIntervalDensityFactor (m + 1) (2 * m + 2) := by
  rw [unitIntervalDensityFactor_def, unitIntervalDensityFactor_def]
  have hcoef1 : (Nat.factorial (2 * m + 1) /
      (Nat.factorial (m + 1 - 1) * Nat.factorial (2 * m + 1 - (m + 1))) : ℝ) =
      ((2 * m + 1 : ℕ) : ℝ) * (Nat.choose (2 * m) m : ℝ) :=
    multinomial_coef_eq_mul_choose (by omega) (by omega)
  have hcoef2 : (Nat.factorial (2 * m + 2) /
      (Nat.factorial (m + 1 - 1) * Nat.factorial (2 * m + 2 - (m + 1))) : ℝ) =
      ((2 * m + 2 : ℕ) : ℝ) * (Nat.choose (2 * m + 1) m : ℝ) :=
    multinomial_coef_eq_mul_choose (by omega) (by omega)
  rw [hcoef1, hcoef2]
  simp only [Nat.add_sub_cancel]
  rw [show 2 * m + 1 - (m + 1) = m by omega, show 2 * m + 2 - (m + 1) = m + 1 by omega]
  have hch_nat : (2 * m + 2) * Nat.choose (2 * m + 1) m =
      2 * ((2 * m + 1) * Nat.choose (2 * m) m) := by
    have hsucc : Nat.choose (2 * m) (m + 1) * (m + 1) = Nat.choose (2 * m) m * m := by
      have h := Nat.choose_succ_right_eq (2 * m) m
      rwa [show 2 * m - m = m by omega] at h
    have hsplit : Nat.choose (2 * m + 1) (m + 1) =
        Nat.choose (2 * m) m + Nat.choose (2 * m) (m + 1) :=
      Nat.choose_succ_succ (2 * m) m
    have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
      rw [show 2 * m + 1 = (m + 1) + m by omega]
      exact Nat.choose_symm_add
    have hmul : Nat.choose (2 * m + 1) m * (m + 1) = (2 * m + 1) * Nat.choose (2 * m) m := by
      calc Nat.choose (2 * m + 1) m * (m + 1)
        _ = (Nat.choose (2 * m) m + Nat.choose (2 * m) (m + 1)) * (m + 1) := by
            rw [← hsym, hsplit]
        _ = Nat.choose (2 * m) m * (m + 1) + Nat.choose (2 * m) (m + 1) * (m + 1) := by ring
        _ = Nat.choose (2 * m) m * (m + 1) + Nat.choose (2 * m) m * m := by rw [hsucc]
        _ = (2 * m + 1) * Nat.choose (2 * m) m := by ring
    calc (2 * m + 2) * Nat.choose (2 * m + 1) m
      _ = 2 * (Nat.choose (2 * m + 1) m * (m + 1)) := by ring
      _ = 2 * ((2 * m + 1) * Nat.choose (2 * m) m) := by rw [hmul]
  have hch_real : ((2 * m + 2 : ℕ) : ℝ) * (Nat.choose (2 * m + 1) m : ℝ) =
      2 * (((2 * m + 1 : ℕ) : ℝ) * (Nat.choose (2 * m) m : ℝ)) := by
    exact_mod_cast hch_nat
  rw [hch_real]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let t : ℝ := 2 * (m : ℝ) + 1
  have ht_ge3 : 3 ≤ t := by dsimp [t]; linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]
  have ht_pos : 0 < t := by linarith
  have hneg_ge : (-2 : ℝ) ≤ -1 / t ^ 2 := by
    have h1 : 1 / t ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    linarith [show -1 / t ^ 2 = -(1 / t ^ 2) by ring]
  have hbern := one_add_mul_le_pow hneg_ge m
  have hbase : 1 + -1 / t ^ 2 = ((2 * (m : ℝ)) * (2 * (m : ℝ) + 2)) / t ^ 2 := by
    have ht_ne : t ≠ 0 := ht_pos.ne'
    dsimp [t]
    field_simp
    ring
  rw [hbase] at hbern
  have hlin : 1 ≤ (1 + (m : ℝ) * (-1 / t ^ 2)) * ((t + 1) / t) := by
    have ht2_pos : 0 < t ^ 2 := by positivity
    have h1 : 1 + (m : ℝ) * (-1 / t ^ 2) = (t ^ 2 - (m : ℝ)) / t ^ 2 := by
      field_simp
      ring
    rw [h1, div_mul_div_comm, one_le_div (by positivity)]
    dsimp [t]
    nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
  have hpow_ge : 1 ≤ ((2 * (m : ℝ) * (2 * (m : ℝ) + 2)) / t ^ 2) ^ m * ((t + 1) / t) :=
    hlin.trans (mul_le_mul_of_nonneg_right hbern (by positivity))
  have hrew_pow : ((2 * (m : ℝ) * (2 * (m : ℝ) + 2)) / t ^ 2) ^ m * ((t + 1) / t) =
      2 ^ (2 * m + 1) * ((m : ℝ) ^ m * ((m : ℝ) + 1) ^ (m + 1)) / t ^ (2 * m + 1) := by
    have hpow2 : (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ m * (2 : ℝ) ^ (m + 1) := by
      rw [← pow_add, show m + (m + 1) = 2 * m + 1 by omega]
    have hpowt : (t ^ 2) ^ m * t = t ^ (2 * m + 1) := by
      rw [← pow_mul, ← pow_succ]
    have hm1 : 2 * (m : ℝ) + 2 = 2 * ((m : ℝ) + 1) := by ring
    have ht1 : t + 1 = 2 * ((m : ℝ) + 1) := by dsimp [t]; ring
    rw [div_pow, mul_pow, mul_pow, div_mul_div_comm, hpowt, hm1, ht1, mul_pow, hpow2, pow_succ]
    ring
  rw [hrew_pow, one_le_div (by positivity)] at hpow_ge
  have hlhs_simp : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have hlhs_den : ((2 * m + 1 : ℕ) : ℝ) - 1 = 2 * (m : ℝ) := by push_cast; ring
  have hlhs_sub : ((2 * m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = (m : ℝ) := by push_cast; ring
  have hrhs_den : ((2 * m + 2 : ℕ) : ℝ) - 1 = t := by dsimp [t]; push_cast; ring
  have hrhs_sub : ((2 * m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hlhs_simp, hlhs_den, hlhs_sub, hrhs_den, hrhs_sub]
  have hpow_part : (m : ℝ) ^ m * (m : ℝ) ^ m / (2 * (m : ℝ)) ^ (2 * m) ≤
      2 * ((m : ℝ) ^ m * ((m : ℝ) + 1) ^ (m + 1) / t ^ (2 * m + 1)) := by
    have h1 : (m : ℝ) ^ m * (m : ℝ) ^ m / (2 * (m : ℝ)) ^ (2 * m) = 1 / (2 : ℝ) ^ (2 * m) := by
      rw [← pow_add, show m + m = 2 * m by omega, mul_pow]
      have hmnz : (m : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hm_pos.ne'
      field_simp
    rw [h1, show 2 * ((m : ℝ) ^ m * ((m : ℝ) + 1) ^ (m + 1) / t ^ (2 * m + 1)) =
        (2 * ((m : ℝ) ^ m * ((m : ℝ) + 1) ^ (m + 1))) / t ^ (2 * m + 1) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * t ^ (2 * m + 1) = t ^ (2 * m + 1) := one_mul _
      _ ≤ 2 ^ (2 * m + 1) * ((m : ℝ) ^ m * ((m : ℝ) + 1) ^ (m + 1)) := hpow_ge
      _ = 2 * ((m : ℝ) ^ m * ((m : ℝ) + 1) ^ (m + 1)) * 2 ^ (2 * m) := by
          rw [pow_succ]; ring
  have hc_nn : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) * (Nat.choose (2 * m) m : ℝ) := by positivity
  calc (((2 * m + 1 : ℕ) : ℝ) * (Nat.choose (2 * m) m : ℝ)) *
        ((m : ℝ) ^ m * (m : ℝ) ^ m / (2 * (m : ℝ)) ^ (2 * m))
    _ ≤ (((2 * m + 1 : ℕ) : ℝ) * (Nat.choose (2 * m) m : ℝ)) *
          (2 * ((m : ℝ) ^ m * ((m : ℝ) + 1) ^ (m + 1) / t ^ (2 * m + 1))) :=
        mul_le_mul_of_nonneg_left hpow_part hc_nn
    _ = 2 * (((2 * m + 1 : ℕ) : ℝ) * (Nat.choose (2 * m) m : ℝ)) *
          ((m : ℝ) ^ m * ((m : ℝ) + 1) ^ (m + 1) / t ^ (2 * m + 1)) := by ring

private lemma factor_mid_odd_le_even {m : ℕ} (hm : 1 ≤ m) :
    unitIntervalDensityFactor (m + 1) (2 * m + 2) ≤
      unitIntervalDensityFactor (m + 2) (2 * m + 3) := by
  rw [unitIntervalDensityFactor_def, unitIntervalDensityFactor_def]
  have hcoef1 : (Nat.factorial (2 * m + 2) /
      (Nat.factorial (m + 1 - 1) * Nat.factorial (2 * m + 2 - (m + 1))) : ℝ) =
      ((2 * m + 2 : ℕ) : ℝ) * (Nat.choose (2 * m + 1) m : ℝ) :=
    multinomial_coef_eq_mul_choose (by omega) (by omega)
  have hcoef2 : (Nat.factorial (2 * m + 3) /
      (Nat.factorial (m + 2 - 1) * Nat.factorial (2 * m + 3 - (m + 2))) : ℝ) =
      ((2 * m + 3 : ℕ) : ℝ) * (Nat.choose (2 * m + 2) (m + 1) : ℝ) :=
    multinomial_coef_eq_mul_choose (by omega) (by omega)
  rw [hcoef1, hcoef2]
  simp only [Nat.add_sub_cancel]
  rw [show 2 * m + 2 - (m + 1) = m + 1 by omega, show 2 * m + 3 - (m + 2) = m + 1 by omega,
    show m + 2 - 1 = m + 1 by omega, show 2 * m + 2 - 1 = 2 * m + 1 by omega,
    show 2 * m + 3 - 1 = 2 * m + 2 by omega]
  have hch_nat : Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
    rw [Nat.choose_succ_succ (2 * m + 1) m]
    have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
      rw [show 2 * m + 1 = (m + 1) + m by omega]
      exact Nat.choose_symm_add
    rw [Nat.succ_eq_add_one, hsym]
    omega
  have hch_real : (Nat.choose (2 * m + 2) (m + 1) : ℝ) = 2 * (Nat.choose (2 * m + 1) m : ℝ) := by
    exact_mod_cast hch_nat
  rw [hch_real]
  let t : ℝ := 2 * (m : ℝ) + 1
  have ht_ge3 : 3 ≤ t := by dsimp [t]; linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]
  have ht_pos : 0 < t := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hbase_nn : 0 ≤ 1 - 1 / t ^ 2 := by
    have : 1 / t ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    linarith
  have hbase_le : 1 - 1 / t ^ 2 ≤ 1 := by
    have : 0 ≤ 1 / t ^ 2 := by positivity
    linarith
  have hpow_le : (1 - 1 / t ^ 2) ^ m ≤ 1 - 1 / t ^ 2 := by
    simpa only [pow_one] using pow_le_pow_of_le_one hbase_nn hbase_le hm
  have hpoly : 2 * ((m : ℝ) + 1) * (1 - 1 / t ^ 2) * ((t + 1) / t) ≤ 2 * (m : ℝ) + 3 := by
    have h1 : 1 - 1 / t ^ 2 = (2 * (m : ℝ) * (2 * (m : ℝ) + 2)) / t ^ 2 := by
      have ht_ne : t ≠ 0 := ht_pos.ne'
      dsimp [t]
      field_simp
      ring
    have ht1 : t + 1 = 2 * ((m : ℝ) + 1) := by dsimp [t]; ring
    rw [h1, ht1, show 2 * ((m : ℝ) + 1) * ((2 * (m : ℝ) * (2 * (m : ℝ) + 2)) / t ^ 2) *
        (2 * ((m : ℝ) + 1) / t) = (16 * (m : ℝ) * ((m : ℝ) + 1) ^ 3) / t ^ 3 by ring]
    rw [div_le_iff₀ (by positivity)]
    dsimp [t]
    nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
  have hbound : 2 ^ (2 * m + 1) * (2 * ((m : ℝ) + 1)) *
        ((m : ℝ) ^ m * ((m : ℝ) + 1) ^ (m + 1)) / t ^ (2 * m + 1) ≤ 2 * (m : ℝ) + 3 := by
    have hrew : 2 ^ (2 * m + 1) * (2 * ((m : ℝ) + 1)) *
          ((m : ℝ) ^ m * ((m : ℝ) + 1) ^ (m + 1)) / t ^ (2 * m + 1) =
        2 * ((m : ℝ) + 1) * ((2 * (m : ℝ) * (2 * (m : ℝ) + 2)) / t ^ 2) ^ m *
          ((t + 1) / t) := by
      have hpow2 : (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ m * (2 : ℝ) ^ (m + 1) := by
        rw [← pow_add, show m + (m + 1) = 2 * m + 1 by omega]
      have hpowt : (t ^ 2) ^ m * t = t ^ (2 * m + 1) := by
        rw [← pow_mul, ← pow_succ]
      have ht1 : t + 1 = 2 * ((m : ℝ) + 1) := by dsimp [t]; ring
      rw [div_pow, mul_pow, mul_pow, show 2 * (m : ℝ) + 2 = 2 * ((m : ℝ) + 1) by ring, mul_pow]
      calc 2 ^ (2 * m + 1) * (2 * ((m : ℝ) + 1)) * ((m : ℝ) ^ m * ((m : ℝ) + 1) ^ (m + 1)) /
            t ^ (2 * m + 1)
        _ = (2 * ((m : ℝ) + 1)) * (2 ^ m * (m : ℝ) ^ m * (2 ^ m * ((m : ℝ) + 1) ^ m)) *
              (2 * ((m : ℝ) + 1)) / ((t ^ 2) ^ m * t) := by
            rw [hpow2, hpowt, pow_succ]; ring
        _ = 2 * ((m : ℝ) + 1) * (2 ^ m * (m : ℝ) ^ m * (2 ^ m * ((m : ℝ) + 1) ^ m) /
              (t ^ 2) ^ m) * (2 * ((m : ℝ) + 1) / t) := by ring
        _ = 2 * ((m : ℝ) + 1) * (2 ^ m * (m : ℝ) ^ m * (2 ^ m * ((m : ℝ) + 1) ^ m) /
              (t ^ 2) ^ m) * ((t + 1) / t) := by rw [← ht1]
    have hbase' : (2 * (m : ℝ) * (2 * (m : ℝ) + 2)) / t ^ 2 = 1 - 1 / t ^ 2 := by
      have ht_ne : t ≠ 0 := ht_pos.ne'
      dsimp [t]
      field_simp
      ring
    rw [hrew, hbase']
    calc 2 * ((m : ℝ) + 1) * (1 - 1 / t ^ 2) ^ m * ((t + 1) / t)
      _ ≤ 2 * ((m : ℝ) + 1) * (1 - 1 / t ^ 2) * ((t + 1) / t) := by
          gcongr
      _ ≤ 2 * (m : ℝ) + 3 := hpoly
  have hlhs1 : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have hlhs2 : ((2 * m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hlhs3 : ((2 * m + 2 : ℕ) : ℝ) - 1 = t := by dsimp [t]; push_cast; ring
  have hlhs4 : ((2 * m + 2 : ℕ) : ℝ) = 2 * ((m : ℝ) + 1) := by push_cast; ring
  have hrhs1 : ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 := by push_cast; ring
  have hrhs2 : ((2 * m + 3 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hrhs3 : ((2 * m + 3 : ℕ) : ℝ) - 1 = 2 * ((m : ℝ) + 1) := by push_cast; ring
  have hrhs4 : ((2 * m + 3 : ℕ) : ℝ) = 2 * (m : ℝ) + 3 := by push_cast; ring
  rw [hlhs1, hlhs2, hlhs3, hlhs4, hrhs1, hrhs2, hrhs3, hrhs4]
  have hrhs_pow : ((m : ℝ) + 1) ^ (m + 1) * ((m : ℝ) + 1) ^ (m + 1) /
      (2 * ((m : ℝ) + 1)) ^ (2 * m + 2) = 1 / (2 : ℝ) ^ (2 * m + 2) := by
    rw [← pow_add, show m + 1 + (m + 1) = 2 * m + 2 by omega, mul_pow]
    have hmnz : ((m : ℝ) + 1) ^ (2 * m + 2) ≠ 0 := pow_ne_zero _ hm1_pos.ne'
    field_simp
  rw [hrhs_pow]
  have hmain : 2 * ((m : ℝ) + 1) *
        ((m : ℝ) ^ m * ((m : ℝ) + 1) ^ (m + 1) / t ^ (2 * m + 1)) ≤
      (2 * (m : ℝ) + 3) * (2 * (1 / (2 : ℝ) ^ (2 * m + 2))) := by
    have hdiv2 : (2 : ℝ) * (1 / (2 : ℝ) ^ (2 * m + 2)) = 1 / (2 : ℝ) ^ (2 * m + 1) := by
      rw [pow_succ']
      field_simp
    rw [hdiv2, mul_one_div, le_div_iff₀ (by positivity)]
    linarith [hbound, show 2 * ((m : ℝ) + 1) *
        ((m : ℝ) ^ m * ((m : ℝ) + 1) ^ (m + 1) / t ^ (2 * m + 1)) * 2 ^ (2 * m + 1) =
      2 ^ (2 * m + 1) * (2 * ((m : ℝ) + 1)) *
        ((m : ℝ) ^ m * ((m : ℝ) + 1) ^ (m + 1)) / t ^ (2 * m + 1) by ring]
  have hc_nn : 0 ≤ (Nat.choose (2 * m + 1) m : ℝ) := by positivity
  calc 2 * ((m : ℝ) + 1) * (Nat.choose (2 * m + 1) m : ℝ) *
        ((m : ℝ) ^ m * ((m : ℝ) + 1) ^ (m + 1) / t ^ (2 * m + 1))
    _ = (Nat.choose (2 * m + 1) m : ℝ) *
          (2 * ((m : ℝ) + 1) * ((m : ℝ) ^ m * ((m : ℝ) + 1) ^ (m + 1) / t ^ (2 * m + 1))) := by
        ring
    _ ≤ (Nat.choose (2 * m + 1) m : ℝ) *
          ((2 * (m : ℝ) + 3) * (2 * (1 / (2 : ℝ) ^ (2 * m + 2)))) :=
        mul_le_mul_of_nonneg_left hmain hc_nn
    _ = (2 * (m : ℝ) + 3) * (2 * (Nat.choose (2 * m + 1) m : ℝ)) *
          (1 / (2 : ℝ) ^ (2 * m + 2)) := by ring

private lemma factor_mid_succ_monotone {n : ℕ} (hn : 2 ≤ n) :
    unitIntervalDensityFactor (n / 2 + 1) (n + 1) ≤
      unitIntervalDensityFactor ((n + 1) / 2 + 1) (n + 2) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [show (m + m) / 2 = m by omega, show (m + m + 1) / 2 = m by omega,
      show m + m = 2 * m by omega]
    exact factor_mid_even_le_odd hm
  · have hm : 1 ≤ m := by omega
    rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    exact factor_mid_odd_le_even hm

/-- Whenever `1 < j < k` and `unitIntervalDensityFactor j k ≤ 2`, we actually have `k ≤ 5` and
strict inequality `unitIntervalDensityFactor j k < 2`. -/
theorem unitIntervalDensityFactor_lt_two_of_le_two {j k : ℕ}
    (hj1 : 1 < j) (hjk : j < k) (hle : unitIntervalDensityFactor j k ≤ 2) :
    unitIntervalDensityFactor j k < 2 := by
  have hk_le5 : k ≤ 5 := by
    by_contra hk6
    have hk_ge6 : 6 ≤ k := by omega
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
    have hstep1 : unitIntervalDensityFactor 3 6 ≤
        unitIntervalDensityFactor (n / 2 + 1) (n + 1) := by
      obtain ⟨d, hd⟩ : ∃ d, n = 5 + d := ⟨n - 5, by omega⟩
      rw [hd]
      clear hle hd hk6 hk_ge6 hjk hj1
      induction d with
      | zero => simp
      | succ d ih =>
        exact ih.trans (by
          simpa [Nat.add_assoc] using factor_mid_succ_monotone (n := 5 + d) (by omega))
    have hstep2 : unitIntervalDensityFactor (n / 2 + 1) (n + 1) ≤
        unitIntervalDensityFactor (r + 1) (n + 1) :=
      factor_mid_le_of_interior (by omega) (by omega)
    have hval6 : (2 : ℝ) < unitIntervalDensityFactor 3 6 := by
      rw [unitIntervalDensityFactor_def]
      norm_num [Nat.factorial]
    linarith
  interval_cases k <;> interval_cases j
  · rw [unitIntervalDensityFactor_def]; norm_num [Nat.factorial]
  · rw [unitIntervalDensityFactor_def]; norm_num [Nat.factorial]
  · rw [unitIntervalDensityFactor_def]; norm_num [Nat.factorial]
  · rw [unitIntervalDensityFactor_def] at hle; norm_num [Nat.factorial] at hle
  · rw [unitIntervalDensityFactor_def]; norm_num [Nat.factorial]
  · rw [unitIntervalDensityFactor_def] at hle; norm_num [Nat.factorial] at hle

end DensityFactor

end Papers.arxiv_2403_18153
