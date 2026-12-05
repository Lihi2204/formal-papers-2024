module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Agarwala, Guy Even, "A Space Lower
   Bound for Approximate Membership with Duplicate Insertions or Deletions of Nonelements",
   arXiv:2412.19249, https://arxiv.org/abs/2412.19249. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Nat.Choose.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial Coefficient Logarithmic Inequalities

This module formalizes Claim `claim:binom` and Corollary `binom-claim-rephrase` of Agarwala and
Even (`arXiv:2412.19249`, `main.tex:412-452`), together with helper binomial coefficient bounds
used in the static and dynamic filter space lower bounds and sharpness counterexample.

## Main results

* `Papers.arxiv_2412_19249.logb_choose_le_mul_add_exact`: exact form of Claim `claim:binom`
  (`main.tex:412-439`), `log₂ C(u, k) ≤ (k / n) * log₂ C(u, n) + n * log₂ (e / (k / n)^(k / n))`.
* `Papers.arxiv_2412_19249.logb_choose_floor_le`: uniform `O(n)` form of Claim `claim:binom`
  for real `0 ≤ β ≤ 1`, `log₂ C(u, ⌊β n⌋) ≤ β * log₂ C(u, n) + 2 * n`.
* `Papers.arxiv_2412_19249.logb_choose_div_choose_ge`: Corollary `binom-claim-rephrase`
  (`main.tex:443-452`).
* `Papers.arxiv_2412_19249.choose_le_choose_of_le_half`: monotonicity of `u.choose k` up to
  `u / 2`.
* `Papers.arxiv_2412_19249.choose_le_pow_mul_choose`: ratio bound `C(m, n) ≤ c ^ n * C(u, n)`
  for `m ≤ c * u` with `0 ≤ c ≤ 1`.
* `Papers.arxiv_2412_19249.logb_choose_two_mul_ge`: lower bound
  `2 * n - log₂ (2 * n + 1) ≤ log₂ C(2 * n, n)`.
-/

public section

namespace Papers.arxiv_2412_19249

open Cslib

/-- For every `β > 0`, `-(β * log β) ≤ exp (-1)`. -/
theorem neg_mul_log_le_exp_neg_one {β : ℝ} (hβ : 0 < β) :
    -(β * Real.log β) ≤ Real.exp (-1) := by
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hy : 0 < (Real.exp 1 * β)⁻¹ := by positivity
  have hlog : Real.log ((Real.exp 1 * β)⁻¹) ≤ (Real.exp 1 * β)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos hy
  rw [Real.log_inv, Real.log_mul hexp.ne' hβ.ne', Real.log_exp] at hlog
  have h1 : -Real.log β ≤ (Real.exp 1 * β)⁻¹ := by linarith
  have h2 : β * (-Real.log β) ≤ β * (Real.exp 1 * β)⁻¹ :=
    mul_le_mul_of_nonneg_left h1 hβ.le
  rw [Real.exp_neg]
  have h3 : β * (Real.exp 1 * β)⁻¹ = (Real.exp 1)⁻¹ := by
    field_simp
  linarith

/-- For every `β > 0`, `log₂ (e / β ^ β) ≤ 2`. -/
theorem logb_exp_div_rpow_le_two {β : ℝ} (hβ : 0 < β) :
    Real.logb 2 (Real.exp 1 / β ^ β) ≤ 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrpow_pos : 0 < β ^ β := Real.rpow_pos_of_pos hβ β
  rw [Real.logb, Real.log_div (Real.exp_pos 1).ne' hrpow_pos.ne', Real.log_exp,
    Real.log_rpow hβ, div_le_iff₀ hlog2_pos]
  have hbound : -(β * Real.log β) ≤ (Real.exp 1)⁻¹ := by
    simpa only [Real.exp_neg] using neg_mul_log_le_exp_neg_one hβ
  have hexp_inv : (Real.exp 1)⁻¹ < 0.37 := by
    have hgt : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num
    linarith
  have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

/-- Claim `claim:binom` (`main.tex:412-439`, exact form): for `1 ≤ k ≤ n ≤ u` and `β = k / n`,
`log₂ C(u, k) ≤ β * log₂ C(u, n) + n * log₂ (e / β ^ β)`. -/
theorem logb_choose_le_mul_add_exact {u n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnu : n ≤ u) :
    Real.logb 2 (u.choose k) ≤
      ((k : ℝ) / n) * Real.logb 2 (u.choose n) +
        (n : ℝ) * Real.logb 2 (Real.exp 1 / ((k : ℝ) / n) ^ ((k : ℝ) / n)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hk_pos (by exact_mod_cast hkn)
  have hu_pos : (0 : ℝ) < u := lt_of_lt_of_le hn_pos (by exact_mod_cast hnu)
  have hku : k ≤ u := hkn.trans hnu
  set β : ℝ := (k : ℝ) / n
  have hβ_pos : 0 < β := div_pos hk_pos hn_pos
  have hβ_le : β ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
  have hcn_pos : (0 : ℝ) < u.choose n := by exact_mod_cast Nat.choose_pos hnu
  have hck_pos : (0 : ℝ) < u.choose k := by exact_mod_cast Nat.choose_pos hku
  -- Lower bound on C(u, n) and upper bounds on C(u, k) and C(u, n)
  have hlow_n : ((u : ℝ) / n) ^ n ≤ (u.choose n : ℝ) := Cslib.div_pow_le_choose hnu
  have hup_k : (u.choose k : ℝ) ≤ (Real.exp 1 * u / k) ^ k :=
    Nat.choose_le_exp_mul_div_pow u k
  have hup_n : (u.choose n : ℝ) ≤ (Real.exp 1 * u / n) ^ n :=
    Nat.choose_le_exp_mul_div_pow u n
  -- Step 1: C(u, n)^(1 - β) ≤ (e * u / n)^((1 - β) * n)
  have hup_n_rpow : (u.choose n : ℝ) ^ (1 - β) ≤ (Real.exp 1 * u / n) ^ ((1 - β) * n) := by
    calc (u.choose n : ℝ) ^ (1 - β)
        ≤ ((Real.exp 1 * u / n) ^ n) ^ (1 - β) :=
          Real.rpow_le_rpow hcn_pos.le hup_n (by linarith)
      _ = (Real.exp 1 * u / n) ^ ((n : ℝ) * (1 - β)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      _ = (Real.exp 1 * u / n) ^ ((1 - β) * n) := by ring_nf
  -- Step 2: Algebraic identity (u / n)^n / (e * u / k)^k = (e * u / n)^((1-β)n) * (β^β / e)^n
  have hβn : β * (n : ℝ) = k := by simp only [β]; field_simp
  have h1βn : (1 - β) * (n : ℝ) = (n : ℝ) - k := by linarith
  have hident :
      ((u : ℝ) / n) ^ n / (Real.exp 1 * u / k) ^ k =
        (Real.exp 1 * u / n) ^ ((1 - β) * n) * (β ^ β / Real.exp 1) ^ (n : ℝ) := by
    have hlog_eq :
        Real.log (((u : ℝ) / n) ^ n / (Real.exp 1 * u / k) ^ k) =
          Real.log ((Real.exp 1 * u / n) ^ ((1 - β) * n) * (β ^ β / Real.exp 1) ^ (n : ℝ)) := by
      have hexp : 0 < Real.exp 1 := Real.exp_pos 1
      have hβr : 0 < β ^ β := Real.rpow_pos_of_pos hβ_pos β
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
        Real.log_rpow (by positivity), Real.log_div hu_pos.ne' hn_pos.ne',
        Real.log_div (by positivity) hk_pos.ne', Real.log_mul hexp.ne' hu_pos.ne',
        Real.log_div (by positivity) hn_pos.ne', Real.log_mul hexp.ne' hu_pos.ne',
        Real.log_div hβr.ne' hexp.ne', Real.log_rpow hβ_pos, Real.log_exp,
        show Real.log β = Real.log k - Real.log n from Real.log_div hk_pos.ne' hn_pos.ne',
        h1βn]
      have hβk : (n : ℝ) * (β * (Real.log k - Real.log n) - 1) =
          (k : ℝ) * (Real.log k - Real.log n) - n := by
        calc (n : ℝ) * (β * (Real.log k - Real.log n) - 1)
            = (β * n) * (Real.log k - Real.log n) - n := by ring
          _ = (k : ℝ) * (Real.log k - Real.log n) - n := by rw [hβn]
      linarith
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity)) hlog_eq
  -- Step 3: C(u, n) / C(u, k) ≥ C(u, n)^(1 - β) * (β^β / e)^n
  have hratio :
      (u.choose n : ℝ) / (u.choose k : ℝ) ≥
        (u.choose n : ℝ) ^ (1 - β) * (β ^ β / Real.exp 1) ^ (n : ℝ) := by
    calc (u.choose n : ℝ) ^ (1 - β) * (β ^ β / Real.exp 1) ^ (n : ℝ)
        ≤ (Real.exp 1 * u / n) ^ ((1 - β) * n) * (β ^ β / Real.exp 1) ^ (n : ℝ) := by
          gcongr
      _ = ((u : ℝ) / n) ^ n / (Real.exp 1 * u / k) ^ k := hident.symm
      _ ≤ (u.choose n : ℝ) / (u.choose k : ℝ) := by
          exact div_le_div₀ (by positivity) hlow_n hck_pos hup_k
  -- Step 4: Rearrange to C(u, k) ≤ C(u, n)^β * (e / β^β)^n
  have hmain :
      (u.choose k : ℝ) ≤ (u.choose n : ℝ) ^ β * (Real.exp 1 / β ^ β) ^ (n : ℝ) := by
    have hβr : 0 < β ^ β := Real.rpow_pos_of_pos hβ_pos β
    have hinv : ((β ^ β / Real.exp 1) ^ (n : ℝ))⁻¹ = (Real.exp 1 / β ^ β) ^ (n : ℝ) := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    have hsplit : (u.choose n : ℝ) = (u.choose n : ℝ) ^ β * (u.choose n : ℝ) ^ (1 - β) := by
      rw [← Real.rpow_add hcn_pos, add_sub_cancel, Real.rpow_one]
    have hmul :
        (u.choose k : ℝ) * ((u.choose n : ℝ) ^ (1 - β) * (β ^ β / Real.exp 1) ^ (n : ℝ)) ≤
          (u.choose n : ℝ) := by
      exact (le_div_iff₀' hck_pos).mp hratio
    have h1 :
        (u.choose k : ℝ) * (β ^ β / Real.exp 1) ^ (n : ℝ) ≤ (u.choose n : ℝ) ^ β := by
      have hpos1 : (0 : ℝ) < (u.choose n : ℝ) ^ (1 - β) := Real.rpow_pos_of_pos hcn_pos _
      nlinarith
    calc (u.choose k : ℝ)
        = (u.choose k : ℝ) * (β ^ β / Real.exp 1) ^ (n : ℝ) *
            ((β ^ β / Real.exp 1) ^ (n : ℝ))⁻¹ := by
          field_simp
      _ ≤ (u.choose n : ℝ) ^ β * ((β ^ β / Real.exp 1) ^ (n : ℝ))⁻¹ := by gcongr
      _ = (u.choose n : ℝ) ^ β * (Real.exp 1 / β ^ β) ^ (n : ℝ) := by rw [hinv]
  -- Step 5: Take log₂ of both sides
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hck_pos hmain
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_rpow_eq_mul_logb_of_pos hcn_pos,
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at hlog
  exact hlog

/-- Claim `claim:binom` (`main.tex:412-439`, uniform explicit `O(n)` form):
for every `0 ≤ β ≤ 1` and `n ≤ u`, `log₂ C(u, ⌊β n⌋) ≤ β * log₂ C(u, n) + 2 * n`. -/
theorem logb_choose_floor_le {u n : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hnu : n ≤ u) :
    Real.logb 2 (u.choose ⌊β * n⌋₊) ≤ β * Real.logb 2 (u.choose n) + 2 * (n : ℝ) := by
  set k := ⌊β * n⌋₊
  have hcn_ge : (1 : ℝ) ≤ (u.choose n : ℝ) := by exact_mod_cast Nat.choose_pos hnu
  have hlog_nn : 0 ≤ Real.logb 2 (u.choose n) := Real.logb_nonneg (by norm_num) hcn_ge
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · rw [hk0, Nat.choose_zero_right, Nat.cast_one, Real.logb_one]
    positivity
  · have hkn_real : (k : ℝ) ≤ β * n := Nat.floor_le (by positivity)
    have hkn : k ≤ n := by
      have : (k : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast this
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hk_pos hkn
    have hk_div_le : (k : ℝ) / n ≤ β := (div_le_iff₀ hn_pos).mpr hkn_real
    have h1 := logb_choose_le_mul_add_exact hk_pos hkn hnu
    have hk_real : (0 : ℝ) < k := by exact_mod_cast hk_pos
    have h2 := logb_exp_div_rpow_le_two (div_pos hk_real hn_pos)
    calc Real.logb 2 (u.choose k)
        ≤ ((k : ℝ) / n) * Real.logb 2 (u.choose n) +
            (n : ℝ) * Real.logb 2 (Real.exp 1 / ((k : ℝ) / n) ^ ((k : ℝ) / n)) := h1
      _ ≤ β * Real.logb 2 (u.choose n) + (n : ℝ) * 2 := by
          gcongr
      _ = β * Real.logb 2 (u.choose n) + 2 * (n : ℝ) := by ring

/-- Corollary `binom-claim-rephrase` (`main.tex:443-452`): if `1 ≤ n ≤ u` and
`0 ≤ epsNeg ≤ 1 - 1/n`, then
`log₂ (C(u, n) / C(u, ⌊1 + n * epsNeg⌋)) ≥ (1 - epsNeg - 1/n) * log₂ C(u, n) - 2 * n`. -/
theorem logb_choose_div_choose_ge {u n : ℕ} {epsNeg : ℝ} (hn : 1 ≤ n) (hnu : n ≤ u)
    (he0 : 0 ≤ epsNeg) (he1 : epsNeg ≤ 1 - 1 / (n : ℝ)) :
    (1 - epsNeg - 1 / (n : ℝ)) * Real.logb 2 (u.choose n) - 2 * (n : ℝ) ≤
      Real.logb 2 ((u.choose n : ℝ) / (u.choose ⌊1 + (n : ℝ) * epsNeg⌋₊ : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set β : ℝ := epsNeg + 1 / (n : ℝ)
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 1 := by simp only [β]; linarith
  have hβn : β * (n : ℝ) = 1 + (n : ℝ) * epsNeg := by
    simp only [β]
    field_simp
    ring
  have hfloor : ⌊1 + (n : ℝ) * epsNeg⌋₊ ≤ n := by
    have : (⌊1 + (n : ℝ) * epsNeg⌋₊ : ℝ) ≤ (n : ℝ) := by
      calc (⌊1 + (n : ℝ) * epsNeg⌋₊ : ℝ) ≤ 1 + (n : ℝ) * epsNeg :=
            Nat.floor_le (by positivity)
        _ = β * n := hβn.symm
        _ ≤ 1 * n := by gcongr
        _ = n := one_mul _
    exact_mod_cast this
  have hcn_pos : (0 : ℝ) < u.choose n := by exact_mod_cast Nat.choose_pos hnu
  have hck_pos : (0 : ℝ) < u.choose ⌊1 + (n : ℝ) * epsNeg⌋₊ := by
    exact_mod_cast Nat.choose_pos (hfloor.trans hnu)
  rw [Real.logb_div hcn_pos.ne' hck_pos.ne']
  have hclaim := logb_choose_floor_le hβ0 hβ1 hnu
  rw [hβn] at hclaim
  have : (1 - epsNeg - 1 / (n : ℝ)) = 1 - β := by simp only [β]; ring
  rw [this]
  linarith

/-- Monotonicity of binomial coefficients up to the midpoint: if `k₁ ≤ k₂` and `2 * k₂ ≤ u`,
then `u.choose k₁ ≤ u.choose k₂`. -/
theorem choose_le_choose_of_le_half {u k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h2 : 2 * k₂ ≤ u) :
    u.choose k₁ ≤ u.choose k₂ := by
  induction k₂, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hprev : u.choose k₁ ≤ u.choose k := ih (by omega)
    have hstep : u.choose k ≤ u.choose (k + 1) := by
      have heq := Nat.choose_succ_right_eq u k
      have hle : k + 1 ≤ u - k := by omega
      have hmul : (k + 1) * u.choose k ≤ (k + 1) * u.choose (k + 1) := by
        calc (k + 1) * u.choose k ≤ (u - k) * u.choose k := Nat.mul_le_mul_right _ hle
          _ = u.choose k * (u - k) := Nat.mul_comm _ _
          _ = u.choose (k + 1) * (k + 1) := heq.symm
          _ = (k + 1) * u.choose (k + 1) := Nat.mul_comm _ _
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
    exact hprev.trans hstep

/-- Binomial ratio bound for contracted universe size: if `m ≤ c * u` with `0 ≤ c ≤ 1`,
then `C(m, n) ≤ c ^ n * C(u, n)`. -/
theorem choose_le_pow_mul_choose {u m n : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hmu : m ≤ u) (hmc : (m : ℝ) ≤ c * u) :
    (m.choose n : ℝ) ≤ c ^ n * (u.choose n : ℝ) := by
  by_cases hnm : n ≤ m
  · have hnu : n ≤ u := hnm.trans hmu
    have hdesc : (m.descFactorial n : ℝ) ≤ c ^ n * (u.descFactorial n : ℝ) := by
      clear hnm hnu
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ]
        have hstep : ((m - k : ℕ) : ℝ) ≤ c * ((u - k : ℕ) : ℝ) := by
          by_cases hkm : k ≤ m
          · have hku : k ≤ u := hkm.trans hmu
            rw [Nat.cast_sub hkm, Nat.cast_sub hku]
            have hck : c * (k : ℝ) ≤ k := by nlinarith
            linarith
          · have hsub0 : m - k = 0 := Nat.sub_eq_zero_of_le (by omega)
            rw [hsub0, Nat.cast_zero]
            positivity
        calc ((m - k : ℕ) : ℝ) * (m.descFactorial k : ℝ)
            ≤ (c * ((u - k : ℕ) : ℝ)) * (c ^ k * (u.descFactorial k : ℝ)) := by gcongr
          _ = c ^ k * c * (((u - k : ℕ) : ℝ) * (u.descFactorial k : ℝ)) := by ring
    have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have hm_eq : (Nat.factorial n : ℝ) * (m.choose n : ℝ) = (m.descFactorial n : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m n).symm
    have hu_eq : (Nat.factorial n : ℝ) * (u.choose n : ℝ) = (u.descFactorial n : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose u n).symm
    have hmul : (Nat.factorial n : ℝ) * (m.choose n : ℝ) ≤
        (Nat.factorial n : ℝ) * (c ^ n * (u.choose n : ℝ)) := by
      rw [hm_eq, mul_left_comm, hu_eq]
      exact hdesc
    exact le_of_mul_le_mul_left hmul hfact_pos
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    positivity

/-- Lower bound on the base-2 logarithm of the central binomial coefficient:
`2 * n - log₂ (2 * n + 1) ≤ log₂ C(2 * n, n)`. -/
theorem logb_choose_two_mul_ge (n : ℕ) :
    2 * (n : ℝ) - Real.logb 2 (2 * (n : ℝ) + 1) ≤ Real.logb 2 ((2 * n).choose n) := by
  have hsum : 2 ^ (2 * n) ≤ (2 * n + 1) * (2 * n).choose n := by
    calc 2 ^ (2 * n) = ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k :=
          (Nat.sum_range_choose (2 * n)).symm
      _ ≤ ∑ _k ∈ Finset.range (2 * n + 1), (2 * n).choose n := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          simpa only [Nat.mul_div_right n two_pos] using Nat.choose_le_middle k (2 * n)
      _ = (2 * n + 1) * (2 * n).choose n := by simp
  have hreal : ((2 : ℝ) ^ (2 * n)) ≤ (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
    exact_mod_cast hsum
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hreal
  have hcb_pos : (0 : ℝ) < (2 * n).choose n := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_mul (by positivity) hcb_pos.ne'] at hlog
  push_cast at hlog
  linarith

end Papers.arxiv_2412_19249
