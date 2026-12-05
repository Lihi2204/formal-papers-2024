module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.AbelSummation
import TauCeti.Analysis.SpecialFunctions.LogIntegral

/-!
# Partial Summation, Log-Integral Expansion, and Twisted Second Moment

This file develops the real- and complex-analytic integration-by-parts and Abel-summation engines
for the lower-order-term asymptotic expansion of the second moment of the Riemann zeta function at
its local extrema:
1. Asymptotic expansion and quantitative upper bound for `∫ t in 2..X, ((Real.log t) ^ j)⁻¹`.
2. Exact Abel summation and uniform-in-`k` partial-summation asymptotic expansion with
   parameterized coefficients `betaFromCoeffs k c n`, explicit remainder identity and quantitative
   bound, and `O_{k, N}(X / (Real.log X) ^ (N + 1))` corollary (for all `k ≥ 1`, `N ≥ 0`).
3. Integration-by-parts transfer from an unweighted second-moment asymptotic to the logarithmically
   twisted second moment.

## Main declarations

* `Papers.arxiv_2411_05573.integral_inv_log_pow_step`,
  `Papers.arxiv_2411_05573.integral_inv_log_pow_expansion`,
  `Papers.arxiv_2411_05573.integral_inv_log_pow_le`
* `Papers.arxiv_2411_05573.betaFromCoeffs`,
  `Papers.arxiv_2411_05573.partial_summation_asymp_expansion_exact`,
  `Papers.arxiv_2411_05573.partial_summation_asymp_expansion_bound`,
  `Papers.arxiv_2411_05573.partial_summation_isBigO`
* `Papers.arxiv_2411_05573.twistedSecondMoment_asymp_of_secondMoment`

## Source correspondence

Corresponds to `main.tex`: `\label{lem:TwistSecond}` (lines 237–257)
and `\label{lem:JkAsympExpansion}`, `\label{eq:JkSumCk}` (lines 639–707).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_05573

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-! ### Logarithmic integral asymptotic expansion -/

private lemma integral_log_Icc_two (X : ℝ) :
    ∫ t in (2 : ℝ)..X, Real.log t = X * Real.log X - X - (2 * Real.log 2 - 2) := by
  rw [integral_log]
  ring

private lemma integral_one_Icc_two (X : ℝ) : ∫ _ in (2 : ℝ)..X, (1 : ℝ) = X - 2 :=
  integral_one

/-- Derivative of `u ↦ ((Real.log u) ^ k)⁻¹` for `u > 1`. -/
private lemma hasDerivAt_inv_log_pow (k : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ ((Real.log u) ^ k)⁻¹)
      (-(k : ℝ) / (t * (Real.log t) ^ (k + 1))) t := by
  cases k with
  | zero => simpa using hasDerivAt_const t (1 : ℝ)
  | succ m =>
    have ht0 : t ≠ 0 := by linarith
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    have hpow_ne : (Real.log t) ^ (m + 1) ≠ 0 := pow_ne_zero _ hlog_ne
    have h1 : HasDerivAt (fun u : ℝ ↦ (Real.log u) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (Real.log t) ^ m * t⁻¹) t := by
      simpa [Nat.add_sub_cancel] using (Real.hasDerivAt_log ht0).fun_pow (m + 1)
    refine (h1.inv hpow_ne).congr_deriv ?_
    push_cast
    field_simp
    ring

/-- Derivative of `u ↦ u / (Real.log u) ^ j` for `u > 1`. -/
private lemma hasDerivAt_div_log_pow (j : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ u / (Real.log u) ^ j)
      (((Real.log t) ^ j)⁻¹ - (j : ℝ) * ((Real.log t) ^ (j + 1))⁻¹) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h3 := (hasDerivAt_id' t).fun_mul (hasDerivAt_inv_log_pow j ht)
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ div_eq_mul_inv u ((Real.log u) ^ j))
  have h1 : (Real.log t) ^ j ≠ 0 := pow_ne_zero j hlog_ne
  have h2 : (Real.log t) ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) hlog_ne
  field_simp
  ring

/-- One integration-by-parts step for `∫ t in 2..X, ((Real.log t) ^ j)⁻¹` when `2 ≤ X`. -/
theorem integral_inv_log_pow_step (j : ℕ) {X : ℝ} (hX : 2 ≤ X) :
    ∫ t in (2 : ℝ)..X, ((Real.log t) ^ j)⁻¹ =
      X / (Real.log X) ^ j - 2 / (Real.log 2) ^ j +
        (j : ℝ) * ∫ t in (2 : ℝ)..X, ((Real.log t) ^ (j + 1))⁻¹ := by
  have hX1 : 1 < X := lt_of_lt_of_le one_lt_two hX
  have hj := TauCeti.Real.intervalIntegrable_inv_log_pow j one_lt_two hX1
  have hj1 := TauCeti.Real.intervalIntegrable_inv_log_pow (j + 1) one_lt_two hX1
  have hderiv : ∀ t ∈ uIcc (2 : ℝ) X, HasDerivAt (fun u : ℝ ↦ u / (Real.log u) ^ j)
      (((Real.log t) ^ j)⁻¹ - (j : ℝ) * ((Real.log t) ^ (j + 1))⁻¹) t := fun t ht ↦ by
    rw [uIcc_of_le hX, mem_Icc] at ht
    exact hasDerivAt_div_log_pow j (lt_of_lt_of_le one_lt_two ht.1)
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hj.sub (hj1.const_mul (j : ℝ)))
  rw [intervalIntegral.integral_sub hj (hj1.const_mul (j : ℝ)),
    intervalIntegral.integral_const_mul] at hftc
  linarith

/-- Iterated integration-by-parts asymptotic expansion of `∫ t in 2..X, ((Real.log t) ^ j)⁻¹`
for `1 ≤ j ≤ N` and `2 ≤ X`. -/
theorem integral_inv_log_pow_expansion {j N : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) {X : ℝ} (hX : 2 ≤ X) :
    ∫ t in (2 : ℝ)..X, ((Real.log t) ^ j)⁻¹ =
      X * ∑ ℓ ∈ Finset.Icc j N,
          (((ℓ - 1).factorial : ℝ) / ((j - 1).factorial : ℝ)) * ((Real.log X) ^ ℓ)⁻¹ -
        2 * ∑ ℓ ∈ Finset.Icc j N,
          (((ℓ - 1).factorial : ℝ) / ((j - 1).factorial : ℝ)) * ((Real.log 2) ^ ℓ)⁻¹ +
        ((N.factorial : ℝ) / ((j - 1).factorial : ℝ)) *
          ∫ t in (2 : ℝ)..X, ((Real.log t) ^ (N + 1))⁻¹ := by
  have hjf_ne : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  induction N, hjN using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, div_self hjf_ne, one_mul]
    have hfac : (j.factorial : ℝ) / ((j - 1).factorial : ℝ) = (j : ℝ) := by
      have hreal : (j : ℝ) * ((j - 1).factorial : ℝ) = (j.factorial : ℝ) := by
        exact_mod_cast Nat.mul_factorial_pred (by omega)
      rw [div_eq_iff hjf_ne]
      exact hreal.symm
    rw [hfac, integral_inv_log_pow_step j hX]
    simp only [div_eq_mul_inv]
  | succ m hjm ih =>
    have hstep := integral_inv_log_pow_step (m + 1) hX
    have hfac : (((m + 1).factorial : ℝ) / ((j - 1).factorial : ℝ)) =
        ((m.factorial : ℝ) / ((j - 1).factorial : ℝ)) * ((m + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      ring
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel,
      ih, hstep, hfac]
    simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
    ring

private lemma integral_inv_log_pow_nonneg (m : ℕ) {X : ℝ} (hX : 2 ≤ X) :
    0 ≤ ∫ t in (2 : ℝ)..X, ((Real.log t) ^ m)⁻¹ :=
  TauCeti.Real.integral_inv_log_pow_nonneg m one_lt_two hX

/-- Uniform quantitative upper bound on `∫ t in 2..X, ((Real.log t) ^ m)⁻¹` for `4 ≤ X`,
obtained by splitting the integral at `√X`. -/
theorem integral_inv_log_pow_le (m : ℕ) {X : ℝ} (hX : 4 ≤ X) :
    ∫ t in (2 : ℝ)..X, ((Real.log t) ^ m)⁻¹ ≤
      (2 ^ m * X) / (Real.log X) ^ m + Real.sqrt X / (Real.log 2) ^ m := by
  have hX0 : 0 < X := by linarith
  have hsq2 : 2 ≤ Real.sqrt X := by
    have h4 : Real.sqrt 4 ≤ Real.sqrt X := Real.sqrt_le_sqrt hX
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h4
  have hsqX : Real.sqrt X ≤ X := (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith)))
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hsplit : ∫ t in (2 : ℝ)..X, ((Real.log t) ^ m)⁻¹ =
      (∫ t in (2 : ℝ)..Real.sqrt X, ((Real.log t) ^ m)⁻¹) +
        ∫ t in Real.sqrt X..X, ((Real.log t) ^ m)⁻¹ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (TauCeti.Real.intervalIntegrable_inv_log_pow m one_lt_two (by linarith))
      (TauCeti.Real.intervalIntegrable_inv_log_pow m (by linarith) (by linarith))).symm
  have hb1 : ∫ t in (2 : ℝ)..Real.sqrt X, ((Real.log t) ^ m)⁻¹ ≤
      Real.sqrt X / (Real.log 2) ^ m :=
    (TauCeti.Real.integral_inv_log_pow_le m one_lt_two hsq2).trans (by gcongr; linarith)
  have hb2 : ∫ t in Real.sqrt X..X, ((Real.log t) ^ m)⁻¹ ≤
      (2 ^ m * X) / (Real.log X) ^ m := by
    refine (TauCeti.Real.integral_inv_log_pow_le m (by linarith) hsqX).trans ?_
    rw [Real.log_sqrt hX0.le, div_pow, div_div_eq_mul_div,
      div_le_div_iff_of_pos_right (pow_pos hlogX m)]
    have hsq_nn : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
    have h2m : (0 : ℝ) ≤ 2 ^ m := by positivity
    nlinarith
  rw [hsplit]
  linarith

/-! ### Exact Abel summation and uniform-in-`k` partial summation engine -/

/-- Exact Abel summation identity for `∑ n ∈ Finset.Icc 2 ⌊X⌋₊, g n / (Real.log n) ^ k`
when `g 0 = 0`, `g 1 = 0`, and `2 ≤ X`. -/
theorem sum_Icc_two_div_log_pow_eq_partial_summation (g : ℕ → ℝ) (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    (k : ℕ) {X : ℝ} (hX : 2 ≤ X) :
    ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, g n / (Real.log n) ^ k =
      (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, g n) / (Real.log X) ^ k +
        (k : ℝ) * ∫ x in (2 : ℝ)..X,
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) / (x * (Real.log x) ^ (k + 1)) := by
  set f : ℝ → ℝ := fun u ↦ ((Real.log u) ^ k)⁻¹
  have hf_hasDeriv : ∀ t ∈ Set.Icc (2 : ℝ) X,
      HasDerivAt f (-(k : ℝ) / (t * (Real.log t) ^ (k + 1))) t :=
    fun t ht ↦ hasDerivAt_inv_log_pow k (lt_of_lt_of_le one_lt_two ht.1)
  have hf_cont : ContinuousOn (fun t : ℝ ↦ -(k : ℝ) / (t * (Real.log t) ^ (k + 1)))
      (Set.Icc (2 : ℝ) X) :=
    ContinuousOn.div continuousOn_const (continuousOn_id.mul
      ((Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc (2 : ℝ) X) ↦
        ne_of_gt (by linarith [ht.1])).pow (k + 1)))
      fun t ht ↦ ne_of_gt (mul_pos (by linarith [ht.1])
        (pow_pos (Real.log_pos (lt_of_lt_of_le one_lt_two ht.1)) (k + 1)))
  have habel := sum_mul_eq_sub_integral_mul₁ g hg0 hg1 X
    (fun t ht ↦ (hf_hasDeriv t ht).differentiableAt)
    ((hf_cont.congr fun t ht ↦ (hf_hasDeriv t ht).deriv).integrableOn_Icc)
  have hsum0 : ∀ t : ℝ, ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, g n = ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, g n := fun t ↦ by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, hg0, zero_add,
      ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  have hfloor2 : 2 ≤ ⌊X⌋₊ := Nat.le_floor hX
  have hlhs : ∑ n ∈ Finset.Icc 0 ⌊X⌋₊, f n * g n =
      ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, g n / (Real.log n) ^ k := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, hg0, mul_zero, zero_add,
      ← Finset.Icc_add_one_left_eq_Ioc, zero_add, Finset.Icc_eq_cons_Ioc (by omega),
      Finset.sum_cons, hg1, mul_zero, zero_add, ← Finset.Icc_add_one_left_eq_Ioc]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [f, div_eq_mul_inv, mul_comm]
  have hint_eq : ∫ t in Set.Ioc (2 : ℝ) X, deriv f t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, g n =
      -(k : ℝ) * ∫ x in (2 : ℝ)..X,
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) / (x * (Real.log x) ^ (k + 1)) := by
    rw [intervalIntegral.integral_of_le hX, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [(hf_hasDeriv t ⟨ht.1.le, ht.2⟩).deriv, hsum0 t]
    ring
  rw [hlhs, hsum0 X, hint_eq] at habel
  rw [habel]
  simp only [f, div_eq_mul_inv]
  ring

/-- Asymptotic expansion coefficients `β_{k, n}` expressed directly in terms of an arbitrary
coefficient sequence `c : ℕ → ℝ`. -/
noncomputable def betaFromCoeffs (k : ℕ) (c : ℕ → ℝ) (n : ℤ) : ℝ :=
  if n = -2 then
    2 ^ k * c 0 / ((k + 2).factorial : ℝ)
  else if n = -1 then
    2 ^ k * c 1 / ((k + 1).factorial : ℝ) + (k : ℝ) * 2 ^ k * c 0 / ((k + 2).factorial : ℝ)
  else if n = 0 then
    2 ^ k * (((k + 2) * (k + 1) : ℝ) * c 2 - (k : ℝ) * c 0 + (k * (k + 2) : ℝ) * c 1) /
      ((k + 2).factorial : ℝ)
  else if 1 ≤ n then
    let m := n.toNat
    (if m ≤ k then 2 ^ k * c (m + 2) / ((k - m).factorial : ℝ) else 0) +
      (2 ^ k * ((m - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
        ∑ j ∈ Finset.range (min k (m - 1) + 1), (Nat.choose k j : ℝ) * c (j + 2)
  else
    0

/-- Defining equation of `betaFromCoeffs`. -/
theorem betaFromCoeffs_def (k : ℕ) (c : ℕ → ℝ) (n : ℤ) :
    betaFromCoeffs k c n =
      if n = -2 then 2 ^ k * c 0 / ((k + 2).factorial : ℝ)
      else if n = -1 then
        2 ^ k * c 1 / ((k + 1).factorial : ℝ) + (k : ℝ) * 2 ^ k * c 0 / ((k + 2).factorial : ℝ)
      else if n = 0 then
        2 ^ k * (((k + 2) * (k + 1) : ℝ) * c 2 - (k : ℝ) * c 0 + (k * (k + 2) : ℝ) * c 1) /
          ((k + 2).factorial : ℝ)
      else if 1 ≤ n then
        let m := n.toNat
        (if m ≤ k then 2 ^ k * c (m + 2) / ((k - m).factorial : ℝ) else 0) +
          (2 ^ k * ((m - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
            ∑ j ∈ Finset.range (min k (m - 1) + 1), (Nat.choose k j : ℝ) * c (j + 2)
      else 0 := by rfl

@[simp]
theorem betaFromCoeffs_neg_two (k : ℕ) (c : ℕ → ℝ) :
    betaFromCoeffs k c (-2) = 2 ^ k * c 0 / ((k + 2).factorial : ℝ) := by
  simp [betaFromCoeffs_def]

@[simp]
theorem betaFromCoeffs_neg_one (k : ℕ) (c : ℕ → ℝ) :
    betaFromCoeffs k c (-1) =
      2 ^ k * c 1 / ((k + 1).factorial : ℝ) + (k : ℝ) * 2 ^ k * c 0 / ((k + 2).factorial : ℝ) := by
  simp [betaFromCoeffs_def]

@[simp]
theorem betaFromCoeffs_zero (k : ℕ) (c : ℕ → ℝ) :
    betaFromCoeffs k c 0 =
      2 ^ k * (((k + 2) * (k + 1) : ℝ) * c 2 - (k : ℝ) * c 0 + (k * (k + 2) : ℝ) * c 1) /
        ((k + 2).factorial : ℝ) := by
  simp [betaFromCoeffs_def]

/-- Evaluation of `betaFromCoeffs` at a positive integer `n ≥ 1`. -/
theorem betaFromCoeffs_of_one_le (k : ℕ) (c : ℕ → ℝ) {n : ℤ} (hn : 1 ≤ n) :
    betaFromCoeffs k c n =
      (if n.toNat ≤ k then 2 ^ k * c (n.toNat + 2) / ((k - n.toNat).factorial : ℝ) else 0) +
        (2 ^ k * ((n.toNat - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
          ∑ j ∈ Finset.range (min k (n.toNat - 1) + 1), (Nat.choose k j : ℝ) * c (j + 2) := by
  simp [betaFromCoeffs_def, show n ≠ -2 by omega, show n ≠ -1 by omega, show n ≠ 0 by omega, hn]

/-- Evaluation of `betaFromCoeffs` at a positive natural number `m ≥ 1`. -/
theorem betaFromCoeffs_natCast (k : ℕ) (c : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    betaFromCoeffs k c (m : ℤ) =
      (if m ≤ k then 2 ^ k * c (m + 2) / ((k - m).factorial : ℝ) else 0) +
        (2 ^ k * ((m - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
          ∑ j ∈ Finset.range (min k (m - 1) + 1), (Nat.choose k j : ℝ) * c (j + 2) := by
  simpa using betaFromCoeffs_of_one_le k c (show (1 : ℤ) ≤ (m : ℤ) by exact_mod_cast hm)

/-- Evaluation of `betaFromCoeffs` for `1 ≤ m ≤ k`. -/
theorem betaFromCoeffs_natCast_of_le (k : ℕ) (c : ℕ → ℝ) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    betaFromCoeffs k c (m : ℤ) =
      2 ^ k * c (m + 2) / ((k - m).factorial : ℝ) +
        (2 ^ k * ((m - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
          ∑ j ∈ Finset.range m, (Nat.choose k j : ℝ) * c (j + 2) := by
  rw [betaFromCoeffs_natCast k c hm1, ite_eq_left hmk, show min k (m - 1) + 1 = m by omega]

/-- Evaluation of `betaFromCoeffs` for `m > k`. -/
theorem betaFromCoeffs_natCast_of_gt (k : ℕ) (c : ℕ → ℝ) {m : ℕ} (hkm : k < m) :
    betaFromCoeffs k c (m : ℤ) =
      (2 ^ k * ((m - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * c (j + 2) := by
  rw [betaFromCoeffs_natCast k c (by omega), ite_eq_right (by omega), zero_add,
    show min k (m - 1) + 1 = k + 1 by omega]

/-- `betaFromCoeffs` vanishes for `n < -2`. -/
theorem betaFromCoeffs_of_lt_neg_two (k : ℕ) (c : ℕ → ℝ) {n : ℤ} (hn : n < -2) :
    betaFromCoeffs k c n = 0 := by
  simp [betaFromCoeffs_def, show n ≠ -2 by omega, show n ≠ -1 by omega, show n ≠ 0 by omega,
    show ¬ (1 ≤ n) by omega]

/-- Interval integrability of the Abel-summation step-function integrand on `[2, X]`. -/
private lemma intervalIntegrable_sum_Icc_div_mul_log_pow (g : ℕ → ℝ) (k : ℕ) {X : ℝ}
    (hX : 2 ≤ X) :
    IntervalIntegrable
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) / (x * (Real.log x) ^ (k + 1))) volume 2 X := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hX]
  have hcont : ContinuousOn (fun x : ℝ ↦ (x * (Real.log x) ^ (k + 1))⁻¹) (Set.Icc (2 : ℝ) X) :=
    ContinuousOn.inv₀
      (continuousOn_id.mul
        ((Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc (2 : ℝ) X) ↦
          ne_of_gt (by linarith [hx.1])).pow (k + 1)))
      fun x hx ↦ ne_of_gt (mul_pos (by linarith [hx.1])
        (pow_pos (Real.log_pos (lt_of_lt_of_le one_lt_two hx.1)) (k + 1)))
  have hint := integrableOn_mul_sum_Icc g (m := 1) (by norm_num : (0 : ℝ) ≤ 2)
    hcont.integrableOn_Icc
  exact hint.congr_fun (fun x _ ↦ by rw [div_eq_mul_inv, mul_comm]) measurableSet_Icc

/-- Interval integrability of the main-term polynomial-in-log integrand on `[2, X]`. -/
private lemma intervalIntegrable_mainTerm_div (k : ℕ) (c : ℕ → ℝ) {X : ℝ} (hX : 2 ≤ X) :
    IntervalIntegrable
      (fun x : ℝ ↦
        (x * ∑ j ∈ Finset.range (k + 3),
            c j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j)) /
          (x * (Real.log x) ^ (k + 1))) volume 2 X := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hX]
  have hlog : ContinuousOn Real.log (Set.Icc (2 : ℝ) X) :=
    Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc (2 : ℝ) X) ↦ ne_of_gt (by linarith [hx.1])
  have hsum_cont : ∀ s : Finset ℕ, ContinuousOn
      (fun x : ℝ ↦ ∑ j ∈ s, c j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j))
      (Set.Icc (2 : ℝ) X) := by
    intro s
    classical
    refine Finset.induction_on s (by simpa using continuousOn_const) fun j s hjs ih ↦ ?_
    simpa [Finset.sum_insert hjs] using (continuousOn_const.fun_mul (hlog.fun_pow _)).fun_add ih
  refine ContinuousOn.div (continuousOn_id.mul (hsum_cont _))
    (continuousOn_id.mul (hlog.pow (k + 1))) fun x hx ↦
      ne_of_gt (mul_pos (by linarith [hx.1])
        (pow_pos (Real.log_pos (lt_of_lt_of_le one_lt_two hx.1)) (k + 1)))

/-- Splitting the first three terms `j = 0, 1, 2` off a sum over `Finset.range (k + 3)`. -/
private lemma sum_range_add_three {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.range (k + 3), f j =
      f 0 + f 1 + f 2 + ∑ m ∈ Finset.Icc 1 k, f (m + 2) := by
  rw [show k + 3 = 3 + k by omega, Finset.sum_range_add,
    show ∑ j ∈ Finset.range 3, f j = f 0 + f 1 + f 2 by simp [Finset.sum_range_succ]]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ Finset.mem_Icc.mpr (by
    rw [Finset.mem_range] at hj; omega)) (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
      by rw [Finset.mem_Icc] at hm; omega⟩)
    (fun j _ ↦ by congr 1; omega)

/-- Splitting the first two terms `j = 0, 1` off a sum over `Finset.range (k + 3)`. -/
private lemma sum_range_add_two_shift {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.range (k + 3), f j =
      f 0 + f 1 + ∑ r ∈ Finset.Icc 1 (k + 1), f (r + 1) := by
  rw [show k + 3 = 2 + (k + 1) by omega, Finset.sum_range_add,
    show ∑ j ∈ Finset.range 2, f j = f 0 + f 1 by simp [Finset.sum_range_succ]]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ Finset.mem_Icc.mpr (by
    rw [Finset.mem_range] at hj; omega)) (fun _ _ _ _ h ↦ by omega)
    (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega),
      by rw [Finset.mem_Icc] at hr; omega⟩)
    (fun j _ ↦ by congr 1; omega)

/-- Decomposition of the main boundary term `2 ^ k * M(X) / (Real.log X) ^ k`. -/
private lemma main_boundary_decomp (k : ℕ) (c : ℕ → ℝ) {X : ℝ} (hX : 2 ≤ X) :
    2 ^ k * (X * ∑ j ∈ Finset.range (k + 3),
        c j / ((k + 2 - j).factorial : ℝ) * (Real.log X) ^ (k + 2 - j)) / (Real.log X) ^ k =
      X * (2 ^ k * c 0 / ((k + 2).factorial : ℝ) * (Real.log X) ^ 2 +
        2 ^ k * c 1 / ((k + 1).factorial : ℝ) * Real.log X +
        2 ^ k * c 2 / (k.factorial : ℝ) +
        ∑ m ∈ Finset.Icc 1 k,
          2 ^ k * c (m + 2) / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹) := by
  have hL : Real.log X ≠ 0 := (Real.log_pos (lt_of_lt_of_le one_lt_two hX)).ne'
  have hLk : (Real.log X) ^ k ≠ 0 := pow_ne_zero k hL
  rw [sum_range_add_three]
  have hsum_eq :
      (∑ m ∈ Finset.Icc 1 k,
          c (m + 2) / ((k + 2 - (m + 2)).factorial : ℝ) * (Real.log X) ^ (k + 2 - (m + 2))) *
        (2 ^ k / (Real.log X) ^ k) =
      ∑ m ∈ Finset.Icc 1 k,
          2 ^ k * c (m + 2) / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [show k + 2 - (m + 2) = k - m by omega,
      show (Real.log X) ^ k = (Real.log X) ^ (k - m) * (Real.log X) ^ m by
        rw [← pow_add, Nat.sub_add_cancel hm.2]]
    have h1 : (Real.log X) ^ (k - m) ≠ 0 := pow_ne_zero _ hL
    have h2 : (Real.log X) ^ m ≠ 0 := pow_ne_zero _ hL
    field_simp
  have h0 : (Real.log X) ^ (k + 2) = (Real.log X) ^ k * (Real.log X) ^ 2 := pow_add _ k 2
  have h1 : (Real.log X) ^ (k + 1) = (Real.log X) ^ k * Real.log X := pow_succ _ k
  rw [show k + 2 - 0 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega,
    show k + 2 - 2 = k by omega, ← hsum_eq, h0, h1]
  field_simp

/-- Decomposition of the main integral term
`k * 2 ^ k * ∫_2^X M(x) / (x * (Real.log x) ^ (k + 1))`. -/
private lemma main_integral_decomp (k : ℕ) (c : ℕ → ℝ) {X : ℝ} (hX : 2 ≤ X) :
    (k : ℝ) * 2 ^ k * ∫ x in (2 : ℝ)..X,
        (x * ∑ j ∈ Finset.range (k + 3),
            c j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j)) /
          (x * (Real.log x) ^ (k + 1)) =
      ((k : ℝ) * 2 ^ k * c 0 / ((k + 2).factorial : ℝ)) *
          (X * Real.log X - X - (2 * Real.log 2 - 2)) +
        ((k : ℝ) * 2 ^ k * c 1 / ((k + 1).factorial : ℝ)) * (X - 2) +
        ∑ r ∈ Finset.Icc 1 (k + 1),
          ((k : ℝ) * 2 ^ k * c (r + 1) / ((k + 1 - r).factorial : ℝ)) *
            ∫ x in (2 : ℝ)..X, ((Real.log x) ^ r)⁻¹ := by
  have hX1 : 1 < X := lt_of_lt_of_le one_lt_two hX
  have hint_eq :
      ∫ x in (2 : ℝ)..X,
          (x * ∑ j ∈ Finset.range (k + 3),
              c j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j)) /
            (x * (Real.log x) ^ (k + 1)) =
      ∫ x in (2 : ℝ)..X,
          (c 0 / ((k + 2).factorial : ℝ) * Real.log x +
            c 1 / ((k + 1).factorial : ℝ) * (1 : ℝ) +
            ∑ r ∈ Finset.Icc 1 (k + 1),
              c (r + 1) / ((k + 1 - r).factorial : ℝ) * ((Real.log x) ^ r)⁻¹) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hX, mem_Icc] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hLx : Real.log x ≠ 0 := (Real.log_pos (lt_of_lt_of_le one_lt_two hx.1)).ne'
    have hne : (Real.log x) ^ (k + 1) ≠ 0 := pow_ne_zero _ hLx
    rw [mul_div_mul_left _ _ hx0, sum_range_add_two_shift, add_div, add_div, Finset.sum_div]
    have htail :
        ∑ r ∈ Finset.Icc 1 (k + 1),
          c (r + 1) / ((k + 2 - (r + 1)).factorial : ℝ) * (Real.log x) ^ (k + 2 - (r + 1)) /
            (Real.log x) ^ (k + 1) =
        ∑ r ∈ Finset.Icc 1 (k + 1),
          c (r + 1) / ((k + 1 - r).factorial : ℝ) * ((Real.log x) ^ r)⁻¹ := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      rw [show k + 2 - (r + 1) = k + 1 - r by omega,
        show (Real.log x) ^ (k + 1) = (Real.log x) ^ (k + 1 - r) * (Real.log x) ^ r by
          rw [← pow_add, Nat.sub_add_cancel hr.2]]
      have h1 : (Real.log x) ^ (k + 1 - r) ≠ 0 := pow_ne_zero _ hLx
      have h2 : (Real.log x) ^ r ≠ 0 := pow_ne_zero _ hLx
      field_simp
    rw [htail, show k + 2 - 0 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega,
      show (Real.log x) ^ (k + 2) = (Real.log x) ^ (k + 1) * Real.log x by exact pow_succ _ _]
    congr 1
    field_simp
  have hint_log : IntervalIntegrable
      (fun x : ℝ ↦ c 0 / ((k + 2).factorial : ℝ) * Real.log x) volume 2 X := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hX]
    exact continuousOn_const.mul
      (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc (2 : ℝ) X) ↦
        ne_of_gt (by linarith [hx.1]))
  have hint_r : ∀ r ∈ Finset.Icc 1 (k + 1), IntervalIntegrable
      (fun x : ℝ ↦ c (r + 1) / ((k + 1 - r).factorial : ℝ) * ((Real.log x) ^ r)⁻¹) volume 2 X :=
    fun r _ ↦ (TauCeti.Real.intervalIntegrable_inv_log_pow r one_lt_two hX1).const_mul _
  have hint_sum : IntervalIntegrable
      (fun x : ℝ ↦ ∑ r ∈ Finset.Icc 1 (k + 1),
        c (r + 1) / ((k + 1 - r).factorial : ℝ) * ((Real.log x) ^ r)⁻¹) volume 2 X :=
    (IntervalIntegrable.sum _ hint_r).congr fun x _ ↦ Finset.sum_apply x _ _
  rw [hint_eq, intervalIntegral.integral_add (hint_log.add intervalIntegrable_const) hint_sum,
    intervalIntegral.integral_add hint_log intervalIntegrable_const,
    intervalIntegral.integral_finsetSum hint_r,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_log_Icc_two, integral_one_Icc_two]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [mul_add, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Splitting `Finset.Icc 1 M` at `N` into `Finset.Icc 1 (min M N)` and
`Finset.Icc (N + 1) M`. -/
private lemma sum_Icc_split {α : Type*} [AddCommMonoid α] (M N : ℕ) (f : ℕ → α) :
    ∑ m ∈ Finset.Icc 1 M, f m =
      (∑ m ∈ Finset.Icc 1 (min M N), f m) + ∑ m ∈ Finset.Icc (N + 1) M, f m := by
  rw [show Finset.Icc 1 M = Finset.Icc 1 (min M N) ∪ Finset.Icc (N + 1) M by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, le_min_iff]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Finset.mem_Icc, le_min_iff] at hx1 hx2; omega)]

/-- Double-sum exchange matching the expanded terms against `betaFromCoeffs`. -/
private lemma sum_double_swap_beta {k : ℕ} (hk : 1 ≤ k) (N : ℕ) (c : ℕ → ℝ) (X : ℝ) :
    X * (∑ m ∈ Finset.Icc 1 (min k N),
        2 ^ k * c (m + 2) / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹) +
      X * ∑ r ∈ Finset.Icc 1 (min (k + 1) N),
        ((k : ℝ) * 2 ^ k * c (r + 1) / ((k + 1 - r).factorial : ℝ)) *
          ∑ ℓ ∈ Finset.Icc r N,
            (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log X) ^ ℓ)⁻¹ =
      X * ∑ n ∈ Finset.Icc 1 N, betaFromCoeffs k c (n : ℤ) / (Real.log X) ^ n := by
  rw [← mul_add]
  congr 1
  have hfirst :
      ∑ m ∈ Finset.Icc 1 (min k N),
          2 ^ k * c (m + 2) / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹ =
      ∑ n ∈ Finset.Icc 1 N,
          (if n ≤ k then 2 ^ k * c (n + 2) / ((k - n).factorial : ℝ) else 0) *
            ((Real.log X) ^ n)⁻¹ := by
    rw [show Finset.Icc 1 (min k N) = (Finset.Icc 1 N).filter (fun n ↦ n ≤ k) by
      ext n; simp only [Finset.mem_Icc, Finset.mem_filter, le_min_iff]; omega, Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
  have hsecond :
      ∑ r ∈ Finset.Icc 1 (min (k + 1) N),
          ((k : ℝ) * 2 ^ k * c (r + 1) / ((k + 1 - r).factorial : ℝ)) *
            ∑ ℓ ∈ Finset.Icc r N,
              (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log X) ^ ℓ)⁻¹ =
      ∑ n ∈ Finset.Icc 1 N,
          ((2 ^ k * ((n - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
            ∑ j ∈ Finset.range (min k (n - 1) + 1), (Nat.choose k j : ℝ) * c (j + 2)) *
            ((Real.log X) ^ n)⁻¹ := by
    have hpull :
        ∑ r ∈ Finset.Icc 1 (min (k + 1) N),
            ((k : ℝ) * 2 ^ k * c (r + 1) / ((k + 1 - r).factorial : ℝ)) *
              ∑ ℓ ∈ Finset.Icc r N,
                (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log X) ^ ℓ)⁻¹ =
        ∑ r ∈ Finset.Icc 1 (min (k + 1) N), ∑ ℓ ∈ Finset.Icc 1 N,
            if r ≤ ℓ then
              ((k : ℝ) * 2 ^ k * c (r + 1) / ((k + 1 - r).factorial : ℝ)) *
                (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log X) ^ ℓ)⁻¹
            else 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      rw [Finset.mul_sum, show Finset.Icc r N = (Finset.Icc 1 N).filter (fun ℓ ↦ r ≤ ℓ) by
        ext ℓ; simp only [Finset.mem_Icc, Finset.mem_filter]; omega, Finset.sum_filter]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> ring
    rw [hpull, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [← Finset.sum_filter,
      show (Finset.Icc 1 (min (k + 1) N)).filter (fun r ↦ r ≤ n) =
        Finset.Icc 1 (min (k + 1) n) by
          ext r; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]; omega,
      ← Finset.sum_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ ↦ r - 1)
      (fun r hr ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega))
      (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega), by omega⟩)
      fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    have hchoose : (Nat.choose k (r - 1) : ℝ) * ((r - 1).factorial : ℝ) *
        ((k + 1 - r).factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      have h1 : Nat.choose k (r - 1) * (r - 1).factorial * (k + 1 - r).factorial = k.factorial := by
        rw [show k + 1 - r = k - (r - 1) by omega]
        exact Nat.choose_mul_factorial_mul_factorial (by omega)
      exact_mod_cast h1.trans (Nat.mul_factorial_pred (by omega)).symm
    have h1 : ((r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((k + 1 - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show r - 1 + 2 = r + 1 by omega]
    field_simp
    linear_combination -c (r + 1) * hchoose
  rw [hfirst, hsecond, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n hn ↦ by
    rw [betaFromCoeffs_natCast k c (Finset.mem_Icc.mp hn).1]; ring

/-- Algebraic identity equating the `L^0` coefficient to `betaFromCoeffs k c 0`. -/
private lemma betaFromCoeffs_zero_eq_sum (k : ℕ) (c : ℕ → ℝ) :
    2 ^ k * c 2 / (k.factorial : ℝ) - (k : ℝ) * 2 ^ k * c 0 / ((k + 2).factorial : ℝ) +
      (k : ℝ) * 2 ^ k * c 1 / ((k + 1).factorial : ℝ) = betaFromCoeffs k c 0 := by
  rw [betaFromCoeffs_zero]
  have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hfac2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac2, hfac1]
  have h1' : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2' : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- Exact remainder formula for the partial-summation asymptotic expansion of
`2 ^ k * ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, g n / (Real.log n) ^ k`, valid uniformly for all `k ≥ 1`,
`N ≥ 0`, and `X ≥ 2`. -/
theorem partial_summation_asymp_expansion_exact {k : ℕ} (hk : 1 ≤ k) (N : ℕ) {X : ℝ} (hX : 2 ≤ X)
    (g : ℕ → ℝ) (hg0 : g 0 = 0) (hg1 : g 1 = 0) (c : ℕ → ℝ) :
    let A : ℝ → ℝ := fun x ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n
    let E : ℝ → ℝ := fun x ↦
      A x - x * ∑ j ∈ Finset.range (k + 3),
        c j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j)
    2 ^ k * ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, g n / (Real.log n) ^ k -
        X * (betaFromCoeffs k c (-2) * (Real.log X) ^ 2 +
          betaFromCoeffs k c (-1) * Real.log X +
          betaFromCoeffs k c 0 +
          ∑ n ∈ Finset.Icc 1 N, betaFromCoeffs k c (n : ℤ) / (Real.log X) ^ n) =
      2 ^ k * E X / (Real.log X) ^ k +
        (k : ℝ) * 2 ^ k * (∫ x in (2 : ℝ)..X, E x / (x * (Real.log x) ^ (k + 1))) -
        ((k : ℝ) * 2 ^ k * c 0 / ((k + 2).factorial : ℝ)) * (2 * Real.log 2 - 2) -
        2 * ((k : ℝ) * 2 ^ k * c 1 / ((k + 1).factorial : ℝ)) +
        X * ∑ m ∈ Finset.Icc (N + 1) k,
          2 ^ k * c (m + 2) / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹ -
        2 * ∑ r ∈ Finset.Icc 1 (min (k + 1) N),
          ((k : ℝ) * 2 ^ k * c (r + 1) / ((k + 1 - r).factorial : ℝ)) *
            ∑ ℓ ∈ Finset.Icc r N,
              (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log 2) ^ ℓ)⁻¹ +
        (∑ r ∈ Finset.Icc 1 (min (k + 1) N),
          ((k : ℝ) * 2 ^ k * c (r + 1) / ((k + 1 - r).factorial : ℝ)) *
            ((N.factorial : ℝ) / ((r - 1).factorial : ℝ))) *
          (∫ x in (2 : ℝ)..X, ((Real.log x) ^ (N + 1))⁻¹) +
        ∑ r ∈ Finset.Icc (N + 1) (k + 1),
          ((k : ℝ) * 2 ^ k * c (r + 1) / ((k + 1 - r).factorial : ℝ)) *
            ∫ x in (2 : ℝ)..X, ((Real.log x) ^ r)⁻¹ := by
  intro A E
  set M : ℝ → ℝ := fun x ↦
    x * ∑ j ∈ Finset.range (k + 3),
      c j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j)
  have hA_eq : ∀ x, A x = M x + E x := fun x ↦ by simp [E, M]
  have hA_int := intervalIntegrable_sum_Icc_div_mul_log_pow g k hX
  have hM_int := intervalIntegrable_mainTerm_div k c hX
  have hE_int : IntervalIntegrable
      (fun x : ℝ ↦ E x / (x * (Real.log x) ^ (k + 1))) volume 2 X :=
    (hA_int.sub hM_int).congr fun x _ ↦ by simp [E, A, sub_div]
  have hint_split :
      (∫ x in (2 : ℝ)..X, A x / (x * (Real.log x) ^ (k + 1))) =
      (∫ x in (2 : ℝ)..X, M x / (x * (Real.log x) ^ (k + 1))) +
        ∫ x in (2 : ℝ)..X, E x / (x * (Real.log x) ^ (k + 1)) := by
    rw [← intervalIntegral.integral_add hM_int hE_int]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [hA_eq x, add_div]
  have hstep1 :
      2 ^ k * ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, g n / (Real.log n) ^ k =
      2 ^ k * M X / (Real.log X) ^ k +
        (k : ℝ) * 2 ^ k * (∫ x in (2 : ℝ)..X, M x / (x * (Real.log x) ^ (k + 1))) +
        2 ^ k * E X / (Real.log X) ^ k +
        (k : ℝ) * 2 ^ k * (∫ x in (2 : ℝ)..X, E x / (x * (Real.log x) ^ (k + 1))) := by
    rw [sum_Icc_two_div_log_pow_eq_partial_summation g hg0 hg1 k hX]
    change 2 ^ k * (A X / (Real.log X) ^ k +
        (k : ℝ) * (∫ x in (2 : ℝ)..X, A x / (x * (Real.log x) ^ (k + 1)))) = _
    rw [hA_eq X, hint_split]
    ring
  have hbdry : 2 ^ k * M X / (Real.log X) ^ k = _ := main_boundary_decomp k c hX
  have hintM : (k : ℝ) * 2 ^ k * (∫ x in (2 : ℝ)..X, M x / (x * (Real.log x) ^ (k + 1))) = _ :=
    main_integral_decomp k c hX
  set a : ℕ → ℝ := fun r ↦ (k : ℝ) * 2 ^ k * c (r + 1) / ((k + 1 - r).factorial : ℝ)
  have hsplit_bdry := sum_Icc_split k N fun m ↦
    2 ^ k * c (m + 2) / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹
  have hsplit_int := sum_Icc_split (k + 1) N fun r ↦
    a r * ∫ x in (2 : ℝ)..X, ((Real.log x) ^ r)⁻¹
  have hexpand_low :
      ∑ r ∈ Finset.Icc 1 (min (k + 1) N), a r * ∫ x in (2 : ℝ)..X, ((Real.log x) ^ r)⁻¹ =
      X * ∑ r ∈ Finset.Icc 1 (min (k + 1) N), a r *
            ∑ ℓ ∈ Finset.Icc r N,
              (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log X) ^ ℓ)⁻¹ -
        2 * ∑ r ∈ Finset.Icc 1 (min (k + 1) N), a r *
            ∑ ℓ ∈ Finset.Icc r N,
              (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log 2) ^ ℓ)⁻¹ +
        (∑ r ∈ Finset.Icc 1 (min (k + 1) N),
          a r * ((N.factorial : ℝ) / ((r - 1).factorial : ℝ))) *
          ∫ x in (2 : ℝ)..X, ((Real.log x) ^ (N + 1))⁻¹ := by
    have hterm : ∀ r ∈ Finset.Icc 1 (min (k + 1) N),
        a r * ∫ x in (2 : ℝ)..X, ((Real.log x) ^ r)⁻¹ =
        X * (a r * ∑ ℓ ∈ Finset.Icc r N,
              (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log X) ^ ℓ)⁻¹) -
          2 * (a r * ∑ ℓ ∈ Finset.Icc r N,
              (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log 2) ^ ℓ)⁻¹) +
          (a r * ((N.factorial : ℝ) / ((r - 1).factorial : ℝ))) *
            ∫ x in (2 : ℝ)..X, ((Real.log x) ^ (N + 1))⁻¹ := fun r hr ↦ by
      rw [Finset.mem_Icc] at hr
      rw [integral_inv_log_pow_expansion hr.1 (le_trans hr.2 (min_le_right _ _)) hX]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hstep1, hbdry, hintM]
  dsimp only [a] at hsplit_int hexpand_low
  rw [hsplit_bdry, hsplit_int, hexpand_low, betaFromCoeffs_neg_two, betaFromCoeffs_neg_one,
    ← betaFromCoeffs_zero_eq_sum k c]
  linarith [sum_double_swap_beta hk N c X]

/-- Elementary bound `|2 * Real.log 2 - 2| ≤ 2`. -/
private lemma abs_two_mul_log_two_sub_two_le : |2 * Real.log 2 - 2| ≤ 2 := by
  have h1 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  rw [abs_le]
  constructor <;> linarith

/-- Bound on the error-term integral `∫_2^X E x / (x * (Real.log x) ^ (k + 1))` when
`|E x| ≤ M * x ^ θ` on `[2, X]` for `θ > 0`. -/
private lemma abs_integral_err_div_le {E : ℝ → ℝ} {k : ℕ} {X θ M : ℝ}
    (hX : 2 ≤ X) (hθ : 0 < θ) (hM : 0 ≤ M)
    (hE_int : IntervalIntegrable (fun x : ℝ ↦ E x / (x * (Real.log x) ^ (k + 1))) volume 2 X)
    (hE : ∀ x ∈ Set.Icc (2 : ℝ) X, |E x| ≤ M * x ^ θ) :
    |∫ x in (2 : ℝ)..X, E x / (x * (Real.log x) ^ (k + 1))| ≤
      M * X ^ θ / (θ * (Real.log 2) ^ (k + 1)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h0_notMem : (0 : ℝ) ∉ uIcc (2 : ℝ) X := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  have hrpow_eval : ∫ x in (2 : ℝ)..X, x ^ (θ - 1) = (X ^ θ - 2 ^ θ) / θ := by
    rw [integral_rpow (Or.inr ⟨by linarith, h0_notMem⟩)]
    simp [sub_add_cancel]
  calc
    |∫ x in (2 : ℝ)..X, E x / (x * (Real.log x) ^ (k + 1))|
      ≤ ∫ x in (2 : ℝ)..X, |E x / (x * (Real.log x) ^ (k + 1))| :=
        intervalIntegral.abs_integral_le_integral_abs hX
    _ ≤ ∫ x in (2 : ℝ)..X, (M / (Real.log 2) ^ (k + 1)) * x ^ (θ - 1) := by
        refine intervalIntegral.integral_mono_on hX hE_int.abs
          ((intervalIntegral.intervalIntegrable_rpow (Or.inr h0_notMem)).const_mul _)
          fun x hx ↦ ?_
        have hx0 : 0 < x := by linarith [hx.1]
        have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx.1
        have hden_pos : 0 < x * (Real.log x) ^ (k + 1) :=
          mul_pos hx0 (pow_pos (lt_of_lt_of_le hlog2 hlogx) (k + 1))
        rw [abs_div, abs_of_pos hden_pos, Real.rpow_sub_one hx0.ne']
        have h1 : |E x| / (x * (Real.log x) ^ (k + 1)) ≤
            (M * x ^ θ) / (x * (Real.log x) ^ (k + 1)) :=
          div_le_div_of_nonneg_right (hE x hx) hden_pos.le
        have h2 : (M * x ^ θ) / (x * (Real.log x) ^ (k + 1)) ≤
            (M * x ^ θ) / (x * (Real.log 2) ^ (k + 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
        exact (h1.trans h2).trans_eq (by ring)
    _ = (M / (Real.log 2) ^ (k + 1)) * ((X ^ θ - 2 ^ θ) / θ) := by
        rw [intervalIntegral.integral_const_mul, hrpow_eval]
    _ ≤ (M / (Real.log 2) ^ (k + 1)) * (X ^ θ / θ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff_of_pos_right hθ]
        linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) θ]
    _ = M * X ^ θ / (θ * (Real.log 2) ^ (k + 1)) := by ring

/-- Explicit quantitative upper bound on the remainder of the partial-summation asymptotic
expansion, uniform in `k ≥ 1`, `N ≥ 0`, `X ≥ 4`, the error-term bound `|E x| ≤ M * x ^ θ`,
and the coefficient magnitudes `|c j|`. -/
theorem partial_summation_asymp_expansion_bound {k : ℕ} (hk : 1 ≤ k) (N : ℕ) {X θ M : ℝ}
    (hX : 4 ≤ X) (hθ : 0 < θ) (g : ℕ → ℝ) (hg0 : g 0 = 0) (hg1 : g 1 = 0) (c : ℕ → ℝ)
    (hE : ∀ x ∈ Set.Icc (2 : ℝ) X,
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) -
        x * ∑ j ∈ Finset.range (k + 3),
          c j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j)| ≤ M * x ^ θ) :
    |2 ^ k * ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, g n / (Real.log n) ^ k -
        X * (betaFromCoeffs k c (-2) * (Real.log X) ^ 2 +
          betaFromCoeffs k c (-1) * Real.log X +
          betaFromCoeffs k c 0 +
          ∑ n ∈ Finset.Icc 1 N, betaFromCoeffs k c (n : ℤ) / (Real.log X) ^ n)| ≤
      2 ^ k * M * X ^ θ / (Real.log X) ^ k +
        (k : ℝ) * 2 ^ k * M * X ^ θ / (θ * (Real.log 2) ^ (k + 1)) +
        2 * ((k : ℝ) * 2 ^ k * |c 0| / ((k + 2).factorial : ℝ)) +
        2 * ((k : ℝ) * 2 ^ k * |c 1| / ((k + 1).factorial : ℝ)) +
        X * ∑ m ∈ Finset.Icc (N + 1) k,
          2 ^ k * |c (m + 2)| / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹ +
        2 * ∑ r ∈ Finset.Icc 1 (min (k + 1) N),
          ((k : ℝ) * 2 ^ k * |c (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
            ∑ ℓ ∈ Finset.Icc r N,
              (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log 2) ^ ℓ)⁻¹ +
        (∑ r ∈ Finset.Icc 1 (min (k + 1) N),
          ((k : ℝ) * 2 ^ k * |c (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
            ((N.factorial : ℝ) / ((r - 1).factorial : ℝ))) *
          ((2 ^ (N + 1) * X) / (Real.log X) ^ (N + 1) + Real.sqrt X / (Real.log 2) ^ (N + 1)) +
        ∑ r ∈ Finset.Icc (N + 1) (k + 1),
          ((k : ℝ) * 2 ^ k * |c (r + 1)| / ((k + 1 - r).factorial : ℝ)) *
            ((2 ^ r * X) / (Real.log X) ^ r + Real.sqrt X / (Real.log 2) ^ r) := by
  have hX2 : 2 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  set E : ℝ → ℝ := fun x ↦
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) -
      x * ∑ j ∈ Finset.range (k + 3),
        c j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j)
  have hM : 0 ≤ M := by
    have h2 := hE 2 ⟨le_rfl, hX2⟩
    have h2θ : 0 < (2 : ℝ) ^ θ := Real.rpow_pos_of_pos (by norm_num) θ
    nlinarith [abs_nonneg (E 2)]
  have hexact := partial_summation_asymp_expansion_exact hk N hX2 g hg0 hg1 c
  dsimp only at hexact
  rw [hexact]
  have hE_int : IntervalIntegrable
      (fun x : ℝ ↦ E x / (x * (Real.log x) ^ (k + 1))) volume 2 X :=
    ((intervalIntegrable_sum_Icc_div_mul_log_pow g k hX2).sub
      (intervalIntegrable_mainTerm_div k c hX2)).congr fun x _ ↦ by simp [E, sub_div]
  have hb1 : |2 ^ k * E X / (Real.log X) ^ k| ≤ 2 ^ k * M * X ^ θ / (Real.log X) ^ k := by
    simp only [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hlogX, mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hE X ⟨hX2, le_rfl⟩) (by positivity)) (by positivity)
  have hb2 : |(k : ℝ) * 2 ^ k * (∫ x in (2 : ℝ)..X, E x / (x * (Real.log x) ^ (k + 1)))| ≤
      (k : ℝ) * 2 ^ k * M * X ^ θ / (θ * (Real.log 2) ^ (k + 1)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) * 2 ^ k)]
    exact (mul_le_mul_of_nonneg_left (abs_integral_err_div_le hX2 hθ hM hE_int hE)
      (by positivity)).trans_eq (by ring)
  set a : ℕ → ℝ := fun r ↦ (k : ℝ) * 2 ^ k * c (r + 1) / ((k + 1 - r).factorial : ℝ)
  set a_abs : ℕ → ℝ := fun r ↦ (k : ℝ) * 2 ^ k * |c (r + 1)| / ((k + 1 - r).factorial : ℝ)
  have ha_abs : ∀ r, |a r| = a_abs r := fun r ↦ by
    simp only [a, a_abs, abs_mul, abs_div, Nat.abs_cast, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb3 : |((k : ℝ) * 2 ^ k * c 0 / ((k + 2).factorial : ℝ)) * (2 * Real.log 2 - 2)| ≤
      2 * ((k : ℝ) * 2 ^ k * |c 0| / ((k + 2).factorial : ℝ)) := by
    rw [abs_mul]
    have hcoeff : |(k : ℝ) * 2 ^ k * c 0 / ((k + 2).factorial : ℝ)| =
        (k : ℝ) * 2 ^ k * |c 0| / ((k + 2).factorial : ℝ) := by
      simp only [abs_mul, abs_div, Nat.abs_cast, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hcoeff]
    exact (mul_le_mul_of_nonneg_left abs_two_mul_log_two_sub_two_le (by positivity)).trans_eq
      (by ring)
  have hb4 : |2 * ((k : ℝ) * 2 ^ k * c 1 / ((k + 1).factorial : ℝ))| ≤
      2 * ((k : ℝ) * 2 ^ k * |c 1| / ((k + 1).factorial : ℝ)) := by
    simp only [abs_mul, abs_div, Nat.abs_cast, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      le_refl]
  have hb5 :
      |X * ∑ m ∈ Finset.Icc (N + 1) k,
          2 ^ k * c (m + 2) / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹| ≤
      X * ∑ m ∈ Finset.Icc (N + 1) k,
          2 ^ k * |c (m + 2)| / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹ := by
    rw [abs_mul, abs_of_pos hX0]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun m _ ↦ ?_)) hX0.le
    simp only [abs_mul, abs_div, abs_inv, abs_pow, Nat.abs_cast,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hlogX, le_refl]
  have hb6 :
      |2 * ∑ r ∈ Finset.Icc 1 (min (k + 1) N), a r *
            ∑ ℓ ∈ Finset.Icc r N,
              (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log 2) ^ ℓ)⁻¹| ≤
      2 * ∑ r ∈ Finset.Icc 1 (min (k + 1) N), a_abs r *
            ∑ ℓ ∈ Finset.Icc r N,
              (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log 2) ^ ℓ)⁻¹ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun r _ ↦ ?_)) (by norm_num)
    have hnn : 0 ≤ ∑ ℓ ∈ Finset.Icc r N,
        (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log 2) ^ ℓ)⁻¹ :=
      Finset.sum_nonneg fun ℓ _ ↦ by positivity
    rw [abs_mul, ha_abs, abs_of_nonneg hnn]
  have hb7 :
      |(∑ r ∈ Finset.Icc 1 (min (k + 1) N),
          a r * ((N.factorial : ℝ) / ((r - 1).factorial : ℝ))) *
          (∫ x in (2 : ℝ)..X, ((Real.log x) ^ (N + 1))⁻¹)| ≤
      (∑ r ∈ Finset.Icc 1 (min (k + 1) N),
          a_abs r * ((N.factorial : ℝ) / ((r - 1).factorial : ℝ))) *
          ((2 ^ (N + 1) * X) / (Real.log X) ^ (N + 1) + Real.sqrt X / (Real.log 2) ^ (N + 1)) := by
    rw [abs_mul, abs_of_nonneg (integral_inv_log_pow_nonneg (N + 1) hX2)]
    refine mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_))
      (integral_inv_log_pow_le (N + 1) hX) (integral_inv_log_pow_nonneg (N + 1) hX2)
      (Finset.sum_nonneg fun r _ ↦ by positivity)
    rw [abs_mul, ha_abs, abs_of_nonneg (by positivity)]
  have hb8 :
      |∑ r ∈ Finset.Icc (N + 1) (k + 1), a r * ∫ x in (2 : ℝ)..X, ((Real.log x) ^ r)⁻¹| ≤
      ∑ r ∈ Finset.Icc (N + 1) (k + 1),
          a_abs r * ((2 ^ r * X) / (Real.log X) ^ r + Real.sqrt X / (Real.log 2) ^ r) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [abs_mul, ha_abs, abs_of_nonneg (integral_inv_log_pow_nonneg r hX2)]
    exact mul_le_mul_of_nonneg_left (integral_inv_log_pow_le r hX) (by positivity)
  have htri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : ℝ,
      |x₁ + x₂ - x₃ - x₄ + x₅ - x₆ + x₇ + x₈| ≤
        |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| + |x₈| := fun x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ ↦ by
    linarith [abs_add_le (x₁ + x₂ - x₃ - x₄ + x₅ - x₆ + x₇) x₈,
      abs_add_le (x₁ + x₂ - x₃ - x₄ + x₅ - x₆) x₇, abs_sub (x₁ + x₂ - x₃ - x₄ + x₅) x₆,
      abs_add_le (x₁ + x₂ - x₃ - x₄) x₅, abs_sub (x₁ + x₂ - x₃) x₄,
      abs_sub (x₁ + x₂) x₃, abs_add_le x₁ x₂]
  have hgoal := htri (2 ^ k * E X / (Real.log X) ^ k)
    ((k : ℝ) * 2 ^ k * (∫ x in (2 : ℝ)..X, E x / (x * (Real.log x) ^ (k + 1))))
    (((k : ℝ) * 2 ^ k * c 0 / ((k + 2).factorial : ℝ)) * (2 * Real.log 2 - 2))
    (2 * ((k : ℝ) * 2 ^ k * c 1 / ((k + 1).factorial : ℝ)))
    (X * ∑ m ∈ Finset.Icc (N + 1) k,
      2 ^ k * c (m + 2) / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹)
    (2 * ∑ r ∈ Finset.Icc 1 (min (k + 1) N), a r * ∑ ℓ ∈ Finset.Icc r N,
      (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log 2) ^ ℓ)⁻¹)
    ((∑ r ∈ Finset.Icc 1 (min (k + 1) N), a r * ((N.factorial : ℝ) / ((r - 1).factorial : ℝ))) *
      (∫ x in (2 : ℝ)..X, ((Real.log x) ^ (N + 1))⁻¹))
    (∑ r ∈ Finset.Icc (N + 1) (k + 1), a r * ∫ x in (2 : ℝ)..X, ((Real.log x) ^ r)⁻¹)
  dsimp only [a, a_abs] at hb6 hb7 hb8 hgoal
  linarith

/-- `X ^ α = o(X / (Real.log X) ^ m)` as `X → ∞` for every `α < 1` and `m : ℕ`. -/
private lemma isLittleO_rpow_div_log_pow {α : ℝ} (hα : α < 1) (m : ℕ) :
    (fun X : ℝ ↦ X ^ α) =o[atTop] fun X : ℝ ↦ X / (Real.log X) ^ m := by
  have hlog : (fun X : ℝ ↦ (Real.log X) ^ m) =o[atTop] fun X : ℝ ↦ X ^ (1 - α) := by
    simpa [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (m : ℝ) (sub_pos.mpr hα)
  rw [isLittleO_iff] at hlog ⊢
  intro c hc
  filter_upwards [hlog hc, eventually_ge_atTop (4 : ℝ)] with X hXc hX4
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (pow_nonneg hL.le m),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le (1 - α))] at hXc
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hX0.le α),
    Real.norm_of_nonneg (div_nonneg hX0.le (pow_nonneg hL.le m)),
    mul_div_assoc', le_div_iff₀ (pow_pos hL m)]
  have hmul := mul_le_mul_of_nonneg_left hXc (Real.rpow_nonneg hX0.le α)
  have hpow : X ^ α * (c * X ^ (1 - α)) = c * X := by
    rw [mul_left_comm, ← Real.rpow_add hX0, add_sub_cancel, Real.rpow_one]
  linarith

/-- Eventual inequality `X ^ α ≤ X / (Real.log X) ^ m` for `α < 1`. -/
private lemma eventually_rpow_le_div_log_pow {α : ℝ} (hα : α < 1) (m : ℕ) :
    ∀ᶠ X : ℝ in atTop, X ^ α ≤ X / (Real.log X) ^ m := by
  filter_upwards [(isLittleO_rpow_div_log_pow hα m).bound one_pos,
    eventually_ge_atTop (4 : ℝ)] with X hX hX4
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) α),
    Real.norm_of_nonneg (div_nonneg (by linarith) (pow_nonneg hL.le m))] at hX
  exact hX

/-- For `4 ≤ X`, `1 < Real.log X`. -/
private lemma one_lt_log_of_four_le {X : ℝ} (hX : 4 ≤ X) : 1 < Real.log X := by
  have he : Real.exp 1 < X := lt_of_lt_of_le (Real.exp_one_lt_three.trans (by norm_num)) hX
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he

/-- Upgrading an eventual `O(x ^ θ)` error bound for `E` to a uniform bound on `[2, ∞)`. -/
private lemma exists_unif_err_bound {k : ℕ} (g : ℕ → ℝ) (c : ℕ → ℝ) {θ : ℝ}
    (hE : (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) -
          x * ∑ j ∈ Finset.range (k + 3),
            c j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j)) =O[atTop]
      fun x : ℝ ↦ x ^ θ) :
    ∃ M ≥ 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) -
        x * ∑ j ∈ Finset.range (k + 3),
          c j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j)| ≤
      M * x ^ (max θ (1 / 2)) := by
  set θ' : ℝ := max θ (1 / 2)
  have hθ'_pos : 0 < θ' := lt_of_lt_of_le (by norm_num) (le_max_right θ (1 / 2))
  obtain ⟨C₀, hC₀⟩ := hE.bound
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hC₀
  set X₁ : ℝ := max 2 X₀
  set B : ℝ := (∑ n ∈ Finset.Icc 1 ⌊X₁⌋₊, |g n|) +
    X₁ * ∑ j ∈ Finset.range (k + 3),
      |c j| / ((k + 2 - j).factorial : ℝ) * (Real.log X₁) ^ (k + 2 - j)
  set M : ℝ := max B (max C₀ 0)
  have hM_nn : 0 ≤ M := le_trans (le_max_right C₀ 0) (le_max_right B _)
  refine ⟨M, hM_nn, fun x hx2 ↦ ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  rcases le_or_gt X₁ x with hle | hlt
  · have hbd := hX₀ x (le_trans (le_max_right 2 X₀) hle)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le θ)] at hbd
    have hrpow : x ^ θ ≤ x ^ θ' := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left θ (1 / 2))
    calc
      _ ≤ C₀ * x ^ θ := hbd
      _ ≤ M * x ^ θ := mul_le_mul_of_nonneg_right
          (le_trans (le_max_left C₀ 0) (le_max_right B _)) (by positivity)
      _ ≤ M * x ^ θ' := mul_le_mul_of_nonneg_left hrpow hM_nn
  · have hA_bd : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n| ≤ ∑ n ∈ Finset.Icc 1 ⌊X₁⌋₊, |g n| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hlt.le))
          fun _ _ _ ↦ abs_nonneg _)
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlogx_le : Real.log x ≤ Real.log X₁ := Real.log_le_log hx0 hlt.le
    have hM_bd :
        |x * ∑ j ∈ Finset.range (k + 3),
            c j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j)| ≤
        X₁ * ∑ j ∈ Finset.range (k + 3),
            |c j| / ((k + 2 - j).factorial : ℝ) * (Real.log X₁) ^ (k + 2 - j) := by
      rw [abs_mul, abs_of_pos hx0]
      refine mul_le_mul hlt.le ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)) (abs_nonneg _) (by linarith)
      simp only [abs_mul, abs_div, Nat.abs_cast, abs_pow, abs_of_nonneg hlogx_nn]
      gcongr
    have hEx_le : _ ≤ B := (abs_sub _ _).trans (add_le_add hA_bd hM_bd)
    calc
      _ ≤ B := hEx_le
      _ ≤ M := le_max_left B _
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * x ^ θ' := mul_le_mul_of_nonneg_left (Real.one_le_rpow hx1 hθ'_pos.le) hM_nn

/-- Asymptotic `O_{k, N}(X / (Real.log X) ^ (N + 1))` corollary of the partial-summation engine,
valid for every `k ≥ 1`, `N ≥ 0`, and power-saving exponent `θ < 1`. -/
theorem partial_summation_isBigO {k : ℕ} (hk : 1 ≤ k) (N : ℕ) (g : ℕ → ℝ) (hg0 : g 0 = 0)
    (hg1 : g 1 = 0) (c : ℕ → ℝ) {θ : ℝ} (hθ : θ < 1)
    (hE : (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) -
          x * ∑ j ∈ Finset.range (k + 3),
            c j / ((k + 2 - j).factorial : ℝ) * (Real.log x) ^ (k + 2 - j)) =O[atTop]
      fun x : ℝ ↦ x ^ θ) :
    (fun X : ℝ ↦
      2 ^ k * ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, g n / (Real.log n) ^ k -
        X * (betaFromCoeffs k c (-2) * (Real.log X) ^ 2 +
          betaFromCoeffs k c (-1) * Real.log X +
          betaFromCoeffs k c 0 +
          ∑ n ∈ Finset.Icc 1 N, betaFromCoeffs k c (n : ℤ) / (Real.log X) ^ n)) =O[atTop]
      fun X : ℝ ↦ X / (Real.log X) ^ (N + 1) := by
  set θ' : ℝ := max θ (1 / 2)
  have hθ'_pos : 0 < θ' := lt_of_lt_of_le (by norm_num) (le_max_right θ (1 / 2))
  have hθ'_lt : θ' < 1 := max_lt hθ (by norm_num)
  obtain ⟨M, hM_nn, hE_unif⟩ := exists_unif_err_bound g c hE
  set a : ℕ → ℝ := fun r ↦ (k : ℝ) * 2 ^ k * |c (r + 1)| / ((k + 1 - r).factorial : ℝ)
  have ha_nn : ∀ r, 0 ≤ a r := fun r ↦ by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K_θ : ℝ := 2 ^ k * M + (k : ℝ) * 2 ^ k * M / (θ' * (Real.log 2) ^ (k + 1))
  set K_const : ℝ :=
    2 * ((k : ℝ) * 2 ^ k * |c 0| / ((k + 2).factorial : ℝ)) +
      2 * ((k : ℝ) * 2 ^ k * |c 1| / ((k + 1).factorial : ℝ)) +
      2 * ∑ r ∈ Finset.Icc 1 (min (k + 1) N), a r *
        ∑ ℓ ∈ Finset.Icc r N,
          (((ℓ - 1).factorial : ℝ) / ((r - 1).factorial : ℝ)) * ((Real.log 2) ^ ℓ)⁻¹
  set K_sqrt : ℝ :=
    (∑ r ∈ Finset.Icc 1 (min (k + 1) N),
        a r * ((N.factorial : ℝ) / ((r - 1).factorial : ℝ))) / (Real.log 2) ^ (N + 1) +
      ∑ r ∈ Finset.Icc (N + 1) (k + 1), a r / (Real.log 2) ^ r
  set K_main : ℝ :=
    (∑ m ∈ Finset.Icc (N + 1) k, 2 ^ k * |c (m + 2)| / ((k - m).factorial : ℝ)) +
      (∑ r ∈ Finset.Icc 1 (min (k + 1) N),
        a r * ((N.factorial : ℝ) / ((r - 1).factorial : ℝ))) * 2 ^ (N + 1) +
      ∑ r ∈ Finset.Icc (N + 1) (k + 1), a r * 2 ^ r
  have hK_θ_nn : 0 ≤ K_θ := by positivity
  have hK_const_nn : 0 ≤ K_const :=
    add_nonneg (add_nonneg (by positivity) (by positivity))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ ↦
        mul_nonneg (ha_nn r) (Finset.sum_nonneg fun ℓ _ ↦ by positivity)))
  have hK_sqrt_nn : 0 ≤ K_sqrt :=
    add_nonneg (div_nonneg (Finset.sum_nonneg fun r _ ↦ mul_nonneg (ha_nn r) (by positivity))
      (by positivity)) (Finset.sum_nonneg fun r _ ↦ div_nonneg (ha_nn r) (by positivity))
  refine IsBigO.of_bound (K_θ + K_const + K_sqrt + K_main) ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    eventually_rpow_le_div_log_pow (α := 0) zero_lt_one (N + 1),
    eventually_rpow_le_div_log_pow hθ'_lt (N + 1),
    eventually_rpow_le_div_log_pow (α := 1 / 2) (by norm_num) (N + 1)]
    with X hX4 h1X hθX hsqX
  have hX0 : 0 < X := by linarith
  have hL1 : 1 < Real.log X := one_lt_log_of_four_le hX4
  have hL0 : 0 < Real.log X := by linarith
  rw [Real.rpow_zero] at h1X
  rw [← Real.sqrt_eq_rpow] at hsqX
  have hbd := partial_summation_asymp_expansion_bound hk N hX4 hθ'_pos g hg0 hg1 c
    fun x hx ↦ hE_unif x hx.1
  have hterm_E1 : 2 ^ k * M * X ^ θ' / (Real.log X) ^ k ≤ 2 ^ k * M * X ^ θ' :=
    div_le_self (by positivity) (one_le_pow₀ hL1.le)
  have htail_bd :
      X * ∑ m ∈ Finset.Icc (N + 1) k,
          2 ^ k * |c (m + 2)| / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹ ≤
      (∑ m ∈ Finset.Icc (N + 1) k, 2 ^ k * |c (m + 2)| / ((k - m).factorial : ℝ)) *
          (X / (Real.log X) ^ (N + 1)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hinv : ((Real.log X) ^ m)⁻¹ ≤ ((Real.log X) ^ (N + 1))⁻¹ :=
      inv_anti₀ (pow_pos hL0 (N + 1)) (pow_le_pow_right₀ hL1.le (Finset.mem_Icc.mp hm).1)
    calc
      X * (2 ^ k * |c (m + 2)| / ((k - m).factorial : ℝ) * ((Real.log X) ^ m)⁻¹)
        ≤ X * (2 ^ k * |c (m + 2)| / ((k - m).factorial : ℝ) * ((Real.log X) ^ (N + 1))⁻¹) := by
          gcongr
      _ = 2 ^ k * |c (m + 2)| / ((k - m).factorial : ℝ) * (X / (Real.log X) ^ (N + 1)) := by ring
  have hint2_bd :
      ∑ r ∈ Finset.Icc (N + 1) (k + 1),
          a r * ((2 ^ r * X) / (Real.log X) ^ r + Real.sqrt X / (Real.log 2) ^ r) ≤
      (∑ r ∈ Finset.Icc (N + 1) (k + 1), a r * 2 ^ r) * (X / (Real.log X) ^ (N + 1)) +
        (∑ r ∈ Finset.Icc (N + 1) (k + 1), a r / (Real.log 2) ^ r) * Real.sqrt X := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hdiv : (2 ^ r * X) / (Real.log X) ^ r ≤ 2 ^ r * (X / (Real.log X) ^ (N + 1)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) hX0.le) (pow_pos hL0 (N + 1))
        (pow_le_pow_right₀ hL1.le (Finset.mem_Icc.mp hr).1)
    exact (mul_le_mul_of_nonneg_left
      (add_le_add_left hdiv (Real.sqrt X / (Real.log 2) ^ r)) (ha_nn r)).trans_eq (by ring)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg hX0.le (pow_nonneg hL0.le (N + 1)))]
  have h1 := mul_le_mul_of_nonneg_left hθX hK_θ_nn
  have h2 : K_const ≤ K_const * (X / (Real.log X) ^ (N + 1)) := by
    simpa using mul_le_mul_of_nonneg_left h1X hK_const_nn
  have h3 := mul_le_mul_of_nonneg_left hsqX hK_sqrt_nn
  have hE2 : (k : ℝ) * 2 ^ k * M * X ^ θ' / (θ' * (Real.log 2) ^ (k + 1)) =
      ((k : ℝ) * 2 ^ k * M / (θ' * (Real.log 2) ^ (k + 1))) * X ^ θ' := by ring
  set S₁ : ℝ := ∑ r ∈ Finset.Icc 1 (min (k + 1) N),
    a r * ((N.factorial : ℝ) / ((r - 1).factorial : ℝ))
  have hint1_rw :
      S₁ * ((2 ^ (N + 1) * X) / (Real.log X) ^ (N + 1) + Real.sqrt X / (Real.log 2) ^ (N + 1)) =
      S₁ * 2 ^ (N + 1) * (X / (Real.log X) ^ (N + 1)) + S₁ / (Real.log 2) ^ (N + 1) * Real.sqrt X :=
    by ring
  dsimp only [K_θ, K_const, K_sqrt, K_main, S₁, a] at h1 h2 h3 htail_bd hint2_bd hint1_rw ⊢
  linarith

/-! ### Integration by parts for the twisted second moment -/

/-- A constant function is `O(T ^ α)` at infinity for any `α > 0`. -/
private lemma isBigO_const_rpow (C : ℝ) {α : ℝ} (hα : 0 < α) :
    (fun _ : ℝ ↦ C) =O[atTop] fun T : ℝ ↦ T ^ α :=
  (isLittleO_const_left.mpr (Or.inr
    ((tendsto_abs_atTop_atTop.comp (tendsto_rpow_atTop hα)).congr
      fun _ ↦ (Real.norm_eq_abs _).symm))).isBigO

/-- `T ^ α = O(T ^ β)` at infinity whenever `α ≤ β`. -/
private lemma isBigO_rpow_of_le {α β : ℝ} (h : α ≤ β) :
    (fun T : ℝ ↦ T ^ α) =O[atTop] fun T : ℝ ↦ T ^ β := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact Real.rpow_le_rpow_of_exponent_le hT h

/-- `Real.log (T / (2 * Real.pi)) = O(T ^ α)` at infinity for any `α > 0`. -/
private lemma isBigO_log_div_two_pi_rpow {α : ℝ} (hα : 0 < α) :
    (fun T : ℝ ↦ Real.log (T / (2 * Real.pi))) =O[atTop] fun T : ℝ ↦ T ^ α := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ((isLittleO_log_rpow_atTop hα).isBigO.sub
    (isBigO_const_rpow (Real.log (2 * Real.pi)) hα)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (Real.log_div hT.ne' h2pi.ne').symm

/-- Continuity of `t ↦ Real.log (t / (2 * Real.pi))` on `[1, ∞)`. -/
private lemma continuousOn_log_div_two_pi :
    ContinuousOn (fun t : ℝ ↦ Real.log (t / (2 * Real.pi))) (Set.Ici 1) :=
  Real.continuousOn_log.comp (continuousOn_id.div_const _) fun t ht ↦
    (div_pos (by linarith [mem_Ici.mp ht]) (by positivity)).ne'

/-- Derivative of `u ↦ Real.log (u / (2 * Real.pi))` at any `t > 0`. -/
private lemma hasDerivAt_log_div_two_pi {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ Real.log (u / (2 * Real.pi))) t⁻¹ t := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine (((hasDerivAt_id' t).div_const (2 * Real.pi)).log (div_pos ht h2pi).ne').congr_deriv ?_
  field_simp

/-- Interval integrability of `t ↦ f t / t` on `[a, b]` when `f` is continuous on `[1, ∞)`. -/
private lemma intervalIntegrable_div_id_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 1)) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ f t / t) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact (hf.mono fun t (ht : t ∈ Set.Icc a b) ↦ ha.trans ht.1).div continuousOn_id
    fun t ht ↦ by linarith [ha.trans ht.1]

/-- Exact evaluation of `∫ t in 1..T, Real.log (t / (2 * Real.pi))` for `1 ≤ T`. -/
private lemma integral_log_div_two_pi {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in (1 : ℝ)..T, Real.log (t / (2 * Real.pi)) =
      T * Real.log (T / (2 * Real.pi)) - T - (Real.log (1 / (2 * Real.pi)) - 1) := by
  have hderiv : ∀ t ∈ uIcc (1 : ℝ) T,
      HasDerivAt (fun u : ℝ ↦ u * Real.log (u / (2 * Real.pi)) - u)
        (Real.log (t / (2 * Real.pi))) t := fun t ht ↦ by
    rw [uIcc_of_le hT, mem_Icc] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    refine (((hasDerivAt_id' t).fun_mul (hasDerivAt_log_div_two_pi ht0)).fun_sub
      (hasDerivAt_id' t)).congr_deriv ?_
    have ht_ne : t ≠ 0 := ht0.ne'
    field_simp
    ring
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.log (t / (2 * Real.pi))) (uIcc (1 : ℝ) T) :=
    continuousOn_log_div_two_pi.mono (by rw [uIcc_of_le hT]; exact fun t ht ↦ ht.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

/-- Integration by parts for `∫ t in 1..T, Real.log (t / (2 * Real.pi)) * F t`. -/
private lemma integral_log_div_two_pi_mul_eq {F : ℝ → ℝ} (hF : Continuous F) {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in (1 : ℝ)..T, Real.log (t / (2 * Real.pi)) * F t =
      Real.log (T / (2 * Real.pi)) * (∫ s in (1 : ℝ)..T, F s) -
        ∫ t in (1 : ℝ)..T, (∫ s in (1 : ℝ)..t, F s) / t := by
  have hu : ∀ t ∈ uIcc (1 : ℝ) T, HasDerivAt (fun u : ℝ ↦ Real.log (u / (2 * Real.pi))) t⁻¹ t :=
    fun t ht ↦ hasDerivAt_log_div_two_pi (by rw [uIcc_of_le hT, mem_Icc] at ht; linarith [ht.1])
  have hv : ∀ t ∈ uIcc (1 : ℝ) T, HasDerivAt (fun u : ℝ ↦ ∫ s in (1 : ℝ)..u, F s) (F t) t :=
    fun t _ ↦ intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 1 t)
      (hF.stronglyMeasurableAtFilter volume (𝓝 t)) hF.continuousAt
  have hu' : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 1 T :=
    (intervalIntegrable_div_id_of_continuousOn continuousOn_const le_rfl hT).congr
      fun t _ ↦ one_div t
  have hibp :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' (hF.intervalIntegrable 1 T)
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at hibp
  rw [hibp]
  congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [div_eq_mul_inv, mul_comm]

/-- If `R` is continuous on `[1, ∞)` and `R t = O(t ^ α)` for `α > 0`, then
`∫ t in 1..T, R t / t = O(T ^ α)`. -/
private lemma isBigO_integral_div_of_isBigO_rpow {R : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hR_cont : ContinuousOn R (Set.Ici 1)) (hR : R =O[atTop] fun t : ℝ ↦ t ^ α) :
    (fun T : ℝ ↦ ∫ t in (1 : ℝ)..T, R t / t) =O[atTop] fun T : ℝ ↦ T ^ α := by
  obtain ⟨C, hC⟩ := hR.bound
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hC.and (eventually_ge_atTop (1 : ℝ)))
  have hT₀1 : 1 ≤ T₀ := (hT₀ T₀ le_rfl).2
  set C' : ℝ := max C 0
  set K₀ : ℝ := |∫ t in (1 : ℝ)..T₀, R t / t|
  refine IsBigO.of_bound (K₀ + C' / α) ?_
  filter_upwards [eventually_ge_atTop T₀] with T hT
  have hT1 : 1 ≤ T := hT₀1.trans hT
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_div_id_of_continuousOn hR_cont le_rfl hT₀1)
    (intervalIntegrable_div_id_of_continuousOn hR_cont hT₀1 hT)).symm
  have h0_notMem : (0 : ℝ) ∉ uIcc T₀ T := by rw [uIcc_of_le hT]; intro h; linarith [h.1]
  have htail : |∫ t in T₀..T, R t / t| ≤ (C' / α) * T ^ α := by
    have hrpow_eval : ∫ t in T₀..T, t ^ (α - 1) = (T ^ α - T₀ ^ α) / α := by
      rw [integral_rpow (Or.inr ⟨by linarith, h0_notMem⟩)]; simp [sub_add_cancel]
    calc
      |∫ t in T₀..T, R t / t|
        ≤ ∫ t in T₀..T, |R t / t| := intervalIntegral.abs_integral_le_integral_abs hT
      _ ≤ ∫ t in T₀..T, C' * t ^ (α - 1) := by
          refine intervalIntegral.integral_mono_on hT
            (intervalIntegrable_div_id_of_continuousOn hR_cont hT₀1 hT).abs
            ((intervalIntegral.intervalIntegrable_rpow (Or.inr h0_notMem)).const_mul C')
            fun t ht ↦ ?_
          have ht0 : 0 < t := by linarith [ht.1]
          have hbd := (hT₀ t ht.1).1
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le α)] at hbd
          rw [abs_div, abs_of_pos ht0, Real.rpow_sub_one ht0.ne', mul_div_assoc']
          exact div_le_div_of_nonneg_right
            (hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))) ht0.le
      _ = C' * ((T ^ α - T₀ ^ α) / α) := by rw [intervalIntegral.integral_const_mul, hrpow_eval]
      _ ≤ C' * (T ^ α / α) := by
          refine mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hα).mpr ?_)
            (le_max_right C 0)
          linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ T₀) α]
      _ = (C' / α) * T ^ α := by ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) α), hsplit]
  have hK : K₀ ≤ K₀ * T ^ α := by
    simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow hT1 hα.le) (abs_nonneg _)
  linarith [abs_add_le (∫ t in (1 : ℝ)..T₀, R t / t) (∫ t in T₀..T, R t / t)]

/-- If `F` is continuous and `∫_1^t F = O(t ^ (3 / 2))`, then
`∫_1^T t⁻¹ * F t = O(T ^ (1 / 2))`. -/
private lemma isBigO_integral_inv_mul_of_primitive_isBigO {F : ℝ → ℝ} (hF : Continuous F)
    (hI : (fun t : ℝ ↦ ∫ s in (1 : ℝ)..t, F s) =O[atTop] fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) :
    (fun T : ℝ ↦ ∫ t in (1 : ℝ)..T, t⁻¹ * F t) =O[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) := by
  set I : ℝ → ℝ := fun t ↦ ∫ s in (1 : ℝ)..t, F s
  have hI_cont : Continuous I :=
    intervalIntegral.continuous_primitive (fun a b ↦ hF.intervalIntegrable a b) 1
  have hibp : ∀ T : ℝ, 1 ≤ T →
      ∫ t in (1 : ℝ)..T, t⁻¹ * F t = T⁻¹ * I T + ∫ t in (1 : ℝ)..T, (I t / t) / t := by
    intro T hT
    have hu : ∀ t ∈ uIcc (1 : ℝ) T, HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(t ^ 2)⁻¹) t := fun t ht ↦
      hasDerivAt_inv (by rw [uIcc_of_le hT, mem_Icc] at ht; linarith [ht.1])
    have hv : ∀ t ∈ uIcc (1 : ℝ) T, HasDerivAt I (F t) t :=
      fun t _ ↦ intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 1 t)
        (hF.stronglyMeasurableAtFilter volume (𝓝 t)) hF.continuousAt
    have hu' : IntervalIntegrable (fun t : ℝ ↦ -(t ^ 2)⁻¹) volume 1 T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hT]
      exact ((continuousOn_pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1])).neg
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' (hF.intervalIntegrable 1 T)
    simp only [I, intervalIntegral.integral_same, mul_zero, sub_zero] at h
    rw [h, show ∫ t in (1 : ℝ)..T, -(t ^ 2)⁻¹ * ∫ s in (1 : ℝ)..t, F s =
        -(∫ t in (1 : ℝ)..T, ((∫ s in (1 : ℝ)..t, F s) / t) / t) by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring, sub_neg_eq_add]
  have hinv : (fun t : ℝ ↦ t⁻¹) =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) :=
    IsBigO.of_bound 1 (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t _; rw [Real.rpow_neg_one, one_mul])
  have hterm1 : (fun T : ℝ ↦ T⁻¹ * I T) =O[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) := by
    simpa [Pi.mul_def] using
      hinv.mul_atTop_rpow_of_isBigO_rpow (-1) (3 / 2) (1 / 2) hI (by norm_num)
  have hIdiv : (fun t : ℝ ↦ I t / t) =O[atTop] fun t : ℝ ↦ t ^ (1 / 2 : ℝ) :=
    (hI.mul_atTop_rpow_of_isBigO_rpow (3 / 2) (-1) (1 / 2) hinv (by norm_num)).congr_left
      fun t ↦ by simp [div_eq_mul_inv]
  have hterm2 := isBigO_integral_div_of_isBigO_rpow (by norm_num : (0 : ℝ) < 1 / 2)
    (hI_cont.continuousOn.div continuousOn_id fun t ht ↦
      ne_of_gt (by dsimp; linarith [mem_Ici.mp ht])) hIdiv
  refine (hterm1.add hterm2).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  exact (hibp T hT).symm

/-- Real main-integral asymptotic for the twisted second moment. -/
private lemma twistedSecondMoment_main_isBigO {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_asymp : ∀ ε > 0,
      (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, F t) -
        (T * Real.log (T / (2 * Real.pi)) + (2 * Real.eulerMascheroniConstant - 1) * T)) =O[atTop]
        fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε))
    {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦
      (1 / (2 * Real.pi)) * (∫ t in (1 : ℝ)..T, Real.log (t / (2 * Real.pi)) * F t) -
        ((T / (2 * Real.pi)) * (Real.log (T / (2 * Real.pi))) ^ 2 +
          (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) *
            (-2 + 2 * Real.eulerMascheroniConstant) +
          (T / (2 * Real.pi)) * (2 - 2 * Real.eulerMascheroniConstant))) =O[atTop]
      fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
  set γ₀ : ℝ := Real.eulerMascheroniConstant
  set I : ℝ → ℝ := fun t ↦ ∫ s in (1 : ℝ)..t, F s
  set M : ℝ → ℝ := fun t ↦ t * Real.log (t / (2 * Real.pi)) + (2 * γ₀ - 1) * t
  set R : ℝ → ℝ := fun t ↦ I t - M t
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hM_cont : ContinuousOn M (Set.Ici 1) :=
    (continuousOn_id.mul continuousOn_log_div_two_pi).add (continuousOn_const.mul continuousOn_id)
  have hI_cont : Continuous I :=
    intervalIntegral.continuous_primitive (fun a b ↦ hF_cont.intervalIntegrable a b) 1
  have hR_cont : ContinuousOn R (Set.Ici 1) := hI_cont.continuousOn.sub hM_cont
  have hmain_exact : ∀ T : ℝ, 1 ≤ T →
      (1 / (2 * Real.pi)) * (∫ t in (1 : ℝ)..T, Real.log (t / (2 * Real.pi)) * F t) -
        ((T / (2 * Real.pi)) * (Real.log (T / (2 * Real.pi))) ^ 2 +
          (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) * (-2 + 2 * γ₀) +
          (T / (2 * Real.pi)) * (2 - 2 * γ₀)) =
      (1 / (2 * Real.pi)) *
        (Real.log (T / (2 * Real.pi)) * R T - (∫ t in (1 : ℝ)..T, R t / t) +
          (Real.log (1 / (2 * Real.pi)) - 1 + (2 * γ₀ - 1))) := by
    intro T hT
    have hI_div_split : (∫ t in (1 : ℝ)..T, I t / t) =
        (∫ t in (1 : ℝ)..T, M t / t) + ∫ t in (1 : ℝ)..T, R t / t := by
      rw [← intervalIntegral.integral_add
        (intervalIntegrable_div_id_of_continuousOn hM_cont le_rfl hT)
        (intervalIntegrable_div_id_of_continuousOn hR_cont le_rfl hT)]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp [R, sub_div]
    have hM_div_eval : ∫ t in (1 : ℝ)..T, M t / t =
        (T * Real.log (T / (2 * Real.pi)) - T - (Real.log (1 / (2 * Real.pi)) - 1)) +
          (2 * γ₀ - 1) * (T - 1) := by
      have hcongr : ∫ t in (1 : ℝ)..T, M t / t =
          ∫ t in (1 : ℝ)..T, (Real.log (t / (2 * Real.pi)) + (2 * γ₀ - 1)) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hT, mem_Icc] at ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          simp only [M]; field_simp
      have hlog_int : IntervalIntegrable (fun t : ℝ ↦ Real.log (t / (2 * Real.pi))) volume 1 T :=
        (continuousOn_log_div_two_pi.mono
          (by rw [uIcc_of_le hT]; exact fun t ht ↦ ht.1)).intervalIntegrable
      rw [hcongr, intervalIntegral.integral_add hlog_int intervalIntegrable_const,
        integral_log_div_two_pi hT, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hIT : ∫ s in (1 : ℝ)..T, F s = M T + R T := by simp [R, I]
    rw [integral_log_div_two_pi_mul_eq hF_cont hT, hIT]
    change (1 / (2 * Real.pi)) *
        (Real.log (T / (2 * Real.pi)) * (M T + R T) - ∫ t in (1 : ℝ)..T, I t / t) - _ = _
    rw [hI_div_split, hM_div_eval]
    simp only [M]; field_simp; ring
  have hbdry_err : (fun T : ℝ ↦ Real.log (T / (2 * Real.pi)) * R T) =O[atTop]
      fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
    simpa [Pi.mul_def] using
      (isBigO_log_div_two_pi_rpow (half_pos hε)).mul_atTop_rpow_of_isBigO_rpow
        (ε / 2) ((1 / 2 : ℝ) + ε / 2) ((1 / 2 : ℝ) + ε) (hF_asymp (ε / 2) (half_pos hε))
        (by linarith)
  have hint_err := isBigO_integral_div_of_isBigO_rpow (by linarith) hR_cont (hF_asymp ε hε)
  have hconst_err := isBigO_const_rpow (Real.log (1 / (2 * Real.pi)) - 1 + (2 * γ₀ - 1))
    (by linarith : (0 : ℝ) < 1 / 2 + ε)
  refine (((hbdry_err.sub hint_err).add hconst_err).const_mul_left (1 / (2 * Real.pi))).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  exact (hmain_exact T hT).symm

/-- Weight-perturbation integral bound for the twisted second moment. -/
private lemma twistedSecondMoment_pert_isBigO {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_nonneg : ∀ t ≥ 1, 0 ≤ F t) {w : ℝ → ℂ} (hw_cont : Continuous w)
    (hw_asymp : (fun t : ℝ ↦ w t - ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)) =O[atTop]
      fun t : ℝ ↦ (1 + t)⁻¹)
    (hF_asymp : ∀ ε > 0,
      (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, F t) -
        (T * Real.log (T / (2 * Real.pi)) + (2 * Real.eulerMascheroniConstant - 1) * T)) =O[atTop]
        fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε))
    {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ ↦ ∫ t in (1 : ℝ)..T,
      (w t - ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)) * (F t : ℂ)) =O[atTop]
      fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
  set γ₀ : ℝ := Real.eulerMascheroniConstant
  set I : ℝ → ℝ := fun t ↦ ∫ s in (1 : ℝ)..t, F s
  set r : ℝ → ℂ := fun t ↦ w t - ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)
  have hI_three_halves : I =O[atTop] fun t : ℝ ↦ t ^ (3 / 2 : ℝ) := by
    have ht1 : (fun t : ℝ ↦ t) =O[atTop] fun t : ℝ ↦ t ^ (1 : ℝ) :=
      IsBigO.of_bound 1 (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _; rw [Real.rpow_one, one_mul])
    have hM1 : (fun t : ℝ ↦ t * Real.log (t / (2 * Real.pi))) =O[atTop]
        fun t : ℝ ↦ t ^ (3 / 2 : ℝ) := by
      simpa [Pi.mul_def] using ht1.mul_atTop_rpow_of_isBigO_rpow 1 (1 / 2) (3 / 2)
        (isBigO_log_div_two_pi_rpow (by norm_num)) (by norm_num)
    have hM2 :=
      (ht1.const_mul_left (2 * γ₀ - 1)).trans (isBigO_rpow_of_le (β := 3 / 2) (by norm_num))
    have hR1 :=
      (hF_asymp (1 / 2) (by norm_num)).trans (isBigO_rpow_of_le (β := 3 / 2) (by norm_num))
    exact ((hM1.add hM2).add hR1).congr'
      (Eventually.of_forall fun t ↦ by simp [I]) EventuallyEq.rfl
  have hinvF_O := (isBigO_integral_inv_mul_of_primitive_isBigO hF_cont hI_three_halves).trans
    (isBigO_rpow_of_le (β := (1 / 2 : ℝ) + ε) (by linarith))
  obtain ⟨Cw, hCw⟩ := hw_asymp.bound
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hCw.and (eventually_ge_atTop (1 : ℝ)))
  have hT₁1 : 1 ≤ T₁ := (hT₁ T₁ le_rfl).2
  set Cw' : ℝ := max Cw 0
  have hCw'_nn : 0 ≤ Cw' := le_max_right Cw 0
  have hrF_int : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ r t * (F t : ℂ)) volume a b := fun a b ha hab ↦
    ((hw_cont.continuousOn.sub (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_log_div_two_pi.mono fun t ht ↦ by
        rw [uIcc_of_le hab] at ht; exact ha.trans ht.1))).mul
      (Complex.continuous_ofReal.comp hF_cont).continuousOn).intervalIntegrable
  have hinvF_int : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ t⁻¹ * F t) volume a b := fun a b ha hab ↦
    (intervalIntegrable_div_id_of_continuousOn hF_cont.continuousOn ha hab).congr
      fun t _ ↦ by rw [div_eq_mul_inv, mul_comm]
  set K₁ : ℝ := ‖∫ t in (1 : ℝ)..T₁, r t * (F t : ℂ)‖
  refine IsBigO.trans ?_
    ((isBigO_const_rpow K₁ (by linarith : (0 : ℝ) < 1 / 2 + ε)).add (hinvF_O.const_mul_left Cw'))
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop T₁] with T hT
  have hT1 : 1 ≤ T := hT₁1.trans hT
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hrF_int 1 T₁ le_rfl hT₁1) (hrF_int T₁ T hT₁1 hT)).symm
  have htail : ‖∫ t in T₁..T, r t * (F t : ℂ)‖ ≤ Cw' * ∫ t in (1 : ℝ)..T, t⁻¹ * F t := by
    have h2 : ∫ t in T₁..T, ‖r t * (F t : ℂ)‖ ≤ ∫ t in T₁..T, Cw' * (t⁻¹ * F t) := by
      refine intervalIntegral.integral_mono_on hT (hrF_int T₁ T hT₁1 hT).norm
        ((hinvF_int T₁ T hT₁1 hT).const_mul Cw') fun t ht ↦ ?_
      have ht0 : 0 < t := by linarith [hT₁1.trans ht.1]
      have hFnn : 0 ≤ F t := hF_nonneg t (hT₁1.trans ht.1)
      have hbd := (hT₁ t ht.1).1
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 1 + t))] at hbd
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hFnn]
      calc
        ‖r t‖ * F t ≤ (Cw' * (1 + t)⁻¹) * F t :=
          mul_le_mul_of_nonneg_right
            (hbd.trans (mul_le_mul_of_nonneg_right (le_max_left Cw 0) (by positivity))) hFnn
        _ ≤ (Cw' * t⁻¹) * F t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (inv_anti₀ ht0 (by linarith)) hCw'_nn) hFnn
        _ = Cw' * (t⁻¹ * F t) := by ring
    have h3 : ∫ t in T₁..T, t⁻¹ * F t ≤ ∫ t in (1 : ℝ)..T, t⁻¹ * F t := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hinvF_int 1 T₁ le_rfl hT₁1) (hinvF_int T₁ T hT₁1 hT)
      have hnn : 0 ≤ ∫ t in (1 : ℝ)..T₁, t⁻¹ * F t :=
        intervalIntegral.integral_nonneg hT₁1 fun t ht ↦
          mul_nonneg (inv_nonneg.mpr (by linarith [ht.1])) (hF_nonneg t ht.1)
      linarith
    calc
      ‖∫ t in T₁..T, r t * (F t : ℂ)‖ ≤ Cw' * ∫ t in T₁..T, t⁻¹ * F t := by
        rw [← intervalIntegral.integral_const_mul]
        exact (intervalIntegral.norm_integral_le_integral_norm hT).trans h2
      _ ≤ Cw' * ∫ t in (1 : ℝ)..T, t⁻¹ * F t := mul_le_mul_of_nonneg_left h3 hCw'_nn
  have hnn_int : 0 ≤ ∫ t in (1 : ℝ)..T, t⁻¹ * F t :=
    intervalIntegral.integral_nonneg hT1 fun t ht ↦
      mul_nonneg (inv_nonneg.mpr (by linarith [ht.1])) (hF_nonneg t ht.1)
  rw [one_mul, hsplit,
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hCw'_nn hnn_int))]
  linarith [norm_add_le (∫ t in (1 : ℝ)..T₁, r t * (F t : ℂ)) (∫ t in T₁..T, r t * (F t : ℂ))]

/-- Integration-by-parts transfer from an unweighted second-moment asymptotic to the
logarithmically twisted second moment. -/
theorem twistedSecondMoment_asymp_of_secondMoment {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_nonneg : ∀ t ≥ 1, 0 ≤ F t) {w : ℝ → ℂ} (hw_cont : Continuous w)
    (hw_asymp : (fun t : ℝ ↦ w t - ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)) =O[atTop]
      fun t : ℝ ↦ (1 + t)⁻¹)
    (hF_asymp : ∀ ε > 0,
      (fun T : ℝ ↦ (∫ t in (1 : ℝ)..T, F t) -
        (T * Real.log (T / (2 * Real.pi)) + (2 * Real.eulerMascheroniConstant - 1) * T)) =O[atTop]
        fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε)) :
    ∀ ε > 0,
      (fun T : ℝ ↦
        (1 / (2 * (Real.pi : ℂ))) * (∫ t in (1 : ℝ)..T, w t * (F t : ℂ)) -
          (((T / (2 * Real.pi)) * (Real.log (T / (2 * Real.pi))) ^ 2 +
            (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) *
              (-2 + 2 * Real.eulerMascheroniConstant) +
            (T / (2 * Real.pi)) * (2 - 2 * Real.eulerMascheroniConstant) : ℝ) : ℂ)) =O[atTop]
        fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) := by
  intro ε hε
  set r : ℝ → ℂ := fun t ↦ w t - ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)
  have hmain_complex_O :
      (fun T : ℝ ↦
        (((1 / (2 * Real.pi)) * (∫ t in (1 : ℝ)..T, Real.log (t / (2 * Real.pi)) * F t) -
          ((T / (2 * Real.pi)) * (Real.log (T / (2 * Real.pi))) ^ 2 +
            (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) *
              (-2 + 2 * Real.eulerMascheroniConstant) +
            (T / (2 * Real.pi)) * (2 - 2 * Real.eulerMascheroniConstant)) : ℝ) : ℂ)) =O[atTop]
        fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + ε) :=
    IsBigO.of_norm_left ((twistedSecondMoment_main_isBigO hF_cont hF_asymp hε).norm_left.congr_left
      fun T ↦ (Complex.norm_real _).symm)
  have hpert_O := twistedSecondMoment_pert_isBigO hF_cont hF_nonneg hw_cont hw_asymp hF_asymp hε
  refine (hmain_complex_O.add (hpert_O.const_mul_left (1 / (2 * (Real.pi : ℂ))))).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hlogF_int : IntervalIntegrable
      (fun t : ℝ ↦ ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * (F t : ℂ)) volume 1 T :=
    ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_log_div_two_pi.mono
      (by rw [uIcc_of_le hT]; exact fun t ht ↦ ht.1))).mul
      (Complex.continuous_ofReal.comp hF_cont).continuousOn).intervalIntegrable
  have hrF_int : IntervalIntegrable (fun t : ℝ ↦ r t * (F t : ℂ)) volume 1 T :=
    ((hw_cont.continuousOn.sub (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_log_div_two_pi.mono (by rw [uIcc_of_le hT]; exact fun t ht ↦ ht.1)))).mul
      (Complex.continuous_ofReal.comp hF_cont).continuousOn).intervalIntegrable
  have hw_split : ∫ t in (1 : ℝ)..T, w t * (F t : ℂ) =
      ((∫ t in (1 : ℝ)..T, Real.log (t / (2 * Real.pi)) * F t : ℝ) : ℂ) +
        ∫ t in (1 : ℝ)..T, r t * (F t : ℂ) := by
    rw [show ((∫ t in (1 : ℝ)..T, Real.log (t / (2 * Real.pi)) * F t : ℝ) : ℂ) =
        ∫ t in (1 : ℝ)..T, ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * (F t : ℂ) by
      rw [← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun t _ ↦ by push_cast; rfl,
      ← intervalIntegral.integral_add hlogF_int hrF_int]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [r, sub_mul]
  rw [hw_split]; push_cast; ring

end Papers.arxiv_2411_05573
