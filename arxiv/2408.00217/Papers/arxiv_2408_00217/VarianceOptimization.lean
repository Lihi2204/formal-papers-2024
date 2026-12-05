module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Zhiying Wang, "Load
   Balancing in Federated Learning", arXiv:2408.00217 (v1), https://arxiv.org/abs/2408.00217v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00217.ProblemSetting
public import Papers.arxiv_2408_00217.ReturnTimeLaw

/-!
# Optimal Age-Based Markov Chain Policies and Minimum Return-Time Variance

This module formalizes the variance optimization results of Section III
of Javani and Wang, *Load Balancing in Federated Learning* (`arXiv:2408.00217v1`):

1. **Feasible age-based selection policies (`IsFeasibleAgePolicy`)**: transition probabilities
   `p : Fin (m + 1) → ℝ` with `0 ≤ p_j ≤ 1`, `0 < p_m`, and steady-state selection probability
   `π_0 = k / n` (equivalently `E[X] = n / k`).
2. **Closed-form variance for `m = 1` (`returnTimeVariance_one`, `variance_returnTime_one`)**:
   proves `Var[X] = (1 + p_0 - p_1)(1 - p_0) / p_1^2` and characterizes the optimal transition
   probabilities `[p_0^*, p_1^*]` and minimum variance in both regimes `k ≤ n / 2` and `k ≥ n / 2`
   (`optimalPolicyM1`, `optimal_m1_case_le_half`, `optimal_m1_case_ge_half`,
   `optimal_m1_lt_randomSelection`).
3. **General `m ≥ 1` variance reduction & global optimality (`optimalPolicyGeneral`,
   `optimal_general_case_le`, `optimal_general_case_ge`)**:
   - When `m ≤ ⌊n / k⌋ - 1`, `[p_0^*, ..., p_{m-1}^*, p_m^*] = [0, ..., 0, 1 / (n / k - m)]`
     achieves the global minimum variance `(n / k - m)(n / k - (m + 1))`.
   - When `m ≥ ⌊n / k⌋` with `i = ⌊n / k⌋` and `c = n / k - i`,
     `[p_0^*, ..., p_{i-2}^*, p_{i-1}^*, p_i^*, ..., p_m^*] = [0, ..., 0, i + 1 - n / k, 1, ..., 1]`
     achieves the global minimum variance `c(1 - c) = b(k - b) / k^2` (`b = n mod k`).
4. **Oldest-age threshold structure and monotonicity in `m` (Remarks 1 and 2)**:
   `optimalPolicyGeneral_deterministic_reset`, `optimalVariance_antitone_in_m`,
   `optimalVariance_saturates`, and `optimalVariance_lt_randomSelection`.

## Main declarations

* `Papers.arxiv_2408_00217.IsFeasibleAgePolicy`,
  `Papers.arxiv_2408_00217.steadyStateDist_zero_eq_iff_expectedReturnFrom_zero`.
* `Papers.arxiv_2408_00217.optimalPolicyM1`,
  `Papers.arxiv_2408_00217.returnTimeVariance_one`,
  `Papers.arxiv_2408_00217.optimal_m1_case_le_half`,
  `Papers.arxiv_2408_00217.optimal_m1_case_ge_half`,
  `Papers.arxiv_2408_00217.optimal_m1_lt_randomSelection`.
* `Papers.arxiv_2408_00217.optimalPolicyGeneral`,
  `Papers.arxiv_2408_00217.optimal_general_case_le`,
  `Papers.arxiv_2408_00217.optimal_general_case_ge`.
* `Papers.arxiv_2408_00217.optimalVariance_antitone_in_m`,
  `Papers.arxiv_2408_00217.optimalVariance_saturates`,
  `Papers.arxiv_2408_00217.optimalVariance_lt_randomSelection`.

## Source correspondence

* `globecom2024.tex` (`arXiv:2408.00217v1`), Section III:
  * Theorem 1: `returnTimeVariance_one`, `variance_returnTime_one`,
    `optimalPolicyM1`, `optimal_m1_case_le_half`, `optimal_m1_case_ge_half`,
    `optimal_m1_lt_randomSelection`.
  * Theorem 2: `returnTimeVariance_eq_survivalProd`,
    `optimalPolicyGeneral`, `optimal_general_case_le`, `optimal_general_case_ge`.
  * Remark 1 (`globecom2024.tex:639-645`): `optimalPolicyGeneral_deterministic_reset`.
  * Remark 2 (`globecom2024.tex:646-652`): `optimalVariance_antitone_in_m`,
    `optimalVariance_saturates`, `optimalVariance_lt_randomSelection`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2408_00217

/-! ### 1. Feasibility Condition (`π_0 = k / n` ↔ `E_0 = n / k`) -/

section Feasibility

/-- A state-dependent selection policy `p : Fin (m + 1) → ℝ` is feasible for `(n, k, m)` if
`0 ≤ p j ≤ 1` for all `j`, `0 < p (Fin.last m)`, and the steady-state selection probability
equals `k / n`. -/
def IsFeasibleAgePolicy (n k m : ℕ) (p : Fin (m + 1) → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ (∀ j, p j ≤ 1) ∧ 0 < p (Fin.last m) ∧
    steadyStateDist m p 0 = (k : ℝ) / (n : ℝ)

@[simp]
theorem isFeasibleAgePolicy_iff (n k m : ℕ) (p : Fin (m + 1) → ℝ) :
    IsFeasibleAgePolicy n k m p ↔
      (∀ j, 0 ≤ p j) ∧ (∀ j, p j ≤ 1) ∧ 0 < p (Fin.last m) ∧
        steadyStateDist m p 0 = (k : ℝ) / (n : ℝ) :=
  Iff.rfl

/-- For `1 ≤ m`, `0 < k ≤ n`, `p j ≤ 1`, and `0 < p (Fin.last m)`, the steady-state constraint
`π_0 = k / n` holds if and only if the expected return time satisfies `E_0 = n / k`. -/
theorem steadyStateDist_zero_eq_iff_expectedReturnFrom_zero {n k m : ℕ} (hm : 1 ≤ m)
    (hk : 0 < k) (hkn : k ≤ n) {p : Fin (m + 1) → ℝ}
    (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p (Fin.last m)) :
    steadyStateDist m p 0 = (k : ℝ) / (n : ℝ) ↔
      expectedReturnFrom m p 0 = (n : ℝ) / (k : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le hk hkn).ne'
  have hZ : 0 < returnMeanDenominator m p := returnMeanDenominator_pos hp1 hpm
  rw [steadyStateDist_zero hm, expectedReturnFrom_zero hm]
  constructor
  · intro h
    have hmul : (n : ℝ) = (k : ℝ) * returnMeanDenominator m p := by
      have h1 := congrArg (fun x ↦ x * (returnMeanDenominator m p * (n : ℝ))) h
      field_simp [hZ.ne', hn0] at h1
      linarith
    rw [hmul]
    field_simp [hk0]
  · intro h
    have hmul : returnMeanDenominator m p * (k : ℝ) = (n : ℝ) := by
      have h1 := congrArg (fun x ↦ x * (k : ℝ)) h
      field_simp [hk0] at h1
      exact h1
    rw [← hmul]
    field_simp [hk0, hZ.ne']

end Feasibility

/-! ### 2. Exact Variance and Optimal Policy for `m = 1` (Theorem 1) -/

section OptimalM1

/-- For `m = 1` and `p 1 ≠ 0`, `returnTimeVariance 1 p = (1 + p 0 - p 1)(1 - p 0) / p 1 ^ 2`
(Theorem 1). -/
theorem returnTimeVariance_one (p : Fin 2 → ℝ) (hp1 : p 1 ≠ 0) :
    returnTimeVariance 1 p = ((1 + p 0 - p 1) * (1 - p 0)) / p 1 ^ 2 := by
  have hE0 : expectedReturnFrom 1 p 0 = 1 + (1 - p 0) / p 1 := by
    rw [expectedReturnFrom_zero le_rfl, returnMeanDenominator_def]
    simp [survivalProd_succ, probAt_of_lt]
  have hE2 : secondMomentFrom 1 p 0 = 1 + (1 - p 0) * (2 * (1 / p 1) + (2 - p 1) / p 1 ^ 2) := by
    have hrec := secondMomentFrom_recurrence 1 p 0
    have hcs : (0 : Fin 1).castSucc = (0 : Fin 2) := by ext; rfl
    have hsc : (0 : Fin 1).succ = (1 : Fin 2) := by ext; rfl
    have hlast : (Fin.last 1 : Fin 2) = 1 := by ext; rfl
    rw [hcs, hsc] at hrec
    rw [hrec, ← hlast, expectedReturnFrom_last, secondMomentFrom_last]
  rw [returnTimeVariance_def, hE2, hE0]
  field_simp [hp1]
  ring

/-- Path-space variance for `m = 1`: `Var[T_0^+] = (1 + p 0 - p 1)(1 - p 0) / p 1 ^ 2`. -/
theorem variance_returnTime_one {p : Fin 2 → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p 1) :
    variance (ageReturnTimeReal 1)
        (markovChainLaw (Measure.dirac 0) (ageTransitionKernel hp0 hp1)) =
      ((1 + p 0 - p 1) * (1 - p 0)) / p 1 ^ 2 := by
  have hlast : (Fin.last 1 : Fin 2) = 1 := by ext; rfl
  rw [variance_returnTime_eq_returnTimeVariance le_rfl hp0 hp1 (hlast ▸ hpm),
    returnTimeVariance_one p hpm.ne']

/-- Constraint simplification for `m = 1`: `E_0 = n / k ↔ 1 + (1 - p 0) / p 1 = n / k`. -/
theorem expectedReturnFrom_one_eq_iff (p : Fin 2 → ℝ) (r : ℝ) :
    expectedReturnFrom 1 p 0 = r ↔ 1 + (1 - p 0) / p 1 = r := by
  rw [expectedReturnFrom_zero le_rfl, returnMeanDenominator_def]
  simp [survivalProd_succ, probAt_of_lt]

/-- Constrained variance formula for `m = 1` in terms of `p 1` (Eqs. (19)–(21)):
when `1 + (1 - p 0) / p 1 = r` and `p 1 ≠ 0`,
`Var[X] = r - r^2 + 2(r - 1) / p 1`. -/
theorem returnTimeVariance_one_of_constraint {p : Fin 2 → ℝ} (hp1 : p 1 ≠ 0) {r : ℝ}
    (hcon : 1 + (1 - p 0) / p 1 = r) :
    returnTimeVariance 1 p = r - r ^ 2 + 2 * ((r - 1) / p 1) := by
  have hp0_sub : 1 - p 0 = (r - 1) * p 1 := by
    have h1 := congrArg (fun x ↦ (x - 1) * p 1) hcon
    field_simp [hp1] at h1
    linarith
  rw [returnTimeVariance_one p hp1]
  have h1p0 : 1 + p 0 - p 1 = 2 - (1 - p 0) - p 1 := by ring
  rw [h1p0, hp0_sub]
  field_simp [hp1]
  ring

/-- Optimal transition probabilities `[p_0^*, p_1^*]` for `m = 1` (Theorem 1):
- `[0, k / (n - k)]` when `2 * k ≤ n`;
- `[(2k - n) / k, 1]` when `n < 2 * k`. -/
noncomputable def optimalPolicyM1 (n k : ℕ) (j : Fin 2) : ℝ :=
  if 2 * k ≤ n then
    if j = 0 then 0 else (k : ℝ) / ((n : ℝ) - (k : ℝ))
  else
    if j = 0 then (2 * (k : ℝ) - (n : ℝ)) / (k : ℝ) else 1

theorem optimalPolicyM1_zero_of_two_mul_le {n k : ℕ} (h : 2 * k ≤ n) :
    optimalPolicyM1 n k 0 = 0 := by
  simp [optimalPolicyM1, h]

theorem optimalPolicyM1_one_of_two_mul_le {n k : ℕ} (h : 2 * k ≤ n) :
    optimalPolicyM1 n k 1 = (k : ℝ) / ((n : ℝ) - (k : ℝ)) := by
  simp [optimalPolicyM1, h]

theorem optimalPolicyM1_zero_of_le_two_mul {n k : ℕ} (h : n ≤ 2 * k) :
    optimalPolicyM1 n k 0 = (2 * (k : ℝ) - (n : ℝ)) / (k : ℝ) := by
  simp only [optimalPolicyM1, ↓reduceIte]
  split_ifs with hle
  · have heq : n = 2 * k := by omega
    subst heq
    push_cast
    ring
  · rfl

theorem optimalPolicyM1_one_of_le_two_mul {n k : ℕ} (hk : 0 < k) (h : n ≤ 2 * k) :
    optimalPolicyM1 n k 1 = 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [optimalPolicyM1, h10, ↓reduceIte]
  split_ifs with hle
  · have heq : n = 2 * k := by omega
    subst heq
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    push_cast
    field_simp [hk0]
    norm_num
  · rfl

/-- Feasibility of `optimalPolicyM1 n k` for all `0 < k ≤ n`. -/
theorem isFeasibleAgePolicy_optimalPolicyM1 {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    IsFeasibleAgePolicy n k 1 (optimalPolicyM1 n k) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkn)
  have hlast : (Fin.last 1 : Fin 2) = 1 := by ext; rfl
  by_cases hhalf : 2 * k ≤ n
  · have hnk : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
      have : (2 * k : ℕ) ≤ n := hhalf
      have : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hp0 : ∀ j : Fin 2, 0 ≤ optimalPolicyM1 n k j := by
      intro j
      fin_cases j
      · simp [optimalPolicyM1_zero_of_two_mul_le hhalf]
      · simp only [Fin.mk_one, optimalPolicyM1_one_of_two_mul_le hhalf]
        exact div_nonneg hk0.le hnk.le
    have hp1 : ∀ j : Fin 2, optimalPolicyM1 n k j ≤ 1 := by
      intro j
      fin_cases j
      · simp [optimalPolicyM1_zero_of_two_mul_le hhalf]
      · simp only [Fin.mk_one, optimalPolicyM1_one_of_two_mul_le hhalf]
        rw [div_le_one hnk]
        have : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhalf
        linarith
    have hpm : 0 < optimalPolicyM1 n k (Fin.last 1) := by
      rw [hlast, optimalPolicyM1_one_of_two_mul_le hhalf]
      exact div_pos hk0 hnk
    refine ⟨hp0, hp1, hpm, ?_⟩
    rw [steadyStateDist_zero_eq_iff_expectedReturnFrom_zero le_rfl hk hkn hp1 hpm,
      expectedReturnFrom_one_eq_iff, optimalPolicyM1_zero_of_two_mul_le hhalf,
      optimalPolicyM1_one_of_two_mul_le hhalf]
    field_simp [hk0.ne', hnk.ne']
    ring
  · have hge : n ≤ 2 * k := by omega
    have hgeR : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hge
    have hknR : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    have hp0 : ∀ j : Fin 2, 0 ≤ optimalPolicyM1 n k j := by
      intro j
      fin_cases j
      · simp only [Fin.zero_eta, optimalPolicyM1_zero_of_le_two_mul hge]
        exact div_nonneg (by linarith) hk0.le
      · simp [optimalPolicyM1_one_of_le_two_mul hk hge]
    have hp1 : ∀ j : Fin 2, optimalPolicyM1 n k j ≤ 1 := by
      intro j
      fin_cases j
      · simp only [Fin.zero_eta, optimalPolicyM1_zero_of_le_two_mul hge]
        rw [div_le_one hk0]
        linarith
      · simp [optimalPolicyM1_one_of_le_two_mul hk hge]
    have hpm : 0 < optimalPolicyM1 n k (Fin.last 1) := by
      rw [hlast, optimalPolicyM1_one_of_le_two_mul hk hge]
      exact zero_lt_one
    refine ⟨hp0, hp1, hpm, ?_⟩
    rw [steadyStateDist_zero_eq_iff_expectedReturnFrom_zero le_rfl hk hkn hp1 hpm,
      expectedReturnFrom_one_eq_iff, optimalPolicyM1_zero_of_le_two_mul hge,
      optimalPolicyM1_one_of_le_two_mul hk hge]
    field_simp [hk0.ne']
    ring

/-- **Theorem 1 (Case `k ≤ n / 2`)**: for `m = 1` and `2 * k ≤ n` (`0 < k`), the optimal
policy `[0, k / (n - k)]` achieves return-time variance `(n - k)(n - 2k) / k^2`, which is minimal
among all feasible policies `p : Fin 2 → ℝ` with steady-state selection probability `k / n`. -/
theorem optimal_m1_case_le_half {n k : ℕ} (hk : 0 < k) (hhalf : 2 * k ≤ n) :
    optimalPolicyM1 n k 0 = 0 ∧
      optimalPolicyM1 n k 1 = (k : ℝ) / ((n : ℝ) - (k : ℝ)) ∧
      returnTimeVariance 1 (optimalPolicyM1 n k) =
        ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 2 * (k : ℝ)) / (k : ℝ) ^ 2 ∧
      ∀ p : Fin 2 → ℝ, IsFeasibleAgePolicy n k 1 p →
        returnTimeVariance 1 (optimalPolicyM1 n k) ≤ returnTimeVariance 1 p := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkn : k ≤ n := by omega
  have hnk : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhalf
    linarith
  have hopt_var :
      returnTimeVariance 1 (optimalPolicyM1 n k) =
        ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 2 * (k : ℝ)) / (k : ℝ) ^ 2 := by
    have hp1_ne : optimalPolicyM1 n k 1 ≠ 0 := by
      rw [optimalPolicyM1_one_of_two_mul_le hhalf]
      exact div_ne_zero hk0.ne' hnk.ne'
    rw [returnTimeVariance_one _ hp1_ne, optimalPolicyM1_zero_of_two_mul_le hhalf,
      optimalPolicyM1_one_of_two_mul_le hhalf]
    field_simp [hk0.ne', hnk.ne']
    ring
  refine ⟨optimalPolicyM1_zero_of_two_mul_le hhalf, optimalPolicyM1_one_of_two_mul_le hhalf,
    hopt_var, fun p hfeas ↦ ?_⟩
  rcases hfeas with ⟨hp0, hp1, hpm, hpi0⟩
  have hlast : (Fin.last 1 : Fin 2) = 1 := by ext; rfl
  have hp1_pos : 0 < p 1 := hlast ▸ hpm
  have hcon : 1 + (1 - p 0) / p 1 = (n : ℝ) / (k : ℝ) :=
    (expectedReturnFrom_one_eq_iff p _).mp
      ((steadyStateDist_zero_eq_iff_expectedReturnFrom_zero le_rfl hk hkn hp1 hpm).mp hpi0)
  rw [returnTimeVariance_one_of_constraint hp1_pos.ne' hcon, hopt_var]
  have hp1_le : p 1 ≤ (k : ℝ) / ((n : ℝ) - (k : ℝ)) := by
    have hmul : 1 - p 0 = ((n : ℝ) / (k : ℝ) - 1) * p 1 := by
      have h1 : (1 - p 0) * (k : ℝ) = p 1 * ((n : ℝ) - (k : ℝ)) := by
        have h0 := congrArg (fun x ↦ (x - 1) * p 1 * (k : ℝ)) hcon
        field_simp [hp1_pos.ne', hk0.ne'] at h0
        linarith
      field_simp [hk0.ne']
      linarith
    have hle1 : ((n : ℝ) / (k : ℝ) - 1) * p 1 ≤ 1 := by linarith [hp0 0]
    have hpos_coeff : 0 < (n : ℝ) / (k : ℝ) - 1 := by
      rw [sub_pos, one_lt_div hk0]
      exact Nat.cast_lt.mpr (by omega)
    have hdiv : p 1 ≤ 1 / ((n : ℝ) / (k : ℝ) - 1) := (le_div_iff₀' hpos_coeff).mpr hle1
    have heq_rhs : 1 / ((n : ℝ) / (k : ℝ) - 1) = (k : ℝ) / ((n : ℝ) - (k : ℝ)) := by
      field_simp [hk0.ne', hnk.ne']
    rwa [heq_rhs] at hdiv
  have hmono :
      ((n : ℝ) / (k : ℝ) - 1) / ((k : ℝ) / ((n : ℝ) - (k : ℝ))) ≤
        ((n : ℝ) / (k : ℝ) - 1) / p 1 := by
    have hnum_nonneg : 0 ≤ (n : ℝ) / (k : ℝ) - 1 := by
      rw [sub_nonneg, one_le_div hk0]
      exact Nat.cast_le.mpr hkn
    exact div_le_div_of_nonneg_left hnum_nonneg hp1_pos hp1_le
  have hid :
      ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 2 * (k : ℝ)) / (k : ℝ) ^ 2 =
        (n : ℝ) / (k : ℝ) - ((n : ℝ) / (k : ℝ)) ^ 2 +
          2 * (((n : ℝ) / (k : ℝ) - 1) / ((k : ℝ) / ((n : ℝ) - (k : ℝ)))) := by
    field_simp [hk0.ne', hnk.ne']
    ring
  linarith

/-- **Theorem 1 (Case `k ≥ n / 2`)**: for `m = 1` and `n ≤ 2 * k` (`0 < k ≤ n`), the optimal
policy `[(2k - n) / k, 1]` achieves return-time variance `(n - k)(2k - n) / k^2`, which is minimal
among all feasible policies `p : Fin 2 → ℝ` with steady-state selection probability `k / n`. -/
theorem optimal_m1_case_ge_half {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hge : n ≤ 2 * k) :
    optimalPolicyM1 n k 0 = (2 * (k : ℝ) - (n : ℝ)) / (k : ℝ) ∧
      optimalPolicyM1 n k 1 = 1 ∧
      returnTimeVariance 1 (optimalPolicyM1 n k) =
        ((n : ℝ) - (k : ℝ)) * (2 * (k : ℝ) - (n : ℝ)) / (k : ℝ) ^ 2 ∧
      ∀ p : Fin 2 → ℝ, IsFeasibleAgePolicy n k 1 p →
        returnTimeVariance 1 (optimalPolicyM1 n k) ≤ returnTimeVariance 1 p := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hopt_var :
      returnTimeVariance 1 (optimalPolicyM1 n k) =
        ((n : ℝ) - (k : ℝ)) * (2 * (k : ℝ) - (n : ℝ)) / (k : ℝ) ^ 2 := by
    rw [returnTimeVariance_one _
        (by rw [optimalPolicyM1_one_of_le_two_mul hk hge]; exact one_ne_zero),
      optimalPolicyM1_zero_of_le_two_mul hge, optimalPolicyM1_one_of_le_two_mul hk hge]
    field_simp [hk0.ne']
    ring
  refine ⟨optimalPolicyM1_zero_of_le_two_mul hge, optimalPolicyM1_one_of_le_two_mul hk hge,
    hopt_var, fun p hfeas ↦ ?_⟩
  rcases hfeas with ⟨_, hp1, hpm, hpi0⟩
  have hlast : (Fin.last 1 : Fin 2) = 1 := by ext; rfl
  have hp1_pos : 0 < p 1 := hlast ▸ hpm
  have hcon : 1 + (1 - p 0) / p 1 = (n : ℝ) / (k : ℝ) :=
    (expectedReturnFrom_one_eq_iff p _).mp
      ((steadyStateDist_zero_eq_iff_expectedReturnFrom_zero le_rfl hk hkn hp1 hpm).mp hpi0)
  rw [returnTimeVariance_one_of_constraint hp1_pos.ne' hcon, hopt_var]
  have hnum_nonneg : 0 ≤ (n : ℝ) / (k : ℝ) - 1 := by
    rw [sub_nonneg, one_le_div hk0]
    exact Nat.cast_le.mpr hkn
  have hmono : ((n : ℝ) / (k : ℝ) - 1) / 1 ≤ ((n : ℝ) / (k : ℝ) - 1) / p 1 :=
    div_le_div_of_nonneg_left hnum_nonneg hp1_pos (hp1 1)
  have hid :
      ((n : ℝ) - (k : ℝ)) * (2 * (k : ℝ) - (n : ℝ)) / (k : ℝ) ^ 2 =
        (n : ℝ) / (k : ℝ) - ((n : ℝ) / (k : ℝ)) ^ 2 +
          2 * (((n : ℝ) / (k : ℝ) - 1) / 1) := by
    field_simp [hk0.ne']
    ring
  linarith

/-- For `m = 1` and `0 < k < n`, the optimal Markov chain achieves strictly smaller load-metric
variance than random selection (`globecom2024.tex:452`). -/
theorem optimal_m1_lt_randomSelection {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    returnTimeVariance 1 (optimalPolicyM1 n k) <
      variance (Nat.cast : ℕ → ℝ) (randomSelectionShiftedLaw n k hk hkn.le) := by
  rw [randomSelection_variance n k hk hkn.le]
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnk : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  by_cases hhalf : 2 * k ≤ n
  · obtain ⟨_, _, hvar, _⟩ := optimal_m1_case_le_half hk hhalf
    rw [hvar]
    apply div_lt_div_of_pos_right _ (sq_pos_of_pos hk0)
    nlinarith
  · have hge : n ≤ 2 * k := by omega
    obtain ⟨_, _, hvar, _⟩ := optimal_m1_case_ge_half hk hkn.le hge
    rw [hvar]
    apply div_lt_div_of_pos_right _ (sq_pos_of_pos hk0)
    have hknR : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    nlinarith

end OptimalM1

/-! ### 3. General `m ≥ 1` Variance Identity and Optimal Policies (Theorem 2) -/

section OptimalGeneral

/-- Exact variance expansion in terms of `y_i = survivalProd m p (i + 1) = ∏_{j=0}^i (1 - p_j)`
and `p_m`, when `expectedReturnFrom m p 0 = r` and `p (Fin.last m) ≠ 0`:
`Var[X] = (r - 2(m - 1))(1 - r) + (2 / p_m)(r - 1) - 2 ∑_{i=0}^{m-2} (1/p_m + m - 2 - i) y_i`. -/
theorem returnTimeVariance_eq_survivalProd {m : ℕ} (hm : 1 ≤ m) {p : Fin (m + 1) → ℝ}
    (hpm : p (Fin.last m) ≠ 0) {r : ℝ} (hE0 : expectedReturnFrom m p 0 = r) :
    returnTimeVariance m p =
      (r - 2 * ((m : ℝ) - 1)) * (1 - r) +
        (2 / p (Fin.last m)) * (r - 1) -
        2 * ∑ i ∈ Finset.range (m - 1),
          (1 / p (Fin.last m) + ((m : ℝ) - 2 - (i : ℝ))) * survivalProd m p (i + 1) := by
  have hdenom :
      1 + (∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) +
        survivalProd m p m / p (Fin.last m) = r := by
    rwa [expectedReturnFrom_zero hm, returnMeanDenominator_def] at hE0
  have htail :
      survivalProd m p m / p (Fin.last m) =
        r - 1 - ∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1) := by
    linarith
  have hE2 :
      secondMomentFrom m p 0 =
        1 + (∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) +
          ((∑ i ∈ Finset.range (m - 1), 2 * ((i + 1 : ℕ) : ℝ) * survivalProd m p (i + 1)) +
            2 * (m : ℝ) * (survivalProd m p m / p (Fin.last m))) +
          ((2 - p (Fin.last m)) / p (Fin.last m) ^ 2) * survivalProd m p m := by
    rw [secondMomentFrom_zero hm, two_mul_sum_expectedReturnFrom_succ hm, secondMomentFrom_last]
  have hlast_term :
      2 * (m : ℝ) * (survivalProd m p m / p (Fin.last m)) +
        ((2 - p (Fin.last m)) / p (Fin.last m) ^ 2) * survivalProd m p m =
      (2 * (m : ℝ) - 1) * (survivalProd m p m / p (Fin.last m)) +
        (2 / p (Fin.last m)) * (survivalProd m p m / p (Fin.last m)) := by
    field_simp [hpm]
    ring
  have hsum_combine :
      (∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) +
        (∑ i ∈ Finset.range (m - 1), 2 * ((i + 1 : ℕ) : ℝ) * survivalProd m p (i + 1)) +
        (2 * (m : ℝ) - 1) * (r - 1 - ∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) =
      (2 * (m : ℝ) - 1) * (r - 1) -
        2 * ∑ i ∈ Finset.range (m - 1), ((m : ℝ) - 2 - (i : ℝ)) * survivalProd m p (i + 1) := by
    have hpt :
        (∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) +
          (∑ i ∈ Finset.range (m - 1), 2 * ((i + 1 : ℕ) : ℝ) * survivalProd m p (i + 1)) -
          (2 * (m : ℝ) - 1) * ∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1) =
        -2 * ∑ i ∈ Finset.range (m - 1), ((m : ℝ) - 2 - (i : ℝ)) * survivalProd m p (i + 1) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    linarith
  have hsum_pm :
      (2 / p (Fin.last m)) * (r - 1 - ∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) -
        2 * ∑ i ∈ Finset.range (m - 1), ((m : ℝ) - 2 - (i : ℝ)) * survivalProd m p (i + 1) =
      (2 / p (Fin.last m)) * (r - 1) -
        2 * ∑ i ∈ Finset.range (m - 1),
          (1 / p (Fin.last m) + ((m : ℝ) - 2 - (i : ℝ))) * survivalProd m p (i + 1) := by
    have h1 :
        ∑ i ∈ Finset.range (m - 1),
          (1 / p (Fin.last m) + ((m : ℝ) - 2 - (i : ℝ))) * survivalProd m p (i + 1) =
        (1 / p (Fin.last m)) * (∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) +
          ∑ i ∈ Finset.range (m - 1), ((m : ℝ) - 2 - (i : ℝ)) * survivalProd m p (i + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1]
    ring
  have hid_quad :
      1 + (2 * (m : ℝ) - 1) * (r - 1) - r ^ 2 = (r - 2 * ((m : ℝ) - 1)) * (1 - r) := by
    ring
  calc
    returnTimeVariance m p = secondMomentFrom m p 0 - r ^ 2 := by
        rw [returnTimeVariance_def, hE0]
    _ = 1 + (∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) +
          (∑ i ∈ Finset.range (m - 1), 2 * ((i + 1 : ℕ) : ℝ) * survivalProd m p (i + 1)) +
          (2 * (m : ℝ) * (survivalProd m p m / p (Fin.last m)) +
            ((2 - p (Fin.last m)) / p (Fin.last m) ^ 2) * survivalProd m p m) - r ^ 2 := by
        rw [hE2]
        ring
    _ = (1 + (2 * (m : ℝ) - 1) * (r - 1) - r ^ 2) +
          ((∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) +
            (∑ i ∈ Finset.range (m - 1), 2 * ((i + 1 : ℕ) : ℝ) * survivalProd m p (i + 1)) +
            (2 * (m : ℝ) - 1) * (r - 1 - ∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) -
            (2 * (m : ℝ) - 1) * (r - 1)) +
          ((2 / p (Fin.last m)) *
            (r - 1 - ∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1))) := by
        rw [hlast_term, htail]
        ring
    _ = (r - 2 * ((m : ℝ) - 1)) * (1 - r) +
          ((2 / p (Fin.last m)) * (r - 1 - ∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) -
            2 * ∑ i ∈ Finset.range (m - 1),
              ((m : ℝ) - 2 - (i : ℝ)) * survivalProd m p (i + 1)) := by
        rw [hid_quad, hsum_combine]
        ring
    _ = (r - 2 * ((m : ℝ) - 1)) * (1 - r) +
          (2 / p (Fin.last m)) * (r - 1) -
          2 * ∑ i ∈ Finset.range (m - 1),
            (1 / p (Fin.last m) + ((m : ℝ) - 2 - (i : ℝ))) * survivalProd m p (i + 1) := by
        rw [hsum_pm]
        ring

/-- Optimal transition probabilities `[p_0^*, ..., p_m^*]` for general `m ≥ 1` (Theorem 2):
- When `m ≤ ⌊n / k⌋ - 1`: `[0, ..., 0, 1 / (n / k - m)]`;
- When `m ≥ ⌊n / k⌋` (`i = ⌊n / k⌋`): `[0, ..., 0, i + 1 - n / k, 1, ..., 1]`. -/
noncomputable def optimalPolicyGeneral (n k m : ℕ) (j : Fin (m + 1)) : ℝ :=
  let r : ℝ := (n : ℝ) / (k : ℝ)
  let idx : ℕ := ⌊r⌋₊
  if m ≤ idx - 1 then
    if j.val < m then 0 else 1 / (r - (m : ℝ))
  else
    if j.val < idx - 1 then 0
    else if j.val = idx - 1 then (idx : ℝ) + 1 - r
    else 1

theorem optimalPolicyGeneral_of_lt_of_le {n k m : ℕ}
    (hm_le : m ≤ ⌊(n : ℝ) / (k : ℝ)⌋₊ - 1) {j : Fin (m + 1)} (hj : j.val < m) :
    optimalPolicyGeneral n k m j = 0 := by
  simp [optimalPolicyGeneral, hm_le, hj]

theorem optimalPolicyGeneral_last_of_le {n k m : ℕ}
    (hm_le : m ≤ ⌊(n : ℝ) / (k : ℝ)⌋₊ - 1) :
    optimalPolicyGeneral n k m (Fin.last m) = 1 / ((n : ℝ) / (k : ℝ) - (m : ℝ)) := by
  simp [optimalPolicyGeneral, hm_le]

theorem optimalPolicyGeneral_of_lt_of_ge {n k m : ℕ}
    (hm_ge : ⌊(n : ℝ) / (k : ℝ)⌋₊ ≤ m) (hidx : 1 ≤ ⌊(n : ℝ) / (k : ℝ)⌋₊)
    {j : Fin (m + 1)} (hj : j.val < ⌊(n : ℝ) / (k : ℝ)⌋₊ - 1) :
    optimalPolicyGeneral n k m j = 0 := by
  have hnot : ¬ m ≤ ⌊(n : ℝ) / (k : ℝ)⌋₊ - 1 := by omega
  simp [optimalPolicyGeneral, hnot, hj]

theorem optimalPolicyGeneral_thresh_of_ge {n k m : ℕ}
    (hm_ge : ⌊(n : ℝ) / (k : ℝ)⌋₊ ≤ m) (hidx : 1 ≤ ⌊(n : ℝ) / (k : ℝ)⌋₊) :
    optimalPolicyGeneral n k m ⟨⌊(n : ℝ) / (k : ℝ)⌋₊ - 1, by omega⟩ =
      (⌊(n : ℝ) / (k : ℝ)⌋₊ : ℝ) + 1 - (n : ℝ) / (k : ℝ) := by
  have hnot : ¬ m ≤ ⌊(n : ℝ) / (k : ℝ)⌋₊ - 1 := by omega
  simp [optimalPolicyGeneral, hnot]

theorem optimalPolicyGeneral_of_ge_of_ge {n k m : ℕ}
    (hm_ge : ⌊(n : ℝ) / (k : ℝ)⌋₊ ≤ m) (hidx : 1 ≤ ⌊(n : ℝ) / (k : ℝ)⌋₊)
    {j : Fin (m + 1)} (hj : ⌊(n : ℝ) / (k : ℝ)⌋₊ ≤ j.val) :
    optimalPolicyGeneral n k m j = 1 := by
  have hnot : ¬ m ≤ ⌊(n : ℝ) / (k : ℝ)⌋₊ - 1 := by omega
  have h1 : ¬ j.val < ⌊(n : ℝ) / (k : ℝ)⌋₊ - 1 := by omega
  have h2 : j.val ≠ ⌊(n : ℝ) / (k : ℝ)⌋₊ - 1 := by omega
  simp [optimalPolicyGeneral, hnot, h1, h2]

/-- Survival products for `optimalPolicyGeneral` in the regime `m ≤ ⌊n / k⌋ - 1`. -/
private lemma survivalProd_optimalPolicyGeneral_of_le {n k m : ℕ}
    (hm_le : m ≤ ⌊(n : ℝ) / (k : ℝ)⌋₊ - 1) {t : ℕ} (ht : t ≤ m) :
    survivalProd m (optimalPolicyGeneral n k m) t = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [survivalProd_succ, ih (by omega), probAt_of_lt _ (by omega),
      optimalPolicyGeneral_of_lt_of_le hm_le (by simp; omega)]
    ring

/-- Survival products for `optimalPolicyGeneral` in the regime `m ≥ ⌊n / k⌋`. -/
private lemma survivalProd_optimalPolicyGeneral_of_ge {n k m : ℕ}
    (hm_ge : ⌊(n : ℝ) / (k : ℝ)⌋₊ ≤ m) (hidx : 1 ≤ ⌊(n : ℝ) / (k : ℝ)⌋₊)
    {t : ℕ} (ht : t ≤ m) :
    survivalProd m (optimalPolicyGeneral n k m) t =
      if t ≤ ⌊(n : ℝ) / (k : ℝ)⌋₊ - 1 then 1
      else if t = ⌊(n : ℝ) / (k : ℝ)⌋₊ then (n : ℝ) / (k : ℝ) - (⌊(n : ℝ) / (k : ℝ)⌋₊ : ℝ)
      else 0 := by
  set idx := ⌊(n : ℝ) / (k : ℝ)⌋₊
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [survivalProd_succ, ih (by omega), probAt_of_lt _ (by omega)]
    by_cases ht1 : t + 1 ≤ idx - 1
    · have ht0 : t ≤ idx - 1 := by omega
      rw [optimalPolicyGeneral_of_lt_of_ge hm_ge hidx (by simp; omega)]
      simp only [ht0, ht1, ↓reduceIte]
      ring
    · by_cases ht2 : t + 1 = idx
      · have ht0 : t ≤ idx - 1 := by omega
        have heq_fin : (⟨t, by omega⟩ : Fin (m + 1)) = ⟨idx - 1, by omega⟩ := by ext; simp; omega
        rw [heq_fin, optimalPolicyGeneral_thresh_of_ge hm_ge hidx]
        simp only [ht0, ht2, ↓reduceIte, idx]
        split_ifs
        · omega
        · ring
      · rw [optimalPolicyGeneral_of_ge_of_ge hm_ge hidx (by simp; omega)]
        split_ifs <;> first | omega | ring

private lemma two_mul_sum_range_cast (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, (i : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Feasibility of `optimalPolicyGeneral n k m` for all `1 ≤ m` and `0 < k ≤ n`. -/
theorem isFeasibleAgePolicy_optimalPolicyGeneral {n k m : ℕ} (hm : 1 ≤ m)
    (hk : 0 < k) (hkn : k ≤ n) :
    IsFeasibleAgePolicy n k m (optimalPolicyGeneral n k m) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr_ge1 : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := (one_le_div hk0).mpr (Nat.cast_le.mpr hkn)
  set r : ℝ := (n : ℝ) / (k : ℝ)
  set idx : ℕ := ⌊r⌋₊
  have hidx_le_r : (idx : ℝ) ≤ r := Nat.floor_le (by positivity)
  have hr_lt_idx : r < (idx : ℝ) + 1 := Nat.lt_floor_add_one r
  have hidx_ge1 : 1 ≤ idx := Nat.le_floor (by exact_mod_cast hr_ge1)
  by_cases hm_le : m ≤ idx - 1
  · have hrm_ge1 : (1 : ℝ) ≤ r - (m : ℝ) := by
      have : (m + 1 : ℕ) ≤ idx := by omega
      have : (m : ℝ) + 1 ≤ (idx : ℝ) := by exact_mod_cast this
      linarith
    have hp0 : ∀ j : Fin (m + 1), 0 ≤ optimalPolicyGeneral n k m j := by
      intro j
      by_cases hj : j.val < m
      · rw [optimalPolicyGeneral_of_lt_of_le hm_le hj]
      · have hjlast : j = Fin.last m := by ext; simp; omega
        rw [hjlast, optimalPolicyGeneral_last_of_le hm_le]
        exact div_nonneg zero_le_one (by linarith)
    have hp1 : ∀ j : Fin (m + 1), optimalPolicyGeneral n k m j ≤ 1 := by
      intro j
      by_cases hj : j.val < m
      · rw [optimalPolicyGeneral_of_lt_of_le hm_le hj]
        exact zero_le_one
      · have hjlast : j = Fin.last m := by ext; simp; omega
        rw [hjlast, optimalPolicyGeneral_last_of_le hm_le]
        exact div_le_one_of_le₀ hrm_ge1 (by linarith)
    have hpm : 0 < optimalPolicyGeneral n k m (Fin.last m) := by
      rw [optimalPolicyGeneral_last_of_le hm_le]
      exact div_pos zero_lt_one (by linarith)
    refine ⟨hp0, hp1, hpm, ?_⟩
    rw [steadyStateDist_zero_eq_iff_expectedReturnFrom_zero hm hk hkn hp1 hpm,
      expectedReturnFrom_zero hm, returnMeanDenominator_def,
      optimalPolicyGeneral_last_of_le hm_le,
      survivalProd_optimalPolicyGeneral_of_le hm_le le_rfl]
    have hsum :
        (∑ i ∈ Finset.range (m - 1), survivalProd m (optimalPolicyGeneral n k m) (i + 1)) =
          (m : ℝ) - 1 := by
      have hcongr :
          (∑ i ∈ Finset.range (m - 1), survivalProd m (optimalPolicyGeneral n k m) (i + 1)) =
            ∑ _i ∈ Finset.range (m - 1), (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦
          survivalProd_optimalPolicyGeneral_of_le hm_le
            (by have := Finset.mem_range.mp hi; omega)
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_sub hm, Nat.cast_one]
    rw [hsum, one_div_one_div]
    ring
  · have hm_ge : idx ≤ m := by omega
    have hp0 : ∀ j : Fin (m + 1), 0 ≤ optimalPolicyGeneral n k m j := by
      intro j
      by_cases hj1 : j.val < idx - 1
      · rw [optimalPolicyGeneral_of_lt_of_ge hm_ge hidx_ge1 hj1]
      · by_cases hj2 : j.val = idx - 1
        · have heq : j = ⟨idx - 1, by omega⟩ := Fin.ext hj2
          rw [heq, optimalPolicyGeneral_thresh_of_ge hm_ge hidx_ge1]
          linarith
        · rw [optimalPolicyGeneral_of_ge_of_ge hm_ge hidx_ge1 (by dsimp [idx, r] at hj1 hj2; omega)]
          exact zero_le_one
    have hp1 : ∀ j : Fin (m + 1), optimalPolicyGeneral n k m j ≤ 1 := by
      intro j
      by_cases hj1 : j.val < idx - 1
      · rw [optimalPolicyGeneral_of_lt_of_ge hm_ge hidx_ge1 hj1]
        exact zero_le_one
      · by_cases hj2 : j.val = idx - 1
        · have heq : j = ⟨idx - 1, by omega⟩ := Fin.ext hj2
          rw [heq, optimalPolicyGeneral_thresh_of_ge hm_ge hidx_ge1]
          linarith
        · rw [optimalPolicyGeneral_of_ge_of_ge hm_ge hidx_ge1 (by dsimp [idx, r] at hj1 hj2; omega)]
    have hpm : 0 < optimalPolicyGeneral n k m (Fin.last m) := by
      rw [optimalPolicyGeneral_of_ge_of_ge hm_ge hidx_ge1 (by simp; omega)]
      exact zero_lt_one
    refine ⟨hp0, hp1, hpm, ?_⟩
    rw [steadyStateDist_zero_eq_iff_expectedReturnFrom_zero hm hk hkn hp1 hpm,
      expectedReturnFrom_zero hm, returnMeanDenominator_def,
      optimalPolicyGeneral_of_ge_of_ge hm_ge hidx_ge1 (by simp; omega),
      div_one]
    have hsum_all :
        (∑ i ∈ Finset.range (m - 1), survivalProd m (optimalPolicyGeneral n k m) (i + 1)) +
          survivalProd m (optimalPolicyGeneral n k m) m =
        ∑ t ∈ Finset.range m, survivalProd m (optimalPolicyGeneral n k m) (t + 1) := by
      cases m with
      | zero => omega
      | succ m' =>
        rw [Nat.add_sub_cancel, Finset.sum_range_succ]
    rw [add_assoc, hsum_all]
    have hcongr :
        (∑ t ∈ Finset.range m, survivalProd m (optimalPolicyGeneral n k m) (t + 1)) =
          ∑ t ∈ Finset.range m,
            (if t + 1 ≤ idx - 1 then (1 : ℝ)
             else if t + 1 = idx then r - (idx : ℝ)
             else 0) :=
      Finset.sum_congr rfl fun t ht ↦
        survivalProd_optimalPolicyGeneral_of_ge hm_ge hidx_ge1
          (by have := Finset.mem_range.mp ht; omega)
    rw [hcongr]
    have hsplit :
        (∑ t ∈ Finset.range m,
          (if t + 1 ≤ idx - 1 then (1 : ℝ)
           else if t + 1 = idx then r - (idx : ℝ)
           else 0)) =
        ((idx - 1 : ℕ) : ℝ) + (r - (idx : ℝ)) := by
      have h1 :
          (∑ t ∈ Finset.range m, if t + 1 ≤ idx - 1 then (1 : ℝ) else 0) =
            ((idx - 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_filter]
        have hf : (Finset.range m).filter (fun t ↦ t + 1 ≤ idx - 1) = Finset.range (idx - 1) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have h2 :
          (∑ t ∈ Finset.range m,
            if ¬ t + 1 ≤ idx - 1 then (if t + 1 = idx then r - (idx : ℝ) else 0) else 0) =
            r - (idx : ℝ) := by
        rw [Finset.sum_eq_single (idx - 1)]
        · split_ifs <;> first | omega | rfl
        · intro t _ hne
          split_ifs <;> first | omega | rfl
        · intro hmem
          exact absurd (Finset.mem_range.mpr (by omega)) hmem
      have hpt :
          (∑ t ∈ Finset.range m,
            (if t + 1 ≤ idx - 1 then (1 : ℝ)
             else if t + 1 = idx then r - (idx : ℝ)
             else 0)) =
          (∑ t ∈ Finset.range m, if t + 1 ≤ idx - 1 then (1 : ℝ) else 0) +
            ∑ t ∈ Finset.range m,
              if ¬ t + 1 ≤ idx - 1 then (if t + 1 = idx then r - (idx : ℝ) else 0) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        split_ifs <;> ring
      rw [hpt, h1, h2]
    rw [hsplit, Nat.cast_sub hidx_ge1, Nat.cast_one]
    ring

/-- **Theorem 2 (Case `m ≤ ⌊n / k⌋ - 1`)**: for `1 ≤ m`, `0 < k ≤ n`, and `m ≤ ⌊n / k⌋ - 1`,
`[0, ..., 0, 1 / (n / k - m)]` achieves variance `(n / k - m)(n / k - (m + 1))`, which is minimal
among all feasible policies `p : Fin (m + 1) → ℝ`. -/
theorem optimal_general_case_le {n k m : ℕ} (hm : 1 ≤ m) (hk : 0 < k) (hkn : k ≤ n)
    (hm_le : m ≤ ⌊(n : ℝ) / (k : ℝ)⌋₊ - 1) :
    (∀ j : Fin (m + 1), j.val < m → optimalPolicyGeneral n k m j = 0) ∧
      optimalPolicyGeneral n k m (Fin.last m) = 1 / ((n : ℝ) / (k : ℝ) - (m : ℝ)) ∧
      returnTimeVariance m (optimalPolicyGeneral n k m) =
        ((n : ℝ) / (k : ℝ) - (m : ℝ)) * ((n : ℝ) / (k : ℝ) - ((m : ℝ) + 1)) ∧
      ∀ p : Fin (m + 1) → ℝ, IsFeasibleAgePolicy n k m p →
        returnTimeVariance m (optimalPolicyGeneral n k m) ≤ returnTimeVariance m p := by
  set r : ℝ := (n : ℝ) / (k : ℝ)
  have hrm_ge1 : (1 : ℝ) ≤ r - (m : ℝ) := by
    have : (m + 1 : ℕ) ≤ ⌊r⌋₊ := by omega
    have : (m : ℝ) + 1 ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast this
    have := Nat.floor_le (by positivity : 0 ≤ r)
    linarith
  have hfeas_opt := isFeasibleAgePolicy_optimalPolicyGeneral hm hk hkn
  have hE0_opt : expectedReturnFrom m (optimalPolicyGeneral n k m) 0 = r :=
    (steadyStateDist_zero_eq_iff_expectedReturnFrom_zero hm hk hkn hfeas_opt.2.1
      hfeas_opt.2.2.1).mp hfeas_opt.2.2.2
  have hvar_opt :
      returnTimeVariance m (optimalPolicyGeneral n k m) = (r - (m : ℝ)) * (r - ((m : ℝ) + 1)) := by
    rw [returnTimeVariance_eq_survivalProd hm hfeas_opt.2.2.1.ne' hE0_opt,
      optimalPolicyGeneral_last_of_le hm_le, one_div_one_div]
    have hsum :
        (∑ i ∈ Finset.range (m - 1),
          ((r - (m : ℝ)) + ((m : ℝ) - 2 - (i : ℝ))) *
            survivalProd m (optimalPolicyGeneral n k m) (i + 1)) =
        ∑ i ∈ Finset.range (m - 1), ((r - 2) - (i : ℝ)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [survivalProd_optimalPolicyGeneral_of_le hm_le (by have := Finset.mem_range.mp hi; omega)]
      ring
    rw [hsum]
    have hlin :
        2 * (∑ i ∈ Finset.range (m - 1), ((r - 2) - (i : ℝ))) =
          2 * ((m : ℝ) - 1) * (r - 2) - ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
      cases m with
      | zero => omega
      | succ m' =>
        rw [Nat.add_sub_cancel, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        have hgauss := two_mul_sum_range_cast m'
        push_cast
        linarith
    linarith
  refine ⟨fun _ hj ↦ optimalPolicyGeneral_of_lt_of_le hm_le hj,
    optimalPolicyGeneral_last_of_le hm_le, hvar_opt, fun p hfeas ↦ ?_⟩
  rcases hfeas with ⟨hp0, hp1, hpm, hpi0⟩
  have hE0 : expectedReturnFrom m p 0 = r :=
    (steadyStateDist_zero_eq_iff_expectedReturnFrom_zero hm hk hkn hp1 hpm).mp hpi0
  rw [returnTimeVariance_eq_survivalProd hm hpm.ne' hE0, hvar_opt]
  have hinv_ge1 : 1 ≤ 1 / p (Fin.last m) := one_le_one_div hpm (hp1 (Fin.last m))
  have hinv_ge_rm : r - (m : ℝ) ≤ 1 / p (Fin.last m) := by
    have hdenom :
        1 + (∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) +
          survivalProd m p m / p (Fin.last m) = r := by
      rwa [expectedReturnFrom_zero hm, returnMeanDenominator_def] at hE0
    have hsum_le :
        (∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) ≤ (m : ℝ) - 1 := by
      have hle1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range (m - 1)) ↦
        survivalProd_le_one hp0 hp1 (i + 1)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_sub hm, Nat.cast_one] at hle1
      exact hle1
    have hdiv_le : survivalProd m p m / p (Fin.last m) ≤ 1 / p (Fin.last m) :=
      div_le_div_of_nonneg_right (survivalProd_le_one hp0 hp1 m) hpm.le
    linarith
  have hsum_bound :
      (∑ i ∈ Finset.range (m - 1),
        (1 / p (Fin.last m) + ((m : ℝ) - 2 - (i : ℝ))) * survivalProd m p (i + 1)) ≤
      ∑ i ∈ Finset.range (m - 1), (1 / p (Fin.last m) + ((m : ℝ) - 2 - (i : ℝ))) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have him : (i : ℝ) + 2 ≤ (m : ℝ) := by
      have : i + 2 ≤ m := by have := Finset.mem_range.mp hi; omega
      exact_mod_cast this
    have hw : 0 ≤ 1 / p (Fin.last m) + ((m : ℝ) - 2 - (i : ℝ)) := by linarith
    exact mul_le_of_le_one_right hw (survivalProd_le_one hp0 hp1 (i + 1))
  have hsum_bound2 :
      2 * (∑ i ∈ Finset.range (m - 1),
        (1 / p (Fin.last m) + ((m : ℝ) - 2 - (i : ℝ))) * survivalProd m p (i + 1)) ≤
      2 * ∑ i ∈ Finset.range (m - 1), (1 / p (Fin.last m) + ((m : ℝ) - 2 - (i : ℝ))) := by
    linarith
  have hsum_eval :
      2 * (∑ i ∈ Finset.range (m - 1), (1 / p (Fin.last m) + ((m : ℝ) - 2 - (i : ℝ)))) =
        (2 / p (Fin.last m)) * ((m : ℝ) - 1) + ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
    cases m with
    | zero => omega
    | succ m' =>
      rw [Nat.add_sub_cancel]
      have hsplit :
          (∑ i ∈ Finset.range m',
            (1 / p (Fin.last (m' + 1)) + (((m' + 1 : ℕ) : ℝ) - 2 - (i : ℝ)))) =
          (m' : ℝ) * (1 / p (Fin.last (m' + 1))) + (m' : ℝ) * ((m' : ℝ) - 1) -
            ∑ i ∈ Finset.range m', (i : ℝ) := by
        have hpt :
            (∑ i ∈ Finset.range m',
              (1 / p (Fin.last (m' + 1)) + (((m' + 1 : ℕ) : ℝ) - 2 - (i : ℝ)))) =
            (∑ _i ∈ Finset.range m', (1 / p (Fin.last (m' + 1)) + ((m' : ℝ) - 1))) -
              ∑ i ∈ Finset.range m', (i : ℝ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          push_cast
          ring
        rw [hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      have hgauss := two_mul_sum_range_cast m'
      rw [hsplit, mul_sub, hgauss]
      push_cast
      ring
  have hquad :
      (r - (m : ℝ)) * (r - ((m : ℝ) + 1)) ≤
        (r - 2 * ((m : ℝ) - 1)) * (1 - r) +
          (2 / p (Fin.last m)) * (r - (m : ℝ)) - ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
    have hrm_sq : (r - (m : ℝ)) ^ 2 ≤ (1 / p (Fin.last m)) * (r - (m : ℝ)) := by
      nlinarith
    calc
      (r - (m : ℝ)) * (r - ((m : ℝ) + 1))
        = (r - 2 * ((m : ℝ) - 1)) * (1 - r) + 2 * (r - (m : ℝ)) ^ 2 -
            ((m : ℝ) - 1) * ((m : ℝ) - 2) := by ring
      _ ≤ (r - 2 * ((m : ℝ) - 1)) * (1 - r) + 2 * ((1 / p (Fin.last m)) * (r - (m : ℝ))) -
            ((m : ℝ) - 1) * ((m : ℝ) - 2) := by gcongr
      _ = (r - 2 * ((m : ℝ) - 1)) * (1 - r) + (2 / p (Fin.last m)) * (r - (m : ℝ)) -
            ((m : ℝ) - 1) * ((m : ℝ) - 2) := by ring
  have hdiff_pm :
      (2 / p (Fin.last m)) * (r - 1) - (2 / p (Fin.last m)) * ((m : ℝ) - 1) =
        (2 / p (Fin.last m)) * (r - (m : ℝ)) := by
    ring
  calc
    (r - (m : ℝ)) * (r - ((m : ℝ) + 1))
      ≤ (r - 2 * ((m : ℝ) - 1)) * (1 - r) +
          (2 / p (Fin.last m)) * (r - (m : ℝ)) - ((m : ℝ) - 1) * ((m : ℝ) - 2) := hquad
    _ = (r - 2 * ((m : ℝ) - 1)) * (1 - r) + (2 / p (Fin.last m)) * (r - 1) -
          2 * ∑ i ∈ Finset.range (m - 1), (1 / p (Fin.last m) + ((m : ℝ) - 2 - (i : ℝ))) := by
        rw [hsum_eval, ← hdiff_pm]
        ring
    _ ≤ (r - 2 * ((m : ℝ) - 1)) * (1 - r) + (2 / p (Fin.last m)) * (r - 1) -
          2 * ∑ i ∈ Finset.range (m - 1),
            (1 / p (Fin.last m) + ((m : ℝ) - 2 - (i : ℝ))) * survivalProd m p (i + 1) := by
        linarith [hsum_bound2]

/-- Helper LP comparison lemma for `m ≥ i = ⌊r⌋₊`:
for any nonincreasing sequence `y_t = survivalProd m p (t + 1)` with `0 ≤ y_t ≤ 1` and
`1 + ∑_{t=0}^{m-2} y_t + y_{m-1} / p_m = r`, the variance is at least `c * (1 - c)` where
`c = r - ⌊r⌋₊`. -/
private lemma returnTimeVariance_ge_fractional_of_ge {m : ℕ} (hm : 1 ≤ m) {p : Fin (m + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p (Fin.last m))
    {r : ℝ} (hr1 : 1 ≤ r) (hm_ge : ⌊r⌋₊ ≤ m) (hE0 : expectedReturnFrom m p 0 = r) :
    (r - (⌊r⌋₊ : ℝ)) * (1 - (r - (⌊r⌋₊ : ℝ))) ≤ returnTimeVariance m p := by
  set idx : ℕ := ⌊r⌋₊
  have hm_ge' : idx ≤ m := hm_ge
  have hidx_le_r : (idx : ℝ) ≤ r := Nat.floor_le (by positivity)
  have hr_lt_idx : r < (idx : ℝ) + 1 := Nat.lt_floor_add_one r
  have hidx_ge1 : 1 ≤ idx := Nat.le_floor (by exact_mod_cast hr1)
  set c : ℝ := r - (idx : ℝ)
  have hc0 : 0 ≤ c := sub_nonneg.mpr hidx_le_r
  have hc1 : c < 1 := by
    dsimp [c]
    linarith
  have hdenom :
      1 + (∑ t ∈ Finset.range (m - 1), survivalProd m p (t + 1)) +
        survivalProd m p m / p (Fin.last m) = r := by
    rwa [expectedReturnFrom_zero hm, returnMeanDenominator_def] at hE0
  have hinv_ge1 : 1 ≤ 1 / p (Fin.last m) := one_le_one_div hpm (hp1 (Fin.last m))
  rw [returnTimeVariance_eq_survivalProd hm hpm.ne' hE0, add_sub_assoc]
  have hrewrite :
      (2 / p (Fin.last m)) * (r - 1) -
        2 * ∑ t ∈ Finset.range (m - 1),
          (1 / p (Fin.last m) + ((m : ℝ) - 2 - (t : ℝ))) * survivalProd m p (t + 1) =
      (2 / p (Fin.last m)) * (survivalProd m p m / p (Fin.last m)) -
        2 * ∑ t ∈ Finset.range (m - 1), ((m : ℝ) - 2 - (t : ℝ)) * survivalProd m p (t + 1) := by
    have h1 :
        (2 / p (Fin.last m)) * (r - 1) =
          (2 / p (Fin.last m)) * (∑ t ∈ Finset.range (m - 1), survivalProd m p (t + 1)) +
            (2 / p (Fin.last m)) * (survivalProd m p m / p (Fin.last m)) := by
      have hr_sub :
          r - 1 = (∑ t ∈ Finset.range (m - 1), survivalProd m p (t + 1)) +
            survivalProd m p m / p (Fin.last m) := by linarith
      rw [hr_sub]
      ring
    have h2 :
        ∑ t ∈ Finset.range (m - 1),
          (1 / p (Fin.last m) + ((m : ℝ) - 2 - (t : ℝ))) * survivalProd m p (t + 1) =
        (1 / p (Fin.last m)) * (∑ t ∈ Finset.range (m - 1), survivalProd m p (t + 1)) +
          ∑ t ∈ Finset.range (m - 1), ((m : ℝ) - 2 - (t : ℝ)) * survivalProd m p (t + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [h1, h2]
    ring
  rw [hrewrite]
  have hym_nonneg : 0 ≤ survivalProd m p m / p (Fin.last m) :=
    div_nonneg (survivalProd_nonneg hp1 m) hpm.le
  have hdrop_pm :
      2 * (survivalProd m p m / p (Fin.last m)) ≤
        (2 / p (Fin.last m)) * (survivalProd m p m / p (Fin.last m)) := by
    calc
      2 * (survivalProd m p m / p (Fin.last m))
        = (2 * 1) * (survivalProd m p m / p (Fin.last m)) := by ring
      _ ≤ (2 * (1 / p (Fin.last m))) * (survivalProd m p m / p (Fin.last m)) := by gcongr
      _ = (2 / p (Fin.last m)) * (survivalProd m p m / p (Fin.last m)) := by ring
  let yStar : ℕ → ℝ := fun t ↦ if t + 1 ≤ idx - 1 then 1 else if t + 1 = idx then c else 0
  have hyStar_sum : (∑ t ∈ Finset.range m, yStar t) = r - 1 := by
    have h1 :
        (∑ t ∈ Finset.range m, if t + 1 ≤ idx - 1 then (1 : ℝ) else 0) =
          ((idx - 1 : ℕ) : ℝ) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range m).filter (fun t ↦ t + 1 ≤ idx - 1) = Finset.range (idx - 1) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have h2 :
        (∑ t ∈ Finset.range m,
          if ¬ t + 1 ≤ idx - 1 then (if t + 1 = idx then c else 0) else 0) = c := by
      rw [Finset.sum_eq_single (idx - 1)]
      · split_ifs <;> first | omega | rfl
      · intro t _ hne
        split_ifs <;> first | omega | rfl
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
    have hpt :
        (∑ t ∈ Finset.range m, yStar t) =
          (∑ t ∈ Finset.range m, if t + 1 ≤ idx - 1 then (1 : ℝ) else 0) +
            ∑ t ∈ Finset.range m,
              if ¬ t + 1 ≤ idx - 1 then (if t + 1 = idx then c else 0) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp [yStar]
      split_ifs <;> ring
    rw [hpt, h1, h2, Nat.cast_sub hidx_ge1, Nat.cast_one]
    dsimp [c]
    ring
  have hyStar_val :
      (r - 2 * ((m : ℝ) - 1)) * (1 - r) +
        2 * (∑ t ∈ Finset.range m, ((t : ℝ) + 2 - (m : ℝ)) * yStar t) = c * (1 - c) := by
    have hsplit_t :
        (∑ t ∈ Finset.range m, ((t : ℝ) + 2 - (m : ℝ)) * yStar t) =
          (∑ t ∈ Finset.range (idx - 1), ((t : ℝ) + 2 - (m : ℝ))) +
            (((idx - 1 : ℕ) : ℝ) + 2 - (m : ℝ)) * c := by
      have h1 :
          (∑ t ∈ Finset.range m, if t + 1 ≤ idx - 1 then ((t : ℝ) + 2 - (m : ℝ)) else 0) =
            ∑ t ∈ Finset.range (idx - 1), ((t : ℝ) + 2 - (m : ℝ)) := by
        rw [← Finset.sum_filter]
        have hf : (Finset.range m).filter (fun t ↦ t + 1 ≤ idx - 1) = Finset.range (idx - 1) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hf]
      have h2 :
          (∑ t ∈ Finset.range m,
            if ¬ t + 1 ≤ idx - 1 then
              (if t + 1 = idx then ((t : ℝ) + 2 - (m : ℝ)) * c else 0)
            else 0) = (((idx - 1 : ℕ) : ℝ) + 2 - (m : ℝ)) * c := by
        rw [Finset.sum_eq_single (idx - 1)]
        · split_ifs <;> first | omega | rfl
        · intro t _ hne
          split_ifs <;> first | omega | rfl
        · intro hmem
          exact absurd (Finset.mem_range.mpr (by omega)) hmem
      have hpt :
          (∑ t ∈ Finset.range m, ((t : ℝ) + 2 - (m : ℝ)) * yStar t) =
            (∑ t ∈ Finset.range m, if t + 1 ≤ idx - 1 then ((t : ℝ) + 2 - (m : ℝ)) else 0) +
              ∑ t ∈ Finset.range m,
                if ¬ t + 1 ≤ idx - 1 then
                  (if t + 1 = idx then ((t : ℝ) + 2 - (m : ℝ)) * c else 0)
                else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp [yStar]
        split_ifs <;> ring
      rw [hpt, h1, h2]
    have hgauss :
        2 * (∑ t ∈ Finset.range (idx - 1), ((t : ℝ) + 2 - (m : ℝ))) =
          ((idx - 1 : ℕ) : ℝ) * (((idx - 1 : ℕ) : ℝ) + 3 - 2 * (m : ℝ)) := by
      have hg := two_mul_sum_range_cast (idx - 1)
      simp_rw [add_sub_assoc]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add, hg]
      ring
    rw [hsplit_t]
    have hr_eq : r = (idx : ℝ) + c := by dsimp [c]; ring
    rw [Nat.cast_sub hidx_ge1, Nat.cast_one] at hgauss ⊢
    rw [hr_eq]
    linarith
  have hcombine_y :
      2 * (survivalProd m p m / p (Fin.last m)) -
        2 * ∑ t ∈ Finset.range (m - 1), ((m : ℝ) - 2 - (t : ℝ)) * survivalProd m p (t + 1) =
      2 * (∑ t ∈ Finset.range m, ((t : ℝ) + 2 - (m : ℝ)) * survivalProd m p (t + 1)) +
        2 * ((1 / p (Fin.last m) - 1) * survivalProd m p m) := by
    cases m with
    | zero => omega
    | succ m' =>
      rw [Nat.add_sub_cancel, Finset.sum_range_succ, mul_add (2 : ℝ)]
      have hmul :
          2 * (∑ x ∈ Finset.range m',
            ((x : ℝ) + 2 - ((m' + 1 : ℕ) : ℝ)) * survivalProd (m' + 1) p (x + 1)) =
          ∑ x ∈ Finset.range m',
            2 * (((x : ℝ) + 2 - ((m' + 1 : ℕ) : ℝ)) * survivalProd (m' + 1) p (x + 1)) :=
        Finset.mul_sum _ _ _
      have hmul2 :
          2 * (∑ t ∈ Finset.range m',
            (((m' + 1 : ℕ) : ℝ) - 2 - (t : ℝ)) * survivalProd (m' + 1) p (t + 1)) =
          ∑ t ∈ Finset.range m',
            2 * ((((m' + 1 : ℕ) : ℝ) - 2 - (t : ℝ)) * survivalProd (m' + 1) p (t + 1)) :=
        Finset.mul_sum _ _ _
      have hsum_eq :
          (∑ t ∈ Finset.range m',
            (2 * (((t : ℝ) + 2 - ((m' + 1 : ℕ) : ℝ)) * survivalProd (m' + 1) p (t + 1)) +
              2 * ((((m' + 1 : ℕ) : ℝ) - 2 - (t : ℝ)) * survivalProd (m' + 1) p (t + 1)))) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        push_cast
        ring
      have hlast_eq :
          2 * ((((m' : ℝ) + 2 - ((m' + 1 : ℕ) : ℝ)) * survivalProd (m' + 1) p (m' + 1))) +
            2 * ((1 / p (Fin.last (m' + 1)) - 1) * survivalProd (m' + 1) p (m' + 1)) =
          2 * (survivalProd (m' + 1) p (m' + 1) / p (Fin.last (m' + 1))) := by
        push_cast
        ring
      rw [Finset.sum_add_distrib] at hsum_eq
      rw [hmul, hmul2]
      linarith
  have hlp :
      (∑ t ∈ Finset.range m, ((t : ℝ) + 2 - (m : ℝ)) * yStar t) ≤
        (∑ t ∈ Finset.range m, ((t : ℝ) + 2 - (m : ℝ)) * survivalProd m p (t + 1)) +
          (1 / p (Fin.last m) - 1) * survivalProd m p m := by
    have hsum_rel :
        (∑ t ∈ Finset.range m, survivalProd m p (t + 1)) +
          (1 / p (Fin.last m) - 1) * survivalProd m p m =
        ∑ t ∈ Finset.range m, yStar t := by
      cases m with
      | zero => omega
      | succ m' =>
        rw [hyStar_sum, ← hdenom, Nat.add_sub_cancel, Finset.sum_range_succ]
        ring
    have hpt_ineq :
        ∀ t ∈ Finset.range m,
          (((idx - 1 : ℕ) : ℝ) + 2 - (m : ℝ)) * (survivalProd m p (t + 1) - yStar t) ≤
            ((t : ℝ) + 2 - (m : ℝ)) * (survivalProd m p (t + 1) - yStar t) := by
      intro t _
      dsimp [yStar]
      by_cases ht1 : t + 1 ≤ idx - 1
      · simp only [ht1, ↓reduceIte]
        have hy_le : survivalProd m p (t + 1) - 1 ≤ 0 := by
          linarith [survivalProd_le_one hp0 hp1 (t + 1)]
        have ha_le : ((t : ℝ) + 2 - (m : ℝ)) ≤ (((idx - 1 : ℕ) : ℝ) + 2 - (m : ℝ)) := by
          have : (t : ℝ) ≤ ((idx - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : t ≤ idx - 1)
          linarith
        nlinarith
      · by_cases ht2 : t + 1 = idx
        · simp only [ht2, ↓reduceIte]
          have ht_eq : (t : ℝ) = ((idx - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : t = idx - 1)
          rw [ht_eq]
        · simp only [ht1, ht2, ↓reduceIte]
          have hy_ge : 0 ≤ survivalProd m p (t + 1) - 0 := by
            linarith [survivalProd_nonneg hp1 (t + 1)]
          have ha_ge : (((idx - 1 : ℕ) : ℝ) + 2 - (m : ℝ)) ≤ ((t : ℝ) + 2 - (m : ℝ)) := by
            have : ((idx - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : idx - 1 ≤ t)
            linarith
          nlinarith
    have hsum_pt := Finset.sum_le_sum hpt_ineq
    rw [← Finset.mul_sum] at hsum_pt
    have hdiff_sum :
        (∑ t ∈ Finset.range m, (survivalProd m p (t + 1) - yStar t)) =
          -((1 / p (Fin.last m) - 1) * survivalProd m p m) := by
      rw [Finset.sum_sub_distrib]
      linarith
    rw [hdiff_sum] at hsum_pt
    have hnonneg_extra : 0 ≤ (1 / p (Fin.last m) - 1) * survivalProd m p m :=
      mul_nonneg (by linarith) (survivalProd_nonneg hp1 m)
    have hcoeff_le1 : (((idx - 1 : ℕ) : ℝ) + 2 - (m : ℝ)) ≤ 1 := by
      have : ((idx - 1 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast (by omega : idx - 1 + 1 ≤ m)
      linarith
    have hrest :
        (∑ t ∈ Finset.range m, ((t : ℝ) + 2 - (m : ℝ)) * (survivalProd m p (t + 1) - yStar t)) =
          (∑ t ∈ Finset.range m, ((t : ℝ) + 2 - (m : ℝ)) * survivalProd m p (t + 1)) -
            ∑ t ∈ Finset.range m, ((t : ℝ) + 2 - (m : ℝ)) * yStar t := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [hrest] at hsum_pt
    nlinarith
  linarith

/-- **Theorem 2 (Case `m ≥ ⌊n / k⌋`)**: for `1 ≤ m`, `0 < k ≤ n`, and `m ≥ ⌊n / k⌋`, setting
`i = ⌊n / k⌋` and `c = n / k - i`, the policy `[0, ..., 0, i + 1 - n / k, 1, ..., 1]` achieves
variance `c(1 - c)`, which is minimal among all feasible policies `p : Fin (m + 1) → ℝ`. -/
theorem optimal_general_case_ge {n k m : ℕ} (hm : 1 ≤ m) (hk : 0 < k) (hkn : k ≤ n)
    (hm_ge : ⌊(n : ℝ) / (k : ℝ)⌋₊ ≤ m) :
    let i := ⌊(n : ℝ) / (k : ℝ)⌋₊
    let c := (n : ℝ) / (k : ℝ) - (i : ℝ)
    (∀ j : Fin (m + 1), j.val + 1 < i → optimalPolicyGeneral n k m j = 0) ∧
      optimalPolicyGeneral n k m ⟨i - 1, by omega⟩ = (i : ℝ) + 1 - (n : ℝ) / (k : ℝ) ∧
      (∀ j : Fin (m + 1), i ≤ j.val → optimalPolicyGeneral n k m j = 1) ∧
      returnTimeVariance m (optimalPolicyGeneral n k m) = c * (1 - c) ∧
      ∀ p : Fin (m + 1) → ℝ, IsFeasibleAgePolicy n k m p →
        returnTimeVariance m (optimalPolicyGeneral n k m) ≤ returnTimeVariance m p := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr_ge1 : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := (one_le_div hk0).mpr (Nat.cast_le.mpr hkn)
  set i : ℕ := ⌊(n : ℝ) / (k : ℝ)⌋₊
  have hm_ge' : i ≤ m := hm_ge
  have hi_ge1 : 1 ≤ i := Nat.le_floor (by exact_mod_cast hr_ge1)
  have hfeas_opt := isFeasibleAgePolicy_optimalPolicyGeneral hm hk hkn
  have hE0_opt : expectedReturnFrom m (optimalPolicyGeneral n k m) 0 = (n : ℝ) / (k : ℝ) :=
    (steadyStateDist_zero_eq_iff_expectedReturnFrom_zero hm hk hkn hfeas_opt.2.1
      hfeas_opt.2.2.1).mp hfeas_opt.2.2.2
  have hlower_opt :
      ((n : ℝ) / (k : ℝ) - (i : ℝ)) * (1 - ((n : ℝ) / (k : ℝ) - (i : ℝ))) ≤
      returnTimeVariance m (optimalPolicyGeneral n k m) :=
    returnTimeVariance_ge_fractional_of_ge hm hfeas_opt.1 hfeas_opt.2.1 hfeas_opt.2.2.1
      hr_ge1 hm_ge hE0_opt
  set c : ℝ := (n : ℝ) / (k : ℝ) - (i : ℝ)
  have hupper_opt :
      returnTimeVariance m (optimalPolicyGeneral n k m) ≤ c * (1 - c) := by
    rw [returnTimeVariance_eq_survivalProd hm hfeas_opt.2.2.1.ne' hE0_opt,
      optimalPolicyGeneral_of_ge_of_ge hm_ge hi_ge1 (by simp; omega),
      div_one, div_one]
    have hsum_eval :
        (∑ t ∈ Finset.range (m - 1),
          (1 + ((m : ℝ) - 2 - (t : ℝ))) * survivalProd m (optimalPolicyGeneral n k m) (t + 1)) =
        (∑ t ∈ Finset.range (i - 1), ((m : ℝ) - 1 - (t : ℝ))) +
          (if i < m then ((m : ℝ) - (i : ℝ)) * c else 0) := by
      have hcongr :
          (∑ t ∈ Finset.range (m - 1),
            (1 + ((m : ℝ) - 2 - (t : ℝ))) * survivalProd m (optimalPolicyGeneral n k m) (t + 1)) =
          ∑ t ∈ Finset.range (m - 1),
            ((m : ℝ) - 1 - (t : ℝ)) *
              (if t + 1 ≤ i - 1 then (1 : ℝ) else if t + 1 = i then c else 0) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [survivalProd_optimalPolicyGeneral_of_ge hm_ge hi_ge1
          (by have := Finset.mem_range.mp ht; omega)]
        dsimp [c]
        ring
      rw [hcongr]
      have h1 :
          (∑ t ∈ Finset.range (m - 1),
            if t + 1 ≤ i - 1 then ((m : ℝ) - 1 - (t : ℝ)) else 0) =
          ∑ t ∈ Finset.range (i - 1), ((m : ℝ) - 1 - (t : ℝ)) := by
        rw [← Finset.sum_filter]
        have hf :
            (Finset.range (m - 1)).filter (fun t ↦ t + 1 ≤ i - 1) = Finset.range (i - 1) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hf]
      have h2 :
          (∑ t ∈ Finset.range (m - 1),
            if ¬ t + 1 ≤ i - 1 then
              (if t + 1 = i then ((m : ℝ) - 1 - (t : ℝ)) * c else 0)
            else 0) = if i < m then ((m : ℝ) - (i : ℝ)) * c else 0 := by
        by_cases him : i < m
        · simp only [him, ↓reduceIte]
          rw [Finset.sum_eq_single (i - 1)]
          · split_ifs
            · omega
            · rw [Nat.cast_sub hi_ge1, Nat.cast_one]
              ring
            · omega
          · intro t _ hne
            split_ifs <;> first | omega | rfl
          · intro hmem
            exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · simp only [him, ↓reduceIte]
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          have htm := Finset.mem_range.mp ht
          split_ifs <;> first | omega | rfl
      have hpt :
          (∑ t ∈ Finset.range (m - 1),
            ((m : ℝ) - 1 - (t : ℝ)) *
              (if t + 1 ≤ i - 1 then (1 : ℝ) else if t + 1 = i then c else 0)) =
          (∑ t ∈ Finset.range (m - 1),
            if t + 1 ≤ i - 1 then ((m : ℝ) - 1 - (t : ℝ)) else 0) +
          ∑ t ∈ Finset.range (m - 1),
            if ¬ t + 1 ≤ i - 1 then
              (if t + 1 = i then ((m : ℝ) - 1 - (t : ℝ)) * c else 0)
            else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        split_ifs <;> ring
      rw [hpt, h1, h2]
    have hgauss :
        2 * (∑ t ∈ Finset.range (i - 1), ((m : ℝ) - 1 - (t : ℝ))) =
          ((i : ℝ) - 1) * (2 * (m : ℝ) - (i : ℝ)) := by
      have hg := two_mul_sum_range_cast (i - 1)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, hg,
        Nat.cast_sub hi_ge1, Nat.cast_one]
      ring
    rw [hsum_eval]
    have hr_eq : (n : ℝ) / (k : ℝ) = (i : ℝ) + c := by dsimp [c]; ring
    rw [hr_eq]
    by_cases him : i < m
    · simp only [him, ↓reduceIte]
      have hsub_gauss :
          ((i : ℝ) + c - 2 * ((m : ℝ) - 1)) * (1 - ((i : ℝ) + c)) +
            2 * ((i : ℝ) + c - 1) -
            2 * ((∑ t ∈ Finset.range (i - 1), ((m : ℝ) - 1 - (t : ℝ))) + ((m : ℝ) - (i : ℝ)) * c) =
          c * (1 - c) := by
        linear_combination -hgauss
      exact le_of_eq hsub_gauss
    · have him_eq : i = m := by omega
      simp only [him, ↓reduceIte]
      subst him_eq
      have hsub_gauss :
          ((i : ℝ) + c - 2 * ((i : ℝ) - 1)) * (1 - ((i : ℝ) + c)) +
            2 * ((i : ℝ) + c - 1) -
            2 * ((∑ t ∈ Finset.range (i - 1), ((i : ℝ) - 1 - (t : ℝ))) + 0) =
          c * (1 - c) := by
        linear_combination -hgauss
      exact le_of_eq hsub_gauss
  have hvar_eq : returnTimeVariance m (optimalPolicyGeneral n k m) = c * (1 - c) :=
    le_antisymm hupper_opt hlower_opt
  refine ⟨fun _ hj ↦ optimalPolicyGeneral_of_lt_of_ge hm_ge hi_ge1 (by omega),
    optimalPolicyGeneral_thresh_of_ge hm_ge hi_ge1,
    fun _ hj ↦ optimalPolicyGeneral_of_ge_of_ge hm_ge hi_ge1 hj,
    hvar_eq, fun p hfeas ↦ ?_⟩
  rcases hfeas with ⟨hp0, hp1, hpm, hpi0⟩
  have hE0 : expectedReturnFrom m p 0 = (n : ℝ) / (k : ℝ) :=
    (steadyStateDist_zero_eq_iff_expectedReturnFrom_zero hm hk hkn hp1 hpm).mp hpi0
  rw [hvar_eq]
  exact returnTimeVariance_ge_fractional_of_ge hm hp0 hp1 hpm hr_ge1 hm_ge hE0

/-- Equivalence with the remainder formula `b(k - b) / k^2` (`b = n mod k`) in the saturated
regime `m ≥ ⌊n / k⌋` (`globecom2024.tex:550`). -/
theorem fractional_variance_eq_mod_mul {n k : ℕ} (hk : 0 < k) :
    let c := (n : ℝ) / (k : ℝ) - (⌊(n : ℝ) / (k : ℝ)⌋₊ : ℝ)
    c * (1 - c) = ((n % k : ℕ) : ℝ) * ((k : ℝ) - ((n % k : ℕ) : ℝ)) / (k : ℝ) ^ 2 := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfloor : ⌊(n : ℝ) / (k : ℝ)⌋₊ = n / k := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [le_div_iff₀ hk0]
      exact_mod_cast Nat.div_mul_le_self n k
    · rw [div_lt_iff₀ hk0]
      have hlt : n < (n / k + 1) * k := by
        have := Nat.lt_mul_div_succ n hk
        linarith
      exact_mod_cast hlt
  dsimp only
  rw [hfloor]
  have hdiv_mod : (n : ℝ) = (k : ℝ) * ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) := by
    have h := Nat.div_add_mod n k
    exact_mod_cast h.symm
  have hc_eq : (n : ℝ) / (k : ℝ) - ((n / k : ℕ) : ℝ) = ((n % k : ℕ) : ℝ) / (k : ℝ) := by
    rw [hdiv_mod]
    field_simp [hk0.ne']
    ring
  rw [hc_eq]
  field_simp [hk0.ne']

end OptimalGeneral

/-! ### 4. Remarks 1 & 2: Oldest-Age Threshold, Monotonicity in `m`, and Random Selection -/

section Remarks

/-- **Remark 1 (Oldest-age threshold behavior)**: when `m ≥ ⌊n / k⌋`, under `optimalPolicyGeneral`
all probability mass is supported on return times `≤ ⌊n / k⌋ + 1`
(`returnTimePMF m p* t = 0` for all `t > ⌊n / k⌋ + 1`). -/
theorem optimalPolicyGeneral_returnTimePMF_eq_zero_of_gt {n k m t : ℕ} (hm : 1 ≤ m)
    (hk : 0 < k) (hkn : k ≤ n) (hm_ge : ⌊(n : ℝ) / (k : ℝ)⌋₊ ≤ m)
    (ht : ⌊(n : ℝ) / (k : ℝ)⌋₊ + 1 < t) :
    returnTimePMF m (optimalPolicyGeneral n k m) t = 0 := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr_ge1 : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := (one_le_div hk0).mpr (Nat.cast_le.mpr hkn)
  set idx : ℕ := ⌊(n : ℝ) / (k : ℝ)⌋₊
  have hm_ge' : idx ≤ m := hm_ge
  have ht' : idx + 1 < t := ht
  have hi_ge1 : 1 ≤ idx := Nat.le_floor (by exact_mod_cast hr_ge1)
  cases t with
  | zero => simp
  | succ r =>
    rw [returnTimePMF_succ]
    split_ifs with hrm
    · rw [survivalProd_optimalPolicyGeneral_of_ge hm_ge hi_ge1 (by omega)]
      split_ifs <;> first | omega | ring
    · rw [survivalProd_optimalPolicyGeneral_of_ge hm_ge hi_ge1 le_rfl]
      by_cases heq : m = idx
      · subst heq
        rw [optimalPolicyGeneral_of_ge_of_ge hm_ge hi_ge1 (by simp [idx]),
          sub_self, zero_pow (by omega), mul_zero, zero_mul]
      · split_ifs <;> first | omega | ring

/-- **Remark 2 (Saturation for `m ≥ ⌊n / k⌋`)**: for all `m ≥ max 1 ⌊n / k⌋`, the optimal
return-time variance equals `c(1 - c)` (`c = n / k - ⌊n / k⌋`), independent of `m`. -/
theorem optimalVariance_saturates {n k m : ℕ} (hm : 1 ≤ m) (hk : 0 < k) (hkn : k ≤ n)
    (hm_ge : ⌊(n : ℝ) / (k : ℝ)⌋₊ ≤ m) :
    let c := (n : ℝ) / (k : ℝ) - (⌊(n : ℝ) / (k : ℝ)⌋₊ : ℝ)
    returnTimeVariance m (optimalPolicyGeneral n k m) = c * (1 - c) := by
  obtain ⟨_, _, _, hvar, _⟩ := optimal_general_case_ge hm hk hkn hm_ge
  exact hvar

/-- **Remark 2 (Monotonicity in `m`)**: for fixed `0 < k ≤ n`, the optimal variance is
antitone in the maximum permissible age `m ≥ 1`. -/
theorem optimalVariance_antitone_in_m {n k m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₁₂ : m₁ ≤ m₂)
    (hk : 0 < k) (hkn : k ≤ n) :
    returnTimeVariance m₂ (optimalPolicyGeneral n k m₂) ≤
      returnTimeVariance m₁ (optimalPolicyGeneral n k m₁) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr_ge1 : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := (one_le_div hk0).mpr (Nat.cast_le.mpr hkn)
  set r : ℝ := (n : ℝ) / (k : ℝ)
  set idx : ℕ := ⌊r⌋₊
  set c : ℝ := r - (idx : ℝ)
  have hc0 : 0 ≤ c := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hc1 : c < 1 := by
    have := Nat.lt_floor_add_one r
    dsimp [c, idx]
    linarith
  by_cases hm₁_ge : idx ≤ m₁
  · obtain ⟨_, _, _, hv1, _⟩ := optimal_general_case_ge hm₁ hk hkn hm₁_ge
    obtain ⟨_, _, _, hv2, _⟩ := optimal_general_case_ge (le_trans hm₁ hm₁₂) hk hkn
      (le_trans hm₁_ge hm₁₂)
    rw [hv1, hv2]
  · have hm₁_le : m₁ ≤ idx - 1 := by omega
    obtain ⟨_, _, hv1, _⟩ := optimal_general_case_le hm₁ hk hkn hm₁_le
    rw [hv1]
    by_cases hm₂_le : m₂ ≤ idx - 1
    · obtain ⟨_, _, hv2, _⟩ := optimal_general_case_le (le_trans hm₁ hm₁₂) hk hkn hm₂_le
      rw [hv2]
      have hm₁₂R : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm₁₂
      have hm₂_r : (m₂ : ℝ) + 1 ≤ r := by
        have : (m₂ + 1 : ℕ) ≤ idx := by omega
        have : (m₂ : ℝ) + 1 ≤ (idx : ℝ) := by exact_mod_cast this
        have := Nat.floor_le (by positivity : 0 ≤ r)
        linarith
      nlinarith
    · have hm₂_ge : idx ≤ m₂ := by omega
      obtain ⟨_, _, _, hv2, _⟩ := optimal_general_case_ge (le_trans hm₁ hm₁₂) hk hkn hm₂_ge
      rw [hv2]
      have hm₁_idx : (m₁ : ℝ) + 1 ≤ (idx : ℝ) := by exact_mod_cast (by omega : m₁ + 1 ≤ idx)
      have hr_eq : r = (idx : ℝ) + c := by dsimp [c]; ring
      change c * (1 - c) ≤ (r - (m₁ : ℝ)) * (r - ((m₁ : ℝ) + 1))
      rw [hr_eq]
      nlinarith

/-- **Remark 2 (Dominance over random selection for all `m ≥ 1`)**: for every `m ≥ 1` and
`0 < k < n`, the optimal Markov chain achieves strictly smaller load-metric variance than the
random selection baseline `n(n - k) / k^2`. -/
theorem optimalVariance_lt_randomSelection {n k m : ℕ} (hm : 1 ≤ m) (hk : 0 < k) (hkn : k < n) :
    returnTimeVariance m (optimalPolicyGeneral n k m) <
      variance (Nat.cast : ℕ → ℝ) (randomSelectionShiftedLaw n k hk hkn.le) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr_gt1 : (1 : ℝ) < (n : ℝ) / (k : ℝ) := (one_lt_div hk0).mpr (Nat.cast_lt.mpr hkn)
  set r : ℝ := (n : ℝ) / (k : ℝ)
  set idx : ℕ := ⌊r⌋₊
  set c : ℝ := r - (idx : ℝ)
  rw [randomSelection_variance_alt n k hk hkn.le]
  by_cases hm_le : m ≤ idx - 1
  · obtain ⟨_, _, hv, _⟩ := optimal_general_case_le hm hk hkn.le hm_le
    rw [hv]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm_r : (m : ℝ) + 1 ≤ r := by
      have : (m + 1 : ℕ) ≤ idx := by omega
      have : (m : ℝ) + 1 ≤ (idx : ℝ) := by exact_mod_cast this
      have := Nat.floor_le (by positivity : 0 ≤ r)
      linarith
    nlinarith
  · have hm_ge : idx ≤ m := by omega
    obtain ⟨_, _, _, hv, _⟩ := optimal_general_case_ge hm hk hkn.le hm_ge
    rw [hv]
    have hc0 : 0 ≤ c := sub_nonneg.mpr (Nat.floor_le (by positivity))
    have hc1 : c < 1 := by
      have := Nat.lt_floor_add_one r
      dsimp [c, idx]
      linarith
    have hi_ge1 : (1 : ℝ) ≤ (idx : ℝ) := by
      exact_mod_cast Nat.le_floor (by exact_mod_cast hr_gt1.le)
    have hr_eq : r = (idx : ℝ) + c := by dsimp [c]; ring
    change c * (1 - c) < r * (r - 1)
    rw [hr_eq]
    nlinarith

end Remarks

end Papers.arxiv_2408_00217
