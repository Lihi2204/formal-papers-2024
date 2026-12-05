module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, "Local ultrametric
   approximation of graph distance based Laplacian diffusion", arXiv:2412.20591,
   https://arxiv.org/abs/2412.20591. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hypergeometric Perturbation Coefficients and Schröder Majorants

This file formalizes the perturbation-bound integer sequences, Gaussian hypergeometric coefficient
identities, Gamma-function reciprocal asymptotics, and power-series summability estimates developed
in Subsection 2.1 of Patrick Erik Bradley, *Local ultrametric approximation of graph distance based
Laplacian diffusion* (`arXiv:2412.20591`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_20591.perturbationCoeff`: the recursive integer sequence `c(k)` with
  `c(0) = c(1) = 1` and `c(k) = c(k - 1) + ∑_{i < k} c(i) c(k - 1 - i)` for `k ≥ 2`.
* `Papers.arxiv_2412_20591.schroederCoeff`: the large Schröder sequence `c̃(k)` with `c̃(0) = 1`
  and `c̃(k + 1) = c̃(k) + ∑_{i ≤ k} c̃(i) c̃(k - i)` for `k ≥ 0`, dominating `perturbationCoeff`.
* `Papers.arxiv_2412_20591.hypergeoB`: the rational binomial sum
  `b(m) = ∑_{k ≤ m} binom(1/2, m - k) binom(m - k, k) 6^{-2k}`.
* `Papers.arxiv_2412_20591.hypergeoB_eq_choose_ordinaryHypergeometric` and
  `Papers.arxiv_2412_20591.hypergeoB_eq_gamma_ordinaryHypergeometric`: exact Gaussian
  hypergeometric representations of `b(m)` in terms of `₂F₁` and `Real.Gamma`.
* `Papers.arxiv_2412_20591.paperLemma23Rhs`,
  `Papers.arxiv_2412_20591.perturbationCoeff_three_ne_paperLemma23Rhs`, and
  `Papers.arxiv_2412_20591.schroederCoeff_pred_eq_neg_paperLemma23Rhs`: explicit evaluation at
  `m = 3` (`-6`) disproving the literal formula for `c(m)` and establishing the sharp repaired
  identity `c̃(m - 1) = -paperLemma23Rhs m` for all `m ≥ 2` via `schroederGenSeries`.
* `Papers.arxiv_2412_20591.tendsto_gamma_three_halves_sub_inv_mul_gamma_add_one_inv` and
  `Papers.arxiv_2412_20591.tendsto_gamma_one_sub_half_inv_mul_three_halves_sub_half_inv`:
  asymptotic vanishing of the reciprocal Gamma products (along `ℕ` and along `ℝ`).
* `Papers.arxiv_2412_20591.tendsto_abs_hypergeoB_zero`,
  `Papers.arxiv_2412_20591.perturbationCoeff_le_six_pow`, and the `Summable` / `tsum` bounds at
  radius `1 / 6` used for affine-linear Hermitian matrix perturbation series.

## Source correspondence

* Proposition 2.1, sequence `c(k)` — `perturbationCoeff`
* Lemma 2.3 — `paperLemma23Rhs`, `schroederGenSeries_quadratic`,
  `schroederGenSeries_eq_sqrt`, `schroederCoeff_pred_eq_neg_paperLemma23Rhs`
* Lemma 2.4 — `hypergeoB_eq_choose_ordinaryHypergeometric`,
  `hypergeoB_eq_gamma_ordinaryHypergeometric`
* Lemma 2.5 —
  `tendsto_gamma_three_halves_sub_inv_mul_gamma_add_one_inv`,
  `tendsto_gamma_one_sub_half_inv_mul_three_halves_sub_half_inv`
* Corollary 2.6 — `tendsto_abs_hypergeoB_zero`, `perturbationCoeff_le_six_pow`

## Formalization Notes

In Lemma 2.3, three discrepancies occur in deriving a hypergeometric
formula for `c(m)`:
1. The recursion for `c(k)` in Proposition 2.1 starts at `k ≥ 2` with `c(0) = c(1) = 1`
   (`1, 1, 3, 10, ...`), whereas the quadratic equation `C(x)^2 + (x - 1) C(x) + x = 0` holds for
   the generating series `C(x) = ∑_{k ≥ 0} c̃(k) x^{k+1}` of the large Schröder numbers `c̃(k)`
   (`1, 2, 6, 22, ...`), where the recursion already holds at `k = 1`; pointwise `c(k) ≤ c̃(k)`.
2. Selecting the minus branch `C(x) = (1 - x - √(x^2 - 6x + 1)) / 2` (so `C(0) = 0`) introduces a
   minus sign on the `x^m` coefficient for `m ≥ 2`.
3. Because `C(x) = ∑_{k ≥ 0} c̃(k) x^{k+1}` carries the exponent `k + 1`, the coefficient of `x^m`
   is `c̃(m - 1)` rather than `c̃(m)`.
At `m = 3`, the printed right-hand side evaluates to `-6`, whereas `c(3) = 10` and `c̃(3) = 22`,
while `-(-6) = 6 = c̃(2) = c̃(3 - 1)`. The sharp identity `c̃(m - 1) = -paperLemma23Rhs m` holds
for all `m ≥ 2`.
-/

public section

open scoped Nat Topology

namespace Papers.arxiv_2412_20591

/-! ### Perturbation and large Schröder coefficient sequences -/

/-- Recursive integer sequence `c(k)` bounding higher-order eigenvector and eigenvalue perturbation
norms, with initial values `c(0) = 1`, `c(1) = 1` and
`c(k + 2) = c(k + 1) + ∑_{i < k + 2} c(i) c(k + 1 - i)`. -/
def perturbationCoeff : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 =>
    perturbationCoeff (k + 1) +
      (Finset.range (k + 2)).attach.sum fun i ↦
        perturbationCoeff i.1 * perturbationCoeff (k + 1 - i.1)
termination_by n => n
decreasing_by
  · simp_wf
  · simp_wf; have := Finset.mem_range.mp i.2; omega
  · simp_wf

@[simp, grind =]
theorem perturbationCoeff_zero : perturbationCoeff 0 = 1 := by simp [perturbationCoeff]

@[simp, grind =]
theorem perturbationCoeff_one : perturbationCoeff 1 = 1 := by simp [perturbationCoeff]

@[simp, grind =]
theorem perturbationCoeff_add_two (k : ℕ) :
    perturbationCoeff (k + 2) =
      perturbationCoeff (k + 1) +
        ∑ i ∈ Finset.range (k + 2), perturbationCoeff i * perturbationCoeff (k + 1 - i) := by
  conv_lhs => unfold perturbationCoeff
  rw [Finset.sum_attach _ fun j ↦ perturbationCoeff j * perturbationCoeff (k + 1 - j)]

/-- Explicit characterization of `perturbationCoeff` across all indices `k : ℕ`. -/
theorem perturbationCoeff_def (k : ℕ) :
    perturbationCoeff k =
      if k = 0 then 1
      else if k = 1 then 1
      else perturbationCoeff (k - 1) +
        ∑ i ∈ Finset.range k, perturbationCoeff i * perturbationCoeff (k - 1 - i) := by
  rcases k with _ | _ | k <;> simp

/-- Recurrence relation for `perturbationCoeff k` when `2 ≤ k`. -/
theorem perturbationCoeff_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    perturbationCoeff k =
      perturbationCoeff (k - 1) +
        ∑ i ∈ Finset.range k, perturbationCoeff i * perturbationCoeff (k - 1 - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp

/-- Value `c(2) = 3` of `perturbationCoeff`. -/
theorem perturbationCoeff_two : perturbationCoeff 2 = 3 := by
  simp [perturbationCoeff_add_two, Finset.sum_range_succ]

/-- Value `c(3) = 10` of `perturbationCoeff`. -/
theorem perturbationCoeff_three : perturbationCoeff 3 = 10 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, perturbationCoeff_add_two]
  simp [Finset.sum_range_succ]

/-- Every term of `perturbationCoeff` is strictly positive. -/
theorem perturbationCoeff_pos (k : ℕ) : 0 < perturbationCoeff k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rcases n with _ | m
    · simp
    · rw [perturbationCoeff_add_two]
      exact Nat.add_pos_left ih _

/-- Large Schröder sequence `c̃(k)` defined by `c̃(0) = 1` and
`c̃(k + 1) = c̃(k) + ∑_{i ≤ k} c̃(i) c̃(k - i)` for all `k : ℕ`. -/
def schroederCoeff : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    schroederCoeff k +
      (Finset.range (k + 1)).attach.sum fun i ↦
        schroederCoeff i.1 * schroederCoeff (k - i.1)
termination_by n => n
decreasing_by
  · simp_wf
  · simp_wf; have := Finset.mem_range.mp i.2; omega
  · simp_wf

@[simp, grind =]
theorem schroederCoeff_zero : schroederCoeff 0 = 1 := by simp [schroederCoeff]

@[simp, grind =]
theorem schroederCoeff_succ (k : ℕ) :
    schroederCoeff (k + 1) =
      schroederCoeff k +
        ∑ i ∈ Finset.range (k + 1), schroederCoeff i * schroederCoeff (k - i) := by
  conv_lhs => unfold schroederCoeff
  rw [Finset.sum_attach _ fun j ↦ schroederCoeff j * schroederCoeff (k - j)]

/-- Explicit characterization of `schroederCoeff` across all indices `k : ℕ`. -/
theorem schroederCoeff_def (k : ℕ) :
    schroederCoeff k =
      if k = 0 then 1
      else schroederCoeff (k - 1) +
        ∑ i ∈ Finset.range k, schroederCoeff i * schroederCoeff (k - 1 - i) := by
  rcases k with _ | k <;> simp

/-- Value `c̃(1) = 2` of `schroederCoeff`. -/
theorem schroederCoeff_one : schroederCoeff 1 = 2 := by simp [schroederCoeff_succ]

/-- Value `c̃(2) = 6` of `schroederCoeff`. -/
theorem schroederCoeff_two : schroederCoeff 2 = 6 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, schroederCoeff_succ]
  simp [Finset.sum_range_succ]

/-- Value `c̃(3) = 22` of `schroederCoeff`. -/
theorem schroederCoeff_three : schroederCoeff 3 = 22 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, schroederCoeff_succ]
  simp [Finset.sum_range_succ]

/-- Every large Schröder number `schroederCoeff k` is strictly positive. -/
theorem schroederCoeff_pos (k : ℕ) : 0 < schroederCoeff k := by
  induction k with
  | zero => simp
  | succ n ih => rw [schroederCoeff_succ]; exact Nat.add_pos_left ih _

/-- The perturbation sequence `perturbationCoeff` is pointwise bounded above by the large Schröder
sequence `schroederCoeff`. -/
theorem perturbationCoeff_le_schroederCoeff (k : ℕ) :
    perturbationCoeff k ≤ schroederCoeff k := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · rw [perturbationCoeff_add_two, schroederCoeff_succ]
      refine Nat.add_le_add (ih (m + 1) (Nat.lt_succ_self _)) (Finset.sum_le_sum fun i hi ↦ ?_)
      have hi' : i < m + 2 := Finset.mem_range.mp hi
      exact Nat.mul_le_mul (ih i hi') (ih (m + 1 - i) (by omega))

/-! ### Binomial-sum sequence `hypergeoB` and Gaussian hypergeometric identities -/

/-- Auxiliary binomial-sum sequence
`b(m) = ∑_{k = 0}^m binom(1/2, m - k) binom(m - k, k) 6^{-2k}`. -/
noncomputable def hypergeoB (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    Ring.choose (1 / 2 : ℝ) (m - k) * ((m - k).choose k : ℝ) * (6 : ℝ) ^ (-(2 * (k : ℤ)))

/-- Unfolding identity for `hypergeoB`. -/
theorem hypergeoB_def (m : ℕ) :
    hypergeoB m =
      ∑ k ∈ Finset.range (m + 1),
        Ring.choose (1 / 2 : ℝ) (m - k) * ((m - k).choose k : ℝ) * (6 : ℝ) ^ (-(2 * (k : ℤ))) := by
  rfl

private lemma choose_one_half_eq_descPochhammer_div (n : ℕ) :
    Ring.choose (1 / 2 : ℝ) n =
      (descPochhammer ℝ n).eval (1 / 2 : ℝ) / (n ! : ℝ) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, mul_comm, div_eq_mul_inv]
  congr 1
  rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, descPochhammer_eval_eq_ascPochhammer]

private lemma choose_one_half_succ (n : ℕ) :
    Ring.choose (1 / 2 : ℝ) (n + 1) =
      Ring.choose (1 / 2 : ℝ) n * ((1 / 2 : ℝ) - (n : ℝ)) / ((n : ℝ) + 1) := by
  rw [choose_one_half_eq_descPochhammer_div, choose_one_half_eq_descPochhammer_div,
    descPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma choose_one_half_two : Ring.choose (1 / 2 : ℝ) 2 = -(1 / 8) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, choose_one_half_succ, Ring.choose_one_right]; norm_num

private lemma choose_one_half_three : Ring.choose (1 / 2 : ℝ) 3 = 1 / 16 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, choose_one_half_succ, choose_one_half_two]; norm_num

/-- Value `b(0) = 1` of `hypergeoB`. -/
@[simp, grind =]
theorem hypergeoB_zero : hypergeoB 0 = 1 := by simp [hypergeoB]

/-- Value `b(1) = 1 / 2` of `hypergeoB`. -/
theorem hypergeoB_one : hypergeoB 1 = 1 / 2 := by
  simp [hypergeoB, Finset.sum_range_succ]

/-- Value `b(2) = -1 / 9` of `hypergeoB`. -/
theorem hypergeoB_two : hypergeoB 2 = -1 / 9 := by
  simp only [hypergeoB, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [show 2 - 0 = 2 from rfl, show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl,
    choose_one_half_two, Ring.choose_one_right, Ring.choose_zero_right]
  norm_num

/-- Value `b(3) = 1 / 18` of `hypergeoB`. -/
theorem hypergeoB_three : hypergeoB 3 = 1 / 18 := by
  simp only [hypergeoB, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [show 3 - 0 = 3 from rfl, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
    show 3 - 3 = 0 from rfl, choose_one_half_three, choose_one_half_two,
    Ring.choose_one_right, Ring.choose_zero_right]
  norm_num

private lemma four_pow_mul_ascPochhammer_pair (m k : ℕ) :
    (4 : ℝ) ^ k *
      (ascPochhammer ℝ k).eval ((1 : ℝ) / 2 - (m : ℝ) / 2) *
      (ascPochhammer ℝ k).eval (-(m : ℝ) / 2) =
      (m.descFactorial (2 * k) : ℝ) := by
  rw [← descPochhammer_eval_eq_descFactorial ℝ m (2 * k)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      descPochhammer_succ_eval, descPochhammer_succ_eval]
    have hstep :
        (4 : ℝ) * ((1 : ℝ) / 2 - (m : ℝ) / 2 + (k : ℝ)) * (-(m : ℝ) / 2 + (k : ℝ)) =
          ((m : ℝ) - ((2 * k : ℕ) : ℝ)) * ((m : ℝ) - ((2 * k + 1 : ℕ) : ℝ)) := by
      push_cast; ring
    linear_combination
      ((4 : ℝ) * ((1 : ℝ) / 2 - (m : ℝ) / 2 + (k : ℝ)) * (-(m : ℝ) / 2 + (k : ℝ))) * ih +
        (descPochhammer ℝ (2 * k)).eval (m : ℝ) * hstep

private lemma ascPochhammer_three_halves_sub_ne_zero (m k : ℕ) :
    (ascPochhammer ℝ k).eval ((3 : ℝ) / 2 - (m : ℝ)) ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, -, hj⟩
  have h2 : (2 * (m : ℤ) - 2 * (j : ℤ) : ℝ) = 3 := by push_cast; linarith
  have h3 : 2 * (m : ℤ) - 2 * (j : ℤ) = 3 := by exact_mod_cast h2
  omega

private lemma descPochhammer_one_half_split {m k : ℕ} (hk : k ≤ m) :
    (descPochhammer ℝ m).eval (1 / 2 : ℝ) =
      (descPochhammer ℝ (m - k)).eval (1 / 2 : ℝ) *
        (ascPochhammer ℝ k).eval ((3 : ℝ) / 2 - (m : ℝ)) := by
  have hm : m - k + k = m := Nat.sub_add_cancel hk
  have hmul := congrArg (Polynomial.eval (1 / 2 : ℝ)) (descPochhammer_mul ℝ (m - k) k)
  rw [hm] at hmul
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_natCast] at hmul
  rw [← hmul]
  congr 1
  rw [descPochhammer_eval_eq_ascPochhammer]
  congr 1
  rw [Nat.cast_sub hk]; ring

private lemma sub_factorial_mul_descFactorial_two_mul {m k : ℕ} (hk : k ≤ m) :
    (m - k)! * m.descFactorial (2 * k) = m ! * k ! * (m - k).choose k := by
  by_cases h2k : 2 * k ≤ m
  · have hkm : k ≤ m - k := by omega
    have h1 : (m - k).choose k * k ! * (m - 2 * k)! = (m - k)! := by
      rw [show m - 2 * k = m - k - k by omega]
      exact Nat.choose_mul_factorial_mul_factorial hkm
    have h2 : m.descFactorial (2 * k) * (m - 2 * k)! = m ! := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (2 * k)!]
      exact Nat.choose_mul_factorial_mul_factorial h2k
    calc
      (m - k)! * m.descFactorial (2 * k)
        = ((m - k).choose k * k ! * (m - 2 * k)!) * m.descFactorial (2 * k) := by rw [h1]
      _ = (m - k).choose k * k ! * (m.descFactorial (2 * k) * (m - 2 * k)!) := by ring
      _ = m ! * k ! * (m - k).choose k := by rw [h2]; ring
  · rw [Nat.descFactorial_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega), mul_zero, mul_zero]

/-- Representation of `hypergeoB m` as `binom(1/2, m)` times a terminating Gaussian hypergeometric
series evaluated at `1 / 9`. -/
theorem hypergeoB_eq_choose_ordinaryHypergeometric (m : ℕ) :
    hypergeoB m =
      Ring.choose (1 / 2 : ℝ) m *
        ₂F₁ ((1 : ℝ) / 2 - (m : ℝ) / 2) (-(m : ℝ) / 2) ((3 : ℝ) / 2 - (m : ℝ)) ((1 : ℝ) / 9) := by
  rw [ordinaryHypergeometric_eq_tsum]
  simp only [smul_eq_mul]
  rw [tsum_eq_sum (s := Finset.range (m + 1))]
  · rw [Finset.mul_sum, hypergeoB]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hab :
        (ascPochhammer ℝ k).eval ((1 : ℝ) / 2 - (m : ℝ) / 2) *
          (ascPochhammer ℝ k).eval (-(m : ℝ) / 2) =
          (m.descFactorial (2 * k) : ℝ) / (4 : ℝ) ^ k := by
      rw [eq_div_iff (by positivity)]
      linarith [four_pow_mul_ascPochhammer_pair m k]
    have hfac_nat := congrArg (Nat.cast (R := ℝ)) (sub_factorial_mul_descFactorial_two_mul hkm)
    push_cast at hfac_nat
    have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hk_fac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hmk_fac : ((m - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero
    have hzpow : (6 : ℝ) ^ (-(2 * (k : ℤ))) = 1 / ((4 : ℝ) ^ k * (9 : ℝ) ^ k) := by
      rw [zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        pow_mul, ← mul_pow]
      norm_num
    rw [choose_one_half_eq_descPochhammer_div m, choose_one_half_eq_descPochhammer_div (m - k),
      descPochhammer_one_half_split hkm, hzpow, one_div_pow]
    let P := (descPochhammer ℝ (m - k)).eval (1 / 2 : ℝ)
    let Q := (ascPochhammer ℝ k).eval ((3 : ℝ) / 2 - (m : ℝ))
    have hQ_ne : Q ≠ 0 := ascPochhammer_three_halves_sub_ne_zero m k
    change P / ((m - k)! : ℝ) * (((m - k).choose k : ℝ)) * (1 / ((4 : ℝ) ^ k * (9 : ℝ) ^ k)) =
      (P * Q / (m ! : ℝ)) *
        ((k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval ((1 : ℝ) / 2 - (m : ℝ) / 2) *
          (ascPochhammer ℝ k).eval (-(m : ℝ) / 2) * Q⁻¹ * (1 / (9 : ℝ) ^ k))
    have h_assoc :
        ((k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval ((1 : ℝ) / 2 - (m : ℝ) / 2) *
          (ascPochhammer ℝ k).eval (-(m : ℝ) / 2) * Q⁻¹) =
          (k ! : ℝ)⁻¹ * ((m.descFactorial (2 * k) : ℝ) / (4 : ℝ) ^ k) * Q⁻¹ := by
      rw [← hab]; ring
    rw [h_assoc]
    field_simp
    linear_combination P * hfac_nat.symm
  · intro k hk
    have hlt : m < 2 * k := by rw [Finset.mem_range, not_lt] at hk; omega
    have hp := four_pow_mul_ascPochhammer_pair m k
    rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero] at hp
    have hzero :
        (ascPochhammer ℝ k).eval ((1 : ℝ) / 2 - (m : ℝ) / 2) *
          (ascPochhammer ℝ k).eval (-(m : ℝ) / 2) = 0 :=
      (mul_eq_zero.mp (by linear_combination hp)).resolve_left (by positivity : (4 : ℝ) ^ k ≠ 0)
    linear_combination
      (k ! : ℝ)⁻¹ * ((ascPochhammer ℝ k).eval ((3 : ℝ) / 2 - (m : ℝ)))⁻¹ *
        ((1 : ℝ) / 9) ^ k * hzero

private lemma gamma_three_halves_sub_ne_zero (m : ℕ) :
    Real.Gamma ((3 : ℝ) / 2 - (m : ℝ)) ≠ 0 := by
  refine Real.Gamma_ne_zero fun k hk ↦ ?_
  have h2 : (2 * (m : ℤ) - 2 * (k : ℤ) : ℝ) = 3 := by push_cast; linarith
  have h3 : 2 * (m : ℤ) - 2 * (k : ℤ) = 3 := by exact_mod_cast h2
  omega

private lemma choose_one_half_eq_sqrt_pi_div_gamma (m : ℕ) :
    Ring.choose (1 / 2 : ℝ) m =
      Real.sqrt Real.pi /
        (2 * Real.Gamma ((3 : ℝ) / 2 - (m : ℝ)) * Real.Gamma ((m : ℝ) + 1)) := by
  induction m with
  | zero =>
    simp only [Ring.choose_zero_right, Nat.cast_zero, sub_zero, zero_add, Real.Gamma_one, mul_one]
    rw [show ((3 : ℝ) / 2) = (1 : ℝ) / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp
  | succ m ih =>
    rw [choose_one_half_succ, ih]
    have hne : (1 / 2 : ℝ) - (m : ℝ) ≠ 0 := by
      intro h
      have h2 : (2 * (m : ℤ) : ℝ) = 1 := by push_cast; linarith
      have h3 : 2 * (m : ℤ) = 1 := by exact_mod_cast h2
      omega
    have hsub_eq : (3 : ℝ) / 2 - ((m + 1 : ℕ) : ℝ) = (1 / 2 : ℝ) - (m : ℝ) := by push_cast; ring
    have hG1 :
        Real.Gamma ((3 : ℝ) / 2 - (m : ℝ)) =
          ((1 / 2 : ℝ) - (m : ℝ)) * Real.Gamma ((3 : ℝ) / 2 - ((m + 1 : ℕ) : ℝ)) := by
      conv_lhs => rw [show (3 : ℝ) / 2 - (m : ℝ) = ((3 : ℝ) / 2 - ((m + 1 : ℕ) : ℝ)) + 1 by
        push_cast; ring]
      rw [Real.Gamma_add_one (by rwa [hsub_eq]), hsub_eq]
    have hG2 :
        Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) = ((m : ℝ) + 1) * Real.Gamma ((m : ℝ) + 1) := by
      rw [show (((m + 1 : ℕ) : ℝ) + 1) = ((m : ℝ) + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    have hGm1 : Real.Gamma ((3 : ℝ) / 2 - ((m + 1 : ℕ) : ℝ)) ≠ 0 :=
      gamma_three_halves_sub_ne_zero (m + 1)
    have hGm2 : Real.Gamma ((m : ℝ) + 1) ≠ 0 := by
      rw [Real.Gamma_nat_eq_factorial]; exact Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    let G := Real.Gamma ((3 : ℝ) / 2 - ((m + 1 : ℕ) : ℝ))
    let F := Real.Gamma ((m : ℝ) + 1)
    have hG_ne : G ≠ 0 := hGm1
    have hF_ne : F ≠ 0 := hGm2
    rw [hG1, hG2]
    change Real.sqrt Real.pi / (2 * (((1 / 2 : ℝ) - (m : ℝ)) * G) * F) *
        ((1 / 2 : ℝ) - (m : ℝ)) / ((m : ℝ) + 1) =
      Real.sqrt Real.pi / (2 * G * (((m : ℝ) + 1) * F))
    rw [div_mul_eq_mul_div, div_div,
      show 2 * (((1 / 2 : ℝ) - (m : ℝ)) * G) * F * ((m : ℝ) + 1) =
        (2 * G * (((m : ℝ) + 1) * F)) * ((1 / 2 : ℝ) - (m : ℝ)) by ring,
      mul_div_mul_right _ _ hne]

/-- Representation of `hypergeoB m` in terms of `Real.sqrt Real.pi`, `₂F₁`, and `Real.Gamma`. -/
theorem hypergeoB_eq_gamma_ordinaryHypergeometric (m : ℕ) :
    hypergeoB m =
      Real.sqrt Real.pi *
        ₂F₁ ((1 : ℝ) / 2 - (m : ℝ) / 2) (-(m : ℝ) / 2) ((3 : ℝ) / 2 - (m : ℝ)) ((1 : ℝ) / 9) /
        (2 * Real.Gamma ((3 : ℝ) / 2 - (m : ℝ)) * Real.Gamma ((m : ℝ) + 1)) := by
  rw [hypergeoB_eq_choose_ordinaryHypergeometric, choose_one_half_eq_sqrt_pi_div_gamma,
    div_mul_eq_mul_div]

/-! ### Generating function of `schroederCoeff` and sharp hypergeometric coefficient formula -/

/-- Closed-form hypergeometric expression
`((-1)^m 6^m / 2) * (√π ₂F₁((1 - m)/2, -m/2; 3/2 - m; 1/9) / (2 Γ(3/2 - m) Γ(m + 1)))`. -/
noncomputable def paperLemma23Rhs (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (6 : ℝ) ^ m / 2 *
    (Real.sqrt Real.pi *
      ₂F₁ ((1 - (m : ℝ)) / 2) (-(m : ℝ) / 2) ((3 : ℝ) / 2 - (m : ℝ)) ((1 : ℝ) / 9) /
      (2 * Real.Gamma ((3 : ℝ) / 2 - (m : ℝ)) * Real.Gamma ((m : ℝ) + 1)))

/-- Unfolding identity for `paperLemma23Rhs`. -/
theorem paperLemma23Rhs_def (m : ℕ) :
    paperLemma23Rhs m =
      (-1 : ℝ) ^ m * (6 : ℝ) ^ m / 2 *
        (Real.sqrt Real.pi *
          ₂F₁ ((1 - (m : ℝ)) / 2) (-(m : ℝ) / 2) ((3 : ℝ) / 2 - (m : ℝ)) ((1 : ℝ) / 9) /
          (2 * Real.Gamma ((3 : ℝ) / 2 - (m : ℝ)) * Real.Gamma ((m : ℝ) + 1))) := by
  rfl

/-- `paperLemma23Rhs m` equals `(-1)^m * 6^m / 2 * hypergeoB m` for every `m : ℕ`. -/
theorem paperLemma23Rhs_eq_hypergeoB (m : ℕ) :
    paperLemma23Rhs m = (-1 : ℝ) ^ m * (6 : ℝ) ^ m / 2 * hypergeoB m := by
  rw [paperLemma23Rhs, hypergeoB_eq_gamma_ordinaryHypergeometric,
    show (1 - (m : ℝ)) / 2 = (1 : ℝ) / 2 - (m : ℝ) / 2 by ring]

/-- Explicit evaluation `paperLemma23Rhs 3 = -6`. -/
theorem paperLemma23Rhs_three : paperLemma23Rhs 3 = -6 := by
  rw [paperLemma23Rhs_eq_hypergeoB, hypergeoB_three]; norm_num

/-- Explicit disproof at `m = 3`: `(perturbationCoeff 3 : ℝ) = 10 ≠ -6 = paperLemma23Rhs 3`. -/
theorem perturbationCoeff_three_ne_paperLemma23Rhs :
    (perturbationCoeff 3 : ℝ) ≠ paperLemma23Rhs 3 := by
  rw [perturbationCoeff_three, paperLemma23Rhs_three]; norm_num

/-- Explicit disproof at `m = 3` for `schroederCoeff`: `(schroederCoeff 3 : ℝ) = 22 ≠ -6`. -/
theorem schroederCoeff_three_ne_paperLemma23Rhs :
    (schroederCoeff 3 : ℝ) ≠ paperLemma23Rhs 3 := by
  rw [schroederCoeff_three, paperLemma23Rhs_three]; norm_num

/-- Shifted generating power series `C(x) = ∑_{k = 0}^∞ c̃(k) x^{k + 1}` of the large Schröder
sequence `schroederCoeff`. -/
noncomputable def schroederGenSeries (x : ℝ) : ℝ :=
  ∑' k : ℕ, (schroederCoeff k : ℝ) * x ^ (k + 1)

/-- Unfolding identity for `schroederGenSeries`. -/
theorem schroederGenSeries_def (x : ℝ) :
    schroederGenSeries x = ∑' k : ℕ, (schroederCoeff k : ℝ) * x ^ (k + 1) := by
  rfl

@[simp, grind =]
theorem schroederGenSeries_zero : schroederGenSeries 0 = 0 := by simp [schroederGenSeries]

private lemma quad_discriminant_nonneg {r : ℝ} (hr : r ≤ 3 - 2 * Real.sqrt 2) :
    0 ≤ r ^ 2 - 6 * r + 1 := by
  have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (3 - r) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linarith

private noncomputable def schroederClosedForm (x : ℝ) : ℝ :=
  (1 - x - Real.sqrt (x ^ 2 - 6 * x + 1)) / 2

private lemma schroederClosedForm_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 3 - 2 * Real.sqrt 2) :
    0 ≤ schroederClosedForm r := by
  unfold schroederClosedForm
  have h1r : 0 ≤ 1 - r := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hle : Real.sqrt (r ^ 2 - 6 * r + 1) ≤ 1 - r := by
    rw [← Real.sqrt_sq h1r]; exact Real.sqrt_le_sqrt (by linarith)
  linarith

private lemma schroederClosedForm_fixed_point {r : ℝ} (hr : r ≤ 3 - 2 * Real.sqrt 2) :
    r + r * schroederClosedForm r + (schroederClosedForm r) ^ 2 = schroederClosedForm r := by
  unfold schroederClosedForm
  linear_combination (Real.sq_sqrt (quad_discriminant_nonneg hr)) / 4

private lemma partial_sum_schroeder_step {r : ℝ} (hr0 : 0 ≤ r) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (schroederCoeff k : ℝ) * r ^ (k + 1) ≤
      r + r * (∑ k ∈ Finset.range N, (schroederCoeff k : ℝ) * r ^ (k + 1)) +
        (∑ k ∈ Finset.range N, (schroederCoeff k : ℝ) * r ^ (k + 1)) ^ 2 := by
  let u : ℕ → ℝ := fun k ↦ (schroederCoeff k : ℝ) * r ^ (k + 1)
  have hu_nonneg : ∀ k, 0 ≤ u k := fun k ↦ by dsimp [u]; positivity
  change ∑ k ∈ Finset.range (N + 1), u k ≤
    r + r * (∑ k ∈ Finset.range N, u k) + (∑ k ∈ Finset.range N, u k) ^ 2
  rw [Finset.sum_range_succ']
  have hstep :
      ∑ m ∈ Finset.range N, u (m + 1) =
        r * (∑ m ∈ Finset.range N, u m) +
          ∑ m ∈ Finset.range N, ∑ i ∈ Finset.range (m + 1), u i * u (m - i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp [u]
    rw [schroederCoeff_succ]
    push_cast
    rw [add_mul, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show m + 1 + 1 = (i + 1) + (m - i + 1) by omega, pow_add]; ring
  rw [show u 0 = r by simp [u], hstep]
  suffices hconv :
      (∑ m ∈ Finset.range N, ∑ i ∈ Finset.range (m + 1), u i * u (m - i)) ≤
        (∑ k ∈ Finset.range N, u k) ^ 2 by linarith
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_sigma']
  let emb : (Σ m : ℕ, ℕ) → ℕ × ℕ := fun p ↦ (p.2, p.1 - p.2)
  refine Finset.sum_le_sum_of_injOn emb ?_ ?_ (fun p _ ↦ le_rfl)
    (fun q _ _ ↦ mul_nonneg (hu_nonneg q.1) (hu_nonneg q.2))
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range, emb,
      Prod.mk.injEq] at hp₁ hp₂ heq
    rcases p₁ with ⟨m₁, i₁⟩; rcases p₂ with ⟨m₂, i₂⟩
    dsimp at hp₁ hp₂ heq
    congr <;> omega
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, emb] at hp ⊢
    omega

private lemma partial_sum_schroeder_le_closedForm {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 3 - 2 * Real.sqrt 2) (N : ℕ) :
    ∑ k ∈ Finset.range N, (schroederCoeff k : ℝ) * r ^ (k + 1) ≤ schroederClosedForm r := by
  induction N with
  | zero => simpa using schroederClosedForm_nonneg hr0 hr
  | succ N ih =>
    have h0 : 0 ≤ ∑ k ∈ Finset.range N, (schroederCoeff k : ℝ) * r ^ (k + 1) :=
      Finset.sum_nonneg fun k _ ↦ by positivity
    calc
      ∑ k ∈ Finset.range (N + 1), (schroederCoeff k : ℝ) * r ^ (k + 1)
        ≤ r + r * (∑ k ∈ Finset.range N, (schroederCoeff k : ℝ) * r ^ (k + 1)) +
            (∑ k ∈ Finset.range N, (schroederCoeff k : ℝ) * r ^ (k + 1)) ^ 2 :=
          partial_sum_schroeder_step hr0 N
      _ ≤ r + r * schroederClosedForm r + (schroederClosedForm r) ^ 2 := by gcongr
      _ = schroederClosedForm r := schroederClosedForm_fixed_point hr

private lemma summable_norm_schroederGenSeries_of_le {x : ℝ} (hx : |x| ≤ 3 - 2 * Real.sqrt 2) :
    Summable (fun k : ℕ ↦ ‖(schroederCoeff k : ℝ) * x ^ (k + 1)‖) := by
  have heq :
      (fun k : ℕ ↦ ‖(schroederCoeff k : ℝ) * x ^ (k + 1)‖) =
        fun k : ℕ ↦ (schroederCoeff k : ℝ) * |x| ^ (k + 1) := by
    ext k; rw [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
  rw [heq]
  exact summable_of_sum_range_le (fun k ↦ by positivity)
    (partial_sum_schroeder_le_closedForm (abs_nonneg x) hx)

/-- On the open convergence interval `|x| < 3 - 2 √2`, the generating series `schroederGenSeries x`
satisfies the quadratic equation `C(x)^2 + (x - 1) C(x) + x = 0`. -/
theorem schroederGenSeries_quadratic {x : ℝ} (hx : |x| < 3 - 2 * Real.sqrt 2) :
    (schroederGenSeries x) ^ 2 + (x - 1) * schroederGenSeries x + x = 0 := by
  let u : ℕ → ℝ := fun k ↦ (schroederCoeff k : ℝ) * x ^ (k + 1)
  have hu_norm : Summable (fun k ↦ ‖u k‖) := summable_norm_schroederGenSeries_of_le hx.le
  have hu : Summable u := hu_norm.of_norm
  have hsq :
      (schroederGenSeries x) ^ 2 = ∑' m : ℕ, ∑ i ∈ Finset.range (m + 1), u i * u (m - i) := by
    rw [schroederGenSeries, sq]
    exact tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hu_norm hu_norm
  have hterm : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), u i * u (m - i) = u (m + 1) - x * u m := by
    intro m
    dsimp [u]
    have hrec :
        (∑ i ∈ Finset.range (m + 1), (schroederCoeff i : ℝ) * (schroederCoeff (m - i) : ℝ)) =
          (schroederCoeff (m + 1) : ℝ) - (schroederCoeff m : ℝ) := by
      have hs := congrArg (Nat.cast (R := ℝ)) (schroederCoeff_succ m)
      push_cast at hs; linarith
    calc
      ∑ i ∈ Finset.range (m + 1),
          (schroederCoeff i : ℝ) * x ^ (i + 1) * ((schroederCoeff (m - i) : ℝ) * x ^ (m - i + 1))
        = (∑ i ∈ Finset.range (m + 1),
            (schroederCoeff i : ℝ) * (schroederCoeff (m - i) : ℝ)) * x ^ (m + 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [show m + 2 = (i + 1) + (m - i + 1) by omega, pow_add]; ring
      _ = ((schroederCoeff (m + 1) : ℝ) - (schroederCoeff m : ℝ)) * x ^ (m + 2) := by rw [hrec]
      _ = (schroederCoeff (m + 1) : ℝ) * x ^ (m + 1 + 1) -
            x * ((schroederCoeff m : ℝ) * x ^ (m + 1)) := by ring
  simp_rw [hterm] at hsq
  have hu_shift : Summable (fun m ↦ u (m + 1)) := (summable_nat_add_iff 1).mpr hu
  rw [hu_shift.tsum_sub (hu.mul_left x), tsum_mul_left] at hsq
  have hdef : schroederGenSeries x = ∑' k : ℕ, u k := rfl
  have hsplit : schroederGenSeries x = x + ∑' m : ℕ, u (m + 1) := by
    rw [hdef, hu.tsum_eq_zero_add]; simp [u]
  rw [← hdef] at hsq
  linear_combination hsq - hsplit

/-- Closed-form square-root representation
`schroederGenSeries x = (1 - x - √(x^2 - 6x + 1)) / 2` for `|x| < 3 - 2 √2`. -/
theorem schroederGenSeries_eq_sqrt {x : ℝ} (hx : |x| < 3 - 2 * Real.sqrt 2) :
    schroederGenSeries x = (1 - x - Real.sqrt (x ^ 2 - 6 * x + 1)) / 2 := by
  have hsq_eq : (1 - x - 2 * schroederGenSeries x) ^ 2 = x ^ 2 - 6 * x + 1 := by
    linear_combination 4 * schroederGenSeries_quadratic hx
  have hu_norm := summable_norm_schroederGenSeries_of_le hx.le
  have habs_le : |schroederGenSeries x| ≤ schroederClosedForm |x| := by
    rw [schroederGenSeries, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hu_norm).trans ?_
    have heq :
        (fun k : ℕ ↦ ‖(schroederCoeff k : ℝ) * x ^ (k + 1)‖) =
          fun k : ℕ ↦ (schroederCoeff k : ℝ) * |x| ^ (k + 1) := by
      ext k; rw [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
    rw [heq]
    exact Real.tsum_le_of_sum_range_le (fun k ↦ by positivity)
      (partial_sum_schroeder_le_closedForm (abs_nonneg x) hx.le)
  have hnonneg : 0 ≤ 1 - x - 2 * schroederGenSeries x := by
    have h1 : schroederGenSeries x ≤ |schroederGenSeries x| := le_abs_self _
    have h2 : 2 * schroederClosedForm |x| ≤ 1 - |x| := by
      unfold schroederClosedForm
      linarith [Real.sqrt_nonneg (|x| ^ 2 - 6 * |x| + 1)]
    linarith [le_abs_self x]
  have hsqrt_eq : Real.sqrt (x ^ 2 - 6 * x + 1) = 1 - x - 2 * schroederGenSeries x := by
    rw [← hsq_eq, Real.sqrt_sq hnonneg]
  linarith

private lemma abs_choose_one_half_le_one (n : ℕ) : |Ring.choose (1 / 2 : ℝ) n| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [choose_one_half_succ, abs_div, abs_mul]
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    rw [abs_of_pos hpos, div_le_one hpos]
    have hnum : |(1 / 2 : ℝ) - (n : ℝ)| ≤ (n : ℝ) + 1 :=
      abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],
        by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    calc
      |Ring.choose (1 / 2 : ℝ) n| * |(1 / 2 : ℝ) - (n : ℝ)|
        ≤ 1 * ((n : ℝ) + 1) := by gcongr
      _ = (n : ℝ) + 1 := one_mul _

private lemma sqrt_one_add_eq_tsum_choose {u : ℝ} (hu : |u| < 1) :
    Real.sqrt (1 + u) = ∑' n : ℕ, Ring.choose (1 / 2 : ℝ) n * u ^ n := by
  have hmem : u ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs]
    exact ENNReal.ofReal_lt_one.mpr hu
  have hsum := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ)).hasSum hmem
  rw [zero_add, ← Real.sqrt_eq_rpow] at hsum
  refine hsum.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
  rw [binomialSeries_apply]
  simp [smul_eq_mul]

private def fiberSumEquiv (n : ℕ) : Fin (n + 1) ≃ ((fun q : ℕ × ℕ ↦ q.1 + q.2) ⁻¹' {n}) where
  toFun k := ⟨(n - k.1, k.1), by simp; omega⟩
  invFun p := ⟨p.1.2, by have hp : p.1.1 + p.1.2 = n := p.2; omega⟩
  left_inv k := by ext; simp
  right_inv p := by
    apply Subtype.ext; apply Prod.ext
    · have hp : p.1.1 + p.1.2 = n := p.2; dsimp; omega
    · rfl

private def fiberWeightedEquiv (m : ℕ) :
    Fin (m / 2 + 1) ≃ ((fun q : ℕ × ℕ ↦ q.1 + 2 * q.2) ⁻¹' {m}) where
  toFun k := ⟨(m - 2 * k.1, k.1), by simp; omega⟩
  invFun p := ⟨p.1.2, by have hp : p.1.1 + 2 * p.1.2 = m := p.2; omega⟩
  left_inv k := by ext; simp
  right_inv p := by
    apply Subtype.ext; apply Prod.ext
    · have hp : p.1.1 + 2 * p.1.2 = m := p.2; dsimp; omega
    · rfl

/-- Power-series expansion `√(x^2 - 6x + 1) = ∑_{m = 0}^∞ (-1)^m 6^m b(m) x^m` for `|x| < 1 / 7`. -/
theorem sqrt_quad_eq_tsum_hypergeoB {x : ℝ} (hx : |x| < 1 / 7) :
    Real.sqrt (x ^ 2 - 6 * x + 1) =
      ∑' m : ℕ, (-1 : ℝ) ^ m * (6 : ℝ) ^ m * hypergeoB m * x ^ m := by
  let F : ℕ × ℕ → ℝ := fun p ↦
    Ring.choose (1 / 2 : ℝ) (p.1 + p.2) * ((p.1 + p.2).choose p.2 : ℝ) *
      (-6 : ℝ) ^ p.1 * x ^ (p.1 + 2 * p.2)
  let r : ℝ := |x| ^ 2 + 6 * |x|
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by nlinarith [abs_nonneg x]
  have hF_fiber1_norm :
      ∀ n : ℕ,
        (∑' p : (fun q : ℕ × ℕ ↦ q.1 + q.2) ⁻¹' {n}, ‖F p‖) =
          |Ring.choose (1 / 2 : ℝ) n| * r ^ n := fun n ↦ by
    rw [← (fiberSumEquiv n).tsum_eq, tsum_fintype]
    change (∑ k : Fin (n + 1), ‖F (n - k.1, k.1)‖) = _
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ‖F (n - k, k)‖) (n + 1),
      show r ^ n = ∑ k ∈ Finset.range (n + 1),
        (|x| ^ 2) ^ k * (6 * |x|) ^ (n - k) * (n.choose k : ℝ) from add_pow (|x| ^ 2) (6 * |x|) n,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Real.norm_eq_abs]
    dsimp [F]
    rw [Nat.sub_add_cancel hkn]
    simp only [abs_mul, abs_pow, Nat.abs_cast]
    rw [show |(-6 : ℝ)| = 6 by norm_num, show n - k + 2 * k = 2 * k + (n - k) by omega,
      pow_add, pow_mul, mul_pow]
    ring
  have hF_norm_summable : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    rw [summable_partition (fun p ↦ norm_nonneg (F p))
      (s := fun n : ℕ ↦ (fun q : ℕ × ℕ ↦ q.1 + q.2) ⁻¹' {n})
      (fun p ↦ ⟨p.1 + p.2, rfl, fun n hn ↦ hn.symm⟩)]
    refine ⟨fun n ↦ ?_, ?_⟩
    · let := Fintype.ofEquiv (Fin (n + 1)) (fiberSumEquiv n)
      exact Summable.of_finite
    · simp_rw [hF_fiber1_norm]
      refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
        (summable_geometric_of_lt_one hr0 hr1)
      simpa using mul_le_mul_of_nonneg_right (abs_choose_one_half_le_one n) (pow_nonneg hr0 n)
  have hF_summable : Summable F := hF_norm_summable.of_norm
  have hsum1 := hF_summable.hasSum.tsum_fiberwise (fun q : ℕ × ℕ ↦ q.1 + q.2)
  have hfiber1 :
      ∀ n : ℕ,
        (∑' p : (fun q : ℕ × ℕ ↦ q.1 + q.2) ⁻¹' {n}, F p) =
          Ring.choose (1 / 2 : ℝ) n * (x ^ 2 - 6 * x) ^ n := fun n ↦ by
    rw [← (fiberSumEquiv n).tsum_eq, tsum_fintype]
    change (∑ k : Fin (n + 1), F (n - k.1, k.1)) = _
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ F (n - k, k)) (n + 1),
      show (x ^ 2 - 6 * x) ^ n = ∑ k ∈ Finset.range (n + 1),
        (x ^ 2) ^ k * (-6 * x) ^ (n - k) * (n.choose k : ℝ) by
        rw [sub_eq_add_neg, show -(6 * x) = -6 * x by ring]; exact add_pow (x ^ 2) (-6 * x) n,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp [F]
    rw [Nat.sub_add_cancel hkn, show n - k + 2 * k = 2 * k + (n - k) by omega,
      pow_add, pow_mul, mul_pow]
    ring
  have hsum2 := hF_summable.hasSum.tsum_fiberwise (fun q : ℕ × ℕ ↦ q.1 + 2 * q.2)
  have hfiber2 :
      ∀ m : ℕ,
        (∑' p : (fun q : ℕ × ℕ ↦ q.1 + 2 * q.2) ⁻¹' {m}, F p) =
          (-1 : ℝ) ^ m * (6 : ℝ) ^ m * hypergeoB m * x ^ m := fun m ↦ by
    rw [← (fiberWeightedEquiv m).tsum_eq, tsum_fintype, hypergeoB]
    change (∑ k : Fin (m / 2 + 1), F (m - 2 * k.1, k.1)) = _
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ F (m - 2 * k, k)) (m / 2 + 1)]
    have htrunc :
        ∑ k ∈ Finset.range (m + 1),
            Ring.choose (1 / 2 : ℝ) (m - k) * ((m - k).choose k : ℝ) * (6 : ℝ) ^ (-(2 * (k : ℤ))) =
          ∑ k ∈ Finset.range (m / 2 + 1),
            Ring.choose (1 / 2 : ℝ) (m - k) * ((m - k).choose k : ℝ) *
              (6 : ℝ) ^ (-(2 * (k : ℤ))) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.div_le_self m 2)))
        fun k hk hnot ↦ ?_
      rw [Finset.mem_range] at hk hnot
      simp [Nat.choose_eq_zero_of_lt (by omega : m - k < k)]
    rw [htrunc, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 * k ≤ m := by rw [Finset.mem_range] at hk; omega
    dsimp [F]
    rw [show m - 2 * k + k = m - k by omega, show m - 2 * k + 2 * k = m by omega]
    have hpow :
        (-6 : ℝ) ^ (m - 2 * k) = (-1 : ℝ) ^ m * (6 : ℝ) ^ m * (6 : ℝ) ^ (-(2 * (k : ℤ))) := by
      have hsign : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - 2 * k) := by
        conv_lhs => rw [show m = (m - 2 * k) + 2 * k by omega]
        rw [pow_add, pow_mul]; norm_num
      have hsix : (6 : ℝ) ^ m * (6 : ℝ) ^ (-(2 * (k : ℤ))) = (6 : ℝ) ^ (m - 2 * k) := by
        rw [← zpow_natCast (6 : ℝ) m, ← zpow_natCast (6 : ℝ) (m - 2 * k),
          ← zpow_add₀ (by norm_num)]
        congr 1; omega
      rw [hsign, mul_assoc, hsix, show (-6 : ℝ) = (-1 : ℝ) * 6 by norm_num, mul_pow]
    rw [hpow]; ring
  have hu_lt : |x ^ 2 - 6 * x| < 1 := by
    calc
      |x ^ 2 - 6 * x| = |x ^ 2 + (-6 * x)| := by ring_nf
      _ ≤ |x ^ 2| + |-6 * x| := abs_add_le _ _
      _ = r := by dsimp [r]; rw [abs_pow, abs_mul]; norm_num
      _ < 1 := hr1
  calc
    Real.sqrt (x ^ 2 - 6 * x + 1)
      = Real.sqrt (1 + (x ^ 2 - 6 * x)) := by ring_nf
    _ = ∑' n : ℕ, Ring.choose (1 / 2 : ℝ) n * (x ^ 2 - 6 * x) ^ n :=
        sqrt_one_add_eq_tsum_choose hu_lt
    _ = ∑' p : ℕ × ℕ, F p := by simp_rw [← hfiber1]; exact hsum1.tsum_eq
    _ = ∑' m : ℕ, (-1 : ℝ) ^ m * (6 : ℝ) ^ m * hypergeoB m * x ^ m := by
        simp_rw [← hfiber2]; exact hsum2.tsum_eq.symm

private lemma coeff_eq_zero_of_tsum_pow_eq_zero {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable (fun n ↦ |c n| * r ^ n))
    (hzero : ∀ x : ℝ, 0 < x → x ≤ r → ∑' n : ℕ, c n * x ^ n = 0) (m : ℕ) : c m = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have htail_abs : Summable (fun j : ℕ ↦ |c (j + 1 + m)| * r ^ j) := by
      have hshift : Summable (fun j : ℕ ↦ |c (j + (m + 1))| * r ^ (j + (m + 1))) :=
        (summable_nat_add_iff (m + 1)).mpr hsum
      have hr_ne : r ^ (m + 1) ≠ 0 := pow_ne_zero _ hr.ne'
      convert hshift.mul_right (r ^ (m + 1))⁻¹ using 1
      ext j
      rw [show j + 1 + m = j + (m + 1) by omega, pow_add,
        show |c (j + (m + 1))| * (r ^ j * r ^ (m + 1)) * (r ^ (m + 1))⁻¹ =
          |c (j + (m + 1))| * r ^ j * (r ^ (m + 1) * (r ^ (m + 1))⁻¹) by ring,
        mul_inv_cancel₀ hr_ne, mul_one]
    let M : ℝ := ∑' j : ℕ, |c (j + 1 + m)| * r ^ j
    have hM_nonneg : 0 ≤ M := tsum_nonneg fun j ↦ by positivity
    have hbound : ∀ x : ℝ, 0 < x → x ≤ r → |c m| ≤ x * M := fun x hx0 hxr ↦ by
      have hx_norm : Summable (fun n : ℕ ↦ ‖c n * x ^ n‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0]; gcongr
      have hx_sum : Summable (fun n : ℕ ↦ c n * x ^ n) := hx_norm.of_norm
      have hsplit1 := hx_sum.sum_add_tsum_nat_add m
      rw [hzero x hx0 hxr, Finset.sum_eq_zero fun i hi ↦ by
        rw [ih i (Finset.mem_range.mp hi), zero_mul], zero_add,
        ((summable_nat_add_iff m).mpr hx_sum).tsum_eq_zero_add, zero_add] at hsplit1
      have hshift2_norm : Summable (fun j : ℕ ↦ ‖c (j + 1 + m) * x ^ j‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) htail_abs
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0]; gcongr
      have hfactor :
          (∑' j : ℕ, c (j + 1 + m) * x ^ (j + 1 + m)) =
            x ^ (m + 1) * ∑' j : ℕ, c (j + 1 + m) * x ^ j := by
        rw [← tsum_mul_left]
        exact tsum_congr fun j ↦ by rw [show j + 1 + m = (m + 1) + j by omega, pow_add]; ring
      rw [hfactor] at hsplit1
      have hcm_eq : c m = -(x * ∑' j : ℕ, c (j + 1 + m) * x ^ j) := by
        have hmul : x ^ m * (c m + x * ∑' j : ℕ, c (j + 1 + m) * x ^ j) = 0 := by
          rw [pow_succ] at hsplit1; linear_combination hsplit1
        linarith [(mul_eq_zero.mp hmul).resolve_left (pow_ne_zero m hx0.ne')]
      rw [hcm_eq, abs_neg, abs_mul, abs_of_pos hx0]
      gcongr
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hshift2_norm).trans
        (hshift2_norm.tsum_le_tsum (fun j ↦ ?_) htail_abs)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0]; gcongr
    by_contra hne
    have hpos : 0 < |c m| := abs_pos.mpr hne
    let x₀ : ℝ := min r (|c m| / (2 * (M + 1)))
    have hx₀_M : x₀ * M < |c m| := by
      have hle2 : x₀ ≤ |c m| / (2 * (M + 1)) := min_le_right _ _
      calc
        x₀ * M ≤ (|c m| / (2 * (M + 1))) * M := by gcongr
        _ < (|c m| / (2 * (M + 1))) * (2 * (M + 1)) := by gcongr; linarith
        _ = |c m| := div_mul_cancel₀ _ (by positivity)
    exact (hbound x₀ (lt_min hr (by positivity)) (min_le_left _ _)).not_gt hx₀_M

private lemma hypergeoB_abs_le_sum (m : ℕ) :
    |(-1 : ℝ) ^ m * (6 : ℝ) ^ m * hypergeoB m| ≤ (7 : ℝ) ^ m := by
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    show |(6 : ℝ)| = 6 by norm_num, hypergeoB]
  have habs_sum :
      |∑ k ∈ Finset.range (m + 1),
          Ring.choose (1 / 2 : ℝ) (m - k) * ((m - k).choose k : ℝ) * (6 : ℝ) ^ (-(2 * (k : ℤ)))| ≤
        ∑ k ∈ Finset.range (m + 1),
          |Ring.choose (1 / 2 : ℝ) (m - k) * ((m - k).choose k : ℝ) *
            (6 : ℝ) ^ (-(2 * (k : ℤ)))| :=
    Finset.abs_sum_le_sum_abs _ _
  refine (mul_le_mul_of_nonneg_left habs_sum (by positivity)).trans ?_
  have h7 : (7 : ℝ) ^ m = ∑ k ∈ Finset.range (m + 1),
      (1 : ℝ) ^ k * (6 : ℝ) ^ (m - k) * (m.choose k : ℝ) := by
    rw [show (7 : ℝ) = 1 + 6 by norm_num]
    exact add_pow (1 : ℝ) (6 : ℝ) m
  rw [Finset.mul_sum, h7]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [abs_mul, abs_mul, Nat.abs_cast]
  by_cases h2k : 2 * k ≤ m
  · have hchoose_le : (m - k).choose k ≤ m.choose k := Nat.choose_le_choose k (by omega)
    have hpow : (6 : ℝ) ^ m * |(6 : ℝ) ^ (-(2 * (k : ℤ)))| ≤ (6 : ℝ) ^ (m - k) := by
      rw [abs_of_pos (by positivity), ← zpow_natCast (6 : ℝ) m, ← zpow_add₀ (by norm_num),
        ← zpow_natCast (6 : ℝ) (m - k)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    calc
      (6 : ℝ) ^ m *
          (|Ring.choose (1 / 2 : ℝ) (m - k)| * ((m - k).choose k : ℝ) *
            |(6 : ℝ) ^ (-(2 * (k : ℤ)))|)
        = |Ring.choose (1 / 2 : ℝ) (m - k)| * ((m - k).choose k : ℝ) *
            ((6 : ℝ) ^ m * |(6 : ℝ) ^ (-(2 * (k : ℤ)))|) := by ring
      _ ≤ 1 * (m.choose k : ℝ) * (6 : ℝ) ^ (m - k) := by
          gcongr; exact abs_choose_one_half_le_one (m - k)
      _ = (1 : ℝ) ^ k * (6 : ℝ) ^ (m - k) * (m.choose k : ℝ) := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : m - k < k), Nat.cast_zero, mul_zero, zero_mul,
      mul_zero]
    positivity

/-- Sharp repaired hypergeometric identity in terms of `hypergeoB`:
for all `m ≥ 2`, `schroederCoeff (m - 1) = -((-1)^m * 6^m / 2 * hypergeoB m)`. -/
theorem schroederCoeff_pred_eq_neg_hypergeoB {m : ℕ} (hm : 2 ≤ m) :
    (schroederCoeff (m - 1) : ℝ) = -((-1 : ℝ) ^ m * (6 : ℝ) ^ m / 2 * hypergeoB m) := by
  let a : ℕ → ℝ := fun n ↦
    match n with
    | 0 => 1
    | 1 => -3
    | k + 2 => -2 * (schroederCoeff (k + 1) : ℝ)
  let d : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * (6 : ℝ) ^ n * hypergeoB n
  let r : ℝ := 1 / 8
  have hr_pos : 0 < r := by dsimp [r]; norm_num
  have hr_nonneg : 0 ≤ r := hr_pos.le
  have hr_lt_7 : r < 1 / 7 := by dsimp [r]; norm_num
  have hr_lt_rad : r < 3 - 2 * Real.sqrt 2 := by
    dsimp [r]
    have hsq : (2 * Real.sqrt 2) ^ 2 < (23 / 8 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq]
  have ha_abs : Summable (fun n : ℕ ↦ |a n| * r ^ n) := by
    rw [← summable_nat_add_iff 2]
    have hdom := summable_norm_schroederGenSeries_of_le (x := r)
      (by rw [abs_of_pos hr_pos]; exact hr_lt_rad.le)
    convert ((summable_nat_add_iff 1).mpr hdom).mul_left 2 using 1
    ext k
    change |-2 * (schroederCoeff (k + 1) : ℝ)| * r ^ (k + 2) =
      2 * ‖(schroederCoeff (k + 1) : ℝ) * r ^ (k + 1 + 1)‖
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast, abs_of_pos hr_pos,
      show |(-2 : ℝ)| = 2 by norm_num]
    ring
  have hd_abs : Summable (fun n : ℕ ↦ |d n| * r ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (r := 7 * r) (by dsimp [r]; norm_num) (by dsimp [r]; norm_num))
    calc
      |d n| * r ^ n ≤ (7 : ℝ) ^ n * r ^ n :=
        mul_le_mul_of_nonneg_right (hypergeoB_abs_le_sum n) (pow_nonneg hr_nonneg n)
      _ = (7 * r) ^ n := (mul_pow 7 r n).symm
  have hc_abs : Summable (fun n : ℕ ↦ |a n - d n| * r ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (ha_abs.add hd_abs)
    calc
      |a n - d n| * r ^ n ≤ (|a n| + |d n|) * r ^ n :=
        mul_le_mul_of_nonneg_right (abs_sub (a n) (d n)) (pow_nonneg hr_nonneg n)
      _ = |a n| * r ^ n + |d n| * r ^ n := add_mul _ _ _
  have h_eq_on : ∀ x : ℝ, 0 < x → x ≤ r → ∑' n : ℕ, (a n - d n) * x ^ n = 0 := by
    intro x hx0 hxr
    have hx_abs : |x| = x := abs_of_pos hx0
    have hxa : Summable (fun n : ℕ ↦ a n * x ^ n) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ha_abs)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, hx_abs]; gcongr
    have hxd : Summable (fun n : ℕ ↦ d n * x ^ n) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hd_abs)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, hx_abs]; gcongr
    have ha_sum : ∑' n : ℕ, a n * x ^ n = Real.sqrt (x ^ 2 - 6 * x + 1) := by
      have h1 := hxa.sum_add_tsum_nat_add 2
      have hinit : ∑ i ∈ Finset.range 2, a i * x ^ i = 1 - 3 * x := by
        simp [Finset.sum_range_succ, a]; ring
      have hgen := (summable_norm_schroederGenSeries_of_le (x := x)
        (by rw [hx_abs]; exact (hxr.trans_lt hr_lt_rad).le)).of_norm
      have hgen_split := hgen.sum_add_tsum_nat_add 1
      have hgen_init : ∑ i ∈ Finset.range 1, (schroederCoeff i : ℝ) * x ^ (i + 1) = x := by simp
      have htail :
          (∑' k : ℕ, a (k + 2) * x ^ (k + 2)) =
            -2 * ∑' k : ℕ, (schroederCoeff (k + 1) : ℝ) * x ^ (k + 1 + 1) := by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by dsimp [a]; ring
      have hC := schroederGenSeries_eq_sqrt (x := x) (by rw [hx_abs]; exact hxr.trans_lt hr_lt_rad)
      rw [schroederGenSeries] at hC
      linarith
    have hd_sum : ∑' n : ℕ, d n * x ^ n = Real.sqrt (x ^ 2 - 6 * x + 1) :=
      (sqrt_quad_eq_tsum_hypergeoB (x := x) (by rw [hx_abs]; exact hxr.trans_lt hr_lt_7)).symm
    simp_rw [sub_mul]
    rw [hxa.tsum_sub hxd, ha_sum, hd_sum, sub_self]
  have hzero := coeff_eq_zero_of_tsum_pow_eq_zero hr_pos hc_abs h_eq_on m
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  change -2 * (schroederCoeff (k + 1) : ℝ) -
    (-1 : ℝ) ^ (k + 2) * (6 : ℝ) ^ (k + 2) * hypergeoB (k + 2) = 0 at hzero
  rw [show k + 2 - 1 = k + 1 by omega]
  linarith

/-- Sharp repaired hypergeometric coefficient identity for all `m ≥ 2`:
`schroederCoeff (m - 1) = -paperLemma23Rhs m`. -/
theorem schroederCoeff_pred_eq_neg_paperLemma23Rhs {m : ℕ} (hm : 2 ≤ m) :
    (schroederCoeff (m - 1) : ℝ) = -paperLemma23Rhs m := by
  rw [paperLemma23Rhs_eq_hypergeoB, schroederCoeff_pred_eq_neg_hypergeoB hm]

/-- Specialization of `schroederCoeff_pred_eq_neg_paperLemma23Rhs` to `m ≥ 3`. -/
theorem schroederCoeff_pred_eq_neg_paperLemma23Rhs_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    (schroederCoeff (m - 1) : ℝ) = -paperLemma23Rhs m :=
  schroederCoeff_pred_eq_neg_paperLemma23Rhs (by omega)

/-! ### Reciprocal Gamma-function limits -/

/-- Real-variable limit `lim_{x → +∞} Γ(3/2 - x)⁻¹ Γ(x + 1)⁻¹ = 0` established via Euler's
reflection formula `Real.Gamma_mul_Gamma_one_sub`. -/
theorem tendsto_gamma_three_halves_sub_inv_mul_gamma_add_one_inv_real :
    Filter.Tendsto
      (fun x : ℝ ↦ (Real.Gamma ((3 : ℝ) / 2 - x))⁻¹ * (Real.Gamma (x + 1))⁻¹)
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun x : ℝ ↦ (Real.pi)⁻¹ * x⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (Real.pi)⁻¹
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop (5 / 2 : ℝ)] with x hx
  rw [Real.norm_eq_abs]
  by_cases hG : Real.Gamma ((3 : ℝ) / 2 - x) = 0
  · rw [hG, inv_zero, zero_mul, abs_zero]; positivity
  · have hrefl := Real.Gamma_mul_Gamma_one_sub (x - 1 / 2)
    rw [show 1 - (x - 1 / 2) = (3 : ℝ) / 2 - x by ring] at hrefl
    have hGx_half_pos : 0 < Real.Gamma (x - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hsin_ne : Real.sin (Real.pi * (x - 1 / 2)) ≠ 0 := fun hsin ↦ by
      rw [hsin, div_zero] at hrefl; exact mul_ne_zero hGx_half_pos.ne' hG hrefl
    have hinv :
        (Real.Gamma ((3 : ℝ) / 2 - x))⁻¹ =
          Real.Gamma (x - 1 / 2) * Real.sin (Real.pi * (x - 1 / 2)) / Real.pi := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [eq_div_iff hsin_ne] at hrefl
      rw [inv_eq_of_mul_eq_one_right]
      rw [mul_div_assoc', div_eq_one_iff_eq hpi]
      linear_combination hrefl
    have hGx_pos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos (by linarith)
    have hmono : Real.Gamma (x - 1 / 2) ≤ Real.Gamma x :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr (by linarith))
        (Set.mem_Ici.mpr (by linarith)) (by linarith)
    rw [hinv, Real.Gamma_add_one (by linarith), abs_mul, abs_div, abs_mul,
      abs_of_pos hGx_half_pos, abs_of_pos Real.pi_pos, abs_inv, abs_mul,
      abs_of_pos (by linarith : 0 < x), abs_of_pos hGx_pos]
    calc
      Real.Gamma (x - 1 / 2) * |Real.sin (Real.pi * (x - 1 / 2))| / Real.pi *
          (x * Real.Gamma x)⁻¹
        ≤ Real.Gamma x * 1 / Real.pi * (x * Real.Gamma x)⁻¹ := by
          gcongr; exact Real.abs_sin_le_one _
      _ = (Real.pi)⁻¹ * x⁻¹ := by
          have hGx_ne : Real.Gamma x ≠ 0 := hGx_pos.ne'
          have hx_ne : x ≠ 0 := by linarith
          have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp

/-- Sequential limit `lim_{m → ∞} Γ(3/2 - m)⁻¹ Γ(m + 1)⁻¹ = 0` along `m : ℕ`. -/
theorem tendsto_gamma_three_halves_sub_inv_mul_gamma_add_one_inv :
    Filter.Tendsto
      (fun m : ℕ ↦ (Real.Gamma ((3 : ℝ) / 2 - (m : ℝ)))⁻¹ * (Real.Gamma ((m : ℝ) + 1))⁻¹)
      Filter.atTop (nhds 0) :=
  tendsto_gamma_three_halves_sub_inv_mul_gamma_add_one_inv_real.comp tendsto_natCast_atTop_atTop

/-- Real-variable limit `lim_{x → +∞} Γ(1 - x/2)⁻¹ Γ(3/2 - x/2)⁻¹ Γ(x + 1)⁻¹ = 0` proved via
Legendre's duplication formula `Real.Gamma_mul_Gamma_add_half` and Euler's reflection formula
`Real.Gamma_mul_Gamma_one_sub`. -/
theorem tendsto_gamma_one_sub_half_inv_mul_three_halves_sub_half_inv_real :
    Filter.Tendsto
      (fun x : ℝ ↦
        (Real.Gamma (1 - x / 2))⁻¹ * (Real.Gamma (3 / 2 - x / 2))⁻¹ * (Real.Gamma (x + 1))⁻¹)
      Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  rw [Real.norm_eq_abs]
  by_cases hprod : Real.Gamma (1 - x / 2) * Real.Gamma (3 / 2 - x / 2) = 0
  · rcases mul_eq_zero.mp hprod with h1 | h2
    · rw [h1, inv_zero, zero_mul, zero_mul, abs_zero]; positivity
    · rw [h2, inv_zero, mul_zero, zero_mul, abs_zero]; positivity
  · have hdup := Real.Gamma_mul_Gamma_add_half (1 - x / 2)
    rw [show 1 - x / 2 + 1 / 2 = 3 / 2 - x / 2 by ring,
      show 2 * (1 - x / 2) = 2 - x by ring, show 1 - (2 - x) = x - 1 by ring] at hdup
    have hpow_pos : 0 < (2 : ℝ) ^ (x - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hG2x_ne : Real.Gamma (2 - x) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, zero_mul] at hdup; exact hprod hdup
    have hrefl := Real.Gamma_mul_Gamma_one_sub (x - 1)
    rw [show 1 - (x - 1) = 2 - x by ring] at hrefl
    have hGx_sub_pos : 0 < Real.Gamma (x - 1) := Real.Gamma_pos_of_pos (by linarith)
    have hsin_ne : Real.sin (Real.pi * (x - 1)) ≠ 0 := fun hsin ↦ by
      rw [hsin, div_zero] at hrefl; exact mul_ne_zero hGx_sub_pos.ne' hG2x_ne hrefl
    have hG2x_inv :
        (Real.Gamma (2 - x))⁻¹ =
          Real.Gamma (x - 1) * Real.sin (Real.pi * (x - 1)) / Real.pi := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [eq_div_iff hsin_ne] at hrefl
      rw [inv_eq_of_mul_eq_one_right]
      rw [mul_div_assoc', div_eq_one_iff_eq hpi]
      linear_combination hrefl
    have hGx1 : Real.Gamma (x + 1) = x * (x - 1) * Real.Gamma (x - 1) := by
      rw [Real.Gamma_add_one (by linarith), show x = (x - 1) + 1 by ring,
        Real.Gamma_add_one (by linarith)]
      ring_nf
    have hclosed :
        (Real.Gamma (1 - x / 2))⁻¹ * (Real.Gamma (3 / 2 - x / 2))⁻¹ * (Real.Gamma (x + 1))⁻¹ =
          Real.sin (Real.pi * (x - 1)) /
            (Real.pi * Real.sqrt Real.pi * (2 : ℝ) ^ (x - 1) * x * (x - 1)) := by
      rw [← mul_inv, hdup, mul_inv, mul_inv, hG2x_inv, hGx1]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := hsqrt_pos.ne'
      have hpow_ne : (2 : ℝ) ^ (x - 1) ≠ 0 := hpow_pos.ne'
      have hx_ne : x ≠ 0 := by linarith
      have hx1_ne : x - 1 ≠ 0 := by linarith
      have hGx_ne : Real.Gamma (x - 1) ≠ 0 := hGx_sub_pos.ne'
      field_simp
    rw [hclosed, abs_div]
    have hden_ge : x ≤ Real.pi * Real.sqrt Real.pi * (2 : ℝ) ^ (x - 1) * x * (x - 1) := by
      have hpi_gt : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
      have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt Real.pi := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hpi_gt
      have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (x - 1) :=
        Real.one_le_rpow (by norm_num) (by linarith)
      have hc_ge : (1 : ℝ) ≤ Real.pi * Real.sqrt Real.pi * (2 : ℝ) ^ (x - 1) * (x - 1) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le hpi_gt hsqrt_ge) hpow_ge)
          (by linarith)
      nlinarith
    have hden_pos : 0 < Real.pi * Real.sqrt Real.pi * (2 : ℝ) ^ (x - 1) * x * (x - 1) := by
      linarith
    rw [abs_of_pos hden_pos]
    exact (div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by linarith) hden_ge).trans_eq
      (one_div x)

/-- Sequential limit `lim_{m → ∞} Γ(1 - m/2)⁻¹ Γ(3/2 - m/2)⁻¹ Γ(m + 1)⁻¹ = 0` along `m : ℕ`. -/
theorem tendsto_gamma_one_sub_half_inv_mul_three_halves_sub_half_inv :
    Filter.Tendsto
      (fun m : ℕ ↦
        (Real.Gamma (1 - (m : ℝ) / 2))⁻¹ * (Real.Gamma ((3 : ℝ) / 2 - (m : ℝ) / 2))⁻¹ *
          (Real.Gamma ((m : ℝ) + 1))⁻¹)
      Filter.atTop (nhds 0) :=
  tendsto_gamma_one_sub_half_inv_mul_three_halves_sub_half_inv_real.comp tendsto_natCast_atTop_atTop

/-! ### Exponential coefficient bounds, vanishing of `hypergeoB`, and summability API -/

/-- Partial-sum upper bound at the rational evaluation point `x = 6 / 35`, where
`1 - 6 (6 / 35) + (6 / 35)^2 = (1 / 35)^2`. -/
theorem sum_schroederCoeff_six_div_thirtyFive_le (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (schroederCoeff k : ℝ) * (6 / 35 : ℝ) ^ (k + 1) ≤ 2 / 5 := by
  have hle : (6 / 35 : ℝ) ≤ 3 - 2 * Real.sqrt 2 := by
    have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (99 / 35 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith [le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq]
  have hclosed : schroederClosedForm (6 / 35 : ℝ) = 2 / 5 := by
    unfold schroederClosedForm
    rw [show (6 / 35 : ℝ) ^ 2 - 6 * (6 / 35 : ℝ) + 1 = (1 / 35 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  exact (partial_sum_schroeder_le_closedForm (by norm_num) hle (N + 1)).trans_eq hclosed

/-- Exponential upper bound `schroederCoeff k ≤ (2 / 5) * (35 / 6)^{k + 1}` for all `k : ℕ`. -/
theorem schroederCoeff_le_pow (k : ℕ) :
    (schroederCoeff k : ℝ) ≤ (2 / 5 : ℝ) * (35 / 6 : ℝ) ^ (k + 1) := by
  have hterm : (schroederCoeff k : ℝ) * (6 / 35 : ℝ) ^ (k + 1) ≤ 2 / 5 :=
    (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (sum_schroederCoeff_six_div_thirtyFive_le k)
  calc
    (schroederCoeff k : ℝ)
      = ((schroederCoeff k : ℝ) * (6 / 35 : ℝ) ^ (k + 1)) * (35 / 6 : ℝ) ^ (k + 1) := by
        rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ (2 / 5 : ℝ) * (35 / 6 : ℝ) ^ (k + 1) := by gcongr

/-- Asymptotic vanishing `lim_{m → ∞} |hypergeoB m| = 0`. -/
theorem tendsto_abs_hypergeoB_zero :
    Filter.Tendsto (fun m : ℕ ↦ |hypergeoB m|) Filter.atTop (nhds 0) := by
  have hlim :
      Filter.Tendsto (fun m : ℕ ↦ (4 / 5 : ℝ) * (35 / 36 : ℝ) ^ m) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (35 / 36 : ℝ) < 1)).const_mul (4 / 5 : ℝ)
  refine squeeze_zero' (Filter.Eventually.of_forall fun m ↦ abs_nonneg _) ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  have hrel := congrArg abs (schroederCoeff_pred_eq_neg_hypergeoB hm)
  rw [Nat.abs_cast, abs_neg, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_pow, show |(6 : ℝ)| = 6 by norm_num, show |(2 : ℝ)| = 2 by norm_num] at hrel
  have h6_pos : 0 < (6 : ℝ) ^ m := by positivity
  have habs_eq : |hypergeoB m| = 2 * (schroederCoeff (m - 1) : ℝ) / (6 : ℝ) ^ m := by
    field_simp at hrel ⊢; linarith
  have hle := schroederCoeff_le_pow (m - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hle
  rw [habs_eq]
  calc
    2 * (schroederCoeff (m - 1) : ℝ) / (6 : ℝ) ^ m
      ≤ 2 * ((2 / 5 : ℝ) * (35 / 6 : ℝ) ^ m) / (6 : ℝ) ^ m := by gcongr
    _ = (4 / 5 : ℝ) * (35 / 36 : ℝ) ^ m := by
        rw [div_pow, div_pow, show (2 : ℝ) * ((2 / 5 : ℝ) * ((35 : ℝ) ^ m / (6 : ℝ) ^ m)) =
          ((4 / 5 : ℝ) * (35 : ℝ) ^ m) / (6 : ℝ) ^ m by ring,
          div_div, ← mul_pow, show (6 : ℝ) * 6 = 36 by norm_num]
        ring

/-- Asymptotic vanishing `lim_{m → ∞} hypergeoB m = 0`. -/
theorem tendsto_hypergeoB_zero : Filter.Tendsto hypergeoB Filter.atTop (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr tendsto_abs_hypergeoB_zero

/-- Summability of `∑_k schroederCoeff k * r^k` for `|r| ≤ 6 / 35`. -/
theorem summable_schroederCoeff_mul_pow {r : ℝ} (hr : |r| ≤ 6 / 35) :
    Summable (fun k : ℕ ↦ (schroederCoeff k : ℝ) * r ^ k) := by
  have htop : Summable (fun k : ℕ ↦ (schroederCoeff k : ℝ) * (6 / 35 : ℝ) ^ k) := by
    refine summable_of_sum_range_le (c := (7 / 3 : ℝ)) (fun k ↦ by positivity) fun N ↦ ?_
    rcases N with _ | N
    · norm_num
    · have h := sum_schroederCoeff_six_div_thirtyFive_le N
      have hmul :
          (6 / 35 : ℝ) * ∑ k ∈ Finset.range (N + 1), (schroederCoeff k : ℝ) * (6 / 35 : ℝ) ^ k =
            ∑ k ∈ Finset.range (N + 1), (schroederCoeff k : ℝ) * (6 / 35 : ℝ) ^ (k + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) htop)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]; gcongr

/-- Summability of `∑_k perturbationCoeff k * r^k` for `|r| ≤ 1 / 6`. -/
theorem summable_perturbationCoeff_mul_pow {r : ℝ} (hr : |r| ≤ 1 / 6) :
    Summable (fun k : ℕ ↦ (perturbationCoeff k : ℝ) * r ^ k) := by
  have habs : Summable (fun k : ℕ ↦ (schroederCoeff k : ℝ) * |r| ^ k) :=
    summable_schroederCoeff_mul_pow (by rw [abs_abs]; linarith)
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) habs)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
  gcongr; exact_mod_cast perturbationCoeff_le_schroederCoeff k

/-- Exact evaluation `∑_{k = 0}^∞ schroederCoeff k * (1 / 6)^k = 2`. -/
theorem tsum_schroederCoeff_one_sixth :
    ∑' k : ℕ, (schroederCoeff k : ℝ) * (1 / 6 : ℝ) ^ k = 2 := by
  have hrad : |(1 / 6 : ℝ)| < 3 - 2 * Real.sqrt 2 := by
    rw [abs_of_pos (by norm_num)]
    have hsq : (2 * Real.sqrt 2) ^ 2 < (17 / 6 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq]
  have hgen := schroederGenSeries_eq_sqrt hrad
  rw [show (1 / 6 : ℝ) ^ 2 - 6 * (1 / 6 : ℝ) + 1 = (1 / 6 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at hgen
  have hfactor :
      schroederGenSeries (1 / 6 : ℝ) =
        (1 / 6 : ℝ) * ∑' k : ℕ, (schroederCoeff k : ℝ) * (1 / 6 : ℝ) ^ k := by
    rw [schroederGenSeries, ← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
  linarith

private lemma tsum_schroederCoeff_succ_one_sixth :
    ∑' k : ℕ, (schroederCoeff (k + 1) : ℝ) * (1 / 6 : ℝ) ^ (k + 1) = 1 := by
  have hsplit := (summable_schroederCoeff_mul_pow (r := 1 / 6) (by norm_num)).tsum_eq_zero_add
  rw [tsum_schroederCoeff_one_sixth] at hsplit
  simp only [schroederCoeff_zero, Nat.cast_one, pow_zero, mul_one] at hsplit
  linarith

/-- Sharp base-`6` exponential bound `schroederCoeff k ≤ 6^k` for all `k : ℕ`. -/
theorem schroederCoeff_le_six_pow (k : ℕ) : (schroederCoeff k : ℝ) ≤ (6 : ℝ) ^ k := by
  rcases k with _ | k
  · simp
  · have hsum : Summable (fun j : ℕ ↦ (schroederCoeff (j + 1) : ℝ) * (1 / 6 : ℝ) ^ (j + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_schroederCoeff_mul_pow (by norm_num))
    have hle : (schroederCoeff (k + 1) : ℝ) * (1 / 6 : ℝ) ^ (k + 1) ≤ 1 :=
      (hsum.le_tsum k fun j _ ↦ by positivity).trans_eq tsum_schroederCoeff_succ_one_sixth
    calc
      (schroederCoeff (k + 1) : ℝ)
        = ((schroederCoeff (k + 1) : ℝ) * (1 / 6 : ℝ) ^ (k + 1)) * (6 : ℝ) ^ (k + 1) := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ 1 * (6 : ℝ) ^ (k + 1) := by gcongr
      _ = (6 : ℝ) ^ (k + 1) := one_mul _

/-- Exponential bound `perturbationCoeff k ≤ 6^k` for all `k : ℕ`. -/
theorem perturbationCoeff_le_six_pow (k : ℕ) : (perturbationCoeff k : ℝ) ≤ (6 : ℝ) ^ k :=
  (Nat.cast_le.mpr (perturbationCoeff_le_schroederCoeff k)).trans (schroederCoeff_le_six_pow k)

/-- Upper bound `∑_{k = 0}^∞ perturbationCoeff k * r^k ≤ 2` for `0 ≤ r ≤ 1 / 6`. -/
theorem tsum_perturbationCoeff_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 6) :
    ∑' k : ℕ, (perturbationCoeff k : ℝ) * r ^ k ≤ 2 := by
  have hp := summable_perturbationCoeff_mul_pow (by rw [abs_of_nonneg hr0]; exact hr)
  have hs := summable_schroederCoeff_mul_pow (r := 1 / 6) (by norm_num)
  rw [← tsum_schroederCoeff_one_sixth]
  refine hp.tsum_le_tsum (fun k ↦ ?_) hs
  gcongr; exact_mod_cast perturbationCoeff_le_schroederCoeff k

private lemma tsum_perturbationCoeff_succ_one_sixth_le :
    ∑' k : ℕ, (perturbationCoeff (k + 1) : ℝ) * (1 / 6 : ℝ) ^ (k + 1) ≤ 5 / 6 := by
  have hp : Summable (fun k : ℕ ↦ (perturbationCoeff (k + 1) : ℝ) * (1 / 6 : ℝ) ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_perturbationCoeff_mul_pow (by norm_num))
  have hs : Summable (fun k : ℕ ↦ (schroederCoeff (k + 1) : ℝ) * (1 / 6 : ℝ) ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_schroederCoeff_mul_pow (by norm_num))
  have hp_split := hp.tsum_eq_zero_add
  have hs_split := hs.tsum_eq_zero_add
  rw [tsum_schroederCoeff_succ_one_sixth] at hs_split
  simp only [zero_add, perturbationCoeff_one, schroederCoeff_one, Nat.cast_one, Nat.cast_ofNat,
    pow_one, one_mul] at hp_split hs_split
  have htail :
      (∑' k : ℕ, (perturbationCoeff (k + 1 + 1) : ℝ) * (1 / 6 : ℝ) ^ (k + 1 + 1)) ≤
        ∑' k : ℕ, (schroederCoeff (k + 1 + 1) : ℝ) * (1 / 6 : ℝ) ^ (k + 1 + 1) := by
    refine ((summable_nat_add_iff 1).mpr hp).tsum_le_tsum (fun k ↦ ?_)
      ((summable_nat_add_iff 1).mpr hs)
    gcongr; exact_mod_cast perturbationCoeff_le_schroederCoeff (k + 2)
  linarith

/-- Strict bound `∑_{k = 0}^∞ perturbationCoeff (k + 1) * r^{k + 1} < 1` for `0 ≤ r ≤ 1 / 6`. -/
theorem tsum_perturbationCoeff_succ_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 6) :
    ∑' k : ℕ, (perturbationCoeff (k + 1) : ℝ) * r ^ (k + 1) < 1 := by
  have hp : Summable (fun k : ℕ ↦ (perturbationCoeff (k + 1) : ℝ) * r ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr
      (summable_perturbationCoeff_mul_pow (by rw [abs_of_nonneg hr0]; exact hr))
  have hp6 : Summable (fun k : ℕ ↦ (perturbationCoeff (k + 1) : ℝ) * (1 / 6 : ℝ) ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_perturbationCoeff_mul_pow (by norm_num))
  have hle := hp.tsum_le_tsum (fun k ↦ by gcongr) hp6
  linarith [tsum_perturbationCoeff_succ_one_sixth_le]

/-- Linear tail bound `∑_{k = 0}^∞ perturbationCoeff (k + 1) * r^{k + 1} ≤ 6 r` for
`0 ≤ r ≤ 1 / 6`. -/
theorem tsum_perturbationCoeff_succ_le_six_mul {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 6) :
    ∑' k : ℕ, (perturbationCoeff (k + 1) : ℝ) * r ^ (k + 1) ≤ 6 * r := by
  have hp : Summable (fun k : ℕ ↦ (perturbationCoeff (k + 1) : ℝ) * r ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr
      (summable_perturbationCoeff_mul_pow (by rw [abs_of_nonneg hr0]; exact hr))
  have hp6 : Summable (fun k : ℕ ↦ (perturbationCoeff (k + 1) : ℝ) * (1 / 6 : ℝ) ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_perturbationCoeff_mul_pow (by norm_num))
  have hdom :
      (∑' k : ℕ, (perturbationCoeff (k + 1) : ℝ) * r ^ (k + 1)) ≤
        (6 * r) * ∑' k : ℕ, (perturbationCoeff (k + 1) : ℝ) * (1 / 6 : ℝ) ^ (k + 1) := by
    rw [← tsum_mul_left]
    refine hp.tsum_le_tsum (fun k ↦ ?_) (hp6.mul_left (6 * r))
    have hpow : r ^ (k + 1) ≤ (6 * r) * (1 / 6 : ℝ) ^ (k + 1) :=
      calc
        r ^ (k + 1) = r * r ^ k := by ring
        _ ≤ r * (1 / 6 : ℝ) ^ k := by gcongr
        _ = (6 * r) * (1 / 6 : ℝ) ^ (k + 1) := by ring
    calc
      (perturbationCoeff (k + 1) : ℝ) * r ^ (k + 1)
        ≤ (perturbationCoeff (k + 1) : ℝ) * ((6 * r) * (1 / 6 : ℝ) ^ (k + 1)) := by gcongr
      _ = 6 * r * ((perturbationCoeff (k + 1) : ℝ) * (1 / 6 : ℝ) ^ (k + 1)) := by ring
  nlinarith [tsum_perturbationCoeff_succ_one_sixth_le]

end Papers.arxiv_2412_20591
