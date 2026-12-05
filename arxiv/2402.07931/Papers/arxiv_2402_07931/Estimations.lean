module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rui-Jing Wang,
"On a problem of Pongsriiam", arXiv:2402.07931 (v2),
https://arxiv.org/abs/2402.07931. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv-2402.07931/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_2402_07931.CongruenceSeries

import PaperLib.NumberTheory.ArithmeticFunction.ReciprocalDivisorMoment
import PaperLib.NumberTheory.Harmonic.LogarithmicBound
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Asymptotic Divisor-Sum Estimations along Congruence Classes Modulo $30$

Formalizes the weighted reciprocal divisor sums
$$S(x) = \sum_{1 \le m \le \lfloor x \rfloor} \frac{\sigma_1(30m)}{30m}, \qquad
  T_k(x) = \sum_{1 \le m \le \lfloor x \rfloor} \frac{\sigma_1(30m + k)}{30m + k},$$
their linear main-term decompositions $S(x) = \beta_0 x + g(x)$ and $T_k(x) = \beta_k x + h_k(x)$
with explicit logarithmic remainder bounds, the quadratic divisor-sum estimates obtained via
discrete Abel summation, and the large-$x$ inequality ($x \ge 1000$) comparing
$\sum_{m \le x} \sigma_1(30m)$ against $\sum_{m \le x} \sigma_1(30m + k)$ for $1 \le k \le 29$
coprime to $30$, from Sections 2 and 3 of Rui-Jing Wang, *On a problem of Pongsriiam*
(arXiv:2402.07931v2).

## Main declarations

- `Papers.arxiv_2402_07931.sigmaThirtyRecipSum`,
  `Papers.arxiv_2402_07931.sigmaThirtyRecipSum_def`,
  `Papers.arxiv_2402_07931.sigmaThirtyRecipSum_zero`,
  `Papers.arxiv_2402_07931.sigmaThirtyRecipError`,
  `Papers.arxiv_2402_07931.sigmaThirtyRecipError_def`,
  `Papers.arxiv_2402_07931.sigmaThirtyRecipError_zero`,
  `Papers.arxiv_2402_07931.sigmaThirtyRecipSum_eq_add_error`: weighted partial sum $S(x)$ and
  remainder $g(x)$ for multiples of $30$.
- `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipSum`,
  `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipSum_def`,
  `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipSum_zero`,
  `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipError`,
  `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipError_def`,
  `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipError_zero`,
  `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipSum_eq_add_error`: shifted weighted partial sum
  $T_k(x)$ and remainder $h_k(x)$ along $30m + k$.
- `Papers.arxiv_2402_07931.sigmaThirtyRecipError_gt`,
  `Papers.arxiv_2402_07931.sigmaThirtyRecipError_lt`,
  `Papers.arxiv_2402_07931.sigmaThirtyRecipSum_bounds`: explicit logarithmic bounds
  $-30\log(30x) - 30 < g(x) < 30\log(30x) + 32$ for $x \ge 1000$.
- `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipError_gt`,
  `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipError_lt`,
  `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipSum_bounds`: explicit logarithmic bounds
  $-\log(30x + k) - 1 < h_k(x) < \log(30x + k) + 2$ for $x \ge 1000$ and $\gcd(k, 30) = 1$.
- `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_gt`,
  `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_add_lt`: quadratic lower and upper
  bounds for $\sum_{m \le x} \sigma_1(30m)$ and $\sum_{m \le x} \sigma_1(30m + k)$ via Abel
  summation.
- `Papers.arxiv_2402_07931.fifteen_mul_modThirtyDirichletConst_gt`,
  `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_gt_of_thousand_le_real`:
  asymptotic dominance of $\sum_{m \le x} \sigma_1(30m)$ over $\sum_{m \le x} \sigma_1(30m + k)$
  for all real $x \ge 1000$.

## Source correspondence

References to `main.tex` (arXiv:2402.07931v2, Sections 2 and 3):
- Weighted sum $S(x)$ and error estimate (Lemma 2.1): `Papers.arxiv_2402_07931.sigmaThirtyRecipSum`,
  `Papers.arxiv_2402_07931.sigmaThirtyRecipError`,
  `Papers.arxiv_2402_07931.sigmaThirtyRecipSum_eq_add_error`,
  `Papers.arxiv_2402_07931.sigmaThirtyRecipError_gt`,
  `Papers.arxiv_2402_07931.sigmaThirtyRecipError_lt`,
  `Papers.arxiv_2402_07931.sigmaThirtyRecipSum_bounds`.
- Shifted weighted sum $T_k(x)$ and error estimate (Lemma 2.2):
  `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipSum`,
  `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipError`,
  `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipSum_eq_add_error`,
  `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipError_gt`,
  `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipError_lt`,
  `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipSum_bounds`.
- Partial summation lower bound for $\sum_{m \le x} \sigma_1(30m)$ (Lemma 2.3):
  `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_gt`.
- Partial summation upper bound for $\sum_{m \le x} \sigma_1(30m + k)$ (Lemma 2.4):
  `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_add_lt`.
- Asymptotic comparison for $x \ge 1000$ in the proof of Theorem 1.1:
  `Papers.arxiv_2402_07931.fifteen_mul_modThirtyDirichletConst_gt`,
  `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_gt_of_thousand_le_real`.
-/

@[expose] public section

namespace Papers.arxiv_2402_07931

section Definitions

/-- Weighted divisor sum $S(x) = \sum_{1 \le m \le \lfloor x \rfloor} \sigma_1(30m)/(30m)$. -/
noncomputable def sigmaThirtyRecipSum (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.sigma 1 (30 * m) : ℝ) / (30 * (m : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2402_07931.sigmaThirtyRecipSum`. -/
theorem sigmaThirtyRecipSum_def (x : ℝ) :
    sigmaThirtyRecipSum x =
      ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.sigma 1 (30 * m) : ℝ) / (30 * (m : ℝ)) :=
  rfl

@[simp]
theorem sigmaThirtyRecipSum_zero : sigmaThirtyRecipSum 0 = 0 := by
  simp [sigmaThirtyRecipSum_def]

/-- Remainder $g(x) = S(x) - \beta_0 x$ in the linear approximation to
`Papers.arxiv_2402_07931.sigmaThirtyRecipSum`. -/
noncomputable def sigmaThirtyRecipError (x : ℝ) : ℝ :=
  sigmaThirtyRecipSum x - modThirtyDirichletConst 0 * x

/-- Definitional unfolding of `Papers.arxiv_2402_07931.sigmaThirtyRecipError`. -/
theorem sigmaThirtyRecipError_def (x : ℝ) :
    sigmaThirtyRecipError x = sigmaThirtyRecipSum x - modThirtyDirichletConst 0 * x :=
  rfl

@[simp]
theorem sigmaThirtyRecipError_zero : sigmaThirtyRecipError 0 = 0 := by
  simp [sigmaThirtyRecipError_def]

/-- Decomposition $S(x) = \beta_0 x + g(x)$ of `Papers.arxiv_2402_07931.sigmaThirtyRecipSum`. -/
theorem sigmaThirtyRecipSum_eq_add_error (x : ℝ) :
    sigmaThirtyRecipSum x = modThirtyDirichletConst 0 * x + sigmaThirtyRecipError x := by
  rw [sigmaThirtyRecipError_def]
  ring

/-- Shifted weighted divisor sum
$T_k(x) = \sum_{1 \le m \le \lfloor x \rfloor} \sigma_1(30m + k)/(30m + k)$. -/
noncomputable def sigmaThirtyShiftRecipSum (k : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
    (ArithmeticFunction.sigma 1 (30 * m + k) : ℝ) / (30 * (m : ℝ) + (k : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipSum`. -/
theorem sigmaThirtyShiftRecipSum_def (k : ℕ) (x : ℝ) :
    sigmaThirtyShiftRecipSum k x =
      ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.sigma 1 (30 * m + k) : ℝ) / (30 * (m : ℝ) + (k : ℝ)) :=
  rfl

@[simp]
theorem sigmaThirtyShiftRecipSum_zero (k : ℕ) : sigmaThirtyShiftRecipSum k 0 = 0 := by
  simp [sigmaThirtyShiftRecipSum_def]

/-- Remainder $h_k(x) = T_k(x) - \beta_k x$ in the linear approximation to
`Papers.arxiv_2402_07931.sigmaThirtyShiftRecipSum`. -/
noncomputable def sigmaThirtyShiftRecipError (k : ℕ) (x : ℝ) : ℝ :=
  sigmaThirtyShiftRecipSum k x - modThirtyDirichletConst k * x

/-- Definitional unfolding of `Papers.arxiv_2402_07931.sigmaThirtyShiftRecipError`. -/
theorem sigmaThirtyShiftRecipError_def (k : ℕ) (x : ℝ) :
    sigmaThirtyShiftRecipError k x = sigmaThirtyShiftRecipSum k x - modThirtyDirichletConst k * x :=
  rfl

@[simp]
theorem sigmaThirtyShiftRecipError_zero (k : ℕ) : sigmaThirtyShiftRecipError k 0 = 0 := by
  simp [sigmaThirtyShiftRecipError_def]

/-- Decomposition $T_k(x) = \beta_k x + h_k(x)$ of
`Papers.arxiv_2402_07931.sigmaThirtyShiftRecipSum`. -/
theorem sigmaThirtyShiftRecipSum_eq_add_error (k : ℕ) (x : ℝ) :
    sigmaThirtyShiftRecipSum k x =
      modThirtyDirichletConst k * x + sigmaThirtyShiftRecipError k x := by
  rw [sigmaThirtyShiftRecipError_def]
  ring

private lemma sigmaThirtyRecipSum_eq_shift_zero (x : ℝ) :
    sigmaThirtyRecipSum x = sigmaThirtyShiftRecipSum 0 x := by
  simp [sigmaThirtyRecipSum_def, sigmaThirtyShiftRecipSum_def]

private lemma sigmaThirtyRecipError_eq_shift_zero (x : ℝ) :
    sigmaThirtyRecipError x = sigmaThirtyShiftRecipError 0 x := by
  rw [sigmaThirtyRecipError_def, sigmaThirtyShiftRecipError_def, sigmaThirtyRecipSum_eq_shift_zero]

end Definitions

section LogarithmicHelpers

private lemma two_div_three_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
  have hpow : Real.log 8 = 3 * Real.log 2 := by
    rw [h8, Real.log_pow]
    norm_num
  linarith [Real.two_lt_log_eight]

private lemma sum_Icc_one_div_le_three_div_two_add_log_sub {N : ℕ} (hN : 2 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ≤ 3 / 2 + Real.log (N : ℝ) - Real.log 2 := by
  induction hN with
  | refl =>
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc]
    norm_num
  | @step n hn ih =>
    have hn' : 2 ≤ n := hn
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hstep := Real.one_div_add_one_lt_log_add_one_sub_log
      (Nat.cast_pos.mpr (by omega : 0 < n))
    push_cast at hstep ⊢
    linarith

private lemma sum_Icc_one_div_lt_log_add_five_div_six {N : ℕ} (hN : 2 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) < Real.log (N : ℝ) + 5 / 6 := by
  have hle := sum_Icc_one_div_le_three_div_two_add_log_sub hN
  have hlog2 := two_div_three_lt_log_two
  linarith

private lemma ten_lt_log_thirty_thousand : (10 : ℝ) < Real.log 30000 := by
  have h43 : (2 : ℝ) / 7 < Real.log (4 / 3) := by
    have h := Real.two_mul_lt_log_one_add_div_one_sub (u := 1 / 7) (by norm_num) (by norm_num)
    have heq : (1 + (1 : ℝ) / 7) / (1 - (1 : ℝ) / 7) = 4 / 3 := by norm_num
    rw [heq] at h
    linarith
  have h32 : (2 : ℝ) / 5 < Real.log (3 / 2) := by
    have h := Real.two_mul_lt_log_one_add_div_one_sub (u := 1 / 5) (by norm_num) (by norm_num)
    have heq : (1 + (1 : ℝ) / 5) / (1 - (1 : ℝ) / 5) = 3 / 2 := by norm_num
    rw [heq] at h
    linarith
  have h53 : (1 : ℝ) / 2 < Real.log (5 / 3) := by
    have h := Real.two_mul_lt_log_one_add_div_one_sub (u := 1 / 4) (by norm_num) (by norm_num)
    have heq : (1 + (1 : ℝ) / 4) / (1 - (1 : ℝ) / 4) = 5 / 3 := by norm_num
    rw [heq] at h
    linarith
  have hlog2 : Real.log 2 = Real.log (4 / 3) + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlog3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlog5 : Real.log 5 = Real.log 3 + Real.log (5 / 3) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h30000 : Real.log 30000 = 4 * Real.log 2 + Real.log 3 + 4 * Real.log 5 := by
    have hfac : (30000 : ℝ) = (2 : ℝ) ^ 4 * 3 * (5 : ℝ) ^ 4 := by norm_num
    rw [hfac, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  linarith

private lemma log_two_le_frac : Real.log 2 ≤ 319 / 420 := by
  have h87 : Real.log (8 / 7) ≤ 1 / 7 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7)]
  have h76 : Real.log (7 / 6) ≤ 1 / 6 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 6)]
  have h65 : Real.log (6 / 5) ≤ 1 / 5 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 5)]
  have h54 : Real.log (5 / 4) ≤ 1 / 4 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
  have h2 : Real.log 2 =
      Real.log (8 / 7) + Real.log (7 / 6) + Real.log (6 / 5) + Real.log (5 / 4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith

private lemma log_thirty_mul_lt_linear {x : ℝ} (hx : 1000 ≤ x) :
    Real.log (30 * x) < 291 / 28 + x / 1000 := by
  have h30000 : Real.log 30000 < 15 * Real.log 2 := by
    calc Real.log 30000 < Real.log ((2 : ℝ) ^ 15) := Real.log_lt_log (by norm_num) (by norm_num)
      _ = 15 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hx_div : Real.log (x / 1000) ≤ x / 1000 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hsplit : Real.log (30 * x) = Real.log 30000 + Real.log (x / 1000) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    congr 1
    ring
  linarith [log_two_le_frac]

end LogarithmicHelpers

section RecipErrorBounds

private lemma sigma_div_eq_sum_divisors {n : ℕ} (hn : n ≠ 0) :
    (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) = ∑ d ∈ n.divisors, (1 : ℝ) / (d : ℝ) := by
  rw [← Nat.reciprocalDivisorSum_eq_sigma_div hn, Nat.reciprocalDivisorSum_def]
  exact Finset.sum_congr rfl fun d _ ↦ (one_div (d : ℝ)).symm

private lemma sigmaThirtyShiftRecipSum_eq_sum_Icc (k : ℕ) (x : ℝ) :
    sigmaThirtyShiftRecipSum k x =
      ∑ d ∈ Finset.Icc 1 (30 * ⌊x⌋₊ + k),
        ((1 : ℝ) / (d : ℝ)) *
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ d ∣ 30 * m + k)).card : ℝ) := by
  let M : ℕ := ⌊x⌋₊
  let N : ℕ := 30 * M + k
  have hexpand : ∀ m ∈ Finset.Icc 1 M,
      (ArithmeticFunction.sigma 1 (30 * m + k) : ℝ) / (30 * (m : ℝ) + (k : ℝ)) =
        ∑ d ∈ Finset.Icc 1 N, if d ∣ 30 * m + k then (1 : ℝ) / (d : ℝ) else 0 := by
    intro m hm
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
    have hpos : 0 < 30 * m + k := by omega
    have hle : 30 * m + k ≤ N := by dsimp only [N]; omega
    have hcast : (30 * (m : ℝ) + (k : ℝ)) = ((30 * m + k : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, sigma_div_eq_sum_divisors hpos.ne', ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hpos, (Nat.le_of_dvd hpos hdvd).trans hle⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, hpos.ne'⟩
  rw [sigmaThirtyShiftRecipSum_def]
  change (∑ m ∈ Finset.Icc 1 M,
      (ArithmeticFunction.sigma 1 (30 * m + k) : ℝ) / (30 * (m : ℝ) + (k : ℝ))) =
    ∑ d ∈ Finset.Icc 1 N,
      ((1 : ℝ) / (d : ℝ)) * (((Finset.Icc 1 M).filter (fun m ↦ d ∣ 30 * m + k)).card : ℝ)
  calc (∑ m ∈ Finset.Icc 1 M,
        (ArithmeticFunction.sigma 1 (30 * m + k) : ℝ) / (30 * (m : ℝ) + (k : ℝ)))
      = ∑ m ∈ Finset.Icc 1 M,
          ∑ d ∈ Finset.Icc 1 N, if d ∣ 30 * m + k then (1 : ℝ) / (d : ℝ) else 0 :=
        Finset.sum_congr rfl hexpand
    _ = ∑ d ∈ Finset.Icc 1 N,
          ∑ m ∈ Finset.Icc 1 M, if d ∣ 30 * m + k then (1 : ℝ) / (d : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 N,
          ((1 : ℝ) / (d : ℝ)) * (((Finset.Icc 1 M).filter (fun m ↦ d ∣ 30 * m + k)).card : ℝ) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma modThirtyDirichletConst_eq_sum_Icc_add_tsum (k N : ℕ) :
    modThirtyDirichletConst k =
      (∑ d ∈ Finset.Icc 1 N, (modThirtyCongruenceCount k d : ℝ) / (d : ℝ) ^ 2) +
        ∑' j : ℕ,
          (modThirtyCongruenceCount k (j + (N + 1)) : ℝ) / ((j + (N + 1) : ℕ) : ℝ) ^ 2 := by
  rw [modThirtyDirichletConst_def,
    ← (summable_modThirtyCongruenceCount_div_sq k).sum_add_tsum_nat_add (N + 1)]
  congr 1
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext d
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp

private lemma tsum_modThirtyCongruenceCount_tail_le {k B N : ℕ} (hN : 1 ≤ N)
    (hB : ∀ d : ℕ, modThirtyCongruenceCount k d ≤ B) :
    (∑' j : ℕ, (modThirtyCongruenceCount k (j + (N + 1)) : ℝ) / ((j + (N + 1) : ℕ) : ℝ) ^ 2) ≤
      (B : ℝ) / (N : ℝ) := by
  have hN2 : 2 ≤ N + 1 := by omega
  have hsum1 : Summable (fun j : ℕ ↦
      (modThirtyCongruenceCount k (j + (N + 1)) : ℝ) / ((j + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (N + 1)).mpr (summable_modThirtyCongruenceCount_div_sq k)
  have hsum2 : Summable (fun j : ℕ ↦
      (B : ℝ) * ((1 : ℝ) / (((j + (N + 1) : ℕ) : ℝ) * ((j + (N + 1) - 1 : ℕ) : ℝ)))) :=
    (Real.summable_one_div_nat_add_mul_sub_one hN2).mul_left (B : ℝ)
  calc (∑' j : ℕ, (modThirtyCongruenceCount k (j + (N + 1)) : ℝ) / ((j + (N + 1) : ℕ) : ℝ) ^ 2)
      ≤ ∑' j : ℕ,
          (B : ℝ) * ((1 : ℝ) / (((j + (N + 1) : ℕ) : ℝ) * ((j + (N + 1) - 1 : ℕ) : ℝ))) := by
        refine hsum1.tsum_le_tsum (fun j ↦ ?_) hsum2
        let m : ℕ := j + (N + 1)
        have hm2 : 2 ≤ m := by dsimp only [m]; omega
        have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
        have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ m)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
        have hB_le : (modThirtyCongruenceCount k m : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB m
        have hB_nonneg : (0 : ℝ) ≤ (B : ℝ) := (Nat.cast_nonneg _).trans hB_le
        have hprod_pos : (0 : ℝ) < (m : ℝ) * ((m - 1 : ℕ) : ℝ) := mul_pos hm_pos hm1_pos
        have hprod_le_sq : (m : ℝ) * ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        change (modThirtyCongruenceCount k m : ℝ) / (m : ℝ) ^ 2 ≤
          (B : ℝ) * ((1 : ℝ) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)))
        calc (modThirtyCongruenceCount k m : ℝ) / (m : ℝ) ^ 2
            ≤ (B : ℝ) / (m : ℝ) ^ 2 := div_le_div_of_nonneg_right hB_le (sq_nonneg _)
          _ ≤ (B : ℝ) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_left hB_nonneg hprod_pos hprod_le_sq
          _ = (B : ℝ) * ((1 : ℝ) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) := by ring
    _ = (B : ℝ) *
          ∑' j : ℕ, (1 : ℝ) / (((j + (N + 1) : ℕ) : ℝ) * ((j + (N + 1) - 1 : ℕ) : ℝ)) :=
        tsum_mul_left
    _ = (B : ℝ) * (1 / (((N + 1) - 1 : ℕ) : ℝ)) := by
        rw [Real.tsum_one_div_nat_add_mul_sub_one hN2]
    _ = (B : ℝ) / (N : ℝ) := by
        rw [Nat.add_sub_cancel]
        ring

private lemma sigmaThirtyShiftRecipError_bounds_of_one_le {k B : ℕ} (hB_pos : 0 < B)
    (hB : ∀ d : ℕ, modThirtyCongruenceCount k d ≤ B) {x : ℝ} (hx : 1 ≤ x) :
    -(B : ℝ) * (Real.log (30 * x + (k : ℝ)) + 9 / 10) < sigmaThirtyShiftRecipError k x ∧
      sigmaThirtyShiftRecipError k x < (B : ℝ) * (Real.log (30 * x + (k : ℝ)) + 5 / 6) := by
  let M : ℕ := ⌊x⌋₊
  let N : ℕ := 30 * M + k
  have hx0 : 0 ≤ x := by linarith
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using hx : ((1 : ℕ) : ℝ) ≤ x)
  have hN2 : 2 ≤ N := by dsimp only [N]; omega
  have hN1 : 1 ≤ N := by omega
  let E₁ : ℝ :=
    ∑ d ∈ Finset.Icc 1 N,
      ((1 : ℝ) / (d : ℝ)) *
        ((((Finset.Icc 1 M).filter (fun m ↦ d ∣ 30 * m + k)).card : ℝ) -
          (modThirtyCongruenceCount k d : ℝ) * (x / (d : ℝ)))
  let E₂ : ℝ :=
    ∑' j : ℕ, (modThirtyCongruenceCount k (j + (N + 1)) : ℝ) / ((j + (N + 1) : ℕ) : ℝ) ^ 2
  have herr_eq : sigmaThirtyShiftRecipError k x = E₁ - x * E₂ := by
    rw [sigmaThirtyShiftRecipError_def, sigmaThirtyShiftRecipSum_eq_sum_Icc k x,
      modThirtyDirichletConst_eq_sum_Icc_add_tsum k N]
    change (∑ d ∈ Finset.Icc 1 N,
        ((1 : ℝ) / (d : ℝ)) * (((Finset.Icc 1 M).filter (fun m ↦ d ∣ 30 * m + k)).card : ℝ)) -
      ((∑ d ∈ Finset.Icc 1 N, (modThirtyCongruenceCount k d : ℝ) / (d : ℝ) ^ 2) + E₂) * x =
      E₁ - x * E₂
    have hfin : (∑ d ∈ Finset.Icc 1 N,
          ((1 : ℝ) / (d : ℝ)) * (((Finset.Icc 1 M).filter (fun m ↦ d ∣ 30 * m + k)).card : ℝ)) -
        (∑ d ∈ Finset.Icc 1 N, (modThirtyCongruenceCount k d : ℝ) / (d : ℝ) ^ 2) * x = E₁ := by
      dsimp only [E₁]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    linarith
  have hB_real_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_le : (N : ℝ) ≤ 30 * x + (k : ℝ) := by
    have hM_le : (M : ℝ) ≤ x := Nat.floor_le hx0
    have hN_cast : (N : ℝ) = 30 * (M : ℝ) + (k : ℝ) := by dsimp only [N]; push_cast; rfl
    linarith
  have habs_E₁ : |E₁| < (B : ℝ) * (Real.log (30 * x + (k : ℝ)) + 5 / 6) := by
    calc |E₁|
        ≤ ∑ d ∈ Finset.Icc 1 N,
            |((1 : ℝ) / (d : ℝ)) *
              ((((Finset.Icc 1 M).filter (fun m ↦ d ∣ 30 * m + k)).card : ℝ) -
                (modThirtyCongruenceCount k d : ℝ) * (x / (d : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 N, ((1 : ℝ) / (d : ℝ)) * (B : ℝ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
          have h1d_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (d : ℝ) := by positivity
          rw [abs_mul, abs_of_nonneg h1d_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ h1d_nonneg
          exact (abs_card_Icc_dvd_thirty_mul_add_sub_le k hd_pos hx0).trans
            (by exact_mod_cast hB d)
      _ = (B : ℝ) * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
      _ < (B : ℝ) * (Real.log (N : ℝ) + 5 / 6) :=
          mul_lt_mul_of_pos_left (sum_Icc_one_div_lt_log_add_five_div_six hN2) hB_real_pos
      _ ≤ (B : ℝ) * (Real.log (30 * x + (k : ℝ)) + 5 / 6) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.log_le_log hN_pos hN_le]) hB_real_pos.le
  have hE₂_nonneg : 0 ≤ x * E₂ :=
    mul_nonneg hx0 (tsum_nonneg fun _ ↦ by positivity)
  have hE₂_lt : x * E₂ < (B : ℝ) / 15 := by
    have htail : E₂ ≤ (B : ℝ) / (N : ℝ) := tsum_modThirtyCongruenceCount_tail_le hN1 hB
    have hM_real1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
    have hx_lt_2M : x < 2 * (M : ℝ) := by linarith [Nat.lt_floor_add_one x]
    have h30M_le_N : 30 * (M : ℝ) ≤ (N : ℝ) := by
      have hN_cast : (N : ℝ) = 30 * (M : ℝ) + (k : ℝ) := by dsimp only [N]; push_cast; rfl
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hx_div_N : x / (N : ℝ) < 1 / 15 := by
      rw [div_lt_iff₀ hN_pos]
      linarith
    calc x * E₂
        ≤ x * ((B : ℝ) / (N : ℝ)) := mul_le_mul_of_nonneg_left htail hx0
      _ = (B : ℝ) * (x / (N : ℝ)) := by ring
      _ < (B : ℝ) * (1 / 15) := mul_lt_mul_of_pos_left hx_div_N hB_real_pos
      _ = (B : ℝ) / 15 := by ring
  obtain ⟨hE₁_gt, hE₁_lt⟩ := abs_lt.mp habs_E₁
  rw [herr_eq]
  constructor <;> linarith

private lemma sigmaThirtyRecipError_gt_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    -30 * Real.log (30 * x) - 30 < sigmaThirtyRecipError x := by
  rw [sigmaThirtyRecipError_eq_shift_zero]
  have h := (sigmaThirtyShiftRecipError_bounds_of_one_le (k := 0) (B := 30) (by decide)
    modThirtyCongruenceCount_zero_le_thirty hx).1
  norm_num at h
  linarith

private lemma sigmaThirtyRecipError_lt_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    sigmaThirtyRecipError x < 30 * Real.log (30 * x) + 32 := by
  rw [sigmaThirtyRecipError_eq_shift_zero]
  have h := (sigmaThirtyShiftRecipError_bounds_of_one_le (k := 0) (B := 30) (by decide)
    modThirtyCongruenceCount_zero_le_thirty hx).2
  norm_num at h
  linarith

private lemma sigmaThirtyShiftRecipError_gt_of_one_le {k : ℕ} (hcop : k.Coprime 30) {x : ℝ}
    (hx : 1 ≤ x) :
    -Real.log (30 * x + (k : ℝ)) - 9 / 10 < sigmaThirtyShiftRecipError k x := by
  have h := (sigmaThirtyShiftRecipError_bounds_of_one_le (k := k) (B := 1) (by decide)
    (modThirtyCongruenceCount_le_one hcop) hx).1
  norm_num at h
  linarith

private lemma sigmaThirtyShiftRecipError_lt_of_one_le {k : ℕ} (hcop : k.Coprime 30) {x : ℝ}
    (hx : 1 ≤ x) :
    sigmaThirtyShiftRecipError k x < Real.log (30 * x + (k : ℝ)) + 5 / 6 := by
  have h := (sigmaThirtyShiftRecipError_bounds_of_one_le (k := k) (B := 1) (by decide)
    (modThirtyCongruenceCount_le_one hcop) hx).2
  norm_num at h
  linarith

/-- Lower bound $-30\log(30x) - 30 < g(x)$ on `Papers.arxiv_2402_07931.sigmaThirtyRecipError` for
$x \ge 1000$. -/
theorem sigmaThirtyRecipError_gt {x : ℝ} (hx : 1000 ≤ x) :
    -30 * Real.log (30 * x) - 30 < sigmaThirtyRecipError x :=
  sigmaThirtyRecipError_gt_of_one_le (by linarith)

/-- Upper bound $g(x) < 30\log(30x) + 32$ on `Papers.arxiv_2402_07931.sigmaThirtyRecipError` for
$x \ge 1000$. -/
theorem sigmaThirtyRecipError_lt {x : ℝ} (hx : 1000 ≤ x) :
    sigmaThirtyRecipError x < 30 * Real.log (30 * x) + 32 :=
  sigmaThirtyRecipError_lt_of_one_le (by linarith)

/-- Decomposition $S(x) = \beta_0 x + g(x)$ with $-30\log(30x) - 30 < g(x) < 30\log(30x) + 32$
for all $x \ge 1000$. -/
theorem sigmaThirtyRecipSum_bounds {x : ℝ} (hx : 1000 ≤ x) :
    ∃ g : ℝ, sigmaThirtyRecipSum x = modThirtyDirichletConst 0 * x + g ∧
      -30 * Real.log (30 * x) - 30 < g ∧ g < 30 * Real.log (30 * x) + 32 :=
  ⟨sigmaThirtyRecipError x, sigmaThirtyRecipSum_eq_add_error x,
    sigmaThirtyRecipError_gt hx, sigmaThirtyRecipError_lt hx⟩

/-- Lower bound $-\log(30x + k) - 1 < h_k(x)$ on
`Papers.arxiv_2402_07931.sigmaThirtyShiftRecipError` for $x \ge 1000$ and $k$ coprime to $30$. -/
theorem sigmaThirtyShiftRecipError_gt {k : ℕ} (hcop : k.Coprime 30) {x : ℝ} (hx : 1000 ≤ x) :
    -Real.log (30 * x + (k : ℝ)) - 1 < sigmaThirtyShiftRecipError k x := by
  linarith [sigmaThirtyShiftRecipError_gt_of_one_le hcop (by linarith)]

/-- Upper bound $h_k(x) < \log(30x + k) + 2$ on
`Papers.arxiv_2402_07931.sigmaThirtyShiftRecipError` for $x \ge 1000$ and $k$ coprime to $30$. -/
theorem sigmaThirtyShiftRecipError_lt {k : ℕ} (hcop : k.Coprime 30) {x : ℝ} (hx : 1000 ≤ x) :
    sigmaThirtyShiftRecipError k x < Real.log (30 * x + (k : ℝ)) + 2 := by
  linarith [sigmaThirtyShiftRecipError_lt_of_one_le hcop (by linarith)]

/-- Decomposition $T_k(x) = \beta_k x + h_k(x)$ with
$-\log(30x + k) - 1 < h_k(x) < \log(30x + k) + 2$ for all $x \ge 1000$ and $k$ coprime to $30$. -/
theorem sigmaThirtyShiftRecipSum_bounds {k : ℕ} (hcop : k.Coprime 30) {x : ℝ} (hx : 1000 ≤ x) :
    ∃ h : ℝ, sigmaThirtyShiftRecipSum k x = modThirtyDirichletConst k * x + h ∧
      -Real.log (30 * x + (k : ℝ)) - 1 < h ∧ h < Real.log (30 * x + (k : ℝ)) + 2 :=
  ⟨sigmaThirtyShiftRecipError k x, sigmaThirtyShiftRecipSum_eq_add_error k x,
    sigmaThirtyShiftRecipError_gt hcop hx, sigmaThirtyShiftRecipError_lt hcop hx⟩

end RecipErrorBounds

section AbelSummation

private lemma sum_Icc_mul_sub_eq (a S : ℕ → ℝ) (hS0 : S 0 = 0) {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, a m * (S m - S (m - 1)) =
      a M * S M - ∑ m ∈ Finset.Icc 1 (M - 1), (a (m + 1) - a m) * S m := by
  induction hM with
  | refl => simp [hS0]
  | @step n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.add_sub_cancel]
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_rhs => rw [hn_eq, Finset.sum_Icc_succ_top (by omega : 1 ≤ (n - 1) + 1), ← hn_eq]
    ring

private lemma sum_Icc_sigma_thirty_mul_add_eq (k : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Icc 1 M, (ArithmeticFunction.sigma 1 (30 * m + k) : ℝ)) =
      (30 * (M : ℝ) + (k : ℝ)) * sigmaThirtyShiftRecipSum k (M : ℝ) -
        30 * ∑ m ∈ Finset.Icc 1 (M - 1), sigmaThirtyShiftRecipSum k (m : ℝ) := by
  let a : ℕ → ℝ := fun m ↦ 30 * (m : ℝ) + (k : ℝ)
  let S : ℕ → ℝ := fun m ↦ sigmaThirtyShiftRecipSum k (m : ℝ)
  have hS0 : S 0 = 0 := by simp [S]
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      (ArithmeticFunction.sigma 1 (30 * m + k) : ℝ) = a m * (S m - S (m - 1)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hdiff : S m - S (m - 1) =
        (ArithmeticFunction.sigma 1 (30 * m + k) : ℝ) / (30 * (m : ℝ) + (k : ℝ)) := by
      dsimp only [S]
      rw [sigmaThirtyShiftRecipSum_def, sigmaThirtyShiftRecipSum_def, Nat.floor_natCast,
        Nat.floor_natCast]
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      conv_lhs =>
        arg 1
        rw [hm_eq, Finset.sum_Icc_succ_top (by omega : 1 ≤ (m - 1) + 1), ← hm_eq]
      ring
    have ha_pos : 0 < a m := by
      dsimp only [a]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    rw [hdiff]
    dsimp only [a] at ha_pos ⊢
    exact (mul_div_cancel₀ _ ha_pos.ne').symm
  rw [Finset.sum_congr rfl hterm, sum_Icc_mul_sub_eq a S hS0 hM, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [a]
  push_cast
  ring

private lemma sum_Icc_natCast (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, (m : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih]
    push_cast
    ring

/-- For every real $x \ge 1000$,
$\sum_{1 \le m \le \lfloor x \rfloor} \sigma_1(30m) > 15\beta_0 x^2 - 2000 x \log(30x)$. -/
theorem sum_sigma_thirty_mul_gt {x : ℝ} (hx : 1000 ≤ x) :
    (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.sigma 1 (30 * m) : ℝ)) >
      15 * modThirtyDirichletConst 0 * x ^ 2 - 2000 * x * Real.log (30 * x) := by
  let M : ℕ := ⌊x⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by norm_num; linarith : ((1 : ℕ) : ℝ) ≤ x)
  have hM_le : (M : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt_M1 : x - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hM_real1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
  have habel := sum_Icc_sigma_thirty_mul_add_eq 0 hM1
  simp only [Nat.cast_zero, add_zero, ← sigmaThirtyRecipSum_eq_shift_zero] at habel
  change (∑ m ∈ Finset.Icc 1 M, (ArithmeticFunction.sigma 1 (30 * m) : ℝ)) >
    15 * modThirtyDirichletConst 0 * x ^ 2 - 2000 * x * Real.log (30 * x)
  rw [habel]
  let β₀ : ℝ := modThirtyDirichletConst 0
  have hβ₀_pos : 0 < β₀ := by
    dsimp only [β₀]
    rw [modThirtyDirichletConst_zero]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    positivity
  have hβ₀_lt : β₀ < 3 := by
    dsimp only [β₀]
    rw [modThirtyDirichletConst_zero]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith
  have hlog_gt : 10 < Real.log (30 * x) :=
    ten_lt_log_thirty_thousand.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hSM : β₀ * (M : ℝ) - 30 * Real.log (30 * x) - 30 < sigmaThirtyRecipSum (M : ℝ) := by
    have h1 := sigmaThirtyRecipError_gt_of_one_le hM_real1
    have hlogM : Real.log (30 * (M : ℝ)) ≤ Real.log (30 * x) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith [sigmaThirtyRecipSum_eq_add_error (M : ℝ)]
  have hsum_le :
      (∑ m ∈ Finset.Icc 1 (M - 1), sigmaThirtyRecipSum (m : ℝ)) ≤
        β₀ * (((M : ℝ) - 1) * (M : ℝ) / 2) +
          ((M : ℝ) - 1) * (30 * Real.log (30 * x) + 32) := by
    calc (∑ m ∈ Finset.Icc 1 (M - 1), sigmaThirtyRecipSum (m : ℝ))
        ≤ ∑ m ∈ Finset.Icc 1 (M - 1), (β₀ * (m : ℝ) + (30 * Real.log (30 * x) + 32)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
          have hm_real1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
          have hm_le_x : (m : ℝ) ≤ x :=
            (Nat.cast_le.mpr (hmM.trans (Nat.sub_le M 1))).trans hM_le
          have h1 := (sigmaThirtyRecipError_lt_of_one_le hm_real1).le
          have hlogm : Real.log (30 * (m : ℝ)) ≤ Real.log (30 * x) :=
            Real.log_le_log (by positivity) (by linarith)
          linarith [sigmaThirtyRecipSum_eq_add_error (m : ℝ)]
      _ = β₀ * (∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ)) +
            (((M - 1 : ℕ) : ℝ) * (30 * Real.log (30 * x) + 32)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul]
      _ = β₀ * (((M : ℝ) - 1) * (M : ℝ) / 2) +
            ((M : ℝ) - 1) * (30 * Real.log (30 * x) + 32) := by
          rw [sum_Icc_natCast]
          have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            rw [Nat.cast_sub hM1, Nat.cast_one]
          rw [hsub]
          ring
  have hstep1 :
      15 * β₀ * (M : ℝ) * ((M : ℝ) + 1) - 1800 * (M : ℝ) * Real.log (30 * x) - 1860 * (M : ℝ) +
          900 * Real.log (30 * x) + 960 <
        30 * (M : ℝ) * sigmaThirtyRecipSum (M : ℝ) -
          30 * ∑ m ∈ Finset.Icc 1 (M - 1), sigmaThirtyRecipSum (m : ℝ) := by
    have h30M_pos : 0 < 30 * (M : ℝ) := by positivity
    have hmul_SM :
        30 * (M : ℝ) * (β₀ * (M : ℝ) - 30 * Real.log (30 * x) - 30) <
          30 * (M : ℝ) * sigmaThirtyRecipSum (M : ℝ) :=
      mul_lt_mul_of_pos_left hSM h30M_pos
    linarith
  have hquad : (x - 1) * x < (M : ℝ) * ((M : ℝ) + 1) := by nlinarith
  have hM_log : (M : ℝ) * Real.log (30 * x) ≤ x * Real.log (30 * x) :=
    mul_le_mul_of_nonneg_right hM_le (by linarith)
  nlinarith

/-- For every real $x \ge 1000$ and every integer $1 \le k \le 29$ coprime to $30$,
$\sum_{1 \le m \le \lfloor x \rfloor} \sigma_1(30m + k) <
15\beta_k x^2 + 100 x \log(30x + k)$. -/
theorem sum_sigma_thirty_mul_add_lt {k : ℕ} (hk1 : 1 ≤ k) (hk29 : k ≤ 29)
    (hcop : k.Coprime 30) {x : ℝ} (hx : 1000 ≤ x) :
    (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.sigma 1 (30 * m + k) : ℝ)) <
      15 * modThirtyDirichletConst k * x ^ 2 + 100 * x * Real.log (30 * x + (k : ℝ)) := by
  let M : ℕ := ⌊x⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by norm_num; linarith : ((1 : ℕ) : ℝ) ≤ x)
  have hM_le : (M : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hM_real1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
  have hk1' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hk29' : (k : ℝ) ≤ 29 := Nat.cast_le.mpr hk29
  change (∑ m ∈ Finset.Icc 1 M, (ArithmeticFunction.sigma 1 (30 * m + k) : ℝ)) <
    15 * modThirtyDirichletConst k * x ^ 2 + 100 * x * Real.log (30 * x + (k : ℝ))
  rw [sum_Icc_sigma_thirty_mul_add_eq k hM1]
  let β : ℝ := modThirtyDirichletConst k
  have hβ_pos : 0 < β := by
    dsimp only [β]
    rw [modThirtyDirichletConst_of_coprime hcop]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hβ_lt : β < 11 / 10 := by
    dsimp only [β]
    rw [modThirtyDirichletConst_of_coprime hcop]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith
  have h30k_gt : 30000 < 30 * x + (k : ℝ) := by linarith
  have hlog_gt : 10 < Real.log (30 * x + (k : ℝ)) :=
    ten_lt_log_thirty_thousand.trans (Real.log_lt_log (by norm_num) h30k_gt)
  have hTM :
      sigmaThirtyShiftRecipSum k (M : ℝ) <
        β * (M : ℝ) + Real.log (30 * x + (k : ℝ)) + 2 := by
    have h1 := sigmaThirtyShiftRecipError_lt_of_one_le hcop hM_real1
    have hlogM : Real.log (30 * (M : ℝ) + (k : ℝ)) ≤ Real.log (30 * x + (k : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith [sigmaThirtyShiftRecipSum_eq_add_error k (M : ℝ)]
  have hsum_ge :
      β * (((M : ℝ) - 1) * (M : ℝ) / 2) -
          ((M : ℝ) - 1) * (Real.log (30 * x + (k : ℝ)) + 1) ≤
        ∑ m ∈ Finset.Icc 1 (M - 1), sigmaThirtyShiftRecipSum k (m : ℝ) := by
    calc β * (((M : ℝ) - 1) * (M : ℝ) / 2) -
            ((M : ℝ) - 1) * (Real.log (30 * x + (k : ℝ)) + 1)
        = β * (∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ)) -
            (((M - 1 : ℕ) : ℝ) * (Real.log (30 * x + (k : ℝ)) + 1)) := by
          rw [sum_Icc_natCast]
          have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            rw [Nat.cast_sub hM1, Nat.cast_one]
          rw [hsub]
          ring
      _ = ∑ m ∈ Finset.Icc 1 (M - 1), (β * (m : ℝ) - (Real.log (30 * x + (k : ℝ)) + 1)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.Icc 1 (M - 1), sigmaThirtyShiftRecipSum k (m : ℝ) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
          have hm_real1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
          have hm_le_x : (m : ℝ) ≤ x :=
            (Nat.cast_le.mpr (hmM.trans (Nat.sub_le M 1))).trans hM_le
          have h1 := (sigmaThirtyShiftRecipError_gt_of_one_le hcop hm_real1).le
          have hlogm : Real.log (30 * (m : ℝ) + (k : ℝ)) ≤ Real.log (30 * x + (k : ℝ)) :=
            Real.log_le_log (by linarith) (by linarith)
          linarith [sigmaThirtyShiftRecipSum_eq_add_error k (m : ℝ)]
  have hstep1 :
      (30 * (M : ℝ) + (k : ℝ)) * sigmaThirtyShiftRecipSum k (M : ℝ) -
          30 * ∑ m ∈ Finset.Icc 1 (M - 1), sigmaThirtyShiftRecipSum k (m : ℝ) <
        15 * β * (M : ℝ) ^ 2 + (15 + (k : ℝ)) * β * (M : ℝ) +
          (60 * (M : ℝ) + (k : ℝ) - 30) * Real.log (30 * x + (k : ℝ)) +
          90 * (M : ℝ) + 2 * (k : ℝ) - 30 := by
    have hpos : 0 < 30 * (M : ℝ) + (k : ℝ) := by linarith
    have hmul_TM :
        (30 * (M : ℝ) + (k : ℝ)) * sigmaThirtyShiftRecipSum k (M : ℝ) <
          (30 * (M : ℝ) + (k : ℝ)) * (β * (M : ℝ) + Real.log (30 * x + (k : ℝ)) + 2) :=
      mul_lt_mul_of_pos_left hTM hpos
    linarith
  have hsq : (M : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
  have hlog_coeff :
      (60 * (M : ℝ) + (k : ℝ) - 30) * Real.log (30 * x + (k : ℝ)) ≤
        60 * x * Real.log (30 * x + (k : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hcubic : (15 + (k : ℝ)) * β * (M : ℝ) ≤ 44 * ((11 / 10) * x) := by
    have h15k : 15 + (k : ℝ) ≤ 44 := by linarith
    have hβM : β * (M : ℝ) ≤ (11 / 10) * x := by nlinarith
    rw [mul_assoc]
    exact mul_le_mul h15k hβM (by positivity) (by norm_num)
  nlinarith

/-- For every real $x \ge 1000$ and every integer $1 \le k \le 29$ coprime to $30$,
$15\beta_0 x^2 - 2000 x \log(30x) > 15\beta_k x^2 + 100 x \log(30x + k)$. -/
theorem fifteen_mul_modThirtyDirichletConst_gt {k : ℕ} (hk1 : 1 ≤ k) (hk29 : k ≤ 29)
    (hcop : k.Coprime 30) {x : ℝ} (hx : 1000 ≤ x) :
    15 * modThirtyDirichletConst 0 * x ^ 2 - 2000 * x * Real.log (30 * x) >
      15 * modThirtyDirichletConst k * x ^ 2 + 100 * x * Real.log (30 * x + (k : ℝ)) := by
  have hk1' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hk29' : (k : ℝ) ≤ 29 := Nat.cast_le.mpr hk29
  have h30x_pos : 0 < 30 * x := by linarith
  have h30xk_pos : 0 < 30 * x + (k : ℝ) := by linarith
  have hdiff_const : 25 < 15 * (modThirtyDirichletConst 0 - modThirtyDirichletConst k) := by
    rw [modThirtyDirichletConst_zero, modThirtyDirichletConst_of_coprime hcop]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  have hlog_shift : Real.log (30 * x + (k : ℝ)) < Real.log (30 * x) + 1 := by
    have hne : (30 * x + (k : ℝ)) / (30 * x) ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq h30x_pos.ne']
      linarith
    have hlt := Real.log_lt_sub_one_of_pos (_root_.div_pos h30xk_pos h30x_pos) hne
    rw [Real.log_div h30xk_pos.ne' h30x_pos.ne'] at hlt
    have hfrac_eq : (30 * x + (k : ℝ)) / (30 * x) - 1 = (k : ℝ) / (30 * x) := by
      field_simp [h30x_pos.ne']
      ring
    have hfrac_lt : (k : ℝ) / (30 * x) < 1 := by
      rw [div_lt_one h30x_pos]
      linarith
    linarith
  have hlog_lin := log_thirty_mul_lt_linear hx
  have hlin_lt : 2000 * Real.log (30 * x) + 100 * Real.log (30 * x + (k : ℝ)) < 25 * x := by
    linarith
  nlinarith

/-- For every real $x \ge 1000$ and every integer $1 \le k \le 29$ coprime to $30$,
$\sum_{1 \le m \le \lfloor x \rfloor} \sigma_1(30m) >
\sum_{1 \le m \le \lfloor x \rfloor} \sigma_1(30m + k)$. -/
theorem sum_sigma_thirty_mul_gt_of_thousand_le_real {k : ℕ} (hk1 : 1 ≤ k) (hk29 : k ≤ 29)
    (hcop : k.Coprime 30) {x : ℝ} (hx : 1000 ≤ x) :
    (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.sigma 1 (30 * m) : ℝ)) >
      ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.sigma 1 (30 * m + k) : ℝ) :=
  (sum_sigma_thirty_mul_add_lt hk1 hk29 hcop hx).trans
    ((fifteen_mul_modThirtyDirichletConst_gt hk1 hk29 hcop hx).trans
      (sum_sigma_thirty_mul_gt hx))

end AbelSummation

end Papers.arxiv_2402_07931
