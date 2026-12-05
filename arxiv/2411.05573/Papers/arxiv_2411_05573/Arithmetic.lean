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

public import Mathlib.NumberTheory.LSeries.Dirichlet

import Mathlib.NumberTheory.LSeries.Linearity

/-!
# Arithmetic Convolutions and Dirichlet Series for Local Extrema of Zeta

Arithmetic identities, iterated von Mangoldt convolutions, divisor-function convolutions,
Dirichlet series evaluations on the half-plane $\Re(s) > 1$, and tuple representations of
partial sums used in the study of the second moment of the Riemann zeta function at its
local extrema.

## Main declarations

- **Möbius and Selberg identities**:
  - `Papers.arxiv_2411_05573.sum_divisors_moebius_mul_log_div` and
    `Papers.arxiv_2411_05573.sum_divisors_moebius_mul_log_real_div`: the Möbius inversion identity
    $\sum_{d \mid n} \mu(d) \log(n/d) = \Lambda(n)$.
  - `Papers.arxiv_2411_05573.sum_divisors_moebius_mul_log_natDiv_sq` and
    `Papers.arxiv_2411_05573.sum_divisors_moebius_mul_log_div_sq`: Selberg's identity
    $\sum_{d \mid n} \mu(d) \log^2(n/d) = \Lambda(n) \log n + (\Lambda * \Lambda)(n)$.
- **Iterated von Mangoldt convolutions and coefficients**:
  - `Papers.arxiv_2411_05573.vonMangoldtPow`: the $k$-fold Dirichlet convolution power
    $\Lambda_k$,
    with support and logarithmic bounds
    `Papers.arxiv_2411_05573.vonMangoldtPow_eq_zero_of_lt_two_pow` and
    `Papers.arxiv_2411_05573.vonMangoldtPow_le_log_pow`.
  - `Papers.arxiv_2411_05573.vonMangoldtLog`: the arithmetic function $n \mapsto \Lambda(n) \log
    n$.
  - `Papers.arxiv_2411_05573.aCoeff`: the coefficient arithmetic function
    $a_k = (\Lambda \log) * \Lambda_{k-1}$ for $k \ge 1$ (and $a_0 = 0$), with support,
    logarithmic, and finite-sum results `Papers.arxiv_2411_05573.aCoeff_eq_zero_of_lt_two_pow`,
    `Papers.arxiv_2411_05573.aCoeff_le_log_pow`, and
    `Papers.arxiv_2411_05573.tsum_aCoeff_div_pow_eq_sum_Icc`.
  - `Papers.arxiv_2411_05573.divisorCount`: the real-valued divisor-counting function $d =
    \sigma_0$,
    together with `Papers.arxiv_2411_05573.aCoeff_mul_divisorCount_le` and support lemmas.
- **Dirichlet series identities on $\Re(s) > 1$**:
  - `Papers.arxiv_2411_05573.LSeries_divisorCount`: $L(d, s) = \zeta(s)^2$.
  - `Papers.arxiv_2411_05573.LSeries_vonMangoldtPow`: $L(\Lambda_k, s) = (-\zeta'/\zeta(s))^k$.
  - `Papers.arxiv_2411_05573.LSeries_vonMangoldtLog`: $L(\Lambda \log, s) = (\zeta'/\zeta)'(s)$.
  - `Papers.arxiv_2411_05573.LSeries_aCoeff`: $L(a_k, s) = (\zeta'/\zeta)'(s)
    (-\zeta'/\zeta(s))^{k-1}$.
  - `Papers.arxiv_2411_05573.LSeries_aCoeff_mul_divisorCount`:
    $L(a_k * d, s) = (\zeta'/\zeta)'(s) (-\zeta'/\zeta(s))^{k-1} \zeta(s)^2$.
  - `Papers.arxiv_2411_05573.LSeries_vonMangoldt_mul_divisorCount`:
    $L(\Lambda * d, s) = -(\zeta'/\zeta)(s) \zeta(s)^2$.
- **Geometric Dirichlet series expansion and Fubini swap**:
  - `Papers.arxiv_2411_05573.dirichletCoeff`: the weighted arithmetic coefficient
    $a(n, w) = -\Lambda(n) + \sum_{k \ge 1} a_k(n) / w^k$.
  - `Papers.arxiv_2411_05573.deriv_deriv_riemannZeta_add_mul_div`,
    `Papers.arxiv_2411_05573.logDeriv_riemannZeta_add_deriv_div_eq_tsum_LSeries`, and
    `Papers.arxiv_2411_05573.deriv_deriv_riemannZeta_add_mul_div_eq_tsum_LSeries`: algebraic and
    geometric series expansion for $\|(\zeta'/\zeta)(s)\| < \|w\|$.
  - `Papers.arxiv_2411_05573.summable_prod_aCoeff_div_pow_mul_cpow`,
    `Papers.arxiv_2411_05573.LSeriesSummable_dirichletCoeff`,
    `Papers.arxiv_2411_05573.LSeries_dirichletCoeff`, and
    `Papers.arxiv_2411_05573.deriv_deriv_riemannZeta_add_mul_div_eq_tsum_dirichletCoeff`: absolute
    double
    summability and the Fubini swap to $\sum_{n=1}^\infty a(n, w) / n^s$.
- **Partial summatory function $A_k(x)$**:
  - `Papers.arxiv_2411_05573.mulFactorizations`, `Papers.arxiv_2411_05573.akTuples`, and
    `Papers.arxiv_2411_05573.partialSumAk`, with tuple expansion
    `Papers.arxiv_2411_05573.partialSumAk_eq_sum_tuples`.

## Source correspondence

- `main.tex`:
  - `\label{Mobius}`: `Papers.arxiv_2411_05573.sum_divisors_moebius_mul_log_div`,
    `Papers.arxiv_2411_05573.sum_divisors_moebius_mul_log_real_div`,
    `Papers.arxiv_2411_05573.sum_divisors_moebius_mul_log_div_sq`.
  - `\label{lem:Dirichletlogderiv}` and `\label{eq:ak(n)}`:
    `Papers.arxiv_2411_05573.vonMangoldtPow`,
    `Papers.arxiv_2411_05573.aCoeff`, `Papers.arxiv_2411_05573.dirichletCoeff`,
    `Papers.arxiv_2411_05573.deriv_deriv_riemannZeta_add_mul_div_eq_tsum_LSeries`,
    `Papers.arxiv_2411_05573.LSeries_dirichletCoeff`,
    `Papers.arxiv_2411_05573.deriv_deriv_riemannZeta_add_mul_div_eq_tsum_dirichletCoeff`.
  - `\label{eq:zetasquared}`: `Papers.arxiv_2411_05573.LSeries_divisorCount`.
  - `\label{lem:Ak}`: `Papers.arxiv_2411_05573.partialSumAk`,
    `Papers.arxiv_2411_05573.partialSumAk_eq_sum_tuples`,
    `Papers.arxiv_2411_05573.LSeries_aCoeff_mul_divisorCount`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_05573

open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-! ### Möbius and Selberg identities -/

/-- Pointwise multiplication by `ArithmeticFunction.log` acts as a derivation on Dirichlet
convolution. -/
private lemma pmul_log_mul (f g : ArithmeticFunction ℝ) :
    (f * g).pmul ArithmeticFunction.log =
      f.pmul ArithmeticFunction.log * g + f * g.pmul ArithmeticFunction.log := by
  ext n
  simp only [ArithmeticFunction.pmul_apply, ArithmeticFunction.log_apply,
    ArithmeticFunction.mul_apply, add_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have ⟨hx1, hx2⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hx
  have hmul : (n : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hx).1.symm
  rw [hmul, Real.log_mul (Nat.cast_ne_zero.mpr hx1) (Nat.cast_ne_zero.mpr hx2)]
  ring

private lemma real_div_eq_natDiv_of_mem_divisors {n d : ℕ} (hd : d ∈ n.divisors) :
    ((n / d : ℕ) : ℝ) = (n : ℝ) / (d : ℝ) :=
  Nat.cast_div (Nat.dvd_of_mem_divisors hd)
    (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne')

/-- First Möbius identity: for every natural number `n`,
`∑ d ∈ n.divisors, μ d * log (n / d) = Λ n` using natural division. -/
theorem sum_divisors_moebius_mul_log_div (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) = Λ n := by
  have h := DFunLike.congr_fun ArithmeticFunction.moebius_mul_log_eq_vonMangoldt n
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.log_apply] at h
  rw [Nat.sum_divisorsAntidiagonal (f := fun d m ↦ (μ d : ℝ) * Real.log m)] at h
  exact h

/-- First Möbius identity: for every natural number `n`,
`∑ d ∈ n.divisors, μ d * log ((n : ℝ) / d) = Λ n`. -/
theorem sum_divisors_moebius_mul_log_real_div (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log ((n : ℝ) / (d : ℝ)) = Λ n := by
  rw [← sum_divisors_moebius_mul_log_div n]
  exact Finset.sum_congr rfl fun d hd ↦ by rw [real_div_eq_natDiv_of_mem_divisors hd]

private lemma moebius_mul_log_pmul_log :
    (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log.pmul ArithmeticFunction.log =
      ArithmeticFunction.pmul Λ ArithmeticFunction.log + Λ * Λ := by
  have h1 : ArithmeticFunction.log.pmul ArithmeticFunction.log =
      (ArithmeticFunction.pmul Λ ArithmeticFunction.log + Λ * Λ) * (ζ : ArithmeticFunction ℝ) := by
    calc
      ArithmeticFunction.log.pmul ArithmeticFunction.log
        = (Λ * (ζ : ArithmeticFunction ℝ)).pmul ArithmeticFunction.log := by
          rw [ArithmeticFunction.vonMangoldt_mul_zeta]
      _ = ArithmeticFunction.pmul Λ ArithmeticFunction.log * (ζ : ArithmeticFunction ℝ) +
          Λ * (ζ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log := pmul_log_mul _ _
      _ = ArithmeticFunction.pmul Λ ArithmeticFunction.log * (ζ : ArithmeticFunction ℝ) +
          Λ * ArithmeticFunction.log := by
          rw [ArithmeticFunction.zeta_pmul]
      _ = ArithmeticFunction.pmul Λ ArithmeticFunction.log * (ζ : ArithmeticFunction ℝ) +
          Λ * (Λ * (ζ : ArithmeticFunction ℝ)) := by
          rw [ArithmeticFunction.vonMangoldt_mul_zeta]
      _ = (ArithmeticFunction.pmul Λ ArithmeticFunction.log + Λ * Λ) *
          (ζ : ArithmeticFunction ℝ) := by
          rw [add_mul, mul_assoc]
  calc
    (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log.pmul ArithmeticFunction.log
      = (μ : ArithmeticFunction ℝ) *
          ((ArithmeticFunction.pmul Λ ArithmeticFunction.log + Λ * Λ) *
            (ζ : ArithmeticFunction ℝ)) := by rw [h1]
    _ = (ArithmeticFunction.pmul Λ ArithmeticFunction.log + Λ * Λ) *
          ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) := by ring
    _ = ArithmeticFunction.pmul Λ ArithmeticFunction.log + Λ * Λ := by
        rw [ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]

/-- Selberg's identity using natural division: for every natural number `n`,
`∑ d ∈ n.divisors, μ d * (log (n / d)) ^ 2 = Λ n * log n + (Λ * Λ) n`. -/
theorem sum_divisors_moebius_mul_log_natDiv_sq (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℝ) * (Real.log ((n / d : ℕ) : ℝ)) ^ 2 =
      Λ n * Real.log n + (Λ * Λ) n := by
  have h := DFunLike.congr_fun moebius_mul_log_pmul_log n
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.pmul_apply, ArithmeticFunction.log_apply, add_apply] at h
  rw [Nat.sum_divisorsAntidiagonal (f := fun d m ↦ (μ d : ℝ) * (Real.log m * Real.log m))] at h
  simp_rw [sq]
  exact h

/-- Selberg's identity: for every natural number `n`,
`∑ d ∈ n.divisors, μ d * (log ((n : ℝ) / d)) ^ 2 = Λ n * log n + (Λ * Λ) n`. -/
theorem sum_divisors_moebius_mul_log_div_sq (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℝ) * (Real.log ((n : ℝ) / (d : ℝ))) ^ 2 =
      Λ n * Real.log n + (Λ * Λ) n := by
  rw [← sum_divisors_moebius_mul_log_natDiv_sq n]
  exact Finset.sum_congr rfl fun d hd ↦ by rw [real_div_eq_natDiv_of_mem_divisors hd]

/-! ### Iterated von Mangoldt convolutions, `aCoeff`, and `divisorCount` -/

/-- The `k`-fold Dirichlet convolution power `Λ ^ k` of the von Mangoldt function, denoted `Λ_k`.
In particular `vonMangoldtPow 0 = 1`, `vonMangoldtPow 1 = Λ`, and `vonMangoldtPow 2 = Λ * Λ`. -/
noncomputable def vonMangoldtPow (k : ℕ) : ArithmeticFunction ℝ :=
  Λ ^ k

theorem vonMangoldtPow_def (k : ℕ) : vonMangoldtPow k = Λ ^ k := rfl

@[simp]
theorem vonMangoldtPow_zero : vonMangoldtPow 0 = 1 :=
  pow_zero Λ

@[simp]
theorem vonMangoldtPow_one : vonMangoldtPow 1 = Λ :=
  pow_one Λ

theorem vonMangoldtPow_two : vonMangoldtPow 2 = Λ * Λ :=
  sq Λ

theorem vonMangoldtPow_succ (k : ℕ) : vonMangoldtPow (k + 1) = vonMangoldtPow k * Λ :=
  pow_succ Λ k

theorem vonMangoldtPow_succ' (k : ℕ) : vonMangoldtPow (k + 1) = Λ * vonMangoldtPow k :=
  pow_succ' Λ k

theorem vonMangoldtPow_apply_zero (k : ℕ) : vonMangoldtPow k 0 = 0 :=
  ArithmeticFunction.map_zero

@[simp]
theorem vonMangoldtPow_succ_apply_one (k : ℕ) : vonMangoldtPow (k + 1) 1 = 0 := by
  rw [vonMangoldtPow_succ, ArithmeticFunction.mul_apply]
  simp

theorem vonMangoldtPow_apply_one (k : ℕ) : vonMangoldtPow k 1 = if k = 0 then 1 else 0 := by
  cases k <;> simp

/-- Every iterated convolution power `vonMangoldtPow k` is pointwise nonnegative. -/
theorem vonMangoldtPow_nonneg (k n : ℕ) : 0 ≤ vonMangoldtPow k n := by
  induction k generalizing n with
  | zero =>
    rw [vonMangoldtPow_zero, ArithmeticFunction.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [vonMangoldtPow_succ, ArithmeticFunction.mul_apply]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ih x.1) ArithmeticFunction.vonMangoldt_nonneg

/-- Support bound for `vonMangoldtPow k`: if `n < 2 ^ k`, then `vonMangoldtPow k n = 0`. -/
theorem vonMangoldtPow_eq_zero_of_lt_two_pow {k n : ℕ} (hn : n < 2 ^ k) :
    vonMangoldtPow k n = 0 := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    rw [hn0, vonMangoldtPow_apply_zero]
  | succ k ih =>
    rw [vonMangoldtPow_succ, ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have ⟨_, hx2⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hx
    by_cases h2 : x.2 = 1
    · rw [h2, ArithmeticFunction.vonMangoldt_apply_one, mul_zero]
    · have hx1_lt : x.1 < 2 ^ k := by
        have hmul : x.1 * 2 < 2 ^ k * 2 :=
          (Nat.mul_le_mul_left x.1 (by omega : 2 ≤ x.2)).trans_lt
            (by rw [hprod, ← pow_succ]; exact hn)
        exact Nat.lt_of_mul_lt_mul_right hmul
      rw [ih hx1_lt, zero_mul]

/-- The divisor sum of `vonMangoldtPow k` satisfies `(Λ ^ k * ζ) n ≤ (log n) ^ k`. -/
theorem sum_divisors_vonMangoldtPow_le (k n : ℕ) :
    (vonMangoldtPow k * (ζ : ArithmeticFunction ℝ)) n ≤ (Real.log n) ^ k := by
  induction k generalizing n with
  | zero =>
    rw [vonMangoldtPow_zero, one_mul, pow_zero]
    simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    have hmul : vonMangoldtPow (k + 1) * (ζ : ArithmeticFunction ℝ) =
        vonMangoldtPow k * ArithmeticFunction.log := by
      rw [vonMangoldtPow_succ, mul_assoc, ArithmeticFunction.vonMangoldt_mul_zeta]
    rw [hmul, ArithmeticFunction.mul_apply]
    have hle :
        ∑ x ∈ n.divisorsAntidiagonal, vonMangoldtPow k x.1 * Real.log x.2 ≤
          ∑ x ∈ n.divisorsAntidiagonal, vonMangoldtPow k x.1 * Real.log n := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hx2_le : x.2 ≤ n :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp hx).2)
          (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx))
      have hx2_pos : (0 : ℝ) < x.2 :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisorsAntidiagonal hx).2)
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log hx2_pos (Nat.cast_le.mpr hx2_le)) (vonMangoldtPow_nonneg k x.1)
    calc
      ∑ x ∈ n.divisorsAntidiagonal, vonMangoldtPow k x.1 * ArithmeticFunction.log x.2
        ≤ ∑ x ∈ n.divisorsAntidiagonal, vonMangoldtPow k x.1 * Real.log n := hle
      _ = (vonMangoldtPow k * (ζ : ArithmeticFunction ℝ)) n * Real.log n := by
          rw [← Finset.sum_mul, ArithmeticFunction.coe_mul_zeta_apply,
            Nat.sum_divisorsAntidiagonal (f := fun a _ ↦ vonMangoldtPow k a)]
      _ ≤ (Real.log n) ^ k * Real.log n :=
          mul_le_mul_of_nonneg_right (ih n) (Real.log_natCast_nonneg n)
      _ = (Real.log n) ^ (k + 1) := (pow_succ (Real.log n) k).symm

/-- Pointwise logarithmic upper bound: `vonMangoldtPow k n ≤ (log n) ^ k` for all `k` and `n`. -/
theorem vonMangoldtPow_le_log_pow (k n : ℕ) :
    vonMangoldtPow k n ≤ (Real.log n) ^ k := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [vonMangoldtPow_apply_zero]
    exact pow_nonneg (Real.log_natCast_nonneg 0) k
  · calc
      vonMangoldtPow k n
        ≤ ∑ d ∈ n.divisors, vonMangoldtPow k d :=
          Finset.single_le_sum (fun d _ ↦ vonMangoldtPow_nonneg k d) (Nat.mem_divisors_self n hn)
      _ = (vonMangoldtPow k * (ζ : ArithmeticFunction ℝ)) n :=
          (ArithmeticFunction.coe_mul_zeta_apply).symm
      _ ≤ (Real.log n) ^ k := sum_divisors_vonMangoldtPow_le k n

/-- The arithmetic function `n ↦ Λ n * log n`. -/
noncomputable def vonMangoldtLog : ArithmeticFunction ℝ :=
  ⟨fun n ↦ Λ n * Real.log n, by simp⟩

theorem vonMangoldtLog_def :
    vonMangoldtLog = ⟨fun n ↦ Λ n * Real.log n, by simp⟩ := rfl

@[simp]
theorem vonMangoldtLog_apply (n : ℕ) : vonMangoldtLog n = Λ n * Real.log n := rfl

theorem vonMangoldtLog_apply_zero : vonMangoldtLog 0 = 0 := by simp

theorem vonMangoldtLog_apply_one : vonMangoldtLog 1 = 0 := by simp

theorem vonMangoldtLog_nonneg (n : ℕ) : 0 ≤ vonMangoldtLog n :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n)

/-- The coefficient arithmetic function `a_k = (Λ · log) * Λ_{k-1}` for `k ≥ 1`, and `a_0 = 0`. -/
noncomputable def aCoeff (k : ℕ) : ArithmeticFunction ℝ :=
  if k = 0 then 0 else vonMangoldtLog * vonMangoldtPow (k - 1)

theorem aCoeff_def (k : ℕ) :
    aCoeff k = if k = 0 then 0 else vonMangoldtLog * vonMangoldtPow (k - 1) := rfl

@[simp]
theorem aCoeff_zero : aCoeff 0 = 0 := by simp [aCoeff]

@[simp]
theorem aCoeff_one : aCoeff 1 = vonMangoldtLog := by simp [aCoeff]

theorem aCoeff_succ (k : ℕ) : aCoeff (k + 1) = vonMangoldtLog * vonMangoldtPow k := by
  simp [aCoeff]

theorem aCoeff_apply_zero (k : ℕ) : aCoeff k 0 = 0 :=
  ArithmeticFunction.map_zero

@[simp]
theorem aCoeff_apply_one (k : ℕ) : aCoeff k 1 = 0 := by
  cases k with
  | zero => simp
  | succ k => rw [aCoeff_succ, ArithmeticFunction.mul_apply]; simp

/-- Every arithmetic function `aCoeff k` is pointwise nonnegative. -/
theorem aCoeff_nonneg (k n : ℕ) : 0 ≤ aCoeff k n := by
  cases k with
  | zero => simp
  | succ k =>
    rw [aCoeff_succ, ArithmeticFunction.mul_apply]
    exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg (vonMangoldtLog_nonneg x.1) (vonMangoldtPow_nonneg k x.2)

/-- Support bound for `aCoeff k`: if `n < 2 ^ k`, then `aCoeff k n = 0`. -/
theorem aCoeff_eq_zero_of_lt_two_pow {k n : ℕ} (hn : n < 2 ^ k) :
    aCoeff k n = 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [aCoeff_succ, ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have ⟨hx1, _⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hx
    by_cases h1 : x.1 = 1
    · rw [h1, vonMangoldtLog_apply_one, zero_mul]
    · have hx2_lt : x.2 < 2 ^ k := by
        have hmul : 2 * x.2 < 2 * 2 ^ k :=
          (Nat.mul_le_mul_right x.2 (by omega : 2 ≤ x.1)).trans_lt
            (by rw [hprod, ← pow_succ']; exact hn)
        exact Nat.lt_of_mul_lt_mul_left hmul
      rw [vonMangoldtPow_eq_zero_of_lt_two_pow hx2_lt, mul_zero]

/-- The divisor sum of `aCoeff k` satisfies `(aCoeff k * ζ) n ≤ (log n) ^ (k + 1)`. -/
theorem sum_divisors_aCoeff_le (k n : ℕ) :
    (aCoeff k * (ζ : ArithmeticFunction ℝ)) n ≤ (Real.log n) ^ (k + 1) := by
  cases k with
  | zero =>
    rw [aCoeff_zero, zero_mul, zero_apply, pow_one]
    exact Real.log_natCast_nonneg n
  | succ k =>
    rw [aCoeff_succ, mul_assoc, ArithmeticFunction.mul_apply]
    have hle :
        ∑ x ∈ n.divisorsAntidiagonal,
            vonMangoldtLog x.1 * (vonMangoldtPow k * (ζ : ArithmeticFunction ℝ)) x.2 ≤
          ∑ x ∈ n.divisorsAntidiagonal, Λ x.1 * (Real.log n) ^ (k + 1) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hn_pos : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp hx).2
      have hx1_le : x.1 ≤ n :=
        Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx))
      have hx2_le : x.2 ≤ n :=
        Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx))
      have ⟨hx1_ne, hx2_ne⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hx
      have hlog1 : Real.log x.1 ≤ Real.log n :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx1_ne)) (Nat.cast_le.mpr hx1_le)
      have hlog2 : Real.log x.2 ≤ Real.log n :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx2_ne)) (Nat.cast_le.mpr hx2_le)
      have hpow2 : (vonMangoldtPow k * (ζ : ArithmeticFunction ℝ)) x.2 ≤ (Real.log n) ^ k :=
        (sum_divisors_vonMangoldtPow_le k x.2).trans
          (pow_le_pow_left₀ (Real.log_natCast_nonneg x.2) hlog2 k)
      have hnonneg2 : 0 ≤ (vonMangoldtPow k * (ζ : ArithmeticFunction ℝ)) x.2 := by
        rw [ArithmeticFunction.coe_mul_zeta_apply]
        exact Finset.sum_nonneg fun d _ ↦ vonMangoldtPow_nonneg k d
      calc
        vonMangoldtLog x.1 * (vonMangoldtPow k * (ζ : ArithmeticFunction ℝ)) x.2
          ≤ Λ x.1 * Real.log n * (Real.log n) ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlog1 ArithmeticFunction.vonMangoldt_nonneg)
              hpow2 hnonneg2
              (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n))
        _ = Λ x.1 * (Real.log n) ^ (k + 1) := by rw [mul_assoc, pow_succ']
    calc
      ∑ x ∈ n.divisorsAntidiagonal,
          vonMangoldtLog x.1 * (vonMangoldtPow k * (ζ : ArithmeticFunction ℝ)) x.2
        ≤ ∑ x ∈ n.divisorsAntidiagonal, Λ x.1 * (Real.log n) ^ (k + 1) := hle
      _ = (∑ d ∈ n.divisors, Λ d) * (Real.log n) ^ (k + 1) := by
          rw [← Finset.sum_mul, Nat.sum_divisorsAntidiagonal (f := fun a _ ↦ Λ a)]
      _ = (Real.log n) ^ (k + 2) := by
          rw [ArithmeticFunction.vonMangoldt_sum]
          ring

/-- Pointwise logarithmic upper bound: `aCoeff k n ≤ (log n) ^ (k + 1)` for all `k` and `n`. -/
theorem aCoeff_le_log_pow (k n : ℕ) : aCoeff k n ≤ (Real.log n) ^ (k + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [aCoeff_apply_zero]
    exact pow_nonneg (Real.log_natCast_nonneg 0) (k + 1)
  · calc
      aCoeff k n
        ≤ ∑ d ∈ n.divisors, aCoeff k d :=
          Finset.single_le_sum (fun d _ ↦ aCoeff_nonneg k d) (Nat.mem_divisors_self n hn)
      _ = (aCoeff k * (ζ : ArithmeticFunction ℝ)) n :=
          (ArithmeticFunction.coe_mul_zeta_apply).symm
      _ ≤ (Real.log n) ^ (k + 1) := sum_divisors_aCoeff_le k n

private lemma aCoeff_succ_div_pow_eq_zero_of_not_mem_range {n k : ℕ} (w : ℂ)
    (hk : k ∉ Finset.range (Nat.log 2 n)) :
    (aCoeff (k + 1) n : ℂ) / w ^ (k + 1) = 0 := by
  have hge : Nat.log 2 n ≤ k := by simpa [Finset.mem_range] using hk
  have hlt : n < 2 ^ (k + 1) :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hge 1))
  simp [aCoeff_eq_zero_of_lt_two_pow hlt]

/-- For fixed `n` and `w`, the terms `(aCoeff (k + 1) n : ℂ) / w ^ (k + 1)` vanish for
`k ≥ Nat.log 2 n` and are therefore summable. -/
theorem summable_aCoeff_div_pow (n : ℕ) (w : ℂ) :
    Summable fun k : ℕ ↦ (aCoeff (k + 1) n : ℂ) / w ^ (k + 1) :=
  summable_of_ne_finset_zero (s := Finset.range (Nat.log 2 n)) fun _ hk ↦
    aCoeff_succ_div_pow_eq_zero_of_not_mem_range w hk

/-- For fixed `n` and `w`, the infinite series `∑' k, aCoeff (k + 1) n / w ^ (k + 1)` truncates
to the finite sum over `k ∈ Finset.range (Nat.log 2 n)`. -/
theorem tsum_aCoeff_div_pow_eq_sum_range (n : ℕ) (w : ℂ) :
    (∑' k : ℕ, (aCoeff (k + 1) n : ℂ) / w ^ (k + 1)) =
      ∑ k ∈ Finset.range (Nat.log 2 n), (aCoeff (k + 1) n : ℂ) / w ^ (k + 1) :=
  tsum_eq_sum fun _ hk ↦ aCoeff_succ_div_pow_eq_zero_of_not_mem_range w hk

/-- For fixed `n` and `w`, the infinite series `∑' k, aCoeff (k + 1) n / w ^ (k + 1)` truncates
to the finite sum over `k ∈ Finset.Icc 1 (Nat.log 2 n)`. -/
theorem tsum_aCoeff_div_pow_eq_sum_Icc (n : ℕ) (w : ℂ) :
    (∑' k : ℕ, (aCoeff (k + 1) n : ℂ) / w ^ (k + 1)) =
      ∑ k ∈ Finset.Icc 1 (Nat.log 2 n), (aCoeff k n : ℂ) / w ^ k := by
  rw [tsum_aCoeff_div_pow_eq_sum_range]
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro _ _ _ _ h
    exact Nat.succ.inj h
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- The real-valued divisor-counting arithmetic function `d(n) = #n.divisors`. -/
def divisorCount : ArithmeticFunction ℝ :=
  ⟨fun n ↦ ((Nat.divisors n).card : ℝ), by simp⟩

theorem divisorCount_def :
    divisorCount = ⟨fun n ↦ ((Nat.divisors n).card : ℝ), by simp⟩ := rfl

@[simp]
theorem divisorCount_apply (n : ℕ) : divisorCount n = ((Nat.divisors n).card : ℝ) := rfl

/-- `divisorCount` agrees with the cast of `ArithmeticFunction.sigma 0`. -/
theorem divisorCount_eq_sigma_zero (n : ℕ) :
    divisorCount n = (ArithmeticFunction.sigma 0 n : ℝ) := by
  rw [divisorCount_apply, ArithmeticFunction.sigma_zero_apply]

/-- As an element of the Dirichlet ring, `divisorCount` is the convolution square `ζ * ζ`. -/
theorem divisorCount_eq_zeta_mul_zeta :
    divisorCount = (ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) := by
  ext n
  rw [divisorCount_apply, ArithmeticFunction.coe_zeta_mul_apply]
  have hsum :
      ∑ d ∈ n.divisors, ((ζ : ArithmeticFunction ℝ) d) = ∑ _d ∈ n.divisors, (1 : ℝ) :=
    Finset.sum_congr rfl fun d hd ↦ by simp [(Nat.pos_of_mem_divisors hd).ne']
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem divisorCount_nonneg (n : ℕ) : 0 ≤ divisorCount n :=
  Nat.cast_nonneg _

theorem divisorCount_apply_one : divisorCount 1 = 1 := by simp

theorem aCoeff_mul_divisorCount_nonneg (k n : ℕ) : 0 ≤ (aCoeff k * divisorCount) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg (aCoeff_nonneg k x.1) (divisorCount_nonneg x.2)

theorem aCoeff_mul_divisorCount_apply_one (k : ℕ) : (aCoeff k * divisorCount) 1 = 0 := by
  rw [ArithmeticFunction.mul_apply]
  simp

/-- Support bound for `aCoeff k * divisorCount`: if `n < 2 ^ k`, then
`(aCoeff k * divisorCount) n = 0`. -/
theorem aCoeff_mul_divisorCount_eq_zero_of_lt_two_pow {k n : ℕ} (hn : n < 2 ^ k) :
    (aCoeff k * divisorCount) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hx1_le : x.1 ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp hx).2)
      (Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx))
  rw [aCoeff_eq_zero_of_lt_two_pow (lt_of_le_of_lt hx1_le hn), zero_mul]

/-- Sharp pointwise upper bound for the convolution `aCoeff k * divisorCount`:
`(aCoeff k * divisorCount) n ≤ (log n) ^ (k + 1) * divisorCount n`. -/
theorem aCoeff_mul_divisorCount_le (k n : ℕ) :
    (aCoeff k * divisorCount) n ≤ (Real.log n) ^ (k + 1) * divisorCount n := by
  rw [divisorCount_eq_zeta_mul_zeta, ← mul_assoc, ArithmeticFunction.coe_mul_zeta_apply]
  have hle :
      ∑ d ∈ n.divisors, (aCoeff k * (ζ : ArithmeticFunction ℝ)) d ≤
        ∑ _d ∈ n.divisors, (Real.log n) ^ (k + 1) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
    have hd_le : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
      (Nat.dvd_of_mem_divisors hd)
    exact (sum_divisors_aCoeff_le k d).trans
      (pow_le_pow_left₀ (Real.log_natCast_nonneg d)
        (Real.log_le_log hd_pos (Nat.cast_le.mpr hd_le)) (k + 1))
  calc
    ∑ d ∈ n.divisors, (aCoeff k * (ζ : ArithmeticFunction ℝ)) d
      ≤ ∑ _d ∈ n.divisors, (Real.log n) ^ (k + 1) := hle
    _ = ((Nat.divisors n).card : ℝ) * (Real.log n) ^ (k + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Real.log n) ^ (k + 1) * ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) n := by
        rw [← divisorCount_eq_zeta_mul_zeta, divisorCount_apply, mul_comm]

/-! ### Dirichlet series identities on `Re s > 1` -/

private lemma ofReal_mul_eq_convolution (f g : ArithmeticFunction ℝ) :
    (fun n ↦ ((f * g) n : ℂ)) =
      LSeries.convolution (fun n ↦ (f n : ℂ)) (fun n ↦ (g n : ℂ)) := by
  ext n
  simp [ArithmeticFunction.mul_apply, LSeries.convolution_def]

private lemma ofReal_zeta_eq :
    (fun n ↦ (((ζ : ArithmeticFunction ℝ) n : ℝ) : ℂ)) = fun n ↦ ((ζ n : ℕ) : ℂ) := by
  ext n
  by_cases hn : n = 0 <;> simp [hn]

private lemma ofReal_one_eq_delta :
    (fun n ↦ (((1 : ArithmeticFunction ℝ) n : ℝ) : ℂ)) = LSeries.delta := by
  ext n
  by_cases hn : n = 1 <;> simp [LSeries.delta, hn]

private lemma LSeriesSummable_delta (s : ℂ) : LSeriesSummable LSeries.delta s := by
  rw [LSeriesSummable]
  refine summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_
  have hn1 : n ≠ 1 := by simpa using hn
  simp [LSeries.term_delta, hn1]

private lemma LSeries_vonMangoldt_eq_neg_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (Λ n : ℂ)) s = -logDeriv riemannZeta s := by
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div, ← logDeriv_apply]

/-- The Dirichlet series of `divisorCount` converges absolutely for `1 < s.re`. -/
theorem LSeriesSummable_divisorCount {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (divisorCount n : ℂ)) s := by
  rw [divisorCount_eq_zeta_mul_zeta, ofReal_mul_eq_convolution, ofReal_zeta_eq]
  have hζ := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  exact hζ.convolution hζ

/-- The Dirichlet series of `divisorCount` equals `riemannZeta s ^ 2` for `1 < s.re`. -/
theorem LSeries_divisorCount {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (divisorCount n : ℂ)) s = riemannZeta s ^ 2 := by
  rw [divisorCount_eq_zeta_mul_zeta, ofReal_mul_eq_convolution, ofReal_zeta_eq]
  have hζ := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  rw [LSeries_convolution' hζ hζ, ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, sq]

/-- The Dirichlet series of `vonMangoldtPow k` converges absolutely for `1 < s.re`. -/
theorem LSeriesSummable_vonMangoldtPow (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (vonMangoldtPow k n : ℂ)) s := by
  induction k with
  | zero =>
    rw [vonMangoldtPow_zero, ofReal_one_eq_delta]
    exact LSeriesSummable_delta s
  | succ k ih =>
    rw [vonMangoldtPow_succ, ofReal_mul_eq_convolution]
    exact ih.convolution (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)

/-- The Dirichlet series of `vonMangoldtPow k` equals `(-logDeriv riemannZeta s) ^ k`
for `1 < s.re`. -/
theorem LSeries_vonMangoldtPow (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (vonMangoldtPow k n : ℂ)) s = (-logDeriv riemannZeta s) ^ k := by
  induction k with
  | zero =>
    rw [vonMangoldtPow_zero, ofReal_one_eq_delta, pow_zero]
    exact congrFun LSeries_delta s
  | succ k ih =>
    rw [vonMangoldtPow_succ, ofReal_mul_eq_convolution,
      LSeries_convolution' (LSeriesSummable_vonMangoldtPow k hs)
        (ArithmeticFunction.LSeriesSummable_vonMangoldt hs),
      ih, LSeries_vonMangoldt_eq_neg_logDeriv hs, pow_succ]

private lemma abscissaOfAbsConv_vonMangoldt_le_one :
    LSeries.abscissaOfAbsConv (fun n ↦ (Λ n : ℂ)) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hy ↦
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hy)

private lemma ofReal_vonMangoldtLog_eq_logMul :
    (fun n ↦ (vonMangoldtLog n : ℂ)) = LSeries.logMul (fun n ↦ (Λ n : ℂ)) := by
  ext n
  simp [LSeries.logMul, Complex.ofReal_log (Nat.cast_nonneg n), mul_comm]

/-- The Dirichlet series of `vonMangoldtLog` converges absolutely for `1 < s.re`. -/
theorem LSeriesSummable_vonMangoldtLog {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (vonMangoldtLog n : ℂ)) s := by
  rw [ofReal_vonMangoldtLog_eq_logMul]
  exact LSeriesSummable_logMul_of_lt_re
    (abscissaOfAbsConv_vonMangoldt_le_one.trans_lt (by exact_mod_cast hs))

/-- The Dirichlet series of `vonMangoldtLog` equals `deriv (logDeriv riemannZeta) s`
for `1 < s.re`. -/
theorem LSeries_vonMangoldtLog {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (vonMangoldtLog n : ℂ)) s = deriv (logDeriv riemannZeta) s := by
  have habsc : LSeries.abscissaOfAbsConv (fun n ↦ (Λ n : ℂ)) < s.re :=
    abscissaOfAbsConv_vonMangoldt_le_one.trans_lt (by exact_mod_cast hs)
  have hderiv_L : deriv (LSeries (fun n ↦ (Λ n : ℂ))) s =
      -LSeries (fun n ↦ (vonMangoldtLog n : ℂ)) s := by
    rw [ofReal_vonMangoldtLog_eq_logMul]
    exact LSeries_deriv habsc
  have hev : LSeries (fun n ↦ (Λ n : ℂ)) =ᶠ[nhds s] -logDeriv riemannZeta :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | 1 < z.re}, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs,
        fun _ hz ↦ LSeries_vonMangoldt_eq_neg_logDeriv hz⟩
  have hderiv_eq : deriv (LSeries (fun n ↦ (Λ n : ℂ))) s = -deriv (logDeriv riemannZeta) s := by
    rw [hev.deriv_eq, deriv.neg]
  exact neg_inj.mp (hderiv_L.symm.trans hderiv_eq)

/-- The Dirichlet series of `aCoeff k` converges absolutely for `1 < s.re`. -/
theorem LSeriesSummable_aCoeff (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (aCoeff k n : ℂ)) s := by
  cases k with
  | zero =>
    simp only [aCoeff_zero, zero_apply, Complex.ofReal_zero]
    exact LSeriesSummable_zero
  | succ k =>
    rw [aCoeff_succ, ofReal_mul_eq_convolution]
    exact (LSeriesSummable_vonMangoldtLog hs).convolution (LSeriesSummable_vonMangoldtPow k hs)

/-- For `1 ≤ k` and `1 < s.re`, the Dirichlet series of `aCoeff k` equals
`deriv (logDeriv riemannZeta) s * (-logDeriv riemannZeta s) ^ (k - 1)`. -/
theorem LSeries_aCoeff {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (aCoeff k n : ℂ)) s =
      deriv (logDeriv riemannZeta) s * (-logDeriv riemannZeta s) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [aCoeff_succ, ofReal_mul_eq_convolution,
    LSeries_convolution' (LSeriesSummable_vonMangoldtLog hs) (LSeriesSummable_vonMangoldtPow m hs),
    LSeries_vonMangoldtLog hs, LSeries_vonMangoldtPow m hs, Nat.add_sub_cancel]

/-- The Dirichlet series of `aCoeff k * divisorCount` converges absolutely for `1 < s.re`. -/
theorem LSeriesSummable_aCoeff_mul_divisorCount (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) s := by
  rw [ofReal_mul_eq_convolution]
  exact (LSeriesSummable_aCoeff k hs).convolution (LSeriesSummable_divisorCount hs)

/-- For `1 ≤ k` and `1 < s.re`, the Dirichlet series of `aCoeff k * divisorCount` equals
`deriv (logDeriv riemannZeta) s * (-logDeriv riemannZeta s) ^ (k - 1) * riemannZeta s ^ 2`. -/
theorem LSeries_aCoeff_mul_divisorCount {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ ((aCoeff k * divisorCount) n : ℂ)) s =
      deriv (logDeriv riemannZeta) s * (-logDeriv riemannZeta s) ^ (k - 1) * riemannZeta s ^ 2 := by
  rw [ofReal_mul_eq_convolution,
    LSeries_convolution' (LSeriesSummable_aCoeff k hs) (LSeriesSummable_divisorCount hs),
    LSeries_aCoeff hk hs, LSeries_divisorCount hs]

/-- The Dirichlet series of `Λ * divisorCount` converges absolutely for `1 < s.re`. -/
theorem LSeriesSummable_vonMangoldt_mul_divisorCount {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ ((Λ * divisorCount) n : ℂ)) s := by
  rw [ofReal_mul_eq_convolution]
  exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).convolution
    (LSeriesSummable_divisorCount hs)

/-- For `1 < s.re`, the Dirichlet series of `Λ * divisorCount` equals
`-logDeriv riemannZeta s * riemannZeta s ^ 2`. -/
theorem LSeries_vonMangoldt_mul_divisorCount {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ ((Λ * divisorCount) n : ℂ)) s =
      -logDeriv riemannZeta s * riemannZeta s ^ 2 := by
  rw [ofReal_mul_eq_convolution,
    LSeries_convolution' (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
      (LSeriesSummable_divisorCount hs),
    LSeries_vonMangoldt_eq_neg_logDeriv hs, LSeries_divisorCount hs]

/-! ### Geometric Dirichlet series expansion and Fubini swap -/

/-- The weighted Dirichlet coefficient `a(n, w) = -Λ(n) + ∑' k, a_{k+1}(n) / w ^ (k + 1)`. -/
noncomputable def dirichletCoeff (w : ℂ) (n : ℕ) : ℂ :=
  -(Λ n : ℂ) + ∑' k : ℕ, (aCoeff (k + 1) n : ℂ) / w ^ (k + 1)

theorem dirichletCoeff_def (w : ℂ) (n : ℕ) :
    dirichletCoeff w n = -(Λ n : ℂ) + ∑' k : ℕ, (aCoeff (k + 1) n : ℂ) / w ^ (k + 1) := rfl

@[simp]
theorem dirichletCoeff_zero (w : ℂ) : dirichletCoeff w 0 = 0 := by simp [dirichletCoeff]

@[simp]
theorem dirichletCoeff_one (w : ℂ) : dirichletCoeff w 1 = 0 := by simp [dirichletCoeff]

/-- For every `n` and `w`, `dirichletCoeff w n` reduces to a finite sum up to `Nat.log 2 n`. -/
theorem dirichletCoeff_eq_sum_Icc (w : ℂ) (n : ℕ) :
    dirichletCoeff w n =
      -(Λ n : ℂ) + ∑ k ∈ Finset.Icc 1 (Nat.log 2 n), (aCoeff k n : ℂ) / w ^ k := by
  rw [dirichletCoeff_def, tsum_aCoeff_div_pow_eq_sum_Icc]

private lemma add_logDeriv_ne_zero {s w : ℂ} (hw : ‖logDeriv riemannZeta s‖ < ‖w‖) :
    w + logDeriv riemannZeta s ≠ 0 := by
  intro h
  have hweq : w = -logDeriv riemannZeta s := eq_neg_of_add_eq_zero_left h
  rw [hweq, norm_neg] at hw
  exact lt_irrefl _ hw

private lemma norm_neg_logDeriv_div_lt_one {s w : ℂ} (hw : ‖logDeriv riemannZeta s‖ < ‖w‖) :
    ‖-logDeriv riemannZeta s / w‖ < 1 := by
  rw [norm_div, norm_neg, div_lt_one ((norm_nonneg _).trans_lt hw)]
  exact hw

/-- Algebraic decomposition of `(ζ''(s) + w ζ'(s)) / (ζ'(s) + w ζ(s))` in terms of
`logDeriv riemannZeta s` and `deriv (logDeriv riemannZeta) s`. -/
theorem deriv_deriv_riemannZeta_add_mul_div {s w : ℂ} (hs : 1 < s.re)
    (hw : ‖logDeriv riemannZeta s‖ < ‖w‖) :
    (deriv (deriv riemannZeta) s + w * deriv riemannZeta s) /
        (deriv riemannZeta s + w * riemannZeta s) =
      logDeriv riemannZeta s + deriv (logDeriv riemannZeta) s / (w + logDeriv riemannZeta s) := by
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hs; exact lt_irrefl 1 hs
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hanal : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
  have hderiv_ld : deriv (logDeriv riemannZeta) s =
      (deriv (deriv riemannZeta) s * riemannZeta s - deriv riemannZeta s * deriv riemannZeta s) /
        riemannZeta s ^ 2 :=
    deriv_fun_div hanal.deriv.differentiableAt hanal.differentiableAt hζ_ne
  have hsum_ne : w + logDeriv riemannZeta s ≠ 0 := add_logDeriv_ne_zero hw
  have hden_ne : deriv riemannZeta s + w * riemannZeta s ≠ 0 := by
    intro h
    apply hsum_ne
    have hmul : (w + logDeriv riemannZeta s) * riemannZeta s = 0 := by
      rw [add_mul, logDeriv_apply, div_mul_cancel₀ _ hζ_ne, add_comm]
      exact h
    exact (mul_eq_zero.mp hmul).resolve_right hζ_ne
  have hden_ne' : w * riemannZeta s + deriv riemannZeta s ≠ 0 := by rwa [add_comm]
  rw [logDeriv_apply] at hsum_ne
  rw [hderiv_ld, logDeriv_apply]
  field_simp [hζ_ne, hsum_ne, hden_ne, hden_ne']
  ring

/-- Summability of the geometric Dirichlet-series expansion terms for
`‖logDeriv riemannZeta s‖ < ‖w‖`. -/
theorem summable_inv_pow_mul_LSeries_aCoeff {s w : ℂ} (hs : 1 < s.re)
    (hw : ‖logDeriv riemannZeta s‖ < ‖w‖) :
    Summable fun k : ℕ ↦ (w ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s := by
  have hgeom := (summable_geometric_of_norm_lt_one (norm_neg_logDeriv_div_lt_one hw)).mul_left
    (w⁻¹ * deriv (logDeriv riemannZeta) s)
  refine hgeom.congr fun k ↦ ?_
  rw [LSeries_aCoeff (by omega : 1 ≤ k + 1) hs, Nat.add_sub_cancel, div_pow, pow_succ', mul_inv]
  ring

/-- Geometric series expansion of `logDeriv riemannZeta s + deriv (logDeriv riemannZeta) s /
(w + logDeriv riemannZeta s)` as a series of `LSeries` of `aCoeff`. -/
theorem logDeriv_riemannZeta_add_deriv_div_eq_tsum_LSeries {s w : ℂ} (hs : 1 < s.re)
    (hw : ‖logDeriv riemannZeta s‖ < ‖w‖) :
    logDeriv riemannZeta s + deriv (logDeriv riemannZeta) s / (w + logDeriv riemannZeta s) =
      -LSeries (fun n ↦ (Λ n : ℂ)) s +
        ∑' k : ℕ, (w ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s := by
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg _).trans_lt hw).ne'
  have hsum_ne : w + logDeriv riemannZeta s ≠ 0 := add_logDeriv_ne_zero hw
  have hq : ‖-logDeriv riemannZeta s / w‖ < 1 := norm_neg_logDeriv_div_lt_one hw
  have hfirst : logDeriv riemannZeta s = -LSeries (fun n ↦ (Λ n : ℂ)) s := by
    rw [LSeries_vonMangoldt_eq_neg_logDeriv hs, neg_neg]
  have hsecond :
      deriv (logDeriv riemannZeta) s / (w + logDeriv riemannZeta s) =
        ∑' k : ℕ, (w ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s := by
    have halg : (w + logDeriv riemannZeta s)⁻¹ = w⁻¹ * (1 - -logDeriv riemannZeta s / w)⁻¹ := by
      field_simp [hw_ne, hsum_ne]
      ring
    calc
      deriv (logDeriv riemannZeta) s / (w + logDeriv riemannZeta s)
        = (w⁻¹ * deriv (logDeriv riemannZeta) s) * (1 - -logDeriv riemannZeta s / w)⁻¹ := by
          rw [div_eq_mul_inv, halg]; ring
      _ = (w⁻¹ * deriv (logDeriv riemannZeta) s) *
            ∑' k : ℕ, (-logDeriv riemannZeta s / w) ^ k := by
          rw [tsum_geometric_of_norm_lt_one hq]
      _ = ∑' k : ℕ,
            (w⁻¹ * deriv (logDeriv riemannZeta) s) * (-logDeriv riemannZeta s / w) ^ k := by
          rw [← tsum_mul_left]
      _ = ∑' k : ℕ, (w ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s := by
          refine tsum_congr fun k ↦ ?_
          rw [LSeries_aCoeff (by omega : 1 ≤ k + 1) hs, Nat.add_sub_cancel, div_pow, pow_succ',
            mul_inv]
          ring
  exact congrArg₂ (· + ·) hfirst hsecond

/-- Combined expansion of `(ζ''(s) + w ζ'(s)) / (ζ'(s) + w ζ(s))` into `-L(Λ, s)` plus the
geometric series of `w ^ (-(k + 1)) * L(a_{k+1}, s)` for `1 < s.re` and
`‖logDeriv riemannZeta s‖ < ‖w‖`. -/
theorem deriv_deriv_riemannZeta_add_mul_div_eq_tsum_LSeries {s w : ℂ} (hs : 1 < s.re)
    (hw : ‖logDeriv riemannZeta s‖ < ‖w‖) :
    (deriv (deriv riemannZeta) s + w * deriv riemannZeta s) /
        (deriv riemannZeta s + w * riemannZeta s) =
      -LSeries (fun n ↦ (Λ n : ℂ)) s +
        ∑' k : ℕ, (w ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s :=
  (deriv_deriv_riemannZeta_add_mul_div hs hw).trans
    (logDeriv_riemannZeta_add_deriv_div_eq_tsum_LSeries hs hw)

private lemma LSeries_ofReal_eq_ofReal_tsum {f : ArithmeticFunction ℝ} {σ : ℝ} :
    LSeries (fun n ↦ (f n : ℂ)) (σ : ℂ) = ↑(∑' n : ℕ, f n / (n : ℝ) ^ σ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n),
      Complex.ofReal_natCast]

private lemma norm_term_ofReal_nonneg {f : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n)
    (s : ℂ) (n : ℕ) :
    ‖LSeries.term (fun m ↦ (f m : ℂ)) s n‖ = f n / (n : ℝ) ^ s.re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.norm_real, Real.norm_of_nonneg (hf n)]

/-- On the real half-line `1 < σ`, `(-logDeriv riemannZeta σ).re = ∑' n, Λ n / n ^ σ`. -/
theorem neg_logDeriv_riemannZeta_ofReal_re {σ : ℝ} (hσ : 1 < σ) :
    (-logDeriv riemannZeta (σ : ℂ)).re = ∑' n : ℕ, Λ n / (n : ℝ) ^ σ := by
  have hre : 1 < (σ : ℂ).re := by simpa using hσ
  rw [← LSeries_vonMangoldt_eq_neg_logDeriv hre, LSeries_ofReal_eq_ofReal_tsum, Complex.ofReal_re]

/-- For `1 < s.re`, `‖logDeriv riemannZeta s‖ ≤ (-logDeriv riemannZeta (s.re : ℂ)).re`. -/
theorem norm_logDeriv_riemannZeta_le_neg_re {s : ℂ} (hs : 1 < s.re) :
    ‖logDeriv riemannZeta s‖ ≤ (-logDeriv riemannZeta (s.re : ℂ)).re := by
  rw [← norm_neg, ← LSeries_vonMangoldt_eq_neg_logDeriv hs, neg_logDeriv_riemannZeta_ofReal_re hs]
  calc
    ‖LSeries (fun n ↦ (Λ n : ℂ)) s‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun m ↦ (Λ m : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
    _ = ∑' n : ℕ, Λ n / (n : ℝ) ^ s.re :=
        tsum_congr fun n ↦ norm_term_ofReal_nonneg (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
          s n

private lemma term_aCoeff_div_pow_eq (k n : ℕ) (s w : ℂ) :
    (w ^ (k + 1))⁻¹ * LSeries.term (fun m ↦ (aCoeff (k + 1) m : ℂ)) s n =
      (aCoeff (k + 1) n : ℂ) / (w ^ (k + 1) * (n : ℂ) ^ s) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn]
    ring

/-- Absolute double summability of `aCoeff (k + 1) n / (w ^ (k + 1) * n ^ s)` whenever
`1 < s.re` and `(-logDeriv riemannZeta (s.re : ℂ)).re < ‖w‖`. -/
theorem summable_prod_aCoeff_div_pow_mul_cpow {s w : ℂ} (hs : 1 < s.re)
    (hw : (-logDeriv riemannZeta (s.re : ℂ)).re < ‖w‖) :
    Summable fun p : ℕ × ℕ ↦
      (aCoeff (p.1 + 1) p.2 : ℂ) / (w ^ (p.1 + 1) * (p.2 : ℂ) ^ s) := by
  have hσ : 1 < (s.re : ℂ).re := by simpa using hs
  have hB_nonneg : 0 ≤ (-logDeriv riemannZeta (s.re : ℂ)).re := by
    rw [neg_logDeriv_riemannZeta_ofReal_re hs]
    exact tsum_nonneg fun n ↦
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s.re)
  have hw_pos : 0 < ‖w‖ := hB_nonneg.trans_lt hw
  have hA_eq : deriv (logDeriv riemannZeta) (s.re : ℂ) =
      ↑(∑' n : ℕ, vonMangoldtLog n / (n : ℝ) ^ s.re) := by
    rw [← LSeries_vonMangoldtLog hσ, LSeries_ofReal_eq_ofReal_tsum]
  have hB_eq : -logDeriv riemannZeta (s.re : ℂ) = ↑((-logDeriv riemannZeta (s.re : ℂ)).re) := by
    rw [neg_logDeriv_riemannZeta_ofReal_re hs, ← LSeries_ofReal_eq_ofReal_tsum,
      LSeries_vonMangoldt_eq_neg_logDeriv hσ]
  refine Summable.of_norm ?_
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  have hnorm_eq : ∀ k n : ℕ,
      ‖(aCoeff (k + 1) n : ℂ) / (w ^ (k + 1) * (n : ℂ) ^ s)‖ =
        (‖w‖ ^ (k + 1))⁻¹ * (aCoeff (k + 1) n / (n : ℝ) ^ s.re) := by
    intro k n
    rw [← term_aCoeff_div_pow_eq, norm_mul, norm_inv, norm_pow,
      norm_term_ofReal_nonneg (aCoeff_nonneg (k + 1)) s n]
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hsum_n : Summable fun n : ℕ ↦ aCoeff (k + 1) n / (n : ℝ) ^ s.re :=
      (LSeriesSummable_aCoeff (k + 1) hs).norm.congr fun n ↦
        norm_term_ofReal_nonneg (aCoeff_nonneg (k + 1)) s n
    exact (hsum_n.mul_left (‖w‖ ^ (k + 1))⁻¹).congr fun n ↦ (hnorm_eq k n).symm
  · have hgeom := (summable_geometric_of_lt_one (div_nonneg hB_nonneg hw_pos.le)
      ((div_lt_one hw_pos).mpr hw)).mul_left
      ((∑' n : ℕ, vonMangoldtLog n / (n : ℝ) ^ s.re) / ‖w‖)
    refine hgeom.congr fun k ↦ ?_
    have htsum_a : (∑' n : ℕ, aCoeff (k + 1) n / (n : ℝ) ^ s.re) =
        (∑' n : ℕ, vonMangoldtLog n / (n : ℝ) ^ s.re) *
          (-logDeriv riemannZeta (s.re : ℂ)).re ^ k := by
      have hL := LSeries_aCoeff (by omega : 1 ≤ k + 1) hσ
      rw [Nat.add_sub_cancel, LSeries_ofReal_eq_ofReal_tsum, hA_eq, hB_eq] at hL
      exact_mod_cast hL
    have hrew : (∑' n : ℕ, ‖(aCoeff (k + 1) n : ℂ) / (w ^ (k + 1) * (n : ℂ) ^ s)‖) =
        (‖w‖ ^ (k + 1))⁻¹ * ∑' n : ℕ, aCoeff (k + 1) n / (n : ℝ) ^ s.re := by
      simp_rw [hnorm_eq, tsum_mul_left]
    rw [hrew, htsum_a, div_pow, pow_succ', mul_inv]
    ring

private lemma LSeriesSummable_tsum_aCoeff_div_pow {s w : ℂ} (hs : 1 < s.re)
    (hw : (-logDeriv riemannZeta (s.re : ℂ)).re < ‖w‖) :
    LSeriesSummable (fun n ↦ ∑' k : ℕ, (aCoeff (k + 1) n : ℂ) / w ^ (k + 1)) s := by
  refine (summable_prod_aCoeff_div_pow_mul_cpow hs hw).prod_symm.prod.congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, ← tsum_div_const]
    exact tsum_congr fun k ↦ (div_div _ _ _).symm

/-- The Dirichlet series of `dirichletCoeff w` converges absolutely whenever `1 < s.re` and
`(-logDeriv riemannZeta (s.re : ℂ)).re < ‖w‖`. -/
theorem LSeriesSummable_dirichletCoeff {s w : ℂ} (hs : 1 < s.re)
    (hw : (-logDeriv riemannZeta (s.re : ℂ)).re < ‖w‖) :
    LSeriesSummable (dirichletCoeff w) s := by
  change LSeriesSummable
    ((fun n ↦ -(Λ n : ℂ)) + (fun n ↦ ∑' k : ℕ, (aCoeff (k + 1) n : ℂ) / w ^ (k + 1))) s
  exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).neg.add
    (LSeriesSummable_tsum_aCoeff_div_pow hs hw)

/-- Fubini evaluation of `LSeries (dirichletCoeff w) s`: for `1 < s.re` and
`(-logDeriv riemannZeta (s.re : ℂ)).re < ‖w‖`, `LSeries (dirichletCoeff w) s` equals
`(ζ''(s) + w ζ'(s)) / (ζ'(s) + w ζ(s))`. -/
theorem LSeries_dirichletCoeff {s w : ℂ} (hs : 1 < s.re)
    (hw : (-logDeriv riemannZeta (s.re : ℂ)).re < ‖w‖) :
    LSeries (dirichletCoeff w) s =
      (deriv (deriv riemannZeta) s + w * deriv riemannZeta s) /
        (deriv riemannZeta s + w * riemannZeta s) := by
  have hw_norm : ‖logDeriv riemannZeta s‖ < ‖w‖ :=
    (norm_logDeriv_riemannZeta_le_neg_re hs).trans_lt hw
  have hprod := summable_prod_aCoeff_div_pow_mul_cpow hs hw
  have htail_sum := LSeriesSummable_tsum_aCoeff_div_pow hs hw
  have hhead_sum : LSeriesSummable (-(fun n ↦ (Λ n : ℂ))) s :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).neg
  have hsplit :
      LSeries (dirichletCoeff w) s =
        -LSeries (fun n ↦ (Λ n : ℂ)) s +
          LSeries (fun n ↦ ∑' k : ℕ, (aCoeff (k + 1) n : ℂ) / w ^ (k + 1)) s := by
    change LSeries
      (-(fun n ↦ (Λ n : ℂ)) + (fun n ↦ ∑' k : ℕ, (aCoeff (k + 1) n : ℂ) / w ^ (k + 1))) s = _
    rw [LSeries_add hhead_sum htail_sum, LSeries_neg]
  have hswap :
      LSeries (fun n ↦ ∑' k : ℕ, (aCoeff (k + 1) n : ℂ) / w ^ (k + 1)) s =
        ∑' k : ℕ, (w ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s := by
    calc
      LSeries (fun n ↦ ∑' k : ℕ, (aCoeff (k + 1) n : ℂ) / w ^ (k + 1)) s
        = ∑' n : ℕ, ∑' k : ℕ, (aCoeff (k + 1) n : ℂ) / (w ^ (k + 1) * (n : ℂ) ^ s) := by
          refine tsum_congr fun n ↦ ?_
          rcases eq_or_ne n 0 with rfl | hn
          · simp
          · rw [LSeries.term_of_ne_zero hn, ← tsum_div_const]
            exact tsum_congr fun k ↦ div_div _ _ _
      _ = ∑' k : ℕ, ∑' n : ℕ, (aCoeff (k + 1) n : ℂ) / (w ^ (k + 1) * (n : ℂ) ^ s) :=
          hprod.tsum_comm
      _ = ∑' k : ℕ, (w ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s := by
          refine tsum_congr fun k ↦ ?_
          rw [LSeries, ← tsum_mul_left]
          exact tsum_congr fun n ↦ (term_aCoeff_div_pow_eq k n s w).symm
  rw [hsplit, hswap, deriv_deriv_riemannZeta_add_mul_div_eq_tsum_LSeries hs hw_norm]

/-- Explicit `tsum` form of `LSeries_dirichletCoeff`: for `1 < s.re` and
`(-logDeriv riemannZeta (s.re : ℂ)).re < ‖w‖`,
`(ζ''(s) + w ζ'(s)) / (ζ'(s) + w ζ(s)) = ∑' n, dirichletCoeff w n / n ^ s`. -/
theorem deriv_deriv_riemannZeta_add_mul_div_eq_tsum_dirichletCoeff {s w : ℂ} (hs : 1 < s.re)
    (hw : (-logDeriv riemannZeta (s.re : ℂ)).re < ‖w‖) :
    (deriv (deriv riemannZeta) s + w * deriv riemannZeta s) /
        (deriv riemannZeta s + w * riemannZeta s) =
      ∑' n : ℕ, dirichletCoeff w n / (n : ℂ) ^ s := by
  rw [← LSeries_dirichletCoeff hs hw, LSeries_def₀ (dirichletCoeff_zero w)]

/-! ### Summatory function `partialSumAk` and tuple expansion -/

/-- The finite set of ordered `k`-tuples of positive integers whose product equals `n`. -/
def mulFactorizations (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter fun f ↦ ∏ i, f i = n

theorem mulFactorizations_def (k n : ℕ) :
    mulFactorizations k n =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter fun f ↦ ∏ i, f i = n := rfl

@[simp]
theorem mem_mulFactorizations {k n : ℕ} {f : Fin k → ℕ} :
    f ∈ mulFactorizations k n ↔ ∏ i, f i = n ∧ 0 < n := by
  rw [mulFactorizations, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hmem, hprod⟩
    refine ⟨hprod, ?_⟩
    rw [← hprod]
    exact Finset.prod_pos fun i _ ↦ (Finset.mem_Icc.mp (hmem i)).1
  · rintro ⟨hprod, hpos⟩
    refine ⟨fun i ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩, hprod⟩
    · by_contra h0
      have hzero : ∏ j, f j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by omega)
      omega
    · have hdvd : f i ∣ ∏ j, f j := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
      rw [hprod] at hdvd
      exact Nat.le_of_dvd hpos hdvd

/-- The finite set of pairs `(n : Fin k → ℕ, m : ℕ)` satisfying `1 ≤ (∏ i, n i) * m ≤ N`. -/
def akTuples (k N : ℕ) : Finset ((Fin k → ℕ) × ℕ) :=
  ((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 N) ×ˢ Finset.Icc 1 N).filter
    fun p ↦ (∏ i, p.1 i) * p.2 ≤ N

theorem akTuples_def (k N : ℕ) :
    akTuples k N =
      ((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 N) ×ˢ Finset.Icc 1 N).filter
        fun p ↦ (∏ i, p.1 i) * p.2 ≤ N := rfl

@[simp]
theorem mem_akTuples {k N : ℕ} {p : (Fin k → ℕ) × ℕ} :
    p ∈ akTuples k N ↔ 1 ≤ (∏ i, p.1 i) * p.2 ∧ (∏ i, p.1 i) * p.2 ≤ N := by
  rw [akTuples, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨h1, h2⟩, hle⟩
    refine ⟨?_, hle⟩
    exact Nat.mul_pos (Finset.prod_pos fun i _ ↦ (Finset.mem_Icc.mp (h1 i)).1)
      (Finset.mem_Icc.mp h2).1
  · rintro ⟨h1, hle⟩
    have hpos : 0 < (∏ i, p.1 i) * p.2 := h1
    have hprod_pos : 0 < ∏ i, p.1 i := Nat.pos_of_mul_pos_right hpos
    have hm_pos : 0 < p.2 := Nat.pos_of_mul_pos_left hpos
    refine ⟨⟨fun i ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨hm_pos, ?_⟩⟩, hle⟩
    · by_contra h0
      have hzero : ∏ j, p.1 j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by omega)
      omega
    · have hdvd : p.1 i ∣ (∏ j, p.1 j) * p.2 :=
        dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem p.1 (Finset.mem_univ i)) p.2
      exact (Nat.le_of_dvd hpos hdvd).trans hle
    · exact (Nat.le_mul_of_pos_left p.2 hprod_pos).trans hle

private lemma sum_mulFactorizations_succ {k n : ℕ} (F : (Fin (k + 1) → ℕ) → ℝ) :
    ∑ f ∈ mulFactorizations (k + 1) n, F f =
      ∑ x ∈ n.divisorsAntidiagonal, ∑ g ∈ mulFactorizations k x.2, F (Fin.cons x.1 g) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun f _ ↦ ⟨(f 0, ∏ i : Fin k, f i.succ), Fin.tail f⟩) ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_mulFactorizations] at hf
    rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, mem_mulFactorizations]
    have hprod : f 0 * ∏ i : Fin k, f i.succ = n := by simpa [Fin.prod_univ_succ] using hf.1
    exact ⟨⟨hprod, hf.2.ne'⟩, ⟨rfl, Nat.pos_of_mul_pos_left (hprod.symm ▸ hf.2)⟩⟩
  · intro f₁ _ f₂ _ h
    have h0 : f₁ 0 = f₂ 0 := congrArg (fun p ↦ p.1.1) h
    have htail : Fin.tail f₁ = Fin.tail f₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    ext i
    exact Fin.cases h0 (fun j ↦ congrFun htail j) i
  · intro ⟨⟨a, b⟩, g⟩ hmem
    rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, mem_mulFactorizations] at hmem
    refine ⟨Fin.cons a g, ?_, ?_⟩
    · rw [mem_mulFactorizations]
      refine ⟨?_, Nat.pos_of_ne_zero hmem.1.2⟩
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simpa [Fin.cons_succ, hmem.2.1] using hmem.1.1
    · refine Sigma.mk.inj_iff.mpr ⟨?_, by simp⟩
      exact Prod.ext (by simp) (by simpa [Fin.cons_succ] using hmem.2.1)
  · intro f _
    simp [Fin.cons_self_tail]

/-- Tuple-product expansion of `vonMangoldtPow k`:
`vonMangoldtPow k n = ∑ f ∈ mulFactorizations k n, ∏ i, Λ (f i)`. -/
theorem vonMangoldtPow_eq_sum_mulFactorizations (k n : ℕ) :
    vonMangoldtPow k n = ∑ f ∈ mulFactorizations k n, ∏ i : Fin k, Λ (f i) := by
  induction k generalizing n with
  | zero =>
    rw [vonMangoldtPow_zero, ArithmeticFunction.one_apply]
    by_cases hn : n = 1
    · subst hn
      have hset : mulFactorizations 0 1 = {Fin.elim0} := by
        ext f; simp [Subsingleton.elim f Fin.elim0]
      simp [hset]
    · have hset : mulFactorizations 0 n = ∅ := by ext f; simp [Ne.symm hn]
      simp [hn, hset]
  | succ k ih =>
    rw [vonMangoldtPow_succ', ArithmeticFunction.mul_apply, sum_mulFactorizations_succ]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ih x.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]

/-- Tuple-product expansion of `aCoeff (k + 1)`:
`aCoeff (k + 1) n = ∑ f ∈ mulFactorizations (k + 1) n, log (f 0) * ∏ i, Λ (f i)`. -/
theorem aCoeff_succ_eq_sum_mulFactorizations (k n : ℕ) :
    aCoeff (k + 1) n =
      ∑ f ∈ mulFactorizations (k + 1) n, Real.log (f 0) * ∏ i : Fin (k + 1), Λ (f i) := by
  rw [aCoeff_succ, ArithmeticFunction.mul_apply, sum_mulFactorizations_succ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [vonMangoldtPow_eq_sum_mulFactorizations k x.2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [vonMangoldtLog_apply, Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  ring

/-- The partial summatory function `A_k(x) = ∑_{1 ≤ n ≤ ⌊x⌋₊} (a_k * d)(n)`. -/
noncomputable def partialSumAk (k : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (aCoeff k * divisorCount) n

theorem partialSumAk_def (k : ℕ) (x : ℝ) :
    partialSumAk k x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (aCoeff k * divisorCount) n := rfl

@[simp]
theorem partialSumAk_zero (x : ℝ) : partialSumAk 0 x = 0 := by simp [partialSumAk]

theorem partialSumAk_nonneg (k : ℕ) (x : ℝ) : 0 ≤ partialSumAk k x :=
  Finset.sum_nonneg fun n _ ↦ aCoeff_mul_divisorCount_nonneg k n

/-- Tuple representation of `partialSumAk (k + 1) x`: the partial sum over `1 ≤ n ≤ ⌊x⌋₊` of
`(aCoeff (k + 1) * divisorCount) n` equals the sum over tuples `(n : Fin (k + 1) → ℕ, m : ℕ)`
with `1 ≤ (∏ i, n i) * m ≤ ⌊x⌋₊` of `log (n 0) * (∏ i, Λ (n i)) * divisorCount m`. -/
theorem partialSumAk_succ_eq_sum_tuples (k : ℕ) (x : ℝ) :
    partialSumAk (k + 1) x =
      ∑ p ∈ akTuples (k + 1) ⌊x⌋₊,
        Real.log (p.1 0) * (∏ i : Fin (k + 1), Λ (p.1 i)) * divisorCount p.2 := by
  rw [partialSumAk_def]
  have hfiber :
      ∑ p ∈ akTuples (k + 1) ⌊x⌋₊,
          Real.log (p.1 0) * (∏ i : Fin (k + 1), Λ (p.1 i)) * divisorCount p.2 =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ∑ p ∈ (akTuples (k + 1) ⌊x⌋₊).filter (fun p ↦ (∏ i, p.1 i) * p.2 = n),
            Real.log (p.1 0) * (∏ i : Fin (k + 1), Λ (p.1 i)) * divisorCount p.2 :=
    (Finset.sum_fiberwise_of_maps_to
      (g := fun p : (Fin (k + 1) → ℕ) × ℕ ↦ (∏ i, p.1 i) * p.2)
      (fun _ hp ↦ Finset.mem_Icc.mpr (mem_akTuples.mp hp)) _).symm
  rw [hfiber]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
  have hn_le : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
  rw [ArithmeticFunction.mul_apply]
  simp_rw [aCoeff_succ_eq_sum_mulFactorizations, Finset.sum_mul]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun s _ ↦ (s.2, s.1.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨⟨a, m⟩, f⟩ hs
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, mem_mulFactorizations] at hs
    simp only [Finset.mem_filter, mem_akTuples]
    have hprod : (∏ i, f i) * m = n := by rw [hs.2.1, hs.1.1]
    exact ⟨⟨by omega, by omega⟩, hprod⟩
  · intro ⟨⟨a₁, m₁⟩, f₁⟩ hs₁ ⟨⟨a₂, m₂⟩, f₂⟩ hs₂ h
    simp only [Finset.mem_sigma, mem_mulFactorizations] at hs₁ hs₂
    have hf : f₁ = f₂ := congrArg Prod.fst h
    have hm : m₁ = m₂ := congrArg Prod.snd h
    have ha : a₁ = a₂ := by rw [← hs₁.2.1, ← hs₂.2.1, hf]
    subst ha hm hf
    rfl
  · intro ⟨f, m⟩ hp
    rw [Finset.mem_filter, mem_akTuples] at hp
    refine ⟨⟨(∏ i, f i, m), f⟩, ?_, rfl⟩
    rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, mem_mulFactorizations]
    exact ⟨⟨hp.2, hn_pos.ne'⟩, ⟨rfl, Nat.pos_of_mul_pos_right (hp.2.symm ▸ hn_pos)⟩⟩

/-- Tuple representation of `partialSumAk k x` for any `1 ≤ k`: the partial sum over
`1 ≤ n ≤ ⌊x⌋₊` of `(aCoeff k * divisorCount) n` equals the sum over tuples
`(n : Fin k → ℕ, m : ℕ)` with `1 ≤ (∏ i, n i) * m ≤ ⌊x⌋₊` of
`log (n ⟨0, hk⟩) * (∏ i, Λ (n i)) * divisorCount m`. -/
theorem partialSumAk_eq_sum_tuples {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    partialSumAk k x =
      ∑ p ∈ akTuples k ⌊x⌋₊,
        Real.log (p.1 ⟨0, hk⟩) * (∏ i : Fin k, Λ (p.1 i)) * divisorCount p.2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact partialSumAk_succ_eq_sum_tuples m x

end Papers.arxiv_2411_05573
