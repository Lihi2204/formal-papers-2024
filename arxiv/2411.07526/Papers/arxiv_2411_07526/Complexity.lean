module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randolph T. Bushman, Tanya M. Tebcherani,
   Alhassan S. Yasin, "QR Sort: A Novel Non-Comparative Sorting Algorithm", arXiv:2411.07526,
   https://arxiv.org/abs/2411.07526. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2411_07526.Algorithms

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Optimization and Asymptotic Bounds for QR Sort (`arXiv:2411.07526`)

Formal proofs of Proposition 1 (`\label{OptimalDivisorTheorem_RQ}`, Section 3.2), Corollary 1
(`\label{theorem_4_bypass_quotiet}`, Section 3.3), the discrete optimality of the integer divisor
`d = ⌊√m⌋` (Figure 1, Algorithm 2), and the linear-time regime `m = O(n^2)` (Abstract, Section 5)
from Bushman, Tebcherani, and Yasin (`arXiv:2411.07526`).

## Main definitions

* `Papers.arxiv_2411_07526.qrCost`: the continuous complexity objective `f(d) = n + d + m / d`
  analyzed in Proposition 1 (`main.tex:222`).

## Main results

* `Papers.arxiv_2411_07526.hasDerivAt_qrCost`, `qrCost_deriv_eq_zero_iff`,
  `hasDerivAt_qrCost_deriv`, `qrCost_second_deriv_pos`: Equations (8)–(10) of Proposition 1.
* `Papers.arxiv_2411_07526.qrCost_sqrt_le`, `isMinOn_qrCost_sqrt`, `qrCost_sqrt_isBigO`:
  Proposition 1 (`\label{OptimalDivisorTheorem_RQ}`, `main.tex:217-242`) showing `d = √m`
  uniquely minimizes `n + d + m / d` on `(0, ∞)` and reduces complexity to `O(n + √m)`.
* `Papers.arxiv_2411_07526.natSqrt_minimizes_bucketCount`: exact discrete optimality of
  `d = Nat.sqrt m` over all positive integer divisors for the bucket count `d + ⌊(m - 1)/d⌋ + 1`.
* `Papers.arxiv_2411_07526.qrSortM_optimalDivisor_isBigO`,
  `qrSortM_linear_of_quadratic_range_isBigO`: `O(n + √m)` and `O(n)` (`m = O(n^2)`) time and
  space bounds for Algorithm 2 (`qrSortM` and `qrSortAuxSpace`).
* `Papers.arxiv_2411_07526.corollary_bypass_quotient_algorithm`,
  `corollary_bypass_quotient_isBigO`: Corollary 1 (`\label{theorem_4_bypass_quotiet}`,
  `main.tex:247-257`) showing that when `d = m + 1` and `m = O(n)`, QR Sort bypasses the quotient
  sort and executes in `O(n)` time and space.
-/

public section

namespace Papers.arxiv_2411_07526

open Asymptotics Filter

section ContinuousOptimization

/-- Continuous QR Sort complexity function `f(d) = n + d + m / d` (`main.tex:222`). -/
noncomputable def qrCost (n m d : ℝ) : ℝ :=
  n + d + m / d

/-- Semantic formula for `qrCost`. -/
theorem qrCost_eq (n m d : ℝ) : qrCost n m d = n + d + m / d := by
  rfl

/-- Equation (8) (`\label{eq_derivative}`, `main.tex:225`): first derivative
`f'(d) = 1 - m / d^2` for `d ≠ 0`. -/
theorem hasDerivAt_qrCost (n m : ℝ) {d : ℝ} (hd : d ≠ 0) :
    HasDerivAt (qrCost n m) (1 - m / d ^ 2) d := by
  have h1 : HasDerivAt (fun x : ℝ => n + x) 1 d := (hasDerivAt_id d).const_add n
  have h2 : HasDerivAt (fun x : ℝ => m / x) (-(m / d ^ 2)) d := by
    have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(d ^ 2)⁻¹) d := hasDerivAt_inv hd
    have hmul : HasDerivAt (fun x : ℝ => m * x⁻¹) (m * (-(d ^ 2)⁻¹)) d :=
      hinv.const_mul m
    convert hmul using 1
    · funext x
      exact div_eq_mul_inv m x
    · ring
  have hsum : HasDerivAt (fun x : ℝ => n + x + m / x) (1 + -(m / d ^ 2)) d := h1.add h2
  have hfun : qrCost n m = fun x : ℝ => n + x + m / x := by
    funext x
    exact qrCost_eq n m x
  rw [hfun, sub_eq_add_neg]
  exact hsum

/-- Equation (9) (`\label{eq_optimal_d}`, `main.tex:231`): for `m > 0` and `d > 0`, the critical
point equation `1 - m / d^2 = 0` holds iff `d = √m`. -/
theorem qrCost_deriv_eq_zero_iff {m d : ℝ} (hm : 0 < m) (hd : 0 < d) :
    1 - m / d ^ 2 = 0 ↔ d = Real.sqrt m := by
  have hd2 : (0 : ℝ) < d ^ 2 := sq_pos_of_pos hd
  constructor
  · intro h
    have hsq : d ^ 2 = m := by
      have hdiv : m / d ^ 2 = 1 := by linarith
      have : m = 1 * d ^ 2 := (div_eq_iff hd2.ne').mp hdiv
      linarith
    rw [← hsq, Real.sqrt_sq hd.le]
  · intro h
    rw [h, Real.sq_sqrt hm.le, div_self hm.ne', sub_self]

/-- Equation (10) (`\label{eq_second_derivative}`, `main.tex:237`): second derivative
`f''(d) = 2 * m / d^3` for `d ≠ 0`. -/
theorem hasDerivAt_qrCost_deriv (m : ℝ) {d : ℝ} (hd : d ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 - m / x ^ 2) (2 * m / d ^ 3) d := by
  have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * d) d := by
    simpa using hasDerivAt_pow 2 d
  have hinv : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * d) / (d ^ 2) ^ 2) d :=
    hpow.inv (pow_ne_zero 2 hd)
  have hmul : HasDerivAt (fun x : ℝ => m * (x ^ 2)⁻¹) (m * (-(2 * d) / (d ^ 2) ^ 2)) d :=
    hinv.const_mul m
  have hsub := (hasDerivAt_const d (1 : ℝ)).sub hmul
  convert hsub using 1
  · funext x
    simp [div_eq_mul_inv]
  · field_simp [hd]
    ring

/-- Equation (10) positivity (`main.tex:237`): `f''(d) = 2 * m / d^3 > 0` for `m > 0` and
`d > 0`, confirming strict convexity on `(0, ∞)`. -/
theorem qrCost_second_deriv_pos {m d : ℝ} (hm : 0 < m) (hd : 0 < d) :
    0 < 2 * m / d ^ 3 := by
  positivity

/-- Value at `d = √m`: `qrCost n m √m = n + 2 * √m`. -/
theorem qrCost_sqrt_eq (n : ℝ) {m : ℝ} (hm : 0 < m) :
    qrCost n m (Real.sqrt m) = n + 2 * Real.sqrt m := by
  rw [qrCost_eq]
  have hsq : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hdiv : m / Real.sqrt m = Real.sqrt m := by
    rw [div_eq_iff hsq, Real.mul_self_sqrt hm.le]
  rw [hdiv]
  ring

/-- Proposition 1 (`\label{OptimalDivisorTheorem_RQ}`, `main.tex:217-242`): for `m > 0`,
`d = √m` globally minimizes `f(d) = n + d + m / d` over all `d > 0`. -/
theorem qrCost_sqrt_le (n : ℝ) {m d : ℝ} (hm : 0 < m) (hd : 0 < d) :
    qrCost n m (Real.sqrt m) ≤ qrCost n m d := by
  rw [qrCost_sqrt_eq n hm, qrCost_eq]
  have hsq : 0 ≤ (d - Real.sqrt m) ^ 2 / d := div_nonneg (sq_nonneg _) hd.le
  have hdiff : n + d + m / d - (n + 2 * Real.sqrt m) = (d - Real.sqrt m) ^ 2 / d := by
    field_simp [hd.ne']
    ring_nf
    rw [Real.sq_sqrt hm.le]
  linarith

/-- Uniqueness of the minimizer `d = √m` on `(0, ∞)`: `qrCost n m d = qrCost n m √m ↔ d = √m`. -/
theorem qrCost_eq_sqrt_iff (n : ℝ) {m d : ℝ} (hm : 0 < m) (hd : 0 < d) :
    qrCost n m d = qrCost n m (Real.sqrt m) ↔ d = Real.sqrt m := by
  constructor
  · intro heq
    rw [qrCost_sqrt_eq n hm, qrCost_eq] at heq
    have hdiff : (d - Real.sqrt m) ^ 2 / d = 0 := by
      have hsub : n + d + m / d - (n + 2 * Real.sqrt m) = 0 := sub_eq_zero.mpr heq
      rw [← hsub]
      field_simp [hd.ne']
      ring_nf
      rw [Real.sq_sqrt hm.le]
    have hsq0 : (d - Real.sqrt m) ^ 2 = 0 := (div_eq_zero_iff.mp hdiff).resolve_right hd.ne'
    have hzero : d - Real.sqrt m = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  · intro h
    rw [h]

/-- `IsMinOn` formulation of Proposition 1: `√m` is a global minimizer of `qrCost n m` on
`Set.Ioi 0`. -/
theorem isMinOn_qrCost_sqrt (n : ℝ) {m : ℝ} (hm : 0 < m) :
    IsMinOn (qrCost n m) (Set.Ioi 0) (Real.sqrt m) :=
  fun _ hd => qrCost_sqrt_le n hm hd

/-- Asymptotic complexity reduction of Proposition 1 (`main.tex:218, 240`): at `d = √m`,
`qrCost n m √m = O(n + √m)` along any filter `l` for any family with `0 < m k`. -/
theorem qrCost_sqrt_isBigO {ι : Type*} (l : Filter ι) (n m : ι → ℕ) (hm : ∀ k, 0 < m k) :
    (fun k => qrCost (n k : ℝ) (m k : ℝ) (Real.sqrt (m k : ℝ))) =O[l]
    (fun k => (n k : ℝ) + Real.sqrt (m k : ℝ)) := by
  refine IsBigO.of_bound 2 (Eventually.of_forall fun k => ?_)
  have hmR : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (hm k)
  rw [qrCost_sqrt_eq (n k : ℝ) hmR]
  have h1 : (0 : ℝ) ≤ (n k : ℝ) + 2 * Real.sqrt (m k : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ (n k : ℝ) + Real.sqrt (m k : ℝ) := by positivity
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  have hn0 : (0 : ℝ) ≤ (n k : ℝ) := Nat.cast_nonneg (n k)
  linarith

end ContinuousOptimization

section DiscreteOptimality

/-- Helper characterizing `a / b = q` from `b * q ≤ a < b * (q + 1)`. -/
private theorem nat_div_eq_of_bounds {a b q : ℕ} (hb : 0 < b)
    (hlo : b * q ≤ a) (hhi : a < b * (q + 1)) : a / b = q := by
  have h1 := Nat.div_add_mod a b
  have h2 := Nat.mod_lt a hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : a / b + 1 ≤ q := hlt
    nlinarith
  · have hmul : b * (q + 1) ≤ b * (a / b) := Nat.mul_le_mul_left b hgt
    omega

/-- Exact discrete optimality of the integer divisor `d₀ = ⌊√m⌋ = Nat.sqrt m` (Figure 1,
`main.tex:113`, and Algorithm 2): for every positive integer range `m ≥ 1` and every positive
integer divisor `d ≥ 1`, `d₀` globally minimizes the total counting-bin count
`d + (⌊(m - 1) / d⌋ + 1)` over all `d ≥ 1`. -/
theorem natSqrt_minimizes_bucketCount {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    Nat.sqrt m + ((m - 1) / Nat.sqrt m + 1) ≤ d + ((m - 1) / d + 1) := by
  let d₀ := Nat.sqrt m
  have hd₀_pos : 0 < d₀ := Nat.sqrt_pos.mpr hm
  have hsq_le : d₀ * d₀ ≤ m := Nat.sqrt_le m
  have hlt_succ : m < (d₀ + 1) * (d₀ + 1) := Nat.lt_succ_sqrt m
  have hm1 : m - 1 + 1 = m := by omega
  let b := (m - 1) / d + 1
  have hm_le_db : m ≤ d * b := by
    have hdiv := Nat.div_add_mod (m - 1) d
    have hmod := Nat.mod_lt (m - 1) hd
    have hlt : m - 1 < d * b := by
      dsimp only [b]
      nlinarith
    omega
  have hamgm : 4 * m ≤ (d + b) * (d + b) := by
    have hsq : 0 ≤ ((d : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
    have h4 : 4 * (d * b) ≤ (d + b) * (d + b) := by nlinarith
    omega
  change d₀ + ((m - 1) / d₀ + 1) ≤ d + b
  by_cases h1 : m = d₀ * d₀
  · have hq : (m - 1) / d₀ = d₀ - 1 := by
      have hd₀1 : d₀ - 1 + 1 = d₀ := by omega
      apply nat_div_eq_of_bounds hd₀_pos
      · have hprod : d₀ * (d₀ - 1) + d₀ = d₀ * d₀ := by
          calc
            d₀ * (d₀ - 1) + d₀ = d₀ * (d₀ - 1 + 1) := by ring
            _ = d₀ * d₀ := by rw [hd₀1]
        omega
      · rw [hd₀1]
        omega
    have h2d : 2 * d₀ ≤ d + b := by nlinarith
    omega
  · by_cases h2 : m ≤ d₀ * d₀ + d₀
    · have hgt_m : d₀ * d₀ + 1 ≤ m := by omega
      have hq : (m - 1) / d₀ = d₀ := by
        apply nat_div_eq_of_bounds hd₀_pos <;> nlinarith
      have hgt : 2 * d₀ < d + b := by nlinarith
      omega
    · have hgt_m : d₀ * d₀ + d₀ + 1 ≤ m := by omega
      have hq : (m - 1) / d₀ = d₀ + 1 := by
        apply nat_div_eq_of_bounds hd₀_pos <;> nlinarith
      have hgt : 2 * d₀ + 1 < d + b := by nlinarith
      omega

/-- Concrete upper bound on the bucket count at `d = Nat.sqrt m`:
`Nat.sqrt m + (m - 1) / Nat.sqrt m ≤ 2 * Nat.sqrt m + 1`. -/
theorem natSqrt_bucketCount_le {m : ℕ} (hm : 0 < m) :
    Nat.sqrt m + (m - 1) / Nat.sqrt m ≤ 2 * Nat.sqrt m + 1 := by
  let d₀ := Nat.sqrt m
  have hd₀_pos : 0 < d₀ := Nat.sqrt_pos.mpr hm
  have hlt : m < (d₀ + 1) * (d₀ + 1) := Nat.lt_succ_sqrt m
  have hm1 : m - 1 + 1 = m := by omega
  have hdiv : (m - 1) / d₀ ≤ d₀ + 1 := by
    have h1 := Nat.div_add_mod (m - 1) d₀
    have h2 : m - 1 < d₀ * (d₀ + 2) := by nlinarith
    by_contra hgt
    have hge : d₀ + 2 ≤ (m - 1) / d₀ := by omega
    have hmul : d₀ * (d₀ + 2) ≤ d₀ * ((m - 1) / d₀) := Nat.mul_le_mul_left d₀ hge
    omega
  change d₀ + (m - 1) / d₀ ≤ 2 * d₀ + 1
  omega

/-- Cast of `Nat.sqrt m` into `ℝ` is bounded above by `Real.sqrt m`. -/
theorem natCast_natSqrt_le_realSqrt (m : ℕ) : (Nat.sqrt m : ℝ) ≤ Real.sqrt (m : ℝ) := by
  rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
  exact_mod_cast Nat.sqrt_le m

end DiscreteOptimality

section AlgorithmComplexityBounds

/-- General real-valued time bound for Algorithm 2 (`main.tex:208, 478`):
`qrSortM.time ≤ 9 * qrCost n m d = 9 * (n + d + m / d)`. -/
theorem qrSortM_time_le_qrCost {n : ℕ} (A : Fin n → ℤ) (hn : 0 < n) {d : ℕ} (hd : 0 < d) :
    ((qrSortM A hn d hd).time : ℝ) ≤ 9 * qrCost (n : ℝ) (rangePlusOne A hn : ℝ) (d : ℝ) := by
  have hnat := qrSortM_time_le A hn hd
  have hdiv : (((rangePlusOne A hn - 1) / d : ℕ) : ℝ) ≤ (rangePlusOne A hn : ℝ) / (d : ℝ) := by
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [le_div_iff₀ hdR]
    have hmul : (rangePlusOne A hn - 1) / d * d ≤ rangePlusOne A hn :=
      (Nat.div_mul_le_self _ d).trans (Nat.sub_le _ 1)
    exact_mod_cast hmul
  have hcast : ((qrSortM A hn d hd).time : ℝ) ≤
      7 * (n : ℝ) + (d : ℝ) + (((rangePlusOne A hn - 1) / d : ℕ) : ℝ) + 2 := by
    exact_mod_cast hnat
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hmd0 : (0 : ℝ) ≤ (rangePlusOne A hn : ℝ) / (d : ℝ) := by positivity
  rw [qrCost_eq]
  linarith

/-- General real-valued auxiliary-space bound for Algorithm 2 (`main.tex:208`):
`qrSortAuxSpace n m d ≤ 3 * qrCost n m d = 3 * (n + d + m / d)`. -/
theorem qrSortAuxSpace_le_qrCost {n m d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    (qrSortAuxSpace n m d : ℝ) ≤ 3 * qrCost (n : ℝ) (m : ℝ) (d : ℝ) := by
  have hnat := qrSortAuxSpace_le n m d
  have hdiv : (((m - 1) / d : ℕ) : ℝ) ≤ (m : ℝ) / (d : ℝ) := by
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [le_div_iff₀ hdR]
    have hmul : (m - 1) / d * d ≤ m := (Nat.div_mul_le_self _ d).trans (Nat.sub_le _ 1)
    exact_mod_cast hmul
  have hcast : (qrSortAuxSpace n m d : ℝ) ≤
      2 * (n : ℝ) + (d : ℝ) + (((m - 1) / d : ℕ) : ℝ) + 1 := by
    exact_mod_cast hnat
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hmd0 : (0 : ℝ) ≤ (m : ℝ) / (d : ℝ) := by positivity
  rw [qrCost_eq]
  linarith

/-- Concrete `O(n + √m)` time bound for Algorithm 2 at the integer divisor `d = Nat.sqrt m`:
`time ≤ 10 * (n + √m)`. -/
theorem qrSortM_optimalDivisor_time_le {n : ℕ} (A : Fin n → ℤ) (hn : 0 < n) :
    ((qrSortM A hn (Nat.sqrt (rangePlusOne A hn))
      (Nat.sqrt_pos.mpr (rangePlusOne_pos A hn))).time : ℝ) ≤
      10 * ((n : ℝ) + Real.sqrt (rangePlusOne A hn : ℝ)) := by
  set m := rangePlusOne A hn
  have hm : 0 < m := rangePlusOne_pos A hn
  have htime : (qrSortM A hn (Nat.sqrt m) (Nat.sqrt_pos.mpr hm)).time ≤
      7 * n + Nat.sqrt m + (m - 1) / Nat.sqrt m + 2 :=
    qrSortM_time_le A hn (Nat.sqrt_pos.mpr hm)
  have hbuck := natSqrt_bucketCount_le hm
  have hcomb : (qrSortM A hn (Nat.sqrt m) (Nat.sqrt_pos.mpr hm)).time ≤
      7 * n + 2 * Nat.sqrt m + 3 := by omega
  have hcast : ((qrSortM A hn (Nat.sqrt m) (Nat.sqrt_pos.mpr hm)).time : ℝ) ≤
      7 * (n : ℝ) + 2 * (Nat.sqrt m : ℝ) + 3 := by exact_mod_cast hcomb
  have hsqrt := natCast_natSqrt_le_realSqrt m
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt0 : (0 : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
  linarith

/-- Concrete `O(n + √m)` auxiliary-space bound for Algorithm 2 at `d = Nat.sqrt m`:
`auxSpace ≤ 4 * (n + √m)`. -/
theorem qrSortAuxSpace_optimalDivisor_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (qrSortAuxSpace n m (Nat.sqrt m) : ℝ) ≤ 4 * ((n : ℝ) + Real.sqrt (m : ℝ)) := by
  have hspace := qrSortAuxSpace_le n m (Nat.sqrt m)
  have hbuck := natSqrt_bucketCount_le hm
  have hcomb : qrSortAuxSpace n m (Nat.sqrt m) ≤ 2 * n + 2 * Nat.sqrt m + 2 := by omega
  have hcast : (qrSortAuxSpace n m (Nat.sqrt m) : ℝ) ≤
      2 * (n : ℝ) + 2 * (Nat.sqrt m : ℝ) + 2 := by exact_mod_cast hcomb
  have hsqrt := natCast_natSqrt_le_realSqrt m
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt0 : (0 : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
  linarith

/-- Asymptotic `O(n + √m)` time and space complexity of Algorithm 2 with divisor `d = ⌊√m⌋`
over any family of nonempty integer sequences (`main.tex:64, 218`). -/
theorem qrSortM_optimalDivisor_isBigO {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (S : ∀ k, Fin (n k) → ℤ) (hn : ∀ k, 0 < n k) :
    ((fun k => ((qrSortM (S k) (hn k) (Nat.sqrt (rangePlusOne (S k) (hn k)))
        (Nat.sqrt_pos.mpr (rangePlusOne_pos (S k) (hn k)))).time : ℝ)) =O[l]
      (fun k => (n k : ℝ) + Real.sqrt (rangePlusOne (S k) (hn k) : ℝ))) ∧
    ((fun k => (qrSortAuxSpace (n k) (rangePlusOne (S k) (hn k))
        (Nat.sqrt (rangePlusOne (S k) (hn k))) : ℝ)) =O[l]
      (fun k => (n k : ℝ) + Real.sqrt (rangePlusOne (S k) (hn k) : ℝ))) := by
  refine ⟨IsBigO.of_bound 10 (Eventually.of_forall fun k => ?_),
    IsBigO.of_bound 4 (Eventually.of_forall fun k => ?_)⟩
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact qrSortM_optimalDivisor_time_le (S k) (hn k)
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact qrSortAuxSpace_optimalDivisor_le (hn k) (rangePlusOne_pos (S k) (hn k))

/-- Linear-time and linear-space regime (`main.tex:64, 339`): when `m = O(n^2)`, setting
`d = ⌊√m⌋` yields `O(n)` time and `O(n)` auxiliary space for Algorithm 2. -/
theorem qrSortM_linear_of_quadratic_range_isBigO {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (S : ∀ k, Fin (n k) → ℤ) (hn : ∀ k, 0 < n k)
    (hm : (fun k => (rangePlusOne (S k) (hn k) : ℝ)) =O[l] (fun k => (n k : ℝ) ^ 2)) :
    ((fun k => ((qrSortM (S k) (hn k) (Nat.sqrt (rangePlusOne (S k) (hn k)))
        (Nat.sqrt_pos.mpr (rangePlusOne_pos (S k) (hn k)))).time : ℝ)) =O[l]
      (fun k => (n k : ℝ))) ∧
    ((fun k => (qrSortAuxSpace (n k) (rangePlusOne (S k) (hn k))
        (Nat.sqrt (rangePlusOne (S k) (hn k))) : ℝ)) =O[l]
      (fun k => (n k : ℝ))) := by
  obtain ⟨C, hC⟩ := hm.bound
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have hsqrt_le : ∀ᶠ k in l,
      Real.sqrt (rangePlusOne (S k) (hn k) : ℝ) ≤ Real.sqrt (max C 0) * (n k : ℝ) := by
    filter_upwards [hC] with k hk
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hk
    have hle : (rangePlusOne (S k) (hn k) : ℝ) ≤ max C 0 * (n k : ℝ) ^ 2 :=
      hk.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
    calc
      Real.sqrt (rangePlusOne (S k) (hn k) : ℝ)
          ≤ Real.sqrt (max C 0 * (n k : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (max C 0) * Real.sqrt ((n k : ℝ) ^ 2) := Real.sqrt_mul hC0 _
      _ = Real.sqrt (max C 0) * (n k : ℝ) := by rw [Real.sqrt_sq (Nat.cast_nonneg _)]
  have hsum : (fun k => (n k : ℝ) + Real.sqrt (rangePlusOne (S k) (hn k) : ℝ)) =O[l]
      (fun k => (n k : ℝ)) := by
    refine IsBigO.of_bound (1 + Real.sqrt (max C 0)) ?_
    filter_upwards [hsqrt_le] with k hk
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith
  obtain ⟨htime, hspace⟩ := qrSortM_optimalDivisor_isBigO l n S hn
  exact ⟨htime.trans hsum, hspace.trans hsum⟩

end AlgorithmComplexityBounds

section BypassQuotientCorollary

/-- Corollary 1 (`\label{theorem_4_bypass_quotiet}`, `main.tex:247-257`), continuous objective:
when `d = m + 1` and `m ≤ c * n` (in particular `m = c * n`, `n ∝ m`), `⌊m / d⌋ = 0` and
`qrCost n m (m + 1) ≤ (c + 3) * n`. -/
theorem corollary_bypass_quotient_qrCost {n m : ℕ} (hn : 0 < n) {c : ℝ}
    (hm : (m : ℝ) ≤ c * (n : ℝ)) :
    m / (m + 1) = 0 ∧
      qrCost (n : ℝ) (m : ℝ) ((m + 1 : ℕ) : ℝ) ≤ (c + 3) * (n : ℝ) := by
  refine ⟨Nat.div_eq_of_lt (Nat.lt_succ_self m), ?_⟩
  rw [qrCost_eq]
  have hdiv : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_one hpos]
    push_cast
    linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast at hdiv ⊢
  linarith

/-- Corollary 1 (`\label{theorem_4_bypass_quotiet}`, `main.tex:247-257`), algorithmic statement:
for any nonempty integer sequence `A` with `m = rangePlusOne A hn` and divisor `d = m + 1`:
1. `⌊m / d⌋ = 0` and `max_quot = ⌊(m - 1) / d⌋ = 0`, so Algorithm 2 bypasses the quotient sort
   and reduces to a single remainder pass `f(A, R)`;
2. Algorithm 2 executes in exact time `5 * n + m` and auxiliary space `2 * n + m + 1`;
3. If `m ≤ c * n`, both time (`≤ (5 + c) * n`) and space (`≤ (3 + c) * n`) are linear in `n`. -/
theorem corollary_bypass_quotient_algorithm {n : ℕ} (A : Fin n → ℤ) (hn : 0 < n) {c : ℝ}
    (hm : (rangePlusOne A hn : ℝ) ≤ c * (n : ℝ)) :
    (rangePlusOne A hn / (rangePlusOne A hn + 1) = 0) ∧
    ((rangePlusOne A hn - 1) / (rangePlusOne A hn + 1) = 0) ∧
    (qrSortDest (fun _ K => countingSortDest K) A hn (rangePlusOne A hn + 1) =
      countingSortDest (remainderKey A hn (rangePlusOne A hn + 1))) ∧
    (((qrSortM A hn (rangePlusOne A hn + 1) (Nat.succ_pos _)).time : ℝ) ≤ (5 + c) * (n : ℝ)) ∧
    ((qrSortAuxSpace n (rangePlusOne A hn) (rangePlusOne A hn + 1) : ℝ) ≤
      (3 + c) * (n : ℝ)) := by
  set m := rangePlusOne A hn
  set d := m + 1
  have hdiv : m / d = 0 := Nat.div_eq_of_lt (Nat.lt_succ_self m)
  have hmax : (m - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
  have hdest : qrSortDest (fun _ K => countingSortDest K) A hn d =
      countingSortDest (remainderKey A hn d) :=
    qrSortDest_eq_remPass_of_maxQuot_eq_zero (fun _ K => countingSortDest K)
      (fun _ K => isStableKeySort_countingSortDest K) A hn hmax
  have htime_nat : (qrSortM A hn d (Nat.succ_pos m)).time = 5 * n + m := by
    rw [qrSortM_time_of_bypass A hn (Nat.succ_pos m) hmax]
    simp
  have hspace_nat : qrSortAuxSpace n m d = 2 * n + m + 1 := by
    rw [qrSortAuxSpace_of_bypass hmax]
    omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have htime_real : ((qrSortM A hn d (Nat.succ_pos m)).time : ℝ) ≤ (5 + c) * (n : ℝ) := by
    rw [htime_nat]
    push_cast
    linarith
  have hspace_real : (qrSortAuxSpace n m d : ℝ) ≤ (3 + c) * (n : ℝ) := by
    rw [hspace_nat]
    push_cast
    linarith
  exact ⟨hdiv, hmax, hdest, htime_real, hspace_real⟩

/-- Corollary 1 (`\label{theorem_4_bypass_quotiet}`, `main.tex:247-257`), asymptotic `IsBigO`
statement: for any family of nonempty sequences `(S k)` with `m_k = O(n_k)` (generalizing
proportionality `m_k = c * n_k`) and divisor `d_k = m_k + 1`, every execution bypasses the
quotient sort and achieves `O(n)` continuous cost, `O(n)` Algorithm 2 step time, and `O(n)`
Algorithm 2 auxiliary space. -/
theorem corollary_bypass_quotient_isBigO {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (S : ∀ k, Fin (n k) → ℤ) (hn : ∀ k, 0 < n k)
    (hm : (fun k => (rangePlusOne (S k) (hn k) : ℝ)) =O[l] (fun k => (n k : ℝ))) :
    (∀ k, (rangePlusOne (S k) (hn k) - 1) / (rangePlusOne (S k) (hn k) + 1) = 0) ∧
    ((fun k => qrCost (n k : ℝ) (rangePlusOne (S k) (hn k) : ℝ)
        ((rangePlusOne (S k) (hn k) + 1 : ℕ) : ℝ)) =O[l] (fun k => (n k : ℝ))) ∧
    ((fun k => ((qrSortM (S k) (hn k) (rangePlusOne (S k) (hn k) + 1)
        (Nat.succ_pos _)).time : ℝ)) =O[l] (fun k => (n k : ℝ))) ∧
    ((fun k => (qrSortAuxSpace (n k) (rangePlusOne (S k) (hn k))
        (rangePlusOne (S k) (hn k) + 1) : ℝ)) =O[l] (fun k => (n k : ℝ))) := by
  obtain ⟨c, hc⟩ := hm.bound
  have hc_le : ∀ᶠ k in l, (rangePlusOne (S k) (hn k) : ℝ) ≤ c * (n k : ℝ) := by
    filter_upwards [hc] with k hk
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hk
  refine ⟨fun k => Nat.div_eq_of_lt (by omega), ?_, ?_, ?_⟩
  · refine IsBigO.of_bound (c + 3) ?_
    filter_upwards [hc_le] with k hk
    rw [Real.norm_of_nonneg (by rw [qrCost_eq]; positivity),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (corollary_bypass_quotient_qrCost (hn k) hk).2
  · refine IsBigO.of_bound (5 + c) ?_
    filter_upwards [hc_le] with k hk
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (corollary_bypass_quotient_algorithm (S k) (hn k) hk).2.2.2.1
  · refine IsBigO.of_bound (3 + c) ?_
    filter_upwards [hc_le] with k hk
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (corollary_bypass_quotient_algorithm (S k) (hn k) hk).2.2.2.2

end BypassQuotientCorollary

end Papers.arxiv_2411_07526
