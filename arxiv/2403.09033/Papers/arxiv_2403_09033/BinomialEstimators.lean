module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID.Occurrence
public import Papers.arxiv_2403_09033.Defs
public import Papers.arxiv_2403_09033.PolynomialApprox
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Sample Binomial Estimators and Concentration Wrappers

This module provides the finite-sample binomial and concentration machinery supporting Sections 3.3
and 3.4 of Trinh and Yu (`arXiv:2403.09033`):

- **Exact binomial law** of `occurrenceCount` (`sum_iid_mul_fn_occurrenceCount`), plus upper and
  lower Chernoff tail bounds (`binomialProb_tail_ge`, `binomialProb_tail_le`);
- **Falling-factorial unbiased monomial estimators** `fallingEst`
  (`sum_binomialProb_mul_fallingEst`, pointwise and step-size bounds, and exact 1st–4th central
  binomial moments);
- **Exact Bernstein–Chebyshev estimator** `bernsteinCoeff` (`sum_binomialProb_mul_bernsteinCoeff`,
  coefficient bound `abs_bernsteinCoeff_le_polyNorm`) for sublinear support-size estimation;
- **McDiarmid concentration wrappers** for `iid P N` (`iid_abs_sub_mean_ge_le`) and paired
  independent samples `iid P N × iid Q N` (`paired_iid_abs_sub_mean_ge_le`), plus the
  **Median-of-Means booster** (`medianFin`, `medianOfMeans_failure_le`).
-/

open scoped BigOperators Polynomial
open Cslib.Probability Cslib.Probability.PMF

namespace Papers.arxiv_2403_09033

public section

/-! ### Part 1: Exact binomial law of `occurrenceCount` and Chernoff tails -/

/-- Binomial probability mass `C(N, r) * p^r * (1 - p)^(N - r)`. -/
def binomialProb (N r : ℕ) (p : ℝ) : ℝ :=
  (N.choose r : ℝ) * p ^ r * (1 - p) ^ (N - r)

theorem binomialProb_nonneg (N r : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomialProb N r p := by
  unfold binomialProb
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
    (pow_nonneg (by linarith) _)

theorem binomialProb_zero (N : ℕ) (p : ℝ) : binomialProb N 0 p = (1 - p) ^ N := by
  unfold binomialProb; simp

theorem binomialProb_of_prob_zero (N : ℕ) {r : ℕ} (hr : 0 < r) : binomialProb N r 0 = 0 := by
  unfold binomialProb; simp [zero_pow hr.ne']

theorem sum_binomialProb_eq_one (N : ℕ) (p : ℝ) :
    ∑ r ∈ Finset.range (N + 1), binomialProb N r p = 1 := by
  have h := add_pow p (1 - p) N
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold binomialProb; ring

/-- Exact binomial distribution of `occurrenceCount x a` under `iid P N`. -/
theorem sum_iid_mul_fn_occurrenceCount {α : Type*} [Fintype α] [DecidableEq α]
    (P : PMF α) (a : α) (N : ℕ) (f : ℕ → ℝ) :
    ∑ x : Fin N → α, (iid P N x).toReal * f (occurrenceCount x a) =
      ∑ r ∈ Finset.range (N + 1), binomialProb N r (P a).toReal * f r := by
  induction N generalizing f with
  | zero =>
    have hcard : ∀ x : Fin 0 → α, occurrenceCount x a = 0 := fun x => by
      have hr : (occurrenceCount x a : ℝ) = 0 := by rw [occurrenceCount_eq_sum]; simp
      exact_mod_cast hr
    simp only [hcard, zero_add, Finset.sum_range_one, binomialProb, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, Nat.sub_zero, mul_one, one_mul]
    rw [← Finset.sum_mul, sum_toReal, one_mul]
  | succ N ih =>
    rw [sum_iid_succ_mul]
    have hsplit : ∀ b : α,
        ∑ x : Fin N → α, (iid P N x).toReal * f (occurrenceCount (Fin.cons b x) a) =
        if b = a then
          ∑ x : Fin N → α, (iid P N x).toReal * f (occurrenceCount x a + 1)
        else
          ∑ x : Fin N → α, (iid P N x).toReal * f (occurrenceCount x a) := fun b => by
      have hcnt : ∀ x : Fin N → α, occurrenceCount (Fin.cons b x) a =
          (if b = a then 1 else 0) + occurrenceCount x a := fun x => by
        have hr := occurrenceCount_cons b x a
        by_cases hba : b = a
        · simp only [hba, ↓reduceIte] at hr ⊢; exact_mod_cast hr
        · simp only [hba, ↓reduceIte, zero_add] at hr ⊢; exact_mod_cast hr
      split_ifs with hba
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [hcnt x]; simp only [hba, ↓reduceIte, add_comm]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [hcnt x]; simp only [hba, ↓reduceIte, zero_add]
    simp_rw [hsplit]
    set p : ℝ := (P a).toReal
    have hcomp : ∑ b : α, (P b).toReal *
        (if b = a then
          ∑ x : Fin N → α, (iid P N x).toReal * f (occurrenceCount x a + 1)
        else
          ∑ x : Fin N → α, (iid P N x).toReal * f (occurrenceCount x a)) =
        p * (∑ x : Fin N → α, (iid P N x).toReal * f (occurrenceCount x a + 1)) +
        (1 - p) * (∑ x : Fin N → α, (iid P N x).toReal * f (occurrenceCount x a)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [↓reduceIte]
      have hrest : ∑ b ∈ Finset.univ.erase a, (P b).toReal *
          (if b = a then
            ∑ x : Fin N → α, (iid P N x).toReal * f (occurrenceCount x a + 1)
          else
            ∑ x : Fin N → α, (iid P N x).toReal * f (occurrenceCount x a)) =
          (∑ b ∈ Finset.univ.erase a, (P b).toReal) *
            ∑ x : Fin N → α, (iid P N x).toReal * f (occurrenceCount x a) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hne : b ≠ a := (Finset.mem_erase.mp hb).1
        simp only [hne, ↓reduceIte]
      rw [hrest]
      have hsum_er : ∑ b ∈ Finset.univ.erase a, (P b).toReal = 1 - p := by
        have htot := sum_toReal P
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at htot
        linarith
      rw [hsum_er]
    rw [hcomp, ih (fun r => f (r + 1)), ih f]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
    rw [Finset.mul_sum, Finset.mul_sum]
    have htop : binomialProb (N + 1) (N + 1) p * f (N + 1) =
        p * (binomialProb N N p * f (N + 1)) := by
      unfold binomialProb
      simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_mul, pow_succ]
      ring
    have hbot : binomialProb (N + 1) 0 p * f 0 =
        (1 - p) * (binomialProb N 0 p * f 0) := by
      unfold binomialProb
      simp only [Nat.choose_zero_right, Nat.sub_zero, pow_zero, mul_one, Nat.cast_one, one_mul,
        pow_succ]
      ring
    rw [Finset.sum_range_succ (fun r => p * (binomialProb N r p * f (r + 1))) N]
    rw [Finset.sum_range_succ' (fun r => (1 - p) * (binomialProb N r p * f r)) N]
    have hmid :
        ∑ r ∈ Finset.range N, binomialProb (N + 1) (r + 1) p * f (r + 1) =
        (∑ r ∈ Finset.range N, p * (binomialProb N r p * f (r + 1))) +
        ∑ r ∈ Finset.range N, (1 - p) * (binomialProb N (r + 1) p * f (r + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      unfold binomialProb
      rw [Nat.choose_succ_succ, Nat.cast_add]
      have hsub1 : N + 1 - (r + 1) = N - r := by omega
      have hsub2 : N - r = (N - (r + 1)) + 1 := by omega
      rw [hsub1, hsub2, pow_succ p r, pow_succ (1 - p) (N - (r + 1))]
      ring
    linarith [htop, hbot, hmid]

theorem sum_binomialProb_mul_exp (N : ℕ) (p t : ℝ) :
    ∑ r ∈ Finset.range (N + 1), binomialProb N r p * Real.exp (t * (r : ℝ)) =
      (1 + p * (Real.exp t - 1)) ^ N := by
  have h := add_pow (p * Real.exp t) (1 - p) N
  have hbase : p * Real.exp t + (1 - p) = 1 + p * (Real.exp t - 1) := by ring
  rw [hbase] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold binomialProb
  rw [mul_pow, ← Real.exp_nat_mul]
  have : (r : ℝ) * t = t * (r : ℝ) := mul_comm _ _
  rw [this]; ring

/-- Binomial upper Chernoff tail: for `0 ≤ p ≤ 1` and `t ≥ 0`,
`P(Bin(N, p) ≥ M) ≤ exp(-t M + N p (exp t - 1))`. -/
theorem binomialProb_tail_ge (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (M : ℝ) :
    ∑ r ∈ Finset.range (N + 1), binomialProb N r p * (if M ≤ (r : ℝ) then 1 else 0) ≤
      Real.exp (-t * M + (N : ℝ) * p * (Real.exp t - 1)) := by
  have hmarkov : ∀ r : ℕ, (if M ≤ (r : ℝ) then (1 : ℝ) else 0) ≤
      Real.exp (t * (r : ℝ) - t * M) := fun r => by
    split_ifs with hr
    · exact Real.one_le_exp (by nlinarith)
    · exact (Real.exp_pos _).le
  calc ∑ r ∈ Finset.range (N + 1), binomialProb N r p * (if M ≤ (r : ℝ) then 1 else 0)
      ≤ ∑ r ∈ Finset.range (N + 1), binomialProb N r p * Real.exp (t * (r : ℝ) - t * M) :=
        Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (hmarkov r) (binomialProb_nonneg N r hp0 hp1)
    _ = Real.exp (-t * M) * ∑ r ∈ Finset.range (N + 1),
          binomialProb N r p * Real.exp (t * (r : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hexp : Real.exp (t * (r : ℝ) - t * M) =
          Real.exp (-t * M) * Real.exp (t * (r : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
    _ = Real.exp (-t * M) * (1 + p * (Real.exp t - 1)) ^ N := by
        rw [sum_binomialProb_mul_exp]
    _ ≤ Real.exp (-t * M) * (Real.exp (p * (Real.exp t - 1))) ^ N := by
        have hnn : 0 ≤ 1 + p * (Real.exp t - 1) := by nlinarith [Real.exp_pos t]
        have hle : 1 + p * (Real.exp t - 1) ≤ Real.exp (p * (Real.exp t - 1)) := by
          linarith [Real.add_one_le_exp (p * (Real.exp t - 1))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle N) (Real.exp_pos _).le
    _ = Real.exp (-t * M + (N : ℝ) * p * (Real.exp t - 1)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- Binomial lower Chernoff tail: for `0 ≤ p ≤ 1` and `t ≥ 0`,
`P(Bin(N, p) ≤ M) ≤ exp(t M - N p (1 - exp(-t)))`. -/
theorem binomialProb_tail_le (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (M : ℝ) :
    ∑ r ∈ Finset.range (N + 1), binomialProb N r p * (if (r : ℝ) ≤ M then 1 else 0) ≤
      Real.exp (t * M - (N : ℝ) * p * (1 - Real.exp (-t))) := by
  have hmarkov : ∀ r : ℕ, (if (r : ℝ) ≤ M then (1 : ℝ) else 0) ≤
      Real.exp (t * M + (-t) * (r : ℝ)) := fun r => by
    split_ifs with hr
    · exact Real.one_le_exp (by nlinarith)
    · exact (Real.exp_pos _).le
  calc ∑ r ∈ Finset.range (N + 1), binomialProb N r p * (if (r : ℝ) ≤ M then 1 else 0)
      ≤ ∑ r ∈ Finset.range (N + 1), binomialProb N r p * Real.exp (t * M + (-t) * (r : ℝ)) :=
        Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (hmarkov r) (binomialProb_nonneg N r hp0 hp1)
    _ = Real.exp (t * M) * ∑ r ∈ Finset.range (N + 1),
          binomialProb N r p * Real.exp ((-t) * (r : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Real.exp_add]; ring
    _ = Real.exp (t * M) * (1 + p * (Real.exp (-t) - 1)) ^ N := by
        rw [sum_binomialProb_mul_exp]
    _ ≤ Real.exp (t * M) * (Real.exp (p * (Real.exp (-t) - 1))) ^ N := by
        have hnn : 0 ≤ 1 + p * (Real.exp (-t) - 1) := by nlinarith [Real.exp_pos (-t)]
        have hle : 1 + p * (Real.exp (-t) - 1) ≤ Real.exp (p * (Real.exp (-t) - 1)) := by
          linarith [Real.add_one_le_exp (p * (Real.exp (-t) - 1))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle N) (Real.exp_pos _).le
    _ = Real.exp (t * M - (N : ℝ) * p * (1 - Real.exp (-t))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 : (1 : ℝ) - 1 / 8 ≤ Real.exp (-(1 / 8 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
  rw [Real.exp_neg] at h1
  have h2 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
    have hinv := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 - 1 / 8) (Real.exp_pos _)).mp h1
    linarith [show (1 - (1 / 8 : ℝ))⁻¹ = 8 / 7 by norm_num]
  have h8 : Real.exp 1 = (Real.exp (1 / 8 : ℝ)) ^ 8 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h8]
  calc (Real.exp (1 / 8 : ℝ)) ^ 8 ≤ (8 / 7 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le h2 8
    _ ≤ 3 := by norm_num

private lemma exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_neg]
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h1
  linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]

/-- Concrete upper tail at `t = 1`: `P(Bin(N, p) ≥ M) ≤ exp(2 N p - M)`. -/
theorem binomialProb_tail_ge_exp (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (M : ℝ) :
    ∑ r ∈ Finset.range (N + 1), binomialProb N r p * (if M ≤ (r : ℝ) then 1 else 0) ≤
      Real.exp (2 * (N : ℝ) * p - M) := by
  refine (binomialProb_tail_ge N hp0 hp1 (t := 1) (by norm_num) M).trans ?_
  apply Real.exp_le_exp.mpr
  have he : Real.exp 1 - 1 ≤ 2 := by linarith [exp_one_le_three]
  have hNp : 0 ≤ (N : ℝ) * p := by positivity
  nlinarith

/-- Concrete lower tail at `t = 1`: `P(Bin(N, p) ≤ M) ≤ exp(M - N p / 2)`. -/
theorem binomialProb_tail_le_exp (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (M : ℝ) :
    ∑ r ∈ Finset.range (N + 1), binomialProb N r p * (if (r : ℝ) ≤ M then 1 else 0) ≤
      Real.exp (M - (N : ℝ) * p / 2) := by
  refine (binomialProb_tail_le N hp0 hp1 (t := 1) (by norm_num) M).trans ?_
  apply Real.exp_le_exp.mpr
  have he : 1 / 2 ≤ 1 - Real.exp (-1) := by linarith [exp_neg_one_le_half]
  have hNp : 0 ≤ (N : ℝ) * p := by positivity
  nlinarith

/-! ### Part 2: Falling-factorial estimator `fallingEst` and exact central binomial moments -/

/-- Unbiased falling-factorial estimator of `p^j` from `r ~ Bin(N, p)`:
`(r)_j / (N)_j`. -/
noncomputable def fallingEst (N j r : ℕ) : ℝ :=
  (r.descFactorial j : ℝ) / (N.descFactorial j : ℝ)

theorem fallingEst_nonneg (N j r : ℕ) : 0 ≤ fallingEst N j r := by
  unfold fallingEst; positivity

theorem fallingEst_zero (N r : ℕ) : fallingEst N 0 r = 1 := by
  simp [fallingEst]

theorem fallingEst_eq_zero_of_lt {N j r : ℕ} (h : r < j) : fallingEst N j r = 0 := by
  simp [fallingEst, Nat.descFactorial_eq_zero_iff_lt.mpr h]

theorem descFactorial_mul_factorial_sub_eq (n j : ℕ) (h : j ≤ n) :
    n.descFactorial j * (n - j).factorial = n.factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ]
    have hfac : (n - j) * (n - (j + 1)).factorial = (n - j).factorial := by
      have hpos : 0 < n - j := by omega
      have hsub : n - (j + 1) = (n - j) - 1 := by omega
      rw [hsub]
      exact Nat.mul_factorial_pred hpos.ne'
    calc (n - j) * n.descFactorial j * (n - (j + 1)).factorial
        = n.descFactorial j * ((n - j) * (n - (j + 1)).factorial) := by ring
      _ = n.descFactorial j * (n - j).factorial := by rw [hfac]
      _ = n.factorial := ih (by omega)

theorem choose_mul_factorial_eq_descFactorial_nat (n k : ℕ) :
    n.choose k * k.factorial = n.descFactorial k := by
  rcases le_or_gt k n with hkn | hkn
  · have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := descFactorial_mul_factorial_sub_eq n k hkn
    have hpos : 0 < (n - k).factorial := Nat.factorial_pos _
    exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
  · rw [Nat.choose_eq_zero_of_lt hkn, zero_mul, Nat.descFactorial_eq_zero_iff_lt.mpr hkn]

private lemma choose_mul_descFactorial (N r j : ℕ) (hjr : j ≤ r) (hrN : r ≤ N) :
    N.choose r * r.descFactorial j = N.descFactorial j * (N - j).choose (r - j) := by
  have h1 : N.choose r * r.factorial * (N - r).factorial = N.factorial :=
    Nat.choose_mul_factorial_mul_factorial hrN
  have h2 : r.descFactorial j * (r - j).factorial = r.factorial :=
    descFactorial_mul_factorial_sub_eq r j hjr
  have h3 : N.descFactorial j * (N - j).factorial = N.factorial :=
    descFactorial_mul_factorial_sub_eq N j (hjr.trans hrN)
  have h4 : (N - j).choose (r - j) * (r - j).factorial * ((N - j) - (r - j)).factorial =
      (N - j).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hsub : (N - j) - (r - j) = N - r := by omega
  rw [hsub] at h4
  have hmul : (N.choose r * r.descFactorial j) * ((r - j).factorial * (N - r).factorial) =
      (N.descFactorial j * (N - j).choose (r - j)) * ((r - j).factorial * (N - r).factorial) := by
    calc (N.choose r * r.descFactorial j) * ((r - j).factorial * (N - r).factorial)
        = N.choose r * (r.descFactorial j * (r - j).factorial) * (N - r).factorial := by ring
      _ = N.choose r * r.factorial * (N - r).factorial := by rw [h2]
      _ = N.factorial := h1
      _ = N.descFactorial j * (N - j).factorial := h3.symm
      _ = N.descFactorial j * ((N - j).choose (r - j) * (r - j).factorial * (N - r).factorial) := by
            rw [← h4]
      _ = (N.descFactorial j * (N - j).choose (r - j)) *
            ((r - j).factorial * (N - r).factorial) := by ring
  have hpos : 0 < (r - j).factorial * (N - r).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- Exact unbiasedness of `fallingEst`: for `j ≤ N`, `E_{r ~ Bin(N, p)}[fallingEst N j r] = p^j`. -/
theorem sum_binomialProb_mul_fallingEst {N j : ℕ} (hj : j ≤ N) (p : ℝ) :
    ∑ r ∈ Finset.range (N + 1), binomialProb N r p * fallingEst N j r = p ^ j := by
  have hNpos : (0 : ℝ) < (N.descFactorial j : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hj)
  have hsplit : ∑ r ∈ Finset.range (N + 1), binomialProb N r p * fallingEst N j r =
      ∑ r ∈ Finset.Icc j N, binomialProb N r p * fallingEst N j r := by
    symm
    refine Finset.sum_subset (fun r hr => by
      rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega) fun r hr hnot => ?_
    rw [Finset.mem_range] at hr; rw [Finset.mem_Icc] at hnot
    rw [fallingEst_eq_zero_of_lt (by omega), mul_zero]
  rw [hsplit]
  have hbij : ∑ r ∈ Finset.Icc j N, binomialProb N r p * fallingEst N j r =
      p ^ j * ∑ s ∈ Finset.range (N - j + 1), binomialProb (N - j) s p := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => r - j)
      (fun r hr => by rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega)
      (fun r₁ hr₁ r₂ hr₂ h => by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
      (fun s hs => ⟨s + j, by rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega, by omega⟩)
      (fun r hr => ?_)
    rw [Finset.mem_Icc] at hr
    unfold binomialProb fallingEst
    have hid : ((N.choose r : ℝ) * (r.descFactorial j : ℝ)) =
        (N.descFactorial j : ℝ) * ((N - j).choose (r - j) : ℝ) := by
      exact_mod_cast choose_mul_descFactorial N r j hr.1 hr.2
    have hr_eq : r = j + (r - j) := by omega
    have hsub_eq : N - r = (N - j) - (r - j) := by omega
    rw [hsub_eq]
    calc (N.choose r : ℝ) * p ^ r * (1 - p) ^ (N - j - (r - j)) *
          ((r.descFactorial j : ℝ) / (N.descFactorial j : ℝ))
        = ((N.choose r : ℝ) * (r.descFactorial j : ℝ)) / (N.descFactorial j : ℝ) *
            p ^ r * (1 - p) ^ (N - j - (r - j)) := by ring
      _ = ((N - j).choose (r - j) : ℝ) * p ^ (j + (r - j)) * (1 - p) ^ (N - j - (r - j)) := by
            rw [hid, mul_div_cancel_left₀ _ hNpos.ne', ← hr_eq]
      _ = p ^ j * (((N - j).choose (r - j) : ℝ) * p ^ (r - j) *
            (1 - p) ^ (N - j - (r - j))) := by rw [pow_add]; ring
  rw [hbij, sum_binomialProb_eq_one, mul_one]

/-- Exact tail shift for `fallingEst`: for `j ≤ N`, `p ∈ [0, 1]`, and cutoff `R ≥ j`,
`∑_{r > R} Bin(N, p; r) * fallingEst N j r ≤ p ^ j * exp (2 * N * p - (R - j))`. -/
theorem sum_binomialProb_fallingEst_tail_le {N j R : ℕ} (hj : j ≤ N) (hRj : j ≤ R)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ r ∈ Finset.range (N + 1),
        binomialProb N r p * (if R < r then fallingEst N j r else 0) ≤
      p ^ j * Real.exp (2 * (N : ℝ) * p - ((R - j : ℕ) : ℝ)) := by
  have hNpos : (0 : ℝ) < (N.descFactorial j : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hj)
  have hsub : ∑ r ∈ Finset.range (N + 1),
        binomialProb N r p * (if R < r then fallingEst N j r else 0) =
      ∑ r ∈ Finset.Icc j N,
        binomialProb N r p * (if R < r then fallingEst N j r else 0) := by
    symm
    refine Finset.sum_subset (fun r hr => by
      rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega) fun r hr hnot => ?_
    rw [Finset.mem_range] at hr; rw [Finset.mem_Icc] at hnot
    simp [show ¬ (R < r) by omega]
  rw [hsub]
  have hbij : ∑ r ∈ Finset.Icc j N,
        binomialProb N r p * (if R < r then fallingEst N j r else 0) =
      p ^ j * ∑ s ∈ Finset.range (N - j + 1),
        binomialProb (N - j) s p * (if R - j < s then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => r - j)
      (fun r hr => by rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega)
      (fun r₁ hr₁ r₂ hr₂ h => by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
      (fun s hs => ⟨s + j, by rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega, by omega⟩)
      (fun r hr => ?_)
    rw [Finset.mem_Icc] at hr
    by_cases hRr : R < r
    · have hRs : R - j < r - j := by omega
      simp only [hRr, hRs, ↓reduceIte, mul_one]
      unfold binomialProb fallingEst
      have hid : ((N.choose r : ℝ) * (r.descFactorial j : ℝ)) =
          (N.descFactorial j : ℝ) * ((N - j).choose (r - j) : ℝ) := by
        exact_mod_cast choose_mul_descFactorial N r j hr.1 hr.2
      have hr_eq : r = j + (r - j) := by omega
      have hsub_eq : N - r = (N - j) - (r - j) := by omega
      rw [hsub_eq]
      calc (N.choose r : ℝ) * p ^ r * (1 - p) ^ (N - j - (r - j)) *
            ((r.descFactorial j : ℝ) / (N.descFactorial j : ℝ))
          = ((N.choose r : ℝ) * (r.descFactorial j : ℝ)) / (N.descFactorial j : ℝ) *
              p ^ r * (1 - p) ^ (N - j - (r - j)) := by ring
        _ = ((N - j).choose (r - j) : ℝ) * p ^ (j + (r - j)) * (1 - p) ^ (N - j - (r - j)) := by
              rw [hid, mul_div_cancel_left₀ _ hNpos.ne', ← hr_eq]
        _ = p ^ j * (((N - j).choose (r - j) : ℝ) * p ^ (r - j) *
              (1 - p) ^ (N - j - (r - j))) := by rw [pow_add]; ring
    · have hRs : ¬ (R - j < r - j) := by omega
      simp [hRr, hRs]
  rw [hbij]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 j)
  have hle_ind : ∑ s ∈ Finset.range (N - j + 1),
        binomialProb (N - j) s p * (if R - j < s then (1 : ℝ) else 0) ≤
      ∑ s ∈ Finset.range (N - j + 1),
        binomialProb (N - j) s p * (if ((R - j : ℕ) : ℝ) ≤ (s : ℝ) then (1 : ℝ) else 0) :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2; exact_mod_cast h1.le
      · norm_num
      · exact le_rfl) (binomialProb_nonneg (N - j) s hp0 hp1)
  refine hle_ind.trans ((binomialProb_tail_ge_exp (N - j) hp0 hp1 ((R - j : ℕ) : ℝ)).trans ?_)
  apply Real.exp_le_exp.mpr
  have hleN : ((N - j : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N j
  nlinarith

theorem descFactorial_ge_half_pow {N j : ℕ} (hj : 2 * j ≤ N) :
    ((N : ℝ) / 2) ^ j ≤ (N.descFactorial j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    have h1 : (N : ℝ) / 2 ≤ ((N - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; linarith [show (j : ℝ) ≤ (N : ℝ) / 2 by
        have : (2 * j : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * j ≤ N)
        linarith]
    have hih := ih (by omega)
    calc ((N : ℝ) / 2) ^ j * ((N : ℝ) / 2)
        ≤ (N.descFactorial j : ℝ) * ((N - j : ℕ) : ℝ) :=
          mul_le_mul hih h1 (by positivity) (Nat.cast_nonneg _)
      _ = ((N - j : ℕ) : ℝ) * (N.descFactorial j : ℝ) := mul_comm _ _

theorem descFactorial_le_pow (r j : ℕ) : (r.descFactorial j : ℝ) ≤ (r : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    have hle : ((r - j : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r j
    calc ((r - j : ℕ) : ℝ) * (r.descFactorial j : ℝ)
        ≤ (r : ℝ) * (r : ℝ) ^ j :=
          mul_le_mul hle ih (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (r : ℝ) ^ j * (r : ℝ) := mul_comm _ _

/-- Pointwise bound on `fallingEst`: for `2 * j ≤ N` and `N ≥ 1`,
`fallingEst N j r ≤ (2 * r / N)^j`. -/
theorem fallingEst_le_pow {N j : ℕ} (hN : 1 ≤ N) (hj : 2 * j ≤ N) (r : ℕ) :
    fallingEst N j r ≤ (2 * (r : ℝ) / (N : ℝ)) ^ j := by
  unfold fallingEst
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden : 0 < ((N : ℝ) / 2) ^ j := by positivity
  have hden_le := descFactorial_ge_half_pow hj
  have hnum_le := descFactorial_le_pow r j
  calc (r.descFactorial j : ℝ) / (N.descFactorial j : ℝ)
      ≤ (r : ℝ) ^ j / ((N : ℝ) / 2) ^ j :=
        div_le_div₀ (by positivity) hnum_le hden hden_le
    _ = (2 * (r : ℝ) / (N : ℝ)) ^ j := by
        rw [← div_pow]; congr 1; field_simp [hNpos.ne']

/-- Exact unit increment of `fallingEst`:
`fallingEst N (j + 1) (r + 1) - fallingEst N (j + 1) r = ((j + 1) / N) * fallingEst (N - 1) j r`. -/
theorem fallingEst_succ_sub {N j : ℕ} (hN : j + 1 ≤ N) (r : ℕ) :
    fallingEst N (j + 1) (r + 1) - fallingEst N (j + 1) r =
      ((j + 1 : ℕ) : ℝ) / (N : ℝ) * fallingEst (N - 1) j r := by
  unfold fallingEst
  have hnum : ((r + 1).descFactorial (j + 1) : ℝ) - (r.descFactorial (j + 1) : ℝ) =
      ((j + 1 : ℕ) : ℝ) * (r.descFactorial j : ℝ) := by
    have h1 : (r + 1).descFactorial (j + 1) = (r + 1) * r.descFactorial j :=
      Nat.succ_descFactorial_succ r j
    have h2 : r.descFactorial (j + 1) = (r - j) * r.descFactorial j :=
      Nat.descFactorial_succ r j
    rw [h1, h2]
    rcases le_or_gt j r with hjr | hjr
    · push_cast [Nat.cast_sub hjr]; ring
    · have hz : r.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hjr
      simp [hz]
  have hden : (N.descFactorial (j + 1) : ℝ) = (N : ℝ) * ((N - 1).descFactorial j : ℝ) := by
    have hN1 : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hN1, Nat.succ_descFactorial_succ]
    rw [← hN1, Nat.cast_mul]
  rw [← sub_div, hnum, hden]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD0 : ((N - 1).descFactorial j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  field_simp [hN0, hD0]

/-- Exact 1st raw moment and 2nd–4th central moments of `Bin(N, p)`. -/
theorem binomialProb_mean (N : ℕ) (p : ℝ) :
    ∑ r ∈ Finset.range (N + 1), binomialProb N r p * (r : ℝ) = (N : ℝ) * p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [binomialProb]
  · have h := sum_binomialProb_mul_fallingEst (N := N) (j := 1) hN p
    have h1 : ∀ r, fallingEst N 1 r = (r : ℝ) / (N : ℝ) := fun r => by simp [fallingEst]
    simp_rw [h1] at h
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hmul : ∑ r ∈ Finset.range (N + 1), binomialProb N r p * (r : ℝ) =
        (N : ℝ) * ∑ r ∈ Finset.range (N + 1), binomialProb N r p * ((r : ℝ) / (N : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by field_simp [hN0]
    rw [hmul, h, pow_one]

theorem binomialProb_sum_descFactorial (N j : ℕ) (p : ℝ) :
    ∑ r ∈ Finset.range (N + 1), binomialProb N r p * (r.descFactorial j : ℝ) =
      (N.descFactorial j : ℝ) * p ^ j := by
  rcases le_or_gt j N with hj | hj
  · have h := sum_binomialProb_mul_fallingEst hj p
    have hD0 : (N.descFactorial j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hj).ne'
    have hmul : ∑ r ∈ Finset.range (N + 1), binomialProb N r p * (r.descFactorial j : ℝ) =
        (N.descFactorial j : ℝ) *
          ∑ r ∈ Finset.range (N + 1), binomialProb N r p * fallingEst N j r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by unfold fallingEst; field_simp [hD0]
    rw [hmul, h]
  · have hNz : N.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hj
    rw [hNz, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero]

private lemma descFactorial_two_real (r : ℕ) :
    (r.descFactorial 2 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
  rcases r with _ | r
  · simp
  · rw [Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast; ring

private lemma descFactorial_three_real (r : ℕ) :
    (r.descFactorial 3 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) := by
  rcases r with _ | _ | r
  · simp
  · simp [Nat.descFactorial]
  · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast; ring

private lemma descFactorial_four_real (r : ℕ) :
    (r.descFactorial 4 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3) := by
  rcases r with _ | _ | _ | r
  · simp
  · simp [Nat.descFactorial]
  · simp [Nat.descFactorial]
  · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one]
    push_cast; ring

theorem binomialProb_central_sq (N : ℕ) (p : ℝ) :
    ∑ r ∈ Finset.range (N + 1), binomialProb N r p * ((r : ℝ) - (N : ℝ) * p) ^ 2 =
      (N : ℝ) * p * (1 - p) := by
  have h0 := sum_binomialProb_eq_one N p
  have h1 := binomialProb_mean N p
  have h2 := binomialProb_sum_descFactorial N 2 p
  simp_rw [descFactorial_two_real] at h2
  have hexp : ∀ r : ℕ, binomialProb N r p * ((r : ℝ) - (N : ℝ) * p) ^ 2 =
      binomialProb N r p * ((r : ℝ) * ((r : ℝ) - 1)) +
      (1 - 2 * (N : ℝ) * p) * (binomialProb N r p * (r : ℝ)) +
      binomialProb N r p * ((N : ℝ) * p) ^ 2 := fun r => by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [h2, h1, h0]; ring

theorem binomialProb_central_cube (N : ℕ) (p : ℝ) :
    ∑ r ∈ Finset.range (N + 1), binomialProb N r p * ((r : ℝ) - (N : ℝ) * p) ^ 3 =
      (N : ℝ) * p * (1 - p) * (1 - 2 * p) := by
  have h0 := sum_binomialProb_eq_one N p
  have h1 := binomialProb_mean N p
  have h2 := binomialProb_sum_descFactorial N 2 p
  have h3 := binomialProb_sum_descFactorial N 3 p
  simp_rw [descFactorial_two_real] at h2
  simp_rw [descFactorial_three_real] at h3
  set μ : ℝ := (N : ℝ) * p
  have hexp : ∀ r : ℕ, binomialProb N r p * ((r : ℝ) - μ) ^ 3 =
      binomialProb N r p * ((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2)) +
      (3 - 3 * μ) * (binomialProb N r p * ((r : ℝ) * ((r : ℝ) - 1))) +
      (1 - 3 * μ + 3 * μ ^ 2) * (binomialProb N r p * (r : ℝ)) -
      binomialProb N r p * μ ^ 3 := fun r => by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  rw [h3, h2, h1, h0]; simp only [μ]; ring

theorem binomialProb_central_four (N : ℕ) (p : ℝ) :
    ∑ r ∈ Finset.range (N + 1), binomialProb N r p * ((r : ℝ) - (N : ℝ) * p) ^ 4 =
      (N : ℝ) * p * (1 - p) * (1 + 3 * ((N : ℝ) - 2) * p * (1 - p)) := by
  have h0 := sum_binomialProb_eq_one N p
  have h1 := binomialProb_mean N p
  have h2 := binomialProb_sum_descFactorial N 2 p
  have h3 := binomialProb_sum_descFactorial N 3 p
  have h4 := binomialProb_sum_descFactorial N 4 p
  simp_rw [descFactorial_two_real] at h2
  simp_rw [descFactorial_three_real] at h3
  simp_rw [descFactorial_four_real] at h4
  set μ : ℝ := (N : ℝ) * p
  have hexp : ∀ r : ℕ, binomialProb N r p * ((r : ℝ) - μ) ^ 4 =
      binomialProb N r p * ((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3)) +
      (6 - 4 * μ) * (binomialProb N r p * ((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2))) +
      (7 - 12 * μ + 6 * μ ^ 2) * (binomialProb N r p * ((r : ℝ) * ((r : ℝ) - 1))) +
      (1 - 4 * μ + 6 * μ ^ 2 - 4 * μ ^ 3) * (binomialProb N r p * (r : ℝ)) +
      binomialProb N r p * μ ^ 4 := fun r => by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [h4, h3, h2, h1, h0]; simp only [μ]; ring

/-! ### Part 3: Exact Bernstein–Chebyshev estimator `bernsteinCoeff` -/

/-- Exact finite-sample Bernstein coefficient for a degree-`≤ L` polynomial `P`:
`c_m = (1 / C(N, m)) * ∑_{j=0}^m P.coeff j * C(L - j, m - j)` for `m ≤ L`, and `0` for `m > L`.
Its exact expectation under `Bin(N, p)` is `(1 - p)^(N - L) * P.eval p`. -/
noncomputable def bernsteinCoeff (N L : ℕ) (P : ℝ[X]) (m : ℕ) : ℝ :=
  if m ≤ L then
    (∑ j ∈ Finset.range (m + 1), P.coeff j * ((L - j).choose (m - j) : ℝ)) / (N.choose m : ℝ)
  else 0

theorem sum_binomialProb_mul_bernsteinCoeff {N L : ℕ} (hLN : L ≤ N) {P : ℝ[X]}
    (hdeg : P.natDegree ≤ L) (p : ℝ) :
    ∑ m ∈ Finset.range (N + 1), binomialProb N m p * bernsteinCoeff N L P m =
      (1 - p) ^ (N - L) * P.eval p := by
  have htrunc : ∑ m ∈ Finset.range (N + 1), binomialProb N m p * bernsteinCoeff N L P m =
      ∑ m ∈ Finset.range (L + 1),
        (∑ j ∈ Finset.range (m + 1), P.coeff j * ((L - j).choose (m - j) : ℝ)) *
          p ^ m * (1 - p) ^ (N - m) := by
    have hsub : ∑ m ∈ Finset.range (N + 1), binomialProb N m p * bernsteinCoeff N L P m =
        ∑ m ∈ Finset.range (L + 1), binomialProb N m p * bernsteinCoeff N L P m := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot => ?_
      rw [Finset.mem_range] at hm hnot
      simp [bernsteinCoeff, show ¬ (m ≤ L) by omega]
    rw [hsub]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hmL : m ≤ L := by omega
    have hch_ne : (N.choose m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    unfold binomialProb bernsteinCoeff
    simp only [hmL, ↓reduceIte]
    field_simp [hch_ne]
  rw [htrunc]
  have hpad : ∀ m ∈ Finset.range (L + 1),
      (∑ j ∈ Finset.range (m + 1), P.coeff j * ((L - j).choose (m - j) : ℝ)) *
        p ^ m * (1 - p) ^ (N - m) =
      ∑ j ∈ Finset.range (L + 1),
        if j ≤ m then P.coeff j * ((L - j).choose (m - j) : ℝ) * p ^ m * (1 - p) ^ (N - m)
        else 0 := fun m hm => by
    rw [Finset.mem_range] at hm
    rw [Finset.sum_mul, Finset.sum_mul]
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [Finset.sum_congr rfl hpad, Finset.sum_comm,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hjL : j ≤ L := by omega
  have hinner : ∑ m ∈ Finset.range (L + 1),
      (if j ≤ m then P.coeff j * ((L - j).choose (m - j) : ℝ) * p ^ m * (1 - p) ^ (N - m)
        else 0) =
      (1 - p) ^ (N - L) * (P.coeff j * p ^ j) *
        ∑ s ∈ Finset.range (L - j + 1), binomialProb (L - j) s p := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m - j)
      (fun m hm => by rw [Finset.mem_filter, Finset.mem_range] at hm; rw [Finset.mem_range]; omega)
      (fun m₁ hm₁ m₂ hm₂ h => by rw [Finset.mem_filter] at hm₁ hm₂; omega)
      (fun s hs => ⟨s + j, by
        rw [Finset.mem_range] at hs; rw [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩)
      (fun m hm => ?_)
    rw [Finset.mem_filter, Finset.mem_range] at hm
    unfold binomialProb
    have hm_eq : m = j + (m - j) := by omega
    have hsub_eq : N - m = (N - L) + ((L - j) - (m - j)) := by omega
    have hp_m : p ^ m = p ^ j * p ^ (m - j) := by rw [← pow_add, ← hm_eq]
    rw [hsub_eq, pow_add, hp_m]
    ring
  rw [hinner, sum_binomialProb_eq_one, mul_one]

/-- Coefficient bound for `bernsteinCoeff`: when `2 * L ≤ N`, `1 ≤ N`, and `2 * L / N ≤ R`,
`|bernsteinCoeff N L P m| ≤ polyNorm P R` for every `m : ℕ`. -/
theorem abs_bernsteinCoeff_le_polyNorm {N L : ℕ} (hLN : 2 * L ≤ N) (hN : 1 ≤ N)
    {P : ℝ[X]} (hdeg : P.natDegree ≤ L) {R : ℝ} (hR : 2 * (L : ℝ) / (N : ℝ) ≤ R) (m : ℕ) :
    |bernsteinCoeff N L P m| ≤ polyNorm P R := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  unfold bernsteinCoeff
  split_ifs with hmL
  · have hch_pos : (0 : ℝ) < (N.choose m : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [abs_div, abs_of_pos hch_pos]
    have hratio : ∀ j ≤ m, ((L - j).choose (m - j) : ℝ) / (N.choose m : ℝ) ≤ R ^ j :=
      fun j hjm => by
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hden_eq : (N.choose m : ℝ) * (m.factorial : ℝ) = (N.descFactorial m : ℝ) := by
        exact_mod_cast choose_mul_factorial_eq_descFactorial_nat N m
      have hnum_le : ((L - j).choose (m - j) : ℝ) * (m.factorial : ℝ) ≤ (L : ℝ) ^ m := by
        have h1 : ((L - j).choose (m - j) : ℝ) * ((m - j).factorial : ℝ) =
            ((L - j).descFactorial (m - j) : ℝ) := by
          exact_mod_cast choose_mul_factorial_eq_descFactorial_nat (L - j) (m - j)
        have h2 : (m.descFactorial j : ℝ) * ((m - j).factorial : ℝ) = (m.factorial : ℝ) := by
          exact_mod_cast descFactorial_mul_factorial_sub_eq m j hjm
        have h3 : ((L - j).choose (m - j) : ℝ) * (m.factorial : ℝ) =
            (m.descFactorial j : ℝ) * ((L - j).descFactorial (m - j) : ℝ) := by
          rw [← h2, ← h1]; ring
        rw [h3]
        have ha : (m.descFactorial j : ℝ) ≤ (L : ℝ) ^ j :=
          (descFactorial_le_pow m j).trans
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmL) j)
        have hb : ((L - j).descFactorial (m - j) : ℝ) ≤ (L : ℝ) ^ (m - j) :=
          (descFactorial_le_pow (L - j) (m - j)).trans
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le L j) (m - j))
        calc (m.descFactorial j : ℝ) * ((L - j).descFactorial (m - j) : ℝ)
            ≤ (L : ℝ) ^ j * (L : ℝ) ^ (m - j) :=
              mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
          _ = (L : ℝ) ^ m := by rw [← pow_add, Nat.add_sub_of_le hjm]
      have hden_ge : ((N : ℝ) / 2) ^ m ≤ (N.descFactorial m : ℝ) :=
        descFactorial_ge_half_pow (by omega)
      have hratio_m : ((L - j).choose (m - j) : ℝ) / (N.choose m : ℝ) ≤
          (2 * (L : ℝ) / (N : ℝ)) ^ m := by
        rw [show ((L - j).choose (m - j) : ℝ) / (N.choose m : ℝ) =
          (((L - j).choose (m - j) : ℝ) * (m.factorial : ℝ)) /
          ((N.choose m : ℝ) * (m.factorial : ℝ)) by field_simp [hch_pos.ne', hfac_pos.ne'],
          hden_eq]
        calc (((L - j).choose (m - j) : ℝ) * (m.factorial : ℝ)) / (N.descFactorial m : ℝ)
            ≤ (L : ℝ) ^ m / ((N : ℝ) / 2) ^ m :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
          _ = (2 * (L : ℝ) / (N : ℝ)) ^ m := by rw [← div_pow]; congr 1; field_simp [hNpos.ne']
      have hle1 : 2 * (L : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNpos]; exact_mod_cast hLN
      have hpow_dec : (2 * (L : ℝ) / (N : ℝ)) ^ m ≤ (2 * (L : ℝ) / (N : ℝ)) ^ j :=
        pow_le_pow_of_le_one (by positivity) hle1 hjm
      exact (hratio_m.trans hpow_dec).trans (pow_le_pow_left₀ (by positivity) hR j)
    calc |∑ j ∈ Finset.range (m + 1), P.coeff j * ((L - j).choose (m - j) : ℝ)| / (N.choose m : ℝ)
        ≤ (∑ j ∈ Finset.range (m + 1), |P.coeff j * ((L - j).choose (m - j) : ℝ)|) /
            (N.choose m : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hch_pos.le
      _ = ∑ j ∈ Finset.range (m + 1), |P.coeff j| *
            (((L - j).choose (m - j) : ℝ) / (N.choose m : ℝ)) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (a := ((L - j).choose (m - j) : ℝ)) (Nat.cast_nonneg _),
            mul_div_assoc]
      _ ≤ ∑ j ∈ Finset.range (m + 1), |P.coeff j| * R ^ j := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_range] at hj
          exact mul_le_mul_of_nonneg_left (hratio j (by omega)) (abs_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (L + 1), |P.coeff j| * R ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ =>
            mul_nonneg (abs_nonneg _) (pow_nonneg hR0 _)
      _ = polyNorm P R := (polyNorm_eq_sum_of_natDegree_le hdeg R).symm
  · rw [abs_zero]; exact polyNorm_nonneg P hR0

/-! ### Part 4: McDiarmid wrappers and Median-of-Means booster -/

private lemma sum_pi_indicator_eq_toOuterMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (A : (∀ i, α i) → Prop)
    [DecidablePred A] :
    ∑ x : ∀ i, α i, (pi p x).toReal * (if A x then (1 : ℝ) else 0) =
      ((pi p).toOuterMeasure {x | A x}).toReal := by
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum (fun x _ => by
    by_cases hx : A x
    · rw [Set.indicator_of_mem hx]; exact PMF.apply_ne_top _ _
    · rw [Set.indicator_of_notMem hx]; exact ENNReal.zero_ne_top)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : A x <;> simp [Set.indicator, hx]

/-- McDiarmid's two-sided inequality specialized to `iid P N` with uniform step bound `c`. -/
theorem iid_abs_sub_mean_ge_le {α : Type*} [Fintype α]
    (P : PMF α) {N : ℕ} (f : (Fin N → α) → ℝ) {c : ℝ}
    (hbd : ∀ x i a, |f (Function.update x i a) - f x| ≤ c)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ x : Fin N → α, (iid P N x).toReal *
        (if ε ≤ |f x - ∑ y, (iid P N y).toReal * f y| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-2 * ε ^ 2 / ((N : ℝ) * c ^ 2)) := by
  classical
  have hpi := HasBoundedDifferences.pi_abs_sub_mean_ge (c := fun _ : Fin N => c)
    (fun x i a => hbd x i a) (fun _ : Fin N => P) hε
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpi
  have heq : iid P N = pi (fun _ : Fin N => P) := iid_eq_pi P N
  rw [heq]
  have hind := sum_pi_indicator_eq_toOuterMeasure (fun _ : Fin N => P)
    (fun x => ε ≤ |f x - ∑ y, (pi (fun _ : Fin N => P) y).toReal * f y|)
  rw [hind]
  exact hpi

/-- McDiarmid's two-sided inequality for paired independent sample tuples `(iid P N, iid Q N)`
with coordinate step bounds `c₁` on `x` and `c₂` on `y`. -/
theorem paired_iid_abs_sub_mean_ge_le {α : Type*} [Fintype α]
    (P Q : PMF α) {N : ℕ} (f : (Fin N → α) → (Fin N → α) → ℝ) {c₁ c₂ : ℝ}
    (hbd₁ : ∀ x y i a, |f (Function.update x i a) y - f x y| ≤ c₁)
    (hbd₂ : ∀ x y i a, |f x (Function.update y i a) - f x y| ≤ c₂)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let μ := ∑ x : Fin N → α, ∑ y : Fin N → α, (iid P N x).toReal * (iid Q N y).toReal * f x y
    ∑ x : Fin N → α, ∑ y : Fin N → α, (iid P N x).toReal * (iid Q N y).toReal *
        (if ε ≤ |f x y - μ| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-2 * ε ^ 2 / ((N : ℝ) * c₁ ^ 2 + (N : ℝ) * c₂ ^ 2)) := by
  classical
  intro μ
  let pFam : Fin N ⊕ Fin N → PMF α := Sum.elim (fun _ => P) (fun _ => Q)
  let F : (Fin N ⊕ Fin N → α) → ℝ := fun z => f (z ∘ Sum.inl) (z ∘ Sum.inr)
  let cFam : Fin N ⊕ Fin N → ℝ := Sum.elim (fun _ => c₁) (fun _ => c₂)
  have hbdF : HasBoundedDifferences F cFam := by
    intro z j a
    rcases j with i | i
    · have hl : (Function.update z (Sum.inl i) a) ∘ Sum.inl =
      Function.update (z ∘ Sum.inl) i a := by
        funext k; by_cases hki : k = i <;> simp [Function.update, hki]
      have hr : (Function.update z (Sum.inl i) a) ∘ Sum.inr = z ∘ Sum.inr := by
        funext k; simp [Function.update]
      simpa only [F, cFam, Sum.elim_inl, hl, hr] using hbd₁ (z ∘ Sum.inl) (z ∘ Sum.inr) i a
    · have hl : (Function.update z (Sum.inr i) a) ∘ Sum.inl = z ∘ Sum.inl := by
        funext k; simp [Function.update]
      have hr : (Function.update z (Sum.inr i) a) ∘ Sum.inr =
        Function.update (z ∘ Sum.inr) i a := by
        funext k; by_cases hki : k = i <;> simp [Function.update, hki]
      simpa only [F, cFam, Sum.elim_inr, hl, hr] using hbd₂ (z ∘ Sum.inl) (z ∘ Sum.inr) i a
  have hpi := hbdF.pi_abs_sub_mean_ge pFam hε
  have hsum_c : ∑ j : Fin N ⊕ Fin N, cFam j ^ 2 = (N : ℝ) * c₁ ^ 2 + (N : ℝ) * c₂ ^ 2 := by
    simp [cFam, Fintype.sum_sum_type]
  rw [hsum_c] at hpi
  have hbridge : ∀ G : (Fin N → α) → (Fin N → α) → ℝ,
      ∑ z : Fin N ⊕ Fin N → α, (pi pFam z).toReal * G (z ∘ Sum.inl) (z ∘ Sum.inr) =
      ∑ x : Fin N → α, ∑ y : Fin N → α, (iid P N x).toReal * (iid Q N y).toReal * G x y := by
    intro G
    rw [← Fintype.sum_prod_type', ← (Equiv.sumArrowEquivProdArrow (Fin N) (Fin N) α).sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [pi_apply, iid_apply, pFam, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
      ENNReal.toReal_mul]
    rfl
  have hmean : ∑ z : Fin N ⊕ Fin N → α, (pi pFam z).toReal * F z = μ := hbridge f
  rw [hmean] at hpi
  have hlhs : ∑ x : Fin N → α, ∑ y : Fin N → α, (iid P N x).toReal * (iid Q N y).toReal *
      (if ε ≤ |f x y - μ| then (1 : ℝ) else 0) =
      ((pi pFam).toOuterMeasure {z | ε ≤ |F z - μ|}).toReal := by
    rw [← hbridge (fun x y => if ε ≤ |f x y - μ| then (1 : ℝ) else 0)]
    exact sum_pi_indicator_eq_toOuterMeasure pFam (fun z => ε ≤ |F z - μ|)
  rw [hlhs]
  exact hpi

/-- Order-statistic median on `Fin B → ℝ` defined as `inf_{S : |S| = B/2 + 1} sup_{b ∈ S} v b`. -/
noncomputable def medianFin {B : ℕ} (v : Fin B → ℝ) : ℝ :=
  if hB : 0 < B then
    Finset.inf' (Finset.univ.powersetCard (B / 2 + 1))
      (by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.powersetCard_eq_empty]
        simp only [Finset.card_univ, Fintype.card_fin]; omega)
      (fun S => if hS : S.Nonempty then S.sup' hS v else 0)
  else 0

theorem abs_medianFin_sub_lt_of_card_good {B : ℕ} (hB : 0 < B) (v : Fin B → ℝ) (θ ε : ℝ)
    (hgood : B / 2 + 1 ≤ (Finset.univ.filter fun b : Fin B => |v b - θ| < ε).card) :
    |medianFin v - θ| < ε := by
  set G := Finset.univ.filter fun b : Fin B => |v b - θ| < ε
  have hm_pos : 0 < B / 2 + 1 := Nat.succ_pos _
  rw [abs_lt]
  simp only [medianFin, hB, ↓reduceDIte]
  constructor
  · rw [lt_sub_iff_add_lt, Finset.lt_inf'_iff]
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    simp only [hSne, ↓reduceDIte]
    have hinter : (S ∩ G).Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      have hdisj : Disjoint S G := Finset.disjoint_iff_inter_eq_empty.mpr hEmpty
      have hle : (S ∪ G).card ≤ B := by
        simpa using Finset.card_le_univ (S ∪ G)
      rw [Finset.card_union_of_disjoint hdisj] at hle
      omega
    obtain ⟨b, hb⟩ := hinter
    rw [Finset.mem_inter] at hb
    have hbg : |v b - θ| < ε := (Finset.mem_filter.mp hb.2).2
    have hvb : θ - ε < v b := by linarith [(abs_lt.mp hbg).1]
    have hle : v b ≤ S.sup' hSne v := Finset.le_sup' v hb.1
    linarith
  · obtain ⟨S₀, hS₀G, hS₀card⟩ := Finset.exists_subset_card_eq hgood
    have hS₀mem : S₀ ∈ (Finset.univ : Finset (Fin B)).powersetCard (B / 2 + 1) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀card⟩
    have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
    have hinf_le : Finset.inf' (Finset.univ.powersetCard (B / 2 + 1)) ⟨S₀, hS₀mem⟩
        (fun S => if hS : S.Nonempty then S.sup' hS v else 0) ≤ S₀.sup' hS₀ne v := by
      have := Finset.inf'_le (fun S : Finset (Fin B) => if hS : S.Nonempty then S.sup' hS v else 0)
        hS₀mem
      simpa only [hS₀ne, ↓reduceDIte] using this
    have hsup_lt : S₀.sup' hS₀ne v < θ + ε := by
      rw [Finset.sup'_lt_iff]
      intro b hb
      have hbg : |v b - θ| < ε := (Finset.mem_filter.mp (hS₀G hb)).2
      linarith [(abs_lt.mp hbg).2]
    linarith

/-- **Median-of-Means booster**: if an estimator `est` on `N₀` samples achieves error `< ε` with
probability `≥ 3 / 4` (failure probability `≤ 1 / 4`), then taking `medianFin` over `B` independent
blocks of size `N₀` achieves error `< ε` with failure probability `≤ exp (-B / 8)`. -/
theorem medianOfMeans_failure_le {α : Type*} [Fintype α]
    (P : PMF α) (N₀ B : ℕ) (hB : 1 ≤ B) (est : (Fin N₀ → α) → ℝ) (θ ε : ℝ)
    (hbase : ∑ x : Fin N₀ → α, (iid P N₀ x).toReal *
        (if ε ≤ |est x - θ| then (1 : ℝ) else 0) ≤ 1 / 4) :
    ∑ z : Fin B → Fin N₀ → α, (pi (fun _ : Fin B => iid P N₀) z).toReal *
        (if ε ≤ |medianFin (fun b => est (z b)) - θ| then (1 : ℝ) else 0) ≤
      Real.exp (-(B : ℝ) / 8) := by
  classical
  let bad : (Fin B → Fin N₀ → α) → ℝ :=
    fun z => ∑ b : Fin B, if ε ≤ |est (z b) - θ| then (1 : ℝ) else 0
  have hbd : HasBoundedDifferences bad (fun _ : Fin B => (1 : ℝ)) := by
    refine hasBoundedDifferences_sum (score := fun (_ : Fin B) (x : Fin N₀ → α) =>
      if ε ≤ |est x - θ| then (1 : ℝ) else 0) fun _ x y => ?_
    split_ifs <;> norm_num
  have hmean : ∑ z : Fin B → Fin N₀ → α,
      (pi (fun _ : Fin B => iid P N₀) z).toReal * bad z ≤ (B : ℝ) / 4 := by
    simp only [bad, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ b : Fin B, ∑ z : Fin B → Fin N₀ → α,
            (pi (fun _ : Fin B => iid P N₀) z).toReal * (if ε ≤ |est (z b) - θ| then (1 : ℝ) else 0)
        = ∑ _b : Fin B, ∑ x : Fin N₀ → α,
            (iid P N₀ x).toReal * (if ε ≤ |est x - θ| then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          exact sum_pi_mul_eval (fun _ : Fin B => iid P N₀) b
            (fun x => if ε ≤ |est x - θ| then (1 : ℝ) else 0)
      _ ≤ ∑ _b : Fin B, (1 / 4 : ℝ) := Finset.sum_le_sum fun _ _ => hbase
      _ = (B : ℝ) / 4 := by simp [div_eq_mul_inv]
  have hdet : ∀ z : Fin B → Fin N₀ → α,
      ε ≤ |medianFin (fun b => est (z b)) - θ| →
      (∑ w, (pi (fun _ : Fin B => iid P N₀) w).toReal * bad w) + (B : ℝ) / 4 ≤ bad z := by
    intro z hfail
    have hnotgood : ¬ (B / 2 + 1 ≤
        (Finset.univ.filter fun b : Fin B => |est (z b) - θ| < ε).card) := fun hgood =>
      not_lt.mpr hfail (abs_medianFin_sub_lt_of_card_good hB (fun b => est (z b)) θ ε hgood)
    have hbad_card : B - B / 2 ≤
        (Finset.univ.filter fun b : Fin B => ε ≤ |est (z b) - θ|).card := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin B))) (p := fun b => |est (z b) - θ| < ε)
      simp only [Finset.card_univ, Fintype.card_fin, not_lt] at htot
      omega
    have hbad_eq : bad z =
        ((Finset.univ.filter fun b : Fin B => ε ≤ |est (z b) - θ|).card : ℝ) := by
      simp only [bad, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hhalf : (B : ℝ) / 2 ≤ bad z := by
      rw [hbad_eq]
      have hle : ((B - B / 2 : ℕ) : ℝ) ≤
          ((Finset.univ.filter fun b : Fin B => ε ≤ |est (z b) - θ|).card : ℝ) := by
        exact_mod_cast hbad_card
      have h2 : B ≤ 2 * (B - B / 2) := by omega
      have h2r : (B : ℝ) ≤ 2 * ((B - B / 2 : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    linarith
  have hle_ind :
      ∑ z : Fin B → Fin N₀ → α, (pi (fun _ : Fin B => iid P N₀) z).toReal *
          (if ε ≤ |medianFin (fun b => est (z b)) - θ| then (1 : ℝ) else 0) ≤
      ∑ z : Fin B → Fin N₀ → α, (pi (fun _ : Fin B => iid P N₀) z).toReal *
          (if (∑ w, (pi (fun _ : Fin B => iid P N₀) w).toReal * bad w) + (B : ℝ) / 4 ≤ bad z
            then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (hdet z h1)).elim
    · norm_num
    · exact le_rfl
  refine hle_ind.trans ?_
  rw [sum_pi_indicator_eq_toOuterMeasure]
  have htail := hbd.pi_ge_mean_add (fun _ : Fin B => iid P N₀) (ε := (B : ℝ) / 4) (by positivity)
  refine htail.trans_eq (congrArg Real.exp ?_)
  have hBpos : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hBpos]; ring

end

end Papers.arxiv_2403_09033
