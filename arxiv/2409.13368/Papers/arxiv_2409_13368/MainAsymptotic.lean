module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Thu Nguyen, "Goldbach representations
   with several primes", arXiv:2409.13368, https://arxiv.org/abs/2409.13368, DOI:
   https://doi.org/10.1016/j.jnt.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13368.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2409_13368.CesaroDecomposition
import Papers.arxiv_2409_13368.ShortIntervalMean

/-!
# Conditional Asymptotic Formulas for `S_k(X)` and `S_2(X)` Under RH (`§2`)

This module combines the inclusion-exclusion and Cesàro main-term decomposition
(`Papers.«arxiv-2409.13368».CesaroDecomposition`) with the Goldston–Yang dyadic mean-value bound
(`Papers.«arxiv-2409.13368».ShortIntervalMean`) to formalize the main Section 2 asymptotic
theorems of Thi Thu Nguyen, *Goldbach representations with several primes* (`arXiv:2409.13368v1`,
§2):

* `circleIntegral_eq_of_le`, `intervalMean_circleIntegral_eq`, and
  `exists_norm_circleIntegral_le_rh`: constancy of the circle-method integral
  `∫_0^1 S_0(α, x)^k I(X, -α) dα` in `x ≥ X`, identification with its dyadic expected value
  `E_X`, and the conditional bound `\eqref{I_0}` of order `O_k(X^{k - 1} (log X)^3)`.
* `goldbachZeroSum_eq_neg_mul_re` and `goldbachZeroSum_two_eq`: explicit scalar factorization of
  `H_k(X)` and specialization `H_2(X) = -2 Re ∑_ρ X^{ρ + 1} / (ρ (ρ + 1))`.
* `goldbachAverage_eq_asymptotic_rh` (**Theorem `\label{1}`**): strong induction on `k ≥ 2`
  yielding `S_k(X) = X^k / k! + H_k(X) + O_k(X^{k - 1} (log X)^3)` for all `X ≥ k` under `RH`.
* `goldbachAverage_two_eq_asymptotic_rh` (**Theorem `\label{0}`**): specialization to `k = 2`
  giving `S_2(X) = X^2 / 2 - 2 Re ∑_ρ X^{ρ + 1} / (ρ (ρ + 1)) + O(X (log X)^3)` for `X ≥ 2`.
* `goldbachAverage_sub_main_le_of_rh`: conditional bound
  `|S_k(X) - X^k / k!| ≤ C X^{k - 1/2 + ε}` for all `ε > 0` and `X ≥ k`, used for the forward
  direction of Theorem `\label{2}`.

* **Source correspondence** (`arXiv:2409.13368v1`): Section 2 circle-integral bound
  `\eqref{I_0}`, **Theorem `\label{1}`**, **Theorem `\label{0}`**, and the conditional upper
  bound used in **Theorem `\label{2}`**.
* **Source discrepancies**: None.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2409_13368

open Complex Filter Finset MeasureTheory Real Set
open scoped BigOperators

/-! ### 1. Circle-Method Integral `\eqref{I_0}` via Constant Dyadic Averaging -/

/-- For `k ≥ 2` and `X ≤ x`, the circle-method integral `∫_0^1 S_0(α, x)^k I(X, -α) dα` is
independent of the auxiliary cutoff `x`. -/
theorem circleIntegral_eq_of_le {k : ℕ} (hk : 2 ≤ k) {X x : ℝ} (hXx : X ≤ x) :
    ∫ α in (0 : ℝ)..1, expSumCentered α x ^ k * dirichletKernel X (-α) =
      ∫ α in (0 : ℝ)..1, expSumCentered α X ^ k * dirichletKernel X (-α) := by
  have hx := goldbachAverage_eq_circle_decomp hk hXx
  have hX := goldbachAverage_eq_circle_decomp hk (le_refl X)
  linear_combination hX - hx

/-- For `k ≥ 2` and `0 < X`, the dyadic expected value `E_X(∫_0^1 S_0(α, x)^k I(X, -α) dα)`
coincides with `∫_0^1 S_0(α, X)^k I(X, -α) dα`. -/
theorem intervalMean_circleIntegral_eq {k : ℕ} (hk : 2 ≤ k) {X : ℝ} (hX : 0 < X) :
    intervalMean X (fun x ↦
        ∫ α in (0 : ℝ)..1, expSumCentered α x ^ k * dirichletKernel X (-α)) =
      ∫ α in (0 : ℝ)..1, expSumCentered α X ^ k * dirichletKernel X (-α) := by
  rw [intervalMean_def]
  have hcongr :
      ∫ x in X..(2 * X), (∫ α in (0 : ℝ)..1, expSumCentered α x ^ k * dirichletKernel X (-α)) =
        ∫ _x in X..(2 * X),
          ∫ α in (0 : ℝ)..1, expSumCentered α X ^ k * dirichletKernel X (-α) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact circleIntegral_eq_of_le hk hx.1
  rw [hcongr, intervalIntegral.integral_const, Complex.real_smul]
  have hX0 : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  rw [show ((2 * X - X : ℝ) : ℂ) = (X : ℂ) by push_cast; ring, inv_mul_cancel_left₀ hX0]

/-- Pointwise circle-integral bound under `RiemannHypothesis`: for `k ≥ 2`, there exists `C > 0`
such that for all `4 ≤ X ≤ x`, `‖∫_0^1 S_0(α, x)^k I(X, -α) dα‖ ≤ C X^{k - 1} (log X)^3`. -/
theorem exists_norm_circleIntegral_le_rh (hRH : RiemannHypothesis) {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X x : ℝ}, 4 ≤ X → X ≤ x →
      ‖∫ α in (0 : ℝ)..1, expSumCentered α x ^ k * dirichletKernel X (-α)‖ ≤
        C * X ^ (k - 1) * (Real.log X) ^ 3 := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_intervalMean_circle_integral_le_rh hRH hk
  refine ⟨C, hC, fun {X x} hX hXx ↦ ?_⟩
  rw [circleIntegral_eq_of_le hk hXx, ← intervalMean_circleIntegral_eq hk (by linarith)]
  exact hbd hX

/-! ### 2. Explicit Factorization of `H_k(X)` and Real Decomposition -/

/-- Factor `-k` out of the nontrivial-zero sum `H_k(X)`. -/
theorem goldbachZeroSum_eq_neg_mul_re (k : ℕ) (X : ℝ) :
    goldbachZeroSum k X =
      -(k : ℝ) * (∑' idx : Complex.ZetaZeroIdx,
        (X : ℂ) ^ (Complex.zetaZeroVal idx + (k : ℂ) - 1) /
          (∏ r ∈ Finset.range k, (Complex.zetaZeroVal idx + (r : ℂ)))).re := by
  rw [goldbachZeroSum_def]
  have hterm : (fun idx : Complex.ZetaZeroIdx ↦ goldbachZeroTerm k X idx) =
      fun idx ↦ (-(k : ℂ)) * ((X : ℂ) ^ (Complex.zetaZeroVal idx + (k : ℂ) - 1) /
        (∏ r ∈ Finset.range k, (Complex.zetaZeroVal idx + (r : ℂ)))) := by
    ext idx
    rw [goldbachZeroTerm_def, mul_div_assoc]
  rw [hterm, tsum_mul_left, show (-(k : ℂ)) = ((-(k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Specialization of `goldbachZeroSum` to `k = 2`:
`H_2(X) = -2 Re ∑_ρ X^{ρ + 1} / (ρ (ρ + 1))`. -/
theorem goldbachZeroSum_two_eq (X : ℝ) :
    goldbachZeroSum 2 X =
      (-2 : ℝ) * (∑' i : Complex.ZetaZeroIdx,
        (X : ℂ) ^ (Complex.zetaZeroVal i + 1) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re := by
  rw [goldbachZeroSum_eq_neg_mul_re 2 X, Nat.cast_ofNat]
  congr 2
  refine tsum_congr fun i ↦ ?_
  have hexp : Complex.zetaZeroVal i + ((2 : ℕ) : ℂ) - 1 = Complex.zetaZeroVal i + 1 := by
    push_cast
    ring
  have hprod : ∏ r ∈ Finset.range 2, (Complex.zetaZeroVal i + (r : ℂ)) =
      Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1) := by
    simp [Finset.prod_range_succ]
  rw [hexp, hprod]

private lemma goldbachAverage_eq_circle_decomp_re {k : ℕ} (hk : 2 ≤ k) {X x : ℝ} (hXx : X ≤ x) :
    goldbachAverage k X =
      (∫ α in (0 : ℝ)..1, expSumCentered α x ^ k * dirichletKernel X (-α)).re +
        ∑ i ∈ Finset.Icc 1 (k - 2),
          (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) * subGoldbachSum k i X +
        (-1 : ℝ) ^ k * (k : ℝ) * subGoldbachSum k (k - 1) X +
        (-1 : ℝ) ^ (k + 1) * subGoldbachSum k k X := by
  have h := congrArg Complex.re (goldbachAverage_eq_circle_decomp hk hXx)
  have h1 : (∑ i ∈ Finset.Icc 1 (k - 2),
      ((-1 : ℂ) ^ (i + 1) * (k.choose i : ℂ) * (subGoldbachSum k i X : ℂ))) =
      ((∑ i ∈ Finset.Icc 1 (k - 2),
        (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) * subGoldbachSum k i X : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
  have h2 : (-1 : ℂ) ^ k * (k : ℂ) * (subGoldbachSum k (k - 1) X : ℂ) =
      (((-1 : ℝ) ^ k * (k : ℝ) * subGoldbachSum k (k - 1) X : ℝ) : ℂ) := by
    push_cast
    rfl
  have h3 : (-1 : ℂ) ^ (k + 1) * (subGoldbachSum k k X : ℂ) =
      (((-1 : ℝ) ^ (k + 1) * subGoldbachSum k k X : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h1, h2, h3] at h
  simpa only [Complex.add_re, Complex.ofReal_re] using h

private lemma main_term_binomial_cancellation {k : ℕ} (hk : 2 ≤ k) (X : ℝ) :
    (∑ i ∈ Finset.Icc 1 (k - 2),
        (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) *
          (X ^ k / (k.factorial : ℝ) - ((k - i : ℕ) : ℝ) *
            (∑' idx : Complex.ZetaZeroIdx,
              ((X : ℂ) ^ (Complex.zetaZeroVal idx + (k : ℂ) - 1) /
                (∏ r ∈ Finset.range k, (Complex.zetaZeroVal idx + (r : ℂ))))).re)) +
      (-1 : ℝ) ^ k * (k : ℝ) *
        (X ^ k / (k.factorial : ℝ) -
          (∑' idx : Complex.ZetaZeroIdx,
            ((X : ℂ) ^ (Complex.zetaZeroVal idx + (k : ℂ) - 1) /
              (∏ r ∈ Finset.range k, (Complex.zetaZeroVal idx + (r : ℂ))))).re) +
      (-1 : ℝ) ^ (k + 1) * (X ^ k / (k.factorial : ℝ)) =
      X ^ k / (k.factorial : ℝ) + goldbachZeroSum k X := by
  set M : ℝ := X ^ k / (k.factorial : ℝ)
  set Z : ℝ := (∑' idx : Complex.ZetaZeroIdx,
    ((X : ℂ) ^ (Complex.zetaZeroVal idx + (k : ℂ) - 1) /
      (∏ r ∈ Finset.range k, (Complex.zetaZeroVal idx + (r : ℂ))))).re
  let f : ℕ → ℝ := fun i ↦
    (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) * (M - ((k - i : ℕ) : ℝ) * Z)
  have hch_pred : (k.choose (k - 1) : ℝ) = (k : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [Nat.choose_succ_self_right]
  have hterm_pred : (-1 : ℝ) ^ k * (k : ℝ) * (M - Z) = f (k - 1) := by
    dsimp only [f]
    rw [show (k - 1) + 1 = k by omega, show k - (k - 1) = 1 by omega, hch_pred]
    simp
  have hterm_self : (-1 : ℝ) ^ (k + 1) * M = f k := by
    dsimp only [f]
    simp
  have hfold :
      (∑ i ∈ Finset.Icc 1 (k - 2), f i) + f (k - 1) + f k =
        ∑ i ∈ Finset.Icc 1 k, f i := by
    have hIcc1 : Finset.Icc 1 (k - 1) = insert (k - 1) (Finset.Icc 1 (k - 2)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hIcc2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : k - 1 ∉ Finset.Icc 1 (k - 2) := by
      simp only [Finset.mem_Icc]
      omega
    have hnot2 : k ∉ Finset.Icc 1 (k - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc2, Finset.sum_insert hnot2, hIcc1, Finset.sum_insert hnot1]
    ring
  rw [hterm_pred, hterm_self, hfold]
  dsimp only [f]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hsum2 :
      ∑ i ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) * (((k - i : ℕ) : ℝ) * Z) =
        (∑ i ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) * ((k - i : ℕ) : ℝ)) * Z := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum2, sum_Icc_neg_one_pow_mul_choose (by omega),
    sum_Icc_neg_one_pow_mul_choose_mul_sub hk, goldbachZeroSum_eq_neg_mul_re]
  ring

private lemma exists_bound_sum_Icc_subGoldbachSum {k : ℕ} (hk : 2 ≤ k)
    (hIH : ∀ m : ℕ, m < k → 2 ≤ m → ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {x : ℝ}, (m : ℝ) ≤ x →
      |goldbachAverage m x - (x ^ m / (m.factorial : ℝ) + goldbachZeroSum m x)| ≤
        C₀ * x ^ (m - 1) * (Real.log x) ^ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, (k : ℝ) ≤ X →
      ∑ i ∈ Finset.Icc 1 (k - 2), (k.choose i : ℝ) *
        |subGoldbachSum k i X - (X ^ k / (k.factorial : ℝ) - ((k - i : ℕ) : ℝ) *
          (∑' idx : Complex.ZetaZeroIdx,
            ((X : ℂ) ^ (Complex.zetaZeroVal idx + (k : ℂ) - 1) /
              (∏ r ∈ Finset.range k, (Complex.zetaZeroVal idx + (r : ℂ))))).re)| ≤
        C * X ^ (k - 1) * (Real.log X) ^ 3 := by
  classical
  have hs : ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ i ∧ i ≤ k - 2) →
      ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, (k : ℝ) ≤ X →
        ∑ i ∈ s, (k.choose i : ℝ) *
          |subGoldbachSum k i X - (X ^ k / (k.factorial : ℝ) - ((k - i : ℕ) : ℝ) *
            (∑' idx : Complex.ZetaZeroIdx,
              ((X : ℂ) ^ (Complex.zetaZeroVal idx + (k : ℂ) - 1) /
                (∏ r ∈ Finset.range k, (Complex.zetaZeroVal idx + (r : ℂ))))).re)| ≤
          C * X ^ (k - 1) * (Real.log X) ^ 3 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨1, one_pos, fun {X} hXk ↦ ?_⟩
      simp only [Finset.sum_empty, one_mul]
      have hX2 : (2 : ℝ) ≤ X := (by exact_mod_cast hk : (2 : ℝ) ≤ (k : ℝ)).trans hXk
      have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
      positivity
    | insert a t ha ih_t =>
      intro hmem
      have ha_bd := hmem a (Finset.mem_insert_self a t)
      obtain ⟨C_a, hC_a, hbd_a⟩ := exists_abs_subGoldbachSum_sub_le hk ha_bd.1 ha_bd.2
        (hIH (k - a) (by omega) (by omega))
      obtain ⟨C_t, hC_t, hbd_t⟩ := ih_t fun i hi ↦ hmem i (Finset.mem_insert_of_mem hi)
      refine ⟨(k.choose a : ℝ) * C_a + C_t, by positivity, fun {X} hXk ↦ ?_⟩
      rw [Finset.sum_insert ha]
      have h1 := mul_le_mul_of_nonneg_left (hbd_a hXk) (Nat.cast_nonneg (k.choose a))
      have h2 := hbd_t hXk
      linarith
  exact hs (Finset.Icc 1 (k - 2)) fun i hi ↦ Finset.mem_Icc.mp hi

private lemma exists_abs_goldbachAverage_sub_asymptotic_small_le (hRH : RiemannHypothesis)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, (k : ℝ) ≤ X → X < 4 →
      |goldbachAverage k X - (X ^ k / (k.factorial : ℝ) + goldbachZeroSum k X)| ≤
        C * X ^ (k - 1) * (Real.log X) ^ 3 := by
  obtain ⟨C_z, hC_z, hz⟩ := goldbachZeroSum_eq_criticalLine_bound hRH hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M : ℝ := goldbachAverage k 4 + 4 ^ k / (k.factorial : ℝ) + C_z * 4 ^ ((k : ℝ) - 1 / 2)
  have hM_nn : 0 ≤ M := by
    have h1 : 0 ≤ goldbachAverage k 4 := goldbachAverage_nonneg k 4
    positivity
  refine ⟨M / (Real.log 2) ^ 3 + 1, by positivity, fun {X} hXk hX4 ↦ ?_⟩
  have hX2 : 2 ≤ X := (by exact_mod_cast hk : (2 : ℝ) ≤ (k : ℝ)).trans hXk
  have havg : goldbachAverage k X ≤ goldbachAverage k 4 := by
    rw [goldbachAverage_def, goldbachAverage_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
        (Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono hX4.le)⟩)
      fun n _ _ ↦ goldbachWeight_nonneg k n
  have hmain : X ^ k / (k.factorial : ℝ) ≤ 4 ^ k / (k.factorial : ℝ) := by
    have hpow : X ^ k ≤ 4 ^ k := pow_le_pow_left₀ (by linarith) hX4.le k
    exact div_le_div_of_nonneg_right hpow (by positivity)
  have hzero : |goldbachZeroSum k X| ≤ C_z * 4 ^ ((k : ℝ) - 1 / 2) := by
    have hexp : 0 ≤ (k : ℝ) - 1 / 2 := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hpow : X ^ ((k : ℝ) - 1 / 2) ≤ 4 ^ ((k : ℝ) - 1 / 2) :=
      Real.rpow_le_rpow (by linarith) hX4.le hexp
    exact (hz (by linarith)).trans (mul_le_mul_of_nonneg_left hpow hC_z.le)
  have hX0 : 0 ≤ X := by linarith
  have htri : |goldbachAverage k X - (X ^ k / (k.factorial : ℝ) + goldbachZeroSum k X)| ≤ M := by
    have h1 := abs_sub (goldbachAverage k X) (X ^ k / (k.factorial : ℝ) + goldbachZeroSum k X)
    have h2 := abs_add_le (X ^ k / (k.factorial : ℝ)) (goldbachZeroSum k X)
    rw [abs_of_nonneg (goldbachAverage_nonneg k X)] at h1
    rw [abs_of_nonneg (div_nonneg (pow_nonneg hX0 k) (Nat.cast_nonneg k.factorial))] at h2
    dsimp only [M]
    linarith
  have hpow_ge1 : 1 ≤ X ^ (k - 1) := one_le_pow₀ (by linarith)
  have hlog_ge : (Real.log 2) ^ 3 ≤ (Real.log X) ^ 3 :=
    pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log (by norm_num) hX2) 3
  have hdenom : (Real.log 2) ^ 3 ≤ X ^ (k - 1) * (Real.log X) ^ 3 := by
    nlinarith [pow_pos hlog2_pos 3]
  have hM_mul : M ≤ (M / (Real.log 2) ^ 3) * (X ^ (k - 1) * (Real.log X) ^ 3) := by
    have hlog2_cub : 0 < (Real.log 2) ^ 3 := pow_pos hlog2_pos 3
    calc M = (M / (Real.log 2) ^ 3) * (Real.log 2) ^ 3 := by field_simp [hlog2_cub.ne']
      _ ≤ (M / (Real.log 2) ^ 3) * (X ^ (k - 1) * (Real.log X) ^ 3) :=
          mul_le_mul_of_nonneg_left hdenom (by positivity)
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hprod_nn : 0 ≤ X ^ (k - 1) * (Real.log X) ^ 3 :=
    mul_nonneg (pow_nonneg hX0 (k - 1)) (pow_nonneg hlogX_nn 3)
  calc |goldbachAverage k X - (X ^ k / (k.factorial : ℝ) + goldbachZeroSum k X)|
      ≤ M := htri
    _ ≤ (M / (Real.log 2) ^ 3) * (X ^ (k - 1) * (Real.log X) ^ 3) := hM_mul
    _ ≤ (M / (Real.log 2) ^ 3 + 1) * X ^ (k - 1) * (Real.log X) ^ 3 := by linarith

/-! ### 3. Main Asymptotic Theorems (`\label{1}`, `\label{0}`) and RH Forward Corollary -/

/-- Assuming `RiemannHypothesis`, for every `k ≥ 2` there exists `C > 0` such that for all `X ≥ k`,
`|S_k(X) - (X^k / k! + H_k(X))| ≤ C X^{k - 1} (log X)^3`. -/
theorem goldbachAverage_eq_asymptotic_rh (hRH : RiemannHypothesis) {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, (k : ℝ) ≤ X →
      |goldbachAverage k X - (X ^ k / (k.factorial : ℝ) + goldbachZeroSum k X)| ≤
        C * X ^ (k - 1) * (Real.log X) ^ 3 := by
  revert hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    obtain ⟨C_0, hC_0, hI0⟩ := exists_norm_circleIntegral_le_rh hRH hk
    obtain ⟨C_mid, hC_mid, hImid⟩ := exists_bound_sum_Icc_subGoldbachSum hk ih
    obtain ⟨C_pred, hC_pred, hIpred⟩ := exists_abs_subGoldbachSum_pred_sub_le hk
    obtain ⟨C_self, hC_self, hIself⟩ := exists_abs_subGoldbachSum_self_sub_le hk
    obtain ⟨C_sm, hC_sm, hsmall⟩ := exists_abs_goldbachAverage_sub_asymptotic_small_le hRH hk
    let C_big : ℝ := C_0 + C_mid + (k : ℝ) * C_pred + C_self
    refine ⟨max C_big C_sm, lt_of_lt_of_le hC_sm (le_max_right _ _), fun {X} hXk ↦ ?_⟩
    rcases lt_or_ge X 4 with hX4 | hX4
    · exact (hsmall hXk hX4).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C_big C_sm)
          (pow_nonneg (by linarith) _))
        (pow_nonneg (Real.log_nonneg (by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith)) _))
    · set M : ℝ := X ^ k / (k.factorial : ℝ)
      set Z : ℝ := (∑' idx : Complex.ZetaZeroIdx,
        ((X : ℂ) ^ (Complex.zetaZeroVal idx + (k : ℂ) - 1) /
          (∏ r ∈ Finset.range k, (Complex.zetaZeroVal idx + (r : ℂ))))).re
      have heq := goldbachAverage_eq_circle_decomp_re hk (le_refl X)
      have hmain := main_term_binomial_cancellation hk X
      have hsum_split :
          (∑ i ∈ Finset.Icc 1 (k - 2),
            (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) *
              (subGoldbachSum k i X - (M - ((k - i : ℕ) : ℝ) * Z))) =
            (∑ i ∈ Finset.Icc 1 (k - 2),
              (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) * subGoldbachSum k i X) -
            ∑ i ∈ Finset.Icc 1 (k - 2),
              (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) * (M - ((k - i : ℕ) : ℝ) * Z) := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib]
      have hdiff :
          goldbachAverage k X - (M + goldbachZeroSum k X) =
            (∫ α in (0 : ℝ)..1, expSumCentered α X ^ k * dirichletKernel X (-α)).re +
              ∑ i ∈ Finset.Icc 1 (k - 2),
                (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) *
                  (subGoldbachSum k i X - (M - ((k - i : ℕ) : ℝ) * Z)) +
              (-1 : ℝ) ^ k * (k : ℝ) * (subGoldbachSum k (k - 1) X - (M - Z)) +
              (-1 : ℝ) ^ (k + 1) * (subGoldbachSum k k X - M) := by
        rw [hsum_split]
        dsimp only [M, Z]
        rw [heq, ← hmain]
        ring
      have hlog_ge1 : 1 ≤ Real.log X :=
        (by rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9] :
          (1 : ℝ) ≤ Real.log 4).trans (Real.log_le_log (by norm_num) hX4)
      have hlog3_ge1 : 1 ≤ (Real.log X) ^ 3 := one_le_pow₀ (n := 3) hlog_ge1
      have hX_pow_nn : 0 ≤ X ^ (k - 1) := pow_nonneg (by linarith) _
      have hb0 : |(∫ α in (0 : ℝ)..1, expSumCentered α X ^ k * dirichletKernel X (-α)).re| ≤
          C_0 * X ^ (k - 1) * (Real.log X) ^ 3 :=
        (Complex.abs_re_le_norm _).trans (hI0 hX4 le_rfl)
      have hb_mid :
          |∑ i ∈ Finset.Icc 1 (k - 2),
              (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) *
                (subGoldbachSum k i X - (M - ((k - i : ℕ) : ℝ) * Z))| ≤
            C_mid * X ^ (k - 1) * (Real.log X) ^ 3 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hcongr :
            ∑ i ∈ Finset.Icc 1 (k - 2),
                |(-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) *
                  (subGoldbachSum k i X - (M - ((k - i : ℕ) : ℝ) * Z))| =
              ∑ i ∈ Finset.Icc 1 (k - 2), (k.choose i : ℝ) *
                |subGoldbachSum k i X - (M - ((k - i : ℕ) : ℝ) * Z)| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _)]
        rw [hcongr]
        exact hImid hXk
      have hb_pred : |(-1 : ℝ) ^ k * (k : ℝ) * (subGoldbachSum k (k - 1) X - (M - Z))| ≤
          (k : ℝ) * C_pred * X ^ (k - 1) * (Real.log X) ^ 3 := by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg k)]
        have h1 : (k : ℝ) * |subGoldbachSum k (k - 1) X - (M - Z)| ≤
            (k : ℝ) * (C_pred * X ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left (hIpred hXk) (Nat.cast_nonneg k)
        calc (k : ℝ) * |subGoldbachSum k (k - 1) X - (M - Z)|
            ≤ (k : ℝ) * C_pred * X ^ (k - 1) := by linarith
          _ ≤ (k : ℝ) * C_pred * X ^ (k - 1) * (Real.log X) ^ 3 := by
              nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hC_pred.le) hX_pow_nn]
      have hb_self : |(-1 : ℝ) ^ (k + 1) * (subGoldbachSum k k X - M)| ≤
          C_self * X ^ (k - 1) * (Real.log X) ^ 3 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have h1 : |subGoldbachSum k k X - M| ≤ C_self * X ^ (k - 1) := hIself (by linarith)
        nlinarith [mul_nonneg hC_self.le hX_pow_nn]
      have htri : |goldbachAverage k X - (M + goldbachZeroSum k X)| ≤
          C_big * X ^ (k - 1) * (Real.log X) ^ 3 := by
        rw [hdiff]
        have h1 := abs_add_le
          ((∫ α in (0 : ℝ)..1, expSumCentered α X ^ k * dirichletKernel X (-α)).re +
            ∑ i ∈ Finset.Icc 1 (k - 2), (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) *
              (subGoldbachSum k i X - (M - ((k - i : ℕ) : ℝ) * Z)) +
            (-1 : ℝ) ^ k * (k : ℝ) * (subGoldbachSum k (k - 1) X - (M - Z)))
          ((-1 : ℝ) ^ (k + 1) * (subGoldbachSum k k X - M))
        have h2 := abs_add_le
          ((∫ α in (0 : ℝ)..1, expSumCentered α X ^ k * dirichletKernel X (-α)).re +
            ∑ i ∈ Finset.Icc 1 (k - 2), (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) *
              (subGoldbachSum k i X - (M - ((k - i : ℕ) : ℝ) * Z)))
          ((-1 : ℝ) ^ k * (k : ℝ) * (subGoldbachSum k (k - 1) X - (M - Z)))
        have h3 := abs_add_le
          ((∫ α in (0 : ℝ)..1, expSumCentered α X ^ k * dirichletKernel X (-α)).re)
          (∑ i ∈ Finset.Icc 1 (k - 2), (-1 : ℝ) ^ (i + 1) * (k.choose i : ℝ) *
            (subGoldbachSum k i X - (M - ((k - i : ℕ) : ℝ) * Z)))
        dsimp only [C_big]
        linarith
      exact htri.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C_big C_sm) hX_pow_nn) (by positivity))

/-- Assuming `RiemannHypothesis`, there exists `C > 0` such that for all `X ≥ 2`,
`|S_2(X) - (X^2 / 2 - 2 Re ∑_ρ X^{ρ + 1} / (ρ (ρ + 1)))| ≤ C X (log X)^3`. -/
theorem goldbachAverage_two_eq_asymptotic_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 2 ≤ X →
      |goldbachAverage 2 X - (X ^ 2 / 2 - 2 * (∑' i : Complex.ZetaZeroIdx,
        (X : ℂ) ^ (Complex.zetaZeroVal i + 1) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re)| ≤
        C * X * (Real.log X) ^ 3 := by
  obtain ⟨C, hC, hbd⟩ := goldbachAverage_eq_asymptotic_rh hRH (k := 2) (by decide)
  refine ⟨C, hC, fun {X} hX ↦ ?_⟩
  have h1 := hbd (X := X) (by exact_mod_cast hX)
  rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num, goldbachZeroSum_two_eq, pow_one] at h1
  simpa only [sub_eq_add_neg, neg_mul] using h1

/-- Conditional RH upper bound: assuming `RiemannHypothesis`, for every `k ≥ 2` and `ε > 0`,
there exists `C > 0` such that for all `X ≥ k`, `|S_k(X) - X^k / k!| ≤ C X^{k - 1/2 + ε}`. -/
theorem goldbachAverage_sub_main_le_of_rh (hRH : RiemannHypothesis) {k : ℕ} (hk : 2 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, (k : ℝ) ≤ X →
      |goldbachAverage k X - X ^ k / (k.factorial : ℝ)| ≤ C * X ^ ((k : ℝ) - 1 / 2 + ε) := by
  obtain ⟨C₁, hC₁, h1⟩ := goldbachAverage_eq_asymptotic_rh hRH hk
  obtain ⟨C₂, hC₂, h2⟩ := goldbachZeroSum_eq_criticalLine_bound hRH hk
  refine ⟨C₁ * (3 / ε) ^ 3 + C₂, by positivity, fun {X} hXk ↦ ?_⟩
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hX1 : 1 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have htri : |goldbachAverage k X - X ^ k / (k.factorial : ℝ)| ≤
      |goldbachAverage k X - (X ^ k / (k.factorial : ℝ) + goldbachZeroSum k X)| +
        |goldbachZeroSum k X| := by
    have h := abs_add_le
      (goldbachAverage k X - (X ^ k / (k.factorial : ℝ) + goldbachZeroSum k X))
      (goldbachZeroSum k X)
    rwa [show goldbachAverage k X - (X ^ k / (k.factorial : ℝ) + goldbachZeroSum k X) +
      goldbachZeroSum k X = goldbachAverage k X - X ^ k / (k.factorial : ℝ) by ring] at h
  have hlog_rpow : (Real.log X) ^ 3 ≤ (3 / ε) ^ 3 * X ^ ε := by
    have hlog := log_le_rpow_div hX_pos (by positivity : 0 < ε / 3)
    have hlog' : Real.log X ≤ (3 / ε) * X ^ (ε / 3) := by
      convert hlog using 1
      field_simp [hε.ne']
    have hpow3 : (Real.log X) ^ 3 ≤ ((3 / ε) * X ^ (ε / 3)) ^ 3 :=
      pow_le_pow_left₀ (Real.log_nonneg hX1) hlog' 3
    have hrp : (X ^ (ε / 3)) ^ 3 = X ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      push_cast
      ring_nf
    calc (Real.log X) ^ 3 ≤ ((3 / ε) * X ^ (ε / 3)) ^ 3 := hpow3
      _ = (3 / ε) ^ 3 * (X ^ (ε / 3)) ^ 3 := by ring
      _ = (3 / ε) ^ 3 * X ^ ε := by rw [hrp]
  have hpow_pred : X ^ (k - 1) ≤ X ^ ((k : ℝ) - 1 / 2) := by
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [← Real.rpow_natCast X (k - 1), hsub]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hterm1 : X ^ (k - 1) * (Real.log X) ^ 3 ≤ (3 / ε) ^ 3 * X ^ ((k : ℝ) - 1 / 2 + ε) :=
    calc X ^ (k - 1) * (Real.log X) ^ 3
        ≤ X ^ ((k : ℝ) - 1 / 2) * ((3 / ε) ^ 3 * X ^ ε) :=
          mul_le_mul hpow_pred hlog_rpow (pow_nonneg (Real.log_nonneg hX1) 3)
            (Real.rpow_nonneg hX_pos.le _)
      _ = (3 / ε) ^ 3 * (X ^ ((k : ℝ) - 1 / 2) * X ^ ε) := by ring
      _ = (3 / ε) ^ 3 * X ^ ((k : ℝ) - 1 / 2 + ε) := by rw [← Real.rpow_add hX_pos]
  have hterm2 : X ^ ((k : ℝ) - 1 / 2) ≤ X ^ ((k : ℝ) - 1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hb1 := h1 hXk
  have hb2 := h2 hX1
  have hcomb1 : C₁ * X ^ (k - 1) * (Real.log X) ^ 3 ≤
      C₁ * (3 / ε) ^ 3 * X ^ ((k : ℝ) - 1 / 2 + ε) := by
    rw [mul_assoc C₁]
    exact (mul_le_mul_of_nonneg_left hterm1 hC₁.le).trans_eq (by ring)
  have hcomb2 : C₂ * X ^ ((k : ℝ) - 1 / 2) ≤ C₂ * X ^ ((k : ℝ) - 1 / 2 + ε) :=
    mul_le_mul_of_nonneg_left hterm2 hC₂.le
  linarith

end Papers.arxiv_2409_13368
