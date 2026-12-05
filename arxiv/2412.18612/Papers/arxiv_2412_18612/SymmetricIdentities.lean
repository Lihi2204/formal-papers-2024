/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Awatif Muflih Alqahtani, Saleem Yousuf,
   Shahid Ahmad Wani, Roberto S. Costas-Santos, "Investigating Multidimensional Degenerate
   Hybrid Special Polynomials and Their Connection to Appell Sequences: Properties and
   Applications", arXiv:2412.18612 (v1), https://arxiv.org/abs/2412.18612. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18612/README.md.
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2412_18612.Defs

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Symmetric Identities for Degenerate Multidimensional Hermite-Appell Polynomials

This module formalizes the degenerate falling factorial polynomials `\mathbb{P}_n(x; \lambda)`,
degenerate power-sum polynomials `\sigma_n(x; \lambda)`, and degenerate Bernoulli numbers
`\mathcal{B}_m(\lambda)` (both exponential-rescaled and Carlitz forms), together with the
symmetric identities of Section 3 (`\label{3.1.1.1}`, `\label{3.1.1.5}`, `\label{3.1.1.6}`,
`\label{3.1.1.9}`).

## Main declarations

* `Papers.«arxiv-2412.18612».degFallingFactorial`: the degenerate falling factorial
  `\mathbb{P}_n(x; \lambda) = \prod_{j=0}^{n-1} (x - j\lambda)`.
* `Papers.«arxiv-2412.18612».degPowerSumPoly`: the degenerate power-sum polynomial
  `\sigma_n(x; \lambda) = \sum_{m=0}^x \mathbb{P}_n(m; \lambda)`.
* `Papers.«arxiv-2412.18612».degBernoulliNumber` and
  `Papers.«arxiv-2412.18612».carlitzDegBernoulli`: exponential-rescaled and Carlitz degenerate
  Bernoulli numbers.
* `Papers.«arxiv-2412.18612».degHermitePoly_symm` and `Papers.«arxiv-2412.18612».dmhapEval_symm`:
  symmetric identities for pure degenerate Hermite polynomials (`A = 1`) and general DMHAP
  (Theorems 3.1 and 3.3, `\label{3.1.1.1}` and `\label{3.1.1.6}`).
* `Papers.«arxiv-2412.18612».degHermitePoly_bernoulli_symm`,
  `Papers.«arxiv-2412.18612».dmhapEval_bernoulli_symm`, and
  `Papers.«arxiv-2412.18612».degHermitePoly_carlitz_symm`: repaired Bernoulli-coupled symmetric
  identities for Theorems 3.2 and 3.4 (`\label{3.1.1.5}` and `\label{3.1.1.9}`).
* `Papers.«arxiv-2412.18612».counterexample_thm3_1_unrepaired`,
  `Papers.«arxiv-2412.18612».counterexample_thm3_2_unrepaired`, and
  `Papers.«arxiv-2412.18612».counterexample_thm3_4_unrepaired`: counterexamples showing why the
  un-repaired formulas in eqs. `(3.1.1.1)`, `(3.1.1.5)`, `(3.1.1.6)`, and `(3.1.1.9)` fail for
  general Appell series `A` or with outer index `\mathcal{B}_n(\kappa)`.

## Source correspondence

* `articlee.tex` (`arXiv:2412.18612v1`), Section 3, Theorems 3.1–3.4
  (`\label{3.1.1.1}`, `\label{3.1.1.5}`, `\label{3.1.1.6}`, `\label{3.1.1.9}`, lines 359–479).
-/

public section

namespace Papers.arxiv_2412_18612

open Finset MvPolynomial PowerSeries

/-! ### Degenerate Falling Factorials, Power Sums, and Degenerate Bernoulli Numbers -/

section DegenerateAux

variable {R : Type*} [CommRing R]

/-- The `n`-th degenerate falling factorial polynomial
`\mathbb{P}_n(x; \lambda) = (x \mid \lambda)_n = \prod_{j=0}^{n-1} (x - j\lambda)`. -/
def degFallingFactorial (x lam : R) (n : ℕ) : R :=
  ∏ j ∈ range n, (x - (j : R) * lam)

theorem degFallingFactorial_def (x lam : R) (n : ℕ) :
    degFallingFactorial x lam n = ∏ j ∈ range n, (x - (j : R) * lam) := by
  rfl

@[simp]
theorem degFallingFactorial_zero_deg (x lam : R) :
    degFallingFactorial x lam 0 = 1 := by
  simp [degFallingFactorial_def]

theorem degFallingFactorial_succ (x lam : R) (n : ℕ) :
    degFallingFactorial x lam (n + 1) =
      degFallingFactorial x lam n * (x - (n : R) * lam) := by
  simp [degFallingFactorial_def, prod_range_succ]

@[simp]
theorem degFallingFactorial_one_deg (x lam : R) :
    degFallingFactorial x lam 1 = x := by
  simp [degFallingFactorial_def]

theorem degFallingFactorial_zero_param (x : R) (n : ℕ) :
    degFallingFactorial x 0 n = x ^ n := by
  simp [degFallingFactorial_def]

theorem degFallingFactorial_zero_left (lam : R) (n : ℕ) :
    degFallingFactorial 0 lam (n + 1) = 0 := by
  rw [degFallingFactorial_def, prod_range_succ']
  simp

theorem degFallingFactorial_natCast_mul_param (m n : ℕ) (lam : R) :
    degFallingFactorial ((m : R) * lam) lam n = (m.descFactorial n : R) * lam ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degFallingFactorial_succ, ih, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    by_cases hle : n ≤ m
    · rw [Nat.cast_sub hle]
      ring
    · have hlt : m < n := Nat.lt_of_not_ge hle
      have hdesc : m.descFactorial n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      simp [hdesc]

/-- Vandermonde convolution for degenerate falling factorials:
`\mathbb{P}_n(x + y; \lambda) = \sum_{k=0}^n \binom{n}{k} \mathbb{P}_k(x; \lambda)
\mathbb{P}_{n-k}(y; \lambda)`. -/
theorem degFallingFactorial_add (x y lam : R) (n : ℕ) :
    degFallingFactorial (x + y) lam n =
      ∑ k ∈ range (n + 1),
        (n.choose k : R) * degFallingFactorial x lam k * degFallingFactorial y lam (n - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degFallingFactorial_succ, ih, sum_mul]
    have hsplit : ∀ k ∈ range (n + 1),
        (n.choose k : R) * degFallingFactorial x lam k * degFallingFactorial y lam (n - k) *
          (x + y - (n : R) * lam) =
        (n.choose k : R) * degFallingFactorial x lam (k + 1) * degFallingFactorial y lam (n - k) +
          (n.choose k : R) * degFallingFactorial x lam k *
            degFallingFactorial y lam (n - k + 1) := by
      intro k hk
      have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hkn : ((k + (n - k) : ℕ) : R) = (n : R) := by rw [Nat.add_sub_of_le hle]
      rw [Nat.cast_add] at hkn
      rw [degFallingFactorial_succ x lam k, degFallingFactorial_succ y lam (n - k)]
      have hlin : (n : R) * lam = (k : R) * lam + ((n - k : ℕ) : R) * lam := by
        rw [← add_mul, hkn]
      calc
        (n.choose k : R) * degFallingFactorial x lam k * degFallingFactorial y lam (n - k) *
            (x + y - (n : R) * lam)
            = (n.choose k : R) * degFallingFactorial x lam k * degFallingFactorial y lam (n - k) *
                ((x - (k : R) * lam) + (y - ((n - k : ℕ) : R) * lam)) := by
              rw [hlin]; ring
        _ = (n.choose k : R) * (degFallingFactorial x lam k * (x - (k : R) * lam)) *
              degFallingFactorial y lam (n - k) +
            (n.choose k : R) * degFallingFactorial x lam k *
              (degFallingFactorial y lam (n - k) * (y - ((n - k : ℕ) : R) * lam)) := by ring
    rw [sum_congr rfl hsplit, sum_add_distrib]
    have hs1 : ∑ k ∈ range (n + 1),
        (n.choose k : R) * degFallingFactorial x lam (k + 1) *
          degFallingFactorial y lam (n - k) =
        ∑ k ∈ range (n + 2),
          ((if 0 < k then n.choose (k - 1) else 0 : ℕ) : R) *
            degFallingFactorial x lam k * degFallingFactorial y lam (n + 1 - k) := by
      rw [sum_range_succ' _ (n + 1)]
      simp only [lt_self_iff_false, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
      refine sum_congr rfl fun k _ ↦ ?_
      simp [Nat.succ_sub_succ_eq_sub]
    have hs2 : ∑ k ∈ range (n + 1),
        (n.choose k : R) * degFallingFactorial x lam k *
          degFallingFactorial y lam (n - k + 1) =
        ∑ k ∈ range (n + 2),
          ((if k ≤ n then n.choose k else 0 : ℕ) : R) *
            degFallingFactorial x lam k * degFallingFactorial y lam (n + 1 - k) := by
      rw [sum_range_succ _ (n + 1)]
      simp only [Nat.not_succ_le_self, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
      refine sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      simp [hle, Nat.sub_add_comm hle]
    rw [hs1, hs2, ← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rcases k with _ | k
    · simp
    · by_cases hkn : k + 1 ≤ n
      · simp [hkn, Nat.choose_succ_succ]
        ring
      · have hlt : n < k + 1 := Nat.lt_of_not_ge hkn
        simp [hkn, Nat.choose_eq_zero_of_lt hlt, Nat.choose_succ_succ]

/-- The degenerate power-sum polynomial
`\sigma_n(x; \lambda) = \sum_{m=0}^x \mathbb{P}_n(m; \lambda)`. -/
def degPowerSumPoly (x : ℕ) (lam : R) (n : ℕ) : R :=
  ∑ m ∈ range (x + 1), degFallingFactorial (m : R) lam n

theorem degPowerSumPoly_def (x : ℕ) (lam : R) (n : ℕ) :
    degPowerSumPoly x lam n = ∑ m ∈ range (x + 1), degFallingFactorial (m : R) lam n := by
  rfl

@[simp]
theorem degPowerSumPoly_zero_deg (x : ℕ) (lam : R) :
    degPowerSumPoly x lam 0 = (x + 1 : ℕ) := by
  simp [degPowerSumPoly_def]

variable [Algebra ℚ R]

/-- Exponential generating series `(1 + \lambda X)^m = \sum_{n=0}^\infty \mathbb{P}_n(m\lambda;
\lambda) \frac{X^n}{n!}` for `m \in \mathbb{N}`. -/
theorem mk_degFallingFactorial_natCast_mul_eq_pow (m : ℕ) (lam : R) :
    PowerSeries.mk (fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * degFallingFactorial ((m : R) * lam) lam n) =
      (1 + PowerSeries.C lam * PowerSeries.X) ^ m := by
  ext n
  rw [coeff_mk, degFallingFactorial_natCast_mul_param, add_comm,
    (Commute.all (PowerSeries.C lam * PowerSeries.X) (1 : R⟦X⟧)).add_pow]
  simp only [one_pow, mul_one, mul_pow, ← map_pow PowerSeries.C, ← map_natCast PowerSeries.C,
    map_sum]
  have hterm : ∀ k ∈ range (m + 1),
      PowerSeries.coeff n
          (PowerSeries.C (lam ^ k) * PowerSeries.X ^ k * PowerSeries.C (m.choose k : R)) =
        if k = n then (m.choose n : R) * lam ^ n else 0 := by
    intro k _
    have hmul : PowerSeries.C (lam ^ k) * PowerSeries.X ^ k * PowerSeries.C (m.choose k : R) =
        PowerSeries.C (lam ^ k * (m.choose k : R)) * PowerSeries.X ^ k := by
      rw [map_mul]
      ring
    rw [hmul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs with h1 h2 h2
    · subst h2; ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · ring
  rw [sum_congr rfl hterm, sum_ite_eq' (range (m + 1)) n]
  by_cases hnm : n ≤ m
  · have hmem : n ∈ range (m + 1) := mem_range.mpr (Nat.lt_succ_of_le hnm)
    simp only [hmem, ↓reduceIte]
    have hdesc : m.descFactorial n = n.factorial * m.choose n := by
      rw [Nat.choose_eq_descFactorial_div_factorial,
        Nat.mul_div_cancel' (Nat.factorial_dvd_descFactorial m n)]
    have hfact : algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.factorial : R) = 1 := by
      have hq : ((n.factorial : ℚ)⁻¹) * (n.factorial : ℚ) = 1 :=
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      calc
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.factorial : R)
            = algebraMap ℚ R (((n.factorial : ℚ)⁻¹) * (n.factorial : ℚ)) := by simp
        _ = 1 := by rw [hq, map_one]
    calc
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * ((m.descFactorial n : R) * lam ^ n)
          = (algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.factorial : R)) *
              ((m.choose n : R) * lam ^ n) := by
            rw [hdesc, Nat.cast_mul]; ring
      _ = (m.choose n : R) * lam ^ n := by rw [hfact, one_mul]
  · have hmem : n ∉ range (m + 1) := by
      rw [mem_range]
      omega
    have hlt : m < n := Nat.lt_of_not_ge hnm
    simp [hmem, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]

/-- Carlitz's degenerate exponential power series
`E_\lambda(X) = \sum_{n=0}^\infty \mathbb{P}_n(1; \lambda) \frac{X^n}{n!}`. -/
noncomputable def carlitzDegExpSeries (lam : R) : R⟦X⟧ :=
  PowerSeries.mk (fun n ↦
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * degFallingFactorial 1 lam n)

theorem carlitzDegExpSeries_def (lam : R) :
    carlitzDegExpSeries lam =
      PowerSeries.mk (fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * degFallingFactorial 1 lam n) := by
  rfl

@[simp]
theorem constantCoeff_carlitzDegExpSeries (lam : R) :
    PowerSeries.constantCoeff (carlitzDegExpSeries lam) = 1 := by
  simp [carlitzDegExpSeries_def]

theorem carlitzDegExpSeries_zero :
    carlitzDegExpSeries (0 : R) = PowerSeries.exp R := by
  ext n
  simp [carlitzDegExpSeries_def, degFallingFactorial_zero_param, coeff_exp]

theorem carlitzDegExpSeries_pow (m : ℕ) (lam : R) :
    carlitzDegExpSeries lam ^ m =
      PowerSeries.mk (fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * degFallingFactorial (m : R) lam n) := by
  induction m with
  | zero =>
    ext n
    rcases n with _ | n
    · simp
    · simp [degFallingFactorial_zero_left]
  | succ m ih =>
    rw [pow_succ, ih]
    ext n
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk,
      Nat.cast_add, Nat.cast_one, degFallingFactorial_add (m : R) 1 lam n, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [coeff_mk, carlitzDegExpSeries_def]
    have hcomb : algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.choose k : R) =
        algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
          algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹) := by
      have hq : ((n.factorial : ℚ)⁻¹) * (n.choose k : ℚ) =
          ((k.factorial : ℚ)⁻¹) * (((n - k).factorial : ℚ)⁻¹) := by
        rw [Nat.choose_eq_factorial_div_factorial hle,
          Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hle)
            (Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero k)
              (Nat.factorial_ne_zero (n - k))))]
        push_cast
        have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp
      calc
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.choose k : R)
            = algebraMap ℚ R (((n.factorial : ℚ)⁻¹) * (n.choose k : ℚ)) := by simp
        _ = algebraMap ℚ R (((k.factorial : ℚ)⁻¹) * (((n - k).factorial : ℚ)⁻¹)) := by rw [hq]
        _ = algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
              algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹) := by simp
    calc
      (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * degFallingFactorial (m : R) lam k) *
          (algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹) * degFallingFactorial 1 lam (n - k))
          = (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
              algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹)) *
            degFallingFactorial (m : R) lam k * degFallingFactorial 1 lam (n - k) := by ring
      _ = algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
            ((n.choose k : R) * degFallingFactorial (m : R) lam k *
              degFallingFactorial 1 lam (n - k)) := by rw [← hcomb]; ring

/-- Exponential generating series of the degenerate power-sum polynomials:
`\sum_{n=0}^\infty \sigma_n(x; \lambda) \frac{X^n}{n!} = \frac{E_\lambda(X)^{x+1} - 1}
{E_\lambda(X) - 1}`. -/
theorem mk_degPowerSumPoly_mul_sub_one (x : ℕ) (lam : R) :
    PowerSeries.mk (fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * degPowerSumPoly x lam n) *
      (carlitzDegExpSeries lam - 1) =
      carlitzDegExpSeries lam ^ (x + 1) - 1 := by
  have hsum : PowerSeries.mk (fun n ↦
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * degPowerSumPoly x lam n) =
      ∑ m ∈ range (x + 1), carlitzDegExpSeries lam ^ m := by
    ext n
    simp only [coeff_mk, degPowerSumPoly_def, mul_sum, map_sum, carlitzDegExpSeries_pow]
  rw [hsum, geom_sum_mul]

/-- The `\lambda`-rescaled Bernoulli exponential generating series
`\sum_{m=0}^\infty B_m \lambda^m \frac{X^m}{m!}`. -/
noncomputable def degBernoulliGenSeries (lam : R) : R⟦X⟧ :=
  PowerSeries.rescale lam (bernoulliPowerSeries R)

theorem degBernoulliGenSeries_def (lam : R) :
    degBernoulliGenSeries lam = PowerSeries.rescale lam (bernoulliPowerSeries R) := by
  rfl

/-- The `\lambda`-rescaled degenerate Bernoulli numbers `\mathcal{B}_m(\lambda) = B_m \lambda^m`. -/
noncomputable def degBernoulliNumber (lam : R) (m : ℕ) : R :=
  appellCoeff (degBernoulliGenSeries lam) m

theorem degBernoulliNumber_def (lam : R) (m : ℕ) :
    degBernoulliNumber lam m = appellCoeff (degBernoulliGenSeries lam) m := by
  rfl

theorem degBernoulliNumber_eq_bernoulli_mul_pow (lam : R) (m : ℕ) :
    degBernoulliNumber lam m = algebraMap ℚ R (bernoulli m) * lam ^ m := by
  rw [degBernoulliNumber_def, appellCoeff_def, degBernoulliGenSeries_def,
    PowerSeries.coeff_rescale]
  simp only [bernoulliPowerSeries, coeff_mk, div_eq_mul_inv, map_mul]
  have hfact : (m.factorial : R) * algebraMap ℚ R ((m.factorial : ℚ)⁻¹) = 1 := by
    have hq : (m.factorial : ℚ) * ((m.factorial : ℚ)⁻¹) = 1 :=
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    calc
      (m.factorial : R) * algebraMap ℚ R ((m.factorial : ℚ)⁻¹)
          = algebraMap ℚ R ((m.factorial : ℚ) * ((m.factorial : ℚ)⁻¹)) := by simp
      _ = 1 := by rw [hq, map_one]
  calc
    (m.factorial : R) *
        (lam ^ m * (algebraMap ℚ R (bernoulli m) * algebraMap ℚ R ((m.factorial : ℚ)⁻¹)))
        = ((m.factorial : R) * algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) *
            (algebraMap ℚ R (bernoulli m) * lam ^ m) := by ring
    _ = algebraMap ℚ R (bernoulli m) * lam ^ m := by rw [hfact, one_mul]

@[simp]
theorem degBernoulliNumber_one (m : ℕ) :
    degBernoulliNumber (1 : R) m = algebraMap ℚ R (bernoulli m) := by
  simp [degBernoulliNumber_eq_bernoulli_mul_pow]

theorem degBernoulliGenSeries_mul_exp_sub_one (lam : R) :
    degBernoulliGenSeries lam * (PowerSeries.rescale lam (PowerSeries.exp R) - 1) =
      PowerSeries.C lam * PowerSeries.X := by
  rw [degBernoulliGenSeries_def, ← map_one (PowerSeries.rescale lam),
    ← map_sub (PowerSeries.rescale lam), ← map_mul (PowerSeries.rescale lam),
    bernoulliPowerSeries_mul_exp_sub_one R, PowerSeries.rescale_X]

theorem degBernoulliGenSeries_one_mul_exp_sub_one :
    degBernoulliGenSeries (1 : R) * (PowerSeries.exp R - 1) = PowerSeries.X := by
  simpa using degBernoulliGenSeries_mul_exp_sub_one (1 : R)

private noncomputable def carlitzDegExpShifted (lam : R) : R⟦X⟧ :=
  PowerSeries.mk (fun n ↦
    algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * degFallingFactorial 1 lam (n + 1))

private theorem carlitzDegExpSeries_sub_one_eq_X_mul (lam : R) :
    carlitzDegExpSeries lam - 1 = PowerSeries.X * carlitzDegExpShifted lam := by
  ext n
  rcases n with _ | n
  · simp [carlitzDegExpSeries_def]
  · simp [carlitzDegExpSeries_def, carlitzDegExpShifted, PowerSeries.coeff_succ_X_mul]

/-- The unit `(E_\lambda(X) - 1) / X` in `R⟦X⟧ˣ` with constant term `1`. -/
noncomputable def carlitzDegBernoulliUnit (lam : R) : R⟦X⟧ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [carlitzDegExpShifted] :
    IsUnit (PowerSeries.constantCoeff (carlitzDegExpShifted lam)))).unit

/-- Carlitz's degenerate Bernoulli exponential generating series
`\beta_\lambda(X) = \frac{X}{E_\lambda(X) - 1}`. -/
noncomputable def carlitzDegBernoulliSeries (lam : R) : R⟦X⟧ :=
  ↑(carlitzDegBernoulliUnit lam)⁻¹

theorem carlitzDegBernoulliSeries_def (lam : R) :
    carlitzDegBernoulliSeries lam = ↑(carlitzDegBernoulliUnit lam)⁻¹ := by
  rfl

/-- Carlitz's `m`-th degenerate Bernoulli number `\beta_m(\lambda) = m! [X^m] \beta_\lambda(X)`. -/
noncomputable def carlitzDegBernoulli (lam : R) (m : ℕ) : R :=
  appellCoeff (carlitzDegBernoulliSeries lam) m

theorem carlitzDegBernoulli_def (lam : R) (m : ℕ) :
    carlitzDegBernoulli lam m = appellCoeff (carlitzDegBernoulliSeries lam) m := by
  rfl

theorem carlitzDegBernoulliSeries_mul_sub_one (lam : R) :
    carlitzDegBernoulliSeries lam * (carlitzDegExpSeries lam - 1) = PowerSeries.X := by
  have hunit : (carlitzDegBernoulliUnit lam : R⟦X⟧) = carlitzDegExpShifted lam := rfl
  rw [carlitzDegExpSeries_sub_one_eq_X_mul, ← mul_assoc, mul_comm (carlitzDegBernoulliSeries lam),
    mul_assoc, carlitzDegBernoulliSeries_def, ← hunit, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, mul_one]

end DegenerateAux

/-! ### Generating Series Symmetry Helpers -/

section SymmetryHelpers

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private theorem isRegular_of_constantCoeff_eq_zero_of_isRegular_coeff_one {f : R⟦X⟧}
    (hc0 : PowerSeries.constantCoeff f = 0)
    (hc1 : IsRegular (PowerSeries.coeff 1 f)) : IsRegular f := by
  have hleft : ∀ g : R⟦X⟧, f * g = 0 → g = 0 := by
    intro g hfg
    ext n
    simp only [map_zero]
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hcoeff : PowerSeries.coeff (n + 1) (f * g) = 0 := by rw [hfg, map_zero]
      rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
      rw [sum_range_succ'] at hcoeff
      have hc0' : PowerSeries.coeff 0 f = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        exact hc0
      simp only [hc0', zero_mul, add_zero] at hcoeff
      rw [sum_range_succ'] at hcoeff
      have hrest : ∑ x ∈ range n,
          PowerSeries.coeff (x + 1 + 1) f * PowerSeries.coeff (n + 1 - (x + 1 + 1)) g = 0 := by
        refine sum_eq_zero fun x hx ↦ ?_
        have hxlt : x < n := mem_range.mp hx
        have hlt : n + 1 - (x + 1 + 1) < n := by omega
        rw [ih _ hlt, mul_zero]
      rw [hrest, zero_add, Nat.add_sub_cancel, zero_add] at hcoeff
      exact hc1.left (by dsimp only; rw [mul_zero]; exact hcoeff)
  refine ⟨fun a b h ↦ sub_eq_zero.mp
      (hleft (a - b) (by dsimp only at h; rw [mul_sub, h, sub_self])),
    fun a b h ↦ sub_eq_zero.mp
      (hleft (a - b) (by dsimp only at h; rw [mul_comm, sub_mul, h, sub_self]))⟩

private theorem coeff_eval_degHermiteFactor (r : ℕ) (lam : R) (l : Fin r → R)
    (j : Fin r) (n : ℕ) :
    PowerSeries.coeff n
      (PowerSeries.map (MvPolynomial.eval l) (degHermiteFactor r lam j)) =
      if ((j : ℕ) + 1) ∣ n then
        algebraMap ℚ R (((n / ((j : ℕ) + 1)).factorial : ℚ)⁻¹) *
          (lam * l j) ^ (n / ((j : ℕ) + 1))
      else 0 := by
  let d : ℕ := (j : ℕ) + 1
  have hd : 0 < d := Nat.succ_pos _
  let c : MvPolynomial (Fin r) R := MvPolynomial.C lam * MvPolynomial.X j
  have hsub : PowerSeries.HasSubst
      (PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ d) :=
    PowerSeries.HasSubst.mul_right (PowerSeries.HasSubst.X_pow hd.ne')
  rw [PowerSeries.coeff_map, degHermiteFactor_def, PowerSeries.coeff_subst' hsub]
  have hfin : (∑ᶠ m : ℕ,
      PowerSeries.coeff m (PowerSeries.exp (MvPolynomial (Fin r) R)) •
        PowerSeries.coeff n
          ((PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ d) ^ m)) =
      ∑ m ∈ range (n + 1),
        PowerSeries.coeff m (PowerSeries.exp (MvPolynomial (Fin r) R)) •
          PowerSeries.coeff n
            ((PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ d) ^ m) := by
    refine finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, mem_range, Nat.lt_succ_iff]
    by_contra hlt
    push Not at hlt
    have hord : PowerSeries.coeff n
        ((PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ d) ^ m) = 0 := by
      rw [mul_pow, ← pow_mul, ← map_pow PowerSeries.C c m, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
      have hne : n ≠ d * m := by
        have : d * m ≥ 1 * (n + 1) := Nat.mul_le_mul hd hlt
        omega
      rw [ite_eq_right (fun h ↦ absurd h hne), mul_zero]
    rw [hord] at hm
    exact hm (smul_zero _)
  rw [hfin, map_sum]
  by_cases hdvd : d ∣ n
  · rcases hdvd with ⟨q, rfl⟩
    have hdvd' : d ∣ d * q := dvd_mul_right d q
    dsimp only [d, c]
    split_ifs with hdvd''
    · rw [Nat.mul_div_cancel_left q hd]
      have huniq : ∀ m ∈ range (d * q + 1),
          MvPolynomial.eval l
            (PowerSeries.coeff m (PowerSeries.exp (MvPolynomial (Fin r) R)) •
              PowerSeries.coeff (d * q)
                ((PowerSeries.C (MvPolynomial.C lam * MvPolynomial.X j) *
                  (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ d) ^ m)) =
          if m = q then
            algebraMap ℚ R ((q.factorial : ℚ)⁻¹) * (lam * l j) ^ q
          else 0 := by
        intro m _
        rw [mul_pow, ← pow_mul, ← map_pow PowerSeries.C, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_X_pow, coeff_exp, smul_eq_mul, one_div]
        have heq : d * q = d * m ↔ m = q := by
          rw [mul_right_inj' hd.ne', eq_comm]
        split_ifs with h1 h2 h2
        · subst h2
          rw [mul_one, map_mul, map_pow, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
            IsScalarTower.algebraMap_eq ℚ R (MvPolynomial (Fin r) R), RingHom.comp_apply,
            MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
        · exact absurd (heq.mp h1) h2
        · exact absurd (heq.mpr h2) h1
        · rw [mul_zero, mul_zero, map_zero]
      rw [sum_congr rfl huniq, sum_ite_eq' (range (d * q + 1)) q]
      have hqmem : q ∈ range (d * q + 1) := by
        rw [mem_range]
        have : q ≤ d * q := Nat.le_mul_of_pos_left q hd
        omega
      split_ifs
      rfl
    · exact absurd hdvd' hdvd''
  · rw [ite_eq_right (fun h ↦ absurd h hdvd)]
    refine sum_eq_zero fun m _ ↦ ?_
    have hne : n ≠ d * m := fun h ↦ hdvd ⟨m, h⟩
    rw [mul_pow, ← pow_mul, ← map_pow PowerSeries.C, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ absurd h hne), mul_zero, smul_zero, map_zero]

private theorem rescale_map_eval_degHermiteGenSeries_symm (r : ℕ) (lam : R)
    (l : Fin r → R) (I S : R) :
    PowerSeries.rescale S
        (PowerSeries.map (MvPolynomial.eval (fun j : Fin r ↦ I ^ ((j : ℕ) + 1) * l j))
          (degHermiteGenSeries r lam)) =
      PowerSeries.rescale I
        (PowerSeries.map (MvPolynomial.eval (fun j : Fin r ↦ S ^ ((j : ℕ) + 1) * l j))
          (degHermiteGenSeries r lam)) := by
  rw [degHermiteGenSeries_def, map_prod, map_prod, map_prod, map_prod]
  refine prod_congr rfl fun j _ ↦ ?_
  ext n
  simp only [PowerSeries.coeff_rescale, coeff_eval_degHermiteFactor]
  split_ifs with hdvd
  · have hnd : ((j : ℕ) + 1) * (n / ((j : ℕ) + 1)) = n := Nat.mul_div_cancel' hdvd
    have hS : S ^ n = (S ^ ((j : ℕ) + 1)) ^ (n / ((j : ℕ) + 1)) := by
      rw [← pow_mul, hnd]
    have hI : I ^ n = (I ^ ((j : ℕ) + 1)) ^ (n / ((j : ℕ) + 1)) := by
      rw [← pow_mul, hnd]
    rw [hS, hI]
    calc
      (S ^ ((j : ℕ) + 1)) ^ (n / ((j : ℕ) + 1)) *
          (algebraMap ℚ R (((n / ((j : ℕ) + 1)).factorial : ℚ)⁻¹) *
            (lam * (I ^ ((j : ℕ) + 1) * l j)) ^ (n / ((j : ℕ) + 1)))
          = algebraMap ℚ R (((n / ((j : ℕ) + 1)).factorial : ℚ)⁻¹) *
              (lam * ((I * S) ^ ((j : ℕ) + 1) * l j)) ^ (n / ((j : ℕ) + 1)) := by
            rw [mul_pow, mul_pow, mul_pow]
            ring
      _ = (I ^ ((j : ℕ) + 1)) ^ (n / ((j : ℕ) + 1)) *
            (algebraMap ℚ R (((n / ((j : ℕ) + 1)).factorial : ℚ)⁻¹) *
              (lam * (S ^ ((j : ℕ) + 1) * l j)) ^ (n / ((j : ℕ) + 1))) := by
            rw [mul_pow, mul_pow, mul_pow]
            ring
  · ring

omit [Algebra ℚ R] in
private theorem appellCoeff_rescale (f : R⟦X⟧) (c : R) (k : ℕ) :
    appellCoeff (PowerSeries.rescale c f) k = c ^ k * appellCoeff f k := by
  rw [appellCoeff_def, appellCoeff_def, PowerSeries.coeff_rescale]
  ring

private theorem appellCoeff_map_eval_dmhapGenSeries (A : R⟦X⟧) (r : ℕ) (lam : R)
    (l : Fin r → R) (k : ℕ) :
    appellCoeff (PowerSeries.map (MvPolynomial.eval l) (dmhapGenSeries A r lam)) k =
      dmhapEval A r lam k l := by
  rw [appellCoeff_def, dmhapEval_def, dmhapPoly_def, PowerSeries.coeff_map, map_mul, map_natCast]

omit [Algebra ℚ R] in
private theorem appellCoeff_mul_eq_sum_choose (f g : R⟦X⟧) (n : ℕ) :
    appellCoeff (f * g) n =
      ∑ k ∈ range (n + 1), (n.choose k : R) * appellCoeff f k * appellCoeff g (n - k) := by
  rw [appellCoeff_def, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [appellCoeff_def, appellCoeff_def]
  have hnat : n.factorial = n.choose k * k.factorial * (n - k).factorial :=
    (Nat.choose_mul_factorial_mul_factorial hle).symm
  have hfact : (n.factorial : R) =
      (n.choose k : R) * (k.factorial : R) * ((n - k).factorial : R) := by
    calc
      (n.factorial : R) = ((n.choose k * k.factorial * (n - k).factorial : ℕ) : R) := by rw [hnat]
      _ = (n.choose k : R) * (k.factorial : R) * ((n - k).factorial : R) := by push_cast; rfl
  rw [hfact]
  ring

omit [Algebra ℚ R] in
private theorem appellCoeff_mul_three_eq_sum_choose (f g h : R⟦X⟧) (n : ℕ) :
    appellCoeff (f * g * h) n =
      ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1),
        (n.choose k : R) * (k.choose m : R) *
          appellCoeff f m * appellCoeff g (k - m) * appellCoeff h (n - k) := by
  rw [appellCoeff_mul_eq_sum_choose (f * g) h n]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [appellCoeff_mul_eq_sum_choose f g k, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun m _ ↦ ?_
  ring

private noncomputable def expBernoulliFactor (lam : R) (I S : ℕ) : R⟦X⟧ :=
  PowerSeries.rescale (I : R) (degBernoulliGenSeries lam) *
    ∑ a ∈ range I, PowerSeries.rescale ((a : R) * lam * (S : R)) (PowerSeries.exp R)

omit [Algebra ℚ R] in
private theorem rescale_C (c a : R) :
    PowerSeries.rescale c (PowerSeries.C a) = PowerSeries.C a := by
  ext n
  cases n <;> simp

private theorem expBernoulliFactor_symm {lam : R} {I S : ℕ}
    (hI : IsRegular ((I : R) * lam)) (hS : IsRegular ((S : R) * lam)) :
    PowerSeries.C (S : R) * expBernoulliFactor lam I S =
      PowerSeries.C (I : R) * expBernoulliFactor lam S I := by
  have hgeom : ∀ (p q : ℕ),
      (∑ a ∈ range p, PowerSeries.rescale ((a : R) * lam * (q : R)) (PowerSeries.exp R)) *
        (PowerSeries.rescale (lam * (q : R)) (PowerSeries.exp R) - 1) =
        PowerSeries.rescale ((p : R) * lam * (q : R)) (PowerSeries.exp R) - 1 := by
    intro p q
    rw [sum_mul]
    have hstep : ∀ a ∈ range p,
        PowerSeries.rescale ((a : R) * lam * (q : R)) (PowerSeries.exp R) *
          (PowerSeries.rescale (lam * (q : R)) (PowerSeries.exp R) - 1) =
          PowerSeries.rescale (((a + 1 : ℕ) : R) * lam * (q : R)) (PowerSeries.exp R) -
            PowerSeries.rescale ((a : R) * lam * (q : R)) (PowerSeries.exp R) := by
      intro a _
      rw [mul_sub, mul_one, PowerSeries.exp_mul_exp_eq_exp_add]
      have harg : (a : R) * lam * (q : R) + lam * (q : R) =
          ((a + 1 : ℕ) : R) * lam * (q : R) := by
        push_cast
        ring
      rw [harg]
    rw [sum_congr rfl hstep, sum_range_sub (fun a ↦
      PowerSeries.rescale ((a : R) * lam * (q : R)) (PowerSeries.exp R)) p]
    simp
  have hbern : ∀ p : ℕ,
      PowerSeries.rescale (p : R) (degBernoulliGenSeries lam) *
        (PowerSeries.rescale ((p : R) * lam) (PowerSeries.exp R) - 1) =
        PowerSeries.C ((p : R) * lam) * PowerSeries.X := by
    intro p
    have h0 := congrArg (PowerSeries.rescale (p : R))
      (degBernoulliGenSeries_mul_exp_sub_one lam)
    simp only [map_mul, map_sub, map_one, PowerSeries.rescale_rescale,
      rescale_C, PowerSeries.rescale_X] at h0
    rw [mul_comm lam (p : R), ← mul_assoc, ← map_mul PowerSeries.C, mul_comm lam (p : R)] at h0
    exact h0
  have hprod : ∀ p q : ℕ,
      (PowerSeries.C (q : R) * expBernoulliFactor lam p q) *
        ((PowerSeries.rescale ((p : R) * lam) (PowerSeries.exp R) - 1) *
          (PowerSeries.rescale ((q : R) * lam) (PowerSeries.exp R) - 1)) =
        PowerSeries.C ((p : R) * (q : R) * lam) * PowerSeries.X *
          (PowerSeries.rescale ((p : R) * (q : R) * lam) (PowerSeries.exp R) - 1) := by
    intro p q
    have hcomm : PowerSeries.rescale (lam * (q : R)) (PowerSeries.exp R) =
        PowerSeries.rescale ((q : R) * lam) (PowerSeries.exp R) := by
      rw [mul_comm]
    calc
      (PowerSeries.C (q : R) *
          (PowerSeries.rescale (p : R) (degBernoulliGenSeries lam) *
            ∑ a ∈ range p, PowerSeries.rescale ((a : R) * lam * (q : R)) (PowerSeries.exp R))) *
          ((PowerSeries.rescale ((p : R) * lam) (PowerSeries.exp R) - 1) *
            (PowerSeries.rescale ((q : R) * lam) (PowerSeries.exp R) - 1))
          = PowerSeries.C (q : R) *
              (PowerSeries.rescale (p : R) (degBernoulliGenSeries lam) *
                (PowerSeries.rescale ((p : R) * lam) (PowerSeries.exp R) - 1)) *
              ((∑ a ∈ range p,
                PowerSeries.rescale ((a : R) * lam * (q : R)) (PowerSeries.exp R)) *
                (PowerSeries.rescale (lam * (q : R)) (PowerSeries.exp R) - 1)) := by
            rw [hcomm]; ring
      _ = PowerSeries.C (q : R) * (PowerSeries.C ((p : R) * lam) * PowerSeries.X) *
            (PowerSeries.rescale ((p : R) * lam * (q : R)) (PowerSeries.exp R) - 1) := by
            rw [hbern p, hgeom p q]
      _ = PowerSeries.C ((p : R) * (q : R) * lam) * PowerSeries.X *
            (PowerSeries.rescale ((p : R) * (q : R) * lam) (PowerSeries.exp R) - 1) := by
            rw [← mul_assoc, ← map_mul PowerSeries.C]
            have h1 : (q : R) * ((p : R) * lam) = (p : R) * (q : R) * lam := by ring
            have h2 : (p : R) * lam * (q : R) = (p : R) * (q : R) * lam := by ring
            rw [h1, h2]
  have heq_mul : (PowerSeries.C (S : R) * expBernoulliFactor lam I S) *
      ((PowerSeries.rescale ((I : R) * lam) (PowerSeries.exp R) - 1) *
        (PowerSeries.rescale ((S : R) * lam) (PowerSeries.exp R) - 1)) =
      (PowerSeries.C (I : R) * expBernoulliFactor lam S I) *
      ((PowerSeries.rescale ((I : R) * lam) (PowerSeries.exp R) - 1) *
        (PowerSeries.rescale ((S : R) * lam) (PowerSeries.exp R) - 1)) := by
    rw [hprod I S, mul_comm (PowerSeries.rescale ((I : R) * lam) (PowerSeries.exp R) - 1),
      hprod S I, mul_comm (I : R) (S : R)]
  have hregI : IsRegular (PowerSeries.rescale ((I : R) * lam) (PowerSeries.exp R) - 1) :=
    isRegular_of_constantCoeff_eq_zero_of_isRegular_coeff_one
      (by
        rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale,
          pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp,
          map_one, sub_self])
      (by simpa [PowerSeries.coeff_rescale, coeff_exp] using hI)
  have hregS : IsRegular (PowerSeries.rescale ((S : R) * lam) (PowerSeries.exp R) - 1) :=
    isRegular_of_constantCoeff_eq_zero_of_isRegular_coeff_one
      (by
        rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale,
          pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp,
          map_one, sub_self])
      (by simpa [PowerSeries.coeff_rescale, coeff_exp] using hS)
  exact (hregI.mul hregS).right heq_mul

private noncomputable def carlitzBernoulliFactor (lam : R) (I S : ℕ) : R⟦X⟧ :=
  carlitzDegBernoulliSeries lam * ∑ a ∈ range I, carlitzDegExpSeries lam ^ (S * a)

private theorem carlitzBernoulliFactor_symm (lam : R) (I S : ℕ) :
    (carlitzDegExpSeries lam ^ S - 1) * carlitzBernoulliFactor lam I S =
      (carlitzDegExpSeries lam ^ I - 1) * carlitzBernoulliFactor lam S I := by
  have hgeom : ∀ p q : ℕ,
      (carlitzDegExpSeries lam ^ q - 1) *
        (∑ a ∈ range p, carlitzDegExpSeries lam ^ (q * a)) =
        carlitzDegExpSeries lam ^ (p * q) - 1 := by
    intro p q
    have hpow : ∀ a : ℕ, carlitzDegExpSeries lam ^ (q * a) = (carlitzDegExpSeries lam ^ q) ^ a :=
      fun a ↦ pow_mul _ q a
    simp_rw [hpow]
    rw [mul_comm, geom_sum_mul, ← pow_mul, mul_comm q p]
  calc
    (carlitzDegExpSeries lam ^ S - 1) *
        (carlitzDegBernoulliSeries lam * ∑ a ∈ range I, carlitzDegExpSeries lam ^ (S * a))
        = carlitzDegBernoulliSeries lam *
            ((carlitzDegExpSeries lam ^ S - 1) *
              ∑ a ∈ range I, carlitzDegExpSeries lam ^ (S * a)) := by ring
    _ = carlitzDegBernoulliSeries lam * (carlitzDegExpSeries lam ^ (I * S) - 1) := by
          rw [hgeom I S]
    _ = carlitzDegBernoulliSeries lam * (carlitzDegExpSeries lam ^ (S * I) - 1) := by
          rw [mul_comm I S]
    _ = carlitzDegBernoulliSeries lam *
            ((carlitzDegExpSeries lam ^ I - 1) *
              ∑ a ∈ range S, carlitzDegExpSeries lam ^ (I * a)) := by
          rw [hgeom S I]
    _ = (carlitzDegExpSeries lam ^ I - 1) *
        (carlitzDegBernoulliSeries lam * ∑ a ∈ range S, carlitzDegExpSeries lam ^ (I * a)) := by
          ring

end SymmetryHelpers

/-! ### Theorems 3.1 and 3.3: Scaling Symmetry for Degenerate Hermite and DMHAP -/

section ScalingSymmetry

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Pure degenerate Hermite scaling symmetry (Theorems 3.1 and 3.3, `\label{3.1.1.1}` and
`\label{3.1.1.6}`, specialized to `A = 1`):
`I^n {}_{\mathbb{H}}\mathcal{H}^{[r]}_n(S l_1, \dots, S^r l_r; \lambda) =
S^n {}_{\mathbb{H}}\mathcal{H}^{[r]}_n(I l_1, \dots, I^r l_r; \lambda)`. -/
theorem degHermitePoly_symm (r : ℕ) (lam : R) (n : ℕ) (l : Fin r → R) (I S : R) :
    I ^ n * MvPolynomial.eval (fun j : Fin r ↦ S ^ ((j : ℕ) + 1) * l j)
        (degHermitePoly r lam n) =
      S ^ n * MvPolynomial.eval (fun j : Fin r ↦ I ^ ((j : ℕ) + 1) * l j)
        (degHermitePoly r lam n) := by
  have hsym := congrArg (PowerSeries.coeff n)
    (rescale_map_eval_degHermiteGenSeries_symm r lam l I S)
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_map] at hsym
  simp only [degHermitePoly_def, map_mul, map_natCast]
  calc
    I ^ n * ((n.factorial : R) *
        MvPolynomial.eval (fun j : Fin r ↦ S ^ ((j : ℕ) + 1) * l j)
          (PowerSeries.coeff n (degHermiteGenSeries r lam)))
        = (n.factorial : R) * (I ^ n *
            MvPolynomial.eval (fun j : Fin r ↦ S ^ ((j : ℕ) + 1) * l j)
              (PowerSeries.coeff n (degHermiteGenSeries r lam))) := by ring
    _ = (n.factorial : R) * (S ^ n *
            MvPolynomial.eval (fun j : Fin r ↦ I ^ ((j : ℕ) + 1) * l j)
              (PowerSeries.coeff n (degHermiteGenSeries r lam))) := by rw [hsym]
    _ = S ^ n * ((n.factorial : R) *
            MvPolynomial.eval (fun j : Fin r ↦ I ^ ((j : ℕ) + 1) * l j)
              (PowerSeries.coeff n (degHermiteGenSeries r lam))) := by ring

/-- Repaired scaling symmetry for general DMHAP (Theorems 3.1 and 3.3, `\label{3.1.1.1}` and
`\label{3.1.1.6}`): accounting for the `A(I \xi) A(S \xi)` factor in the generating function,
`\sum_{k=0}^n \binom{n}{k} I^{n-k} S^k \mathbb{A}_{n-k} {}_{\mathbb{H}}\mathbb{A}^{[r]}_k
(I l_1, \dots, I^r l_r; \lambda) = (I \leftrightarrow S)`. -/
theorem dmhapEval_symm (A : R⟦X⟧) (r : ℕ) (lam : R) (n : ℕ) (l : Fin r → R) (I S : R) :
    ∑ k ∈ range (n + 1),
      (n.choose k : R) * I ^ (n - k) * S ^ k * appellCoeff A (n - k) *
        dmhapEval A r lam k (fun j : Fin r ↦ I ^ ((j : ℕ) + 1) * l j) =
    ∑ k ∈ range (n + 1),
      (n.choose k : R) * S ^ (n - k) * I ^ k * appellCoeff A (n - k) *
        dmhapEval A r lam k (fun j : Fin r ↦ S ^ ((j : ℕ) + 1) * l j) := by
  let hI : R⟦X⟧ := PowerSeries.map
    (MvPolynomial.eval (fun j : Fin r ↦ I ^ ((j : ℕ) + 1) * l j))
    (degHermiteGenSeries r lam)
  let hS : R⟦X⟧ := PowerSeries.map
    (MvPolynomial.eval (fun j : Fin r ↦ S ^ ((j : ℕ) + 1) * l j))
    (degHermiteGenSeries r lam)
  have hsym : PowerSeries.rescale I A * PowerSeries.rescale S (PowerSeries.map
      (MvPolynomial.eval (fun j : Fin r ↦ I ^ ((j : ℕ) + 1) * l j))
      (dmhapGenSeries A r lam)) =
    PowerSeries.rescale S A * PowerSeries.rescale I (PowerSeries.map
      (MvPolynomial.eval (fun j : Fin r ↦ S ^ ((j : ℕ) + 1) * l j))
      (dmhapGenSeries A r lam)) := by
    have hmap : ∀ u : Fin r → R,
        PowerSeries.map (MvPolynomial.eval u) (dmhapGenSeries A r lam) =
          A * PowerSeries.map (MvPolynomial.eval u) (degHermiteGenSeries r lam) := by
      intro u
      rw [dmhapGenSeries_def, map_mul]
      congr 1
      ext m
      simp [PowerSeries.coeff_map]
    rw [hmap, hmap, map_mul, map_mul]
    calc
      PowerSeries.rescale I A * (PowerSeries.rescale S A * PowerSeries.rescale S hI)
          = PowerSeries.rescale I A * (PowerSeries.rescale S A * PowerSeries.rescale I hS) := by
            rw [rescale_map_eval_degHermiteGenSeries_symm r lam l I S]
      _ = PowerSeries.rescale S A * (PowerSeries.rescale I A * PowerSeries.rescale I hS) := by
            ring
  have hcoeff := congrArg (fun f ↦ appellCoeff f n) hsym
  simp only [appellCoeff_mul_eq_sum_choose, appellCoeff_rescale,
    appellCoeff_map_eval_dmhapGenSeries] at hcoeff
  have hL : (∑ k ∈ range (n + 1),
      (n.choose k : R) * (I ^ k * appellCoeff A k) *
        (S ^ (n - k) * dmhapEval A r lam (n - k)
          (fun j : Fin r ↦ I ^ ((j : ℕ) + 1) * l j))) =
    ∑ k ∈ range (n + 1),
      (n.choose k : R) * I ^ (n - k) * S ^ k * appellCoeff A (n - k) *
        dmhapEval A r lam k (fun j : Fin r ↦ I ^ ((j : ℕ) + 1) * l j) := by
    rw [← Finset.sum_range_reflect]
    refine sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hle, Nat.choose_symm hle]
    ring
  have hR : (∑ k ∈ range (n + 1),
      (n.choose k : R) * (S ^ k * appellCoeff A k) *
        (I ^ (n - k) * dmhapEval A r lam (n - k)
          (fun j : Fin r ↦ S ^ ((j : ℕ) + 1) * l j))) =
    ∑ k ∈ range (n + 1),
      (n.choose k : R) * S ^ (n - k) * I ^ k * appellCoeff A (n - k) *
        dmhapEval A r lam k (fun j : Fin r ↦ S ^ ((j : ℕ) + 1) * l j) := by
    rw [← Finset.sum_range_reflect]
    refine sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hle, Nat.choose_symm hle]
    ring
  rw [← hL, ← hR]
  exact hcoeff

/-- When `\mathbb{A}_m = 0` for `1 \le m \le n` (in particular for `A = 1`), the DMHAP scaling
symmetry reduces directly to `I^n {}_{\mathbb{H}}\mathbb{A}^{[r]}_n(S^\bullet l) =
S^n {}_{\mathbb{H}}\mathbb{A}^{[r]}_n(I^\bullet l)`. -/
theorem dmhapEval_symm_of_appellCoeff_eq_zero (A : R⟦X⟧) (r : ℕ) (lam : R) (n : ℕ)
    (l : Fin r → R) (I S : R) (hA : ∀ m : ℕ, 1 ≤ m → m ≤ n → appellCoeff A m = 0) :
    I ^ n * dmhapEval A r lam n (fun j : Fin r ↦ S ^ ((j : ℕ) + 1) * l j) =
      S ^ n * dmhapEval A r lam n (fun j : Fin r ↦ I ^ ((j : ℕ) + 1) * l j) := by
  have hd_eq : ∀ u : Fin r → R,
      dmhapEval A r lam n u =
        appellCoeff A 0 * MvPolynomial.eval u (degHermitePoly r lam n) := by
    intro u
    rw [dmhapEval_eq_sum_appellCoeff, sum_range_succ']
    have hz : ∑ k ∈ range n, (n.choose (k + 1) : R) * appellCoeff A (k + 1) *
        MvPolynomial.eval u (degHermitePoly r lam (n - (k + 1))) = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      have hlt : k < n := mem_range.mp hk
      rw [hA (k + 1) (by omega) (by omega)]
      ring
    rw [hz, zero_add, Nat.choose_zero_right, Nat.sub_zero]
    ring
  rw [hd_eq, hd_eq]
  calc
    I ^ n * (appellCoeff A 0 * MvPolynomial.eval (fun j : Fin r ↦ S ^ ((j : ℕ) + 1) * l j)
        (degHermitePoly r lam n))
        = appellCoeff A 0 * (I ^ n * MvPolynomial.eval (fun j : Fin r ↦ S ^ ((j : ℕ) + 1) * l j)
            (degHermitePoly r lam n)) := by ring
    _ = appellCoeff A 0 * (S ^ n * MvPolynomial.eval (fun j : Fin r ↦ I ^ ((j : ℕ) + 1) * l j)
            (degHermitePoly r lam n)) := by rw [degHermitePoly_symm]
    _ = S ^ n * (appellCoeff A 0 * MvPolynomial.eval (fun j : Fin r ↦ I ^ ((j : ℕ) + 1) * l j)
            (degHermitePoly r lam n)) := by ring

end ScalingSymmetry

/-! ### Theorems 3.2 and 3.4: Bernoulli-Coupled Symmetric Identities -/

section BernoulliSymmetry

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Repaired Theorem 3.4 (`\label{3.1.1.9}`) for pure degenerate Hermite polynomials (`A = 1`),
derived from the generating function
`I S \lambda X (\prod_{j=1}^r \exp(\lambda I^{j+1} S^{j+1} l_j X^{j+1}))
\frac{\exp(\lambda I S X) - 1}{(\exp(\lambda I X) - 1)(\exp(\lambda S X) - 1)}`. -/
theorem degHermitePoly_bernoulli_symm (r : ℕ) (lam : R)
    (n : ℕ) (l : Fin r → R) {I S : ℕ}
    (hI : IsRegular ((I : R) * lam)) (hS : IsRegular ((S : R) * lam)) :
    ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1),
      (n.choose k : R) * (k.choose m : R) * (I : R) ^ k * (S : R) ^ (n + 1 - k) *
        degBernoulliNumber lam m *
        MvPolynomial.eval (fun j : Fin r ↦ (S : R) ^ ((j : ℕ) + 1) * l j)
          (degHermitePoly r lam (k - m)) *
        (∑ a ∈ range I, ((a : R) * lam) ^ (n - k)) =
    ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1),
      (n.choose k : R) * (k.choose m : R) * (S : R) ^ k * (I : R) ^ (n + 1 - k) *
        degBernoulliNumber lam m *
        MvPolynomial.eval (fun j : Fin r ↦ (I : R) ^ ((j : ℕ) + 1) * l j)
          (degHermitePoly r lam (k - m)) *
        (∑ a ∈ range S, ((a : R) * lam) ^ (n - k)) := by
  let hS_gen : R⟦X⟧ := PowerSeries.map
    (MvPolynomial.eval (fun j : Fin r ↦ (S : R) ^ ((j : ℕ) + 1) * l j))
    (degHermiteGenSeries r lam)
  let hI_gen : R⟦X⟧ := PowerSeries.map
    (MvPolynomial.eval (fun j : Fin r ↦ (I : R) ^ ((j : ℕ) + 1) * l j))
    (degHermiteGenSeries r lam)
  have hgen : (PowerSeries.rescale (I : R) (degBernoulliGenSeries lam) *
      PowerSeries.rescale (I : R) hS_gen) *
      (PowerSeries.C (S : R) *
        ∑ a ∈ range I, PowerSeries.rescale ((a : R) * lam * (S : R)) (PowerSeries.exp R)) =
      (PowerSeries.rescale (S : R) (degBernoulliGenSeries lam) *
        PowerSeries.rescale (S : R) hI_gen) *
      (PowerSeries.C (I : R) *
        ∑ a ∈ range S, PowerSeries.rescale ((a : R) * lam * (I : R)) (PowerSeries.exp R)) := by
    calc
      (PowerSeries.rescale (I : R) (degBernoulliGenSeries lam) *
          PowerSeries.rescale (I : R) hS_gen) *
          (PowerSeries.C (S : R) *
            ∑ a ∈ range I, PowerSeries.rescale ((a : R) * lam * (S : R)) (PowerSeries.exp R))
          = (PowerSeries.C (S : R) * expBernoulliFactor lam I S) *
              PowerSeries.rescale (I : R) hS_gen := by
            dsimp only [expBernoulliFactor]; ring
      _ = (PowerSeries.C (I : R) * expBernoulliFactor lam S I) *
            PowerSeries.rescale (S : R) hI_gen := by
            rw [expBernoulliFactor_symm hI hS,
              rescale_map_eval_degHermiteGenSeries_symm r lam l (S : R) (I : R)]
      _ = (PowerSeries.rescale (S : R) (degBernoulliGenSeries lam) *
            PowerSeries.rescale (S : R) hI_gen) *
          (PowerSeries.C (I : R) *
            ∑ a ∈ range S, PowerSeries.rescale ((a : R) * lam * (I : R)) (PowerSeries.exp R)) := by
            dsimp only [expBernoulliFactor]; ring
  have happ := congrArg (fun f ↦ appellCoeff f n) hgen
  simp only [appellCoeff_mul_three_eq_sum_choose, appellCoeff_rescale] at happ
  have hcoeff_h : ∀ (u : Fin r → R) (q : ℕ),
      appellCoeff (PowerSeries.map (MvPolynomial.eval u) (degHermiteGenSeries r lam)) q =
        MvPolynomial.eval u (degHermitePoly r lam q) := by
    intro u q
    rw [appellCoeff_def, degHermitePoly_def, PowerSeries.coeff_map, map_mul, map_natCast]
  have hcoeff_exp : ∀ (p q d : ℕ),
      appellCoeff (PowerSeries.C (q : R) *
        ∑ a ∈ range p, PowerSeries.rescale ((a : R) * lam * (q : R)) (PowerSeries.exp R)) d =
        (q : R) ^ (d + 1) * ∑ a ∈ range p, ((a : R) * lam) ^ d := by
    intro p q d
    rw [appellCoeff_def, PowerSeries.coeff_C_mul, map_sum]
    simp only [PowerSeries.coeff_rescale, coeff_exp, one_div]
    have hfact : (d.factorial : R) * algebraMap ℚ R ((d.factorial : ℚ)⁻¹) = 1 := by
      have hq : (d.factorial : ℚ) * ((d.factorial : ℚ)⁻¹) = 1 :=
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
      calc
        (d.factorial : R) * algebraMap ℚ R ((d.factorial : ℚ)⁻¹)
            = algebraMap ℚ R ((d.factorial : ℚ) * ((d.factorial : ℚ)⁻¹)) := by simp
        _ = 1 := by rw [hq, map_one]
    rw [← mul_assoc ((d.factorial : R)),
      Finset.mul_sum (range p)
        (fun a : ℕ ↦ ((a : R) * lam * (q : R)) ^ d * algebraMap ℚ R ((d.factorial : ℚ)⁻¹))
        ((d.factorial : R) * (q : R)),
      Finset.mul_sum (range p) (fun a : ℕ ↦ ((a : R) * lam) ^ d) ((q : R) ^ (d + 1))]
    refine Finset.sum_congr (M := R) rfl fun a _ ↦ ?_
    calc
      (d.factorial : R) * (q : R) * (((a : R) * lam * (q : R)) ^ d *
          algebraMap ℚ R ((d.factorial : ℚ)⁻¹))
          = ((d.factorial : R) * algebraMap ℚ R ((d.factorial : ℚ)⁻¹)) *
              ((q : R) * (q : R) ^ d * ((a : R) * lam) ^ d) := by
            rw [mul_pow]; ring
      _ = (q : R) ^ (d + 1) * ((a : R) * lam) ^ d := by rw [hfact, one_mul, pow_succ']
  have hside : ∀ p q : ℕ,
      (∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1),
        (n.choose k : R) * (k.choose m : R) * (p : R) ^ k * (q : R) ^ (n + 1 - k) *
          degBernoulliNumber lam m *
          MvPolynomial.eval (fun j : Fin r ↦ (q : R) ^ ((j : ℕ) + 1) * l j)
            (degHermitePoly r lam (k - m)) *
          (∑ a ∈ range p, ((a : R) * lam) ^ (n - k))) =
      ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1),
        (n.choose k : R) * (k.choose m : R) *
          ((p : R) ^ m * appellCoeff (degBernoulliGenSeries lam) m) *
          ((p : R) ^ (k - m) * appellCoeff (PowerSeries.map
            (MvPolynomial.eval (fun j : Fin r ↦ (q : R) ^ ((j : ℕ) + 1) * l j))
            (degHermiteGenSeries r lam)) (k - m)) *
          appellCoeff (PowerSeries.C (q : R) *
            ∑ a ∈ range p, PowerSeries.rescale ((a : R) * lam * (q : R)) (PowerSeries.exp R))
            (n - k) := by
    intro p q
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun m hm ↦ ?_
    have hle : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hsub : n + 1 - k = n - k + 1 := Nat.sub_add_comm (Nat.lt_succ_iff.mp (mem_range.mp hk))
    have hpowp : (p : R) ^ m * (p : R) ^ (k - m) = (p : R) ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hcoeff_h, hcoeff_exp, ← degBernoulliNumber_def, hsub]
    calc
      (n.choose k : R) * (k.choose m : R) * (p : R) ^ k * (q : R) ^ (n - k + 1) *
          degBernoulliNumber lam m *
          MvPolynomial.eval (fun j : Fin r ↦ (q : R) ^ ((j : ℕ) + 1) * l j)
            (degHermitePoly r lam (k - m)) *
          (∑ a ∈ range p, ((a : R) * lam) ^ (n - k))
          = (n.choose k : R) * (k.choose m : R) *
              (((p : R) ^ m * (p : R) ^ (k - m)) * degBernoulliNumber lam m) *
              MvPolynomial.eval (fun j : Fin r ↦ (q : R) ^ ((j : ℕ) + 1) * l j)
                (degHermitePoly r lam (k - m)) *
              ((q : R) ^ (n - k + 1) * ∑ a ∈ range p, ((a : R) * lam) ^ (n - k)) := by
            rw [hpowp]; ring
      _ = (n.choose k : R) * (k.choose m : R) *
            ((p : R) ^ m * degBernoulliNumber lam m) *
            ((p : R) ^ (k - m) *
              MvPolynomial.eval (fun j : Fin r ↦ (q : R) ^ ((j : ℕ) + 1) * l j)
                (degHermitePoly r lam (k - m))) *
            ((q : R) ^ (n - k + 1) * ∑ a ∈ range p, ((a : R) * lam) ^ (n - k)) := by ring
  rw [hside I S, hside S I]
  exact happ

/-- Repaired Theorem 3.4 (`\label{3.1.1.9}`) for general DMHAP `A \in R⟦X⟧`, incorporating both
the inner Bernoulli index `\mathcal{B}_m(\lambda)` and the second Appell factor `A(S \xi)`. -/
theorem dmhapEval_bernoulli_symm (A : R⟦X⟧) (r : ℕ) (lam : R) (n : ℕ)
    (l : Fin r → R) {I S : ℕ}
    (hI : IsRegular ((I : R) * lam)) (hS : IsRegular ((S : R) * lam)) :
    ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1), ∑ p ∈ range (n - k + 1),
      (n.choose k : R) * (k.choose m : R) * ((n - k).choose p : R) *
        (I : R) ^ k * (S : R) ^ (n + 1 - k) * degBernoulliNumber lam m *
        appellCoeff A p *
        dmhapEval A r lam (k - m) (fun j : Fin r ↦ (S : R) ^ ((j : ℕ) + 1) * l j) *
        (∑ a ∈ range I, ((a : R) * lam) ^ (n - k - p)) =
    ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1), ∑ p ∈ range (n - k + 1),
      (n.choose k : R) * (k.choose m : R) * ((n - k).choose p : R) *
        (S : R) ^ k * (I : R) ^ (n + 1 - k) * degBernoulliNumber lam m *
        appellCoeff A p *
        dmhapEval A r lam (k - m) (fun j : Fin r ↦ (I : R) ^ ((j : ℕ) + 1) * l j) *
        (∑ a ∈ range S, ((a : R) * lam) ^ (n - k - p)) := by
  let dmS : R⟦X⟧ := PowerSeries.map
    (MvPolynomial.eval (fun j : Fin r ↦ (S : R) ^ ((j : ℕ) + 1) * l j))
    (dmhapGenSeries A r lam)
  let dmI : R⟦X⟧ := PowerSeries.map
    (MvPolynomial.eval (fun j : Fin r ↦ (I : R) ^ ((j : ℕ) + 1) * l j))
    (dmhapGenSeries A r lam)
  have hmap_dm : ∀ u : Fin r → R,
      PowerSeries.map (MvPolynomial.eval u) (dmhapGenSeries A r lam) =
        A * PowerSeries.map (MvPolynomial.eval u) (degHermiteGenSeries r lam) := by
    intro u
    rw [dmhapGenSeries_def, map_mul]
    congr 1
    ext q
    simp [PowerSeries.coeff_map]
  have hgen : (PowerSeries.rescale (I : R) (degBernoulliGenSeries lam) *
      PowerSeries.rescale (I : R) dmS) *
      (PowerSeries.C (S : R) * PowerSeries.rescale (S : R) A *
        ∑ a ∈ range I, PowerSeries.rescale ((a : R) * lam * (S : R)) (PowerSeries.exp R)) =
      (PowerSeries.rescale (S : R) (degBernoulliGenSeries lam) *
        PowerSeries.rescale (S : R) dmI) *
      (PowerSeries.C (I : R) * PowerSeries.rescale (I : R) A *
        ∑ a ∈ range S, PowerSeries.rescale ((a : R) * lam * (I : R)) (PowerSeries.exp R)) := by
    have hdmS : PowerSeries.rescale (I : R) dmS = PowerSeries.rescale (I : R) A *
        PowerSeries.rescale (I : R) (PowerSeries.map
          (MvPolynomial.eval (fun j : Fin r ↦ (S : R) ^ ((j : ℕ) + 1) * l j))
          (degHermiteGenSeries r lam)) := by
      dsimp only [dmS]
      rw [hmap_dm, map_mul]
    have hdmI : PowerSeries.rescale (S : R) dmI = PowerSeries.rescale (S : R) A *
        PowerSeries.rescale (S : R) (PowerSeries.map
          (MvPolynomial.eval (fun j : Fin r ↦ (I : R) ^ ((j : ℕ) + 1) * l j))
          (degHermiteGenSeries r lam)) := by
      dsimp only [dmI]
      rw [hmap_dm, map_mul]
    rw [hdmS, hdmI]
    calc
      (PowerSeries.rescale (I : R) (degBernoulliGenSeries lam) *
          (PowerSeries.rescale (I : R) A * PowerSeries.rescale (I : R) (PowerSeries.map
            (MvPolynomial.eval (fun j : Fin r ↦ (S : R) ^ ((j : ℕ) + 1) * l j))
            (degHermiteGenSeries r lam)))) *
          (PowerSeries.C (S : R) * PowerSeries.rescale (S : R) A *
            ∑ a ∈ range I, PowerSeries.rescale ((a : R) * lam * (S : R)) (PowerSeries.exp R))
          = (PowerSeries.C (S : R) * expBernoulliFactor lam I S) *
              PowerSeries.rescale (I : R) A * PowerSeries.rescale (S : R) A *
              PowerSeries.rescale (I : R) (PowerSeries.map
                (MvPolynomial.eval (fun j : Fin r ↦ (S : R) ^ ((j : ℕ) + 1) * l j))
                (degHermiteGenSeries r lam)) := by
            dsimp only [expBernoulliFactor]; ring
      _ = (PowerSeries.C (I : R) * expBernoulliFactor lam S I) *
              PowerSeries.rescale (I : R) A * PowerSeries.rescale (S : R) A *
              PowerSeries.rescale (S : R) (PowerSeries.map
                (MvPolynomial.eval (fun j : Fin r ↦ (I : R) ^ ((j : ℕ) + 1) * l j))
                (degHermiteGenSeries r lam)) := by
            rw [expBernoulliFactor_symm hI hS,
              rescale_map_eval_degHermiteGenSeries_symm r lam l (S : R) (I : R)]
      _ = (PowerSeries.rescale (S : R) (degBernoulliGenSeries lam) *
          (PowerSeries.rescale (S : R) A * PowerSeries.rescale (S : R) (PowerSeries.map
            (MvPolynomial.eval (fun j : Fin r ↦ (I : R) ^ ((j : ℕ) + 1) * l j))
            (degHermiteGenSeries r lam)))) *
          (PowerSeries.C (I : R) * PowerSeries.rescale (I : R) A *
            ∑ a ∈ range S, PowerSeries.rescale ((a : R) * lam * (I : R)) (PowerSeries.exp R)) := by
            dsimp only [expBernoulliFactor]; ring
  have happ := congrArg (fun f ↦ appellCoeff f n) hgen
  dsimp only [dmS, dmI] at happ
  rw [appellCoeff_mul_three_eq_sum_choose, appellCoeff_mul_three_eq_sum_choose] at happ
  simp only [appellCoeff_rescale, appellCoeff_map_eval_dmhapGenSeries] at happ
  have hcoeff_third : ∀ (p q d : ℕ),
      appellCoeff (PowerSeries.C (q : R) * PowerSeries.rescale (q : R) A *
        ∑ a ∈ range p, PowerSeries.rescale ((a : R) * lam * (q : R)) (PowerSeries.exp R)) d =
        ∑ t ∈ range (d + 1), (d.choose t : R) * (q : R) ^ (d + 1) *
          appellCoeff A t * (∑ a ∈ range p, ((a : R) * lam) ^ (d - t)) := by
    intro p q d
    have hassoc : PowerSeries.C (q : R) * PowerSeries.rescale (q : R) A *
        ∑ a ∈ range p, PowerSeries.rescale ((a : R) * lam * (q : R)) (PowerSeries.exp R) =
        PowerSeries.rescale (q : R) A * (PowerSeries.C (q : R) *
          ∑ a ∈ range p, PowerSeries.rescale ((a : R) * lam * (q : R)) (PowerSeries.exp R)) := by
      ring
    rw [hassoc, appellCoeff_mul_eq_sum_choose]
    refine sum_congr rfl fun t ht ↦ ?_
    have hle : t ≤ d := Nat.lt_succ_iff.mp (mem_range.mp ht)
    rw [appellCoeff_rescale, appellCoeff_def, appellCoeff_def, PowerSeries.coeff_C_mul, map_sum]
    simp only [PowerSeries.coeff_rescale, coeff_exp, one_div]
    have hfact : ((d - t).factorial : R) * algebraMap ℚ R (((d - t).factorial : ℚ)⁻¹) = 1 := by
      have hq : ((d - t).factorial : ℚ) * (((d - t).factorial : ℚ)⁻¹) = 1 :=
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - t)))
      calc
        ((d - t).factorial : R) * algebraMap ℚ R (((d - t).factorial : ℚ)⁻¹)
            = algebraMap ℚ R (((d - t).factorial : ℚ) * (((d - t).factorial : ℚ)⁻¹)) := by simp
        _ = 1 := by rw [hq, map_one]
    rw [mul_sum, Finset.mul_sum]
    have hpow : (q : R) ^ t * ((q : R) * (q : R) ^ (d - t)) = (q : R) ^ (d + 1) := by
      calc
        (q : R) ^ t * ((q : R) * (q : R) ^ (d - t))
            = (q : R) * ((q : R) ^ t * (q : R) ^ (d - t)) := by ring
        _ = (q : R) * (q : R) ^ (t + (d - t)) := by rw [← pow_add]
        _ = (q : R) ^ (d + 1) := by rw [Nat.add_sub_of_le hle, ← pow_succ']
    calc
      (d.choose t : R) * ((q : R) ^ t * ((t.factorial : R) * PowerSeries.coeff t A)) *
          ∑ a ∈ range p, ((d - t).factorial : R) * ((q : R) *
            (((a : R) * lam * (q : R)) ^ (d - t) * algebraMap ℚ R (((d - t).factorial : ℚ)⁻¹)))
          = ∑ a ∈ range p, (d.choose t : R) *
              ((q : R) ^ t * ((t.factorial : R) * PowerSeries.coeff t A)) *
              (((d - t).factorial : R) * algebraMap ℚ R (((d - t).factorial : ℚ)⁻¹)) *
              ((q : R) * (q : R) ^ (d - t) * ((a : R) * lam) ^ (d - t)) := by
            rw [mul_sum]
            refine sum_congr rfl fun a _ ↦ ?_
            rw [mul_pow]; ring
      _ = (d.choose t : R) * (q : R) ^ (d + 1) * ((t.factorial : R) * PowerSeries.coeff t A) *
            ∑ a ∈ range p, ((a : R) * lam) ^ (d - t) := by
            rw [mul_sum]
            refine sum_congr rfl fun a _ ↦ ?_
            rw [hfact, mul_one]
            calc
              (d.choose t : R) *
                  ((q : R) ^ t * ((t.factorial : R) * PowerSeries.coeff t A)) *
                  ((q : R) * (q : R) ^ (d - t) * ((a : R) * lam) ^ (d - t))
                  = (d.choose t : R) * ((q : R) ^ t * ((q : R) * (q : R) ^ (d - t))) *
                      ((t.factorial : R) * PowerSeries.coeff t A) *
                      ((a : R) * lam) ^ (d - t) := by ring
              _ = (d.choose t : R) * (q : R) ^ (d + 1) *
                    ((t.factorial : R) * PowerSeries.coeff t A) *
                    ((a : R) * lam) ^ (d - t) := by rw [hpow]
  have hside : ∀ p q : ℕ,
      (∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1), ∑ t ∈ range (n - k + 1),
        (n.choose k : R) * (k.choose m : R) * ((n - k).choose t : R) *
          (p : R) ^ k * (q : R) ^ (n + 1 - k) * degBernoulliNumber lam m *
          appellCoeff A t *
          dmhapEval A r lam (k - m) (fun j : Fin r ↦ (q : R) ^ ((j : ℕ) + 1) * l j) *
          (∑ a ∈ range p, ((a : R) * lam) ^ (n - k - t))) =
      ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1),
        (n.choose k : R) * (k.choose m : R) *
          ((p : R) ^ m * appellCoeff (degBernoulliGenSeries lam) m) *
          ((p : R) ^ (k - m) * dmhapEval A r lam (k - m)
            (fun j : Fin r ↦ (q : R) ^ ((j : ℕ) + 1) * l j)) *
          appellCoeff (PowerSeries.C (q : R) * PowerSeries.rescale (q : R) A *
            ∑ a ∈ range p, PowerSeries.rescale ((a : R) * lam * (q : R)) (PowerSeries.exp R))
            (n - k) := by
    intro p q
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun m hm ↦ ?_
    have hle : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hsub : n + 1 - k = n - k + 1 := Nat.sub_add_comm (Nat.lt_succ_iff.mp (mem_range.mp hk))
    have hpowp : (p : R) ^ m * (p : R) ^ (k - m) = (p : R) ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hcoeff_third, ← degBernoulliNumber_def, mul_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [hsub]
    calc
      (n.choose k : R) * (k.choose m : R) * ((n - k).choose t : R) *
          (p : R) ^ k * (q : R) ^ (n - k + 1) * degBernoulliNumber lam m *
          appellCoeff A t *
          dmhapEval A r lam (k - m) (fun j : Fin r ↦ (q : R) ^ ((j : ℕ) + 1) * l j) *
          (∑ a ∈ range p, ((a : R) * lam) ^ (n - k - t))
          = (n.choose k : R) * (k.choose m : R) *
              (((p : R) ^ m * (p : R) ^ (k - m)) * degBernoulliNumber lam m) *
              dmhapEval A r lam (k - m) (fun j : Fin r ↦ (q : R) ^ ((j : ℕ) + 1) * l j) *
              (((n - k).choose t : R) * (q : R) ^ (n - k + 1) * appellCoeff A t *
                (∑ a ∈ range p, ((a : R) * lam) ^ (n - k - t))) := by
            rw [hpowp]; ring
      _ = (n.choose k : R) * (k.choose m : R) *
            ((p : R) ^ m * degBernoulliNumber lam m) *
            ((p : R) ^ (k - m) *
              dmhapEval A r lam (k - m) (fun j : Fin r ↦ (q : R) ^ ((j : ℕ) + 1) * l j)) *
            (((n - k).choose t : R) * (q : R) ^ (n - k + 1) * appellCoeff A t *
              (∑ a ∈ range p, ((a : R) * lam) ^ (n - k - t))) := by ring
  rw [hside I S, hside S I]
  exact happ

/-- Carlitz degenerate symmetric identity for pure degenerate Hermite polynomials (relating
Theorems 3.2 and 3.4 via Carlitz's degenerate Bernoulli numbers `\beta_m(\lambda)` and
degenerate falling factorials `\mathbb{P}_{n-k-t}(S a; \lambda)`): for all natural numbers
`I, S`,
`\sum_{k=0}^n \sum_{m=0}^k \sum_{t=0}^{n-k} \binom{n}{k}\binom{k}{m}\binom{n-k}{t}
I^{k-m} \beta_m(\lambda) {}_{\mathbb{H}}\mathcal{H}^{[r]}_{k-m}(S^\bullet l; \lambda)
((S \mid \lambda)_t - \delta_{t,0}) \sum_{a=0}^{I-1} \mathbb{P}_{n-k-t}(S a; \lambda) =
(I \leftrightarrow S)`. -/
theorem degHermitePoly_carlitz_symm (r : ℕ) (lam : R) (n : ℕ)
    (l : Fin r → R) (I S : ℕ) :
    ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1), ∑ t ∈ range (n - k + 1),
      (n.choose k : R) * (k.choose m : R) * ((n - k).choose t : R) *
        (I : R) ^ (k - m) * carlitzDegBernoulli lam m *
        MvPolynomial.eval (fun j : Fin r ↦ (S : R) ^ ((j : ℕ) + 1) * l j)
          (degHermitePoly r lam (k - m)) *
        (degFallingFactorial (S : R) lam t - if t = 0 then 1 else 0) *
        (∑ a ∈ range I, degFallingFactorial ((S * a : ℕ) : R) lam (n - k - t)) =
    ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1), ∑ t ∈ range (n - k + 1),
      (n.choose k : R) * (k.choose m : R) * ((n - k).choose t : R) *
        (S : R) ^ (k - m) * carlitzDegBernoulli lam m *
        MvPolynomial.eval (fun j : Fin r ↦ (I : R) ^ ((j : ℕ) + 1) * l j)
          (degHermitePoly r lam (k - m)) *
        (degFallingFactorial (I : R) lam t - if t = 0 then 1 else 0) *
        (∑ a ∈ range S, degFallingFactorial ((I * a : ℕ) : R) lam (n - k - t)) := by
  let hS_gen : R⟦X⟧ := PowerSeries.map
    (MvPolynomial.eval (fun j : Fin r ↦ (S : R) ^ ((j : ℕ) + 1) * l j))
    (degHermiteGenSeries r lam)
  let hI_gen : R⟦X⟧ := PowerSeries.map
    (MvPolynomial.eval (fun j : Fin r ↦ (I : R) ^ ((j : ℕ) + 1) * l j))
    (degHermiteGenSeries r lam)
  have hgen : (carlitzDegBernoulliSeries lam * PowerSeries.rescale (I : R) hS_gen) *
      ((carlitzDegExpSeries lam ^ S - 1) *
        ∑ a ∈ range I, carlitzDegExpSeries lam ^ (S * a)) =
      (carlitzDegBernoulliSeries lam * PowerSeries.rescale (S : R) hI_gen) *
      ((carlitzDegExpSeries lam ^ I - 1) *
        ∑ a ∈ range S, carlitzDegExpSeries lam ^ (I * a)) := by
    calc
      (carlitzDegBernoulliSeries lam * PowerSeries.rescale (I : R) hS_gen) *
          ((carlitzDegExpSeries lam ^ S - 1) *
            ∑ a ∈ range I, carlitzDegExpSeries lam ^ (S * a))
          = ((carlitzDegExpSeries lam ^ S - 1) * carlitzBernoulliFactor lam I S) *
              PowerSeries.rescale (I : R) hS_gen := by
            dsimp only [carlitzBernoulliFactor]; ring
      _ = ((carlitzDegExpSeries lam ^ I - 1) * carlitzBernoulliFactor lam S I) *
            PowerSeries.rescale (S : R) hI_gen := by
            rw [carlitzBernoulliFactor_symm lam I S,
              rescale_map_eval_degHermiteGenSeries_symm r lam l (S : R) (I : R)]
      _ = (carlitzDegBernoulliSeries lam * PowerSeries.rescale (S : R) hI_gen) *
          ((carlitzDegExpSeries lam ^ I - 1) *
            ∑ a ∈ range S, carlitzDegExpSeries lam ^ (I * a)) := by
            dsimp only [carlitzBernoulliFactor]; ring
  have happ := congrArg (fun f ↦ appellCoeff f n) hgen
  simp only [appellCoeff_mul_three_eq_sum_choose, appellCoeff_rescale] at happ
  have hcoeff_h : ∀ (u : Fin r → R) (q : ℕ),
      appellCoeff (PowerSeries.map (MvPolynomial.eval u) (degHermiteGenSeries r lam)) q =
        MvPolynomial.eval u (degHermitePoly r lam q) := by
    intro u q
    rw [appellCoeff_def, degHermitePoly_def, PowerSeries.coeff_map, map_mul, map_natCast]
  have hcoeff_third : ∀ (p q d : ℕ),
      appellCoeff ((carlitzDegExpSeries lam ^ q - 1) *
        ∑ a ∈ range p, carlitzDegExpSeries lam ^ (q * a)) d =
        ∑ t ∈ range (d + 1), (d.choose t : R) *
          (degFallingFactorial (q : R) lam t - if t = 0 then 1 else 0) *
          (∑ a ∈ range p, degFallingFactorial ((q * a : ℕ) : R) lam (d - t)) := by
    intro p q d
    rw [appellCoeff_mul_eq_sum_choose]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [appellCoeff_def, appellCoeff_def, map_sum, map_sub, carlitzDegExpSeries_pow, coeff_mk,
      PowerSeries.coeff_one]
    have hfact1 : (t.factorial : R) * algebraMap ℚ R ((t.factorial : ℚ)⁻¹) = 1 := by
      have hq : (t.factorial : ℚ) * ((t.factorial : ℚ)⁻¹) = 1 :=
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t))
      calc
        (t.factorial : R) * algebraMap ℚ R ((t.factorial : ℚ)⁻¹)
            = algebraMap ℚ R ((t.factorial : ℚ) * ((t.factorial : ℚ)⁻¹)) := by simp
        _ = 1 := by rw [hq, map_one]
    have hfact2 : ((d - t).factorial : R) * algebraMap ℚ R (((d - t).factorial : ℚ)⁻¹) = 1 := by
      have hq : ((d - t).factorial : ℚ) * (((d - t).factorial : ℚ)⁻¹) = 1 :=
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - t)))
      calc
        ((d - t).factorial : R) * algebraMap ℚ R (((d - t).factorial : ℚ)⁻¹)
            = algebraMap ℚ R (((d - t).factorial : ℚ) * (((d - t).factorial : ℚ)⁻¹)) := by simp
        _ = 1 := by rw [hq, map_one]
    have hsub1 : (t.factorial : R) *
        (algebraMap ℚ R ((t.factorial : ℚ)⁻¹) * degFallingFactorial (q : R) lam t -
          if t = 0 then 1 else 0) =
        degFallingFactorial (q : R) lam t - if t = 0 then 1 else 0 := by
      rw [mul_sub, ← mul_assoc, hfact1, one_mul]
      split_ifs with ht
      · subst ht; simp
      · simp
    rw [hsub1,
      Finset.mul_sum (range p)
        (fun x : ℕ ↦ PowerSeries.coeff (d - t) (carlitzDegExpSeries lam ^ (q * x)))
        ((d - t).factorial : R)]
    congr 1
    refine Finset.sum_congr (M := R) rfl fun a _ ↦ ?_
    rw [carlitzDegExpSeries_pow, coeff_mk]
    calc
      ((d - t).factorial : R) *
          (algebraMap ℚ R (((d - t).factorial : ℚ)⁻¹) *
            degFallingFactorial ((q * a : ℕ) : R) lam (d - t))
          = (((d - t).factorial : R) * algebraMap ℚ R (((d - t).factorial : ℚ)⁻¹)) *
              degFallingFactorial ((q * a : ℕ) : R) lam (d - t) := by ring
      _ = degFallingFactorial ((q * a : ℕ) : R) lam (d - t) := by rw [hfact2, one_mul]
  have hside : ∀ p q : ℕ,
      (∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1), ∑ t ∈ range (n - k + 1),
        (n.choose k : R) * (k.choose m : R) * ((n - k).choose t : R) *
          (p : R) ^ (k - m) * carlitzDegBernoulli lam m *
          MvPolynomial.eval (fun j : Fin r ↦ (q : R) ^ ((j : ℕ) + 1) * l j)
            (degHermitePoly r lam (k - m)) *
          (degFallingFactorial (q : R) lam t - if t = 0 then 1 else 0) *
          (∑ a ∈ range p, degFallingFactorial ((q * a : ℕ) : R) lam (n - k - t))) =
      ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1),
        (n.choose k : R) * (k.choose m : R) *
          appellCoeff (carlitzDegBernoulliSeries lam) m *
          ((p : R) ^ (k - m) * appellCoeff (PowerSeries.map
            (MvPolynomial.eval (fun j : Fin r ↦ (q : R) ^ ((j : ℕ) + 1) * l j))
            (degHermiteGenSeries r lam)) (k - m)) *
          appellCoeff ((carlitzDegExpSeries lam ^ q - 1) *
            ∑ a ∈ range p, carlitzDegExpSeries lam ^ (q * a)) (n - k) := by
    intro p q
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun m _ ↦ ?_
    rw [hcoeff_h, hcoeff_third, ← carlitzDegBernoulli_def, mul_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    ring
  rw [hside I S, hside S I]
  exact happ

end BernoulliSymmetry

/-! ### Counterexamples to the Un-repaired Statements in Section 3 -/

section Counterexamples

/-- Counterexample to the un-repaired Theorems 3.1 and 3.3 (`\label{3.1.1.1}` and
`\label{3.1.1.6}`): for the Bernoulli Appell series `A(\xi) = \frac{\xi}{e^\xi - 1}`
(`\mathbb{A}_1 = -1/2`), `r = 1`, `\kappa = 1`, `n = 1`, `\mathcal{I} = 2`, `\mathcal{S} = 3`,
and `l_1 = 0`, we have `2^1 {}_{\mathbb{H}}\mathbb{A}^{[1]}_1(0; 1) = -1 \ne -3/2 =
3^1 {}_{\mathbb{H}}\mathbb{A}^{[1]}_1(0; 1)`. -/
theorem counterexample_thm3_1_unrepaired :
    (2 : ℝ) ^ 1 *
        realDmhapEval (bernoulliPowerSeries ℝ) 1 1 1 (fun _ : Fin 1 ↦ 0) ≠
      (3 : ℝ) ^ 1 *
        realDmhapEval (bernoulliPowerSeries ℝ) 1 1 1 (fun _ : Fin 1 ↦ 0) := by
  have heval : realDmhapEval (bernoulliPowerSeries ℝ) 1 1 1 (fun _ : Fin 1 ↦ 0) =
      -(1 / 2 : ℝ) := by
    rw [realDmhapEval_def, dmhapEval_eq_sum_appellCoeff, sum_range_succ, sum_range_one]
    have hH0 : MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : ℝ))
        (degHermitePoly 1 (degLogScale 1) 0) = 1 := by
      rw [degHermitePoly_def, map_mul, map_natCast, ← PowerSeries.coeff_map,
        degHermiteGenSeries_def, Fin.prod_univ_one, coeff_eval_degHermiteFactor]
      simp
    have hH1 : MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : ℝ))
        (degHermitePoly 1 (degLogScale 1) 1) = 0 := by
      rw [degHermitePoly_def, map_mul, map_natCast, ← PowerSeries.coeff_map,
        degHermiteGenSeries_def, Fin.prod_univ_one, coeff_eval_degHermiteFactor]
      simp
    have hA1 : appellCoeff (bernoulliPowerSeries ℝ) 1 = -(1 / 2 : ℝ) := by
      rw [appellCoeff_def, bernoulliPowerSeries, coeff_mk]
      norm_num [bernoulli_one]
    rw [hH0, hH1, hA1]
    norm_num
  rw [heval]
  norm_num

/-- Counterexample to the un-repaired Theorem 3.2 (`\label{3.1.1.5}`): even for `A = 1`, `r = 1`,
`\kappa = 1`, `l_1 = 0`, `n = 1`, `\mathcal{I} = 2`, `\mathcal{S} = 3`, omitting the
`\mathcal{B}_m(\kappa)` factor yields `15` on the left-hand side versus `14` on the
right-hand side. -/
theorem counterexample_thm3_2_unrepaired :
    (∑ k ∈ range 2, ∑ m ∈ range (k + 1),
      ((1 : ℕ).choose k : ℝ) * (k.choose m : ℝ) * (2 : ℝ) ^ k * (3 : ℝ) ^ (2 - k) *
        realDmhapEval 1 1 1 (k - m) (fun _ : Fin 1 ↦ 0) *
        degFallingFactorial ((2 - 1 : ℕ) : ℝ) 1 (1 - k)) ≠
    (∑ k ∈ range 2, ∑ m ∈ range (k + 1),
      ((1 : ℕ).choose k : ℝ) * (k.choose m : ℝ) * (3 : ℝ) ^ k * (2 : ℝ) ^ (2 - k) *
        realDmhapEval 1 1 1 (k - m) (fun _ : Fin 1 ↦ 0) *
        degFallingFactorial ((3 - 1 : ℕ) : ℝ) 1 (1 - k)) := by
  have hd0 : realDmhapEval 1 1 1 0 (fun _ : Fin 1 ↦ 0) = 1 := by
    rw [realDmhapEval_def, dmhapEval_eq_sum_appellCoeff, sum_range_succ, sum_range_zero]
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, appellCoeff_zero,
      PowerSeries.constantCoeff_one, Nat.sub_zero]
    rw [degHermitePoly_def, map_mul, map_natCast, ← PowerSeries.coeff_map,
      degHermiteGenSeries_def, Fin.prod_univ_one, coeff_eval_degHermiteFactor]
    simp
  have hd1 : realDmhapEval 1 1 1 1 (fun _ : Fin 1 ↦ 0) = 0 := by
    rw [realDmhapEval_def, dmhapEval_eq_sum_appellCoeff, sum_range_succ, sum_range_one]
    have hH1 : MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : ℝ))
        (degHermitePoly 1 (degLogScale 1) 1) = 0 := by
      rw [degHermitePoly_def, map_mul, map_natCast, ← PowerSeries.coeff_map,
        degHermiteGenSeries_def, Fin.prod_univ_one, coeff_eval_degHermiteFactor]
      simp
    have hA1 : appellCoeff (1 : ℝ⟦X⟧) 1 = 0 := by simp [appellCoeff_def]
    rw [hH1, hA1]
    norm_num
  have hsum2 : ∀ f : ℕ → ℝ, ∑ k ∈ range 2, f k = f 0 + f 1 := fun f ↦ by
    rw [sum_range_succ, sum_range_one]
  have hsum1 : ∀ f : ℕ → ℝ, ∑ k ∈ range 1, f k = f 0 := fun f ↦ sum_range_one f
  simp only [hsum2, hsum1, Nat.sub_self, Nat.sub_zero, hd0, hd1,
    degFallingFactorial_zero_deg, degFallingFactorial_one_deg]
  norm_num

/-- Counterexample to the un-repaired Theorem 3.4 (`\label{3.1.1.9}`): for `A = 1`, `r = 1`,
`\kappa = 1`, `l_1 = 0`, `n = 1`, `\mathcal{I} = 2`, `\mathcal{S} = 3`, placing the outer
Bernoulli number `\mathcal{B}_1(1) = -1/2` outside the inner `m`-sum yields `-21/2` on the
left-hand side versus `-15` on the right-hand side. -/
theorem counterexample_thm3_4_unrepaired :
    (∑ k ∈ range 2, ∑ m ∈ range (k + 1),
      ((1 : ℕ).choose k : ℝ) * (k.choose m : ℝ) * (2 : ℝ) ^ k * (3 : ℝ) ^ (2 - k) *
        degBernoulliNumber (1 : ℝ) 1 *
        realDmhapEval 1 1 1 (k - m) (fun _ : Fin 1 ↦ 0) *
        degPowerSumPoly (2 - 1) 1 (1 - k)) ≠
    (∑ k ∈ range 2, ∑ m ∈ range (k + 1),
      ((1 : ℕ).choose k : ℝ) * (k.choose m : ℝ) * (3 : ℝ) ^ k * (2 : ℝ) ^ (2 - k) *
        degBernoulliNumber (1 : ℝ) 1 *
        realDmhapEval 1 1 1 (k - m) (fun _ : Fin 1 ↦ 0) *
        degPowerSumPoly (3 - 1) 1 (1 - k)) := by
  have hd0 : realDmhapEval 1 1 1 0 (fun _ : Fin 1 ↦ 0) = 1 := by
    rw [realDmhapEval_def, dmhapEval_eq_sum_appellCoeff, sum_range_succ, sum_range_zero]
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, appellCoeff_zero,
      PowerSeries.constantCoeff_one, Nat.sub_zero]
    rw [degHermitePoly_def, map_mul, map_natCast, ← PowerSeries.coeff_map,
      degHermiteGenSeries_def, Fin.prod_univ_one, coeff_eval_degHermiteFactor]
    simp
  have hd1 : realDmhapEval 1 1 1 1 (fun _ : Fin 1 ↦ 0) = 0 := by
    rw [realDmhapEval_def, dmhapEval_eq_sum_appellCoeff, sum_range_succ, sum_range_one]
    have hH1 : MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : ℝ))
        (degHermitePoly 1 (degLogScale 1) 1) = 0 := by
      rw [degHermitePoly_def, map_mul, map_natCast, ← PowerSeries.coeff_map,
        degHermiteGenSeries_def, Fin.prod_univ_one, coeff_eval_degHermiteFactor]
      simp
    have hA1 : appellCoeff (1 : ℝ⟦X⟧) 1 = 0 := by simp [appellCoeff_def]
    rw [hH1, hA1]
    norm_num
  have hB1 : degBernoulliNumber (1 : ℝ) 1 = -(1 / 2 : ℝ) := by
    rw [degBernoulliNumber_one, bernoulli_one]
    norm_num
  have hsum2 : ∀ f : ℕ → ℝ, ∑ k ∈ range 2, f k = f 0 + f 1 := fun f ↦ by
    rw [sum_range_succ, sum_range_one]
  have hsum1 : ∀ f : ℕ → ℝ, ∑ k ∈ range 1, f k = f 0 := fun f ↦ sum_range_one f
  simp only [hsum2, hsum1, Nat.sub_self, Nat.sub_zero, hd0, hd1, hB1,
    degPowerSumPoly_def, degFallingFactorial_zero_deg, degFallingFactorial_one_deg]
  norm_num

end Counterexamples

end Papers.arxiv_2412_18612
