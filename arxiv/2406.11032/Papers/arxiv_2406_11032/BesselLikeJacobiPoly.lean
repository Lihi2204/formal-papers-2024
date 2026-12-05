module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Dyachenko, Carlos M. da Fonseca, and Mikhail Tyaglov, "$a$-potent Schwarz matrices and
Bessel-like Jacobi polynomials", arXiv:2406.11032, https://arxiv.org/abs/2406.11032. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_11032/README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Papers.arxiv_2406_11032.SchwarzMatrix
public import Papers.arxiv_2406_11032.MomentsAndSeries
public import Papers.arxiv_2406_11032.BesselPolynomials

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Bessel-Like Jacobi Polynomials: Recurrences, Hypergeometric Formula, Stability, and Bessel Limit

Formalization of Sections 3.1, 3.3 (`\label{section:Bessel}`,
asymptotic convergence for `a = -1 / n`), and 3.4 (`\label{section:Zeroes}`, scaling laws) of
Alexander Dyachenko, Carlos M. da Fonseca, and Mikhail Tyaglov, *$a$-potent Schwarz matrices and
Bessel-like Jacobi polynomials* (`arXiv:2406.11032`):

1. **Three-term recurrence and algebraic properties** (`\eqref{orthogonal.polynomials}`):
   `besselLikeCoeff`, `besselLikePoly` (`P_k(z)`), `_def`, `@[simp, grind =]` recurrences,
   `besselLikePoly_eq_schwarzRecPoly`, `monic_besselLikePoly`, `natDegree_besselLikePoly`,
   `besselLikePoly_ne_zero`, and `map_besselLikePoly`.
2. **Scaling laws** (`\eqref{P.with.different.a}` & Section 3.4 lines 1515–1517, 1567–1569):
   `eval_besselLikePoly_scale`, `eval_besselLikePoly_mul_eq_pow_mul`,
   `inv_pow_mul_eval_besselLikePoly_mul`, `eval_besselLikePoly_neg_mul_eq_pow_mul`, and
   `eval_besselLikePoly_div_eq`.
3. **Jacobi polynomial, hypergeometric, ODE, and Rodrigues identities** (Section 3.1 lines
   928–974): `monicJacobiNegSelf`, `monicJacobiNegSelf_add_two`,
   `besselLikePoly_one_eq_monicJacobiNegSelf`, `besselLikePoly_one_eq_jacobiPoly_comp_neg_X`,
   `besselLikePoly_one_self`, `besselLikePoly_self`,
   `eval_besselLikePoly_one_eq_ordinaryHypergeometric`, `besselLikePoly_one_ode`,
   `rodrigues_besselLikePoly_one`, `eval_besselLikePoly_one_rodrigues`, and
   `rodrigues_paper_discrepancy`.
4. **Auxiliary polynomials and half-plane root localization**
   (`\eqref{orthogonal.polynomials.aux1}`, `\eqref{orthogonal.polynomials.aux2}`, lines 984–1022):
   `besselLikeAuxF`, `besselLikeAuxG`, `besselLikePoly_one_eq_sub`, `two_mul_besselLikeAuxF`,
   `re_lt_zero_of_eval_besselLikePoly_neg_one_eq_zero`, and
   `re_div_pos_of_eval_besselLikePoly_eq_zero`.
5. **Bessel approximation as `n → ∞` for `a = -1 / n`** (Section 3.3 lines 1435–1490):
   `tendsto_coeff_besselLikePoly_neg_inv`, `tendsto_coeff_besselLikePoly_neg_inv_complex`,
   `tendstoUniformlyOn_eval_besselLikePoly_neg_inv`, and `tendsto_momentS_neg_inv`.

## Formalization Notes
* In Section 3.1 (`\label{sect:P_k.basic.properties}`, line 967 of
  `DyachFonsTyagl_SchwarzMatrices.tex`), the Rodrigues formula writes `(1 - z) ^ {n - k}` inside
  `d^k / dz^k [(1 - z) ^ {n - k} (1 + z) ^ {n + k}]`. Because `\alpha = -n` gives
  `\alpha + k = k - n`, the factor should be `(1 - z) ^ {k - n}`
  (`eval_besselLikePoly_one_rodrigues` and `rodrigues_besselLikePoly_one`); at `n = 2, k = 1`, the
  expression with `(1 - z) ^ {n - k}` evaluates at `z = 0` to `-1` instead of `-2`
  (`rodrigues_paper_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_2406_11032

noncomputable section

open Finset Filter Matrix Polynomial
open scoped Matrix Nat Polynomial Topology

/-! ### 1. Bessel-Like Jacobi Polynomials: Three-Term Recurrence and Basic Properties -/

section BasicProperties

/-- Schwarz recurrence parameter sequence `b_0 = -a * n` and
`b_{j + 1} = a ^ 2 * (n ^ 2 - (j + 1) ^ 2) / (4 * (j + 1) ^ 2 - 1)` for `besselLikePoly`. -/
def besselLikeCoeff {K : Type*} [Field K] (a : K) (n : ℕ) : ℕ → K
  | 0 => -a * (n : K)
  | j + 1 =>
      a ^ 2 * ((n : K) ^ 2 - ((j + 1 : ℕ) : K) ^ 2) /
        (4 * ((j + 1 : ℕ) : K) ^ 2 - 1)

/-- The `k`-th Bessel-like Jacobi polynomial `P_k(z)` (`\eqref{orthogonal.polynomials}`) attached to
parameters `a : K` and `n : ℕ`: `P_0 = 1`, `P_1 = X - C (a * n)`, and
`P_{k + 2} = X * P_{k + 1} + C (a ^ 2 * (n ^ 2 - (k + 1) ^ 2) / (4 * (k + 1) ^ 2 - 1)) * P_k`. -/
def besselLikePoly {K : Type*} [Field K] (a : K) (n : ℕ) : ℕ → K[X]
  | 0 => 1
  | 1 => X - C (a * (n : K))
  | k + 2 =>
      X * besselLikePoly a n (k + 1) +
        C (a ^ 2 * ((n : K) ^ 2 - ((k + 1 : ℕ) : K) ^ 2) /
          (4 * ((k + 1 : ℕ) : K) ^ 2 - 1)) * besselLikePoly a n k

variable {K : Type*} [Field K]

/-- Definitional unfolding equation for `besselLikePoly`. -/
theorem besselLikePoly_def (a : K) (n k : ℕ) :
    besselLikePoly a n k = match k with
      | 0 => 1
      | 1 => X - C (a * (n : K))
      | m + 2 =>
          X * besselLikePoly a n (m + 1) +
            C (a ^ 2 * ((n : K) ^ 2 - ((m + 1 : ℕ) : K) ^ 2) /
              (4 * ((m + 1 : ℕ) : K) ^ 2 - 1)) * besselLikePoly a n m := by
  cases k with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Base case `P_0 = 1`. -/
@[simp, grind =] theorem besselLikePoly_zero (a : K) (n : ℕ) : besselLikePoly a n 0 = 1 := rfl

/-- Base case `P_1 = X - C (a * n)`. -/
@[simp, grind =] theorem besselLikePoly_one (a : K) (n : ℕ) :
    besselLikePoly a n 1 = X - C (a * (n : K)) := rfl

/-- Three-term recurrence `\eqref{orthogonal.polynomials}` at `k + 2`. -/
@[simp, grind =] theorem besselLikePoly_add_two (a : K) (n k : ℕ) :
    besselLikePoly a n (k + 2) =
      X * besselLikePoly a n (k + 1) +
        C (a ^ 2 * ((n : K) ^ 2 - ((k + 1 : ℕ) : K) ^ 2) /
          (4 * ((k + 1 : ℕ) : K) ^ 2 - 1)) * besselLikePoly a n k := rfl

/-- Identification of `besselLikePoly a n k` with `schwarzRecPoly`. -/
theorem besselLikePoly_eq_schwarzRecPoly (a : K) (n k : ℕ) :
    besselLikePoly a n k = schwarzRecPoly (besselLikeCoeff a n) k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one =>
    rw [besselLikePoly_one, schwarzRecPoly_one, besselLikeCoeff, sub_eq_add_neg, neg_mul, map_neg]
  | more m ih0 ih1 => rw [besselLikePoly_add_two, schwarzRecPoly_add_two, ih0, ih1]; rfl

/-- Every `besselLikePoly a n k` is monic. -/
theorem monic_besselLikePoly (a : K) (n k : ℕ) : (besselLikePoly a n k).Monic := by
  rw [besselLikePoly_eq_schwarzRecPoly]; exact monic_schwarzRecPoly _ k

/-- Every `besselLikePoly a n k` has degree `k`. -/
@[simp, grind =] theorem natDegree_besselLikePoly (a : K) (n k : ℕ) :
    (besselLikePoly a n k).natDegree = k := by
  rw [besselLikePoly_eq_schwarzRecPoly]; exact natDegree_schwarzRecPoly _ k

/-- Every `besselLikePoly a n k` is nonzero. -/
@[simp] theorem besselLikePoly_ne_zero (a : K) (n k : ℕ) : besselLikePoly a n k ≠ 0 :=
  (monic_besselLikePoly a n k).ne_zero

/-- Ring-homomorphism naturality of `besselLikePoly` under `Polynomial.map`. -/
@[simp, grind =] theorem map_besselLikePoly {L : Type*} [Field L] (f : K →+* L) (a : K) (n k : ℕ) :
    (besselLikePoly a n k).map f = besselLikePoly (f a) n k := by
  rw [besselLikePoly_eq_schwarzRecPoly, besselLikePoly_eq_schwarzRecPoly, map_schwarzRecPoly]
  congr 1; ext i; cases i <;> simp [besselLikeCoeff, map_ofNat]

end BasicProperties

/-! ### 2. Scaling Laws -/

section Scaling

variable {K : Type*} [Field K]

/-- General parameter-argument scaling identity:
`(besselLikePoly (c * a) n k).eval (c * z) = c ^ k * (besselLikePoly a n k).eval z`. -/
theorem eval_besselLikePoly_scale (c a : K) (n k : ℕ) (z : K) :
    (besselLikePoly (c * a) n k).eval (c * z) = c ^ k * (besselLikePoly a n k).eval z := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp only [besselLikePoly_one, eval_sub, eval_X, eval_C, pow_one]; ring
  | more m ih0 ih1 =>
    simp only [besselLikePoly_add_two, eval_add, eval_mul, eval_X, eval_C, ih0, ih1]
    rw [show (c * a) ^ 2 * ((n : K) ^ 2 - ((m + 1 : ℕ) : K) ^ 2) /
      (4 * ((m + 1 : ℕ) : K) ^ 2 - 1) = c ^ 2 * (a ^ 2 * (((n : K) ^ 2 -
        ((m + 1 : ℕ) : K) ^ 2) / (4 * ((m + 1 : ℕ) : K) ^ 2 - 1))) by ring,
      pow_succ' c (m + 1), pow_succ' c m]; ring

/-- Scaling law `\eqref{P.with.different.a}` in cleared form:
`(besselLikePoly a n k).eval (a * z) = a ^ k * (besselLikePoly (1 : K) n k).eval z`. -/
theorem eval_besselLikePoly_mul_eq_pow_mul (a : K) (n k : ℕ) (z : K) :
    (besselLikePoly a n k).eval (a * z) = a ^ k * (besselLikePoly (1 : K) n k).eval z := by
  simpa using eval_besselLikePoly_scale a (1 : K) n k z

/-- Scaling law `\eqref{P.with.different.a}` for `a ≠ 0`:
`a⁻¹ ^ k * (besselLikePoly a n k).eval (a * z) = (besselLikePoly (1 : K) n k).eval z`. -/
theorem inv_pow_mul_eval_besselLikePoly_mul {a : K} (ha : a ≠ 0) (n k : ℕ) (z : K) :
    a⁻¹ ^ k * (besselLikePoly a n k).eval (a * z) = (besselLikePoly (1 : K) n k).eval z := by
  rw [eval_besselLikePoly_mul_eq_pow_mul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow,
    one_mul]

/-- Negative scaling law (Section 3.4, line 1517): for `a ≠ 0`,
`(-a)⁻¹ ^ k * (besselLikePoly a n k).eval (-a * z) = (besselLikePoly (-1 : K) n k).eval z`. -/
theorem eval_besselLikePoly_neg_mul_eq_pow_mul {a : K} (ha : a ≠ 0) (n k : ℕ) (z : K) :
    (-a)⁻¹ ^ k * (besselLikePoly a n k).eval (-a * z) = (besselLikePoly (-1 : K) n k).eval z := by
  have h1 : (besselLikePoly a n k).eval (-a * z) = a ^ k * (besselLikePoly (1 : K) n k).eval (-z) :=
    by rw [show -a * z = a * (-z) by ring, eval_besselLikePoly_mul_eq_pow_mul]
  have h2 : (besselLikePoly (-1 : K) n k).eval z =
      (-1 : K) ^ k * (besselLikePoly (1 : K) n k).eval (-z) := by
    conv_lhs => rw [show z = (-1 : K) * (-z) by ring]
    rw [eval_besselLikePoly_mul_eq_pow_mul]
  rw [h1, h2, ← mul_assoc, ← mul_pow,
    show (-a)⁻¹ * a = (-1 : K) by rw [inv_mul_eq_iff_eq_mul₀ (neg_ne_zero.mpr ha)]; ring]

/-- Rescaling law for `a = -1 / n` vs `a = -k / n` (Section 3.4, lines 1567–1569):
for `(k : K) ≠ 0`, `((k : K) ^ k) * (besselLikePoly (-(1 / (n : K))) n k).eval (z / (k : K)) =`
`(besselLikePoly (-((k : K) / (n : K))) n k).eval z`. -/
theorem eval_besselLikePoly_div_eq (n : ℕ) {k : ℕ} (hk : (k : K) ≠ 0) (z : K) :
    ((k : K) ^ k) * (besselLikePoly (-(1 / (n : K))) n k).eval (z / (k : K)) =
      (besselLikePoly (-((k : K) / (n : K))) n k).eval z := by
  have h := eval_besselLikePoly_scale (k : K) (-(1 / (n : K))) n k (z / (k : K))
  rw [show (k : K) * -(1 / (n : K)) = -((k : K) / (n : K)) by ring, mul_div_cancel₀ z hk] at h
  exact h.symm

end Scaling

/-! ### 3. Monic Jacobi Polynomials, Hypergeometric Formula, Jacobi ODE, and Rodrigues Formula -/

section JacobiAndHypergeometric

/-- The `k`-th monic Jacobi polynomial `\widehat{P}_k^{(-n, n)}(z) =`
`(2^k / \binom{2k}{k}) P_k^{(-n, n)}(z)`. -/
def monicJacobiNegSelf (K : Type*) [Field K] [CharZero K] (n k : ℕ) : K[X] :=
  C ((2 : K) ^ k / ((2 * k).choose k : K)) * Polynomial.jacobiPoly K (-(n : K)) (n : K) k

/-- Definitional unfolding of `monicJacobiNegSelf`. -/
theorem monicJacobiNegSelf_def (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    monicJacobiNegSelf K n k =
      C ((2 : K) ^ k / ((2 * k).choose k : K)) * Polynomial.jacobiPoly K (-(n : K)) (n : K) k :=
  rfl

/-- Base case `\widehat{P}_0^{(-n, n)} = 1`. -/
@[simp, grind =] theorem monicJacobiNegSelf_zero (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    monicJacobiNegSelf K n 0 = 1 := by simp [monicJacobiNegSelf_def]

/-- Base case `\widehat{P}_1^{(-n, n)} = X - C n`. -/
@[simp, grind =] theorem monicJacobiNegSelf_one (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    monicJacobiNegSelf K n 1 = X - C (n : K) := by
  simp only [monicJacobiNegSelf_def, Polynomial.jacobiPoly_one, pow_one, Nat.mul_one,
    Nat.choose_succ_self_right, sub_eq_add_neg]
  rw [show (2 : K) / ((1 + 1 : ℕ) : K) = 1 by push_cast; norm_num,
    show (-(n : K) + (n : K) + 2) / 2 = 1 by ring,
    show (-(n : K) + -(n : K)) / 2 = -(n : K) by ring, map_one, one_mul, one_mul, map_neg]

private def jacobiSubOneCoeff (K : Type*) [Field K] [CharZero K] (n k j : ℕ) : K :=
  ((2 : K) ^ (k - j) / ((2 * k).choose k : K)) *
    Ring.choose ((k : K) - (n : K)) (k - j) * ((k + j).choose j : K)

private lemma monicJacobiNegSelf_eq_sum_sub_one (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    monicJacobiNegSelf K n k =
      ∑ j ∈ Finset.range (k + 1), C (jacobiSubOneCoeff K n k j) * (X - 1) ^ j := by
  rw [monicJacobiNegSelf_def, Polynomial.jacobiPoly_eq_sum_sub_one, mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show -(n : K) + (k : K) = (k : K) - (n : K) by ring,
    show (k : K) + -(n : K) + (n : K) + (j : K) = ((k + j : ℕ) : K) by push_cast; ring,
    Ring.choose_natCast, mul_pow, ← map_pow, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  congr 2
  have h2pow : (2 : K) ^ k * (2⁻¹ : K) ^ j = (2 : K) ^ (k - j) := by
    rw [← Nat.add_sub_of_le hjk, pow_add, inv_pow, Nat.add_sub_cancel_left]
    field_simp [pow_ne_zero j (two_ne_zero (α := K))]
  dsimp only [jacobiSubOneCoeff]
  calc (2 : K) ^ k / ((2 * k).choose k : K) *
        (Ring.choose ((k : K) - (n : K)) (k - j) * ((k + j).choose j : K)) * (2⁻¹ : K) ^ j
      = ((2 : K) ^ k * (2⁻¹ : K) ^ j) / ((2 * k).choose k : K) *
          Ring.choose ((k : K) - (n : K)) (k - j) * ((k + j).choose j : K) := by ring
    _ = _ := by rw [h2pow]

private lemma two_mul_choose_ne_zero (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    ((2 * k).choose k : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'

private lemma central_binom_succ_eq (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    ((2 * (m + 1)).choose (m + 1) : K) =
      2 * (2 * (m : K) + 1) / ((m + 1 : ℕ) : K) * ((2 * m).choose m : K) := by
  have hnat : (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
    have h1 : (2 * (m + 1)).choose (m + 1) =
        (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ]
    have h2 : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
      simpa [show 2 * m + 1 - (m + 1) = m by omega] using
        Nat.choose_symm (show m + 1 ≤ 2 * m + 1 by omega)
    have h3 : (m + 1) * (2 * m + 1).choose m = (2 * m + 1) * (2 * m).choose m := by
      have hs := Nat.choose_succ_right_eq (2 * m) m
      rw [show 2 * m - m = m by omega, mul_comm] at hs
      have hss := Nat.choose_succ_succ (2 * m) m
      change (2 * m + 1).choose (m + 1) = (2 * m).choose m + (2 * m).choose (m + 1) at hss
      nlinarith
    nlinarith
  have hcast : (((m + 1) * (2 * (m + 1)).choose (m + 1) : ℕ) : K) =
      (((2 * (2 * m + 1) * (2 * m).choose m : ℕ) : K)) := congrArg Nat.cast hnat
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hcast ⊢
  rw [div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast (by omega : m + 1 ≠ 0)), mul_comm]
  exact hcast

private lemma choose_add_succ_left_eq (K : Type*) [Field K] [CharZero K] (a b : ℕ) (hb : b ≤ a) :
    ((a + 1).choose b : K) = ((a + 1 : ℕ) : K) / ((a + 1 - b : ℕ) : K) * (a.choose b : K) := by
  have hnat : (a + 1 - b) * (a + 1).choose b = (a + 1) * a.choose b := by
    cases b with
    | zero => simp
    | succ c =>
      have hss := Nat.choose_succ_succ a c
      change (a + 1).choose (c + 1) = a.choose c + a.choose (c + 1) at hss
      have hsr := Nat.choose_succ_right_eq a c
      have hsub : (a - c) + (c + 1) = a + 1 := by omega
      rw [show a + 1 - (c + 1) = a - c by omega, hss]; nlinarith
  have hcast : (((a + 1 - b) * (a + 1).choose b : ℕ) : K) =
      (((a + 1) * a.choose b : ℕ) : K) := congrArg Nat.cast hnat
  simp only [Nat.cast_mul] at hcast
  rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr (by omega)), mul_comm]
  exact hcast

private lemma ring_choose_sub_succ_eq (K : Type*) [Field K] [CharZero K] (x : K) (m : ℕ) :
    Ring.choose (x + 1) (m + 1) = (x + 1) / ((m + 1 : ℕ) : K) * Ring.choose x m := by
  have h1 := Ring.choose_smul_choose (x + 1) (show 1 ≤ m + 1 by omega)
  rw [Nat.choose_one_right, Nat.add_sub_cancel, Ring.choose_one_right, Nat.cast_one,
    add_sub_cancel_right, nsmul_eq_mul] at h1
  rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr (by omega)), mul_comm]
  exact h1

private lemma ring_choose_sub_succ_right_eq (K : Type*) [Field K] [CharZero K] (x : K) (m : ℕ) :
    Ring.choose x (m + 1) = Ring.choose x m * (x - m) / ((m + 1 : ℕ) : K) := by
  have h1 := Ring.choose_smul_choose x (Nat.le_add_right m 1)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul] at h1
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (by omega)), mul_comm]
  exact h1

private lemma jacobiSubOneCoeff_top (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    jacobiSubOneCoeff K n k k = 1 := by
  simp only [jacobiSubOneCoeff, Nat.sub_self, pow_zero, Ring.choose_zero_right, mul_one]
  rw [show k + k = 2 * k by omega, one_div, inv_mul_cancel₀ (two_mul_choose_ne_zero K k)]

private lemma jacobiSubOneCoeff_zero_rec (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    jacobiSubOneCoeff K n (k + 2) 0 =
      jacobiSubOneCoeff K n (k + 1) 0 +
        (((n : K) ^ 2 - ((k + 1 : ℕ) : K) ^ 2) / (4 * ((k + 1 : ℕ) : K) ^ 2 - 1)) *
          jacobiSubOneCoeff K n k 0 := by
  simp only [jacobiSubOneCoeff, Nat.sub_zero, add_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one]
  have hrc1 := ring_choose_sub_succ_eq K ((k : K) - (n : K)) k
  have hrc2 := ring_choose_sub_succ_eq K (((k + 1 : ℕ) : K) - (n : K)) (k + 1)
  rw [show ((k : K) - (n : K)) + 1 = ((k + 1 : ℕ) : K) - (n : K) by push_cast; ring] at hrc1
  rw [show (((k + 1 : ℕ) : K) - (n : K)) + 1 = ((k + 2 : ℕ) : K) - (n : K) by
    push_cast; ring] at hrc2
  rw [hrc2, hrc1, central_binom_succ_eq K (k + 1), central_binom_succ_eq K k,
    pow_succ (2 : K) (k + 1), pow_succ (2 : K) k]
  push_cast
  rw [show 4 * ((k : K) + 1) ^ 2 - 1 = (2 * (k : K) + 1) * (2 * (k : K) + 3) by ring]
  have hk1 : (k : K) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
  have hk2 : (k : K) + 2 ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
  have h21 : 2 * (k : K) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  have h23 : 2 * (k : K) + 3 ≠ 0 := by exact_mod_cast (by omega : 2 * k + 3 ≠ 0)
  have hprod : 6 + (k : K) * 7 + (k : K) ^ 2 * 2 ≠ 0 := by
    exact_mod_cast (by nlinarith : 6 + k * 7 + k ^ 2 * 2 ≠ 0)
  field_simp [two_mul_choose_ne_zero K k, hk1, hk2, h21, h23]
  ring_nf
  field_simp [hprod]
  ring

private lemma jacobiSubOneCoeff_mid_rec (K : Type*) [Field K] [CharZero K] (n k j : ℕ)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    jacobiSubOneCoeff K n (k + 2) j =
      jacobiSubOneCoeff K n (k + 1) (j - 1) +
        jacobiSubOneCoeff K n (k + 1) j +
        (((n : K) ^ 2 - ((k + 1 : ℕ) : K) ^ 2) / (4 * ((k + 1 : ℕ) : K) ^ 2 - 1)) *
          jacobiSubOneCoeff K n k j := by
  dsimp only [jacobiSubOneCoeff]
  rw [show k + 2 - j = (k - j) + 2 by omega, show k + 1 - (j - 1) = (k - j) + 2 by omega,
    show k + 1 - j = (k - j) + 1 by omega]
  set r := k - j
  have hrc1 := ring_choose_sub_succ_eq K ((k : K) - (n : K)) r
  have hrc2 := ring_choose_sub_succ_eq K (((k + 1 : ℕ) : K) - (n : K)) (r + 1)
  rw [show ((k : K) - (n : K)) + 1 = ((k + 1 : ℕ) : K) - (n : K) by push_cast; ring] at hrc1
  rw [show (((k + 1 : ℕ) : K) - (n : K)) + 1 = ((k + 2 : ℕ) : K) - (n : K) by
    push_cast; ring] at hrc2
  have hrcs := ring_choose_sub_succ_right_eq K (((k + 1 : ℕ) : K) - (n : K)) (r + 1)
  have hcast : ((k + 1 : ℕ) : K) - (n : K) - ((r + 1 : ℕ) : K) = (j : K) - (n : K) := by
    have hnat : ((r + 1 + j : ℕ) : K) = ((k + 1 : ℕ) : K) :=
      congrArg Nat.cast (by omega : r + 1 + j = k + 1)
    push_cast at hnat ⊢; linear_combination -hnat
  rw [hcast] at hrcs
  have e_b1 := choose_add_succ_left_eq K (k + j) j (by omega)
  rw [show k + j + 1 - j = k + 1 by omega, show k + j + 1 = k + 1 + j by omega] at e_b1
  have e_b2 := choose_add_succ_left_eq K (k + 1 + j) j (by omega)
  rw [show k + 1 + j + 1 - j = k + 2 by omega, show k + 1 + j + 1 = k + 2 + j by omega] at e_b2
  have e_bj : ((k + 1 + (j - 1)).choose (j - 1) : K) =
      (j : K) / ((k + 1 : ℕ) : K) * ((k + j).choose j : K) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj1
    rw [show 1 + m - 1 = m by omega]
    have h1 := choose_add_succ_left_eq K (k + m) m (by omega)
    rw [show k + m + 1 - m = k + 1 by omega, show k + m + 1 = k + 1 + m by omega] at h1
    have hnat : (1 + m) * (k + (1 + m)).choose (1 + m) = (k + m + 1) * (k + m).choose m := by
      have hsr := Nat.choose_succ_right_eq (k + m) m
      rw [Nat.add_sub_cancel] at hsr
      have hss : (k + (1 + m)).choose (1 + m) = (k + m).choose m + (k + m).choose (m + 1) := by
        rw [show k + (1 + m) = (k + m) + 1 by omega, show 1 + m = m + 1 by omega,
          Nat.choose_succ_succ]
      rw [hss]; nlinarith
    have hcast' : (((1 + m) * (k + (1 + m)).choose (1 + m) : ℕ) : K) =
        (((k + m + 1) * (k + m).choose m : ℕ) : K) := congrArg Nat.cast hnat
    simp only [Nat.cast_mul, show k + m + 1 = k + 1 + m by omega] at hcast'
    rw [h1, div_mul_eq_mul_div, div_mul_eq_mul_div, hcast']
  rw [hrc2, hrcs, hrc1, central_binom_succ_eq K (k + 1), central_binom_succ_eq K k,
    e_b2, e_b1, e_bj, pow_succ (2 : K) (r + 1), pow_succ (2 : K) r]
  push_cast
  rw [show (k : K) = (r : K) + (j : K) by exact_mod_cast (by omega : k = r + j),
    show 4 * ((r : K) + (j : K) + 1) ^ 2 - 1 =
      (2 * ((r : K) + (j : K)) + 1) * (2 * ((r : K) + (j : K)) + 3) by ring]
  have hr1 : (r : K) + 1 ≠ 0 := by exact_mod_cast (by omega : r + 1 ≠ 0)
  have hr2 : (r : K) + 2 ≠ 0 := by exact_mod_cast (by omega : r + 2 ≠ 0)
  have hrj1 : (r : K) + (j : K) + 1 ≠ 0 := by exact_mod_cast (by omega : r + j + 1 ≠ 0)
  have hrj2 : (r : K) + (j : K) + 2 ≠ 0 := by exact_mod_cast (by omega : r + j + 2 ≠ 0)
  have h2rj1 : 2 * ((r : K) + (j : K)) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * (r + j) + 1 ≠ 0)
  have h2rj3 : 2 * ((r : K) + (j : K)) + 3 ≠ 0 := by exact_mod_cast (by omega : 2 * (r + j) + 3 ≠ 0)
  have hr2' : 2 + (r : K) ≠ 0 := by exact_mod_cast (by omega : 2 + r ≠ 0)
  have hprod : 6 + (r : K) * 7 + (r : K) * (j : K) * 2 + (r : K) ^ 2 * 2 + (j : K) * 4 ≠ 0 := by
    exact_mod_cast (by nlinarith : 6 + r * 7 + r * j * 2 + r ^ 2 * 2 + j * 4 ≠ 0)
  field_simp [two_mul_choose_ne_zero K k, (Nat.cast_ne_zero.mpr (by omega) : (j : K) ≠ 0),
    hr1, hr2, hrj1, hrj2, h2rj1, h2rj3]
  ring_nf
  field_simp [hr2', hprod]
  ring

private lemma jacobiSubOneCoeff_sub_top_rec (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    jacobiSubOneCoeff K n (k + 2) (k + 1) =
      jacobiSubOneCoeff K n (k + 1) k + jacobiSubOneCoeff K n (k + 1) (k + 1) := by
  rw [jacobiSubOneCoeff_top]
  simp only [jacobiSubOneCoeff, show k + 2 - (k + 1) = 1 by omega,
    show k + 1 - k = 1 by omega, pow_one, Ring.choose_one_right]
  have hbin1 := choose_add_succ_left_eq K (2 * k) k (by omega)
  rw [show 2 * k + 1 - k = k + 1 by omega, show 2 * k + 1 = k + 1 + k by omega] at hbin1
  have hbin2 := choose_add_succ_left_eq K (2 * (k + 1)) (k + 1) (by omega)
  rw [show 2 * (k + 1) + 1 - (k + 1) = k + 2 by omega,
    show 2 * (k + 1) + 1 = k + 2 + (k + 1) by omega] at hbin2
  rw [hbin1, hbin2, central_binom_succ_eq K (k + 1), central_binom_succ_eq K k]
  push_cast
  have hk1 : (k : K) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
  have hk2 : (k : K) + 2 ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
  have h21 : 2 * (k : K) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  have h23 : 2 * (k : K) + 3 ≠ 0 := by exact_mod_cast (by omega : 2 * k + 3 ≠ 0)
  have h32 : 3 + (k : K) * 2 ≠ 0 := by exact_mod_cast (by omega : 3 + k * 2 ≠ 0)
  field_simp [two_mul_choose_ne_zero K k, hk1, hk2, h21, h23]
  ring_nf
  field_simp [h32]
  ring

/-- Three-term recurrence for the monic Jacobi polynomials `\widehat{P}_k^{(-n, n)}`
(Section 3.1, lines 937–947). -/
theorem monicJacobiNegSelf_add_two (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    monicJacobiNegSelf K n (k + 2) =
      X * monicJacobiNegSelf K n (k + 1) +
        C (((n : K) ^ 2 - ((k + 1 : ℕ) : K) ^ 2) /
          (4 * ((k + 1 : ℕ) : K) ^ 2 - 1)) * monicJacobiNegSelf K n k := by
  rw [monicJacobiNegSelf_eq_sum_sub_one K n (k + 2),
    monicJacobiNegSelf_eq_sum_sub_one K n (k + 1),
    monicJacobiNegSelf_eq_sum_sub_one K n k]
  set r : K := ((n : K) ^ 2 - ((k + 1 : ℕ) : K) ^ 2) / (4 * ((k + 1 : ℕ) : K) ^ 2 - 1)
  have hX :
      X * ∑ j ∈ Finset.range (k + 2), C (jacobiSubOneCoeff K n (k + 1) j) * (X - 1) ^ j =
        (∑ j ∈ Finset.range (k + 2), C (jacobiSubOneCoeff K n (k + 1) j) * (X - 1) ^ (j + 1)) +
          ∑ j ∈ Finset.range (k + 2), C (jacobiSubOneCoeff K n (k + 1) j) * (X - 1) ^ j := by
    rw [mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsplit : X * (X - 1 : K[X]) ^ j = (X - 1) ^ (j + 1) + (X - 1) ^ j := by
      rw [pow_succ']; ring
    linear_combination C (jacobiSubOneCoeff K n (k + 1) j) * hsplit
  rw [hX, mul_sum]
  simp_rw [← mul_assoc, ← C_mul]
  rw [Finset.sum_range_succ (fun j ↦ C (jacobiSubOneCoeff K n (k + 2) j) * (X - 1) ^ j) (k + 2),
    Finset.sum_range_succ
      (fun j ↦ C (jacobiSubOneCoeff K n (k + 1) j) * (X - 1) ^ (j + 1)) (k + 1),
    Finset.sum_range_succ' (fun j ↦ C (jacobiSubOneCoeff K n (k + 2) j) * (X - 1) ^ j) (k + 1),
    Finset.sum_range_succ' (fun j ↦ C (jacobiSubOneCoeff K n (k + 1) j) * (X - 1) ^ j) (k + 1)]
  simp only [pow_zero, mul_one, jacobiSubOneCoeff_top, map_one, one_mul]
  rw [Finset.sum_range_succ
      (fun j ↦ C (jacobiSubOneCoeff K n (k + 2) (j + 1)) * (X - (1 : K[X])) ^ (j + 1)) k,
    Finset.sum_range_succ
      (fun j ↦ C (jacobiSubOneCoeff K n (k + 1) j) * (X - (1 : K[X])) ^ (j + 1)) k,
    Finset.sum_range_succ
      (fun j ↦ C (jacobiSubOneCoeff K n (k + 1) (j + 1)) * (X - (1 : K[X])) ^ (j + 1)) k,
    Finset.sum_range_succ' (fun j ↦ C (r * jacobiSubOneCoeff K n k j) * (X - 1) ^ j) k]
  simp only [pow_zero, mul_one]
  have hmid :
      (∑ j ∈ Finset.range k,
        C (jacobiSubOneCoeff K n (k + 2) (j + 1)) * (X - 1) ^ (j + 1)) =
      (∑ j ∈ Finset.range k,
        C (jacobiSubOneCoeff K n (k + 1) j) * (X - 1) ^ (j + 1)) +
      (∑ j ∈ Finset.range k,
        C (jacobiSubOneCoeff K n (k + 1) (j + 1)) * (X - 1) ^ (j + 1)) +
      ∑ j ∈ Finset.range k,
        C (r * jacobiSubOneCoeff K n k (j + 1)) * (X - 1) ^ (j + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hrec := jacobiSubOneCoeff_mid_rec K n k (j + 1) (by omega)
      (Nat.lt_succ_iff.mp (Nat.succ_lt_succ (Finset.mem_range.mp hj)))
    rw [Nat.add_sub_cancel] at hrec; dsimp only [r]; rw [hrec, map_add, map_add]; ring
  rw [hmid, jacobiSubOneCoeff_zero_rec K n k, jacobiSubOneCoeff_sub_top_rec K n k]
  dsimp only [r]; simp only [map_add]; ring

/-- Identification of `besselLikePoly (1 : K) n k` with the monic Jacobi polynomial
`\widehat{P}_k^{(-n, n)} = (2^k / \binom{2k}{k}) P_k^{(-n, n)}` (`\eqref{eq:P.explicit.2F1}`). -/
theorem besselLikePoly_one_eq_monicJacobiNegSelf (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    besselLikePoly (1 : K) n k =
      C ((2 : K) ^ k / ((2 * k).choose k : K)) * Polynomial.jacobiPoly K (-(n : K)) (n : K) k := by
  change besselLikePoly (1 : K) n k = monicJacobiNegSelf K n k
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 => rw [besselLikePoly_add_two, monicJacobiNegSelf_add_two, ih0, ih1]; simp

/-- Parity-reflected Jacobi polynomial representation
`P_k(z)|_{a=1} = ((-2)^k / \binom{2k}{k}) P_k^{(n, -n)}(-z)` (Section 3.1, line 931). -/
theorem besselLikePoly_one_eq_jacobiPoly_comp_neg_X (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    besselLikePoly (1 : K) n k =
      C ((-2 : K) ^ k / ((2 * k).choose k : K)) *
        (Polynomial.jacobiPoly K (n : K) (-(n : K)) k).comp (-X) := by
  rw [besselLikePoly_one_eq_monicJacobiNegSelf, Polynomial.jacobiPoly_comp_neg_X, ← mul_assoc,
    ← C_mul]
  congr 2; rw [div_mul_eq_mul_div, ← mul_pow]; norm_num

/-- Exact factorization at `k = n` for `a = 1`: `besselLikePoly (1 : K) n n = (X - 1) ^ n`. -/
theorem besselLikePoly_one_self (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    besselLikePoly (1 : K) n n = (X - 1) ^ n := by
  rw [besselLikePoly_one_eq_monicJacobiNegSelf, Polynomial.jacobiPoly_def]
  let t : ℕ → K[X] := fun j ↦
    C (Ring.choose (-(n : K) + (n : K)) j * Ring.choose ((n : K) + (n : K)) (n - j)) *
      (C (2 : K)⁻¹ * (X - 1)) ^ (n - j) * (C (2 : K)⁻¹ * (X + 1)) ^ j
  change C ((2 : K) ^ n / ((2 * n).choose n : K)) * ∑ j ∈ Finset.range (n + 1), t j = (X - 1) ^ n
  rw [Finset.sum_range_succ' t n]
  dsimp only [t]
  simp only [pow_zero, mul_one, Ring.choose_zero_right, one_mul, Nat.sub_zero]
  have htail : ∑ j ∈ Finset.range n,
      C (Ring.choose (-(n : K) + (n : K)) (j + 1) * Ring.choose ((n : K) + (n : K)) (n - (j + 1))) *
        (C (2 : K)⁻¹ * (X - 1)) ^ (n - (j + 1)) * (C (2 : K)⁻¹ * (X + 1)) ^ (j + 1) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [neg_add_cancel, Ring.choose_zero_succ]; simp
  rw [htail, zero_add, show (n : K) + (n : K) = ((2 * n : ℕ) : K) by push_cast; ring,
    Ring.choose_natCast, mul_pow, ← map_pow, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  have hsc :
      ((2 : K) ^ n / ((2 * n).choose n : K)) * ((2 * n).choose n : K) * (2 : K)⁻¹ ^ n = 1 := by
    rw [inv_pow]; field_simp [two_mul_choose_ne_zero K n, pow_ne_zero n (two_ne_zero (α := K))]
  rw [hsc, map_one, one_mul]

/-- Exact factorization at `k = n` for arbitrary `a : K`: `besselLikePoly a n n = (X - C a) ^ n`. -/
theorem besselLikePoly_self {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    besselLikePoly a n n = (X - C a) ^ n := by
  by_cases ha : a = 0
  · subst ha
    have h0 : ∀ k : ℕ, besselLikePoly (0 : K) n k = X ^ k := fun k ↦ by
      induction k using Nat.twoStepInduction <;> simp [*, pow_succ']
    rw [h0]; simp
  · have hcomp : ∀ k : ℕ,
        besselLikePoly a n k = C (a ^ k) * (besselLikePoly (1 : K) n k).comp (C a⁻¹ * X) := by
      intro k
      induction k using Nat.twoStepInduction with
      | zero => simp
      | one =>
        simp only [besselLikePoly_one, sub_comp, X_comp, C_comp, pow_one, mul_sub, ← mul_assoc,
          ← C_mul, mul_inv_cancel₀ ha, map_one, one_mul]
      | more m ih0 ih1 =>
        rw [besselLikePoly_add_two, besselLikePoly_add_two, add_comp, mul_comp, mul_comp,
          X_comp, C_comp, ih0, ih1]
        have ha2 : C (a ^ (m + 2)) * C a⁻¹ = C (a ^ (m + 1)) := by
          rw [← C_mul, pow_succ a (m + 1), mul_assoc, mul_inv_cancel₀ ha, mul_one]
        have hstep1 : X * (C (a ^ (m + 1)) * (besselLikePoly 1 n (m + 1)).comp (C a⁻¹ * X)) =
            C (a ^ (m + 2)) * ((C a⁻¹ * X) * (besselLikePoly 1 n (m + 1)).comp (C a⁻¹ * X)) := by
          calc X * (C (a ^ (m + 1)) * (besselLikePoly 1 n (m + 1)).comp (C a⁻¹ * X))
              = (C (a ^ (m + 2)) * C a⁻¹) * X *
                  (besselLikePoly 1 n (m + 1)).comp (C a⁻¹ * X) := by rw [ha2]; ring
            _ = _ := by ring
        have hstep2 :
            C (a ^ 2 * ((n : K) ^ 2 - ((m + 1 : ℕ) : K) ^ 2) /
              (4 * ((m + 1 : ℕ) : K) ^ 2 - 1)) *
              (C (a ^ m) * (besselLikePoly 1 n m).comp (C a⁻¹ * X)) =
            C (a ^ (m + 2)) *
              (C (1 ^ 2 * ((n : K) ^ 2 - ((m + 1 : ℕ) : K) ^ 2) /
                (4 * ((m + 1 : ℕ) : K) ^ 2 - 1)) *
                (besselLikePoly 1 n m).comp (C a⁻¹ * X)) := by
          rw [← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul,
            show a ^ 2 * ((n : K) ^ 2 - ((m + 1 : ℕ) : K) ^ 2) /
              (4 * ((m + 1 : ℕ) : K) ^ 2 - 1) * a ^ m =
              a ^ (m + 2) * (1 ^ 2 * ((n : K) ^ 2 - ((m + 1 : ℕ) : K) ^ 2) /
                (4 * ((m + 1 : ℕ) : K) ^ 2 - 1)) by rw [pow_add a m 2]; ring]
        rw [hstep1, hstep2, mul_add]
    rw [hcomp, besselLikePoly_one_self, pow_comp, sub_comp, X_comp, one_comp,
      map_pow, ← mul_pow, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, map_one, one_mul,
      mul_one]

private lemma choose_nat_add_div_two_mul_choose (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    Ring.choose ((n : K) + k) k / ((2 * k).choose k : K) =
      (ascPochhammer K k).eval ((n : K) + 1) / (ascPochhammer K k).eval ((k : K) + 1) := by
  have h1 : (k ! : K) * Ring.choose ((n : K) + k) k = (ascPochhammer K k).eval ((n : K) + 1) := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer ((n : K) + 1) k
    rwa [nsmul_eq_mul, Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
      show (n : K) + 1 + (k : K) - 1 = (n : K) + k by ring] at h
  have h2 : (k ! : K) * ((2 * k).choose k : K) = (ascPochhammer K k).eval ((k : K) + 1) := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer ((k : K) + 1) k
    rwa [nsmul_eq_mul, Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
      show (k : K) + 1 + (k : K) - 1 = ((2 * k : ℕ) : K) by push_cast; ring,
      Ring.choose_natCast] at h
  have hk_fac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hpoch : (ascPochhammer K k).eval ((k : K) + 1) ≠ 0 := by
    rw [← h2]; exact mul_ne_zero hk_fac (two_mul_choose_ne_zero K k)
  rw [div_eq_div_iff (two_mul_choose_ne_zero K k) hpoch, ← mul_left_inj' hk_fac]
  calc Ring.choose ((n : K) + k) k * (ascPochhammer K k).eval ((k : K) + 1) * (k ! : K)
      = ((k ! : K) * Ring.choose ((n : K) + k) k) * (ascPochhammer K k).eval ((k : K) + 1) := by
        ring
    _ = (ascPochhammer K k).eval ((n : K) + 1) * ((k ! : K) * ((2 * k).choose k : K)) := by
        rw [h1, h2]
    _ = (ascPochhammer K k).eval ((n : K) + 1) * ((2 * k).choose k : K) * (k ! : K) := by ring

/-- **Gauss hypergeometric representation** `\eqref{eq:P.explicit.2F1}`:
`P_k(z)|_{a=1} = (-2)^k ((n + 1)_k / (k + 1)_k) ₂F₁(-k, k + 1; n + 1; (1 + z) / 2)`. -/
theorem eval_besselLikePoly_one_eq_ordinaryHypergeometric {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (n k : ℕ) (z : K) :
    (besselLikePoly (1 : K) n k).eval z =
      (-2 : K) ^ k *
        ((ascPochhammer K k).eval ((n : K) + 1) / (ascPochhammer K k).eval ((k : K) + 1)) *
        ordinaryHypergeometric (-(k : K)) ((k : K) + 1) ((n : K) + 1) ((1 + z) / 2) := by
  have hα : ∀ j < k, (n : K) + 1 + (j : K) ≠ 0 := fun j _ ↦ by
    have hnat : ((n + 1 + j : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    convert hnat using 1; push_cast; ring
  rw [besselLikePoly_one_eq_monicJacobiNegSelf, eval_mul, eval_C]
  conv_lhs => rw [show z = -(-z) by ring]
  rw [Polynomial.jacobiPoly_eval_neg,
    Polynomial.jacobiPoly_eval_eq_ordinaryHypergeometric (n : K) (-(n : K)) k hα (-z),
    show (k : K) + (n : K) + -(n : K) + 1 = (k : K) + 1 by ring,
    show (1 - -z) / 2 = (1 + z) / 2 by ring]
  calc ((2 : K) ^ k / ((2 * k).choose k : K)) *
        ((-1 : K) ^ k * (Ring.choose ((n : K) + k) k *
          ordinaryHypergeometric (-(k : K)) ((k : K) + 1) ((n : K) + 1) ((1 + z) / 2)))
      = ((2 : K) ^ k * (-1 : K) ^ k) *
          (Ring.choose ((n : K) + k) k / ((2 * k).choose k : K)) *
          ordinaryHypergeometric (-(k : K)) ((k : K) + 1) ((n : K) + 1) ((1 + z) / 2) := by
        ring
    _ = _ := by
        rw [show (2 : K) ^ k * (-1 : K) ^ k = (-2 : K) ^ k by rw [← mul_pow]; ring,
          choose_nat_add_div_two_mul_choose]

/-- **Jacobi ordinary differential equation** satisfied by `besselLikePoly (1 : K) n k`
(Section 3.1, line 972): `(1 - X^2) P_k'' + 2 (n - X) P_k' + k (k + 1) P_k = 0`. -/
theorem besselLikePoly_one_ode (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    (1 - X ^ 2) * (besselLikePoly (1 : K) n k).derivative.derivative +
      C 2 * (C (n : K) - X) * (besselLikePoly (1 : K) n k).derivative +
      C ((k : K) * ((k : K) + 1)) * besselLikePoly (1 : K) n k = 0 := by
  rw [besselLikePoly_one_eq_monicJacobiNegSelf]
  have hode := congrArg (C ((2 : K) ^ k / ((2 * k).choose k : K)) * ·)
    (Polynomial.jacobiPoly_ode K (-(n : K)) (n : K) k)
  rw [mul_zero, show (n : K) - -(n : K) = 2 * (n : K) by ring,
    show -(n : K) + (n : K) + 2 = 2 by ring,
    show (k : K) * ((k : K) + -(n : K) + (n : K) + 1) = (k : K) * ((k : K) + 1) by ring,
    map_mul, map_ofNat] at hode
  simp only [derivative_C_mul]
  change C ((2 : K) ^ k / ((2 * k).choose k : K)) *
      ((1 - X ^ 2) * (jacobiPoly K (-(n : K)) (n : K) k).derivative.derivative +
        (C 2 * C (n : K) - C 2 * X) * (jacobiPoly K (-(n : K)) (n : K) k).derivative +
        C ((k : K) * ((k : K) + 1)) * jacobiPoly K (-(n : K)) (n : K) k) = 0 at hode
  linear_combination hode

private lemma descPochhammer_eval_eq_neg_ascPochhammer (K : Type*) [Field K] (x : K) (j : ℕ) :
    (descPochhammer K j).eval (-x) = (-1 : K) ^ j * (ascPochhammer K j).eval x := by
  induction j with
  | zero => simp
  | succ m ih => rw [descPochhammer_succ_eval, ascPochhammer_succ_eval, ih, pow_succ]; ring

private lemma factorial_mul_ring_choose_eq_descPochhammer (K : Type*) [Field K] [CharZero K]
    (x : K) (j : ℕ) :
    (j ! : K) * Ring.choose x j = (descPochhammer K j).eval x := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [ring_choose_sub_succ_right_eq, Nat.factorial_succ, Nat.cast_mul, descPochhammer_succ_eval,
      ← ih]
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : ((m + 1 : ℕ) : K) ≠ 0)]

private lemma rodrigues_binom_term (K : Type*) [Field K] [CharZero K] (n k j : ℕ) (hjk : j ≤ k) :
    ((2 : K) ^ k / ((2 * k).choose k : K)) *
        (Ring.choose ((k : K) - (n : K)) j * Ring.choose ((k : K) + (n : K)) (k - j) *
          (2⁻¹ : K) ^ k) * (-1 : K) ^ (k - j) =
      ((-1 : K) ^ k / ((ascPochhammer K k).eval ((k : K) + 1))) *
        ((k.choose j : K) * (ascPochhammer K j).eval ((n : K) - (k : K)) *
          ((n + k).descFactorial (k - j) : K)) := by
  have hk_fac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h2k_choose : ((2 * k).choose k : K) * (k ! : K) =
      (ascPochhammer K k).eval ((k : K) + 1) := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer ((k : K) + 1) k
    rwa [nsmul_eq_mul, Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
      show (k : K) + 1 + (k : K) - 1 = ((2 * k : ℕ) : K) by push_cast; ring,
      Ring.choose_natCast, mul_comm] at h
  have hpoch_k : (ascPochhammer K k).eval ((k : K) + 1) ≠ 0 := by
    rw [← h2k_choose]; exact mul_ne_zero (two_mul_choose_ne_zero K k) hk_fac
  have hrc1 : (j ! : K) * Ring.choose ((k : K) - (n : K)) j =
      (-1 : K) ^ j * (ascPochhammer K j).eval ((n : K) - (k : K)) := by
    rw [factorial_mul_ring_choose_eq_descPochhammer,
      show (k : K) - (n : K) = -((n : K) - (k : K)) by ring,
      descPochhammer_eval_eq_neg_ascPochhammer]
  have hrc2 : ((k - j)! : K) * Ring.choose ((k : K) + (n : K)) (k - j) =
      ((n + k).descFactorial (k - j) : K) := by
    rw [show (k : K) + (n : K) = ((n + k : ℕ) : K) by push_cast; ring, Ring.choose_natCast]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (n + k) (k - j)).symm
  have hk_choose : (k.choose j : K) * (j ! : K) * ((k - j)! : K) = (k ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  rw [inv_pow]
  field_simp [pow_ne_zero k (two_ne_zero (α := K)), two_mul_choose_ne_zero K k, hpoch_k]
  rw [← h2k_choose, ← hk_choose]
  calc (Ring.choose ((k : K) - (n : K)) j * Ring.choose ((k : K) + (n : K)) (k - j) *
          (-1 : K) ^ (k - j)) *
        (((2 * k).choose k : K) * ((k.choose j : K) * (j ! : K) * ((k - j)! : K)))
      = (((j ! : K) * Ring.choose ((k : K) - (n : K)) j) *
          (((k - j)! : K) * Ring.choose ((k : K) + (n : K)) (k - j)) * (-1 : K) ^ (k - j)) *
          ((k.choose j : K) * ((2 * k).choose k : K)) := by ring
    _ = ((-1 : K) ^ j * (-1 : K) ^ (k - j)) *
          ((k.choose j : K) * (ascPochhammer K j).eval ((n : K) - (k : K)) *
            ((n + k).descFactorial (k - j) : K) * ((2 * k).choose k : K)) := by
        rw [hrc1, hrc2]; ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hjk]; ring

/-- **Polynomial Rodrigues formula** for `besselLikePoly (1 : K) n k` (repaired form of line 967):
`(1 + X) ^ n * P_k|_{a=1} = ((-1)^k / (k + 1)_k) \sum_{j=0}^k \binom{k}{j} (n - k)_j`
`(n + k)^{\underline{k - j}} (1 - X)^{k - j} (1 + X)^{n + j}`. -/
theorem rodrigues_besselLikePoly_one (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    (1 + X) ^ n * besselLikePoly (1 : K) n k =
      C ((-1 : K) ^ k / ((ascPochhammer K k).eval ((k : K) + 1))) *
        ∑ j ∈ Finset.range (k + 1),
          C ((k.choose j : K) * (ascPochhammer K j).eval ((n : K) - (k : K)) *
            ((n + k).descFactorial (k - j) : K)) *
          (1 - X) ^ (k - j) * (1 + X) ^ (n + j) := by
  rw [mul_comm ((1 + X) ^ n), besselLikePoly_one_eq_monicJacobiNegSelf, Polynomial.jacobiPoly_def,
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hX1 : (X - 1 : K[X]) ^ (k - j) = C ((-1 : K) ^ (k - j)) * (1 - X) ^ (k - j) := by
    rw [show (X - 1 : K[X]) = (-1 : K[X]) * (1 - X) by ring, mul_pow,
      show (-1 : K[X]) = C (-1 : K) by ext; simp, ← map_pow]
  rw [mul_pow, mul_pow, ← map_pow, ← map_pow, hX1]
  calc C ((2 : K) ^ k / ((2 * k).choose k : K)) *
        (C (Ring.choose (-(n : K) + (k : K)) j * Ring.choose ((n : K) + (k : K)) (k - j)) *
          (C ((2⁻¹ : K) ^ (k - j)) * (C ((-1 : K) ^ (k - j)) * (1 - X) ^ (k - j))) *
          (C ((2⁻¹ : K) ^ j) * (X + 1) ^ j)) * (1 + X) ^ n
      = C (((2 : K) ^ k / ((2 * k).choose k : K)) *
          (Ring.choose ((k : K) - (n : K)) j * Ring.choose ((k : K) + (n : K)) (k - j) *
            (2⁻¹ : K) ^ (k - j + j)) * (-1 : K) ^ (k - j)) *
          ((1 - X) ^ (k - j) * ((X + 1) ^ j * (1 + X) ^ n)) := by
        rw [neg_add_eq_sub, add_comm (n : K) (k : K)]
        simp only [map_mul, pow_add]; ring
    _ = _ := by
        rw [Nat.sub_add_cancel hjk, add_comm X 1, ← pow_add, Nat.add_comm j n,
          rodrigues_binom_term K n k j hjk, map_mul, ← mul_assoc]; ring

private lemma iteratedDeriv_one_sub_zpow {𝕂 : Type*} [RCLike 𝕂] (m : ℤ) (j : ℕ) {z : 𝕂}
    (hz : z ≠ 1) :
    iteratedDeriv j (fun w : 𝕂 ↦ (1 - w) ^ m) z =
      ((-1 : 𝕂) ^ j * (descPochhammer 𝕂 j).eval (m : 𝕂)) * (1 - z) ^ (m - (j : ℤ)) := by
  induction j generalizing z with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq
      (by filter_upwards [isOpen_ne.mem_nhds hz] with w hw using ih hw)]
    have hd : HasDerivAt (fun w : 𝕂 ↦ (1 - w) ^ (m - (r : ℤ)))
        (((m - (r : ℤ) : ℤ) : 𝕂) * (1 - z) ^ (m - (r : ℤ) - 1) * (-1)) z :=
      (hasDerivAt_zpow (m - (r : ℤ)) (1 - z) (Or.inl (sub_ne_zero.mpr hz.symm))).comp z
        (by simpa using (hasDerivAt_id z).const_sub (1 : 𝕂))
    rw [(hd.const_mul _).deriv, descPochhammer_succ_eval, pow_succ,
      show m - ((r + 1 : ℕ) : ℤ) = m - (r : ℤ) - 1 by push_cast; ring]
    push_cast; ring

private lemma iteratedDeriv_one_add_pow {𝕂 : Type*} [RCLike 𝕂] (N r : ℕ) (hr : r ≤ N) (z : 𝕂) :
    iteratedDeriv r (fun w : 𝕂 ↦ (1 + w) ^ N) z =
      ((N.descFactorial r : 𝕂)) * (1 + z) ^ (N - r) := by
  induction r generalizing N with
  | zero => simp
  | succ m ih =>
    cases N with
    | zero => omega
    | succ M =>
      have h2 : ∀ s : ℕ, (M + 1).descFactorial (s + 1) = (M + 1) * M.descFactorial s := fun s ↦ by
        induction s with
        | zero => simp
        | succ t iht =>
          rw [Nat.descFactorial_succ, Nat.succ_sub_succ, Nat.descFactorial_succ M t]
          linear_combination (M - t) * iht
      have hderiv : (deriv fun w : 𝕂 ↦ (1 + w) ^ (M + 1)) =
          fun w : 𝕂 ↦ ((M + 1 : ℕ) : 𝕂) * (1 + w) ^ M := by
        ext w
        exact (((hasDerivAt_pow (M + 1) (1 + w)).comp w
          ((hasDerivAt_id w).const_add (1 : 𝕂))).congr_deriv (mul_one _)).deriv
      rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, ih M (by omega),
        Nat.succ_sub_succ, ← mul_assoc, ← Nat.cast_mul, ← h2 m, Nat.descFactorial_succ (M + 1) m,
        Nat.cast_mul]

/-- **Pointwise analytic Rodrigues formula** (repaired form of line 967): for `z ≠ 1`,
`(1 + z)^n P_k(z)|_{a=1} = ((-1)^k / (k + 1)_k) (1 - z)^n`
`(d^k / dz^k)[(1 - z)^{k - n} (1 + z)^{n + k}]`. -/
theorem eval_besselLikePoly_one_rodrigues {𝕂 : Type*} [RCLike 𝕂] (n k : ℕ) {z : 𝕂} (hz : z ≠ 1) :
    (1 + z) ^ n * (besselLikePoly (1 : 𝕂) n k).eval z =
      ((-1 : 𝕂) ^ k / ((ascPochhammer 𝕂 k).eval ((k : 𝕂) + 1))) * (1 - z) ^ n *
        iteratedDeriv k
          (fun w : 𝕂 ↦ (1 - w) ^ ((k : ℤ) - (n : ℤ)) * (1 + w) ^ (n + k)) z := by
  have hpoly := congrArg (eval z) (rodrigues_besselLikePoly_one 𝕂 n k)
  simp only [eval_mul, eval_pow, eval_add, eval_one, eval_X, eval_C, eval_finsetSum,
    eval_sub] at hpoly
  rw [hpoly, mul_assoc]; congr 1
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hf_smooth : ContDiffAt 𝕂 k (fun w : 𝕂 ↦ (1 - w) ^ ((k : ℤ) - (n : ℤ))) z :=
    (((analyticAt_const.sub analyticAt_id).zpow h1z).contDiffAt).of_le le_top
  have hg_smooth : ContDiffAt 𝕂 k (fun w : 𝕂 ↦ (1 + w) ^ (n + k)) z :=
    (((analyticAt_const.add analyticAt_id).pow (n + k)).contDiffAt).of_le le_top
  have hleib := iteratedDeriv_mul (n := k) hf_smooth hg_smooth
  change ∑ j ∈ Finset.range (k + 1),
      (k.choose j : 𝕂) * (ascPochhammer 𝕂 j).eval ((n : 𝕂) - (k : 𝕂)) *
        ((n + k).descFactorial (k - j) : 𝕂) * (1 - z) ^ (k - j) * (1 + z) ^ (n + j) =
    (1 - z) ^ n * iteratedDeriv k
      ((fun w : 𝕂 ↦ (1 - w) ^ ((k : ℤ) - (n : ℤ))) * (fun w : 𝕂 ↦ (1 + w) ^ (n + k))) z
  rw [hleib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [iteratedDeriv_one_sub_zpow _ j hz, iteratedDeriv_one_add_pow (n + k) (k - j) (by omega) z,
    show n + k - (k - j) = n + j by omega,
    show ((k : ℤ) - (n : ℤ)) = -((n : ℤ) - (k : ℤ)) by ring,
    show ((-((n : ℤ) - (k : ℤ)) : ℤ) : 𝕂) = -((n : 𝕂) - (k : 𝕂)) by push_cast; ring,
    descPochhammer_eval_eq_neg_ascPochhammer]
  have hpow1 : (-1 : 𝕂) ^ j * (-1 : 𝕂) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hzpow : (1 - z) ^ n * (1 - z) ^ (-((n : ℤ) - (k : ℤ)) - (j : ℤ)) = (1 - z) ^ (k - j) := by
    rw [← zpow_natCast (1 - z) n, ← zpow_add₀ h1z,
      show (n : ℤ) + (-((n : ℤ) - (k : ℤ)) - (j : ℤ)) = ((k - j : ℕ) : ℤ) by
        rw [Nat.cast_sub hjk]; ring, zpow_natCast]
  calc (k.choose j : 𝕂) * (ascPochhammer 𝕂 j).eval ((n : 𝕂) - (k : 𝕂)) *
        ((n + k).descFactorial (k - j) : 𝕂) * (1 - z) ^ (k - j) * (1 + z) ^ (n + j)
      = ((-1 : 𝕂) ^ j * (-1 : 𝕂) ^ j) * ((k.choose j : 𝕂) *
          (ascPochhammer 𝕂 j).eval ((n : 𝕂) - (k : 𝕂)) *
          ((n + k).descFactorial (k - j) : 𝕂) *
          ((1 - z) ^ n * (1 - z) ^ (-((n : ℤ) - (k : ℤ)) - (j : ℤ))) * (1 + z) ^ (n + j)) := by
        rw [hpow1, hzpow, one_mul]
    _ = _ := by ring

/-- Concrete counterexample at `n = 2, k = 1` to the exponent `(1 - z) ^ {n - k}` printed in the
Rodrigues formula on line 967 of `DyachFonsTyagl_SchwarzMatrices.tex`. -/
theorem rodrigues_paper_discrepancy :
    (1 + X) ^ 2 * besselLikePoly (1 : ℚ) 2 1 ≠
      C ((-1 : ℚ) ^ 1 / ((ascPochhammer ℚ 1).eval ((1 : ℚ) + 1))) * (1 - X) ^ 2 *
        derivative^[1] ((1 - X) ^ (2 - 1) * (1 + X) ^ (2 + 1)) := by
  intro heq
  have hev := congrArg (eval (0 : ℚ)) heq
  have hd : (derivative^[1] ((1 - X : ℚ[X]) ^ (2 - 1) * (1 + X) ^ (2 + 1))).eval 0 = 2 := by
    have h1 := Polynomial.hasDerivAt ((1 - X : ℚ[X]) ^ (2 - 1) * (1 + X) ^ (2 + 1)) (0 : ℚ)
    have h2 : HasDerivAt
        (fun x : ℚ ↦ eval x ((1 - X : ℚ[X]) ^ (2 - 1) * (1 + X) ^ (2 + 1))) 2 0 := by
      refine ((((hasDerivAt_id (0 : ℚ)).const_sub 1).pow 1).mul
        (((hasDerivAt_id (0 : ℚ)).const_add 1).pow 3)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by simp) |>.congr_deriv (by norm_num)
    simpa [Function.iterate_one] using h1.unique h2
  simp only [besselLikePoly_one, ascPochhammer_one, eval_mul, eval_pow, eval_add, eval_one,
    eval_X, eval_sub, eval_C] at hev
  rw [hd] at hev; norm_num at hev

end JacobiAndHypergeometric

/-! ### 4. Auxiliary Polynomials `f_k`, `g_k` and Half-Plane Root Localization -/

section AuxPolynomialsAndZeros

/-- Auxiliary polynomial `f_k(z)` (`\eqref{orthogonal.polynomials.aux1}`): `f_0 = 1`, `f_1 = X`, and
`f_{k + 2} = X * f_{k + 1} + C ((n^2 - (k + 1)^2) / (4(k + 1)^2 - 1)) * f_k`. -/
def besselLikeAuxF {K : Type*} [Field K] (n : ℕ) : ℕ → K[X]
  | 0 => 1
  | 1 => X
  | k + 2 =>
      X * besselLikeAuxF n (k + 1) +
        C (((n : K) ^ 2 - ((k + 1 : ℕ) : K) ^ 2) / (4 * ((k + 1 : ℕ) : K) ^ 2 - 1)) *
          besselLikeAuxF n k

/-- Definitional unfolding of `besselLikeAuxF`. -/
theorem besselLikeAuxF_def {K : Type*} [Field K] (n k : ℕ) :
    besselLikeAuxF n k = match k with
      | 0 => 1
      | 1 => X
      | m + 2 =>
          X * besselLikeAuxF n (m + 1) +
            C (((n : K) ^ 2 - ((m + 1 : ℕ) : K) ^ 2) / (4 * ((m + 1 : ℕ) : K) ^ 2 - 1)) *
              besselLikeAuxF n m := by
  cases k with | zero => rfl | succ m => cases m <;> rfl

/-- Base case `f_0 = 1`. -/
@[simp, grind =] theorem besselLikeAuxF_zero {K : Type*} [Field K] (n : ℕ) :
    (besselLikeAuxF n 0 : K[X]) = 1 := rfl
/-- Base case `f_1 = X`. -/
@[simp, grind =] theorem besselLikeAuxF_one {K : Type*} [Field K] (n : ℕ) :
    (besselLikeAuxF n 1 : K[X]) = X := rfl
/-- Three-term recurrence `\eqref{orthogonal.polynomials.aux1}` at `k + 2`. -/
@[simp, grind =] theorem besselLikeAuxF_add_two {K : Type*} [Field K] (n k : ℕ) :
    (besselLikeAuxF n (k + 2) : K[X]) = X * besselLikeAuxF n (k + 1) +
      C (((n : K) ^ 2 - ((k + 1 : ℕ) : K) ^ 2) /
        (4 * ((k + 1 : ℕ) : K) ^ 2 - 1)) * besselLikeAuxF n k := rfl

/-- Auxiliary numerator polynomial `g_k(z)` (`\eqref{orthogonal.polynomials.aux2}`):
`g_0 = 0`, `g_1 = 1`, and
`g_{k + 2} = X * g_{k + 1} + C ((n^2 - (k + 1)^2) / (4(k + 1)^2 - 1)) * g_k`. -/
def besselLikeAuxG {K : Type*} [Field K] (n : ℕ) : ℕ → K[X]
  | 0 => 0
  | 1 => 1
  | k + 2 =>
      X * besselLikeAuxG n (k + 1) +
        C (((n : K) ^ 2 - ((k + 1 : ℕ) : K) ^ 2) / (4 * ((k + 1 : ℕ) : K) ^ 2 - 1)) *
          besselLikeAuxG n k

/-- Definitional unfolding of `besselLikeAuxG`. -/
theorem besselLikeAuxG_def {K : Type*} [Field K] (n k : ℕ) :
    besselLikeAuxG n k = match k with
      | 0 => 0
      | 1 => 1
      | m + 2 =>
          X * besselLikeAuxG n (m + 1) +
            C (((n : K) ^ 2 - ((m + 1 : ℕ) : K) ^ 2) / (4 * ((m + 1 : ℕ) : K) ^ 2 - 1)) *
              besselLikeAuxG n m := by
  cases k with | zero => rfl | succ m => cases m <;> rfl

/-- Base case `g_0 = 0`. -/
@[simp, grind =] theorem besselLikeAuxG_zero {K : Type*} [Field K] (n : ℕ) :
    (besselLikeAuxG n 0 : K[X]) = 0 := rfl
/-- Base case `g_1 = 1`. -/
@[simp, grind =] theorem besselLikeAuxG_one {K : Type*} [Field K] (n : ℕ) :
    (besselLikeAuxG n 1 : K[X]) = 1 := rfl
/-- Three-term recurrence `\eqref{orthogonal.polynomials.aux2}` at `k + 2`. -/
@[simp, grind =] theorem besselLikeAuxG_add_two {K : Type*} [Field K] (n k : ℕ) :
    (besselLikeAuxG n (k + 2) : K[X]) = X * besselLikeAuxG n (k + 1) +
      C (((n : K) ^ 2 - ((k + 1 : ℕ) : K) ^ 2) /
        (4 * ((k + 1 : ℕ) : K) ^ 2 - 1)) * besselLikeAuxG n k := rfl

private lemma monic_and_natDegree_step {K : Type*} [Field K] {p q : K[X]} (c : K) (d : ℕ)
    (hp : p.natDegree ≤ d) (hq : q.Monic) (hqdeg : q.natDegree = d + 1) :
    (X * q + C c * p).Monic ∧ (X * q + C c * p).natDegree = d + 2 := by
  have hX : (X * q).Monic := monic_X.mul hq
  have hdegX : (X * q).natDegree = d + 2 := by rw [natDegree_X_mul hq.ne_zero, hqdeg]
  by_cases hC0 : C c * p = 0
  · rw [hC0, add_zero]; exact ⟨hX, hdegX⟩
  · have hlt : (C c * p).degree < (X * q).degree :=
      degree_lt_degree ((natDegree_C_mul_le c p).trans_lt (by omega))
    exact ⟨by rw [Monic, add_comm, leadingCoeff_add_of_degree_lt hlt]; exact hX,
      by rw [natDegree_add_eq_left_of_degree_lt hlt, hdegX]⟩

private lemma monic_and_natDegree_besselLikeAuxF {K : Type*} [Field K] (n k : ℕ) :
    (besselLikeAuxF n k : K[X]).Monic ∧ (besselLikeAuxF n k : K[X]).natDegree = k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [besselLikeAuxF_add_two]; exact monic_and_natDegree_step _ m ih0.2.le ih1.1 ih1.2

/-- Every `besselLikeAuxF n k` is monic. -/
theorem monic_besselLikeAuxF {K : Type*} [Field K] (n k : ℕ) :
    (besselLikeAuxF n k : K[X]).Monic := (monic_and_natDegree_besselLikeAuxF n k).1

/-- Every `besselLikeAuxF n k` has degree `k`. -/
@[simp, grind =] theorem natDegree_besselLikeAuxF {K : Type*} [Field K] (n k : ℕ) :
    (besselLikeAuxF n k : K[X]).natDegree = k := (monic_and_natDegree_besselLikeAuxF n k).2

private lemma monic_and_natDegree_besselLikeAuxG {K : Type*} [Field K] (n : ℕ) :
    ∀ k : ℕ,
      (besselLikeAuxG n (k + 1) : K[X]).Monic ∧ (besselLikeAuxG n (k + 1) : K[X]).natDegree = k
  | 0 => ⟨monic_one, natDegree_one⟩
  | 1 => by
    rw [show 1 + 1 = 2 from rfl, besselLikeAuxG_add_two, besselLikeAuxG_one, besselLikeAuxG_zero,
      mul_zero, add_zero, mul_one]
    exact ⟨monic_X, natDegree_X⟩
  | m + 2 => by
    have ih0 := monic_and_natDegree_besselLikeAuxG (K := K) n m
    have ih1 := monic_and_natDegree_besselLikeAuxG (K := K) n (m + 1)
    rw [show m + 2 + 1 = (m + 1) + 2 by omega, besselLikeAuxG_add_two]
    exact monic_and_natDegree_step _ m ih0.2.le ih1.1 ih1.2

/-- For `1 ≤ k`, `besselLikeAuxG n k` is monic. -/
theorem monic_besselLikeAuxG {K : Type*} [Field K] (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (besselLikeAuxG n k : K[X]).Monic := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact (monic_and_natDegree_besselLikeAuxG n m).1

/-- Every `besselLikeAuxG n k` has `natDegree = k - 1`. -/
@[simp, grind =] theorem natDegree_besselLikeAuxG {K : Type*} [Field K] (n k : ℕ) :
    (besselLikeAuxG n k : K[X]).natDegree = k - 1 := by
  cases k with | zero => simp | succ m => exact (monic_and_natDegree_besselLikeAuxG n m).2

/-- Parity of `f_k`: `(besselLikeAuxF n k).comp (-X) = C ((-1 : K) ^ k) * besselLikeAuxF n k`. -/
theorem besselLikeAuxF_comp_neg_X {K : Type*} [Field K] (n k : ℕ) :
    (besselLikeAuxF n k : K[X]).comp (-X) = C ((-1 : K) ^ k) * besselLikeAuxF n k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [besselLikeAuxF_add_two]
    simp only [add_comp, mul_comp, X_comp, C_comp, ih0, ih1]
    have hpow : (-1 : K) ^ (m + 2) = (-1 : K) ^ m := by rw [pow_add, neg_one_sq, mul_one]
    rw [pow_succ (-1 : K) (m + 1), pow_succ (-1 : K) m]
    simp only [map_mul, map_neg, map_one, map_pow]
    ring

/-- Parity of `g_k`:
`(besselLikeAuxG n k).comp (-X) = C ((-1 : K) ^ (k - 1)) * besselLikeAuxG n k`. -/
theorem besselLikeAuxG_comp_neg_X {K : Type*} [Field K] (n k : ℕ) :
    (besselLikeAuxG n k : K[X]).comp (-X) = C ((-1 : K) ^ (k - 1)) * besselLikeAuxG n k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    induction m using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more r ih0 ih1 =>
      rw [besselLikeAuxG_add_two]
      simp only [add_comp, mul_comp, X_comp, C_comp, ih0, ih1]
      rw [pow_succ (-1 : K) (r + 1), pow_succ (-1 : K) r]
      simp only [map_mul, map_neg, map_one]
      ring

/-- Decomposition `P_k|_{a=1} = f_k - n * g_k` (Section 3.1, line 996). -/
theorem besselLikePoly_one_eq_sub {K : Type*} [Field K] (n k : ℕ) :
    besselLikePoly (1 : K) n k = besselLikeAuxF n k - C (n : K) * besselLikeAuxG n k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [besselLikePoly_add_two, besselLikeAuxF_add_two, besselLikeAuxG_add_two, ih0, ih1]
    simp only [one_pow, one_mul]; ring

private lemma neg_one_pow_mul_besselLikePoly_one_comp_neg_X {K : Type*} [Field K] (n k : ℕ) :
    C ((-1 : K) ^ k) * (besselLikePoly (1 : K) n k).comp (-X) =
      besselLikeAuxF n k + C (n : K) * besselLikeAuxG n k := by
  rw [besselLikePoly_one_eq_sub, sub_comp, mul_comp, C_comp, besselLikeAuxF_comp_neg_X,
    besselLikeAuxG_comp_neg_X]
  have h1 : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  cases k with
  | zero => simp
  | succ m =>
    have h2 : (-1 : K) ^ (m + 1) * (-1 : K) ^ (m + 1 - 1) = -1 := by
      rw [Nat.add_sub_cancel, pow_succ' (-1 : K) m, mul_assoc (-1 : K), ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, mul_one]
    have h1' : C ((-1 : K) ^ (m + 1)) * (C ((-1 : K) ^ (m + 1)) * besselLikeAuxF n (m + 1)) =
        besselLikeAuxF n (m + 1) := by rw [← mul_assoc, ← C_mul, h1, map_one, one_mul]
    have h2' : C ((-1 : K) ^ (m + 1)) *
        (C (n : K) * (C ((-1 : K) ^ (m + 1 - 1)) * besselLikeAuxG n (m + 1))) =
        -(C (n : K) * besselLikeAuxG n (m + 1)) := by
      calc C ((-1 : K) ^ (m + 1)) *
            (C (n : K) * (C ((-1 : K) ^ (m + 1 - 1)) * besselLikeAuxG n (m + 1)))
          = C (n : K) * (C ((-1 : K) ^ (m + 1) * (-1 : K) ^ (m + 1 - 1)) *
              besselLikeAuxG n (m + 1)) := by simp only [map_mul]; ring
        _ = _ := by rw [h2, map_neg, map_one]; ring
    rw [mul_sub, h1', h2', sub_neg_eq_add]

/-- Explicit parity formula for `f_k` (Section 3.1, line 1015):
`C 2 * f_k = C ((-1)^k) * P_k(-X)|_{a=1} + P_k(X)|_{a=1}`. -/
theorem two_mul_besselLikeAuxF {K : Type*} [Field K] (n k : ℕ) :
    C 2 * (besselLikeAuxF n k : K[X]) =
      C ((-1 : K) ^ k) * (besselLikePoly (1 : K) n k).comp (-X) + besselLikePoly (1 : K) n k := by
  rw [neg_one_pow_mul_besselLikePoly_one_comp_neg_X, besselLikePoly_one_eq_sub, C_ofNat]; ring

/-- Explicit parity formula for `g_k` (Section 3.1, line 1019):
`C (2 * n) * g_k = C ((-1)^k) * P_k(-X)|_{a=1} - P_k(X)|_{a=1}`. -/
theorem two_mul_natCast_mul_besselLikeAuxG {K : Type*} [Field K] (n k : ℕ) :
    C (2 * (n : K)) * (besselLikeAuxG n k : K[X]) =
      C ((-1 : K) ^ k) * (besselLikePoly (1 : K) n k).comp (-X) - besselLikePoly (1 : K) n k := by
  rw [neg_one_pow_mul_besselLikePoly_one_comp_neg_X, besselLikePoly_one_eq_sub, map_mul, C_ofNat]
  ring

private def besselLikeStepReal (n j : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ) ^ 2) / (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1)

private lemma besselLikeStepReal_pos {n j : ℕ} (hj : j + 1 < n) : 0 < besselLikeStepReal n j := by
  have hlt : ((j + 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hj
  have hge : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
  exact div_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) (j + 1)]) (by nlinarith)

private def besselLikeWeight (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => (if j + 1 < n then (besselLikeStepReal n j)⁻¹ else 1) * besselLikeWeight n j

private lemma besselLikeWeight_pos (n j : ℕ) : 0 < besselLikeWeight n j := by
  induction j with
  | zero => simp [besselLikeWeight]
  | succ r ih =>
    rw [besselLikeWeight]; split_ifs with hlt
    · exact mul_pos (inv_pos.mpr (besselLikeStepReal_pos hlt)) ih
    · exact mul_pos zero_lt_one ih

private lemma besselLikeWeight_mul_coeff {n j : ℕ} (hj : j + 1 < n) :
    (besselLikeWeight n (j + 1) : ℂ) * besselLikeCoeff (-1 : ℂ) n (j + 1) =
      (besselLikeWeight n j : ℂ) := by
  have hc_cast : besselLikeCoeff (-1 : ℂ) n (j + 1) = ((besselLikeStepReal n j : ℝ) : ℂ) := by
    simp only [besselLikeCoeff, besselLikeStepReal, neg_one_sq, one_mul]; push_cast; rfl
  have hreal : besselLikeWeight n (j + 1) * besselLikeStepReal n j = besselLikeWeight n j := by
    rw [besselLikeWeight, ite_eq_left hj, mul_right_comm,
      inv_mul_cancel₀ (besselLikeStepReal_pos hj).ne', one_mul]
  rw [hc_cast, ← Complex.ofReal_mul, hreal]

private lemma schwarzMatrix_mulVec_apply {m : ℕ} (b : ℕ → ℂ) (v : Fin (m + 1) → ℂ)
    (i : Fin (m + 1)) :
    (schwarzMatrix b (m + 1) *ᵥ v) i =
      (if (i : ℕ) = 0 then -b 0 * v 0 else 0) +
      (if h : (i : ℕ) + 1 < m + 1 then v ⟨(i : ℕ) + 1, h⟩ else 0) +
      (if h : 0 < (i : ℕ) then -b (i : ℕ) * v ⟨(i : ℕ) - 1, by omega⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∀ j : Fin (m + 1),
      schwarzMatrix b (m + 1) i j * v j =
        (if (i : ℕ) = j then (if (i : ℕ) = 0 then -b 0 * v 0 else 0) else 0) +
        (if (i : ℕ) + 1 = j then v j else 0) +
        (if (i : ℕ) = (j : ℕ) + 1 then -b ((j : ℕ) + 1) * v j else 0) := fun j ↦ by
    rw [schwarzMatrix_apply]
    by_cases h1 : (i : ℕ) = j
    · obtain rfl : i = j := Fin.ext h1
      simp only [show (i : ℕ) + 1 ≠ i by omega, show (i : ℕ) ≠ (i : ℕ) + 1 by omega,
        ↓reduceIte, add_zero]
      by_cases hi0 : (i : ℕ) = 0
      · obtain rfl : i = 0 := Fin.ext hi0; simp
      · simp [hi0]
    · by_cases h2 : (i : ℕ) + 1 = j
      · simp [h1, h2, show (i : ℕ) ≠ (j : ℕ) + 1 by omega]
      · by_cases h3 : (i : ℕ) = (j : ℕ) + 1
        · simp [h3, show (j : ℕ) + 1 + 1 ≠ j by omega]
        · simp [h1, h2, h3]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; exact ite_eq_right fun h ↦ hji (Fin.ext h.symm)
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    · by_cases hi : (i : ℕ) + 1 < m + 1
      · rw [dite_eq_left hi, Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩]
        · simp
        · intro j _ hj; exact ite_eq_right fun h ↦ hj (Fin.ext h.symm)
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hi]
        exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hi (by have := j.isLt; omega)
  · by_cases hi : 0 < (i : ℕ)
    · rw [dite_eq_left hi, Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hi]
      · intro j _ hj
        exact ite_eq_right fun h ↦ hj (Fin.ext (show (j : ℕ) = (i : ℕ) - 1 by omega))
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hi]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hi (by omega)

/-- **Hurwitz stability for `a = -1`** (Section 3.1, line 1000): for `1 ≤ k ≤ n`, every complex
root `z : ℂ` of `besselLikePoly (-1 : ℂ) n k` satisfies `z.re < 0`. -/
theorem re_lt_zero_of_eval_besselLikePoly_neg_one_eq_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {z : ℂ} (hz : (besselLikePoly (-1 : ℂ) n k).eval z = 0) : z.re < 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  let b := besselLikeCoeff (-1 : ℂ) n
  have hb0 : b 0 = (n : ℂ) := by simp [b, besselLikeCoeff]
  rw [besselLikePoly_eq_schwarzRecPoly, ← charpoly_schwarzMatrix_eq_schwarzRecPoly,
    Matrix.eval_charpoly] at hz
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hmv : schwarzMatrix b (m + 1) *ᵥ v = z • v := by
    ext i
    have hi := congrFun hv_eq i
    rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, Matrix.scalar_apply,
      Matrix.mulVec_diagonal, sub_eq_zero] at hi
    exact hi.symm
  let S : ℂ := ∑ i : Fin (m + 1), (besselLikeWeight n i : ℂ) * star (v i) *
    (schwarzMatrix b (m + 1) *ᵥ v) i
  let E : ℝ := ∑ i : Fin (m + 1), besselLikeWeight n i * ‖v i‖ ^ 2
  have hS_lhs : S = z * (E : ℂ) := by
    dsimp only [S, E]
    rw [hmv, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul,
      show (besselLikeWeight n i : ℂ) * star (v i) * (z * v i) =
        z * ((besselLikeWeight n i : ℂ) * (star (v i) * v i)) by ring,
      Complex.star_def, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  have hE_pos : 0 < E := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (besselLikeWeight_pos n i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀,
        mul_pos (besselLikeWeight_pos n i₀) (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hi₀))⟩
  have hS_expand : S =
      -(n : ℂ) * (‖v 0‖ ^ 2 : ℂ) +
        ∑ j : Fin m, (besselLikeWeight n j : ℂ) *
          (star (v j.castSucc) * v j.succ - star (v j.succ) * v j.castSucc) := by
    dsimp only [S]
    simp_rw [schwarzMatrix_mulVec_apply, mul_add, Finset.sum_add_distrib]
    have hdiag :
        (∑ i : Fin (m + 1), (besselLikeWeight n i : ℂ) * star (v i) *
          (if (i : ℕ) = 0 then -b 0 * v 0 else 0)) = -(n : ℂ) * (‖v 0‖ ^ 2 : ℂ) := by
      rw [Finset.sum_eq_single 0]
      · simp only [Fin.val_zero, ↓reduceIte, besselLikeWeight, Complex.ofReal_one, one_mul, hb0,
          Complex.star_def]
        rw [show (starRingEnd ℂ) (v 0) * (-(n : ℂ) * v 0) =
          -(n : ℂ) * ((starRingEnd ℂ) (v 0) * v 0) by ring, Complex.conj_mul']
      · intro i _ hi0; simp [show (i : ℕ) ≠ 0 by intro h; exact hi0 (Fin.ext h)]
      · intro hmem; exact absurd (Finset.mem_univ 0) hmem
    have hsup :
        (∑ i : Fin (m + 1), (besselLikeWeight n i : ℂ) * star (v i) *
          (if h : (i : ℕ) + 1 < m + 1 then v ⟨(i : ℕ) + 1, h⟩ else 0)) =
          ∑ j : Fin m, (besselLikeWeight n j : ℂ) * star (v j.castSucc) * v j.succ := by
      rw [Fin.sum_univ_castSucc, dite_eq_right (by simp), mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dite_eq_left (by simp [Fin.val_castSucc])]; rfl
    have hsub :
        (∑ i : Fin (m + 1), (besselLikeWeight n i : ℂ) * star (v i) *
          (if h : 0 < (i : ℕ) then -b (i : ℕ) * v ⟨(i : ℕ) - 1, by omega⟩ else 0)) =
          ∑ j : Fin m, -((besselLikeWeight n j : ℂ) * star (v j.succ) * v j.castSucc) := by
      rw [Fin.sum_univ_succ, dite_eq_right (by simp), mul_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dite_eq_left (by simp)]
      have hw := besselLikeWeight_mul_coeff (n := n) (j := j) (by omega)
      simp only [Fin.val_succ, Nat.add_sub_cancel]
      calc (besselLikeWeight n (j + 1) : ℂ) * star (v j.succ) * (-b (j + 1) * v j.castSucc)
          = -(((besselLikeWeight n (j + 1) : ℂ) * b (j + 1)) *
              star (v j.succ) * v j.castSucc) := by ring
        _ = -((besselLikeWeight n j : ℂ) * star (v j.succ) * v j.castSucc) := by rw [hw]
    rw [hdiag, hsup, hsub, add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hre_skew (a b' : ℂ) (w : ℝ) : ((w : ℂ) * (star a * b' - star b' * a)).re = 0 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hS_re : S.re = -(n : ℝ) * ‖v 0‖ ^ 2 := by
    rw [hS_expand, Complex.add_re, Complex.re_sum]
    simp_rw [hre_skew]
    rw [Finset.sum_const_zero, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hz_re_mul : z.re * E = -(n : ℝ) * ‖v 0‖ ^ 2 := by
    have h := congrArg Complex.re hS_lhs
    rw [hS_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
    exact h.symm
  have hz_le : z.re ≤ 0 := by
    by_contra hgt; push Not at hgt
    have : 0 < z.re * E := mul_pos hgt hE_pos
    have : -(n : ℝ) * ‖v 0‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (sq_nonneg _)
    linarith
  by_contra hnot
  have hz0 : z.re = 0 := le_antisymm hz_le (not_lt.mp hnot)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hv0 : v 0 = 0 := by
    rw [hz0, zero_mul] at hz_re_mul
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v 0‖]))
  have hzero : ∀ (r : ℕ) (hr : r < m + 1), v ⟨r, hr⟩ = 0 := by
    intro r
    induction r using Nat.twoStepInduction with
    | zero => intro _; exact hv0
    | one =>
      intro hr1
      have hrow := congrFun hmv ⟨0, Nat.succ_pos m⟩
      simp only [Pi.smul_apply, smul_eq_mul, schwarzMatrix_mulVec_apply, ↓reduceIte,
        hr1, ↓reduceDIte, zero_add, lt_irrefl, add_zero] at hrow
      change -b 0 * v 0 + v ⟨1, hr1⟩ = z * v 0 at hrow
      rw [hv0, mul_zero, zero_add, mul_zero] at hrow; exact hrow
    | more s ihs0 ihs1 =>
      intro hr2
      have hrow := congrFun hmv ⟨s + 1, by omega⟩
      rw [Pi.smul_apply, smul_eq_mul, schwarzMatrix_mulVec_apply,
        ite_eq_right (Nat.succ_ne_zero s), dite_eq_left hr2,
        dite_eq_left (Nat.succ_pos s), zero_add] at hrow
      simp only [Nat.add_sub_cancel, ihs0 (by omega), ihs1 (by omega), mul_zero, add_zero] at hrow
      exact hrow
  apply hv_ne; ext ⟨r, hr⟩; exact hzero r hr

/-- **Half-plane root localization** (Section 3.1, line 1000): for `1 ≤ k ≤ n` and `a : ℂ` with
`a ≠ 0`, every complex root `z : ℂ` of `besselLikePoly a n k` lies in `{z : ℂ | 0 < (z / a).re}`. -/
theorem re_div_pos_of_eval_besselLikePoly_eq_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {a z : ℂ} (ha : a ≠ 0) (hz : (besselLikePoly a n k).eval z = 0) :
    0 < (z / a).re := by
  have hw_root : (besselLikePoly (-1 : ℂ) n k).eval (-(z / a)) = 0 := by
    rw [← eval_besselLikePoly_neg_mul_eq_pow_mul ha n k (-(z / a)),
      show -a * -(z / a) = z by rw [neg_mul_neg, mul_div_cancel₀ z ha], hz, mul_zero]
  have hw := re_lt_zero_of_eval_besselLikePoly_neg_one_eq_zero hk1 hkn hw_root
  rw [Complex.neg_re, neg_lt_zero] at hw
  exact hw

end AuxPolynomialsAndZeros

/-! ### 5. Bessel Approximation as `n → ∞` for `a = -1 / n` -/

section BesselAsymptotics
private lemma tendsto_natCast_inv_atTop_zero (𝕜 : Type*) [RCLike 𝕜] :
    Tendsto (fun n : ℕ ↦ ((n : 𝕜))⁻¹) atTop (nhds 0) := by
  have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def, RCLike.ofReal_inv, RCLike.ofReal_natCast] using
    ((RCLike.continuous_ofReal (K := 𝕜)).tendsto 0).comp hreal

private lemma tendsto_finset_sum_atTop {α : Type*} (s : Finset α) (f : α → ℕ → ℝ) (l : α → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma tendsto_coeff_besselLikePoly_neg_inv_of_rclike (𝕜 : Type*) [RCLike 𝕜] (k j : ℕ) :
    Tendsto (fun n : ℕ ↦ (besselLikePoly (-(1 / (n : 𝕜))) n k).coeff j) atTop
      (nhds ((besselMonicPoly 𝕜 k).coeff j)) := by
  induction k using Nat.twoStepInduction generalizing j with
  | zero => simp [besselMonicPoly_zero]
  | one =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [besselLikePoly_one, besselMonicPoly_one,
      show -(1 / (n : 𝕜)) * (n : 𝕜) = -1 by field_simp [hn0], map_neg, map_one, sub_neg_eq_add]
  | more m ih0 ih1 =>
    have hcoeff_tend : Tendsto (fun n : ℕ ↦ (-(1 / (n : 𝕜))) ^ 2 *
        ((n : 𝕜) ^ 2 - ((m + 1 : ℕ) : 𝕜) ^ 2) / (4 * ((m + 1 : ℕ) : 𝕜) ^ 2 - 1))
        atTop (nhds ((4 * ((m + 1 : 𝕜)) ^ 2 - 1)⁻¹)) := by
      have hlim : Tendsto (fun n : ℕ ↦ 1 - ((m + 1 : ℕ) : 𝕜) ^ 2 * ((n : 𝕜)⁻¹) ^ 2) atTop
          (nhds (1 - ((m + 1 : ℕ) : 𝕜) ^ 2 * (0 : 𝕜) ^ 2)) :=
        tendsto_const_nhds.sub
          (((tendsto_natCast_inv_atTop_zero 𝕜).pow 2).const_mul (((m + 1 : ℕ) : 𝕜) ^ 2))
      rw [zero_pow two_ne_zero, mul_zero, sub_zero] at hlim
      have hnum : Tendsto (fun n : ℕ ↦ (-(1 / (n : 𝕜))) ^ 2 *
          ((n : 𝕜) ^ 2 - ((m + 1 : ℕ) : 𝕜) ^ 2)) atTop (nhds 1) := by
        refine hlim.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : 𝕜) ≠ 0)]
      simpa [div_eq_mul_inv, Nat.cast_succ] using hnum.mul_const ((4 * ((m + 1 : 𝕜)) ^ 2 - 1)⁻¹)
    simp_rw [besselLikePoly_add_two, besselMonicPoly_add_two, coeff_add, coeff_C_mul]
    cases j with
    | zero => simp only [coeff_X_mul_zero, zero_add]; simpa using hcoeff_tend.mul (ih0 0)
    | succ r =>
      simp only [coeff_X_mul]
      simpa [Nat.cast_succ] using (ih1 r).add (hcoeff_tend.mul (ih0 (r + 1)))

/-- **Coefficient-wise Bessel convergence over `ℝ`** (Section 3.3, lines 1446–1449): for fixed `k`
and `j`, `(besselLikePoly (-(1 / n)) n k).coeff j → (besselMonicPoly ℝ k).coeff j` as `n → ∞`. -/
theorem tendsto_coeff_besselLikePoly_neg_inv (k j : ℕ) :
    Tendsto (fun n : ℕ ↦ (besselLikePoly (-(1 / (n : ℝ))) n k).coeff j) atTop
      (nhds ((besselMonicPoly ℝ k).coeff j)) :=
  tendsto_coeff_besselLikePoly_neg_inv_of_rclike ℝ k j

/-- **Coefficient-wise Bessel convergence over `ℂ`** (Section 3.3, lines 1446–1449): for fixed `k`
and `j`, `(besselLikePoly (-(1 / n)) n k).coeff j → (besselMonicPoly ℂ k).coeff j` as `n → ∞`. -/
theorem tendsto_coeff_besselLikePoly_neg_inv_complex (k j : ℕ) :
    Tendsto (fun n : ℕ ↦ (besselLikePoly (-(1 / (n : ℂ))) n k).coeff j) atTop
      (nhds ((besselMonicPoly ℂ k).coeff j)) :=
  tendsto_coeff_besselLikePoly_neg_inv_of_rclike ℂ k j

/-- **Uniform convergence on compact subsets of `ℂ`** (Section 3.3, lines 1447–1448): for fixed
`k : ℕ`, `(besselLikePoly (-(1 / n)) n k).eval z` converges uniformly to
`(besselMonicPoly ℂ k).eval z` on every compact subset `K ⊆ ℂ`. -/
theorem tendstoUniformlyOn_eval_besselLikePoly_neg_inv (k : ℕ) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ (besselLikePoly (-(1 / (n : ℂ))) n k).eval z)
      (fun z ↦ (besselMonicPoly ℂ k).eval z) atTop K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set M : ℝ := max R 0
  have hM0 : 0 ≤ M := le_max_right R 0
  have hbound_z : ∀ z ∈ K, ‖z‖ ≤ M := fun z hz ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz : ‖z‖ ≤ R).trans
      (le_max_left R 0)
  have hdiff_bound : ∀ (n : ℕ) (z : ℂ), z ∈ K →
      dist ((besselLikePoly (-(1 / (n : ℂ))) n k).eval z) ((besselMonicPoly ℂ k).eval z) ≤
        ∑ j ∈ Finset.range (k + 1),
          ‖(besselLikePoly (-(1 / (n : ℂ))) n k).coeff j - (besselMonicPoly ℂ k).coeff j‖ *
            M ^ j := by
    intro n z hz
    rw [dist_eq_norm, ← eval_sub]
    have hdegQ : (besselLikePoly (-(1 / (n : ℂ))) n k - besselMonicPoly ℂ k).natDegree ≤ k :=
      natDegree_sub_le_iff_left (by simp) |>.mpr (by simp)
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdegQ)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_pow, coeff_sub]
    have hzM := hbound_z z hz
    gcongr
  have hsum_tend :
      Tendsto
        (fun n : ℕ ↦
          ∑ j ∈ Finset.range (k + 1),
            ‖(besselLikePoly (-(1 / (n : ℂ))) n k).coeff j - (besselMonicPoly ℂ k).coeff j‖ *
              M ^ j)
        atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ j ∈ Finset.range (k + 1), (0 : ℝ) * M ^ j by simp]
    refine tendsto_finset_sum_atTop (Finset.range (k + 1)) _ _ fun j _ ↦ ?_
    have hc : Tendsto (fun n : ℕ ↦
        (besselLikePoly (-(1 / (n : ℂ))) n k).coeff j - (besselMonicPoly ℂ k).coeff j)
        atTop (nhds 0) := by
      simpa using
        (tendsto_coeff_besselLikePoly_neg_inv_complex k j).sub_const ((besselMonicPoly ℂ k).coeff j)
    exact (tendsto_zero_iff_norm_tendsto_zero.mp hc).mul_const (M ^ j)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.mp hsum_tend).2 ε hε] with n hn z hz
  rw [dist_comm]; exact (hdiff_bound n z hz).trans_lt hn

private lemma tendsto_descFactorial_div_pow (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (nhds 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hfac : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (m : ℝ) * ((n : ℝ))⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub ((tendsto_natCast_inv_atTop_zero ℝ).const_mul (m : ℝ))
    have hmul := ih.mul hfac
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : m ≤ n), pow_succ]
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]

/-- **Moment limit for `a = -1 / n`** (Section 3.3, line 1489): for every `m : ℕ`,
`momentS n (-(1 / n)) m → (-2)^m / (m + 1)!` as `n → ∞`. -/
theorem tendsto_momentS_neg_inv (m : ℕ) :
    Tendsto (fun n : ℕ ↦ momentS n (-(1 / (n : ℝ))) m) atTop
      (nhds ((-2 : ℝ) ^ m / ((m + 1).factorial : ℝ))) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      momentS n (-(1 / (n : ℝ))) m =
        ∑ k ∈ Finset.Icc 1 (m + 1),
          (-1 : ℝ) ^ m * (2 : ℝ) ^ (k - 1) * (m.choose (k - 1) : ℝ) / (k.factorial : ℝ) *
            ((n.descFactorial k : ℝ) / (n : ℝ) ^ k) * (((n : ℝ))⁻¹) ^ (m + 1 - k) := by
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [momentS_apply,
      ← Finset.sum_subset (Finset.Icc_subset_Icc_right hn) (fun k hk hnot ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [Finset.mem_Icc, not_and, not_le] at hnot
        rw [Nat.choose_eq_zero_of_lt (by have := hnot hk1; omega)]; simp),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
    have hch : (n.choose k : ℝ) = (n.descFactorial k : ℝ) / (k.factorial : ℝ) := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero), mul_comm]
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    have hneg : -(-(1 / (n : ℝ))) ^ (m + 1) = (-1 : ℝ) ^ m / (n : ℝ) ^ (m + 1) := by
      rw [show -(1 / (n : ℝ)) = (-1 : ℝ) * (n : ℝ)⁻¹ by ring, mul_pow, pow_succ (-1 : ℝ) m,
        inv_pow, div_eq_mul_inv]; ring
    have hpow : (n : ℝ) ^ (m + 1) = (n : ℝ) ^ k * (n : ℝ) ^ (m + 1 - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    rw [hneg, hch, hpow, inv_pow]
    field_simp [hn0, Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  have hsum := tendsto_finset_sum_atTop (Finset.Icc 1 (m + 1)) (fun k n ↦
    (-1 : ℝ) ^ m * (2 : ℝ) ^ (k - 1) * (m.choose (k - 1) : ℝ) / (k.factorial : ℝ) *
      ((n.descFactorial k : ℝ) / (n : ℝ) ^ k) * (((n : ℝ))⁻¹) ^ (m + 1 - k))
    (fun k ↦ if k = m + 1 then (-2 : ℝ) ^ m / ((m + 1).factorial : ℝ) else 0) fun k hk ↦ by
      set c : ℝ := (-1 : ℝ) ^ m * (2 : ℝ) ^ (k - 1) * (m.choose (k - 1) : ℝ) / (k.factorial : ℝ)
      have hbase := (tendsto_descFactorial_div_pow k).const_mul c
      by_cases hkm : k = m + 1
      · subst hkm; rw [ite_eq_left rfl]
        have hc_eq : c * 1 = (-2 : ℝ) ^ m / ((m + 1).factorial : ℝ) := by
          dsimp only [c]
          rw [Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, mul_one, mul_one, ← mul_pow,
            show (-1 : ℝ) * 2 = -2 by ring]
        simpa [hc_eq] using hbase
      · rw [ite_eq_right hkm]
        have hpos : 0 < m + 1 - k := by have := (Finset.mem_Icc.mp hk).2; omega
        have hpow0 : Tendsto (fun n : ℕ ↦ (((n : ℝ))⁻¹) ^ (m + 1 - k)) atTop (nhds 0) := by
          simpa [zero_pow hpos.ne'] using (tendsto_natCast_inv_atTop_zero ℝ).pow (m + 1 - k)
        simpa using hbase.mul hpow0
  rw [show (-2 : ℝ) ^ m / ((m + 1).factorial : ℝ) = ∑ k ∈ Finset.Icc 1 (m + 1),
      if k = m + 1 then (-2 : ℝ) ^ m / ((m + 1).factorial : ℝ) else 0 by
    rw [Finset.sum_ite_eq']; simp]
  exact hsum.congr' (hev.mono fun _ h ↦ h.symm)

end BesselAsymptotics
end
end Papers.arxiv_2406_11032
