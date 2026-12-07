module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezgi Polat, Yilmaz Simsek, "Formulas of
   special polynomials involving Bernoulli polynomials derived from matrix equations and Laplace
   transform", arXiv:2406.08503 (v1), https://arxiv.org/abs/2406.08503. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import PaperLib.Combinatorics.Enumerative.WeightedStirling
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Array Polynomials, Stirling--Bernoulli Identities, and Determinant Formula

This module formalizes the array-polynomial, Stirling-number, generating-function, and determinant
identities for Bernoulli numbers and Bernoulli polynomials from Section 1 and Section 6 of Polat
and Simsek (`arXiv:2406.08503v1`), together with explicit counterexamples and sharp repairs for
summation-range and variable-substitution discrepancies in the source formulas:

* array polynomials $S_v^m(x)$ defined via Carlitz's weighted Stirling numbers of the second kind,
  along with their binomial-Stirling expansion and formal and complex exponential generating
  functions;
* formal power-series and convergent complex generating-function identities on
  $0 < \|u\| < \log 2$ relating shifted Bernoulli polynomials $B_n(a - i b)$ to the logarithmic
  expansion of $u e^{-u a} / (1 - e^{-u})$;
* the signed Stirling-first identity $\frac{(-1)^n n!}{n + 1} = \sum_{v=0}^n s(n, v) B_v$,
  Stirling-inverted representations of $B_m(a)$ via Stirling numbers of the second kind and array
  polynomials, and the double-sum expansion of $B_m(a)$ and shifted Bernoulli sums in terms of
  $s(n, v)$, $B_v$, and $S_n^m(a)$;
* the $n \times n$ Hessenberg reciprocal-factorial determinant formula
  $B_n = (-1)^n n! \det(H_n)$.

## Main declarations

- `Papers.arxiv_2406_08503.arrayPoly`, `Papers.arxiv_2406_08503.arrayPoly_def`,
  `Papers.arxiv_2406_08503.arrayPoly_eq_sum_choose`,
  `Papers.arxiv_2406_08503.arrayPoly_eq_zero_of_lt`,
  `Papers.arxiv_2406_08503.arrayPoly_self`,
  `Papers.arxiv_2406_08503.arrayPoly_zero_right`,
  `Papers.arxiv_2406_08503.hasSum_arrayPoly_div_factorial`,
  `Papers.arxiv_2406_08503.arrayPoly_powerSeries_eq`: array polynomials $S_v^m(x)$ and their
  exponential generating series.
- `Papers.arxiv_2406_08503.bernoulliPolySeries`,
  `Papers.arxiv_2406_08503.bernoulliPolySeries_mul_exp_sub_one`,
  `Papers.arxiv_2406_08503.bernoulliPolySeries_formal_eq_six_one`,
  `Papers.arxiv_2406_08503.bernoulliPolySeries_formal_eq_six_two`,
  `Papers.arxiv_2406_08503.hasSum_bernoulli_neg_mul_exp`,
  `Papers.arxiv_2406_08503.exp_mul_tsum_bernoulli_neg`,
  `Papers.arxiv_2406_08503.hasSum_exp_mul_one_sub_exp_pow_div`,
  `Papers.arxiv_2406_08503.exp_mul_tsum_one_sub_exp_pow_div_eq`: formal and complex shifted
  Bernoulli and logarithmic generating identities.
- `Papers.arxiv_2406_08503.neg_one_pow_mul_factorial_div_succ_eq_sum_signedStirlingFirst`,
  `Papers.arxiv_2406_08503.bernoulli_eval_eq_sum_stirlingSecond`,
  `Papers.arxiv_2406_08503.errata_theorem3_literal_bounds`,
  `Papers.arxiv_2406_08503.sum_arrayPoly_eq_bernoulli_eval`,
  `Papers.arxiv_2406_08503.sum_arrayPoly_eq_sum_choose_bernoulli`,
  `Papers.arxiv_2406_08503.errata_eq_afI2_literal`,
  `Papers.arxiv_2406_08503.sum_stirlingSecond_eq_sum_arrayPoly`,
  `Papers.arxiv_2406_08503.errata_eq_afI0_literal`,
  `Papers.arxiv_2406_08503.bernoulli_eval_eq_sum_signedStirlingFirst_arrayPoly`,
  `Papers.arxiv_2406_08503.sum_choose_I_mul_bernoulli_eq_sum_signedStirlingFirst_arrayPoly`:
  Stirling--Bernoulli--array identities and counterexamples to unadjusted source index bounds.
- `Papers.arxiv_2406_08503.bernoulliDetMatrix`,
  `Papers.arxiv_2406_08503.bernoulliDetMatrix_apply`,
  `Papers.arxiv_2406_08503.bernoulli_eq_det`: Hessenberg reciprocal-factorial determinant formula
  for Bernoulli numbers.

## Source correspondence

Source file: `main.tex` (`arXiv:2406.08503v1`):

- Section 1, Eq. `(1.5)` (`main.tex:134–137`): `arrayPoly`, `arrayPoly_def`,
  `arrayPoly_eq_sum_choose`, `arrayPoly_eq_zero_of_lt`, `arrayPoly_self`, `arrayPoly_zero_right`,
  `hasSum_arrayPoly_div_factorial`, `arrayPoly_powerSeries_eq`.
- Section 6, Eqs. `(6.1)`–`(6.2)` (`main.tex:718–726`): `bernoulliPolySeries`,
  `bernoulliPolySeries_mul_exp_sub_one`, `bernoulliPolySeries_formal_eq_six_one`,
  `bernoulliPolySeries_formal_eq_six_two`, `hasSum_bernoulli_neg_mul_exp`,
  `exp_mul_tsum_bernoulli_neg`, `hasSum_exp_mul_one_sub_exp_pow_div`,
  `exp_mul_tsum_one_sub_exp_pow_div_eq`.
- Section 6, Theorem 3 / Eq. `(6.3)` (`main.tex:748–754`): `bernoulli_eval_eq_sum_stirlingSecond`
  (repaired bounds $0 \le v \le m$ and $1 \le n \le v + 1$), `errata_theorem3_literal_bounds`.
- Section 6, Eq. `(6.4)` (`main.tex:767–771`): `sum_arrayPoly_eq_bernoulli_eval`,
  `sum_arrayPoly_eq_sum_choose_bernoulli` (repaired upper limit $m + 1$ and argument $a$),
  `errata_eq_afI2_literal`.
- Section 6, Eq. `(6.5)` (`main.tex:774–778`): `sum_stirlingSecond_eq_sum_arrayPoly` (repaired
  bounds and argument $a$), `errata_eq_afI0_literal`.
- Section 6, Eq. `(6.6)` and Theorem 4 / Eq. `(6.7)` (`main.tex:780–797`):
  `neg_one_pow_mul_factorial_div_succ_eq_sum_signedStirlingFirst`,
  `bernoulli_eval_eq_sum_signedStirlingFirst_arrayPoly`,
  `sum_choose_I_mul_bernoulli_eq_sum_signedStirlingFirst_arrayPoly`.
- Section 6, determinant formula (`main.tex:940–949`): `bernoulliDetMatrix`,
  `bernoulliDetMatrix_apply`, `bernoulli_eq_det`.

## Formalization notes

- In Theorem 3 / Eq. `(6.3)` (`main.tex:748–754`), the summation limits are written as
  $\sum_{v=1}^{m} \sum_{n=1}^{v}$ instead of $\sum_{v=0}^{m} \sum_{n=1}^{v+1}$, omitting both the
  $v = 0$ term ($a^m$) and the diagonal $n = v + 1$ term ($S_2(v, v) = 1$). At $m = 1, a = 1$, the
  literal sum evaluates to $0$ whereas $B_1(1) = 1/2$ (`errata_theorem3_literal_bounds`).
- In Eq. `(6.4)` (`main.tex:767–771`), the left-hand sum stops at $n = m$ instead of $n = m + 1$
  and evaluates $S_{n-1}^m$ at $x = a + i b$ rather than $a$. At $m = 1, a = b = 1, x = 1 + i$,
  the literal left-hand side equals $1 + i$ whereas the right-hand side equals $1/2$
  (`errata_eq_afI2_literal`).
- In Eq. `(6.5)` (`main.tex:774–778`), the left-hand side inherits the truncated bounds
  $\sum_{v=1}^{m} \sum_{n=1}^{v}$ and the right-hand side evaluates $S_n^m$ at $x$ rather than $a$.
  At $m = 1, a = b = 1, x = 1 + i$, the literal left-hand side equals $0$ whereas the right-hand
  side equals $1/2 + i$ (`errata_eq_afI0_literal`).
-/

public section

namespace Papers.arxiv_2406_08503

open Finset

/-! ### Array polynomials and exponential generating functions -/

/-- The array polynomial $S_v^m(x)$ of degree $m$ and order $v$ over a commutative ring $R$,
defined via Carlitz's weighted Stirling numbers of the second kind. -/
noncomputable def arrayPoly {R : Type*} [CommRing R] (m v : ℕ) (x : R) : R :=
  weightedStirlingSecond m v x

/-- Definitional unfolding of `arrayPoly` in terms of `weightedStirlingSecond`. -/
theorem arrayPoly_def {R : Type*} [CommRing R] (m v : ℕ) (x : R) :
    arrayPoly m v x = weightedStirlingSecond m v x := by rfl

/-- Binomial-Stirling expansion
$S_v^m(x) = \sum_{k=0}^{m} \binom{m}{k} S_2(k, v)\, x^{m - k}$. -/
theorem arrayPoly_eq_sum_choose {R : Type*} [CommRing R] (m v : ℕ) (x : R) :
    arrayPoly m v x =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : R) * (Nat.stirlingSecond k v : R) * x ^ (m - k) :=
  weightedStirlingSecond_def m v x

/-- Vanishing of array polynomials $S_v^m(x) = 0$ for $m < v$. -/
theorem arrayPoly_eq_zero_of_lt {R : Type*} [CommRing R] {m v : ℕ} (h : m < v) (x : R) :
    arrayPoly m v x = 0 :=
  weightedStirlingSecond_eq_zero_of_lt h x

/-- Diagonal evaluation $S_m^m(x) = 1$. -/
theorem arrayPoly_self {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    arrayPoly m m x = 1 :=
  weightedStirlingSecond_self m x

/-- Zero-order evaluation $S_0^m(x) = x^m$. -/
theorem arrayPoly_zero_right {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    arrayPoly m 0 x = x ^ m :=
  weightedStirlingSecond_zero_right m x

/-- Complex exponential generating function
$\sum_{m=0}^{\infty} S_v^m(x) \frac{t^m}{m!} = \frac{(e^t - 1)^v e^{tx}}{v!}$ for the array
polynomials. -/
theorem hasSum_arrayPoly_div_factorial (v : ℕ) (x t : ℂ) :
    HasSum (fun m : ℕ ↦ arrayPoly m v x * t ^ m / (m.factorial : ℂ))
      ((1 / (v.factorial : ℂ)) * (Complex.exp t - 1) ^ v * Complex.exp (t * x)) := by
  have hterm : ∀ j ∈ Finset.range (v + 1),
      HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ (v - j) * (v.choose j : ℂ) *
          (((x + (j : ℂ)) * t) ^ m / (m.factorial : ℂ)))
        ((-1 : ℂ) ^ (v - j) * (v.choose j : ℂ) * Complex.exp ((x + (j : ℂ)) * t)) := by
    intro j _
    have hexp := NormedSpace.expSeries_div_hasSum_exp ((x + (j : ℂ)) * t)
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    exact hexp.mul_left _
  have hsum := (hasSum_sum hterm).mul_left (1 / (v.factorial : ℂ))
  have hv_ne : (v.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero v)
  have hsum_eq : (∑ j ∈ Finset.range (v + 1),
      (-1 : ℂ) ^ (v - j) * (v.choose j : ℂ) * Complex.exp ((x + (j : ℂ)) * t)) =
      (Complex.exp t - 1) ^ v * Complex.exp (t * x) := by
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_mul, Complex.exp_add, mul_comm x t, ← Complex.exp_nat_mul]
    ring
  rw [hsum_eq, ← mul_assoc] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have hmul : (∑ j ∈ Finset.range (v + 1), (-1 : ℂ) ^ (v - j) * (v.choose j : ℂ) *
      (((x + (j : ℂ)) * t) ^ m / (m.factorial : ℂ))) =
      ((∑ j ∈ Finset.range (v + 1),
        (-1 : ℂ) ^ (v - j) * (v.choose j : ℂ) * (x + (j : ℂ)) ^ m) * t ^ m) /
      (m.factorial : ℂ) := by
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]
    ring
  rw [hmul]
  have halt := factorial_mul_weightedStirlingSecond_eq_alternating_sum m v x
  rw [← arrayPoly_def] at halt
  rw [← halt]
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hv_ne, hm_ne]

/-- Formal exponential generating series
$\sum_{m=0}^{\infty} S_v^m(x) \frac{X^m}{m!} = \frac{1}{v!} (e^X - 1)^v e^{x X}$ in
$R\llbracket X \rrbracket$. -/
theorem arrayPoly_powerSeries_eq {R : Type*} [CommRing R] [Algebra ℚ R] (v : ℕ) (x : R) :
    (PowerSeries.mk fun m ↦ algebraMap ℚ R (1 / (m.factorial : ℚ)) * arrayPoly m v x) =
      algebraMap ℚ R (1 / (v.factorial : ℚ)) •
        ((PowerSeries.exp R - 1) ^ v * PowerSeries.rescale x (PowerSeries.exp R)) := by
  rw [← smul_mul_assoc, ← PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow]
  ext m
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k j ↦ PowerSeries.coeff k (PowerSeries.stirlingSecondPow R v) *
        PowerSeries.coeff j (PowerSeries.rescale x (PowerSeries.exp R))) m,
    arrayPoly_eq_sum_choose, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_stirlingSecondPow, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hch : ((m.choose k : ℚ) / (m.factorial : ℚ)) =
      (1 / (k.factorial : ℚ)) * (1 / ((m - k).factorial : ℚ)) := by
    have hnat : (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) =
        (m.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmk_ne : ((m - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
    field_simp [hm_ne, hk_ne, hmk_ne]
    linarith
  have hchR := congrArg (algebraMap ℚ R) hch
  simp only [div_eq_mul_inv, one_mul, map_mul, map_natCast] at hchR ⊢
  calc
    algebraMap ℚ R (m.factorial : ℚ)⁻¹ *
        ((m.choose k : R) * (Nat.stirlingSecond k v : R) * x ^ (m - k))
        = ((m.choose k : R) * algebraMap ℚ R (m.factorial : ℚ)⁻¹) *
            ((Nat.stirlingSecond k v : R) * x ^ (m - k)) := by ring
    _ = (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * algebraMap ℚ R ((m - k).factorial : ℚ)⁻¹) *
            ((Nat.stirlingSecond k v : R) * x ^ (m - k)) := by
          rw [hchR]
    _ = ((Nat.stirlingSecond k v : R) * algebraMap ℚ R (k.factorial : ℚ)⁻¹) *
            (x ^ (m - k) * algebraMap ℚ R ((m - k).factorial : ℚ)⁻¹) := by ring

/-! ### Formal and complex shifted Bernoulli and logarithmic generating identities -/

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} B_n(x) \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the Bernoulli
polynomials at $x \in R$. -/
noncomputable def bernoulliPolySeries (R : Type*) [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries R :=
  PowerSeries.mk fun n ↦
    Polynomial.aeval x (Polynomial.bernoulli n) * algebraMap ℚ R (1 / (n.factorial : ℚ))

/-- Definitional unfolding of `bernoulliPolySeries`. -/
theorem bernoulliPolySeries_def (R : Type*) [CommRing R] [Algebra ℚ R] (x : R) :
    bernoulliPolySeries R x =
      PowerSeries.mk fun n ↦
        Polynomial.aeval x (Polynomial.bernoulli n) * algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
  rfl

/-- Fundamental formal generating equation
$\left(\sum_{n=0}^{\infty} B_n(x) \frac{X^n}{n!}\right)(e^X - 1) = X e^{x X}$ in
$R\llbracket X \rrbracket$. -/
theorem bernoulliPolySeries_mul_exp_sub_one {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    bernoulliPolySeries R x * (PowerSeries.exp R - 1) =
      PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp R) := by
  have h := Polynomial.bernoulli_generating_function x
  have hser : (PowerSeries.mk fun n ↦ Polynomial.aeval x ((1 / n.factorial : ℚ) •
      Polynomial.bernoulli n)) = bernoulliPolySeries R x := by
    ext n
    simp only [PowerSeries.coeff_mk, bernoulliPolySeries, Algebra.smul_def,
      ← Polynomial.C_eq_algebraMap, Polynomial.aeval_mul, Polynomial.aeval_C, mul_comm]
  rwa [hser] at h

/-- Formal power-series form of the shifted Bernoulli generating identity:
$\left(e^{-ib X} \sum_{n=0}^{\infty} (-1)^n B_n(a - ib) \frac{X^n}{n!}\right)(1 - e^{-X}) =
X e^{-a X}$ in $R\llbracket X \rrbracket$. -/
theorem bernoulliPolySeries_formal_eq_six_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (a ib : R) :
    PowerSeries.rescale (-ib) (PowerSeries.exp R) *
        PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib)) *
        (1 - PowerSeries.evalNegHom (PowerSeries.exp R)) =
      PowerSeries.X * PowerSeries.rescale (-a) (PowerSeries.exp R) := by
  have h := congrArg PowerSeries.evalNegHom (bernoulliPolySeries_mul_exp_sub_one (a - ib))
  simp only [map_mul, map_sub, map_one, PowerSeries.evalNegHom_X] at h
  have hres : PowerSeries.evalNegHom (PowerSeries.rescale (a - ib) (PowerSeries.exp R)) =
      PowerSeries.rescale (-a + ib) (PowerSeries.exp R) := by
    rw [PowerSeries.evalNegHom, PowerSeries.rescale_rescale,
      show (a - ib) * -1 = -a + ib by ring]
  rw [hres, ← PowerSeries.exp_mul_exp_eq_exp_add (-a) ib] at h
  have hneg : PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib)) *
      (1 - PowerSeries.evalNegHom (PowerSeries.exp R)) =
      PowerSeries.X * (PowerSeries.rescale (-a) (PowerSeries.exp R) *
        PowerSeries.rescale ib (PowerSeries.exp R)) := by
    calc
      PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib)) *
          (1 - PowerSeries.evalNegHom (PowerSeries.exp R))
          = -(PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib)) *
              (PowerSeries.evalNegHom (PowerSeries.exp R) - 1)) := by ring
      _ = -((-PowerSeries.X) * (PowerSeries.rescale (-a) (PowerSeries.exp R) *
              PowerSeries.rescale ib (PowerSeries.exp R))) := by rw [h]
      _ = PowerSeries.X * (PowerSeries.rescale (-a) (PowerSeries.exp R) *
              PowerSeries.rescale ib (PowerSeries.exp R)) := by ring
  calc
    PowerSeries.rescale (-ib) (PowerSeries.exp R) *
        PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib)) *
        (1 - PowerSeries.evalNegHom (PowerSeries.exp R))
        = PowerSeries.rescale (-ib) (PowerSeries.exp R) *
            (PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib)) *
              (1 - PowerSeries.evalNegHom (PowerSeries.exp R))) := by ring
    _ = PowerSeries.rescale (-ib) (PowerSeries.exp R) *
            (PowerSeries.X * (PowerSeries.rescale (-a) (PowerSeries.exp R) *
              PowerSeries.rescale ib (PowerSeries.exp R))) := by rw [hneg]
    _ = PowerSeries.X * PowerSeries.rescale (-a) (PowerSeries.exp R) *
            (PowerSeries.rescale (-ib) (PowerSeries.exp R) *
              PowerSeries.rescale ib (PowerSeries.exp R)) := by ring
    _ = PowerSeries.X * PowerSeries.rescale (-a) (PowerSeries.exp R) := by
          rw [PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel]
          simp

private lemma powerSeries_X_mul_right_cancel {R : Type*} [CommRing R] {f g : PowerSeries R}
    (h : PowerSeries.X * f = PowerSeries.X * g) : f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff (n + 1)) h
  simpa only [PowerSeries.coeff_succ_X_mul] using hn

private lemma one_sub_evalNegHom_exp_factor {R : Type*} [CommRing R] [Algebra ℚ R] :
    ∃ U : PowerSeries R, IsUnit U ∧
      (1 - PowerSeries.evalNegHom (PowerSeries.exp R)) = PowerSeries.X * U := by
  refine ⟨PowerSeries.mk fun n ↦
    algebraMap ℚ R ((-1 : ℚ) ^ n / ((n + 1).factorial : ℚ)), ?_, ?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, pow_zero,
      zero_add, Nat.factorial_one, Nat.cast_one, div_one, map_one]
    exact isUnit_one
  · ext n
    cases n with
    | zero =>
      rw [PowerSeries.evalNegHom, map_sub, PowerSeries.coeff_rescale]
      simp
    | succ n =>
      simp only [map_sub, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
        PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, zero_sub,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      have hpow : (-1 : R) ^ (n + 1) = -((-1 : R) ^ n) := by rw [pow_succ]; ring
      rw [hpow, neg_mul, neg_neg, one_div, div_eq_mul_inv, map_mul, map_pow, map_neg, map_one]

/-- Formal power-series logarithmic identity:
$e^{-a X} \sum_{n=0}^{\infty} \frac{(1 - e^{-X})^n}{n + 1} =
e^{-ib X} \sum_{n=0}^{\infty} (-1)^n B_n(a - ib) \frac{X^n}{n!}$ in $R\llbracket X \rrbracket$. -/
theorem bernoulliPolySeries_formal_eq_six_two {R : Type*} [CommRing R] [Algebra ℚ R]
    (a ib : R) :
    PowerSeries.rescale (-a) (PowerSeries.exp R) *
        (PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n + 1 : ℚ))).subst
          (1 - PowerSeries.evalNegHom (PowerSeries.exp R)) =
      PowerSeries.rescale (-ib) (PowerSeries.exp R) *
        PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib)) := by
  let Y : PowerSeries R := 1 - PowerSeries.evalNegHom (PowerSeries.exp R)
  let H : PowerSeries R := PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n + 1 : ℚ))
  let G : PowerSeries R := PowerSeries.mk fun n ↦ algebraMap ℚ R ((-1 : ℚ) ^ n / (n + 1 : ℚ))
  have hY0 : PowerSeries.constantCoeff Y = 0 := by
    simp [Y, PowerSeries.evalNegHom, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_rescale]
  have hYsub : PowerSeries.HasSubst Y := PowerSeries.HasSubst.of_constantCoeff_zero' hY0
  have hnegX : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries R) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hnegY : PowerSeries.HasSubst (-Y) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hY0])
  have hlog : PowerSeries.log R = PowerSeries.X * G := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      simp only [PowerSeries.coeff_log, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_succ,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, G]
      congr 2
      rw [show n + 1 + 1 = n + 2 by omega, pow_add]
      norm_num
  have hG : G = H.subst (-PowerSeries.X) := by
    have hresc : PowerSeries.rescale (-1 : R) H = G := by
      ext n
      simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, H, G]
      rw [one_div, div_eq_mul_inv, map_mul, map_pow, map_neg, map_one]
    rw [← hresc, PowerSeries.rescale_eq_subst, neg_one_smul]
  have hnegY_eq : -Y = (PowerSeries.exp R - 1).subst (-PowerSeries.X) := by
    have hexp_neg : PowerSeries.evalNegHom (PowerSeries.exp R) =
        (PowerSeries.exp R).subst (-PowerSeries.X) := by
      rw [PowerSeries.evalNegHom, PowerSeries.rescale_eq_subst, neg_one_smul]
    rw [PowerSeries.subst_sub hnegX, ← hexp_neg, ← PowerSeries.coe_substAlgHom hnegX, map_one]
    dsimp only [Y]
    ring
  have hway1 : (PowerSeries.log R).subst (-Y) = -PowerSeries.X := by
    rw [hnegY_eq, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hnegX,
      PowerSeries.subst_log_exp_sub_one R, PowerSeries.subst_X hnegX]
  have hway2 : (PowerSeries.log R).subst (-Y) = -(Y * H.subst Y) := by
    have hnegX_negY : (-PowerSeries.X : PowerSeries R).subst (-Y) = Y := by
      rw [← PowerSeries.coe_substAlgHom hnegY, map_neg, PowerSeries.substAlgHom_X, neg_neg]
    rw [hlog, PowerSeries.subst_mul hnegY, PowerSeries.subst_X hnegY, hG,
      PowerSeries.subst_comp_subst_apply hnegX hnegY, hnegX_negY]
    ring
  have hYH : Y * H.subst Y = PowerSeries.X := by
    have h := hway1.symm.trans hway2
    exact neg_inj.mp h.symm
  have hmul : (PowerSeries.rescale (-a) (PowerSeries.exp R) * H.subst Y) * Y =
      (PowerSeries.rescale (-ib) (PowerSeries.exp R) *
        PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib))) * Y := by
    calc
      (PowerSeries.rescale (-a) (PowerSeries.exp R) * H.subst Y) * Y
          = PowerSeries.rescale (-a) (PowerSeries.exp R) * (Y * H.subst Y) := by ring
      _ = PowerSeries.X * PowerSeries.rescale (-a) (PowerSeries.exp R) := by rw [hYH, mul_comm]
      _ = (PowerSeries.rescale (-ib) (PowerSeries.exp R) *
            PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib))) * Y :=
          (bernoulliPolySeries_formal_eq_six_one a ib).symm
  obtain ⟨U, hU, hYU⟩ := one_sub_evalNegHom_exp_factor (R := R)
  obtain ⟨u, rfl⟩ := hU
  let uPS : PowerSeries R := (u : PowerSeries R)
  have hYU' : Y = PowerSeries.X * uPS := hYU
  have hmul_u : (PowerSeries.rescale (-a) (PowerSeries.exp R) * H.subst Y) *
      (PowerSeries.X * uPS) =
      (PowerSeries.rescale (-ib) (PowerSeries.exp R) *
        PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib))) * (PowerSeries.X * uPS) := by
    calc
      (PowerSeries.rescale (-a) (PowerSeries.exp R) * H.subst Y) * (PowerSeries.X * uPS)
          = (PowerSeries.rescale (-a) (PowerSeries.exp R) * H.subst Y) * Y :=
            congrArg ((PowerSeries.rescale (-a) (PowerSeries.exp R) * H.subst Y) * ·) hYU'.symm
      _ = (PowerSeries.rescale (-ib) (PowerSeries.exp R) *
            PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib))) * Y := hmul
      _ = (PowerSeries.rescale (-ib) (PowerSeries.exp R) *
            PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib))) * (PowerSeries.X * uPS) :=
            congrArg ((PowerSeries.rescale (-ib) (PowerSeries.exp R) *
              PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib))) * ·) hYU'
  have hmul' : PowerSeries.X * (PowerSeries.rescale (-a) (PowerSeries.exp R) * H.subst Y * uPS) =
      PowerSeries.X * (PowerSeries.rescale (-ib) (PowerSeries.exp R) *
        PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib)) * uPS) := by
    calc
      PowerSeries.X * (PowerSeries.rescale (-a) (PowerSeries.exp R) * H.subst Y * uPS)
          = (PowerSeries.X * (PowerSeries.rescale (-a) (PowerSeries.exp R) * H.subst Y)) *
              uPS := (mul_assoc _ _ _).symm
      _ = ((PowerSeries.rescale (-a) (PowerSeries.exp R) * H.subst Y) * PowerSeries.X) *
              uPS := by rw [mul_comm PowerSeries.X]
      _ = (PowerSeries.rescale (-a) (PowerSeries.exp R) * H.subst Y) *
              (PowerSeries.X * uPS) := mul_assoc _ _ _
      _ = (PowerSeries.rescale (-ib) (PowerSeries.exp R) *
              PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib))) *
            (PowerSeries.X * uPS) := hmul_u
      _ = ((PowerSeries.rescale (-ib) (PowerSeries.exp R) *
              PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib))) * PowerSeries.X) *
              uPS := (mul_assoc _ _ _).symm
      _ = (PowerSeries.X * (PowerSeries.rescale (-ib) (PowerSeries.exp R) *
              PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib)))) *
              uPS := by rw [mul_comm _ PowerSeries.X]
      _ = PowerSeries.X * (PowerSeries.rescale (-ib) (PowerSeries.exp R) *
              PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib)) * uPS) :=
            mul_assoc _ _ _
  have hU_eq : PowerSeries.rescale (-a) (PowerSeries.exp R) * H.subst Y * (u : PowerSeries R) =
      PowerSeries.rescale (-ib) (PowerSeries.exp R) *
        PowerSeries.evalNegHom (bernoulliPolySeries R (a - ib)) * (u : PowerSeries R) :=
    powerSeries_X_mul_right_cancel hmul'
  exact (Units.mul_left_inj u).mp hU_eq

private lemma norm_exp_sub_one_le_exp_norm_sub_one (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
  have hC : HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have hC1 : HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1).factorial : ℂ)) (Complex.exp z - 1) := by
    simpa using (hasSum_nat_add_iff' 1).2 hC
  have hC_norm :
      HasSum (fun n : ℕ ↦ (‖z‖ : ℂ) ^ n / (n.factorial : ℂ)) (Complex.exp (‖z‖ : ℂ)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (‖z‖ : ℂ)
  have hR : HasSum (fun n : ℕ ↦ ‖z‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖z‖) := by
    have hCr := Complex.reCLM.hasSum hC_norm
    simpa [← Complex.ofReal_exp, ← Complex.ofReal_pow] using hCr
  have hR1 : HasSum (fun n : ℕ ↦ ‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp ‖z‖ - 1) := by
    simpa using (hasSum_nat_add_iff' 1).2 hR
  have hnorm (n : ℕ) :
      ‖z ^ (n + 1) / ((n + 1).factorial : ℂ)‖ = ‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    rw [norm_div, norm_pow, Complex.norm_natCast]
  have hsum : Summable (fun n : ℕ ↦ ‖z ^ (n + 1) / ((n + 1).factorial : ℂ)‖) := by
    simpa only [hnorm] using hR1.summable
  calc
    ‖Complex.exp z - 1‖ = ‖∑' n : ℕ, z ^ (n + 1) / ((n + 1).factorial : ℂ)‖ := by rw [hC1.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖z ^ (n + 1) / ((n + 1).factorial : ℂ)‖ := norm_tsum_le_tsum_norm hsum
    _ = ∑' n : ℕ, ‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ) := by simp_rw [hnorm]
    _ = Real.exp ‖z‖ - 1 := hR1.tsum_eq

private lemma norm_lt_two_pi_of_lt_log_two {u : ℂ} (hu : ‖u‖ < Real.log 2) :
    ‖-u‖ < 2 * Real.pi := by
  rw [norm_neg]
  linarith [Real.log_two_lt_d9, Real.two_le_pi]

/-- Convergent series form of the shifted Bernoulli generating identity for
$0 < \|u\| < \log 2$. -/
theorem hasSum_bernoulli_neg_mul_exp (a b : ℂ) {u : ℂ} (hu0 : 0 < ‖u‖) (hu : ‖u‖ < Real.log 2) :
    HasSum
      (fun n : ℕ ↦
        Complex.exp (-u * (Complex.I * b)) *
          ((-1 : ℂ) ^ n * Polynomial.aeval (a - Complex.I * b) (Polynomial.bernoulli n) *
            u ^ n / (n.factorial : ℂ)))
      (u * Complex.exp (-u * a) / (1 - Complex.exp (-u))) := by
  have hne : -u ≠ 0 := neg_ne_zero.mpr (norm_pos_iff.mp hu0)
  have hrad : ‖-u‖ < 2 * Real.pi := norm_lt_two_pi_of_lt_log_two hu
  have hbase := (Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial
    (a - Complex.I * b) hrad).mul_left (Complex.exp (-u * (Complex.I * b)))
  convert hbase.congr_fun fun n ↦ ?_ using 1
  · rw [Bernoulli.bernoulliGenKernel_of_ne_zero _ hne]
    have hexp : Complex.exp (-u * (Complex.I * b)) * Complex.exp ((a - Complex.I * b) * (-u)) =
        Complex.exp (-u * a) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have hden : -(1 - Complex.exp (-u)) = Complex.exp (-u) - 1 := by ring
    calc
      u * Complex.exp (-u * a) / (1 - Complex.exp (-u))
          = (-(u * Complex.exp (-u * a))) / -(1 - Complex.exp (-u)) :=
              (neg_div_neg_eq _ _).symm
      _ = (-(u * Complex.exp (-u * a))) / (Complex.exp (-u) - 1) := by rw [hden]
      _ = Complex.exp (-u * (Complex.I * b)) *
            ((-u) * Complex.exp ((a - Complex.I * b) * (-u)) / (Complex.exp (-u) - 1)) := by
            rw [← hexp]
            ring
  · rw [neg_pow u n]
    ring

/-- Analytic shifted Bernoulli generating formula
$\frac{u e^{-ua}}{1 - e^{-u}} = e^{-u i b} \sum_{n=0}^{\infty} (-1)^n B_n(a - i b) \frac{u^n}{n!}$
on $0 < \|u\| < \log 2$. -/
theorem exp_mul_tsum_bernoulli_neg (a b : ℂ) {u : ℂ} (hu0 : 0 < ‖u‖) (hu : ‖u‖ < Real.log 2) :
    u * Complex.exp (-u * a) / (1 - Complex.exp (-u)) =
      Complex.exp (-u * (Complex.I * b)) *
        ∑' n : ℕ, (-1 : ℂ) ^ n * Polynomial.aeval (a - Complex.I * b) (Polynomial.bernoulli n) *
          u ^ n / (n.factorial : ℂ) := by
  have h := (hasSum_bernoulli_neg_mul_exp a b hu0 hu).tsum_eq.symm
  rwa [tsum_mul_left] at h

/-- Convergent logarithmic expansion
$e^{-ua} \sum_{n=0}^{\infty} \frac{(1 - e^{-u})^n}{n + 1} = \frac{u e^{-ua}}{1 - e^{-u}}$ on
$0 < \|u\| < \log 2$. -/
theorem hasSum_exp_mul_one_sub_exp_pow_div (a : ℂ) {u : ℂ} (hu0 : 0 < ‖u‖)
    (hu : ‖u‖ < Real.log 2) :
    HasSum (fun n : ℕ ↦ Complex.exp (-u * a) * ((1 - Complex.exp (-u)) ^ n / (n + 1 : ℂ)))
      (u * Complex.exp (-u * a) / (1 - Complex.exp (-u))) := by
  have hz_norm : ‖1 - Complex.exp (-u)‖ < 1 := by
    rw [norm_sub_rev]
    have hle := norm_exp_sub_one_le_exp_norm_sub_one (-u)
    rw [norm_neg] at hle
    have hexp : Real.exp ‖u‖ < 2 := by
      simpa [Real.exp_log two_pos] using Real.exp_lt_exp.mpr hu
    linarith
  have him1 : -Real.pi < (-u).im := by
    have habs : |u.im| ≤ ‖u‖ := Complex.abs_im_le_norm u
    have hlt : |u.im| < Real.pi := by linarith [Real.log_two_lt_d9, Real.two_le_pi]
    rw [Complex.neg_im]
    linarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]
  have him2 : (-u).im ≤ Real.pi := by
    have habs : |u.im| ≤ ‖u‖ := Complex.abs_im_le_norm u
    have hlt : |u.im| < Real.pi := by linarith [Real.log_two_lt_d9, Real.two_le_pi]
    rw [Complex.neg_im]
    linarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]
  have hlog : -Complex.log (1 - (1 - Complex.exp (-u))) = u := by
    rw [sub_sub_cancel, Complex.log_exp him1 him2, neg_neg]
  have hseries := Complex.hasSum_taylorSeries_neg_log' hz_norm
  rw [hlog] at hseries
  have hden_ne : 1 - Complex.exp (-u) ≠ 0 := by
    have hne := Bernoulli.exp_sub_one_ne_zero_of_pos_of_norm_lt_two_pi
      (by rwa [norm_neg]) (norm_lt_two_pi_of_lt_log_two hu)
    intro h0
    apply hne
    linear_combination -h0
  have hdiv := hseries.mul_left (1 - Complex.exp (-u))⁻¹
  have hdiv' : HasSum (fun n : ℕ ↦ (1 - Complex.exp (-u)) ^ n / (n + 1 : ℂ))
      (u / (1 - Complex.exp (-u))) := by
    convert hdiv.congr_fun fun n ↦ ?_ using 1
    · rw [inv_mul_eq_div]
    · rw [pow_succ', ← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
  convert hdiv'.mul_left (Complex.exp (-u * a)) using 1
  rw [mul_div_assoc', mul_comm (Complex.exp (-u * a)) u]

/-- Analytic logarithmic-Bernoulli generating identity
$e^{-ua} \sum_{n=0}^{\infty} \frac{(1 - e^{-u})^n}{n + 1} =
e^{-u i b} \sum_{n=0}^{\infty} (-1)^n B_n(a - i b) \frac{u^n}{n!}$ on $0 < \|u\| < \log 2$. -/
theorem exp_mul_tsum_one_sub_exp_pow_div_eq (a b : ℂ) {u : ℂ} (hu0 : 0 < ‖u‖)
    (hu : ‖u‖ < Real.log 2) :
    Complex.exp (-u * a) * ∑' n : ℕ, (1 - Complex.exp (-u)) ^ n / (n + 1 : ℂ) =
      Complex.exp (-u * (Complex.I * b)) *
        ∑' n : ℕ, (-1 : ℂ) ^ n * Polynomial.aeval (a - Complex.I * b) (Polynomial.bernoulli n) *
          u ^ n / (n.factorial : ℂ) := by
  have h1 := (hasSum_exp_mul_one_sub_exp_pow_div a hu0 hu).tsum_eq
  rw [tsum_mul_left] at h1
  rw [h1, exp_mul_tsum_bernoulli_neg a b hu0 hu]

/-! ### Stirling--Bernoulli--array identities and repaired Section 6 formulas -/

/-- Identity relating signed Stirling numbers of the first kind and Bernoulli numbers:
$\frac{(-1)^n n!}{n + 1} = \sum_{v=0}^{n} s(n, v) B_v$. -/
theorem neg_one_pow_mul_factorial_div_succ_eq_sum_signedStirlingFirst (n : ℕ) :
    (-1 : ℚ) ^ n * (n.factorial : ℚ) / (n + 1 : ℚ) =
      ∑ v ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n v : ℚ) * _root_.bernoulli v := by
  let P : Polynomial ℚ := descPochhammer ℚ (n + 1)
  have hcomp : P.comp (1 + Polynomial.X) = (1 + Polynomial.X) * descPochhammer ℚ n := by
    dsimp only [P]
    rw [descPochhammer_succ_left, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.comp_assoc,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp, add_sub_cancel_left,
      Polynomial.comp_X]
  have hdiff :
      P.comp (1 + Polynomial.X) - P = Polynomial.C (n + 1 : ℚ) * descPochhammer ℚ n := by
    rw [hcomp]
    dsimp only [P]
    rw [descPochhammer_succ_right, Polynomial.C_eq_algebraMap, map_add, map_one,
      map_natCast (algebraMap ℚ (Polynomial ℚ)) n]
    ring
  have hshift := Polynomial.bernoulliUmbralEval_comp_C_add_one_add_X P (0 : ℚ)
  simp only [map_zero, zero_add, Polynomial.comp_X] at hshift
  have hderiv : P.derivative.eval 0 = (-1 : ℚ) ^ n * (n.factorial : ℚ) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp only [zero_add]
    dsimp only [P]
    rw [coeff_descPochhammer, Nat.signedStirlingFirst_one_right]
    simp
  have humb : ((n + 1 : ℚ)) * Polynomial.bernoulliUmbralEval (descPochhammer ℚ n) =
      (-1 : ℚ) ^ n * (n.factorial : ℚ) := by
    have h1 := congrArg Polynomial.bernoulliUmbralEval hdiff
    rw [map_sub, hshift, add_sub_cancel_left, hderiv] at h1
    have hsmul : Polynomial.C (n + 1 : ℚ) * descPochhammer ℚ n =
        (n + 1 : ℚ) • descPochhammer ℚ n := by
      rw [Algebra.smul_def, Polynomial.algebraMap_eq]
    rw [hsmul, LinearMap.map_smul, smul_eq_mul] at h1
    exact h1.symm
  have hnp1 : (n + 1 : ℚ) ≠ 0 := by positivity
  have hval : Polynomial.bernoulliUmbralEval (descPochhammer ℚ n) =
      (-1 : ℚ) ^ n * (n.factorial : ℚ) / (n + 1 : ℚ) :=
    (eq_div_iff hnp1).mpr (by linarith)
  rw [← hval, descPochhammer_eq_sum_signedStirlingFirst ℚ n, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_zsmul, Polynomial.bernoulliUmbralEval_X_pow, zsmul_eq_mul]
  simp

private lemma bernoulli_eq_sum_stirlingSecond (v : ℕ) :
    _root_.bernoulli v =
      ∑ k ∈ Finset.range (v + 1),
        (Nat.stirlingSecond v k : ℚ) * ((-1 : ℚ) ^ k * (k.factorial : ℚ) / (k + 1 : ℚ)) := by
  have hinv := (Nat.stirling_inversion_iff
    (fun k : ℕ ↦ (-1 : ℚ) ^ k * (k.factorial : ℚ) / (k + 1 : ℚ)) _root_.bernoulli).mpr
  have h := hinv (fun n ↦ ?_) v
  · simpa [nsmul_eq_mul] using h
  · rw [neg_one_pow_mul_factorial_div_succ_eq_sum_signedStirlingFirst n]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [zsmul_eq_mul]

private lemma sum_Icc_one_succ_eq_sum_range {M : Type*} [AddCommMonoid M] (v : ℕ) (f : ℕ → M) :
    ∑ n ∈ Finset.Icc 1 (v + 1), f (n - 1) = ∑ k ∈ Finset.range (v + 1), f k := by
  symm
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc]
    have hk' := Finset.mem_range.mp hk
    omega
  · intro k₁ _ k₂ _ h
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    simp

private lemma aeval_bernoulli_eq_sum_choose {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (a : R) :
    Polynomial.aeval a (Polynomial.bernoulli m) =
      ∑ v ∈ Finset.range (m + 1),
        (m.choose v : R) * algebraMap ℚ R (_root_.bernoulli v) * a ^ (m - v) := by
  have h := Polynomial.aeval_bernoulli_add m (0 : R) a
  rw [zero_add] at h
  rw [h]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h0 : Polynomial.aeval (0 : R) (Polynomial.bernoulli v) =
      algebraMap ℚ R (_root_.bernoulli v) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.bernoulli_eval_zero]
  rw [h0]

/-- Repaired Stirling-second representation of Bernoulli polynomials:
$B_m(a) = \sum_{v=0}^{m} \binom{m}{v} \sum_{n=1}^{v+1}
\frac{(-1)^{n-1} (n-1)!}{n} a^{m-v} S_2(v, n-1)$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem bernoulli_eval_eq_sum_stirlingSecond {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (a : R) :
    Polynomial.aeval a (Polynomial.bernoulli m) =
      ∑ v ∈ Finset.range (m + 1), (m.choose v : R) *
        ∑ n ∈ Finset.Icc 1 (v + 1),
          algebraMap ℚ R ((-1 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ) / (n : ℚ)) *
            a ^ (m - v) * (Nat.stirlingSecond v (n - 1) : R) := by
  rw [aeval_bernoulli_eq_sum_choose]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [bernoulli_eq_sum_stirlingSecond v, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  have hrhs :
      (∑ n ∈ Finset.Icc 1 (v + 1),
        (m.choose v : R) *
          (algebraMap ℚ R ((-1 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ) / (n : ℚ)) *
            a ^ (m - v) * (Nat.stirlingSecond v (n - 1) : R))) =
      ∑ k ∈ Finset.range (v + 1),
        (m.choose v : R) *
          (algebraMap ℚ R ((-1 : ℚ) ^ k * (k.factorial : ℚ) / (k + 1 : ℚ)) *
            a ^ (m - v) * (Nat.stirlingSecond v k : R)) := by
    have hcongr :
        (∑ n ∈ Finset.Icc 1 (v + 1),
          (m.choose v : R) *
            (algebraMap ℚ R ((-1 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ) / (n : ℚ)) *
              a ^ (m - v) * (Nat.stirlingSecond v (n - 1) : R))) =
        ∑ n ∈ Finset.Icc 1 (v + 1),
          (m.choose v : R) *
            (algebraMap ℚ R ((-1 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ) /
              (((n - 1 : ℕ) : ℚ) + 1)) *
              a ^ (m - v) * (Nat.stirlingSecond v (n - 1) : R)) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hsub1 : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast Nat.sub_add_cancel hn1
      rw [hsub1]
    rw [hcongr]
    exact sum_Icc_one_succ_eq_sum_range v fun k ↦
      (m.choose v : R) *
        (algebraMap ℚ R ((-1 : ℚ) ^ k * (k.factorial : ℚ) / (k + 1 : ℚ)) *
          a ^ (m - v) * (Nat.stirlingSecond v k : R))
  rw [hrhs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_natCast]
  ring

/-- Counterexample showing that the unadjusted summation bounds $\sum_{v=1}^{m} \sum_{n=1}^{v}$ in
the source version of the Stirling-second Bernoulli polynomial identity fail at $m = 1, a = 1$. -/
theorem errata_theorem3_literal_bounds :
    (∑ v ∈ Finset.Icc 1 1, (Nat.choose 1 v : ℚ) *
      ∑ n ∈ Finset.Icc 1 v,
        ((-1 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ) / (n : ℚ)) *
          (1 : ℚ) ^ (1 - v) * (Nat.stirlingSecond v (n - 1) : ℚ)) = 0 ∧
    (Polynomial.bernoulli 1).eval (1 : ℚ) = 1 / 2 ∧
    (∑ v ∈ Finset.Icc 1 1, (Nat.choose 1 v : ℚ) *
      ∑ n ∈ Finset.Icc 1 v,
        ((-1 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ) / (n : ℚ)) *
          (1 : ℚ) ^ (1 - v) * (Nat.stirlingSecond v (n - 1) : ℚ)) ≠
      (Polynomial.bernoulli 1).eval (1 : ℚ) := by
  have h1 : (∑ v ∈ Finset.Icc 1 1, (Nat.choose 1 v : ℚ) *
      ∑ n ∈ Finset.Icc 1 v,
        ((-1 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ) / (n : ℚ)) *
          (1 : ℚ) ^ (1 - v) * (Nat.stirlingSecond v (n - 1) : ℚ)) = 0 := by
    simp
  have h2 : (Polynomial.bernoulli 1).eval (1 : ℚ) = 1 / 2 := by
    simp [Polynomial.bernoulli_one]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- Array-polynomial representation of Bernoulli polynomials over any commutative
$\mathbb{Q}$-algebra $R$:
$\sum_{n=1}^{m+1} \frac{(-1)^{n-1} (n-1)!}{n} S_{n-1}^m(a) = B_m(a)$. -/
theorem sum_arrayPoly_eq_bernoulli_eval {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (a : R) :
    ∑ n ∈ Finset.Icc 1 (m + 1),
        algebraMap ℚ R ((-1 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ) / (n : ℚ)) *
          arrayPoly m (n - 1) a =
      Polynomial.aeval a (Polynomial.bernoulli m) := by
  rw [bernoulli_eval_eq_sum_stirlingSecond m a]
  simp_rw [arrayPoly_eq_sum_choose, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hvm : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  have hsub : Finset.Icc 1 (v + 1) ⊆ Finset.Icc 1 (m + 1) :=
    Finset.Icc_subset_Icc_right (Nat.succ_le_succ hvm)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  · intro n hn hnv
    rw [Finset.mem_Icc] at hn hnv
    have hlt : v < n - 1 := by omega
    simp [Nat.stirlingSecond_eq_zero_of_lt hlt]

/-- Repaired array-polynomial identity connecting shifted complex Bernoulli polynomials:
$\sum_{n=1}^{m+1} \frac{(-1)^{n-1} (n-1)!}{n} S_{n-1}^m(a) =
\sum_{v=0}^{m} \binom{m}{v} (i b)^{m - v} B_v(a - i b)$. -/
theorem sum_arrayPoly_eq_sum_choose_bernoulli (m : ℕ) (a b : ℂ) :
    ∑ n ∈ Finset.Icc 1 (m + 1),
        ((-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) / (n : ℂ)) * arrayPoly m (n - 1) a =
      ∑ v ∈ Finset.range (m + 1),
        (m.choose v : ℂ) * (Complex.I * b) ^ (m - v) *
          Polynomial.aeval (a - Complex.I * b) (Polynomial.bernoulli v) := by
  have hcast : ∀ n : ℕ, ((-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) / (n : ℂ)) =
      algebraMap ℚ ℂ ((-1 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ) / (n : ℚ)) := by
    intro n
    simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_natCast]
  simp_rw [hcast]
  rw [sum_arrayPoly_eq_bernoulli_eval m a]
  have ha : a = (a - Complex.I * b) + Complex.I * b := by ring
  conv_lhs => rw [ha]
  rw [Polynomial.aeval_bernoulli_add]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- Counterexample showing that the unadjusted upper bound $m$ and argument $x = a + i b$ in the
source version of the array-polynomial Bernoulli identity fail at $m = 1, a = b = 1, x = 1 + i$. -/
theorem errata_eq_afI2_literal :
    (∑ n ∈ Finset.Icc (1 : ℕ) 1,
      ((-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) / (n : ℂ)) *
        arrayPoly 1 (n - 1) (1 + Complex.I)) = 1 + Complex.I ∧
    (∑ v ∈ Finset.range 2,
      (Nat.choose 1 v : ℂ) * (Complex.I * 1) ^ (1 - v) *
        Polynomial.aeval (1 - Complex.I * 1) (Polynomial.bernoulli v)) = 1 / 2 ∧
    (∑ n ∈ Finset.Icc (1 : ℕ) 1,
      ((-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) / (n : ℂ)) *
        arrayPoly 1 (n - 1) (1 + Complex.I)) ≠
      ∑ v ∈ Finset.range 2,
        (Nat.choose 1 v : ℂ) * (Complex.I * 1) ^ (1 - v) *
          Polynomial.aeval (1 - Complex.I * 1) (Polynomial.bernoulli v) := by
  have h1 : (∑ n ∈ Finset.Icc (1 : ℕ) 1,
      ((-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) / (n : ℂ)) *
        arrayPoly 1 (n - 1) (1 + Complex.I)) = 1 + Complex.I := by
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul]
    rw [arrayPoly_zero_right, pow_one]
  have h2 : (∑ v ∈ Finset.range 2,
      (Nat.choose 1 v : ℂ) * (Complex.I * 1) ^ (1 - v) *
        Polynomial.aeval (1 - Complex.I * 1) (Polynomial.bernoulli v)) = 1 / 2 := by
    simp [Finset.sum_range_succ, Polynomial.bernoulli_one]
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro heq
  have him := congrArg Complex.im heq
  simp at him

/-- Repaired Stirling-second to array-polynomial identity:
$\sum_{v=0}^{m} \sum_{n=1}^{v+1} \frac{(-1)^{n-1} \binom{m}{v} (n-1)!}{n} a^{m-v} S_2(v, n-1) =
\sum_{n=0}^{m} \frac{(-1)^n n!}{n + 1} S_n^m(a)$. -/
theorem sum_stirlingSecond_eq_sum_arrayPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (a : R) :
    ∑ v ∈ Finset.range (m + 1),
        ∑ n ∈ Finset.Icc 1 (v + 1),
          algebraMap ℚ R ((-1 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ) / (n : ℚ)) *
            (m.choose v : R) * a ^ (m - v) * (Nat.stirlingSecond v (n - 1) : R) =
      ∑ n ∈ Finset.range (m + 1),
        algebraMap ℚ R ((-1 : ℚ) ^ n * (n.factorial : ℚ) / (n + 1 : ℚ)) * arrayPoly m n a := by
  have hlhs :
      ∑ v ∈ Finset.range (m + 1),
          ∑ n ∈ Finset.Icc 1 (v + 1),
            algebraMap ℚ R ((-1 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ) / (n : ℚ)) *
              (m.choose v : R) * a ^ (m - v) * (Nat.stirlingSecond v (n - 1) : R) =
        Polynomial.aeval a (Polynomial.bernoulli m) := by
    rw [bernoulli_eval_eq_sum_stirlingSecond m a]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hrhs :
      ∑ n ∈ Finset.range (m + 1),
          algebraMap ℚ R ((-1 : ℚ) ^ n * (n.factorial : ℚ) / (n + 1 : ℚ)) * arrayPoly m n a =
        Polynomial.aeval a (Polynomial.bernoulli m) := by
    rw [← sum_arrayPoly_eq_bernoulli_eval m a, ← sum_Icc_one_succ_eq_sum_range m fun k ↦
      algebraMap ℚ R ((-1 : ℚ) ^ k * (k.factorial : ℚ) / (k + 1 : ℚ)) * arrayPoly m k a]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hsub1 : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel hn1
    rw [hsub1]
  exact hlhs.trans hrhs.symm

/-- Counterexample showing that the unadjusted summation bounds and evaluation argument $x$ in Eq.
`(6.5)` (`main.tex:774–778`) fail under the Section 6 standing hypotheses at $m = 1, a = b = 1,
x = 1 + i$: the left-hand side equals $0$ whereas the right-hand side equals $1/2 + i$. -/
theorem errata_eq_afI0_literal :
    (∑ v ∈ Finset.Icc 1 1,
      ∑ n ∈ Finset.Icc 1 v,
        ((-1 : ℂ) ^ (n - 1) * (Nat.choose 1 v : ℂ) * ((n - 1).factorial : ℂ) *
          (1 : ℂ) ^ (1 - v) * (Nat.stirlingSecond v (n - 1) : ℂ) / (n : ℂ))) = 0 ∧
    (∑ n ∈ Finset.range 2,
      ((-1 : ℂ) ^ n * (n.factorial : ℂ) / (n + 1 : ℂ)) * arrayPoly 1 n (1 + Complex.I)) =
      1 / 2 + Complex.I ∧
    (∑ v ∈ Finset.Icc 1 1,
      ∑ n ∈ Finset.Icc 1 v,
        ((-1 : ℂ) ^ (n - 1) * (Nat.choose 1 v : ℂ) * ((n - 1).factorial : ℂ) *
          (1 : ℂ) ^ (1 - v) * (Nat.stirlingSecond v (n - 1) : ℂ) / (n : ℂ))) ≠
      ∑ n ∈ Finset.range 2,
        ((-1 : ℂ) ^ n * (n.factorial : ℂ) / (n + 1 : ℂ)) * arrayPoly 1 n (1 + Complex.I) := by
  have h1 : (∑ v ∈ Finset.Icc 1 1,
      ∑ n ∈ Finset.Icc 1 v,
        ((-1 : ℂ) ^ (n - 1) * (Nat.choose 1 v : ℂ) * ((n - 1).factorial : ℂ) *
          (1 : ℂ) ^ (1 - v) * (Nat.stirlingSecond v (n - 1) : ℂ) / (n : ℂ))) = 0 := by
    simp
  have h2 : (∑ n ∈ Finset.range 2,
      ((-1 : ℂ) ^ n * (n.factorial : ℂ) / (n + 1 : ℂ)) * arrayPoly 1 n (1 + Complex.I)) =
      1 / 2 + Complex.I := by
    simp [Finset.sum_range_succ, arrayPoly_zero_right, arrayPoly_self]
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro heq
  have him := congrArg Complex.im heq
  simp at him

/-- Expansion of Bernoulli polynomials in terms of signed Stirling numbers of the first kind,
Bernoulli numbers, and array polynomials:
$B_m(a) = \sum_{n=0}^{m} \sum_{v=0}^{n} s(n, v) B_v S_n^m(a)$. -/
theorem bernoulli_eval_eq_sum_signedStirlingFirst_arrayPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (a : R) :
    Polynomial.aeval a (Polynomial.bernoulli m) =
      ∑ n ∈ Finset.range (m + 1),
        ∑ v ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n v : R) * algebraMap ℚ R (_root_.bernoulli v) *
            arrayPoly m n a := by
  rw [← sum_arrayPoly_eq_bernoulli_eval m a]
  have hlhs :
      (∑ n ∈ Finset.Icc 1 (m + 1),
        algebraMap ℚ R ((-1 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ) / (n : ℚ)) *
          arrayPoly m (n - 1) a) =
      ∑ n ∈ Finset.Icc 1 (m + 1),
        ∑ v ∈ Finset.range (n - 1 + 1),
          (Nat.signedStirlingFirst (n - 1) v : R) * algebraMap ℚ R (_root_.bernoulli v) *
            arrayPoly m (n - 1) a := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hsub1 : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel hn1
    rw [← hsub1, neg_one_pow_mul_factorial_div_succ_eq_sum_signedStirlingFirst (n - 1), map_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_mul, map_intCast]
  rw [hlhs]
  exact sum_Icc_one_succ_eq_sum_range m fun n ↦
    ∑ v ∈ Finset.range (n + 1),
      (Nat.signedStirlingFirst n v : R) * algebraMap ℚ R (_root_.bernoulli v) *
        arrayPoly m n a

/-- Complex shifted Bernoulli polynomial expansion in terms of signed Stirling numbers of the first
kind, Bernoulli numbers, and array polynomials:
$\sum_{v=0}^{m} \binom{m}{v} (i b)^{m - v} B_v(a - i b) =
\sum_{n=0}^{m} \sum_{v=0}^{n} s(n, v) B_v S_n^m(a)$. -/
theorem sum_choose_I_mul_bernoulli_eq_sum_signedStirlingFirst_arrayPoly (m : ℕ) (a b : ℂ) :
    ∑ v ∈ Finset.range (m + 1),
        (m.choose v : ℂ) * (Complex.I * b) ^ (m - v) *
          Polynomial.aeval (a - Complex.I * b) (Polynomial.bernoulli v) =
      ∑ n ∈ Finset.range (m + 1),
        ∑ v ∈ Finset.range (n + 1),
          (Nat.signedStirlingFirst n v : ℂ) * algebraMap ℚ ℂ (_root_.bernoulli v) *
            arrayPoly m n a := by
  rw [← bernoulli_eval_eq_sum_signedStirlingFirst_arrayPoly m a]
  have ha : a = (a - Complex.I * b) + Complex.I * b := by ring
  conv_rhs => rw [ha]
  rw [Polynomial.aeval_bernoulli_add]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-! ### Hessenberg reciprocal-factorial determinant formula for Bernoulli numbers -/

/-- The $n \times n$ Hessenberg reciprocal-factorial matrix $H_n$ with $(i, j)$-entry
$\frac{1}{(i - j + 2)!}$ for $j \le i + 1$ and $0$ for $j > i + 1$ (in $0$-based indexing). -/
def bernoulliDetMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j ↦
    if (j : ℕ) ≤ (i : ℕ) + 1 then ((((i : ℕ) + 2 - (j : ℕ)).factorial : ℚ))⁻¹ else 0

/-- Entrywise evaluation of `bernoulliDetMatrix`. -/
theorem bernoulliDetMatrix_apply (n : ℕ) (i j : Fin n) :
    bernoulliDetMatrix n i j =
      if (j : ℕ) ≤ (i : ℕ) + 1 then ((((i : ℕ) + 2 - (j : ℕ)).factorial : ℚ))⁻¹ else 0 := by rfl

private def bernoulliLowerMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of fun i j ↦
    if (j : ℕ) ≤ (i : ℕ) then ((((i : ℕ) - (j : ℕ) + 1).factorial : ℚ))⁻¹ else 0

private lemma bernoulliLowerMatrix_isLowerTriangular (n : ℕ) :
    (bernoulliLowerMatrix n).IsLowerTriangular := by
  intro i j hij
  dsimp only [bernoulliLowerMatrix, Matrix.of_apply]
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hij)

private lemma bernoulliLowerMatrix_det (n : ℕ) : (bernoulliLowerMatrix n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (bernoulliLowerMatrix_isLowerTriangular n)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp [bernoulliLowerMatrix]

private lemma bernoulliLowerMatrix_mulVec (n : ℕ) :
    Matrix.mulVec (bernoulliLowerMatrix n)
        (fun j : Fin (n + 1) ↦ _root_.bernoulli (j : ℕ) / ((j : ℕ).factorial : ℚ)) =
      Pi.single (0 : Fin (n + 1)) (1 : ℚ) := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  have hsum :
      (∑ j : Fin (n + 1),
        bernoulliLowerMatrix n i j * (_root_.bernoulli (j : ℕ) / ((j : ℕ).factorial : ℚ))) =
      ∑ k ∈ Finset.range ((i : ℕ) + 1),
        ((((i : ℕ) - k + 1).factorial : ℚ))⁻¹ * (_root_.bernoulli k / (k.factorial : ℚ)) := by
    let f : ℕ → ℚ := fun k ↦
      if k ≤ (i : ℕ) then ((((i : ℕ) - k + 1).factorial : ℚ))⁻¹ *
        (_root_.bernoulli k / (k.factorial : ℚ)) else 0
    have hfin :
        (∑ j : Fin (n + 1),
          bernoulliLowerMatrix n i j * (_root_.bernoulli (j : ℕ) / ((j : ℕ).factorial : ℚ))) =
        ∑ k ∈ Finset.range (n + 1), f k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [bernoulliLowerMatrix, Matrix.of_apply, f]
      split_ifs <;> ring
    rw [hfin]
    have hsub : Finset.range ((i : ℕ) + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (Nat.succ_le_of_lt i.isLt)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      dsimp only [f]
      have hle : k ≤ (i : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [hle, ↓reduceIte]
    · intro k _ hki
      dsimp only [f]
      have hnot : ¬ k ≤ (i : ℕ) := by
        simp only [Finset.mem_range, not_lt] at hki
        omega
      simp only [hnot, ↓reduceIte]
  rw [hsum]
  have hfac_ne : (((i : ℕ) + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply mul_left_cancel₀ hfac_ne
  rw [Finset.mul_sum]
  have hterm :
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        (((i : ℕ) + 1).factorial : ℚ) *
          (((((i : ℕ) - k + 1).factorial : ℚ))⁻¹ * (_root_.bernoulli k / (k.factorial : ℚ)))) =
      ∑ k ∈ Finset.range ((i : ℕ) + 1),
        (((i : ℕ) + 1).choose k : ℚ) * _root_.bernoulli k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≤ (i : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hki)
    rw [show (i : ℕ) + 1 - k = (i : ℕ) - k + 1 by omega] at hch
    have hchq : (((i : ℕ) + 1).choose k : ℚ) * (k.factorial : ℚ) *
        (((i : ℕ) - k + 1).factorial : ℚ) = (((i : ℕ) + 1).factorial : ℚ) := by
      exact_mod_cast hch
    have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hdiff_ne : (((i : ℕ) - k + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hk_ne, hdiff_ne]
    linear_combination _root_.bernoulli k * hchq.symm
  rw [hterm, _root_.sum_bernoulli ((i : ℕ) + 1)]
  rw [Pi.single_apply]
  split_ifs with h0 h1 h1
  · simp [h1]
  · exfalso
    apply h1
    ext
    exact Nat.succ_inj.mp h0
  · exfalso
    apply h0
    rw [h1]
    rfl
  · simp

/-- Determinant formula $B_n = (-1)^n n! \det(H_n)$ expressing the $n$-th Bernoulli number as
$(-1)^n n!$ times the determinant of `bernoulliDetMatrix n`. -/
theorem bernoulli_eq_det (n : ℕ) :
    _root_.bernoulli n = (-1 : ℚ) ^ n * (n.factorial : ℚ) * (bernoulliDetMatrix n).det := by
  let T := bernoulliLowerMatrix n
  let v : Fin (n + 1) → ℚ := fun j ↦ _root_.bernoulli (j : ℕ) / ((j : ℕ).factorial : ℚ)
  have hcramer : T.cramer (Pi.single (0 : Fin (n + 1)) (1 : ℚ)) = v := by
    rw [← bernoulliLowerMatrix_mulVec n, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, bernoulliLowerMatrix_det, one_smul, Matrix.one_mulVec]
  have hlast := congrFun hcramer (Fin.last n)
  rw [Matrix.cramer_apply, Matrix.det_succ_column _ (Fin.last n), Fin.sum_univ_succ] at hlast
  have hrest :
      (∑ i : Fin n,
        (-1 : ℚ) ^ ((i.succ : ℕ) + (Fin.last n : ℕ)) *
          (T.updateCol (Fin.last n) (Pi.single 0 1)) i.succ (Fin.last n) *
          ((T.updateCol (Fin.last n) (Pi.single 0 1)).submatrix
            i.succ.succAbove (Fin.last n).succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Matrix.updateCol_self, Fin.succ_ne_zero]
  rw [hrest, add_zero] at hlast
  have hsub :
      (T.updateCol (Fin.last n) (Pi.single 0 1)).submatrix
        (0 : Fin (n + 1)).succAbove (Fin.last n).succAbove = bernoulliDetMatrix n := by
    ext r c
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last,
      Matrix.updateCol_ne (Fin.castSucc_ne_last c), bernoulliDetMatrix_apply]
    dsimp only [T, bernoulliLowerMatrix, Matrix.of_apply]
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with hle
    · congr 3
      omega
    · rfl
  rw [hsub] at hlast
  simp only [Fin.val_zero, Fin.val_last, zero_add, Matrix.updateCol_self, Pi.single_eq_same,
    mul_one] at hlast
  dsimp only [v] at hlast
  simp only [Fin.val_last] at hlast
  have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_right_comm]
  exact (div_eq_iff hn_ne).mp hlast.symm

end Papers.arxiv_2406_08503
