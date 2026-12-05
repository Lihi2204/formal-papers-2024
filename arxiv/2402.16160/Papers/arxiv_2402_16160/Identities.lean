module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghania Guettai, Diffalah Laissaoui, and
   Mourad Rahmani, "The Hankel determinants for the generalized derangement polynomials of
   order r", arXiv:2402.16160 (v1), https://arxiv.org/abs/2402.16160. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2402_16160.Defs

/-!
# Recurrence Relations and Reciprocal Identities for Generalized Derangement Polynomials

This module formalizes the formal-derivative generating-function identities, order-shifting and
convolutional recurrence relations, reciprocal polynomial transformation, low-degree evaluations,
and cyclic/classical derangement specializations from Ghania Guettai, Diffalah Laissaoui, and
Mourad Rahmani, *The Hankel determinants for the generalized derangement polynomials of order $r$*
(`arXiv:2402.16160v1`):

1. **Formal derivatives and recurrences for $\mathbb{D}_n^{(r)}(x)$**: Differentiating the formal
   exponential generating function `PowerSeries.genDerangementEGF` yields the order-shift recurrence
   $\mathbb{D}_{n+1}^{(r)}(x) = \mathbb{D}_n^{(r)}(x) + r x \mathbb{D}_n^{(r+1)}(x)$ together with
   the convolutional recurrence expanding $\mathbb{D}_n^{(r+1)}(x)$ against $\frac{1}{1 - x z}$.
2. **Reciprocal relation between $\mathbb{D}_n^{(r)}$ and $d_n^{(r)}$**: Over any commutative
   $\mathbb{Q}$-algebra for units $u \in R^\times$ (and over any characteristic-zero field for
   $x \neq 0$), $x^n \mathbb{D}_n^{(r)}(1 / x) = d_n^{(r)}(x)$.
3. **Formal derivatives and recurrences for $d_n^{(r)}(x)$**: Over arbitrary commutative
   $\mathbb{Q}$-algebras (without requiring $x \neq 0$), differentiating
   `PowerSeries.orderDerangementPolyEGF` and factoring $(1 - X)^{-(r+1)}$ yields both the
   order-shift recurrence $d_{n+1}^{(r)}(x) = x d_n^{(r)}(x) + r d_n^{(r+1)}(x)$ and the
   convolutional recurrence for $d_{n+1}^{(r)}(x)$.
4. **Low-degree benchmark evaluations and derangement specializations**: Explicit formulas for
   $n = 1, 2$ and specializations $(-1)^n \mathbb{D}_n^{(1)}(-r) = d_{n, r}$ and
   $(-1)^n \mathbb{D}_n^{(1)}(-1) = D_n$.

## Main declarations

- `PowerSeries.derivative_genDerangementEGF`,
  `PowerSeries.derivative_genDerangementEGF_eq_add_C_mul`,
  `Polynomial.genDerangementPoly_succ`, `Polynomial.eval_genDerangementPoly_succ`: formal derivative
  of `genDerangementEGF` and the order-shift recurrence for $\mathbb{D}_n^{(r)}(x)$.
- `PowerSeries.genDerangementEGF_succ_eq_mul`, `Polynomial.genDerangementPoly_succ_left_eq_sum`,
  `Polynomial.genDerangementPoly_succ_eq_add_sum`,
  `Polynomial.eval_genDerangementPoly_succ_eq_add_sum`: generating-function product factorization
  and convolutional recurrence for $\mathbb{D}_{n+1}^{(r)}(x)$.
- `Polynomial.units_pow_mul_eval_genDerangementPoly_inv`,
  `Polynomial.pow_mul_eval_genDerangementPoly_one_div`: reciprocal relation
  $x^n \mathbb{D}_n^{(r)}(1 / x) = d_n^{(r)}(x)$ for units and nonzero field elements.
- `PowerSeries.derivative_orderDerangementPolyEGF`, `Polynomial.orderDerangementPoly_succ`,
  `Polynomial.eval_orderDerangementPoly_succ`,
  `Polynomial.orderDerangementPoly_succ_left_eq_sum`,
  `Polynomial.orderDerangementPoly_succ_eq_add_sum`,
  `Polynomial.eval_orderDerangementPoly_succ_eq_add_sum`: formal derivative and recurrences for the
  order-$r$ derangement polynomials $d_n^{(r)}(x)$ over arbitrary commutative $\mathbb{Q}$-algebras.
- `Polynomial.genDerangementPoly_one`, `Polynomial.genDerangementPoly_two`,
  `Polynomial.orderDerangementPoly_one`, `Polynomial.orderDerangementPoly_two`,
  `Polynomial.neg_one_pow_mul_eval_genDerangementPoly_one_neg_natCast`,
  `Polynomial.neg_one_pow_mul_eval_genDerangementPoly_one_neg_one`,
  `PowerSeries.evalNegHom_genDerangementEGF_one_neg_natCast`: low-degree polynomials and
  specializations to cyclic and classical derangement numbers.

## Source correspondence

- `main.tex`:
  - Section 2, Theorem 2.3 (`\label{T3}`, lines 120–147):
    `PowerSeries.derivative_genDerangementEGF`,
    `PowerSeries.derivative_genDerangementEGF_eq_add_C_mul`,
    `Polynomial.genDerangementPoly_succ`, `Polynomial.eval_genDerangementPoly_succ`.
  - Section 2, Theorem 2.4 (`\label{T4}`, lines 148–175):
    `PowerSeries.genDerangementEGF_succ_eq_mul`,
    `Polynomial.genDerangementPoly_succ_left_eq_sum`,
    `Polynomial.genDerangementPoly_succ_eq_add_sum`,
    `Polynomial.eval_genDerangementPoly_succ_eq_add_sum`.
  - Section 2, Eq. (2.6) (`\label{dn}`, lines 201–204):
    `Polynomial.units_pow_mul_eval_genDerangementPoly_inv`,
    `Polynomial.pow_mul_eval_genDerangementPoly_one_div`.
  - Section 2, Corollary 2.6 (`\label{C5}`, lines 206–214):
    `PowerSeries.derivative_orderDerangementPolyEGF`,
    `Polynomial.orderDerangementPoly_succ`, `Polynomial.eval_orderDerangementPoly_succ`.
  - Section 2, Corollary 2.7 (lines 215–221):
    `PowerSeries.orderDerangementPolyEGF_succ_eq_mul`,
    `Polynomial.orderDerangementPoly_succ_left_eq_sum`,
    `Polynomial.orderDerangementPoly_succ_eq_add_sum`,
    `Polynomial.eval_orderDerangementPoly_succ_eq_add_sum`.
  - Section 4, Eq. (4.2) (`\label{d_{n,r}}`, lines 598–602) and classical specialization:
    `Polynomial.neg_one_pow_mul_eval_genDerangementPoly_one_neg_natCast`,
    `Polynomial.neg_one_pow_mul_eval_genDerangementPoly_one_neg_one`,
    `PowerSeries.evalNegHom_genDerangementEGF_one_neg_natCast`.
-/

@[expose] public section

open scoped PowerSeries Polynomial

namespace Papers.arxiv_2402_16160

/-! ### Private power-series derivative helpers -/

private lemma choose_add_succ_mul_succ_eq (d n : ℕ) :
    (d + (n + 1)).choose d * (n + 1) = (d + 1) * (d + 1 + n).choose (d + 1) := by
  apply Nat.mul_right_cancel (Nat.mul_pos d.factorial_pos n.factorial_pos)
  have h1 : (d + (n + 1)).choose d * (n + 1) * (d.factorial * n.factorial) =
      (d + n + 1).factorial := by
    calc
      (d + (n + 1)).choose d * (n + 1) * (d.factorial * n.factorial)
          = (d + (n + 1)).choose d * d.factorial *
              ((d + (n + 1) - d).factorial) := by
            rw [Nat.add_sub_cancel_left, Nat.factorial_succ]; ring
      _ = (d + (n + 1)).factorial :=
            Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d (n + 1))
      _ = (d + n + 1).factorial := by rw [Nat.add_assoc]
  have h2 : (d + 1) * (d + 1 + n).choose (d + 1) * (d.factorial * n.factorial) =
      (d + n + 1).factorial := by
    calc
      (d + 1) * (d + 1 + n).choose (d + 1) * (d.factorial * n.factorial)
          = (d + 1 + n).choose (d + 1) * (d + 1).factorial *
              ((d + 1 + n - (d + 1)).factorial) := by
            rw [Nat.add_sub_cancel_left, Nat.factorial_succ]; ring
      _ = (d + 1 + n).factorial :=
            Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (d + 1) n)
      _ = (d + n + 1).factorial := by rw [Nat.add_right_comm]
  exact h1.trans h2.symm

private lemma derivative_rescale_invOneSubPow_val {R : Type*} [CommRing R] (r : ℕ) (x : R) :
    d⁄dX (PowerSeries.rescale x (PowerSeries.invOneSubPow R r).val) =
      (r : R) • (PowerSeries.C x *
        PowerSeries.rescale x (PowerSeries.invOneSubPow R (r + 1)).val) := by
  rcases r with _ | d
  · simp [PowerSeries.invOneSubPow_zero]
  · ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
    have hbinom := congrArg (Nat.cast (R := R)) (choose_add_succ_mul_succ_eq d n)
    push_cast at hbinom ⊢
    calc
      x ^ (n + 1) * ((d + (n + 1)).choose d : R) * ((n : R) + 1)
          = x ^ (n + 1) * (((d + (n + 1)).choose d : R) * ((n : R) + 1)) := by ring
      _ = x ^ (n + 1) * (((d : R) + 1) * ((d + 1 + n).choose (d + 1) : R)) := by rw [hbinom]
      _ = ((d : R) + 1) * (x * (x ^ n * ((d + 1 + n).choose (d + 1) : R))) := by
            rw [pow_succ']; ring

private lemma derivative_invOneSubPow_val {R : Type*} [CommRing R] (r : ℕ) :
    d⁄dX (PowerSeries.invOneSubPow R r).val =
      (r : R) • (PowerSeries.invOneSubPow R (r + 1)).val := by
  simpa using derivative_rescale_invOneSubPow_val r (1 : R)

private lemma derivative_rescale_exp {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    d⁄dX (PowerSeries.rescale x (PowerSeries.exp R)) =
      PowerSeries.C x * PowerSeries.rescale x (PowerSeries.exp R) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hcast : ((n : R) + 1) = algebraMap ℚ R ((n + 1 : ℕ) : ℚ) := by simp
  have hq : (1 / ((n + 1).factorial : ℚ)) * ((n + 1 : ℕ) : ℚ) = 1 / (n.factorial : ℚ) := by
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hs0 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [hn0, hs0]
  calc
    x ^ (n + 1) * algebraMap ℚ R (1 / (n + 1).factorial) * ((n : R) + 1)
        = x * x ^ n *
            (algebraMap ℚ R (1 / (n + 1).factorial) * algebraMap ℚ R ((n + 1 : ℕ) : ℚ)) := by
          rw [pow_succ', hcast]; ring
    _ = x * (x ^ n * algebraMap ℚ R (1 / n.factorial)) := by
          rw [← map_mul, hq, mul_assoc]

/-! ### Formal derivative and Theorem 2.3 & Theorem 2.4 for $\mathbb{D}_n^{(r)}(x)$ -/

namespace PowerSeries
open _root_.PowerSeries

/-- Formal derivative of the exponential generating function `PowerSeries.genDerangementEGF`:
$\frac{d}{dX}\left(\frac{e^X}{(1 - x X)^r}\right) = \frac{e^X}{(1 - x X)^r} +
r \cdot \frac{x e^X}{(1 - x X)^{r+1}}$. -/
theorem derivative_genDerangementEGF {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (x : R) :
    d⁄dX (genDerangementEGF r x) =
      genDerangementEGF r x + (r : R) • (C x * genDerangementEGF (r + 1) x) := by
  rw [genDerangementEGF_def, genDerangementEGF_def, Derivation.leibniz, derivative_exp,
    derivative_rescale_invOneSubPow_val, smul_eq_mul, smul_eq_mul, mul_smul_comm, add_comm]
  congr 1
  · exact mul_comm _ _
  · congr 1; ring

/-- Constant-coefficient multiplication form of `PowerSeries.derivative_genDerangementEGF`. -/
theorem derivative_genDerangementEGF_eq_add_C_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : ℕ) (x : R) :
    d⁄dX (genDerangementEGF r x) =
      genDerangementEGF r x + C ((r : R) * x) * genDerangementEGF (r + 1) x := by
  rw [derivative_genDerangementEGF, Algebra.smul_def, algebraMap_eq, map_mul, mul_assoc]

/-- Product factorization of the exponential generating function at order $r + 1$:
$\frac{e^X}{(1 - x X)^{r+1}} = \frac{e^X}{(1 - x X)^r} \cdot \frac{1}{1 - x X}$. -/
theorem genDerangementEGF_succ_eq_mul {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (x : R) :
    genDerangementEGF (r + 1) x =
      genDerangementEGF r x * rescale x (invOneSubPow R 1).val := by
  rw [genDerangementEGF_def, genDerangementEGF_def, invOneSubPow_add, Units.val_mul, map_mul,
    mul_assoc]

end PowerSeries

namespace Polynomial
open _root_.Polynomial

/-- Order-shift recurrence relation for the generalized derangement polynomials:
$\mathbb{D}_{n+1}^{(r)}(X) = \mathbb{D}_n^{(r)}(X) + r X \mathbb{D}_n^{(r+1)}(X)$. -/
theorem genDerangementPoly_succ {R : Type*} [CommRing R] [Algebra ℚ R] (r n : ℕ) :
    genDerangementPoly R r (n + 1) =
      genDerangementPoly R r n + C (r : R) * X * genDerangementPoly R (r + 1) n := by
  have hd := congrArg (fun φ : R[X]⟦X⟧ ↦ (n.factorial : R[X]) * PowerSeries.coeff n φ)
    (PowerSeries.derivative_genDerangementEGF_eq_add_C_mul r (X : R[X]))
  have hlhs : (n.factorial : R[X]) *
      PowerSeries.coeff n (d⁄dX (PowerSeries.genDerangementEGF r (X : R[X]))) =
      genDerangementPoly R r (n + 1) := by
    rw [PowerSeries.coeff_derivative, genDerangementPoly_def, nsmul_eq_mul, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hdef : ∀ s m, (m.factorial : R[X]) *
      PowerSeries.coeff m (PowerSeries.genDerangementEGF s (X : R[X])) =
      genDerangementPoly R s m := fun s m ↦ by rw [genDerangementPoly_def, nsmul_eq_mul]
  rw [hlhs, map_add, PowerSeries.coeff_C_mul, mul_add, hdef,
    mul_left_comm (n.factorial : R[X]), hdef, ← C_eq_natCast] at hd
  exact hd

/-- Pointwise evaluation of the order-shift recurrence for $\mathbb{D}_{n+1}^{(r)}(x)$. -/
theorem eval_genDerangementPoly_succ {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) (x : R) :
    (genDerangementPoly R r (n + 1)).eval x =
      (genDerangementPoly R r n).eval x +
        (r : R) * x * (genDerangementPoly R (r + 1) n).eval x := by
  have h := congrArg (eval x) (genDerangementPoly_succ (R := R) r n)
  simpa [eval_add, eval_mul, eval_C, eval_X] using h

/-- Convolutional expansion of $\mathbb{D}_n^{(r+1)}(X)$ in terms of $\mathbb{D}_k^{(r)}(X)$ for
$0 \le k \le n$:
$\mathbb{D}_n^{(r+1)}(X) = \sum_{k=0}^n \binom{n}{k} (n - k)! \, \mathbb{D}_k^{(r)}(X) X^{n-k}$. -/
theorem genDerangementPoly_succ_left_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R] (r n : ℕ) :
    genDerangementPoly R (r + 1) n =
      ∑ k ∈ Finset.range (n + 1),
        C ((n.choose k * (n - k).factorial : ℕ) : R) *
          genDerangementPoly R r k * X ^ (n - k) := by
  rw [genDerangementPoly_def, nsmul_eq_mul, PowerSeries.genDerangementEGF_succ_eq_mul,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hfac : (n.factorial : R[X]) =
      C ((n.choose k * (n - k).factorial : ℕ) : R) * (k.factorial : R[X]) := by
    have hnat : n.factorial = n.choose k * (n - k).factorial * k.factorial := by
      rw [mul_right_comm, Nat.choose_mul_factorial_mul_factorial hle]
    rw [hnat, Nat.cast_mul, C_eq_natCast]
  rw [hfac, PowerSeries.coeff_rescale, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk, zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one,
    mul_assoc (C _), ← mul_assoc (k.factorial : R[X]), ← nsmul_eq_mul, ← genDerangementPoly_def,
    mul_assoc]

/-- Convolutional recurrence relation for the generalized derangement polynomials:
$\mathbb{D}_{n+1}^{(r)}(X) = \mathbb{D}_n^{(r)}(X) + r X \sum_{k=0}^n \binom{n}{k} (n - k)! \,
\mathbb{D}_k^{(r)}(X) X^{n-k}$. -/
theorem genDerangementPoly_succ_eq_add_sum {R : Type*} [CommRing R] [Algebra ℚ R] (r n : ℕ) :
    genDerangementPoly R r (n + 1) =
      genDerangementPoly R r n +
        C (r : R) * X *
          ∑ k ∈ Finset.range (n + 1),
            C ((n.choose k * (n - k).factorial : ℕ) : R) *
              genDerangementPoly R r k * X ^ (n - k) := by
  rw [genDerangementPoly_succ, genDerangementPoly_succ_left_eq_sum]

/-- Pointwise evaluation of the convolutional recurrence relation for
$\mathbb{D}_{n+1}^{(r)}(x)$. -/
theorem eval_genDerangementPoly_succ_eq_add_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) (x : R) :
    (genDerangementPoly R r (n + 1)).eval x =
      (genDerangementPoly R r n).eval x +
        (r : R) * x *
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : R) * (genDerangementPoly R r k).eval x *
              x ^ (n - k) * ((n - k).factorial : R) := by
  rw [eval_genDerangementPoly_succ, genDerangementPoly_succ_left_eq_sum,
    ← coe_evalRingHom, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [coe_evalRingHom, eval_mul, eval_pow, eval_C, eval_X, Nat.cast_mul]
  ring

/-! ### Reciprocal relation between $\mathbb{D}_n^{(r)}$ and $d_n^{(r)}$ -/

/-- For any unit $u \in R^\times$ over a commutative $\mathbb{Q}$-algebra $R$, the polynomials
$\mathbb{D}_n^{(r)}$ and $d_n^{(r)}$ satisfy $u^n \mathbb{D}_n^{(r)}(u^{-1}) = d_n^{(r)}(u)$. -/
theorem units_pow_mul_eval_genDerangementPoly_inv {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) (u : Rˣ) :
    (u : R) ^ n * (genDerangementPoly R r n).eval (↑u⁻¹ : R) =
      (orderDerangementPoly R r n).eval (u : R) := by
  rw [eval_genDerangementPoly_eq_sum, eval_orderDerangementPoly_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hpow : (u : R) ^ n * (↑u⁻¹ : R) ^ k = (u : R) ^ (n - k) := by
    calc
      (u : R) ^ n * (↑u⁻¹ : R) ^ k
          = (u : R) ^ (n - k) * ((u : R) ^ k * (↑u⁻¹ : R) ^ k) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      _ = (u : R) ^ (n - k) := by rw [← mul_pow, Units.mul_inv, one_pow, mul_one]
  calc
    (u : R) ^ n * ((n.choose k : R) * (r.ascFactorial k : R) * (↑u⁻¹ : R) ^ k)
        = (n.choose k : R) * (r.ascFactorial k : R) * ((u : R) ^ n * (↑u⁻¹ : R) ^ k) := by ring
    _ = (n.choose k : R) * (r.ascFactorial k : R) * (u : R) ^ (n - k) := by rw [hpow]

/-- Over a characteristic-zero field $K$, for every $x \neq 0$,
$x^n \mathbb{D}_n^{(r)}(1 / x) = d_n^{(r)}(x)$. -/
theorem pow_mul_eval_genDerangementPoly_one_div {K : Type*} [Field K] [CharZero K]
    (r n : ℕ) {x : K} (hx : x ≠ 0) :
    x ^ n * (genDerangementPoly K r n).eval (1 / x) =
      (orderDerangementPoly K r n).eval x := by
  simpa [one_div] using units_pow_mul_eval_genDerangementPoly_inv r n (Units.mk0 x hx)

end Polynomial

/-! ### Formal derivative and Corollaries 2.6 & 2.7 for $d_n^{(r)}(x)$ -/

namespace PowerSeries
open _root_.PowerSeries

/-- Formal derivative of `PowerSeries.orderDerangementPolyEGF`:
$\frac{d}{dX}\left(\frac{e^{x X}}{(1 - X)^r}\right) = x \frac{e^{x X}}{(1 - X)^r} +
r \frac{e^{x X}}{(1 - X)^{r+1}}$. -/
theorem derivative_orderDerangementPolyEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : ℕ) (x : R) :
    d⁄dX (orderDerangementPolyEGF r x) =
      C x * orderDerangementPolyEGF r x + (r : R) • orderDerangementPolyEGF (r + 1) x := by
  rw [orderDerangementPolyEGF_def, orderDerangementPolyEGF_def,
    Derivation.leibniz, derivative_rescale_exp, derivative_invOneSubPow_val,
    smul_eq_mul, smul_eq_mul, mul_smul_comm, add_comm]
  congr 1; ring

/-- Product factorization of `PowerSeries.orderDerangementPolyEGF` at order $r + 1$:
$\frac{e^{x X}}{(1 - X)^{r+1}} = \frac{e^{x X}}{(1 - X)^r} \cdot \frac{1}{1 - X}$. -/
theorem orderDerangementPolyEGF_succ_eq_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : ℕ) (x : R) :
    orderDerangementPolyEGF (r + 1) x =
      orderDerangementPolyEGF r x * (invOneSubPow R 1).val := by
  rw [orderDerangementPolyEGF_def, orderDerangementPolyEGF_def, invOneSubPow_add, Units.val_mul,
    mul_assoc]

end PowerSeries

namespace Polynomial
open _root_.Polynomial

/-- Order-shift recurrence relation for the derangement polynomials of order $r$:
$d_{n+1}^{(r)}(X) = X d_n^{(r)}(X) + r d_n^{(r+1)}(X)$. -/
theorem orderDerangementPoly_succ {R : Type*} [CommRing R] [Algebra ℚ R] (r n : ℕ) :
    orderDerangementPoly R r (n + 1) =
      X * orderDerangementPoly R r n + C (r : R) * orderDerangementPoly R (r + 1) n := by
  have hd := congrArg (fun φ : R[X]⟦X⟧ ↦ (n.factorial : R[X]) * PowerSeries.coeff n φ)
    (PowerSeries.derivative_orderDerangementPolyEGF r (X : R[X]))
  have hlhs : (n.factorial : R[X]) *
      PowerSeries.coeff n (d⁄dX (PowerSeries.orderDerangementPolyEGF r (X : R[X]))) =
      orderDerangementPoly R r (n + 1) := by
    rw [PowerSeries.coeff_derivative, orderDerangementPoly_def, nsmul_eq_mul, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hdef : ∀ s m, (m.factorial : R[X]) *
      PowerSeries.coeff m (PowerSeries.orderDerangementPolyEGF s (X : R[X])) =
      orderDerangementPoly R s m := fun s m ↦ by rw [orderDerangementPoly_def, nsmul_eq_mul]
  rw [hlhs, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul, mul_add,
    mul_left_comm (n.factorial : R[X]) X, hdef,
    mul_left_comm (n.factorial : R[X]) (r : R[X]), hdef, ← C_eq_natCast] at hd
  exact hd

/-- Pointwise evaluation of the order-shift recurrence for $d_{n+1}^{(r)}(x)$, valid for all
$x \in R$ in any commutative $\mathbb{Q}$-algebra $R$. -/
theorem eval_orderDerangementPoly_succ {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) (x : R) :
    (orderDerangementPoly R r (n + 1)).eval x =
      x * (orderDerangementPoly R r n).eval x +
        (r : R) * (orderDerangementPoly R (r + 1) n).eval x := by
  have h := congrArg (eval x) (orderDerangementPoly_succ (R := R) r n)
  simpa [eval_add, eval_mul, eval_C, eval_X] using h

/-- Convolutional expansion of $d_n^{(r+1)}(X)$ in terms of $d_k^{(r)}(X)$ for $0 \le k \le n$:
$d_n^{(r+1)}(X) = \sum_{k=0}^n \binom{n}{k} (n - k)! \, d_k^{(r)}(X)$. -/
theorem orderDerangementPoly_succ_left_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R] (r n : ℕ) :
    orderDerangementPoly R (r + 1) n =
      ∑ k ∈ Finset.range (n + 1),
        C ((n.choose k * (n - k).factorial : ℕ) : R) * orderDerangementPoly R r k := by
  rw [orderDerangementPoly_def, nsmul_eq_mul, PowerSeries.orderDerangementPolyEGF_succ_eq_mul,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hfac : (n.factorial : R[X]) =
      C ((n.choose k * (n - k).factorial : ℕ) : R) * (k.factorial : R[X]) := by
    have hnat : n.factorial = n.choose k * (n - k).factorial * k.factorial := by
      rw [mul_right_comm, Nat.choose_mul_factorial_mul_factorial hle]
    rw [hnat, Nat.cast_mul, C_eq_natCast]
  rw [hfac, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk, zero_add,
    Nat.choose_zero_right, Nat.cast_one, mul_one, mul_assoc, ← nsmul_eq_mul,
    ← orderDerangementPoly_def]

/-- Convolutional recurrence relation for the derangement polynomials of order $r$:
$d_{n+1}^{(r)}(X) = X d_n^{(r)}(X) + r \sum_{k=0}^n \binom{n}{k} (n - k)! \, d_k^{(r)}(X)$. -/
theorem orderDerangementPoly_succ_eq_add_sum {R : Type*} [CommRing R] [Algebra ℚ R] (r n : ℕ) :
    orderDerangementPoly R r (n + 1) =
      X * orderDerangementPoly R r n +
        C (r : R) *
          ∑ k ∈ Finset.range (n + 1),
            C ((n.choose k * (n - k).factorial : ℕ) : R) * orderDerangementPoly R r k := by
  rw [orderDerangementPoly_succ, orderDerangementPoly_succ_left_eq_sum]

/-- Pointwise evaluation of the convolutional recurrence relation for $d_{n+1}^{(r)}(x)$, valid
for all $x \in R$ in any commutative $\mathbb{Q}$-algebra $R$. -/
theorem eval_orderDerangementPoly_succ_eq_add_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) (x : R) :
    (orderDerangementPoly R r (n + 1)).eval x =
      x * (orderDerangementPoly R r n).eval x +
        (r : R) *
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : R) * (orderDerangementPoly R r k).eval x * ((n - k).factorial : R) := by
  rw [eval_orderDerangementPoly_succ, orderDerangementPoly_succ_left_eq_sum,
    ← coe_evalRingHom, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [coe_evalRingHom, eval_mul, eval_C, Nat.cast_mul]
  ring

/-! ### Low-degree benchmark evaluations and derangement specializations -/

/-- At degree $n = 1$, $\mathbb{D}_1^{(r)}(X) = 1 + r X$. -/
theorem genDerangementPoly_one {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) :
    genDerangementPoly R r 1 = 1 + C (r : R) * X := by
  rw [genDerangementPoly_succ r 0, genDerangementPoly_zero, genDerangementPoly_zero, mul_one]

/-- At degree $n = 2$, $\mathbb{D}_2^{(r)}(X) = 1 + 2 r X + r (r + 1) X^2$. -/
theorem genDerangementPoly_two {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) :
    genDerangementPoly R r 2 =
      1 + C (2 * (r : R)) * X + C ((r : R) * ((r : R) + 1)) * X ^ 2 := by
  rw [genDerangementPoly_succ r 1, genDerangementPoly_one, genDerangementPoly_one]
  simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_ofNat, map_one]
  ring

/-- At degree $n = 1$, $d_1^{(r)}(X) = X + r$. -/
theorem orderDerangementPoly_one {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) :
    orderDerangementPoly R r 1 = X + C (r : R) := by
  rw [orderDerangementPoly_succ r 0, orderDerangementPoly_zero, orderDerangementPoly_zero,
    mul_one, mul_one]

/-- At degree $n = 2$, $d_2^{(r)}(X) = X^2 + 2 r X + r (r + 1)$. -/
theorem orderDerangementPoly_two {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) :
    orderDerangementPoly R r 2 =
      X ^ 2 + C (2 * (r : R)) * X + C ((r : R) * ((r : R) + 1)) := by
  rw [orderDerangementPoly_succ r 1, orderDerangementPoly_one, orderDerangementPoly_one]
  simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_ofNat, map_one]
  ring

/-- Specializing $\mathbb{D}_n^{(1)}$ at $-r$ and scaling by $(-1)^n$ recovers the cyclic
derangement number $d_{n, r}$: $(-1)^n \mathbb{D}_n^{(1)}(-r) = d_{n, r}$. -/
theorem neg_one_pow_mul_eval_genDerangementPoly_one_neg_natCast
    {R : Type*} [CommRing R] [Algebra ℚ R] (r n : ℕ) :
    (-1 : R) ^ n * (genDerangementPoly R 1 n).eval (-(r : R)) =
      (Nat.cyclicDerangementNum r n : R) := by
  rw [eval_genDerangementPoly_eq_sum, Nat.cyclicDerangementNum_eq_sum, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [Nat.one_ascFactorial]
  have hneg_r : (-(r : R)) ^ k = (-1 : R) ^ k * (r : R) ^ k := by rw [← mul_pow]; ring
  have hsign : (-1 : R) ^ n * (-1 : R) ^ k = (-1 : R) ^ (n - k) := by
    nth_rw 1 [← Nat.sub_add_cancel hle]
    rw [pow_add, mul_assoc, ← mul_pow]
    norm_num
  push_cast
  rw [hneg_r]
  calc
    (-1 : R) ^ n * ((n.choose k : R) * (k.factorial : R) * ((-1 : R) ^ k * (r : R) ^ k))
        = (n.choose k : R) * (k.factorial : R) * (r : R) ^ k *
            ((-1 : R) ^ n * (-1 : R) ^ k) := by ring
    _ = (n.choose k : R) * (k.factorial : R) * (r : R) ^ k * (-1 : R) ^ (n - k) := by rw [hsign]

/-- Specializing $\mathbb{D}_n^{(1)}$ at $-1$ and scaling by $(-1)^n$ recovers the classical
derangement number $D_n$: $(-1)^n \mathbb{D}_n^{(1)}(-1) = D_n$. -/
theorem neg_one_pow_mul_eval_genDerangementPoly_one_neg_one
    {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (-1 : R) ^ n * (genDerangementPoly R 1 n).eval (-1) = (numDerangements n : R) := by
  simpa using neg_one_pow_mul_eval_genDerangementPoly_one_neg_natCast (R := R) 1 n

end Polynomial

namespace PowerSeries
open _root_.PowerSeries

/-- Evaluating `PowerSeries.genDerangementEGF 1 (-r)` at $-X$ recovers
`PowerSeries.cyclicDerangementEGF R r`. -/
theorem evalNegHom_genDerangementEGF_one_neg_natCast
    {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) :
    evalNegHom (genDerangementEGF 1 (-(r : R))) = cyclicDerangementEGF R r := by
  ext n
  rw [evalNegHom, coeff_rescale, coeff_genDerangementEGF, coeff_cyclicDerangementEGF, ← mul_assoc,
    Polynomial.neg_one_pow_mul_eval_genDerangementPoly_one_neg_natCast]

end PowerSeries

end Papers.arxiv_2402_16160
