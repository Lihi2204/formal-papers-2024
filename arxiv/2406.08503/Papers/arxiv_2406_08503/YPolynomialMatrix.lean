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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: The Polynomial Family $Y_n(x; a, b, c, d)$ and Its Coefficient Matrix

This module formalizes Section 5 (`\section{A new family of polynomials and its matrix}`) of
Ezgi Polat and Yilmaz Simsek, *"Formulas of special polynomials involving Bernoulli polynomials
derived from matrix equations and Laplace transform"* (`arXiv:2406.08503v1`).

## Main declarations

- `Papers.«arxiv-2406.08503».yPoly`: the polynomial family
  $Y_n(x; a, b, c, d) = (cx + d)^{n+1} - (ax + b)^{n+1}$ in `R[X]`, together with
  `yPoly_def`, `yPoly_eq_sum_choose`, `coeff_yPoly`, `eval_yPoly`, `yPoly_zero`, `yPoly_one`, and
  `yPoly_two`.
- `Papers.«arxiv-2406.08503».yPolyMatrix`: the $(n + 1) \times (n + 2)$ coefficient matrix
  $M(Y_n(x; a, b, c, d))$ (`yPolyMatrix_def`, `yPolyMatrix_apply`, `yPolyMatrix_apply_eq_coeff`).
- `Papers.«arxiv-2406.08503».squareYPolyMatrix`: the $(n + 1) \times (n + 1)$ square
  specialization $M(Y_n(x; a, b, a, d))$ (`squareYPolyMatrix_def`, `squareYPolyMatrix_apply`,
  `squareYPolyMatrix_apply_eq_coeff`, `squareYPolyMatrix_one_zero_one_apply`).
- `Papers.«arxiv-2406.08503».blockTriangular_squareYPolyMatrix`,
  `Papers.«arxiv-2406.08503».det_squareYPolyMatrix`,
  `Papers.«arxiv-2406.08503».isUnit_det_squareYPolyMatrix_iff`,
  `Papers.«arxiv-2406.08503».isUnit_det_squareYPolyMatrix_iff_of_algebra_rat`: lower triangularity,
  closed-form determinant $(n + 1)! \, a^{n(n+1)/2} (d - b)^{n+1}$, and invertibility criteria.
- `Papers.«arxiv-2406.08503».squareYPolyMatrix_mulVec_monomial`,
  `Papers.«arxiv-2406.08503».inv_squareYPolyMatrix_mulVec_yPoly`,
  `Papers.«arxiv-2406.08503».errata_section5_yPoly_inv_matrix`: action of $M(Y_n(x; a, b, a, d))$
  and its inverse on the monomial basis, plus a counterexample to the literal $M^{-1}(Y_n)$
  equation in `main.tex`.
- `Papers.«arxiv-2406.08503».bernoulliPascalInvMatrix`,
  `Papers.«arxiv-2406.08503».squareYPolyMatrix_mul_bernoulliPascalInvMatrix`,
  `Papers.«arxiv-2406.08503».inv_squareYPolyMatrix_one_zero_one`,
  `Papers.«arxiv-2406.08503».inv_squareYPolyMatrix_one_zero_one_col_zero`: closed-form inverse of
  $M(Y_n(x; 1, 0, 1, 1))$ over any $\mathbb{Q}$-algebra in terms of binomial coefficients and
  Bernoulli numbers, showing that the first column lists $B_0, B_1, \dots, B_n$.
- `Papers.«arxiv-2406.08503».example_yPolyMatrix_six`,
  `Papers.«arxiv-2406.08503».example_inv_yPolyMatrix_six`: explicit $7 \times 7$ verification at
  $n = 6$.

## Source correspondence

Corresponds to Section 5 (`\label{section5}`, lines 595--699) of
`main.tex`:
- Definition and binomial expansion of $Y_n(x; a, b, c, d)$ (lines 603--617):
  `yPoly`, `yPoly_eq_sum_choose`, `coeff_yPoly`, `yPoly_zero`, `yPoly_one`, `yPoly_two`.
- Matrix $M(Y_n(x; a, b, c, d))$ (Eq. `(5.1)`, `\label{Y_m}`, lines 620--636):
  `yPolyMatrix` and square specialization `squareYPolyMatrix`.
- Monomial vector relation (lines 638--655):
  `squareYPolyMatrix_mulVec_monomial`, `inv_squareYPolyMatrix_mulVec_yPoly`, and
  `errata_section5_yPoly_inv_matrix`.
- Bernoulli-number inverse formula (lines 657--664):
  `bernoulliPascalInvMatrix`, `squareYPolyMatrix_mul_bernoulliPascalInvMatrix`,
  `inv_squareYPolyMatrix_one_zero_one`, `inv_squareYPolyMatrix_one_zero_one_col_zero`.
- $7 \times 7$ worked example at $n = 6$ (lines 666--698):
  `example_yPolyMatrix_six`, `example_inv_yPolyMatrix_six`.

## Formalization notes

Two statement discrepancies appear in Section 5 of `main.tex`
(`arXiv:2406.08503v1`):
1. On lines 639--655, the matrix equation writes $M^{-1}(Y_n(x; a, b, a, d))$ instead of
   $M(Y_n(x; a, b, a, d))$ multiplying the monomial column vector $[1, x, \dots, x^{n-1}]^T$ (in
   addition to indexing rows and columns up to $n - 1$ rather than $n$ for an
   $(n + 1) \times (n + 1)$ matrix). The exact relations are
   `squareYPolyMatrix_mulVec_monomial` and `inv_squareYPolyMatrix_mulVec_yPoly`, and
   `errata_section5_yPoly_inv_matrix` gives an explicit disproof at $n = 1, a = 1, b = 0, d = 1,
   x = 0$.
2. On line 657 ("first row of the inverse") and line 693 ("first column of the
   $M(Y_6(x; a, b, a, d))$ matrix"), the prose misstates where the Bernoulli numbers appear: they
   form the first column (index `0`) of the inverse matrix $M^{-1}(Y_n(x; 1, 0, 1, 1))$, as shown
   in `inv_squareYPolyMatrix_one_zero_one_col_zero` and `example_inv_yPolyMatrix_six`.
-/

@[expose] public section

namespace Papers.arxiv_2406_08503

open Polynomial
open scoped Matrix

section YPoly

/-- The polynomial $Y_n(x; a, b, c, d) = (c x + d)^{n+1} - (a x + b)^{n+1}$ in `R[X]`. -/
noncomputable def yPoly {R : Type*} [CommRing R] (n : ℕ) (a b c d : R) : R[X] :=
  (C c * X + C d) ^ (n + 1) - (C a * X + C b) ^ (n + 1)

theorem yPoly_def {R : Type*} [CommRing R] (n : ℕ) (a b c d : R) :
    yPoly n a b c d = (C c * X + C d) ^ (n + 1) - (C a * X + C b) ^ (n + 1) :=
  rfl

private lemma linear_pow_eq_sum_choose {R : Type*} [CommRing R] (m : ℕ) (u v : R) :
    (C u * X + C v) ^ m =
      ∑ j ∈ Finset.range (m + 1), C ((m.choose j : R) * u ^ j * v ^ (m - j)) * X ^ j := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    (C u * X) ^ j * C v ^ (m - j) * ↑(m.choose j)
        = (C (u ^ j) * C (v ^ (m - j)) * ↑(m.choose j)) * X ^ j := by
          rw [mul_pow, ← C_pow, ← C_pow]
          ring
    _ = C ((m.choose j : R) * u ^ j * v ^ (m - j)) * X ^ j := by
          simp only [map_mul, map_natCast]
          ring

/-- Binomial expansion of `yPoly n a b c d` in the monomial basis. -/
theorem yPoly_eq_sum_choose {R : Type*} [CommRing R] (n : ℕ) (a b c d : R) :
    yPoly n a b c d =
      ∑ j ∈ Finset.range (n + 2),
        C (((n + 1).choose j : R) * (c ^ j * d ^ (n + 1 - j) - a ^ j * b ^ (n + 1 - j))) *
          X ^ j := by
  rw [yPoly_def, linear_pow_eq_sum_choose, linear_pow_eq_sum_choose, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_sub, map_mul]
  ring

@[simp]
theorem coeff_yPoly {R : Type*} [CommRing R] (n j : ℕ) (a b c d : R) :
    (yPoly n a b c d).coeff j =
      ((n + 1).choose j : R) * (c ^ j * d ^ (n + 1 - j) - a ^ j * b ^ (n + 1 - j)) := by
  rw [yPoly_eq_sum_choose, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hj
  · rfl
  · have hlt : n + 1 < j := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

@[simp]
theorem eval_yPoly {R : Type*} [CommRing R] (n : ℕ) (a b c d x : R) :
    (yPoly n a b c d).eval x = (c * x + d) ^ (n + 1) - (a * x + b) ^ (n + 1) := by
  rw [yPoly_def]
  simp only [eval_sub, eval_pow, eval_add, eval_mul, eval_C, eval_X]

/-- Explicit formula for $Y_0(x; a, b, c, d) = (c - a) x + (d - b)$. -/
theorem yPoly_zero {R : Type*} [CommRing R] (a b c d : R) :
    yPoly 0 a b c d = C (c - a) * X + C (d - b) := by
  rw [yPoly_def]
  simp only [zero_add, pow_one, map_sub]
  ring

/-- Explicit formula for $Y_1(x; a, b, c, d)$. -/
theorem yPoly_one {R : Type*} [CommRing R] (a b c d : R) :
    yPoly 1 a b c d =
      C (c ^ 2 - a ^ 2) * X ^ 2 + C (2 * (c * d - a * b)) * X + C (d ^ 2 - b ^ 2) := by
  rw [yPoly_def]
  simp only [one_add_one_eq_two, map_sub, map_pow, map_mul, map_ofNat]
  ring

/-- Explicit formula for $Y_2(x; a, b, c, d)$. -/
theorem yPoly_two {R : Type*} [CommRing R] (a b c d : R) :
    yPoly 2 a b c d =
      C (c ^ 3 - a ^ 3) * X ^ 3 + C (3 * (c ^ 2 * d - a ^ 2 * b)) * X ^ 2 +
        C (3 * (c * d ^ 2 - a * b ^ 2)) * X + C (d ^ 3 - b ^ 3) := by
  rw [yPoly_def]
  simp only [map_sub, map_pow, map_mul, map_ofNat]
  ring

end YPoly

section YPolyMatrix

/-- The $(n + 1) \times (n + 2)$ coefficient matrix $M(Y_n(x; a, b, c, d))$ whose $i$-th row
records the coefficients of $Y_i(x; a, b, c, d)$ in the monomial basis $1, x, \dots, x^{n+1}$. -/
def yPolyMatrix {R : Type*} [CommRing R] (n : ℕ) (a b c d : R) :
    Matrix (Fin (n + 1)) (Fin (n + 2)) R :=
  Matrix.of fun (i : Fin (n + 1)) (j : Fin (n + 2)) ↦
    if (j : ℕ) ≤ (i : ℕ) + 1 then
      (((i : ℕ) + 1).choose (j : ℕ) : R) *
        (c ^ (j : ℕ) * d ^ ((i : ℕ) + 1 - (j : ℕ)) -
          a ^ (j : ℕ) * b ^ ((i : ℕ) + 1 - (j : ℕ)))
    else 0

theorem yPolyMatrix_def {R : Type*} [CommRing R] (n : ℕ) (a b c d : R) :
    yPolyMatrix n a b c d =
      Matrix.of fun (i : Fin (n + 1)) (j : Fin (n + 2)) ↦
        if (j : ℕ) ≤ (i : ℕ) + 1 then
          (((i : ℕ) + 1).choose (j : ℕ) : R) *
            (c ^ (j : ℕ) * d ^ ((i : ℕ) + 1 - (j : ℕ)) -
              a ^ (j : ℕ) * b ^ ((i : ℕ) + 1 - (j : ℕ)))
        else 0 :=
  rfl

@[simp]
theorem yPolyMatrix_apply {R : Type*} [CommRing R] (n : ℕ) (a b c d : R)
    (i : Fin (n + 1)) (j : Fin (n + 2)) :
    yPolyMatrix n a b c d i j =
      if (j : ℕ) ≤ (i : ℕ) + 1 then
        (((i : ℕ) + 1).choose (j : ℕ) : R) *
          (c ^ (j : ℕ) * d ^ ((i : ℕ) + 1 - (j : ℕ)) -
            a ^ (j : ℕ) * b ^ ((i : ℕ) + 1 - (j : ℕ)))
      else 0 :=
  rfl

/-- Every entry of `yPolyMatrix n a b c d` equals the corresponding polynomial coefficient of
`yPoly i a b c d`. -/
theorem yPolyMatrix_apply_eq_coeff {R : Type*} [CommRing R] (n : ℕ) (a b c d : R)
    (i : Fin (n + 1)) (j : Fin (n + 2)) :
    yPolyMatrix n a b c d i j = (yPoly (i : ℕ) a b c d).coeff (j : ℕ) := by
  rw [yPolyMatrix_apply, coeff_yPoly]
  split_ifs with hj
  · rfl
  · have hlt : (i : ℕ) + 1 < (j : ℕ) := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- The $(n + 1) \times (n + 1)$ square specialization $M(Y_n(x; a, b, a, d))$ obtained by
setting $c = a$ and dropping the vanishing last column. -/
def squareYPolyMatrix {R : Type*} [CommRing R] (n : ℕ) (a b d : R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i j : Fin (n + 1)) ↦ yPolyMatrix n a b a d i j.castSucc

theorem squareYPolyMatrix_def {R : Type*} [CommRing R] (n : ℕ) (a b d : R) :
    squareYPolyMatrix n a b d =
      Matrix.of fun (i j : Fin (n + 1)) ↦ yPolyMatrix n a b a d i j.castSucc :=
  rfl

@[simp]
theorem squareYPolyMatrix_apply {R : Type*} [CommRing R] (n : ℕ) (a b d : R)
    (i j : Fin (n + 1)) :
    squareYPolyMatrix n a b d i j = yPolyMatrix n a b a d i j.castSucc :=
  rfl

/-- Every entry of `squareYPolyMatrix n a b d` equals the corresponding polynomial coefficient of
`yPoly i a b a d`. -/
theorem squareYPolyMatrix_apply_eq_coeff {R : Type*} [CommRing R] (n : ℕ) (a b d : R)
    (i j : Fin (n + 1)) :
    squareYPolyMatrix n a b d i j = (yPoly (i : ℕ) a b a d).coeff (j : ℕ) := by
  rw [squareYPolyMatrix_apply, yPolyMatrix_apply_eq_coeff, Fin.val_castSucc]

/-- Entry formula for `squareYPolyMatrix n (1 : R) 0 1`: the `(i, j)`-entry equals
`((i + 1).choose j : R)` when `j ≤ i` and `0` when `i < j`. -/
theorem squareYPolyMatrix_one_zero_one_apply {R : Type*} [CommRing R] (n : ℕ)
    (i j : Fin (n + 1)) :
    squareYPolyMatrix n (1 : R) 0 1 i j =
      if (j : ℕ) ≤ (i : ℕ) then (((i : ℕ) + 1).choose (j : ℕ) : R) else 0 := by
  rw [squareYPolyMatrix_apply, yPolyMatrix_apply, Fin.val_castSucc]
  split_ifs with hle1 hle2 hle2
  · have hpos : (i : ℕ) + 1 - (j : ℕ) ≠ 0 := by omega
    simp [zero_pow hpos]
  · have heq : (i : ℕ) + 1 - (j : ℕ) = 0 := by omega
    simp [heq]
  · exfalso
    omega
  · rfl

/-- The square matrix `squareYPolyMatrix n a b d` is lower triangular. -/
theorem blockTriangular_squareYPolyMatrix {R : Type*} [CommRing R] (n : ℕ) (a b d : R) :
    (squareYPolyMatrix n a b d).BlockTriangular OrderDual.toDual := by
  intro i j hij
  have hlt : (i : ℕ) < (j : ℕ) := hij
  rw [squareYPolyMatrix_apply, yPolyMatrix_apply, Fin.val_castSucc]
  split_ifs with hle
  · have heq : (i : ℕ) + 1 - (j : ℕ) = 0 := by omega
    simp [heq]
  · rfl

/-- Closed-form determinant of `squareYPolyMatrix n a b d`:
$$\det M(Y_n(x; a, b, a, d)) = (n + 1)! \, a^{n(n+1)/2} (d - b)^{n+1}.$$ -/
theorem det_squareYPolyMatrix {R : Type*} [CommRing R] (n : ℕ) (a b d : R) :
    (squareYPolyMatrix n a b d).det =
      ((n + 1).factorial : R) * (a ^ (n * (n + 1) / 2) * (d - b) ^ (n + 1)) := by
  rw [Matrix.det_of_isLowerTriangular _ (blockTriangular_squareYPolyMatrix n a b d)]
  have hdiag : ∀ i : Fin (n + 1),
      squareYPolyMatrix n a b d i i = (((i : ℕ) + 1 : ℕ) : R) * (a ^ (i : ℕ) * (d - b)) := by
    intro i
    simp
    ring
  simp_rw [hdiag, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfact : (∏ i : Fin (n + 1), (((i : ℕ) + 1 : ℕ) : R)) = ((n + 1).factorial : R) := by
    rw [Fin.prod_univ_eq_prod_range fun k ↦ ((k + 1 : ℕ) : R), ← Nat.cast_prod,
      Finset.prod_range_add_one_eq_factorial]
  have hpow : (∏ i : Fin (n + 1), a ^ (i : ℕ)) = a ^ (n * (n + 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range fun k ↦ k, Finset.sum_range_id,
      Nat.add_sub_cancel, Nat.mul_comm]
  rw [hfact, hpow]

/-- Over a commutative ring `R`, `squareYPolyMatrix n a b d` has unit determinant if and only if
`(n + 1)!` is a unit in `R`, `a` is a unit when `n ≠ 0`, and `d - b` is a unit. -/
theorem isUnit_det_squareYPolyMatrix_iff {R : Type*} [CommRing R] (n : ℕ) (a b d : R) :
    IsUnit (squareYPolyMatrix n a b d).det ↔
      IsUnit ((n + 1).factorial : R) ∧ (n = 0 ∨ IsUnit a) ∧ IsUnit (d - b) := by
  rw [det_squareYPolyMatrix, (Commute.all _ _).isUnit_mul_iff,
    (Commute.all _ _).isUnit_mul_iff, isUnit_pow_succ_iff]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have htri : n * (n + 1) / 2 ≠ 0 := by
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hpos : 2 ≤ n * (n + 1) := Nat.mul_le_mul hn1 (Nat.succ_le_succ hn1)
      omega
    simp [hn, isUnit_pow_iff htri]

/-- Over any `ℚ`-algebra `R`, `squareYPolyMatrix n a b d` has unit determinant if and only if
`a` is a unit when `n ≠ 0` and `d - b` is a unit. -/
theorem isUnit_det_squareYPolyMatrix_iff_of_algebra_rat {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (a b d : R) :
    IsUnit (squareYPolyMatrix n a b d).det ↔ (n = 0 ∨ IsUnit a) ∧ IsUnit (d - b) := by
  have hfact : IsUnit ((n + 1).factorial : R) := by
    have hq : IsUnit (((n + 1).factorial : ℕ) : ℚ) :=
      Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1)))
    simpa [map_natCast] using hq.map (algebraMap ℚ R)
  rw [isUnit_det_squareYPolyMatrix_iff, and_iff_right hfact]

/-- Multiplying `squareYPolyMatrix n a b d` by the monomial column vector `(1, x, …, x^n)^T`
produces `(Y_0(x; a, b, a, d), …, Y_n(x; a, b, a, d))^T`. -/
theorem squareYPolyMatrix_mulVec_monomial {R : Type*} [CommRing R] (n : ℕ) (a b d x : R) :
    (squareYPolyMatrix n a b d) *ᵥ (fun i : Fin (n + 1) ↦ x ^ (i : ℕ)) =
      fun i : Fin (n + 1) ↦ (yPoly (i : ℕ) a b a d).eval x := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  simp_rw [squareYPolyMatrix_apply_eq_coeff]
  rw [Fin.sum_univ_eq_sum_range fun k ↦ (yPoly (i : ℕ) a b a d).coeff k * x ^ k]
  have hrhs : (yPoly (i : ℕ) a b a d).eval x =
      ∑ k ∈ Finset.range ((i : ℕ) + 1),
        (((i : ℕ) + 1).choose k : R) *
          (a ^ k * d ^ ((i : ℕ) + 1 - k) - a ^ k * b ^ ((i : ℕ) + 1 - k)) * x ^ k := by
    rw [yPoly_eq_sum_choose, eval_finsetSum]
    simp_rw [eval_mul, eval_C, eval_pow, eval_X]
    rw [Finset.sum_range_succ]
    simp
  rw [hrhs]
  symm
  have hsub : Finset.range ((i : ℕ) + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (Nat.succ_le_of_lt i.isLt)
  refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
  · intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hk
    rw [coeff_yPoly]
    rcases eq_or_lt_of_le hk.2 with rfl | hlt
    · simp
    · simp [Nat.choose_eq_zero_of_lt hlt]
  · intro k _
    rw [coeff_yPoly]

/-- When `squareYPolyMatrix n a b d` has unit determinant, multiplying its inverse by
`(Y_0(x; a, b, a, d), …, Y_n(x; a, b, a, d))^T` recovers the monomial vector
`(1, x, …, x^n)^T`. -/
theorem inv_squareYPolyMatrix_mulVec_yPoly {R : Type*} [CommRing R] (n : ℕ) (a b d x : R)
    (hdet : IsUnit (squareYPolyMatrix n a b d).det) :
    (squareYPolyMatrix n a b d)⁻¹ *ᵥ (fun i : Fin (n + 1) ↦ (yPoly (i : ℕ) a b a d).eval x) =
      fun i : Fin (n + 1) ↦ x ^ (i : ℕ) := by
  rw [← squareYPolyMatrix_mulVec_monomial, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

end YPolyMatrix

section BernoulliInverse

/-- Closed-form inverse of `squareYPolyMatrix n (1 : R) 0 1` over a `ℚ`-algebra `R`, whose
`(j, r)`-entry is `((j.choose r : ℚ) / (r + 1)) * bernoulli (j - r)` for `r ≤ j` and `0`
otherwise. -/
def bernoulliPascalInvMatrix (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (j r : Fin (n + 1)) ↦
    if (r : ℕ) ≤ (j : ℕ) then
      algebraMap ℚ R
        ((((j : ℕ).choose (r : ℕ) : ℚ) / ((r : ℕ) + 1 : ℚ)) *
          _root_.bernoulli ((j : ℕ) - (r : ℕ)))
    else 0

theorem bernoulliPascalInvMatrix_def (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    bernoulliPascalInvMatrix R n =
      Matrix.of fun (j r : Fin (n + 1)) ↦
        if (r : ℕ) ≤ (j : ℕ) then
          algebraMap ℚ R
            ((((j : ℕ).choose (r : ℕ) : ℚ) / ((r : ℕ) + 1 : ℚ)) *
              _root_.bernoulli ((j : ℕ) - (r : ℕ)))
        else 0 :=
  rfl

@[simp]
theorem bernoulliPascalInvMatrix_apply (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ)
    (j r : Fin (n + 1)) :
    bernoulliPascalInvMatrix R n j r =
      if (r : ℕ) ≤ (j : ℕ) then
        algebraMap ℚ R
          ((((j : ℕ).choose (r : ℕ) : ℚ) / ((r : ℕ) + 1 : ℚ)) *
            _root_.bernoulli ((j : ℕ) - (r : ℕ)))
      else 0 :=
  rfl

private lemma sum_pascal_bernoulli_entry (n I K : ℕ) (hI : I < n + 1) :
    (∑ j ∈ Finset.range (n + 1),
      (if j ≤ I then ((I + 1).choose j : ℚ) else 0) *
        (if K ≤ j then ((j.choose K : ℚ) / (K + 1 : ℚ)) * _root_.bernoulli (j - K) else 0)) =
      if I = K then 1 else 0 := by
  by_cases hIK : K ≤ I
  · have hsub : Finset.Ico K (I + 1) ⊆ Finset.range (n + 1) := by
      intro j hj
      simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
      omega
    have hrestrict :
        (∑ j ∈ Finset.Ico K (I + 1),
          ((I + 1).choose j : ℚ) *
            (((j.choose K : ℚ) / (K + 1 : ℚ)) * _root_.bernoulli (j - K))) =
        ∑ j ∈ Finset.range (n + 1),
          (if j ≤ I then ((I + 1).choose j : ℚ) else 0) *
            (if K ≤ j then ((j.choose K : ℚ) / (K + 1 : ℚ)) * _root_.bernoulli (j - K) else 0) := by
      have hcongr :
          (∑ j ∈ Finset.Ico K (I + 1),
            ((I + 1).choose j : ℚ) *
              (((j.choose K : ℚ) / (K + 1 : ℚ)) * _root_.bernoulli (j - K))) =
          ∑ j ∈ Finset.Ico K (I + 1),
            (if j ≤ I then ((I + 1).choose j : ℚ) else 0) *
              (if K ≤ j then
                ((j.choose K : ℚ) / (K + 1 : ℚ)) * _root_.bernoulli (j - K) else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Ico] at hj
        have hjI : j ≤ I := by omega
        simp [hjI, hj.1]
      rw [hcongr]
      refine Finset.sum_subset hsub ?_
      intro j _ hjn
      simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hjn
      rcases hjn with hlt | hgt
      · simp [not_le.mpr hlt]
      · have hnot : ¬ j ≤ I := by omega
        simp [hnot]
    rw [← hrestrict, Finset.sum_Ico_eq_sum_range]
    have hdiff : I + 1 - K = I - K + 1 := by omega
    rw [hdiff]
    have hterm :
        (∑ s ∈ Finset.range (I - K + 1),
          ((I + 1).choose (K + s) : ℚ) *
            ((((K + s).choose K : ℚ) / (K + 1 : ℚ)) * _root_.bernoulli (K + s - K))) =
          (((I + 1).choose K : ℚ) / (K + 1 : ℚ)) *
            ∑ s ∈ Finset.range (I - K + 1),
              ((I - K + 1).choose s : ℚ) * _root_.bernoulli s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Nat.add_sub_cancel_left]
      have hch : (I + 1).choose (K + s) * (K + s).choose K =
          (I + 1).choose K * (I - K + 1).choose s := by
        rw [Nat.choose_mul (Nat.le_add_right K s), hdiff, Nat.add_sub_cancel_left]
      have hchQ : ((I + 1).choose (K + s) : ℚ) * ((K + s).choose K : ℚ) =
          ((I + 1).choose K : ℚ) * ((I - K + 1).choose s : ℚ) := by
        exact_mod_cast hch
      calc
        ((I + 1).choose (K + s) : ℚ) *
            ((((K + s).choose K : ℚ) / (K + 1 : ℚ)) * _root_.bernoulli s)
          = (((I + 1).choose (K + s) : ℚ) * ((K + s).choose K : ℚ)) / (K + 1 : ℚ) *
              _root_.bernoulli s := by ring
        _ = (((I + 1).choose K : ℚ) * ((I - K + 1).choose s : ℚ)) / (K + 1 : ℚ) *
              _root_.bernoulli s := by rw [hchQ]
        _ = (((I + 1).choose K : ℚ) / (K + 1 : ℚ)) *
              (((I - K + 1).choose s : ℚ) * _root_.bernoulli s) := by ring
    rw [hterm, _root_.sum_bernoulli]
    rcases eq_or_ne I K with rfl | hne
    · have hne0 : (I : ℚ) + 1 ≠ 0 := by positivity
      simp [Nat.choose_succ_self_right, div_self hne0]
    · have hne0 : I - K ≠ 0 := by omega
      simp [hne, hne0]
  · have hne : I ≠ K := by omega
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjI : j ≤ I
    · have hKj : ¬ K ≤ j := by omega
      simp [hjI, hKj]
    · simp [hjI]

private lemma squareYPolyMatrix_rat_mul_bernoulliPascalInvMatrix (n : ℕ) :
    squareYPolyMatrix n (1 : ℚ) 0 1 * bernoulliPascalInvMatrix ℚ n = 1 := by
  ext i r
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [squareYPolyMatrix_one_zero_one_apply, bernoulliPascalInvMatrix_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Fin.sum_univ_eq_sum_range fun j ↦
    (if j ≤ (i : ℕ) then (((i : ℕ) + 1).choose j : ℚ) else 0) *
      (if (r : ℕ) ≤ j then
        ((j.choose (r : ℕ) : ℚ) / ((r : ℕ) + 1 : ℚ)) * _root_.bernoulli (j - (r : ℕ)) else 0)]
  rw [sum_pascal_bernoulli_entry n (i : ℕ) (r : ℕ) i.isLt]
  simp [Fin.ext_iff]

/-- For any `ℚ`-algebra `R`, `bernoulliPascalInvMatrix R n` is a right inverse of
`squareYPolyMatrix n (1 : R) 0 1`. -/
theorem squareYPolyMatrix_mul_bernoulliPascalInvMatrix {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) :
    squareYPolyMatrix n (1 : R) 0 1 * bernoulliPascalInvMatrix R n = 1 := by
  have h1 : (squareYPolyMatrix n (1 : ℚ) 0 1).map (algebraMap ℚ R) =
      squareYPolyMatrix n (1 : R) 0 1 := by
    ext i j
    simp only [Matrix.map_apply, squareYPolyMatrix_one_zero_one_apply, apply_ite (algebraMap ℚ R),
      map_zero, map_natCast]
  have h2 : (bernoulliPascalInvMatrix ℚ n).map (algebraMap ℚ R) =
      bernoulliPascalInvMatrix R n := by
    ext j r
    simp only [Matrix.map_apply, bernoulliPascalInvMatrix_apply,
      Algebra.algebraMap_self, RingHom.id_apply, apply_ite (algebraMap ℚ R), map_zero]
  rw [← h1, ← h2, ← Matrix.map_mul, squareYPolyMatrix_rat_mul_bernoulliPascalInvMatrix,
    Matrix.map_one (algebraMap ℚ R) (map_zero _) (map_one _)]

/-- Closed-form inverse of `squareYPolyMatrix n (1 : R) 0 1` over any `ℚ`-algebra `R`. -/
theorem inv_squareYPolyMatrix_one_zero_one {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (squareYPolyMatrix n (1 : R) 0 1)⁻¹ = bernoulliPascalInvMatrix R n :=
  Matrix.inv_eq_right_inv (squareYPolyMatrix_mul_bernoulliPascalInvMatrix n)

/-- The first column of `(squareYPolyMatrix n (1 : R) 0 1)⁻¹` consists of the Bernoulli numbers
`B_0, B_1, …, B_n` mapped into `R`. -/
theorem inv_squareYPolyMatrix_one_zero_one_col_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (j : Fin (n + 1)) :
    (squareYPolyMatrix n (1 : R) 0 1)⁻¹ j 0 = algebraMap ℚ R (_root_.bernoulli j) := by
  rw [inv_squareYPolyMatrix_one_zero_one, bernoulliPascalInvMatrix_apply]
  simp

end BernoulliInverse

section ExamplesAndErrata

private lemma bernoulli_four : _root_.bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

private lemma bernoulli_six : _root_.bernoulli 6 = 1 / 42 := by
  have hsum := _root_.sum_bernoulli 7
  have hb3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb5 : _root_.bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, hb3, bernoulli_four, hb5] at hsum
  norm_num [Nat.choose] at hsum
  linarith

/-- Counterexample disproving the literal $M^{-1}(Y_n)$ equation on lines 639--655 of
`main.tex`: at $n = 1, a = 1, b = 0, d = 1, x = 0$, the second
component of $M^{-1}(Y_1(x; 1, 0, 1, 1)) [1, 0]^T$ is $-1/2$, whereas $Y_1(0; 1, 0, 1, 1) = 1$. -/
theorem errata_section5_yPoly_inv_matrix :
    ((squareYPolyMatrix 1 (1 : ℚ) 0 1)⁻¹ *ᵥ ![1, 0]) 1 = -1 / 2 ∧
      (yPoly 1 (1 : ℚ) 0 1 1).eval 0 = 1 ∧
      ((squareYPolyMatrix 1 (1 : ℚ) 0 1)⁻¹ *ᵥ ![1, 0]) 1 ≠ (yPoly 1 (1 : ℚ) 0 1 1).eval 0 := by
  have hinv : ((squareYPolyMatrix 1 (1 : ℚ) 0 1)⁻¹ *ᵥ ![1, 0]) 1 = -1 / 2 := by
    rw [inv_squareYPolyMatrix_one_zero_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [bernoulliPascalInvMatrix_apply]
  have heval : (yPoly 1 (1 : ℚ) 0 1 1).eval 0 = 1 := by
    rw [eval_yPoly]
    norm_num
  exact ⟨hinv, heval, by rw [hinv, heval]; norm_num⟩

/-- Explicit $7 \times 7$ specialization $M(Y_6(x; 1, 0, 1, 1))$ over $\mathbb{Q}$. -/
theorem example_yPolyMatrix_six :
    squareYPolyMatrix 6 (1 : ℚ) 0 1 =
      Matrix.of
        ![![1, 0, 0, 0, 0, 0, 0],
          ![1, 2, 0, 0, 0, 0, 0],
          ![1, 3, 3, 0, 0, 0, 0],
          ![1, 4, 6, 4, 0, 0, 0],
          ![1, 5, 10, 10, 5, 0, 0],
          ![1, 6, 15, 20, 15, 6, 0],
          ![1, 7, 21, 35, 35, 21, 7]] := by
  ext i j
  rw [squareYPolyMatrix_one_zero_one_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num [Nat.choose]

/-- Explicit $7 \times 7$ inverse matrix $M^{-1}(Y_6(x; 1, 0, 1, 1))$ over $\mathbb{Q}$, whose
first column displays the Bernoulli numbers $B_0, B_1, \dots, B_6$. -/
theorem example_inv_yPolyMatrix_six :
    (squareYPolyMatrix 6 (1 : ℚ) 0 1)⁻¹ =
      Matrix.of
        ![![1, 0, 0, 0, 0, 0, 0],
          ![-1 / 2, 1 / 2, 0, 0, 0, 0, 0],
          ![1 / 6, -1 / 2, 1 / 3, 0, 0, 0, 0],
          ![0, 1 / 4, -1 / 2, 1 / 4, 0, 0, 0],
          ![-1 / 30, 0, 1 / 3, -1 / 2, 1 / 5, 0, 0],
          ![0, -1 / 12, 0, 5 / 12, -1 / 2, 1 / 6, 0],
          ![1 / 42, 0, -1 / 6, 0, 1 / 2, -1 / 2, 1 / 7]] := by
  have hb3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb5 : _root_.bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  rw [inv_squareYPolyMatrix_one_zero_one]
  ext i j
  rw [bernoulliPascalInvMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [bernoulli_zero, bernoulli_one, bernoulli_two, hb3, bernoulli_four, hb5,
      bernoulli_six] <;> norm_num [Nat.choose]

end ExamplesAndErrata

end Papers.arxiv_2406_08503
