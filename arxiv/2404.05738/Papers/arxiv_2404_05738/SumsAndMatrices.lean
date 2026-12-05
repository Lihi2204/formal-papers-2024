module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Cerda-Morales, "On Generalized
   Bihyperbolic Third-order Jacobsthal Polynomials", arXiv:2404.05738 (v1),
   https://arxiv.org/abs/2404.05738v1, DOI: https://doi.org/10.21136/MB.2024.0037-24. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05738.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Summation Formulas and Matrix Generators for Generalized Bihyperbolic Jacobsthal Polynomials

This module formalizes the summation identities and matrix generator representations in Section
2 of Gamaliel Cerda-Morales, *"On Generalized Bihyperbolic Third-order Jacobsthal
Polynomials"* (`arXiv:2404.05738v1`).

## Main declarations

* `Papers.arxiv_2404_05738.three_mul_sub_one_mul_sum_thirdOrderJacobsthal`,
  `Papers.arxiv_2404_05738.sum_thirdOrderJacobsthal_eq`,
  `Papers.arxiv_2404_05738.sum_thirdOrderJacobsthal_eq_of_cube_ne_one`: closed-form partial-sum
  identities for evaluated third-order Jacobsthal polynomials over commutative rings and fields.
* `Papers.arxiv_2404_05738.three_mul_sub_one_smul_sum_genBihyperbolicJacobsthal`,
  `Papers.arxiv_2404_05738.sum_genBihyperbolicJacobsthal_eq`,
  `Papers.arxiv_2404_05738.sum_genBihyperbolicJacobsthal_eq_of_cube_ne_one`: partial-sum
  identities for generalized bihyperbolic third-order Jacobsthal polynomials.
* `Papers.arxiv_2404_05738.jacobsthalQMatrix`,
  `Papers.arxiv_2404_05738.jacobsthalQMatrix_apply`,
  `Papers.arxiv_2404_05738.jacobsthalQMatrixBihyperbolic`,
  `Papers.arxiv_2404_05738.jacobsthalQMatrixBihyperbolic_def`,
  `Papers.arxiv_2404_05738.jacobsthalQMatrixBihyperbolic_apply`,
  `Papers.arxiv_2404_05738.jacobsthalQMatrixBihyperbolic_pow`: the `3 × 3` companion generator
  matrix `Q_J(x)` over `R` and its base-change image in `Bihyperbolic R`.
* `Papers.arxiv_2404_05738.mulVec_genBihyperbolicJacobsthal`: one-step matrix-vector recurrence
  for consecutive generalized bihyperbolic third-order Jacobsthal polynomials (`1 ≤ n`).
* `Papers.arxiv_2404_05738.tAux`, `Papers.arxiv_2404_05738.tAux_def`,
  `Papers.arxiv_2404_05738.tAux_succ`,
  `Papers.arxiv_2404_05738.genBihyperbolicJacobsthalMatrix`,
  `Papers.arxiv_2404_05738.genBihyperbolicJacobsthalMatrix_apply`,
  `Papers.arxiv_2404_05738.genBihyperbolicJacobsthalMatrix_succ`,
  `Papers.arxiv_2404_05738.genBihyperbolicJacobsthalMatrix_eq_mul_pow`,
  `Papers.arxiv_2404_05738.genBihyperbolicJacobsthalMatrix_eq_mul_map_pow`: the `3 × 3`
  generating matrix `M_n` and its power representation `M_n = M_0 * Q_J(x) ^ n`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2404.05738v1`), Section 2:
* Lemma 2.10 (Proposition 5 of `\cite{Ce}`, `\eqref{sum}`):
  `three_mul_sub_one_mul_sum_thirdOrderJacobsthal`, `sum_thirdOrderJacobsthal_eq`,
  `sum_thirdOrderJacobsthal_eq_of_cube_ne_one`.
* Theorem 2.11 (`\eqref{suma}`): `three_mul_sub_one_smul_sum_genBihyperbolicJacobsthal`,
  `sum_genBihyperbolicJacobsthal_eq`, `sum_genBihyperbolicJacobsthal_eq_of_cube_ne_one`.
* Theorem 2.12: `jacobsthalQMatrix`, `jacobsthalQMatrix_apply`, `jacobsthalQMatrixBihyperbolic`,
  `jacobsthalQMatrixBihyperbolic_def`, `jacobsthalQMatrixBihyperbolic_apply`,
  `mulVec_genBihyperbolicJacobsthal`.
* Theorem 2.13 (`\eqref{mat}`): `tAux`, `tAux_def`, `tAux_succ`,
  `genBihyperbolicJacobsthalMatrix`, `genBihyperbolicJacobsthalMatrix_apply`,
  `genBihyperbolicJacobsthalMatrix_succ`, `jacobsthalQMatrixBihyperbolic_pow`,
  `genBihyperbolicJacobsthalMatrix_eq_mul_pow`,
  `genBihyperbolicJacobsthalMatrix_eq_mul_map_pow`.

## Formalization Notes

* In `\eqref{sum}` (line 337), `\eqref{suma}` (line 344), and the induction step on line 363 of
  `main.tex` (`arXiv:2404.05738v1`), the summand inside
  `\sum_{s=0}^{n}` (and `\sum_{s=0}^{n+1}`) is printed with index `n` instead of the dummy
  summation index `s`, whereas the induction identity on line 363 confirms the intended sum over
  `s = 0..n`.
-/

@[expose] public section

namespace Papers.arxiv_2404_05738

open scoped Matrix

/-! ### Summation formulas -/

/-- Cleared-denominator partial-sum identity for evaluated third-order Jacobsthal polynomials over
any commutative ring `R`:
`3 * (x - 1) * ∑ s ∈ Finset.range (n + 1), J^{(3)}_s(x) =
  J^{(3)}_{n+2}(x) - (x - 2) * J^{(3)}_{n+1}(x) + x * J^{(3)}_n(x) - 1`. -/
theorem three_mul_sub_one_mul_sum_thirdOrderJacobsthal {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (3 * (x - 1)) * ∑ s ∈ Finset.range (n + 1), (Polynomial.thirdOrderJacobsthalPoly R s).eval x =
      (Polynomial.thirdOrderJacobsthalPoly R (n + 2)).eval x -
        (x - 2) * (Polynomial.thirdOrderJacobsthalPoly R (n + 1)).eval x +
        x * (Polynomial.thirdOrderJacobsthalPoly R n).eval x - 1 :=
  Polynomial.three_mul_sub_one_mul_sum_eval_thirdOrderJacobsthalPoly x n

/-- Closed-form partial-sum formula for evaluated third-order Jacobsthal polynomials over a field
`K` with `(3 : K) ≠ 0` and `x ≠ 1`. -/
theorem sum_thirdOrderJacobsthal_eq {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {x : K} (hx : x ≠ 1)
    (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), (Polynomial.thirdOrderJacobsthalPoly K s).eval x =
      (3 * (x - 1))⁻¹ *
        ((Polynomial.thirdOrderJacobsthalPoly K (n + 2)).eval x -
          (x - 2) * (Polynomial.thirdOrderJacobsthalPoly K (n + 1)).eval x +
          x * (Polynomial.thirdOrderJacobsthalPoly K n).eval x - 1) :=
  Polynomial.sum_eval_thirdOrderJacobsthalPoly_eq_div h3 hx n

/-- Closed-form partial-sum formula for evaluated third-order Jacobsthal polynomials over a field
`K` with `(3 : K) ≠ 0` and `x ^ 3 ≠ 1`. -/
theorem sum_thirdOrderJacobsthal_eq_of_cube_ne_one {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    {x : K} (hx : x ^ 3 ≠ 1) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), (Polynomial.thirdOrderJacobsthalPoly K s).eval x =
      (3 * (x - 1))⁻¹ *
        ((Polynomial.thirdOrderJacobsthalPoly K (n + 2)).eval x -
          (x - 2) * (Polynomial.thirdOrderJacobsthalPoly K (n + 1)).eval x +
          x * (Polynomial.thirdOrderJacobsthalPoly K n).eval x - 1) :=
  Polynomial.sum_eval_thirdOrderJacobsthalPoly_eq_div_of_cube_ne_one h3 hx n

/-- Cleared-denominator partial-sum identity for generalized bihyperbolic third-order Jacobsthal
polynomials over any commutative ring `R`. -/
theorem three_mul_sub_one_smul_sum_genBihyperbolicJacobsthal {R : Type*} [CommRing R]
    (x : R) (a b c n : ℕ) :
    (3 * (x - 1)) • ∑ s ∈ Finset.range (n + 1), genBihyperbolicJacobsthal x a b c s =
      (2 * x - 3) • genBihyperbolicJacobsthal x a b c 0 +
        (x - 2) • genBihyperbolicJacobsthal x a b c 1 -
        genBihyperbolicJacobsthal x a b c 2 +
        genBihyperbolicJacobsthal x a b c (n + 2) -
        (x - 2) • genBihyperbolicJacobsthal x a b c (n + 1) +
        x • genBihyperbolicJacobsthal x a b c n := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    ext <;> simp only [map_add, map_sub, map_smul, smul_eq_mul] <;> ring
  | succ n ih =>
    rw [Finset.sum_range_succ, smul_add, ih, show n + 1 + 2 = n + 3 from rfl,
      genBihyperbolicJacobsthal_add_three]
    ext <;> simp only [map_add, map_sub, map_smul, smul_eq_mul] <;> ring

/-- Closed-form partial-sum formula for generalized bihyperbolic third-order Jacobsthal polynomials
over a field `K` with `(3 : K) ≠ 0` and `x ≠ 1`. -/
theorem sum_genBihyperbolicJacobsthal_eq {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    {x : K} (hx : x ≠ 1) (a b c n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), genBihyperbolicJacobsthal x a b c s =
      (3 * (x - 1))⁻¹ •
        ((2 * x - 3) • genBihyperbolicJacobsthal x a b c 0 +
          (x - 2) • genBihyperbolicJacobsthal x a b c 1 -
          genBihyperbolicJacobsthal x a b c 2 +
          genBihyperbolicJacobsthal x a b c (n + 2) -
          (x - 2) • genBihyperbolicJacobsthal x a b c (n + 1) +
          x • genBihyperbolicJacobsthal x a b c n) := by
  have hne : (3 * (x - 1) : K) ≠ 0 := mul_ne_zero h3 (sub_ne_zero.mpr hx)
  rw [← three_mul_sub_one_smul_sum_genBihyperbolicJacobsthal x a b c n, inv_smul_smul₀ hne]

/-- Closed-form partial-sum formula for generalized bihyperbolic third-order Jacobsthal polynomials
over a field `K` with `(3 : K) ≠ 0` and `x ^ 3 ≠ 1`. -/
theorem sum_genBihyperbolicJacobsthal_eq_of_cube_ne_one {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    {x : K} (hx : x ^ 3 ≠ 1) (a b c n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), genBihyperbolicJacobsthal x a b c s =
      (3 * (x - 1))⁻¹ •
        ((2 * x - 3) • genBihyperbolicJacobsthal x a b c 0 +
          (x - 2) • genBihyperbolicJacobsthal x a b c 1 -
          genBihyperbolicJacobsthal x a b c 2 +
          genBihyperbolicJacobsthal x a b c (n + 2) -
          (x - 2) • genBihyperbolicJacobsthal x a b c (n + 1) +
          x • genBihyperbolicJacobsthal x a b c n) :=
  sum_genBihyperbolicJacobsthal_eq h3 (fun h ↦ hx (by rw [h, one_pow])) a b c n

/-! ### Matrix generators -/

/-- The `3 × 3` companion generator matrix `Q_J(x)` over a commutative ring `R`, with rows
`[x - 1, x - 1, x]`, `[1, 0, 0]`, `[0, 1, 0]`. -/
def jacobsthalQMatrix {R : Type*} [CommRing R] (x : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => x - 1
    | 0, 1 => x - 1
    | 0, 2 => x
    | 1, 0 => 1
    | 2, 1 => 1
    | _, _ => 0

/-- Entrywise formula for `jacobsthalQMatrix`. -/
theorem jacobsthalQMatrix_apply {R : Type*} [CommRing R] (x : R) (i j : Fin 3) :
    jacobsthalQMatrix x i j = match i, j with
      | 0, 0 => x - 1
      | 0, 1 => x - 1
      | 0, 2 => x
      | 1, 0 => 1
      | 2, 1 => 1
      | _, _ => 0 := rfl

/-- The image of `jacobsthalQMatrix x` in `Bihyperbolic R` via `algebraMap R (Bihyperbolic R)`. -/
def jacobsthalQMatrixBihyperbolic {R : Type*} [CommRing R] (x : R) :
    Matrix (Fin 3) (Fin 3) (Bihyperbolic R) :=
  (jacobsthalQMatrix x).map (algebraMap R (Bihyperbolic R))

/-- Unfolding equation for `jacobsthalQMatrixBihyperbolic`. -/
theorem jacobsthalQMatrixBihyperbolic_def {R : Type*} [CommRing R] (x : R) :
    jacobsthalQMatrixBihyperbolic x =
      (jacobsthalQMatrix x).map (algebraMap R (Bihyperbolic R)) := rfl

/-- Entrywise formula for `jacobsthalQMatrixBihyperbolic`. -/
@[simp]
theorem jacobsthalQMatrixBihyperbolic_apply {R : Type*} [CommRing R] (x : R) (i j : Fin 3) :
    jacobsthalQMatrixBihyperbolic x i j =
      algebraMap R (Bihyperbolic R) (jacobsthalQMatrix x i j) := rfl

/-- Powers of `jacobsthalQMatrixBihyperbolic x` commute with entrywise `algebraMap`. -/
theorem jacobsthalQMatrixBihyperbolic_pow {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    jacobsthalQMatrixBihyperbolic x ^ n =
      (jacobsthalQMatrix x ^ n).map (algebraMap R (Bihyperbolic R)) :=
  ((RingHom.mapMatrix (algebraMap R (Bihyperbolic R))).map_pow (jacobsthalQMatrix x) n).symm

/-- One-step matrix-vector recurrence for generalized bihyperbolic third-order Jacobsthal
polynomials (`1 ≤ n`). -/
theorem mulVec_genBihyperbolicJacobsthal {R : Type*} [CommRing R] (x : R) (a b c : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    ![genBihyperbolicJacobsthal x a b c (n + 2),
        genBihyperbolicJacobsthal x a b c (n + 1),
        genBihyperbolicJacobsthal x a b c n] =
      jacobsthalQMatrixBihyperbolic x *ᵥ
        ![genBihyperbolicJacobsthal x a b c (n + 1),
          genBihyperbolicJacobsthal x a b c n,
          genBihyperbolicJacobsthal x a b c (n - 1)] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  funext i
  fin_cases i <;>
    simp [jacobsthalQMatrixBihyperbolic, jacobsthalQMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Algebra.smul_def, genBihyperbolicJacobsthal_add_three]

/-- Auxiliary bihyperbolic sequence `T^{(a,b,c)}_n(x) = BJ^{(a,b,c)}_n(x) -
(x - 1) • BJ^{(a,b,c)}_{n-1}(x)`. -/
noncomputable def tAux {R : Type*} [CommRing R] (x : R) (a b c n : ℕ) : Bihyperbolic R :=
  genBihyperbolicJacobsthal x a b c n - (x - 1) • genBihyperbolicJacobsthal x a b c (n - 1)

/-- Unfolding equation for `tAux`. -/
theorem tAux_def {R : Type*} [CommRing R] (x : R) (a b c n : ℕ) :
    tAux x a b c n =
      genBihyperbolicJacobsthal x a b c n -
        (x - 1) • genBihyperbolicJacobsthal x a b c (n - 1) := rfl

/-- Successor unfolding equation for `tAux`. -/
@[simp, grind =]
theorem tAux_succ {R : Type*} [CommRing R] (x : R) (a b c n : ℕ) :
    tAux x a b c (n + 1) =
      genBihyperbolicJacobsthal x a b c (n + 1) -
        (x - 1) • genBihyperbolicJacobsthal x a b c n := rfl

/-- The `3 × 3` generating matrix `M_n` with rows
`[BJ_{n+3}, T_{n+4}, x • BJ_{n+2}]`,
`[BJ_{n+2}, T_{n+3}, x • BJ_{n+1}]`,
`[BJ_{n+1}, T_{n+2}, x • BJ_n]`. -/
noncomputable def genBihyperbolicJacobsthalMatrix {R : Type*} [CommRing R]
    (x : R) (a b c n : ℕ) : Matrix (Fin 3) (Fin 3) (Bihyperbolic R) :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => genBihyperbolicJacobsthal x a b c (n + 3)
    | 0, 1 => tAux x a b c (n + 4)
    | 0, 2 => x • genBihyperbolicJacobsthal x a b c (n + 2)
    | 1, 0 => genBihyperbolicJacobsthal x a b c (n + 2)
    | 1, 1 => tAux x a b c (n + 3)
    | 1, 2 => x • genBihyperbolicJacobsthal x a b c (n + 1)
    | 2, 0 => genBihyperbolicJacobsthal x a b c (n + 1)
    | 2, 1 => tAux x a b c (n + 2)
    | 2, 2 => x • genBihyperbolicJacobsthal x a b c n

/-- Entrywise formula for `genBihyperbolicJacobsthalMatrix`. -/
theorem genBihyperbolicJacobsthalMatrix_apply {R : Type*} [CommRing R]
    (x : R) (a b c n : ℕ) (i j : Fin 3) :
    genBihyperbolicJacobsthalMatrix x a b c n i j = match i, j with
      | 0, 0 => genBihyperbolicJacobsthal x a b c (n + 3)
      | 0, 1 => tAux x a b c (n + 4)
      | 0, 2 => x • genBihyperbolicJacobsthal x a b c (n + 2)
      | 1, 0 => genBihyperbolicJacobsthal x a b c (n + 2)
      | 1, 1 => tAux x a b c (n + 3)
      | 1, 2 => x • genBihyperbolicJacobsthal x a b c (n + 1)
      | 2, 0 => genBihyperbolicJacobsthal x a b c (n + 1)
      | 2, 1 => tAux x a b c (n + 2)
      | 2, 2 => x • genBihyperbolicJacobsthal x a b c n := rfl

/-- One-step right multiplication of `genBihyperbolicJacobsthalMatrix x a b c n` by
`jacobsthalQMatrixBihyperbolic x`. -/
theorem genBihyperbolicJacobsthalMatrix_succ {R : Type*} [CommRing R]
    (x : R) (a b c n : ℕ) :
    genBihyperbolicJacobsthalMatrix x a b c (n + 1) =
      genBihyperbolicJacobsthalMatrix x a b c n * jacobsthalQMatrixBihyperbolic x := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three] <;>
    dsimp [genBihyperbolicJacobsthalMatrix, jacobsthalQMatrixBihyperbolic, jacobsthalQMatrix,
      tAux] <;>
    simp only [genBihyperbolicJacobsthal_add_three, Algebra.smul_def, map_sub, map_one,
      map_zero] <;>
    ring

/-- Matrix power representation:
`genBihyperbolicJacobsthalMatrix x a b c n =
  genBihyperbolicJacobsthalMatrix x a b c 0 * jacobsthalQMatrixBihyperbolic x ^ n`. -/
theorem genBihyperbolicJacobsthalMatrix_eq_mul_pow {R : Type*} [CommRing R]
    (x : R) (a b c n : ℕ) :
    genBihyperbolicJacobsthalMatrix x a b c n =
      genBihyperbolicJacobsthalMatrix x a b c 0 * jacobsthalQMatrixBihyperbolic x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genBihyperbolicJacobsthalMatrix_succ, ih, pow_succ, mul_assoc]

/-- Matrix power representation with entrywise `algebraMap`:
`genBihyperbolicJacobsthalMatrix x a b c n =
  genBihyperbolicJacobsthalMatrix x a b c 0 *
    (jacobsthalQMatrix x ^ n).map (algebraMap R (Bihyperbolic R))`. -/
theorem genBihyperbolicJacobsthalMatrix_eq_mul_map_pow {R : Type*} [CommRing R]
    (x : R) (a b c n : ℕ) :
    genBihyperbolicJacobsthalMatrix x a b c n =
      genBihyperbolicJacobsthalMatrix x a b c 0 *
        (jacobsthalQMatrix x ^ n).map (algebraMap R (Bihyperbolic R)) := by
  rw [← jacobsthalQMatrixBihyperbolic_pow, genBihyperbolicJacobsthalMatrix_eq_mul_pow]

/-! ### Benchmark sanity checks -/

example :
    ∑ s ∈ Finset.range 2, genBihyperbolicJacobsthal (2 : ℚ) 1 2 3 s =
      Bihyperbolic.mk₄ 1 2 3 7 := by
  rw [sum_genBihyperbolicJacobsthal_eq (by norm_num) (by norm_num) 1 2 3 1]
  ext <;> simp <;> norm_num

example :
    genBihyperbolicJacobsthalMatrix (2 : ℚ) 1 2 3 1 =
      genBihyperbolicJacobsthalMatrix (2 : ℚ) 1 2 3 0 *
        (jacobsthalQMatrix (2 : ℚ) ^ 1).map (algebraMap ℚ (Bihyperbolic ℚ)) :=
  genBihyperbolicJacobsthalMatrix_eq_mul_map_pow 2 1 2 3 1

end Papers.arxiv_2404_05738
