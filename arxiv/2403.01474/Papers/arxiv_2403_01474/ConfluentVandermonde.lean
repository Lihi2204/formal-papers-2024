module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Kwong Li, Jephian C. -H. Lin,
   "Confluent Vandermonde matrix and related topics", arXiv:2403.01474,
   https://arxiv.org/abs/2403.01474. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Confluent Vandermonde Matrices, Polynomial Evaluations, and Hasse Derivatives

This module formalizes the foundational polynomial-evaluation framework, Hasse derivative
identities, Taylor expansion and root-multiplicity shift formulas, and confluent Vandermonde
block and square matrices from Chi-Kwong Li and Jephian C.-H. Lin,
*"Confluent Vandermonde matrix and related topics"* (`arXiv:2403.01474`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2403_01474.polyCoeffVec`, `Papers.arxiv_2403_01474.polyOfCoeffVec`,
  `Papers.arxiv_2403_01474.degreeLTEquiv_apply_eq_polyCoeffVec`: the coefficient vector
  $[p(x)] \in R^d$ of a polynomial $p(x) = c_0 + c_1 x + \cdots + c_{d-1} x^{d-1}$ and the
  bridge to Mathlib's $R$-linear equivalence `Polynomial.degreeLTEquiv R d`.
* `Papers.arxiv_2403_01474.vandermonde_mulVec_polyCoeffVec`,
  `Papers.arxiv_2403_01474.existsUnique_degreeLT_eval_eq`,
  `Papers.arxiv_2403_01474.existsUnique_degreeLT_real_eval_eq`: classical Vandermonde matrix
  evaluation $V_\Lambda [p(x)] = (p(\lambda_i))_{i=1}^d$ and unique Lagrange interpolation on
  distinct nodes over arbitrary fields and over $\mathbb{R}$.
* `Papers.arxiv_2403_01474.hasseDeriv_eq_sum_Ico`,
  `Papers.arxiv_2403_01474.hasseDeriv_eq_inv_factorial_smul_iterate_derivative`,
  `Papers.arxiv_2403_01474.hasseDeriv_eq_coeff_bivariate_shift`: summation formula for Hasse
  derivatives $\mathcal{D}^{(r)} p$, comparison with $\frac{1}{r!} \frac{d^r}{dx^r}$ in
  characteristic zero and over $\mathbb{R}$, and the bivariate shift characterization
  $\mathcal{D}^{(r)} p(x) = [y^r] p(x + y)$.
* `Papers.arxiv_2403_01474.hasseDeriv_sum_X_sub_C_pow`,
  `Papers.arxiv_2403_01474.eval_hasseDeriv_sum_X_sub_C_pow`,
  `Papers.arxiv_2403_01474.sum_hasseDeriv_X_sub_C_pow_eq`: Taylor expansion in powers of
  $x - \lambda$ and recovery of Taylor coefficients via $\mathcal{D}^{(r)} p(\lambda)$.
* `Papers.arxiv_2403_01474.eval_hasseDeriv_X_sub_C_pow_mul`: the Hasse derivative shift
  identity $\mathcal{D}^{(r)}((x - \lambda)^m p(x))\big|_{x = \lambda}$.
* `Papers.arxiv_2403_01474.confluentVandermondeBlock`,
  `Papers.arxiv_2403_01474.confluentIndexEquiv`,
  `Papers.arxiv_2403_01474.confluentVandermonde`,
  `Papers.arxiv_2403_01474.confluentEval`,
  `Papers.arxiv_2403_01474.confluentVandermonde_mulVec_polyCoeffVec`: confluent Vandermonde
  blocks $V_{\lambda^{(m)}}^{(d)}$, flattened block-row index equivalence, square confluent
  Vandermonde matrices $V_\Lambda$, evaluation vectors $\mathrm{eval}_\Lambda(p)$, and the
  fundamental identity $V_\Lambda [p(x)] = \mathrm{eval}_\Lambda(p(x))$.
* `Papers.arxiv_2403_01474.confluentVandermonde_example_basic`: explicit $5 \times 5$ matrix
  computation for $\Lambda = \{\lambda_1^{(1)}, \lambda_2^{(2)}, \lambda_3^{(2)}\}$.
* `Papers.arxiv_2403_01474.nodalPoly`, `Papers.arxiv_2403_01474.confluentEval_nodalPoly`:
  the monic nodal polynomial $\prod_{i=1}^q (x - \lambda_i)^{m_i}$ and vanishing of its
  confluent evaluation vector.

## Source correspondence

* Section 1 (`arXiv:2403.01474`): `Matrix.vandermonde`,
  `Matrix.det_vandermonde`, `confluentVandermonde_ones_eq_vandermonde`, `nodalPoly`.
* Section 2 (`arXiv:2403.01474`):
  `polyCoeffVec`, `polyOfCoeffVec`, `Polynomial.degreeLTEquiv`,
  `vandermonde_mulVec_polyCoeffVec`,
  `existsUnique_degreeLT_eval_eq`, `existsUnique_degreeLT_real_eval_eq`,
  `confluentVandermondeBlock`, `confluentVandermondeBlock_mulVec_polyCoeffVec`,
  `confluentIndexEquiv`, `confluentVandermonde`, `confluentEval`, `confluentEvalLin`,
  `confluentVandermonde_mulVec_polyCoeffVec`, `confluentVandermonde_example_basic`.
* Section 3 (`arXiv:2403.01474`):
  `hasseDeriv_eq_sum_Ico`, `hasseDeriv_eq_inv_factorial_smul_iterate_derivative`,
  `hasseDeriv_real_eq_inv_factorial_smul_iterate_derivative`,
  `hasseDeriv_eq_coeff_bivariate_shift`, `hasseDeriv_X_sub_C_pow`,
  `hasseDeriv_sum_X_sub_C_pow`, `eval_hasseDeriv_sum_X_sub_C_pow`,
  `sum_hasseDeriv_X_sub_C_pow_eq`, `eval_hasseDeriv_X_sub_C_pow_mul`,
  `eval_hasseDeriv_X_sub_C_pow_mul_of_le`, `eval_hasseDeriv_X_sub_C_pow_mul_of_lt`.

## Formalization Notes

* In `arXiv:2403.01474`, the displayed $m \times d$ matrix in `\label{eqn:solve-der}` and
  `\label{def:vlamd}` prints the last column (column index $j = d - 1$, corresponding to
  $c_{d-1} x^{d-1}$) as $\lambda^{d-1}, \binom{d}{1}\lambda^{d-2}, \binom{d}{2}\lambda^{d-3},
  \ldots, \binom{d}{m-1}\lambda^{d-m}$, writing $\binom{d}{r}$ in place of $\binom{d-1}{r}$ for
  rows $1 \le r \le m - 1$ while keeping the correct exponent $(d - 1) - r$. Both the formula
  $\mathcal{D}^{(r)} p(x) = \sum_{i=r}^{d-1} c_i \binom{i}{r} x^{i-r}$ immediately preceding
  `\label{eqn:solve-der}` and the worked $d = 5$ matrix in `\label{basic-example}` (whose last
  column has $4 \lambda_2^3 = \binom{4}{1} \lambda_2^3$ rather than $\binom{5}{1} \lambda_2^3$)
  confirm that the $(r, j)$ entry for $0 \le r < m$ and $0 \le j < d$ is
  $\binom{j}{r} \lambda^{j - r}$. `errata_def_vlamd_last_col_counterexample` exhibits the
  discrepancy on $d = 3$, $m = 2$, $\lambda = 1$, and $p(x) = x^2$ over $\mathbb{R}$.
-/

@[expose] public section

namespace Papers.arxiv_2403_01474

open Polynomial Matrix

/-! ### Coefficient vectors and `Polynomial.degreeLT` equivalence -/

/-- The vector of the first `d` coefficients `(p.coeff 0, ..., p.coeff (d - 1))` of a polynomial
`p : R[X]`. -/
def polyCoeffVec {R : Type*} [Semiring R] (d : ℕ) (p : R[X]) : Fin d → R :=
  fun j ↦ p.coeff j.val

/-- Definitional unfolding of `polyCoeffVec`. -/
theorem polyCoeffVec_def {R : Type*} [Semiring R] (d : ℕ) (p : R[X]) :
    polyCoeffVec d p = fun j ↦ p.coeff j.val :=
  rfl

/-- Coordinate access for `polyCoeffVec`. -/
@[simp, grind =]
theorem polyCoeffVec_apply {R : Type*} [Semiring R] (d : ℕ) (p : R[X]) (j : Fin d) :
    polyCoeffVec d p j = p.coeff j.val :=
  rfl

/-- The coefficient vector of the zero polynomial is zero. -/
@[simp]
theorem polyCoeffVec_zero {R : Type*} [Semiring R] (d : ℕ) :
    polyCoeffVec d (0 : R[X]) = 0 := by
  ext j
  simp

/-- `polyCoeffVec` preserves addition. -/
@[simp]
theorem polyCoeffVec_add {R : Type*} [Semiring R] (d : ℕ) (p q : R[X]) :
    polyCoeffVec d (p + q) = polyCoeffVec d p + polyCoeffVec d q := by
  ext j
  simp

/-- `polyCoeffVec` preserves scalar multiplication. -/
@[simp]
theorem polyCoeffVec_smul {R : Type*} [Semiring R] (d : ℕ) (c : R) (p : R[X]) :
    polyCoeffVec d (c • p) = c • polyCoeffVec d p := by
  ext j
  simp

/-- `polyCoeffVec` preserves negation. -/
@[simp]
theorem polyCoeffVec_neg {R : Type*} [Ring R] (d : ℕ) (p : R[X]) :
    polyCoeffVec d (-p) = -polyCoeffVec d p := by
  ext j
  simp

/-- `polyCoeffVec` preserves subtraction. -/
@[simp]
theorem polyCoeffVec_sub {R : Type*} [Ring R] (d : ℕ) (p q : R[X]) :
    polyCoeffVec d (p - q) = polyCoeffVec d p - polyCoeffVec d q := by
  ext j
  simp

/-- For `k : Fin d`, the coefficient vector of `X ^ k.val` is the `k`-th standard basis vector. -/
theorem polyCoeffVec_X_pow {R : Type*} [Semiring R] {d : ℕ} (k : Fin d) :
    polyCoeffVec d ((Polynomial.X : R[X]) ^ k.val) = Pi.single k 1 := by
  ext j
  simp [polyCoeffVec_apply, coeff_X_pow, Pi.single_apply, Fin.ext_iff]

/-- Reconstructs the polynomial $\sum_{j=0}^{d-1} c_j X^j$ from a coefficient vector
`c : Fin d → R`. -/
noncomputable def polyOfCoeffVec {R : Type*} [Semiring R] {d : ℕ} (c : Fin d → R) : R[X] :=
  ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ j.val

/-- Definitional unfolding of `polyOfCoeffVec`. -/
theorem polyOfCoeffVec_def {R : Type*} [Semiring R] {d : ℕ} (c : Fin d → R) :
    polyOfCoeffVec c = ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ j.val :=
  rfl

/-- The `k`-th coefficient of `polyOfCoeffVec c` is `c ⟨k, h⟩` when `k < d` and `0` otherwise. -/
@[simp]
theorem coeff_polyOfCoeffVec {R : Type*} [Semiring R] {d : ℕ} (c : Fin d → R) (k : ℕ) :
    (polyOfCoeffVec c).coeff k = if h : k < d then c ⟨k, h⟩ else 0 := by
  rw [polyOfCoeffVec_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin d)]
    · simp
    · intro j _ hj
      exact ite_eq_right_iff.mpr fun hkj ↦ (hj (Fin.ext hkj.symm)).elim
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hkj ↦ ?_
    exact (hk (hkj ▸ j.isLt)).elim

/-- Every polynomial reconstructed by `polyOfCoeffVec` has degree strictly less than `d`
(including `d = 0`, where `(0 : R[X]).degree = ⊥ < 0`). -/
theorem degree_polyOfCoeffVec_lt {R : Type*} [Semiring R] {d : ℕ} (c : Fin d → R) :
    (polyOfCoeffVec c).degree < d := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_polyOfCoeffVec]
  split_ifs with h
  · omega
  · rfl

/-- Reconstructing a polynomial of degree strictly less than `d` from its `d`-coefficient vector
recovers the original polynomial. -/
theorem polyOfCoeffVec_polyCoeffVec {R : Type*} [Semiring R] {d : ℕ} {p : R[X]}
    (hp : p.degree < d) :
    polyOfCoeffVec (polyCoeffVec d p) = p := by
  ext k
  rw [coeff_polyOfCoeffVec]
  split_ifs with hk
  · rfl
  · symm
    exact (Polynomial.degree_lt_iff_coeff_zero p d).mp hp k (Nat.le_of_not_lt hk)

/-- Extracting the first `d` coefficients of `polyOfCoeffVec c` recovers `c`. -/
@[simp]
theorem polyCoeffVec_polyOfCoeffVec {R : Type*} [Semiring R] {d : ℕ} (c : Fin d → R) :
    polyCoeffVec d (polyOfCoeffVec c) = c := by
  ext j
  simp [coeff_polyOfCoeffVec]

/-- Applying Mathlib's `Polynomial.degreeLTEquiv` computes `polyCoeffVec` of the underlying
polynomial. -/
theorem degreeLTEquiv_apply_eq_polyCoeffVec {R : Type*} [Semiring R] {d : ℕ}
    (f : Polynomial.degreeLT R d) :
    Polynomial.degreeLTEquiv R d f = polyCoeffVec d f.1 :=
  rfl

/-- Applying the inverse of Mathlib's `Polynomial.degreeLTEquiv` reconstructs `polyOfCoeffVec`. -/
theorem degreeLTEquiv_symm_apply_coe {R : Type*} [Semiring R] {d : ℕ} (c : Fin d → R) :
    ((Polynomial.degreeLTEquiv R d).symm c : R[X]) = polyOfCoeffVec c := by
  rw [polyOfCoeffVec_def]
  change (∑ j : Fin d, Polynomial.monomial j.val (c j)) = _
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (Polynomial.C_mul_X_pow_eq_monomial).symm

/-! ### Classical Vandermonde evaluation and Lagrange interpolation uniqueness -/

/-- Multiplying the classical Vandermonde matrix `Matrix.vandermonde lam` by the coefficient
vector of a polynomial `p` of degree strictly less than `d` yields the vector of evaluations
`i ↦ p.eval (lam i)`. -/
theorem vandermonde_mulVec_polyCoeffVec {R : Type*} [CommRing R] {d : ℕ}
    (lam : Fin d → R) (p : R[X]) (hp : p.degree < d) :
    Matrix.vandermonde lam *ᵥ polyCoeffVec d p = fun i ↦ p.eval (lam i) := by
  ext i
  conv_rhs => rw [← polyOfCoeffVec_polyCoeffVec hp]
  simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, polyCoeffVec_apply,
    polyOfCoeffVec_def, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Over a field `F`, if `lam : Fin d → F` is injective, then for any target values
`y : Fin d → F` there exists a unique polynomial in `Polynomial.degreeLT F d` taking value `y i`
at `lam i` for every `i : Fin d`. -/
theorem existsUnique_degreeLT_eval_eq {F : Type*} [Field F] {d : ℕ} {lam : Fin d → F}
    (hlam : Function.Injective lam) (y : Fin d → F) :
    ∃! p : Polynomial.degreeLT F d, ∀ i : Fin d, p.1.eval (lam i) = y i := by
  let V := Matrix.vandermonde lam
  have hdet : IsUnit V.det := (Matrix.det_vandermonde_ne_zero_iff.mpr hlam).isUnit
  have heval : ∀ p : Polynomial.degreeLT F d,
      (∀ i : Fin d, p.1.eval (lam i) = y i) ↔ V *ᵥ Polynomial.degreeLTEquiv F d p = y := by
    intro p
    rw [← funext_iff, ← vandermonde_mulVec_polyCoeffVec lam p.1 (Polynomial.mem_degreeLT.mp p.2),
      degreeLTEquiv_apply_eq_polyCoeffVec]
  refine ⟨(Polynomial.degreeLTEquiv F d).symm (V⁻¹ *ᵥ y), ?_, ?_⟩
  · dsimp only
    rw [heval, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hdet,
      Matrix.one_mulVec]
  · intro p hp
    rw [heval] at hp
    apply (Polynomial.degreeLTEquiv F d).injective
    rw [LinearEquiv.apply_symm_apply, ← hp, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hdet,
      Matrix.one_mulVec]

/-- Real specialization of unique polynomial interpolation: for `d` distinct real points
`lam : Fin d → ℝ` and target values `y : Fin d → ℝ`, there is a unique real polynomial of degree
strictly less than `d` evaluating to `y i` at `lam i` for all `i`. -/
theorem existsUnique_degreeLT_real_eval_eq {d : ℕ} {lam : Fin d → ℝ}
    (hlam : Function.Injective lam) (y : Fin d → ℝ) :
    ∃! p : Polynomial.degreeLT ℝ d, ∀ i : Fin d, p.1.eval (lam i) = y i :=
  existsUnique_degreeLT_eval_eq hlam y

/-! ### Hasse derivatives, Taylor expansion, and root-shift identities -/

/-- For a polynomial `p` of degree strictly less than `d`, its `r`-th Hasse derivative is
$\sum_{i=r}^{d-1} c_i \binom{i}{r} X^{i-r}$. -/
theorem hasseDeriv_eq_sum_Ico {R : Type*} [CommSemiring R] {d : ℕ}
    (p : R[X]) (hp : p.degree < d) (r : ℕ) :
    Polynomial.hasseDeriv r p =
      ∑ i ∈ Finset.Ico r d,
        Polynomial.C (p.coeff i * (i.choose r : R)) * Polynomial.X ^ (i - r) := by
  ext k
  rw [Polynomial.hasseDeriv_coeff, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkd : k + r < d
  · rw [Finset.sum_eq_single (k + r)]
    · simp [mul_comm]
    · intro i hi hne
      rw [Finset.mem_Ico] at hi
      exact ite_eq_right_iff.mpr fun hki ↦ (hne (by omega)).elim
    · intro hmem
      exact (hmem (Finset.mem_Ico.mpr ⟨Nat.le_add_left r k, hkd⟩)).elim
  · have hcoeff : p.coeff (k + r) = 0 :=
      (Polynomial.degree_lt_iff_coeff_zero p d).mp hp (k + r) (Nat.le_of_not_lt hkd)
    rw [hcoeff, mul_zero]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun hki ↦ ?_
    rw [Finset.mem_Ico] at hi
    omega

/-- Over a field of characteristic zero, the `r`-th Hasse derivative equals $(r!)^{-1}$ times the
`r`-fold iterated ordinary derivative. -/
theorem hasseDeriv_eq_inv_factorial_smul_iterate_derivative {K : Type*} [Field K] [CharZero K]
    (r : ℕ) (p : K[X]) :
    Polynomial.hasseDeriv r p = (r.factorial : K)⁻¹ • (Polynomial.derivative^[r] p) := by
  have hfact : (r.factorial : K) • Polynomial.hasseDeriv r p = Polynomial.derivative^[r] p := by
    rw [Nat.cast_smul_eq_nsmul]
    exact congr_fun (Polynomial.factorial_smul_hasseDeriv r) p
  have hne : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [← hfact, inv_smul_smul₀ hne]

/-- Over `ℝ`, the `r`-th Hasse derivative equals $(r!)^{-1}$ times the `r`-fold iterated ordinary
derivative. -/
theorem hasseDeriv_real_eq_inv_factorial_smul_iterate_derivative (r : ℕ) (p : ℝ[X]) :
    Polynomial.hasseDeriv r p = (r.factorial : ℝ)⁻¹ • (Polynomial.derivative^[r] p) :=
  hasseDeriv_eq_inv_factorial_smul_iterate_derivative r p

/-- Bivariate shift characterization of the Hasse derivative: treating $p(x + y) \in R[x][y]$ as
a polynomial in the outer indeterminate $y$, the coefficient of $y^r$ is the $r$-th Hasse
derivative $\mathcal{D}^{(r)} p(x)$. -/
theorem hasseDeriv_eq_coeff_bivariate_shift {R : Type*} [CommSemiring R] (p : R[X]) (r : ℕ) :
    ((p.map Polynomial.C).comp (Polynomial.C Polynomial.X + Polynomial.X)).coeff r =
      Polynomial.hasseDeriv r p := by
  rw [add_comm (Polynomial.C Polynomial.X) Polynomial.X, ← Polynomial.taylor_apply,
    Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, Polynomial.eval_map, Polynomial.eval₂_C_X]

/-- The `r`-th Hasse derivative of $(X - \lambda)^i$ is $\binom{i}{r} (X - \lambda)^{i - r}$. -/
theorem hasseDeriv_X_sub_C_pow {R : Type*} [CommRing R] (lam : R) (i r : ℕ) :
    Polynomial.hasseDeriv r ((Polynomial.X - Polynomial.C lam) ^ i) =
      Polynomial.C (i.choose r : R) * (Polynomial.X - Polynomial.C lam) ^ (i - r) := by
  rw [← hasseDeriv_eq_coeff_bivariate_shift]
  have hshift :
      ((((Polynomial.X - Polynomial.C lam) ^ i).map Polynomial.C).comp
        (Polynomial.C Polynomial.X + Polynomial.X)) =
        Polynomial.taylor (Polynomial.X - Polynomial.C lam) ((Polynomial.X : R[X][X]) ^ i) := by
    rw [Polynomial.taylor_X_pow, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp, Polynomial.C_sub]
    ring
  rw [hshift, Polynomial.taylor_coeff, ← Polynomial.monomial_one_right_eq_X_pow,
    Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial, mul_one, Polynomial.C_eq_natCast]

/-- Applying the `r`-th Hasse derivative to a polynomial expanded in powers of $X - \lambda$,
$\sum_{i=0}^{d-1} a_i (X - \lambda)^i$, gives
$\sum_{i=r}^{d-1} a_i \binom{i}{r} (X - \lambda)^{i-r}$. -/
theorem hasseDeriv_sum_X_sub_C_pow {R : Type*} [CommRing R]
    (lam : R) (d : ℕ) (a : ℕ → R) (r : ℕ) :
    Polynomial.hasseDeriv r
        (∑ i ∈ Finset.range d, Polynomial.C (a i) * (Polynomial.X - Polynomial.C lam) ^ i) =
      ∑ i ∈ Finset.Ico r d,
        Polynomial.C (a i * (i.choose r : R)) * (Polynomial.X - Polynomial.C lam) ^ (i - r) := by
  rw [map_sum]
  have hterm : ∀ i : ℕ,
      Polynomial.hasseDeriv r (Polynomial.C (a i) * (Polynomial.X - Polynomial.C lam) ^ i) =
        Polynomial.C (a i * (i.choose r : R)) * (Polynomial.X - Polynomial.C lam) ^ (i - r) := by
    intro i
    rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, hasseDeriv_X_sub_C_pow,
      Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul]
  simp_rw [hterm]
  symm
  refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) ?_
  intro i hi hni
  have hir : i < r := by
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico, not_and_or] at hni
    omega
  simp [Nat.choose_eq_zero_of_lt hir]

/-- Evaluating the `r`-th Hasse derivative ($r < d$) of $\sum_{i=0}^{d-1} a_i (X - \lambda)^i$
at $\lambda$ recovers the coefficient $a_r$. -/
theorem eval_hasseDeriv_sum_X_sub_C_pow {R : Type*} [CommRing R]
    (lam : R) {d r : ℕ} (a : ℕ → R) (hr : r < d) :
    (Polynomial.hasseDeriv r
      (∑ i ∈ Finset.range d,
        Polynomial.C (a i) * (Polynomial.X - Polynomial.C lam) ^ i)).eval lam = a r := by
  rw [hasseDeriv_sum_X_sub_C_pow, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single r]
  · simp
  · intro i hi hne
    rw [Finset.mem_Ico] at hi
    have hpos : i - r ≠ 0 := by omega
    simp [sub_self, zero_pow hpos]
  · intro hmem
    exact (hmem (Finset.mem_Ico.mpr ⟨le_rfl, hr⟩)).elim

/-- Taylor's expansion of a polynomial `p` of degree strictly less than `d` around `lam`:
$p(X) = \sum_{i=0}^{d-1} (\mathcal{D}^{(i)} p(\lambda)) (X - \lambda)^i$. -/
theorem sum_hasseDeriv_X_sub_C_pow_eq {R : Type*} [CommRing R] {d : ℕ}
    (lam : R) {p : R[X]} (hp : p.degree < d) :
    ∑ i ∈ Finset.range d,
      Polynomial.C ((Polynomial.hasseDeriv i p).eval lam) *
        (Polynomial.X - Polynomial.C lam) ^ i = p := by
  conv_rhs => rw [← Polynomial.sum_taylor_eq p lam]
  have hdeg : (Polynomial.taylor lam p).degree < d := by
    rwa [Polynomial.degree_taylor]
  have hsupp : (Polynomial.taylor lam p).support ⊆ Finset.range d := by
    intro i hi
    rw [Finset.mem_range]
    by_contra! hdi
    exact Polynomial.mem_support_iff.mp hi
      ((Polynomial.degree_lt_iff_coeff_zero _ d).mp hdeg i hdi)
  rw [Polynomial.sum_eq_of_subset _ (fun _ ↦ by simp) hsupp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.taylor_coeff]

/-- Root-shift identity for Hasse derivatives: evaluating the `r`-th Hasse derivative of
$(X - \lambda)^m p(X)$ at $\lambda$ yields $(\mathcal{D}^{(r - m)} p)(\lambda)$ if $m \le r$,
and $0$ otherwise. -/
theorem eval_hasseDeriv_X_sub_C_pow_mul {R : Type*} [CommRing R]
    (p : R[X]) (lam : R) (r m : ℕ) :
    (Polynomial.hasseDeriv r ((Polynomial.X - Polynomial.C lam) ^ m * p)).eval lam =
      if m ≤ r then (Polynomial.hasseDeriv (r - m) p).eval lam else 0 := by
  rw [← Polynomial.taylor_coeff, Polynomial.taylor_mul, Polynomial.taylor_pow]
  have ht : Polynomial.taylor lam (Polynomial.X - Polynomial.C lam) = Polynomial.X := by
    simp [Polynomial.taylor_apply]
  rw [ht, Polynomial.coeff_X_pow_mul']
  simp only [Polynomial.taylor_coeff]

/-- When $m \le r$, the `r`-th Hasse derivative of $(X - \lambda)^m p(X)$ at $\lambda$ equals
$(\mathcal{D}^{(r - m)} p)(\lambda)$. -/
theorem eval_hasseDeriv_X_sub_C_pow_mul_of_le {R : Type*} [CommRing R]
    (p : R[X]) (lam : R) {r m : ℕ} (hm : m ≤ r) :
    (Polynomial.hasseDeriv r ((Polynomial.X - Polynomial.C lam) ^ m * p)).eval lam =
      (Polynomial.hasseDeriv (r - m) p).eval lam := by
  rw [eval_hasseDeriv_X_sub_C_pow_mul]
  split_ifs
  rfl

/-- When $r < m$, the `r`-th Hasse derivative of $(X - \lambda)^m p(X)$ vanishes at $\lambda$. -/
theorem eval_hasseDeriv_X_sub_C_pow_mul_of_lt {R : Type*} [CommRing R]
    (p : R[X]) (lam : R) {r m : ℕ} (hm : r < m) :
    (Polynomial.hasseDeriv r ((Polynomial.X - Polynomial.C lam) ^ m * p)).eval lam = 0 := by
  rw [eval_hasseDeriv_X_sub_C_pow_mul]
  split_ifs with h
  · omega
  · rfl

/-! ### Confluent Vandermonde blocks and matrices -/

/-- The $m \times d$ confluent Vandermonde block $V_{\lambda^{(m)}}^{(d)}$ at node `lam`, with
$(r, j)$-entry $\binom{j}{r} \lambda^{j - r}$ for $0 \le r < m$ and $0 \le j < d$. -/
def confluentVandermondeBlock {R : Type*} [CommSemiring R] (lam : R) (m d : ℕ) :
    Matrix (Fin m) (Fin d) R :=
  Matrix.of fun r j ↦ (j.val.choose r.val : R) * lam ^ (j.val - r.val)

/-- Definitional unfolding of `confluentVandermondeBlock`. -/
theorem confluentVandermondeBlock_def {R : Type*} [CommSemiring R] (lam : R) (m d : ℕ) :
    confluentVandermondeBlock lam m d =
      Matrix.of fun r j ↦ (j.val.choose r.val : R) * lam ^ (j.val - r.val) :=
  rfl

/-- Entry access for `confluentVandermondeBlock`. -/
@[simp, grind =]
theorem confluentVandermondeBlock_apply {R : Type*} [CommSemiring R]
    (lam : R) (m d : ℕ) (r : Fin m) (j : Fin d) :
    confluentVandermondeBlock lam m d r j = (j.val.choose r.val : R) * lam ^ (j.val - r.val) :=
  rfl

/-- Entries strictly below the main diagonal ($j < r$) in `confluentVandermondeBlock` vanish. -/
theorem confluentVandermondeBlock_apply_of_lt {R : Type*} [CommSemiring R]
    (lam : R) {m d : ℕ} {r : Fin m} {j : Fin d} (h : j.val < r.val) :
    confluentVandermondeBlock lam m d r j = 0 := by
  simp [Nat.choose_eq_zero_of_lt h]

/-- Entries on the main diagonal ($j = r$) of `confluentVandermondeBlock` equal `1`. -/
theorem confluentVandermondeBlock_apply_diag {R : Type*} [CommSemiring R]
    (lam : R) {m d : ℕ} {r : Fin m} {j : Fin d} (h : j.val = r.val) :
    confluentVandermondeBlock lam m d r j = 1 := by
  simp [h]

/-- Multiplying the $m \times d$ confluent Vandermonde block $V_{\lambda^{(m)}}^{(d)}$ by the
coefficient vector of a polynomial `p` of degree strictly less than `d` yields the vector of
Hasse derivative evaluations `r ↦ (hasseDeriv r p).eval lam`. -/
theorem confluentVandermondeBlock_mulVec_polyCoeffVec {R : Type*} [CommSemiring R]
    (lam : R) (m d : ℕ) {p : R[X]} (hp : p.degree < d) :
    confluentVandermondeBlock lam m d *ᵥ polyCoeffVec d p =
      fun r : Fin m ↦ (Polynomial.hasseDeriv r.val p).eval lam := by
  ext r
  simp only [Matrix.mulVec, dotProduct, confluentVandermondeBlock_apply, polyCoeffVec_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (j.choose r.val : R) * lam ^ (j - r.val) * p.coeff j) d,
    hasseDeriv_eq_sum_Ico p hp r.val, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · intro j hj hnj
    have hjr : j < r.val := by
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ico, not_and_or] at hnj
      omega
    simp [Nat.choose_eq_zero_of_lt hjr]

/-- Concrete witness over `ℝ` (`d = 3`, `m = 2`, `lam = 1`, `p = X ^ 2`) confirming that the
last-column (`j = d - 1 = 2`) entry of row `r = 1` in $V_{\lambda^{(m)}}^{(d)}$ must be
$\binom{d - 1}{r} \lambda^{(d - 1) - r} = \binom{2}{1} \cdot 1^1 = 2$ to match
$(\mathcal{D}^{(1)} p)(1) = 2$, whereas the printed last-column expression
$\binom{d}{1} \lambda^{d - 2}$ evaluates to $3 \neq 2$. -/
theorem errata_def_vlamd_last_col_counterexample :
    (2 : ℕ) ≤ 3 ∧
      ((Polynomial.X : ℝ[X]) ^ 2).degree < (3 : ℕ) ∧
      (Polynomial.hasseDeriv 1 ((Polynomial.X : ℝ[X]) ^ 2)).eval (1 : ℝ) = 2 ∧
      confluentVandermondeBlock (1 : ℝ) 2 3 ⟨1, by decide⟩ ⟨2, by decide⟩ = 2 ∧
      (((3 : ℕ).choose 1 : ℝ) * (1 : ℝ) ^ (3 - 2)) = 3 ∧
      (((3 : ℕ).choose 1 : ℝ) * (1 : ℝ) ^ (3 - 2)) ≠
        (Polynomial.hasseDeriv 1 ((Polynomial.X : ℝ[X]) ^ 2)).eval (1 : ℝ) := by
  have hdeg : ((Polynomial.X : ℝ[X]) ^ 2).degree < (3 : ℕ) := by
    rw [Polynomial.degree_X_pow]
    norm_cast
  have hhasse : (Polynomial.hasseDeriv 1 ((Polynomial.X : ℝ[X]) ^ 2)).eval (1 : ℝ) = 2 := by
    rw [Polynomial.hasseDeriv_one, Polynomial.derivative_X_pow]
    norm_num
  refine ⟨by decide, hdeg, hhasse, ?_, ?_, ?_⟩
  · simp [confluentVandermondeBlock]
  · norm_num
  · rw [hhasse]
    norm_num

/-! ### Flattened block-row index equivalence -/

/-- Equivalence flattening pairs `⟨i, r⟩ : (i : Fin q) × Fin (m i)` (node index `i` and local
derivative order `r < m i`) into global row/column indices `Fin d` when `∑ i, m i = d`. -/
def confluentIndexEquiv {q d : ℕ} (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    ((i : Fin q) × Fin (m i)) ≃ Fin d :=
  finSigmaFinEquiv.trans (finCongr hd)

/-- Definitional unfolding of `confluentIndexEquiv`. -/
theorem confluentIndexEquiv_def {q d : ℕ} (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    confluentIndexEquiv m hd = finSigmaFinEquiv.trans (finCongr hd) :=
  rfl

/-- The numerical index of `confluentIndexEquiv m hd ⟨i, r⟩` is the partial multiplicity sum
`∑ l ∈ Finset.Iio i, m l` plus the local derivative order `r.val`. -/
@[simp]
theorem val_confluentIndexEquiv {q d : ℕ} (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (i : Fin q) (r : Fin (m i)) :
    (confluentIndexEquiv m hd ⟨i, r⟩).val = ∑ l ∈ Finset.Iio i, m l + r.val := by
  rw [confluentIndexEquiv_def, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finSigmaFinEquiv_apply]
  dsimp only
  congr 1
  refine Finset.sum_bij (fun (l : Fin i) _ ↦ Fin.castLE i.isLt.le l) ?_ ?_ ?_ ?_
  · intro l _
    exact Finset.mem_Iio.mpr l.isLt
  · intro l₁ _ l₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro b hb
    exact ⟨⟨b.val, Fin.lt_def.mp (Finset.mem_Iio.mp hb)⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _
    rfl

private theorem sum_Iio_add_lt_sum_Iio {q : ℕ} (m : Fin q → ℕ) {i₁ i₂ : Fin q}
    (h : i₁ < i₂) (r₁ : Fin (m i₁)) :
    ∑ l ∈ Finset.Iio i₁, m l + r₁.val < ∑ l ∈ Finset.Iio i₂, m l := by
  have hi₁ : i₁ ∈ Finset.Iio i₂ := Finset.mem_Iio.mpr h
  have hsub : Finset.Iio i₁ ⊆ (Finset.Iio i₂).erase i₁ := by
    intro l hl
    rw [Finset.mem_Iio] at hl
    exact Finset.mem_erase.mpr ⟨hl.ne, Finset.mem_Iio.mpr (hl.trans h)⟩
  have hle : ∑ l ∈ Finset.Iio i₁, m l ≤ ∑ l ∈ (Finset.Iio i₂).erase i₁, m l :=
    Finset.sum_le_sum_of_subset hsub
  have herase : ∑ l ∈ (Finset.Iio i₂).erase i₁, m l + m i₁ = ∑ l ∈ Finset.Iio i₂, m l :=
    Finset.sum_erase_add _ _ hi₁
  have hr₁ : r₁.val < m i₁ := r₁.isLt
  omega

/-- `confluentIndexEquiv` is strictly monotone with respect to the lexicographic order on
`(i : Fin q) × Fin (m i)`. -/
theorem confluentIndexEquiv_lt_iff {q d : ℕ} (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    {i₁ i₂ : Fin q} {r₁ : Fin (m i₁)} {r₂ : Fin (m i₂)} :
    confluentIndexEquiv m hd ⟨i₁, r₁⟩ < confluentIndexEquiv m hd ⟨i₂, r₂⟩ ↔
      i₁ < i₂ ∨ (i₁ = i₂ ∧ r₁.val < r₂.val) := by
  rw [Fin.lt_def, val_confluentIndexEquiv, val_confluentIndexEquiv]
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have hsum := sum_Iio_add_lt_sum_Iio m hlt r₁
    exact ⟨fun _ ↦ Or.inl hlt, fun _ ↦ by omega⟩
  · simp
  · have hsum := sum_Iio_add_lt_sum_Iio m hgt r₂
    have hnotlt : ¬ i₁ < i₂ := asymm hgt
    have hne : i₁ ≠ i₂ := hgt.ne'
    exact ⟨fun h ↦ by omega,
      fun h ↦ Or.elim h (fun h' ↦ (hnotlt h').elim) (fun ⟨heq, _⟩ ↦ (hne heq).elim)⟩

/-- Non-strict lexicographic order characterization for `confluentIndexEquiv`. -/
theorem confluentIndexEquiv_le_iff {q d : ℕ} (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    {i₁ i₂ : Fin q} {r₁ : Fin (m i₁)} {r₂ : Fin (m i₂)} :
    confluentIndexEquiv m hd ⟨i₁, r₁⟩ ≤ confluentIndexEquiv m hd ⟨i₂, r₂⟩ ↔
      i₁ < i₂ ∨ (i₁ = i₂ ∧ r₁.val ≤ r₂.val) := by
  rw [← not_lt, confluentIndexEquiv_lt_iff]
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have hnotlt : ¬ i₂ < i₁ := asymm hlt
    have hne : i₂ ≠ i₁ := hlt.ne'
    simp [hlt, hnotlt, hne]
  · simp
  · have hnotlt : ¬ i₁ < i₂ := asymm hgt
    have hne : i₁ ≠ i₂ := hgt.ne'
    simp [hgt, hnotlt, hne]

/-! ### Square confluent Vandermonde matrix and confluent evaluations -/

/-- The $d \times d$ confluent Vandermonde matrix $V_\Lambda$ obtained by vertically stacking the
blocks $V_{\lambda_1^{(m_1)}}^{(d)}, \ldots, V_{\lambda_q^{(m_q)}}^{(d)}$ where
$\sum_{i=1}^q m_i = d$. -/
def confluentVandermonde {R : Type*} [CommSemiring R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun s j ↦
    let ir := (confluentIndexEquiv m hd).symm s
    confluentVandermondeBlock (lam ir.1) (m ir.1) d ir.2 j

/-- Definitional unfolding of `confluentVandermonde`. -/
theorem confluentVandermonde_def {R : Type*} [CommSemiring R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    confluentVandermonde lam m hd =
      Matrix.of fun s j ↦
        let ir := (confluentIndexEquiv m hd).symm s
        confluentVandermondeBlock (lam ir.1) (m ir.1) d ir.2 j :=
  rfl

/-- Block-row entry access for `confluentVandermonde`: at block row `⟨i, r⟩` and column `j`, the
entry is $\binom{j}{r} \lambda_i^{j - r}$. -/
@[simp, grind =]
theorem confluentVandermonde_apply_block {R : Type*} [CommSemiring R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (i : Fin q) (r : Fin (m i)) (j : Fin d) :
    confluentVandermonde lam m hd (confluentIndexEquiv m hd ⟨i, r⟩) j =
      (j.val.choose r.val : R) * (lam i) ^ (j.val - r.val) := by
  rw [confluentVandermonde_def, Matrix.of_apply]
  dsimp only
  rw [Equiv.symm_apply_apply]
  rfl

/-- When every node has multiplicity `1`, the confluent Vandermonde matrix reduces to the
classical Vandermonde matrix `Matrix.vandermonde lam`. -/
theorem confluentVandermonde_ones_eq_vandermonde {R : Type*} [CommRing R] {d : ℕ}
    (lam : Fin d → R) (hd : ∑ _ : Fin d, 1 = d := by simp) :
    confluentVandermonde lam (fun _ ↦ 1) hd = Matrix.vandermonde lam := by
  ext s j
  obtain ⟨⟨i, r⟩, rfl⟩ := (confluentIndexEquiv (fun _ : Fin d ↦ 1) hd).surjective s
  have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
  have hidx : confluentIndexEquiv (fun _ : Fin d ↦ 1) hd ⟨i, r⟩ = i := by
    apply Fin.ext
    rw [val_confluentIndexEquiv, hr0, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
      Fin.card_Iio]
  rw [confluentVandermonde_apply_block, hidx, hr0, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_zero, Matrix.vandermonde_apply]

/-- The confluent evaluation vector $\mathrm{eval}_\Lambda(p) \in R^d$ listing the Hasse
derivative values $(\mathcal{D}^{(r)} p)(\lambda_i)$ for $0 \le i < q$ and $0 \le r < m_i$. -/
noncomputable def confluentEval {R : Type*} [CommSemiring R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (p : R[X]) : Fin d → R :=
  fun s ↦
    let ir := (confluentIndexEquiv m hd).symm s
    (Polynomial.hasseDeriv ir.2.val p).eval (lam ir.1)

/-- Definitional unfolding of `confluentEval`. -/
theorem confluentEval_def {R : Type*} [CommSemiring R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (p : R[X]) :
    confluentEval lam m hd p =
      fun s ↦
        let ir := (confluentIndexEquiv m hd).symm s
        (Polynomial.hasseDeriv ir.2.val p).eval (lam ir.1) :=
  rfl

/-- Block-row entry access for `confluentEval`: at block index `⟨i, r⟩`, the entry is
$(\mathcal{D}^{(r)} p)(\lambda_i)$. -/
@[simp, grind =]
theorem confluentEval_apply_block {R : Type*} [CommSemiring R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (p : R[X]) (i : Fin q) (r : Fin (m i)) :
    confluentEval lam m hd p (confluentIndexEquiv m hd ⟨i, r⟩) =
      (Polynomial.hasseDeriv r.val p).eval (lam i) := by
  rw [confluentEval_def]
  dsimp only
  rw [Equiv.symm_apply_apply]

/-- `confluentEval` maps `0` to `0`. -/
@[simp]
theorem confluentEval_zero {R : Type*} [CommSemiring R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    confluentEval lam m hd 0 = 0 := by
  ext s
  simp [confluentEval]

/-- `confluentEval` preserves polynomial addition. -/
@[simp]
theorem confluentEval_add {R : Type*} [CommSemiring R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (p₁ p₂ : R[X]) :
    confluentEval lam m hd (p₁ + p₂) =
      confluentEval lam m hd p₁ + confluentEval lam m hd p₂ := by
  ext s
  simp [confluentEval, Polynomial.eval_add]

/-- `confluentEval` preserves scalar multiplication. -/
@[simp]
theorem confluentEval_smul {R : Type*} [CommSemiring R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (c : R) (p : R[X]) :
    confluentEval lam m hd (c • p) = c • confluentEval lam m hd p := by
  ext s
  rw [confluentEval_def, Pi.smul_apply, confluentEval_def]
  dsimp only
  rw [LinearMap.map_smul, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    smul_eq_mul]

/-- `confluentEval` preserves negation over a commutative ring. -/
@[simp]
theorem confluentEval_neg {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (p : R[X]) :
    confluentEval lam m hd (-p) = -confluentEval lam m hd p := by
  ext s
  simp [confluentEval]

/-- `confluentEval` preserves subtraction over a commutative ring. -/
@[simp]
theorem confluentEval_sub {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (p₁ p₂ : R[X]) :
    confluentEval lam m hd (p₁ - p₂) =
      confluentEval lam m hd p₁ - confluentEval lam m hd p₂ := by
  ext s
  simp [confluentEval, Polynomial.eval_sub]

/-- `confluentEval` bundled as an `R`-linear map `R[X] →ₗ[R] (Fin d → R)`. -/
noncomputable def confluentEvalLin {R : Type*} [CommSemiring R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) : R[X] →ₗ[R] (Fin d → R) where
  toFun := confluentEval lam m hd
  map_add' := by exact confluentEval_add lam m hd
  map_smul' := by exact confluentEval_smul lam m hd

/-- Applying `confluentEvalLin` evaluates `confluentEval`. -/
@[simp]
theorem confluentEvalLin_apply {R : Type*} [CommSemiring R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (p : R[X]) :
    confluentEvalLin lam m hd p = confluentEval lam m hd p :=
  rfl

/-- Multiplying the confluent Vandermonde matrix $V_\Lambda$ by the coefficient vector $[p(x)]$ of
any polynomial `p` of degree strictly less than `d` yields the confluent evaluation vector
$\mathrm{eval}_\Lambda(p(x))$. -/
theorem confluentVandermonde_mulVec_polyCoeffVec {R : Type*} [CommSemiring R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) {p : R[X]} (hp : p.degree < d) :
    confluentVandermonde lam m hd *ᵥ polyCoeffVec d p = confluentEval lam m hd p := by
  ext s
  obtain ⟨⟨i, r⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective s
  have hrow : (confluentVandermonde lam m hd *ᵥ polyCoeffVec d p)
      (confluentIndexEquiv m hd ⟨i, r⟩) =
      (confluentVandermondeBlock (lam i) (m i) d *ᵥ polyCoeffVec d p) r := by
    simp [Matrix.mulVec, dotProduct]
  rw [hrow, confluentVandermondeBlock_mulVec_polyCoeffVec (lam i) (m i) d hp,
    confluentEval_apply_block]

/-- Columnwise matrix multiplication form of `confluentVandermonde_mulVec_polyCoeffVec`: for a
family of polynomials `P : α → R[X]` each of degree strictly less than `d`, multiplying
`confluentVandermonde lam m hd` on the right by the matrix whose columns are `polyCoeffVec d (P l)`
gives the matrix whose columns are `confluentEval lam m hd (P l)`. -/
theorem confluentVandermonde_mul_of_polyCoeffVec {R : Type*} [CommSemiring R] {q d : ℕ}
    {α : Type*} (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (P : α → R[X]) (hP : ∀ l, (P l).degree < d) :
    confluentVandermonde lam m hd * Matrix.of (fun j l ↦ polyCoeffVec d (P l) j) =
      Matrix.of (fun s l ↦ confluentEval lam m hd (P l) s) := by
  ext s l
  rw [Matrix.mul_apply, Matrix.of_apply]
  change (confluentVandermonde lam m hd *ᵥ polyCoeffVec d (P l)) s = _
  rw [confluentVandermonde_mulVec_polyCoeffVec lam m hd (hP l)]

/-- Explicit $5 \times 5$ confluent Vandermonde matrix for
$\Lambda = \{\lambda_1^{(1)}, \lambda_2^{(2)}, \lambda_3^{(2)}\}$ over any commutative semiring. -/
theorem confluentVandermonde_example_basic {R : Type*} [CommSemiring R] (lam₁ lam₂ lam₃ : R) :
    confluentVandermonde ![lam₁, lam₂, lam₃] ![1, 2, 2] (by decide) =
      Matrix.of fun i : Fin 5 ↦
        match i with
        | 0 => ![1, lam₁, lam₁ ^ 2, lam₁ ^ 3, lam₁ ^ 4]
        | 1 => ![1, lam₂, lam₂ ^ 2, lam₂ ^ 3, lam₂ ^ 4]
        | 2 => ![0, 1, 2 * lam₂, 3 * lam₂ ^ 2, 4 * lam₂ ^ 3]
        | 3 => ![1, lam₃, lam₃ ^ 2, lam₃ ^ 3, lam₃ ^ 4]
        | 4 => ![0, 1, 2 * lam₃, 3 * lam₃ ^ 2, 4 * lam₃ ^ 3] := by
  have e0 : confluentIndexEquiv (d := 5) ![1, 2, 2] (by decide) ⟨0, ⟨0, by decide⟩⟩ = 0 := by
    decide
  have e1 : confluentIndexEquiv (d := 5) ![1, 2, 2] (by decide) ⟨1, ⟨0, by decide⟩⟩ = 1 := by
    decide
  have e2 : confluentIndexEquiv (d := 5) ![1, 2, 2] (by decide) ⟨1, ⟨1, by decide⟩⟩ = 2 := by
    decide
  have e3 : confluentIndexEquiv (d := 5) ![1, 2, 2] (by decide) ⟨2, ⟨0, by decide⟩⟩ = 3 := by
    decide
  have e4 : confluentIndexEquiv (d := 5) ![1, 2, 2] (by decide) ⟨2, ⟨1, by decide⟩⟩ = 4 := by
    decide
  ext i j
  fin_cases i
  · change confluentVandermonde ![lam₁, lam₂, lam₃] ![1, 2, 2] _ 0 j =
      ![1, lam₁, lam₁ ^ 2, lam₁ ^ 3, lam₁ ^ 4] j
    rw [← e0, confluentVandermonde_apply_block]
    fin_cases j <;> simp
  · change confluentVandermonde ![lam₁, lam₂, lam₃] ![1, 2, 2] _ 1 j =
      ![1, lam₂, lam₂ ^ 2, lam₂ ^ 3, lam₂ ^ 4] j
    rw [← e1, confluentVandermonde_apply_block]
    fin_cases j <;> simp
  · change confluentVandermonde ![lam₁, lam₂, lam₃] ![1, 2, 2] _ 2 j =
      ![0, 1, 2 * lam₂, 3 * lam₂ ^ 2, 4 * lam₂ ^ 3] j
    rw [← e2, confluentVandermonde_apply_block]
    fin_cases j <;> simp
  · change confluentVandermonde ![lam₁, lam₂, lam₃] ![1, 2, 2] _ 3 j =
      ![1, lam₃, lam₃ ^ 2, lam₃ ^ 3, lam₃ ^ 4] j
    rw [← e3, confluentVandermonde_apply_block]
    fin_cases j <;> simp
  · change confluentVandermonde ![lam₁, lam₂, lam₃] ![1, 2, 2] _ 4 j =
      ![0, 1, 2 * lam₃, 3 * lam₃ ^ 2, 4 * lam₃ ^ 3] j
    rw [← e4, confluentVandermonde_apply_block]
    fin_cases j <;> simp

/-! ### Monic nodal polynomial -/

/-- The monic nodal polynomial $\prod_{i=0}^{q-1} (X - \lambda_i)^{m_i}$ associated with nodes
`lam : Fin q → R` and multiplicities `m : Fin q → ℕ`. -/
noncomputable def nodalPoly {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) : R[X] :=
  ∏ i : Fin q, (Polynomial.X - Polynomial.C (lam i)) ^ (m i)

/-- Definitional unfolding of `nodalPoly`. -/
theorem nodalPoly_def {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) :
    nodalPoly lam m = ∏ i : Fin q, (Polynomial.X - Polynomial.C (lam i)) ^ (m i) :=
  rfl

/-- Evaluating `nodalPoly lam m` at `x` computes $\prod_{i=0}^{q-1} (x - \lambda_i)^{m_i}$. -/
@[simp]
theorem eval_nodalPoly {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (x : R) :
    (nodalPoly lam m).eval x = ∏ i : Fin q, (x - lam i) ^ (m i) := by
  simp [nodalPoly, Polynomial.eval_prod]

/-- `nodalPoly lam m` is always monic. -/
theorem monic_nodalPoly {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) :
    (nodalPoly lam m).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (lam i)).pow (m i)

/-- Over a nontrivial commutative ring, the `natDegree` of `nodalPoly lam m` is `∑ i, m i`. -/
@[simp]
theorem natDegree_nodalPoly {R : Type*} [CommRing R] [Nontrivial R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) :
    (nodalPoly lam m).natDegree = ∑ i, m i := by
  rw [nodalPoly_def, Polynomial.natDegree_prod_of_monic _ _
    (fun i _ ↦ (Polynomial.monic_X_sub_C (lam i)).pow (m i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(Polynomial.monic_X_sub_C (lam i)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

/-- Over a nontrivial commutative ring, the `degree` of `nodalPoly lam m` is `(∑ i, m i : ℕ)`. -/
@[simp]
theorem degree_nodalPoly {R : Type*} [CommRing R] [Nontrivial R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) :
    (nodalPoly lam m).degree = (∑ i, m i : ℕ) := by
  rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero (monic_nodalPoly lam m)),
    natDegree_nodalPoly]

/-- Each primary factor `(X - C (lam i)) ^ (m i)` divides `nodalPoly lam m`. -/
theorem X_sub_C_pow_dvd_nodalPoly {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (i : Fin q) :
    (Polynomial.X - Polynomial.C (lam i)) ^ (m i) ∣ nodalPoly lam m :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

/-- The confluent evaluation vector of the nodal polynomial `nodalPoly lam m` vanishes
identically. -/
@[simp]
theorem confluentEval_nodalPoly {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    confluentEval lam m hd (nodalPoly lam m) = 0 := by
  ext s
  obtain ⟨⟨i, r⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective s
  rw [confluentEval_apply_block, Pi.zero_apply]
  obtain ⟨g, hg⟩ := X_sub_C_pow_dvd_nodalPoly lam m i
  rw [hg]
  exact eval_hasseDeriv_X_sub_C_pow_mul_of_lt g (lam i) r.isLt

end Papers.arxiv_2403_01474
