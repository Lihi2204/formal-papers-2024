module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ana-Maria Acu, Heiner Gonska,
"Overiteration of d-variate tensor product Bernstein operators: a quantitative result",
arXiv:2402.16485 (v1), https://arxiv.org/abs/2402.16485. Original paper copyright (c) 2024
Ana-Maria Acu, Heiner Gonska, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Approximation.Korovkin
public import PaperLib.Analysis.Polynomial.MultivariateBernstein

import Mathlib.Algebra.BigOperators.Field

/-!
# Univariate and Tensor-Product Bernstein Operators

Formalization of Section 1 of Ana-Maria Acu and Heiner Gonska,
*Overiteration of $d$-variate tensor product Bernstein operators: a quantitative result*
(`arXiv:2402.16485v1`), covering:

1. **Univariate Bernstein operators** on arbitrary functions `unitInterval → ℝ` (`bernsteinRawOp`)
   and as continuous linear operators on `C([0, 1], ℝ)` (`bernsteinCLM`), with linearity,
   positivity, degree bounds, affine reproduction, second-moment evaluation, endpoint interpolation,
   and iterate identities.
2. **Coordinate slices, parametric extensions, and tensor-product composition** (`coordSlice`,
   `parametricLift`, `mvParametricComp`): commuting parametric lifts of bounded linear operators
   on `C([0, 1], ℝ)`, order/Markov bounds, and the telescoping difference formula.
3. **Multivariate tensor-product Bernstein and limiting multiaffine operators** (`mvBernsteinOp`,
   `mvBernsteinIterOp`, `cubeVertices`, `mvLimitOp`), including grid-sum evaluation, polynomial
   total- and partial-degree bounds, and hypercube vertex cardinality `2 ^ d`.

## Main declarations

- Univariate operators: `Papers.arxiv_2402_16485.bernsteinRawOp`,
  `Papers.arxiv_2402_16485.bernsteinCLM`,
  `Papers.arxiv_2402_16485.exists_polynomial_degree_le_bernsteinRawOp`,
  `Papers.arxiv_2402_16485.bernsteinRawOp_affine`,
  `Papers.arxiv_2402_16485.bernsteinCLM_affine`, `Papers.arxiv_2402_16485.bernsteinCLM_sq`,
  `Papers.arxiv_2402_16485.bernsteinCLM_one_apply`,
  `Papers.arxiv_2402_16485.bernsteinCLM_one_iterate`.
- Parametric extensions: `Papers.arxiv_2402_16485.coordSlice`,
  `Papers.arxiv_2402_16485.parametricLift`, `Papers.arxiv_2402_16485.parametricLift_comm`,
  `Papers.arxiv_2402_16485.mvParametricComp`, `Papers.arxiv_2402_16485.mvParametricComp_comp`,
  `Papers.arxiv_2402_16485.mvParametricComp_iterate`,
  `Papers.arxiv_2402_16485.mvParametricComp_update_split`,
  `Papers.arxiv_2402_16485.abs_mvParametricComp_update_id_le`,
  `Papers.arxiv_2402_16485.mvParametricComp_sub_mvParametricComp`.
- Multivariate Bernstein & limit: `Papers.arxiv_2402_16485.mvBernsteinOp`,
  `Papers.arxiv_2402_16485.mvBernsteinIterOp`,
  `Papers.arxiv_2402_16485.mvBernsteinOp_apply_eq_sum`,
  `Papers.arxiv_2402_16485.mvBernsteinOp_iterate_eq_mvBernsteinIterOp`,
  `Papers.arxiv_2402_16485.exists_mvPolynomial_totalDegree_le_mvBernsteinOp`,
  `Papers.arxiv_2402_16485.cubeVertices`, `Papers.arxiv_2402_16485.card_cubeVertices`,
  `Papers.arxiv_2402_16485.mvLimitOp`,
  `Papers.arxiv_2402_16485.mvLimitOp_apply_eq_sum_cubeVertices`,
  `Papers.arxiv_2402_16485.mvBernsteinIterOp_ones`.

## Source correspondence

From `Acu_Gonska.tex` (`arXiv:2402.16485v1`):
- Section 1 (univariate Bernstein operator): `bernsteinRawOp`, `bernsteinCLM`,
  `exists_polynomial_degree_le_bernsteinRawOp`, `bernsteinRawOp_affine`.
- Section 1 ($d$-variate tensor product, polynomial range, limiting operator): `parametricLift`,
  `mvParametricComp`, `mvBernsteinOp`, `mvBernsteinIterOp`, `mvBernsteinOp_apply_eq_sum`,
  `exists_mvPolynomial_totalDegree_le_mvBernsteinOp`, `mvLimitOp`,
  `mvLimitOp_apply_eq_sum_cubeVertices`.
- Section 2 (hypercube vertices): `cubeVertices`, `card_cubeVertices`.
-/

@[expose] public section

open Filter Set
open scoped Topology unitInterval Polynomial

namespace Papers.arxiv_2402_16485

open ContinuousMap

section UnivariateBernstein
/-- The `n`-th univariate Bernstein operator `B_n` applied to `f : unitInterval → ℝ`. -/
noncomputable def bernsteinRawOp (n : ℕ) (f : unitInterval → ℝ) : C(unitInterval, ℝ) :=
  ∑ k : Fin (n + 1), f (bernstein.z k) • bernstein n k
/-- Definitional equation for `ContinuousMap.bernsteinRawOp`. -/
lemma bernsteinRawOp_def (n : ℕ) (f : unitInterval → ℝ) :
    bernsteinRawOp n f = ∑ k : Fin (n + 1), f (bernstein.z k) • bernstein n k := rfl
/-- Pointwise evaluation of `bernsteinRawOp n f` at `x : unitInterval`. -/
@[simp, grind =] theorem bernsteinRawOp_apply (n : ℕ) (f : unitInterval → ℝ) (x : unitInterval) :
    bernsteinRawOp n f x = ∑ k : Fin (n + 1), f (bernstein.z k) * bernstein n k x := by
  simp [bernsteinRawOp_def]
/-- Additivity of `bernsteinRawOp n`. -/
theorem bernsteinRawOp_add (n : ℕ) (f g : unitInterval → ℝ) :
    bernsteinRawOp n (f + g) = bernsteinRawOp n f + bernsteinRawOp n g := by
  ext x; simp [add_mul, Finset.sum_add_distrib]
/-- Scalar homogeneity of `bernsteinRawOp n`. -/
theorem bernsteinRawOp_smul (n : ℕ) (c : ℝ) (f : unitInterval → ℝ) :
    bernsteinRawOp n (c • f) = c • bernsteinRawOp n f := by
  ext x; simp [Finset.mul_sum, mul_assoc]
/-- Positivity of `bernsteinRawOp n`: nonnegative functions map to nonnegative functions. -/
theorem bernsteinRawOp_nonneg {n : ℕ} {f : unitInterval → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : unitInterval) : 0 ≤ bernsteinRawOp n f x :=
  (bernsteinRawOp_apply n f x).symm ▸ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hf (bernstein.z k)) bernstein_nonneg
private lemma degree_bernsteinPolynomial_le (n k : ℕ) : (bernsteinPolynomial ℝ n k).degree ≤ n := by
  by_cases hkn : k ≤ n
  · rw [bernsteinPolynomial]
    have hC : ((n.choose k : ℝ[X])).degree ≤ 0 := by
      rw [← Polynomial.C_eq_natCast]; exact Polynomial.degree_C_le
    have hsub : (1 - Polynomial.X : ℝ[X]).degree ≤ 1 := by
      rw [sub_eq_add_neg]; exact (Polynomial.degree_add_le _ _).trans
        (max_le (by simp) (by rw [Polynomial.degree_neg, Polynomial.degree_X]))
    have h1X : ((1 - Polynomial.X : ℝ[X]) ^ (n - k)).degree ≤ ((n - k : ℕ) : WithBot ℕ) :=
      (Polynomial.degree_pow_le _ _).trans ((nsmul_le_nsmul_right hsub (n - k)).trans_eq
        (by rw [nsmul_eq_mul, mul_one]))
    have hmul1 : ((n.choose k : ℝ[X]) * Polynomial.X ^ k).degree ≤ 0 + (k : WithBot ℕ) :=
      (Polynomial.degree_mul_le _ _).trans (add_le_add hC (Polynomial.degree_X_pow_le k))
    calc ((n.choose k : ℝ[X]) * Polynomial.X ^ k * (1 - Polynomial.X) ^ (n - k)).degree
        ≤ ((n.choose k : ℝ[X]) * Polynomial.X ^ k).degree +
          ((1 - Polynomial.X : ℝ[X]) ^ (n - k)).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (k : WithBot ℕ) + ((n - k : ℕ) : WithBot ℕ) := add_le_add hmul1 h1X
      _ = (n : WithBot ℕ) := by rw [zero_add, ← Nat.cast_add, Nat.add_sub_of_le hkn]
  · rw [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_of_not_ge hkn), Polynomial.degree_zero]
    exact bot_le
/-- For every `f : unitInterval → ℝ`, `bernsteinRawOp n f` agrees with a polynomial of degree and
`natDegree` at most `n`. -/
theorem exists_polynomial_degree_le_bernsteinRawOp (n : ℕ) (f : unitInterval → ℝ) :
    ∃ p : ℝ[X], p.degree ≤ n ∧ p.natDegree ≤ n ∧
      ∀ x : unitInterval, p.eval (x : ℝ) = bernsteinRawOp n f x := by
  let p : ℝ[X] := ∑ k : Fin (n + 1), Polynomial.C (f (bernstein.z k)) * bernsteinPolynomial ℝ n k
  have hdeg : p.degree ≤ n := (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k _ ↦
    (Polynomial.degree_mul_le _ _).trans ((add_le_add Polynomial.degree_C_le
      (degree_bernsteinPolynomial_le n k)).trans_eq (zero_add _)))
  refine ⟨p, hdeg, Polynomial.natDegree_le_of_degree_le hdeg, fun x ↦ ?_⟩
  simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    bernsteinRawOp_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [bernstein_apply, bernsteinPolynomial]; simp
private lemma sum_z_mul_bernstein {n : ℕ} (hn : 1 ≤ n) (x : unitInterval) :
    ∑ k : Fin (n + 1), ((bernstein.z k : unitInterval) : ℝ) * bernstein n k x = (x : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heval := congrArg (Polynomial.eval (x : ℝ)) (bernsteinPolynomial.sum_smul ℝ n)
  simp only [Polynomial.eval_finsetSum, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_X] at heval
  have hsum : ∑ k : Fin (n + 1), ((k : ℕ) : ℝ) * bernstein n k x = (n : ℝ) * (x : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ) * bernstein n k x)]
    exact (Finset.sum_congr rfl fun k _ ↦ by rw [bernstein_apply, bernsteinPolynomial]; simp).trans
      heval
  calc ∑ k : Fin (n + 1), ((bernstein.z k : unitInterval) : ℝ) * bernstein n k x
      = (∑ k : Fin (n + 1), ((k : ℕ) : ℝ) * bernstein n k x) / (n : ℝ) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by simp [bernstein.z]; ring
    _ = (x : ℝ) := by rw [hsum, mul_div_cancel_left₀ _ hn0]
/-- For `1 ≤ n`, `bernsteinRawOp n` reproduces every affine function `x ↦ a * x + b`. -/
theorem bernsteinRawOp_affine {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) (x : unitInterval) :
    bernsteinRawOp n (fun t : unitInterval ↦ a * (t : ℝ) + b) x = a * (x : ℝ) + b := by
  rw [bernsteinRawOp_apply]
  have h1 : ∑ k : Fin (n + 1), (a * ((bernstein.z k : unitInterval) : ℝ) + b) * bernstein n k x =
      a * (∑ k : Fin (n + 1), ((bernstein.z k : unitInterval) : ℝ) * bernstein n k x) +
        b * (∑ k : Fin (n + 1), bernstein n k x) := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [h1, sum_z_mul_bernstein hn x, bernstein.probability, mul_one]
/-- Endpoint interpolation at `0` for `bernsteinRawOp n`. -/
theorem bernsteinRawOp_eval_zero (n : ℕ) (f : unitInterval → ℝ) :
    bernsteinRawOp n f 0 = f 0 := by
  rw [bernsteinRawOp_apply, Fin.sum_univ_succ]; simp [bernstein_apply, bernstein.z]
/-- Endpoint interpolation at `1` for `bernsteinRawOp n` when `1 ≤ n`. -/
theorem bernsteinRawOp_eval_one {n : ℕ} (hn : 1 ≤ n) (f : unitInterval → ℝ) :
    bernsteinRawOp n f 1 = f 1 := by
  rw [bernsteinRawOp_apply, Fin.sum_univ_castSucc]
  simp [bernstein_apply, Nat.sub_eq_zero_iff_le, bernstein.z_last (by omega : n ≠ 0)]
/-- Explicit linear interpolation formula for `bernsteinRawOp 1`. -/
theorem bernsteinRawOp_one_apply (f : unitInterval → ℝ) (x : unitInterval) :
    bernsteinRawOp 1 f x = (1 - (x : ℝ)) * f 0 + (x : ℝ) * f 1 := by
  have hz1 : bernstein.z (1 : Fin 2) = 1 := bernstein.z_last one_ne_zero
  rw [bernsteinRawOp_apply, Fin.sum_univ_two, bernstein.z_zero, hz1]; simp [bernstein_apply]; ring
private lemma norm_bernsteinPosLinearMap_le (n : ℕ) (f : C(unitInterval, ℝ)) :
    ‖bernsteinPosLinearMap n f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ by
    rw [bernsteinPosLinearMap_apply, Real.norm_eq_abs]
    calc |∑ k : Fin (n + 1), bernstein n k x * f (bernstein.z k)|
        ≤ ∑ k : Fin (n + 1), |bernstein n k x * f (bernstein.z k)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (n + 1), bernstein n k x * ‖f (bernstein.z k)‖ :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [abs_mul, abs_of_nonneg bernstein_nonneg, Real.norm_eq_abs]
      _ ≤ ∑ k : Fin (n + 1), bernstein n k x * ‖f‖ := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f _) bernstein_nonneg
      _ = ‖f‖ := by rw [← Finset.sum_mul, bernstein.probability, one_mul]
/-- The `n`-th univariate Bernstein operator as a continuous linear map on `C([0, 1], ℝ)`. -/
noncomputable def bernsteinCLM (n : ℕ) : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  (bernsteinPosLinearMap n).toLinearMap.mkContinuous 1 fun f ↦ by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ by
      change ‖bernsteinPosLinearMap n f x‖ ≤ ‖f‖
      rw [bernsteinPosLinearMap_apply, Real.norm_eq_abs]
      calc |∑ k : Fin (n + 1), bernstein n k x * f (bernstein.z k)|
          ≤ ∑ k : Fin (n + 1), |bernstein n k x * f (bernstein.z k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin (n + 1), bernstein n k x * ‖f (bernstein.z k)‖ :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [abs_mul, abs_of_nonneg bernstein_nonneg, Real.norm_eq_abs]
        _ ≤ ∑ k : Fin (n + 1), bernstein n k x * ‖f‖ := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f _) bernstein_nonneg
        _ = ‖f‖ := by rw [← Finset.sum_mul, bernstein.probability, one_mul]
/-- Definitional equation for `ContinuousMap.bernsteinCLM`. -/
lemma bernsteinCLM_def (n : ℕ) (f : C(unitInterval, ℝ)) :
    bernsteinCLM n f = bernsteinPosLinearMap n f := rfl
/-- Pointwise evaluation of `bernsteinCLM n f` at `x : unitInterval`. -/
@[simp, grind =] theorem bernsteinCLM_apply (n : ℕ) (f : C(unitInterval, ℝ)) (x : unitInterval) :
    bernsteinCLM n f x = ∑ k : Fin (n + 1), bernstein n k x * f (bernstein.z k) := by
  rw [bernsteinCLM_def, bernsteinPosLinearMap_apply]
/-- Agreement of `bernsteinCLM n` with `bernsteinPosLinearMap n`. -/
theorem bernsteinCLM_eq_bernsteinPosLinearMap (n : ℕ) (f : C(unitInterval, ℝ)) :
    bernsteinCLM n f = bernsteinPosLinearMap n f := rfl
/-- Agreement of `bernsteinCLM n` with `bernsteinRawOp n` on continuous functions. -/
theorem bernsteinCLM_eq_bernsteinRawOp (n : ℕ) (f : C(unitInterval, ℝ)) :
    bernsteinCLM n f = bernsteinRawOp n f := by ext x; simp [mul_comm]
/-- Positivity of `bernsteinCLM n`. -/
theorem bernsteinCLM_nonneg (n : ℕ) {f : C(unitInterval, ℝ)} (hf : 0 ≤ f) : 0 ≤ bernsteinCLM n f :=
  ContinuousMap.le_def.mpr fun x ↦
    (bernsteinCLM_apply n f x).symm ▸ Finset.sum_nonneg fun k _ ↦
      mul_nonneg bernstein_nonneg (hf (bernstein.z k))
/-- Operator norm bound `‖bernsteinCLM n‖ ≤ 1`. -/
theorem norm_bernsteinCLM_le_one (n : ℕ) : ‖bernsteinCLM n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
    (one_mul ‖f‖).symm ▸ norm_bernsteinPosLinearMap_le n f
/-- Constant-function reproduction `bernsteinCLM n 1 = 1`. -/
@[simp] theorem bernsteinCLM_one (n : ℕ) : bernsteinCLM n 1 = 1 := by
  rw [bernsteinCLM_def, bernsteinPosLinearMap_one]
/-- For `1 ≤ n`, `bernsteinCLM n` reproduces every affine function `x ↦ a * x + b`. -/
theorem bernsteinCLM_affine {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    bernsteinCLM n (a • ContinuousMap.subtypeVal unitInterval + ContinuousMap.const _ b) =
      a • ContinuousMap.subtypeVal unitInterval + ContinuousMap.const _ b := by
  ext x; rw [bernsteinCLM_eq_bernsteinRawOp]; exact bernsteinRawOp_affine hn a b x
/-- Action of `bernsteinCLM n` on the quadratic monomial `x ↦ x ^ 2` for `1 ≤ n`. -/
theorem bernsteinCLM_sq {n : ℕ} (hn : 1 ≤ n) (x : unitInterval) :
    bernsteinCLM n (ContinuousMap.subtypeVal unitInterval ^ 2) x =
      (x : ℝ) ^ 2 + (x : ℝ) * (1 - x) / n := by
  have hvar := bernstein.variance (by omega : n ≠ 0) x
  have h1 : ∑ k : Fin (n + 1), ((x : ℝ) - (bernstein.z k : unitInterval)) ^ 2 * bernstein n k x =
      (x : ℝ) ^ 2 * (∑ k : Fin (n + 1), bernstein n k x) -
        2 * (x : ℝ) * (∑ k : Fin (n + 1), ((bernstein.z k : unitInterval) : ℝ) * bernstein n k x) +
        ∑ k : Fin (n + 1), bernstein n k x * ((bernstein.z k : unitInterval) : ℝ) ^ 2 := by
    have hexp : ∀ k : Fin (n + 1),
        ((x : ℝ) - (bernstein.z k : unitInterval)) ^ 2 * bernstein n k x =
          (x : ℝ) ^ 2 * bernstein n k x - 2 * (x : ℝ) * (((bernstein.z k : unitInterval) : ℝ) *
            bernstein n k x) + bernstein n k x * ((bernstein.z k : unitInterval) : ℝ) ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, bernstein.probability, sum_z_mul_bernstein hn x, mul_one] at hvar
  rw [bernsteinCLM_apply]; simp only [ContinuousMap.pow_apply, ContinuousMap.subtypeVal_apply]
  linarith
/-- Endpoint interpolation at `0` for `bernsteinCLM n`. -/
theorem bernsteinCLM_eval_zero (n : ℕ) (f : C(unitInterval, ℝ)) :
    bernsteinCLM n f 0 = f 0 := by rw [bernsteinCLM_eq_bernsteinRawOp, bernsteinRawOp_eval_zero]
/-- Endpoint interpolation at `1` for `bernsteinCLM n` when `1 ≤ n`. -/
theorem bernsteinCLM_eval_one {n : ℕ} (hn : 1 ≤ n) (f : C(unitInterval, ℝ)) :
    bernsteinCLM n f 1 = f 1 := by rw [bernsteinCLM_eq_bernsteinRawOp, bernsteinRawOp_eval_one hn]
/-- Linear interpolation formula for `bernsteinCLM 1`. -/
theorem bernsteinCLM_one_apply (f : C(unitInterval, ℝ)) (x : unitInterval) :
    bernsteinCLM 1 f x = (1 - (x : ℝ)) * f 0 + (x : ℝ) * f 1 := by
  rw [bernsteinCLM_eq_bernsteinRawOp, bernsteinRawOp_one_apply]
/-- Iterates of `bernsteinCLM n` reproduce affine functions for `1 ≤ n`. -/
theorem bernsteinCLM_iterate_affine {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (a b : ℝ) :
    ((bernsteinCLM n)^[k]) (a • ContinuousMap.subtypeVal unitInterval + ContinuousMap.const _ b) =
      a • ContinuousMap.subtypeVal unitInterval + ContinuousMap.const _ b := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', ih, bernsteinCLM_affine hn]
/-- Iterates of `bernsteinCLM n` interpolate at `0`. -/
@[simp] theorem bernsteinCLM_iterate_eval_zero (n k : ℕ)
    (f : C(unitInterval, ℝ)) : ((bernsteinCLM n)^[k] f) 0 = f 0 := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', bernsteinCLM_eval_zero n, ih]
/-- Iterates of `bernsteinCLM n` interpolate at `1` for `1 ≤ n`. -/
@[simp] theorem bernsteinCLM_iterate_eval_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (f : C(unitInterval, ℝ)) : ((bernsteinCLM n)^[k] f) 1 = f 1 := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', bernsteinCLM_eval_one hn, ih]
/-- Idempotence of positive powers of `bernsteinCLM 1`. -/
theorem bernsteinCLM_one_iterate {k : ℕ} (hk : 1 ≤ k) : (bernsteinCLM 1)^[k] = bernsteinCLM 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => rfl
  | succ m ih =>
    ext f x; rw [Function.iterate_succ_apply', ih (Nat.le_add_left 1 m),
      bernsteinCLM_one_apply (bernsteinCLM 1 f) x, bernsteinCLM_eval_zero 1,
      bernsteinCLM_eval_one le_rfl, ← bernsteinCLM_one_apply]
end UnivariateBernstein

section ParametricExtensions
/-- The one-dimensional coordinate slice `t ↦ f (Function.update x δ t)` of a continuous function
`f : C(Fin d → unitInterval, ℝ)` at coordinate `δ` and base point `x`. -/
def coordSlice {d : ℕ} (f : C(Fin d → unitInterval, ℝ)) (δ : Fin d)
    (x : Fin d → unitInterval) : C(unitInterval, ℝ) where
  toFun t := f (Function.update x δ t)
  continuous_toFun := f.continuous.comp <| continuous_pi fun j ↦ by
    by_cases h : j = δ
    · subst h; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne h]; exact continuous_const
/-- Definitional equation for `ContinuousMap.coordSlice`. -/
lemma coordSlice_def {d : ℕ} (f : C(Fin d → unitInterval, ℝ)) (δ : Fin d)
    (x : Fin d → unitInterval) :
    coordSlice f δ x = ⟨fun t ↦ f (Function.update x δ t), (coordSlice f δ x).continuous⟩ := rfl
/-- Pointwise evaluation of `coordSlice f δ x` at `t : unitInterval`. -/
@[simp, grind =] theorem coordSlice_apply {d : ℕ} (f : C(Fin d → unitInterval, ℝ)) (δ : Fin d)
    (x : Fin d → unitInterval) (t : unitInterval) :
    coordSlice f δ x t = f (Function.update x δ t) := rfl
/-- Continuity of `x ↦ coordSlice f δ x` from `Fin d → unitInterval` to `C([0, 1], ℝ)`. -/
theorem continuous_coordSlice {d : ℕ} (f : C(Fin d → unitInterval, ℝ)) (δ : Fin d) :
    Continuous (coordSlice f δ) :=
  ContinuousMap.continuous_of_continuous_uncurry (coordSlice f δ) <|
    f.continuous.comp <| continuous_pi fun j ↦ by
      by_cases h : j = δ
      · subst h; simpa [Function.update_self] using continuous_snd
      · have heq : (fun p : (Fin d → unitInterval) × unitInterval ↦
            Function.update p.1 δ p.2 j) = fun p ↦ p.1 j :=
          funext fun p ↦ Function.update_of_ne h p.2 p.1
        rw [heq]; exact (continuous_apply j).comp continuous_fst
/-- Parametric extension (lift) of `T : C([0, 1], ℝ) →L[ℝ] C([0, 1], ℝ)` along `δ : Fin d`. -/
noncomputable def parametricLift {d : ℕ} (δ : Fin d)
    (T : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ)) :
    C(Fin d → unitInterval, ℝ) →L[ℝ] C(Fin d → unitInterval, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { toFun := fun x ↦ T (coordSlice f δ x) (x δ)
          continuous_toFun := continuous_eval.comp
            ((T.continuous.comp (continuous_coordSlice f δ)).prodMk (continuous_apply δ)) }
      map_add' := fun f g ↦ by
        ext x; have hs : coordSlice (f + g) δ x = coordSlice f δ x + coordSlice g δ x := by
          ext t; simp
        simp [hs]
      map_smul' := fun c f ↦ by
        ext x; have hs : coordSlice (c • f) δ x = c • coordSlice f δ x := by ext t; simp
        simp [hs] }
    ‖T‖ fun f ↦ (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg T) (norm_nonneg f))).mpr fun x ↦
      (ContinuousMap.norm_coe_le_norm (T (coordSlice f δ x)) (x δ)).trans <|
        (T.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
          ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t ↦
            ContinuousMap.norm_coe_le_norm f (Function.update x δ t)) (norm_nonneg T)
/-- Definitional equation for `ContinuousMap.parametricLift`. -/
lemma parametricLift_def {d : ℕ} (δ : Fin d) (T : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ))
    (f : C(Fin d → unitInterval, ℝ)) (x : Fin d → unitInterval) :
    parametricLift δ T f x = T (coordSlice f δ x) (x δ) := rfl
/-- Pointwise evaluation of `parametricLift δ T f` at `x`. -/
@[simp, grind =] theorem parametricLift_apply {d : ℕ} (δ : Fin d)
    (T : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ))
    (f : C(Fin d → unitInterval, ℝ)) (x : Fin d → unitInterval) :
    parametricLift δ T f x = T (coordSlice f δ x) (x δ) := rfl
/-- Lifting the identity operator yields the identity operator. -/
@[simp] theorem parametricLift_id {d : ℕ} (δ : Fin d) :
    parametricLift δ (ContinuousLinearMap.id ℝ C(unitInterval, ℝ)) =
      ContinuousLinearMap.id ℝ C(Fin d → unitInterval, ℝ) := by ext f x; simp
/-- Lifting along the same coordinate is functorial with respect to composition. -/
theorem parametricLift_comp_same {d : ℕ} (δ : Fin d)
    (S T : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ)) :
    (parametricLift δ S).comp (parametricLift δ T) = parametricLift δ (S.comp T) := by
  ext f x
  have hslice : coordSlice (parametricLift δ T f) δ x = T (coordSlice f δ x) := by
    ext t; simp only [coordSlice_apply, parametricLift_apply, Function.update_self]
    congr 2; ext s; simp
  simp [hslice]
/-- Iterates of a parametric lift equal the parametric lift of the iterated operator. -/
theorem parametricLift_iterate {d : ℕ} (δ : Fin d)
    (T : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ)) (n : ℕ) :
    (parametricLift δ T)^[n] = ⇑(parametricLift δ (T ^ n)) := by
  induction n with
  | zero =>
    ext f x; change f x = parametricLift δ (ContinuousLinearMap.id ℝ C(unitInterval, ℝ)) f x; simp
  | succ n ih =>
    ext f x; rw [Function.iterate_succ_apply', pow_succ', ContinuousLinearMap.mul_def, ih]
    exact congrArg (fun L ↦ L f x) (parametricLift_comp_same δ T (T ^ n))
private lemma parametricLift_comm_separable {d : ℕ} {δ₁ δ₂ : Fin d} (h : δ₁ ≠ δ₂)
    (S T : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ))
    (u v : C(unitInterval, ℝ)) (x : Fin d → unitInterval) :
    let g : C(Fin d → unitInterval, ℝ) :=
      ⟨fun y ↦ u (y δ₁) * v (y δ₂),
        (u.continuous.comp (continuous_apply δ₁)).mul (v.continuous.comp (continuous_apply δ₂))⟩
    parametricLift δ₁ S (parametricLift δ₂ T g) x =
      parametricLift δ₂ T (parametricLift δ₁ S g) x := by
  intro g
  have h2 : ∀ y, coordSlice g δ₂ y = u (y δ₁) • v := fun y ↦ by
    ext t; simp [g, Function.update_of_ne h]
  have h1 : ∀ y, coordSlice g δ₁ y = v (y δ₂) • u := fun y ↦ by
    ext t; simp [g, Function.update_of_ne h.symm, mul_comm]
  have hT : coordSlice (parametricLift δ₂ T g) δ₁ x = (T v (x δ₂)) • u := by
    ext s; simp [h2, Function.update_of_ne h.symm, mul_comm]
  have hS : coordSlice (parametricLift δ₁ S g) δ₂ x = (S u (x δ₁)) • v := by
    ext t; simp [h1, Function.update_of_ne h, mul_comm]
  simp only [parametricLift_apply, hT, hS, map_smul, ContinuousMap.smul_apply, smul_eq_mul]; ring
private lemma tendsto_twoVar_bernstein_eval (F : C(unitInterval × unitInterval, ℝ)) :
    Tendsto (fun m : ℕ ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      F (bernstein.z i, bernstein.z j) • (ContinuousMap.mk
        (fun p : unitInterval × unitInterval ↦ bernstein m i p.1 * bernstein m j p.2)
        (((bernstein m i).continuous.comp continuous_fst).mul
          ((bernstein m j).continuous.comp continuous_snd)))) atTop (𝓝 F) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.continuous) (ε / 2) (half_pos hε)
  let M : ℝ := 2 * ‖F‖ + 1; have hMpos : 0 < M := by dsimp [M]; positivity
  have hbd : ∀ p q, |F p - F q| ≤ M := fun p q ↦ by
    have := ContinuousMap.norm_coe_le_norm F p; have := ContinuousMap.norm_coe_le_norm F q
    calc |F p - F q| ≤ |F p| + |F q| := abs_sub _ _
      _ ≤ M := by dsimp [M]; linarith [Real.norm_eq_abs (F p), Real.norm_eq_abs (F q)]
  have hlim : Tendsto (fun k : ℕ ↦ 2 * M / (δ ^ 2 * (k : ℝ))) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * M / δ ^ 2)).congr fun k ↦ by ring
  obtain ⟨N, hN⟩ := (hlim.eventually_lt_const (half_pos hε)).exists_forall_of_atTop
  refine ⟨max N 1, fun k hk ↦ ?_⟩
  have hk0 : k ≠ 0 := by have := le_of_max_le_right hk; omega
  have hsmall : 2 * M / (δ ^ 2 * (k : ℝ)) < ε / 2 := hN k (le_of_max_le_left hk)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity)).mpr fun p ↦ ?_)
    (show ε / 2 + 2 * M / (δ ^ 2 * (k : ℝ)) < ε by linarith)
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  have h1 : ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), bernstein k i p.1 * bernstein k j p.2 = 1 := by
    simp only [← Finset.mul_sum, bernstein.probability, mul_one]
  have hdiff : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), F (bernstein.z i, bernstein.z j) •
      (ContinuousMap.mk (fun q : unitInterval × unitInterval ↦
          bernstein k i q.1 * bernstein k j q.2)
        (((bernstein k i).continuous.comp continuous_fst).mul
          ((bernstein k j).continuous.comp continuous_snd)))) p - F p =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        (F (bernstein.z i, bernstein.z j) - F p) * (bernstein k i p.1 * bernstein k j p.2) := by
    have hFp : F p = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        F p * (bernstein k i p.1 * bernstein k j p.2) := by
      calc F p = F p * (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
            bernstein k i p.1 * bernstein k j p.2) := by rw [h1, mul_one]
        _ = _ := by simp_rw [Finset.mul_sum]
    conv_lhs => rw [hFp]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
      ContinuousMap.coe_mk, smul_eq_mul, ← Finset.sum_sub_distrib, ← sub_mul]
  rw [hdiff]
  have hterm : ∀ i j : Fin (k + 1),
      |(F (bernstein.z i, bernstein.z j) - F p) * (bernstein k i p.1 * bernstein k j p.2)| ≤
        (ε / 2 + M / δ ^ 2 * (((p.1 : ℝ) - bernstein.z i) ^ 2 +
            ((p.2 : ℝ) - bernstein.z j) ^ 2)) * (bernstein k i p.1 * bernstein k j p.2) := by
    intro i j; have hw : 0 ≤ bernstein k i p.1 * bernstein k j p.2 :=
      mul_nonneg bernstein_nonneg bernstein_nonneg
    rw [abs_mul, abs_of_nonneg hw]; refine mul_le_mul_of_nonneg_right ?_ hw
    by_cases hc : dist (bernstein.z i, bernstein.z j) p < δ
    · have hlt := hδ hc; rw [Real.dist_eq] at hlt
      have : 0 ≤ M / δ ^ 2 * (((p.1 : ℝ) - bernstein.z i) ^ 2 +
          ((p.2 : ℝ) - bernstein.z j) ^ 2) := by positivity
      linarith
    · push Not at hc
      have hsq : δ ^ 2 ≤ ((p.1 : ℝ) - bernstein.z i) ^ 2 + ((p.2 : ℝ) - bernstein.z j) ^ 2 := by
        rcases le_max_iff.mp (show δ ≤ max (dist (bernstein.z i) p.1) (dist (bernstein.z j) p.2) by
            simpa [Prod.dist_eq] using hc) with h | h <;>
          (rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at h
           nlinarith [sq_abs ((p.1 : ℝ) - bernstein.z i), sq_abs ((p.2 : ℝ) - bernstein.z j),
             sq_nonneg ((p.1 : ℝ) - bernstein.z i), sq_nonneg ((p.2 : ℝ) - bernstein.z j)])
      have hdiv : M ≤ M / δ ^ 2 *
          (((p.1 : ℝ) - bernstein.z i) ^ 2 + ((p.2 : ℝ) - bernstein.z j) ^ 2) := by
        have h1d : 1 ≤ (((p.1 : ℝ) - bernstein.z i) ^ 2 + ((p.2 : ℝ) - bernstein.z j) ^ 2) /
            δ ^ 2 := (one_le_div (sq_pos_of_pos hδpos)).mpr hsq
        calc M = M * 1 := (mul_one M).symm
          _ ≤ M * ((((p.1 : ℝ) - bernstein.z i) ^ 2 + ((p.2 : ℝ) - bernstein.z j) ^ 2) / δ ^ 2) :=
              mul_le_mul_of_nonneg_left h1d hMpos.le
          _ = _ := by ring
      linarith [hbd (bernstein.z i, bernstein.z j) p]
  have hvar1 : ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      ((p.1 : ℝ) - bernstein.z i) ^ 2 * (bernstein k i p.1 * bernstein k j p.2) =
      (p.1 : ℝ) * (1 - p.1) / k := by
    calc _ = ∑ i : Fin (k + 1), (((p.1 : ℝ) - bernstein.z i) ^ 2 * bernstein k i p.1) *
          (∑ j : Fin (k + 1), bernstein k j p.2) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (p.1 : ℝ) * (1 - p.1) / k := by simp [bernstein.probability, bernstein.variance hk0]
  have hvar2 : ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      ((p.2 : ℝ) - bernstein.z j) ^ 2 * (bernstein k i p.1 * bernstein k j p.2) =
      (p.2 : ℝ) * (1 - p.2) / k := by
    rw [Finset.sum_comm]
    calc _ = ∑ j : Fin (k + 1), (((p.2 : ℝ) - bernstein.z j) ^ 2 * bernstein k j p.2) *
          (∑ i : Fin (k + 1), bernstein k i p.1) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (p.2 : ℝ) * (1 - p.2) / k := by simp [bernstein.probability, bernstein.variance hk0]
  have hv1 : (p.1 : ℝ) * (1 - p.1) / k ≤ 1 / (k : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith [p.1.2.1, p.1.2.2]) (Nat.cast_nonneg k)
  have hv2 : (p.2 : ℝ) * (1 - p.2) / k ≤ 1 / (k : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith [p.2.2.1, p.2.2.2]) (Nat.cast_nonneg k)
  calc |∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        (F (bernstein.z i, bernstein.z j) - F p) * (bernstein k i p.1 * bernstein k j p.2)|
      ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        |(F (bernstein.z i, bernstein.z j) - F p) * (bernstein k i p.1 * bernstein k j p.2)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        (ε / 2 + M / δ ^ 2 * (((p.1 : ℝ) - bernstein.z i) ^ 2 +
            ((p.2 : ℝ) - bernstein.z j) ^ 2)) * (bernstein k i p.1 * bernstein k j p.2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = ε / 2 * (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), bernstein k i p.1 * bernstein k j p.2) +
        M / δ ^ 2 * ((∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
            ((p.1 : ℝ) - bernstein.z i) ^ 2 * (bernstein k i p.1 * bernstein k j p.2)) +
          (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
            ((p.2 : ℝ) - bernstein.z j) ^ 2 * (bernstein k i p.1 * bernstein k j p.2))) := by
        simp only [add_mul, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, mul_assoc]
    _ = ε / 2 + M / δ ^ 2 * ((p.1 : ℝ) * (1 - p.1) / k + (p.2 : ℝ) * (1 - p.2) / k) := by
        rw [h1, mul_one, hvar1, hvar2]
    _ ≤ ε / 2 + M / δ ^ 2 * (1 / (k : ℝ) + 1 / (k : ℝ)) := by gcongr
    _ = ε / 2 + 2 * M / (δ ^ 2 * (k : ℝ)) := by ring
/-- Parametric lifts along distinct coordinates commute for arbitrary continuous linear operators
on `C([0, 1], ℝ)`. -/
theorem parametricLift_comm {d : ℕ} {δ₁ δ₂ : Fin d} (h : δ₁ ≠ δ₂)
    (S T : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ)) :
    (parametricLift δ₁ S).comp (parametricLift δ₂ T) =
      (parametricLift δ₂ T).comp (parametricLift δ₁ S) := by
  ext f x
  let F : C(unitInterval × unitInterval, ℝ) :=
    ⟨fun p ↦ f (Function.update (Function.update x δ₁ p.1) δ₂ p.2),
      f.continuous.comp <| continuous_pi fun j ↦ by
        by_cases h2 : j = δ₂
        · subst h2; simpa [Function.update_self] using continuous_snd
        · by_cases h1 : j = δ₁
          · subst h1; simpa [Function.update_of_ne h2, Function.update_self] using continuous_fst
          · simpa [Function.update_of_ne h2, Function.update_of_ne h1] using continuous_const⟩
  let embed : C(unitInterval × unitInterval, ℝ) →L[ℝ] C(Fin d → unitInterval, ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun G ↦ ⟨fun y ↦ G (y δ₁, y δ₂),
          G.continuous.comp ((continuous_apply δ₁).prodMk (continuous_apply δ₂))⟩
        map_add' := fun _ _ ↦ by ext y; rfl
        map_smul' := fun _ _ ↦ by ext y; rfl }
      1 fun G ↦ by
        rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg G)]
        intro y; exact ContinuousMap.norm_coe_le_norm G (y δ₁, y δ₂)
  have hLHS_F : parametricLift δ₁ S (parametricLift δ₂ T f) x =
      parametricLift δ₁ S (parametricLift δ₂ T (embed F)) x := by
    simp only [parametricLift_apply]; congr 2; ext s
    simp only [coordSlice_apply, parametricLift_apply]; congr 2; ext t
    simp only [coordSlice_apply, embed, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousMap.coe_mk, F, Function.update_self, Function.update_of_ne h]
  have hRHS_F : parametricLift δ₂ T (parametricLift δ₁ S f) x =
      parametricLift δ₂ T (parametricLift δ₁ S (embed F)) x := by
    simp only [parametricLift_apply]; congr 2; ext t
    simp only [coordSlice_apply, parametricLift_apply]; congr 2; ext s
    simp only [coordSlice_apply, embed, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousMap.coe_mk, F, Function.update_self, Function.update_of_ne h.symm]
    exact congrArg f (Function.update_comm h.symm t s x)
  let approx : ℕ → C(unitInterval × unitInterval, ℝ) := fun m ↦
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      F (bernstein.z i, bernstein.z j) • (ContinuousMap.mk
        (fun p : unitInterval × unitInterval ↦ bernstein m i p.1 * bernstein m j p.2)
        (((bernstein m i).continuous.comp continuous_fst).mul
          ((bernstein m j).continuous.comp continuous_snd)))
  have hcomm_approx : ∀ m,
      parametricLift δ₁ S (parametricLift δ₂ T (embed (approx m))) x =
        parametricLift δ₂ T (parametricLift δ₁ S (embed (approx m))) x := fun m ↦ by
    simp only [approx, map_sum, map_smul, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; exact parametricLift_comm_separable h S T (bernstein m i) (bernstein m j) x
  have happrox := tendsto_twoVar_bernstein_eval F
  have hL := ((continuous_eval_const x).comp ((parametricLift δ₁ S).continuous.comp
    ((parametricLift δ₂ T).continuous.comp embed.continuous))).continuousAt.tendsto.comp happrox
  have hR := ((continuous_eval_const x).comp ((parametricLift δ₂ T).continuous.comp
    ((parametricLift δ₁ S).continuous.comp embed.continuous))).continuousAt.tendsto.comp happrox
  change parametricLift δ₁ S (parametricLift δ₂ T f) x =
    parametricLift δ₂ T (parametricLift δ₁ S f) x
  rw [hLHS_F, hRHS_F]; exact tendsto_nhds_unique hL (hR.congr fun m ↦ (hcomm_approx m).symm)
/-- Positivity preservation for `parametricLift`. -/
theorem parametricLift_nonneg {d : ℕ} (δ : Fin d)
    {T : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ)}
    (hT : ∀ u : C(unitInterval, ℝ), 0 ≤ u → 0 ≤ T u)
    {f : C(Fin d → unitInterval, ℝ)} (hf : 0 ≤ f) : 0 ≤ parametricLift δ T f :=
  ContinuousMap.le_def.mpr fun x ↦
    hT (coordSlice f δ x) (ContinuousMap.le_def.mpr fun _ ↦ hf _) (x δ)
/-- Constant-function preservation for `parametricLift`. -/
theorem parametricLift_one {d : ℕ} (δ : Fin d)
    {T : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ)} (hT1 : T 1 = 1) :
    parametricLift δ T 1 = 1 := by
  ext x; have hs : coordSlice (1 : C(Fin d → unitInterval, ℝ)) δ x = 1 := by ext t; rfl
  simp [hs, hT1]
/-- Markov coordinate-independence bound: if `T` is positive and fixes `1`, and `|g y| ≤ φ (y i)`
for all `y`, then for any coordinate `j ≠ i`, `|parametricLift j T g x| ≤ φ (x i)`. -/
theorem abs_parametricLift_apply_le_of_ne {d : ℕ} {i j : Fin d} (hji : j ≠ i)
    {T : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ)}
    (hTpos : ∀ u : C(unitInterval, ℝ), 0 ≤ u → 0 ≤ T u) (hT1 : T 1 = 1)
    {g : C(Fin d → unitInterval, ℝ)} {φ : unitInterval → ℝ}
    (hg : ∀ y : Fin d → unitInterval, |g y| ≤ φ (y i)) (x : Fin d → unitInterval) :
    |parametricLift j T g x| ≤ φ (x i) := by
  let c : ℝ := φ (x i)
  have hupper : coordSlice g j x ≤ c • (1 : C(unitInterval, ℝ)) :=
    ContinuousMap.le_def.mpr fun t ↦ by
      simpa [c, Function.update_of_ne hji.symm] using (abs_le.mp (hg (Function.update x j t))).2
  have hlower : (-c) • (1 : C(unitInterval, ℝ)) ≤ coordSlice g j x :=
    ContinuousMap.le_def.mpr fun t ↦ by
      simpa [c, Function.update_of_ne hji.symm] using (abs_le.mp (hg (Function.update x j t))).1
  have hTu : T (coordSlice g j x) (x j) ≤ c := by
    have hdiff := ContinuousMap.le_def.mp (hTpos _ (sub_nonneg.mpr hupper)) (x j)
    rw [map_sub, map_smul, hT1] at hdiff
    have hdiff' : 0 ≤ c - T (coordSlice g j x) (x j) := by simpa using hdiff
    linarith
  have hTl : -c ≤ T (coordSlice g j x) (x j) := by
    have hdiff := ContinuousMap.le_def.mp (hTpos _ (sub_nonneg.mpr hlower)) (x j)
    rw [map_sub, map_smul, hT1] at hdiff
    have hdiff' : 0 ≤ T (coordSlice g j x) (x j) - (-c) := by simpa using hdiff
    linarith
  rw [parametricLift_apply, abs_le]; exact ⟨hTl, hTu⟩
/-- Tensor-product composition `T_0 ⊗ ⋯ ⊗ T_{d-1}` on `C([0, 1]^d, ℝ)`. -/
noncomputable def mvParametricComp {d : ℕ}
    (T : Fin d → (C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ))) :
    C(Fin d → unitInterval, ℝ) →L[ℝ] C(Fin d → unitInterval, ℝ) :=
  (List.ofFn (fun δ : Fin d ↦ parametricLift δ (T δ))).foldr
    ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _)
/-- Definitional equation for `ContinuousMap.mvParametricComp`. -/
lemma mvParametricComp_def {d : ℕ}
    (T : Fin d → (C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ))) :
    mvParametricComp T =
      (List.ofFn (fun δ : Fin d ↦ parametricLift δ (T δ))).foldr
        ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _) := rfl
private lemma foldr_comp_comm {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (L : List (E →L[ℝ] E)) (A : E →L[ℝ] E) (hcomm : ∀ B ∈ L, A.comp B = B.comp A) :
    A.comp (L.foldr ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ E)) =
      (L.foldr ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ E)).comp A := by
  induction L with
  | nil => simp
  | cons B rest ih =>
    simp only [List.foldr_cons]
    have hAB := hcomm B (by simp); have hrest := ih fun C hC ↦ hcomm C (by simp [hC])
    calc A.comp (B.comp _) = (A.comp B).comp _ := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (B.comp A).comp _ := by rw [hAB]
      _ = B.comp (A.comp _) := ContinuousLinearMap.comp_assoc _ _ _
      _ = B.comp ((rest.foldr ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ E)).comp A) := by
          rw [hrest]
      _ = _ := (ContinuousLinearMap.comp_assoc _ _ _).symm
private lemma foldr_ofFn_comp_eq_list_finRange {d : ℕ}
    (T : Fin d → (C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ))) :
    mvParametricComp T =
      ((List.finRange d).map (fun δ ↦ parametricLift δ (T δ))).foldr
        ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _) := by
  rw [mvParametricComp_def, List.ofFn_eq_map]
private lemma foldr_map_comp_pair {d : ℕ}
    (S T : Fin d → (C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ)))
    (l : List (Fin d)) (hl : l.Nodup) :
    ((l.map (fun δ ↦ parametricLift δ (S δ))).foldr
        ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _)).comp
      ((l.map (fun δ ↦ parametricLift δ (T δ))).foldr
        ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _)) =
      (l.map (fun δ ↦ parametricLift δ ((S δ).comp (T δ)))).foldr
        ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hl; rcases hl with ⟨ha, hrest⟩
    simp only [List.map_cons, List.foldr_cons]
    let Sr := (rest.map (fun δ ↦ parametricLift δ (S δ))).foldr
      ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _)
    let Tr := (rest.map (fun δ ↦ parametricLift δ (T δ))).foldr
      ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _)
    have hcomm : (parametricLift a (T a)).comp Sr = Sr.comp (parametricLift a (T a)) :=
      foldr_comp_comm _ _ fun B hB ↦ by
        rcases List.mem_map.mp hB with ⟨δ, hδ, rfl⟩
        exact parametricLift_comm (fun (heq : a = δ) ↦ ha (heq ▸ hδ)) (T a) (S δ)
    calc ((parametricLift a (S a)).comp Sr).comp ((parametricLift a (T a)).comp Tr)
        = (parametricLift a (S a)).comp ((Sr.comp (parametricLift a (T a))).comp Tr) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (parametricLift a (S a)).comp (((parametricLift a (T a)).comp Sr).comp Tr) := by
          rw [← hcomm]
      _ = ((parametricLift a (S a)).comp (parametricLift a (T a))).comp (Sr.comp Tr) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = _ := by rw [parametricLift_comp_same, ih hrest]
/-- Tensor-product composition of identity operators is the identity operator. -/
@[simp] theorem mvParametricComp_id (d : ℕ) :
    mvParametricComp (fun _ : Fin d ↦ ContinuousLinearMap.id ℝ C(unitInterval, ℝ)) =
      ContinuousLinearMap.id ℝ C(Fin d → unitInterval, ℝ) := by
  rw [foldr_ofFn_comp_eq_list_finRange]
  have h : ∀ l : List (Fin d),
      (l.map (fun δ ↦ parametricLift δ (ContinuousLinearMap.id ℝ C(unitInterval, ℝ)))).foldr
        ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _) =
      ContinuousLinearMap.id ℝ C(Fin d → unitInterval, ℝ) := fun l ↦ by
    induction l with | nil => rfl | cons _ _ ih =>
      rw [List.map_cons, List.foldr_cons, ih, parametricLift_id, ContinuousLinearMap.comp_id]
  exact h (List.finRange d)
/-- Functoriality of tensor-product composition: `(⊗ S_δ) ∘ (⊗ T_δ) = ⊗ (S_δ ∘ T_δ)`. -/
theorem mvParametricComp_comp {d : ℕ}
    (S T : Fin d → (C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ))) :
    (mvParametricComp S).comp (mvParametricComp T) =
      mvParametricComp (fun δ ↦ (S δ).comp (T δ)) := by
  rw [foldr_ofFn_comp_eq_list_finRange, foldr_ofFn_comp_eq_list_finRange,
    foldr_ofFn_comp_eq_list_finRange]
  exact foldr_map_comp_pair S T (List.finRange d) (List.nodup_finRange d)
/-- Iterates of `mvParametricComp T` equal `mvParametricComp` of the pointwise powers. -/
theorem mvParametricComp_iterate {d : ℕ}
    (T : Fin d → (C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ))) (n : ℕ) :
    (mvParametricComp T)^[n] = ⇑(mvParametricComp (fun δ ↦ (T δ) ^ n)) := by
  induction n with
  | zero =>
    ext f x
    have h1 : (fun δ : Fin d ↦ (T δ) ^ 0) =
        fun _ : Fin d ↦ ContinuousLinearMap.id ℝ C(unitInterval, ℝ) := by ext δ g y; rfl
    rw [Function.iterate_zero, id_eq, h1, mvParametricComp_id]; rfl
  | succ n ih =>
    ext f x; rw [Function.iterate_succ_apply', ih]
    have hcomp := congrArg (fun L ↦ L f x) (mvParametricComp_comp T (fun δ ↦ (T δ) ^ n))
    have hfam : (fun δ : Fin d ↦ (T δ).comp ((T δ) ^ n)) = fun δ ↦ (T δ) ^ (n + 1) :=
      funext fun δ ↦ by rw [pow_succ', ContinuousLinearMap.mul_def]
    simpa [hfam] using hcomp
/-- Factoring out a single coordinate factor `δ` from `mvParametricComp (Function.update T δ A)`. -/
theorem mvParametricComp_update_split {d : ℕ}
    (T : Fin d → (C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ))) (δ : Fin d)
    (A : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ)) :
    mvParametricComp (Function.update T δ A) =
      (mvParametricComp (Function.update T δ (ContinuousLinearMap.id ℝ _))).comp
        (parametricLift δ A) := by
  let U := Function.update (fun _ : Fin d ↦ ContinuousLinearMap.id ℝ C(unitInterval, ℝ)) δ A
  have hU : mvParametricComp U = parametricLift δ A := by
    rw [foldr_ofFn_comp_eq_list_finRange]
    have haux : ∀ l : List (Fin d), l.Nodup →
        (l.map (fun j ↦ parametricLift j (U j))).foldr
          ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _) =
        if δ ∈ l then parametricLift δ A else ContinuousLinearMap.id ℝ _ := fun l hl ↦ by
      induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, List.foldr_cons, ih hl.2, List.mem_cons]
        by_cases ha : a = δ
        · subst ha; have hnot : a ∉ rest := hl.1; simp [U, hnot]
        · have hUa : U a = ContinuousLinearMap.id ℝ _ := Function.update_of_ne ha _ _
          simp [hUa, Ne.symm ha, parametricLift_id]
    simpa [List.mem_finRange] using haux (List.finRange d) (List.nodup_finRange d)
  rw [← hU, mvParametricComp_comp]
  congr 1; ext j f x; by_cases hj : j = δ <;> simp [U, hj, Function.update_of_ne]
/-- Markov coordinate-independence bound for `mvParametricComp` with coordinate `δ` set to `id`. -/
theorem abs_mvParametricComp_update_id_le {d : ℕ}
    {T : Fin d → (C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ))} {δ : Fin d}
    (hT : ∀ j ≠ δ, (∀ u : C(unitInterval, ℝ), 0 ≤ u → 0 ≤ T j u) ∧ T j 1 = 1)
    {g : C(Fin d → unitInterval, ℝ)} {φ : unitInterval → ℝ}
    (hg : ∀ y : Fin d → unitInterval, |g y| ≤ φ (y δ)) (x : Fin d → unitInterval) :
    |mvParametricComp (Function.update T δ (ContinuousLinearMap.id ℝ _)) g x| ≤ φ (x δ) := by
  rw [foldr_ofFn_comp_eq_list_finRange]
  have haux : ∀ l : List (Fin d), ∀ h : C(Fin d → unitInterval, ℝ), (∀ y, |h y| ≤ φ (y δ)) →
      ∀ y, |((l.map (fun j ↦ parametricLift j
        (Function.update T δ (ContinuousLinearMap.id ℝ _) j))).foldr
          ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _)) h y| ≤ φ (y δ) := by
    intro l; induction l with
    | nil => intro h hh y; simpa using hh y
    | cons a rest ih =>
      intro h hh y; simp only [List.map_cons, List.foldr_cons, ContinuousLinearMap.comp_apply]
      by_cases ha : a = δ
      · subst ha; simpa [parametricLift_id] using ih h hh y
      · rw [Function.update_of_ne ha]
        exact abs_parametricLift_apply_le_of_ne ha (hT a ha).1 (hT a ha).2 (ih h hh) y
  exact haux (List.finRange d) g hg x
private lemma foldr_sub_foldr_telescope {d : ℕ}
    (S P : Fin d → (C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ))) :
    ∀ (l : List (Fin d)), l.Pairwise (· < ·) →
      (l.map (fun j ↦ parametricLift j (S j))).foldr
          ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _) -
        (l.map (fun j ↦ parametricLift j (P j))).foldr
          ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _) =
      (l.map (fun δ ↦
        (l.map (fun j ↦ parametricLift j
          (if j < δ then P j else if j = δ then S δ - P δ else S j))).foldr
          ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _))).sum := by
  intro l hl; induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at hl; rcases hl with ⟨ha_lt, hrest_pw⟩
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    let Sa := parametricLift a (S a); let Pa := parametricLift a (P a)
    let Sr := (rest.map (fun j ↦ parametricLift j (S j))).foldr
      ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _)
    let Pr := (rest.map (fun j ↦ parametricLift j (P j))).foldr
      ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _)
    have hsplit : Sa.comp Sr - Pa.comp Pr = (Sa - Pa).comp Sr + Pa.comp (Sr - Pr) := by
      ext f x; simp
    have hfirst : (Sa - Pa).comp Sr =
        (parametricLift a (if a < a then P a else if a = a then S a - P a else S a)).comp
          ((rest.map (fun j ↦ parametricLift j
            (if j < a then P j else if j = a then S a - P a else S j))).foldr
            ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _)) := by
      have hsub : Sa - Pa = parametricLift a (S a - P a) := by ext f x; simp [Sa, Pa]
      have hrest : rest.map (fun j ↦ parametricLift j
            (if j < a then P j else if j = a then S a - P a else S j)) =
          rest.map (fun j ↦ parametricLift j (S j)) :=
        List.map_congr_left fun j hj ↦ by
          have hlt := ha_lt j hj; simp [not_lt_of_gt hlt, ne_of_gt hlt]
      simp [hsub, Sr, hrest]
    have htail : Pa.comp (Sr - Pr) =
        (rest.map (fun δ ↦
          (parametricLift a (if a < δ then P a else if a = δ then S δ - P δ else S a)).comp
            ((rest.map (fun j ↦ parametricLift j
              (if j < δ then P j else if j = δ then S δ - P δ else S j))).foldr
              ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _)))).sum := by
      rw [ih hrest_pw]
      have hcs : ∀ (L : List (C(Fin d → unitInterval, ℝ) →L[ℝ] C(Fin d → unitInterval, ℝ))),
          Pa.comp L.sum = (L.map (fun B ↦ Pa.comp B)).sum := fun L ↦ by
        induction L with | nil => simp | cons _ _ ihB => simp [ContinuousLinearMap.comp_add, ihB]
      rw [hcs, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun δ hδ ↦ by simp [ha_lt δ hδ, Pa])
    have h1eq : (if a < a then P a else if a = a then S a - P a else S a) =
        (if a < a then P a else if True then S a - P a else S a) := by simp
    change Sa.comp Sr - Pa.comp Pr = _; rw [hsplit, hfirst, htail, h1eq]
private lemma perm_finRange_univ_toList (d : ℕ) :
    (List.finRange d).Perm (Finset.univ : Finset (Fin d)).toList :=
  (List.perm_ext_iff_of_nodup (List.nodup_finRange d) (Finset.nodup_toList _)).mpr fun δ ↦ by
    simp [List.mem_finRange]
/-- Telescoping difference identity for `mvParametricComp`:
`⊗ S - ⊗ P = ∑ δ, ⊗_{j < δ} P_j ⊗ (S_δ - P_δ) ⊗_{j > δ} S_j`. -/
theorem mvParametricComp_sub_mvParametricComp {d : ℕ}
    (S P : Fin d → (C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ))) :
    mvParametricComp S - mvParametricComp P =
      ∑ δ : Fin d, mvParametricComp
        (fun j ↦ if j < δ then P j else if j = δ then S δ - P δ else S j) := by
  have hpw : (List.finRange d).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simpa [List.getElem_finRange] using hij
  rw [foldr_ofFn_comp_eq_list_finRange, foldr_ofFn_comp_eq_list_finRange,
    foldr_sub_foldr_telescope S P (List.finRange d) hpw]
  have hsum : ∀ (F : Fin d → (C(Fin d → unitInterval, ℝ) →L[ℝ] C(Fin d → unitInterval, ℝ))),
      ((List.finRange d).map F).sum = ∑ δ : Fin d, F δ := fun F ↦ by
    rw [((perm_finRange_univ_toList d).map F).sum_eq, Finset.sum_map_toList]
  rw [hsum]; exact Finset.sum_congr rfl fun δ _ ↦ (foldr_ofFn_comp_eq_list_finRange _).symm
end ParametricExtensions

section MultivariateBernstein
/-- The `d`-variate tensor-product Bernstein operator `B_{l_0} ⊗ ⋯ ⊗ B_{l_{d-1}}`. -/
noncomputable def mvBernsteinOp {d : ℕ} (l : Fin d → ℕ) :
    C(Fin d → unitInterval, ℝ) →L[ℝ] C(Fin d → unitInterval, ℝ) :=
  mvParametricComp (fun δ ↦ bernsteinCLM (l δ))
/-- Definitional equation for `ContinuousMap.mvBernsteinOp`. -/
lemma mvBernsteinOp_def {d : ℕ} (l : Fin d → ℕ) :
    mvBernsteinOp l = mvParametricComp (fun δ ↦ bernsteinCLM (l δ)) := rfl
/-- The `d`-variate tensor-product iterated Bernstein operator `B_{l_0}^{n_0} ⊗ ⋯`. -/
noncomputable def mvBernsteinIterOp {d : ℕ} (l n : Fin d → ℕ) :
    C(Fin d → unitInterval, ℝ) →L[ℝ] C(Fin d → unitInterval, ℝ) :=
  mvParametricComp (fun δ ↦ (bernsteinCLM (l δ)) ^ (n δ))
/-- Definitional equation for `ContinuousMap.mvBernsteinIterOp`. -/
lemma mvBernsteinIterOp_def {d : ℕ} (l n : Fin d → ℕ) :
    mvBernsteinIterOp l n = mvParametricComp (fun δ ↦ (bernsteinCLM (l δ)) ^ (n δ)) := rfl
private lemma foldr_bernstein_apply {d : ℕ} (l : Fin d → ℕ) :
    ∀ (s : List (Fin d)), s.Nodup →
      ∀ (f : C(Fin d → unitInterval, ℝ)) (x : Fin d → unitInterval),
        ((s.map (fun δ ↦ parametricLift δ (bernsteinCLM (l δ)))).foldr
            ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _)) f x =
          ∑ i ∈ Finset.univ.filter (fun i : (δ : Fin d) → Fin (l δ + 1) ↦ ∀ δ ∉ s, i δ = 0),
            f (fun δ ↦ if δ ∈ s then bernstein.z (i δ) else x δ) *
              (s.map (fun δ ↦ bernstein (l δ) (i δ) (x δ))).prod := by
  intro s hs; induction s with
  | nil =>
    intro f x
    have hfilt : Finset.univ.filter (fun i : (δ : Fin d) → Fin (l δ + 1) ↦
        ∀ δ ∉ ([] : List (Fin d)), i δ = 0) = {fun _ ↦ 0} := by ext i; simp [funext_iff]
    rw [hfilt]; simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hs; rcases hs with ⟨ha_not, hrest⟩; intro f x
    simp only [List.map_cons, List.foldr_cons, ContinuousLinearMap.comp_apply,
      parametricLift_apply, bernsteinCLM_apply]
    have hinner : ∀ k : Fin (l a + 1),
        coordSlice (((rest.map (fun δ ↦ parametricLift δ (bernsteinCLM (l δ)))).foldr
          ContinuousLinearMap.comp (ContinuousLinearMap.id ℝ _)) f) a x (bernstein.z k) =
        ∑ i ∈ Finset.univ.filter (fun i : (δ : Fin d) → Fin (l δ + 1) ↦
              ∀ δ ∉ rest, i δ = 0),
          f (fun δ ↦ if δ ∈ rest then bernstein.z (i δ)
            else Function.update x a (bernstein.z k) δ) *
            (rest.map (fun δ ↦ bernstein (l δ) (i δ)
              (Function.update x a (bernstein.z k) δ))).prod :=
      fun k ↦ ih hrest f (Function.update x a (bernstein.z k))
    simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ Function.update p.1 a p.2) ?_ ?_ ?_ ?_
    · intro p hp
      have hp1' := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun δ hδ ↦ ?_⟩
      rw [Function.update_of_ne (fun h ↦ hδ (by simp [h]))]
      exact hp1' δ fun h ↦ hδ (by simp [h])
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1' := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
      have h2' := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
      refine Prod.ext (funext fun δ ↦ ?_) (by simpa using congrFun heq a)
      by_cases hδ : δ = a
      · rw [hδ, h1' a ha_not, h2' a ha_not]
      · simpa [Function.update_of_ne hδ] using congrFun heq δ
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      refine ⟨(Function.update j a 0, j a), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun δ hδ ↦ ?_⟩, Finset.mem_univ _⟩, ?_⟩
      · dsimp only; by_cases hδa : δ = a
        · rw [hδa, Function.update_self]
        · rw [Function.update_of_ne hδa]; exact hj' δ (by simp [hδa, hδ])
      · funext δ; by_cases hδa : δ = a
        · rw [hδa, Function.update_self]
        · simp [Function.update_of_ne hδa]
    · intro p _
      have hfun : (fun δ ↦ if δ ∈ rest then bernstein.z (p.1 δ)
          else Function.update x a (bernstein.z p.2) δ) =
          (fun δ ↦ if δ ∈ a :: rest then bernstein.z (Function.update p.1 a p.2 δ) else x δ) := by
        funext δ; by_cases hδa : δ = a
        · rw [hδa]; simp [ha_not]
        · by_cases hδr : δ ∈ rest <;> simp [hδa, hδr]
      have hprod : rest.map (fun δ ↦ bernstein (l δ) (p.1 δ)
          (Function.update x a (bernstein.z p.2) δ)) =
          rest.map (fun δ ↦ bernstein (l δ) (Function.update p.1 a p.2 δ) (x δ)) :=
        List.map_congr_left fun δ hδ ↦ by
          simp [Function.update_of_ne (fun h : δ = a ↦ ha_not (h ▸ hδ))]
      rw [hfun, hprod, List.prod_cons, Function.update_self]; ring
/-- Explicit product-sum evaluation of `mvBernsteinOp l f x`. -/
theorem mvBernsteinOp_apply_eq_sum_prod {d : ℕ} (l : Fin d → ℕ)
    (f : C(Fin d → unitInterval, ℝ)) (x : Fin d → unitInterval) :
    mvBernsteinOp l f x =
      ∑ i : (δ : Fin d) → Fin (l δ + 1),
        f (fun δ ↦ bernstein.z (i δ)) * ∏ δ : Fin d, bernstein (l δ) (i δ) (x δ) := by
  rw [mvBernsteinOp_def, foldr_ofFn_comp_eq_list_finRange,
    foldr_bernstein_apply l (List.finRange d) (List.nodup_finRange d) f x]
  have hfilt : Finset.univ.filter (fun i : (δ : Fin d) → Fin (l δ + 1) ↦
      ∀ δ ∉ List.finRange d, i δ = 0) = Finset.univ := by ext i; simp [List.mem_finRange]
  rw [hfilt]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [List.mem_finRange, ↓reduceIte]
  rw [((perm_finRange_univ_toList d).map (fun δ ↦ bernstein (l δ) (i δ) (x δ))).prod_eq,
    Finset.prod_map_toList]
/-- Explicit grid-sum evaluation of `mvBernsteinOp l f x` via `Polynomial.mvBernsteinBasis`. -/
theorem mvBernsteinOp_apply_eq_sum {d : ℕ} (l : Fin d → ℕ)
    (f : C(Fin d → unitInterval, ℝ)) (x : Fin d → unitInterval) :
    mvBernsteinOp l f x =
      ∑ i : (δ : Fin d) → Fin (l δ + 1),
        f (fun δ ↦ bernstein.z (i δ)) * Polynomial.mvBernsteinBasis l i (fun δ ↦ (x δ : ℝ)) := by
  rw [mvBernsteinOp_apply_eq_sum_prod]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; rw [Polynomial.mvBernsteinBasis_def]
  exact Finset.prod_congr rfl fun δ _ ↦ bernstein_apply (l δ) (i δ) (x δ)
/-- Iterating `mvBernsteinOp l` `n` times equals `mvBernsteinIterOp l (fun _ ↦ n)`. -/
theorem mvBernsteinOp_iterate_eq_mvBernsteinIterOp {d : ℕ} (l : Fin d → ℕ) (n : ℕ) :
    (mvBernsteinOp l)^[n] = ⇑(mvBernsteinIterOp l (fun _ ↦ n)) :=
  mvParametricComp_iterate (fun δ ↦ bernsteinCLM (l δ)) n
/-- Range polynomial theorem: `mvBernsteinOp l f` agrees with a multivariate polynomial of
total degree `≤ ∑ δ, l δ` and partial degrees `degreeOf δ ≤ l δ`. -/
theorem exists_mvPolynomial_totalDegree_le_mvBernsteinOp {d : ℕ} (l : Fin d → ℕ)
    (f : C(Fin d → unitInterval, ℝ)) :
    ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ ∑ δ : Fin d, l δ ∧
      (∀ δ : Fin d, P.degreeOf δ ≤ l δ) ∧
      ∀ x : Fin d → unitInterval,
        MvPolynomial.eval (fun δ ↦ (x δ : ℝ)) P = mvBernsteinOp l f x := by
  let b : (δ : Fin d) → Fin (l δ + 1) → MvPolynomial (Fin d) ℝ := fun δ k ↦
    MvPolynomial.C ((l δ).choose (k : ℕ) : ℝ) *
      (MvPolynomial.X δ) ^ (k : ℕ) * (1 - MvPolynomial.X δ) ^ (l δ - (k : ℕ))
  let P : MvPolynomial (Fin d) ℝ := ∑ i : (δ : Fin d) → Fin (l δ + 1),
    MvPolynomial.C (f (fun δ ↦ bernstein.z (i δ))) * ∏ δ : Fin d, b δ (i δ)
  have h1X_eq : ∀ δ : Fin d, (1 - MvPolynomial.X δ : MvPolynomial (Fin d) ℝ) =
      1 + MvPolynomial.C (-1 : ℝ) * MvPolynomial.X δ := fun δ ↦ by simp [sub_eq_add_neg]
  have hb_tot : ∀ (δ : Fin d) (k : Fin (l δ + 1)), (b δ k).totalDegree ≤ l δ := fun δ k ↦ by
    have hk : (k : ℕ) ≤ l δ := Nat.lt_succ_iff.mp k.isLt
    have h1X : (1 - MvPolynomial.X δ : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by
      rw [h1X_eq]; exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])))
    calc (b δ k).totalDegree
        ≤ (MvPolynomial.C ((l δ).choose (k : ℕ) : ℝ) * (MvPolynomial.X δ) ^ (k : ℕ)).totalDegree +
            ((1 - MvPolynomial.X δ : MvPolynomial (Fin d) ℝ) ^ (l δ - (k : ℕ))).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ (0 + (k : ℕ)) + (l δ - (k : ℕ)) * 1 := add_le_add
          ((MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow]))
          ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h1X))
      _ = l δ := by omega
  have hb_deg_self : ∀ (δ : Fin d) (k : Fin (l δ + 1)), (b δ k).degreeOf δ ≤ l δ := fun δ k ↦ by
    have hk : (k : ℕ) ≤ l δ := Nat.lt_succ_iff.mp k.isLt
    have h1X : (1 - MvPolynomial.X δ : MvPolynomial (Fin d) ℝ).degreeOf δ ≤ 1 := by
      rw [h1X_eq]; exact (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (by simp)
        ((MvPolynomial.degreeOf_C_mul_le _ _ _).trans (by rw [MvPolynomial.degreeOf_X_self])))
    calc (b δ k).degreeOf δ
        ≤ (MvPolynomial.C ((l δ).choose (k : ℕ) : ℝ) * (MvPolynomial.X δ) ^ (k : ℕ)).degreeOf δ +
            ((1 - MvPolynomial.X δ : MvPolynomial (Fin d) ℝ) ^ (l δ - (k : ℕ))).degreeOf δ :=
          MvPolynomial.degreeOf_mul_le _ _ _
      _ ≤ (k : ℕ) + (l δ - (k : ℕ)) * 1 := add_le_add
          ((MvPolynomial.degreeOf_C_mul_le _ _ _).trans
            (by rw [MvPolynomial.degreeOf_X_self_pow]))
          ((MvPolynomial.degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ h1X))
      _ = l δ := by omega
  have hb_deg_ne : ∀ {δ γ : Fin d}, γ ≠ δ → ∀ (k : Fin (l δ + 1)), (b δ k).degreeOf γ = 0 := by
    intro δ γ hne k
    have h1X : (1 - MvPolynomial.X δ : MvPolynomial (Fin d) ℝ).degreeOf γ = 0 :=
      Nat.eq_zero_of_le_zero <| by
        rw [h1X_eq]; exact (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (by simp)
          ((MvPolynomial.degreeOf_C_mul_le _ _ _).trans
            (by rw [MvPolynomial.degreeOf_X_of_ne hne])))
    exact Nat.eq_zero_of_le_zero <|
      calc (b δ k).degreeOf γ
          ≤ (MvPolynomial.C ((l δ).choose (k : ℕ) : ℝ) * (MvPolynomial.X δ) ^ (k : ℕ)).degreeOf γ +
              ((1 - MvPolynomial.X δ : MvPolynomial (Fin d) ℝ) ^ (l δ - (k : ℕ))).degreeOf γ :=
            MvPolynomial.degreeOf_mul_le _ _ _
        _ ≤ ((MvPolynomial.X δ) ^ (k : ℕ)).degreeOf γ +
              (l δ - (k : ℕ)) * (1 - MvPolynomial.X δ : MvPolynomial (Fin d) ℝ).degreeOf γ :=
            add_le_add (MvPolynomial.degreeOf_C_mul_le _ _ _) (MvPolynomial.degreeOf_pow_le _ _ _)
        _ = 0 := by rw [MvPolynomial.degreeOf_X_pow_of_ne _ hne, h1X]; simp
  refine ⟨P, ?_, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_finsetProd _ _).trans
      (Finset.sum_le_sum fun δ _ ↦ hb_tot δ (i δ))
  · intro γ
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ((MvPolynomial.degreeOf_prod_le _ _ _).trans
      ?_)
    calc ∑ δ : Fin d, (b δ (i δ)).degreeOf γ = (b γ (i γ)).degreeOf γ :=
          Finset.sum_eq_single γ (fun δ _ hne ↦ hb_deg_ne hne.symm (i δ))
            (fun h ↦ absurd (Finset.mem_univ γ) h)
      _ ≤ l γ := hb_deg_self γ (i γ)
  · intro x; rw [mvBernsteinOp_apply_eq_sum]
    simp only [P, map_sum, map_mul, map_prod, MvPolynomial.eval_C, Polynomial.mvBernsteinBasis_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; exact Finset.prod_congr rfl fun δ _ ↦ by simp [b]
/-- The set of `2 ^ d` vertices `{0, 1}^d` of the unit hypercube `[0, 1]^d`. -/
noncomputable def cubeVertices (d : ℕ) : Finset (Fin d → unitInterval) :=
  Fintype.piFinset (fun _ : Fin d ↦ ({0, 1} : Finset unitInterval))
/-- Definitional equation for `ContinuousMap.cubeVertices`. -/
lemma cubeVertices_def (d : ℕ) :
    cubeVertices d = Fintype.piFinset (fun _ : Fin d ↦ ({0, 1} : Finset unitInterval)) := rfl
/-- Membership characterization for `ContinuousMap.cubeVertices`. -/
@[simp, grind =] theorem mem_cubeVertices_iff {d : ℕ} {v : Fin d → unitInterval} :
    v ∈ cubeVertices d ↔ ∀ δ : Fin d, v δ = 0 ∨ v δ = 1 := by simp [cubeVertices_def]
/-- The `d`-dimensional unit hypercube has exactly `2 ^ d` vertices. -/
@[simp] theorem card_cubeVertices (d : ℕ) : (cubeVertices d).card = 2 ^ d := by
  rw [cubeVertices_def, Fintype.card_piFinset]
  have hne : (0 : unitInterval) ≠ 1 := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
  simp [Finset.card_pair hne]
/-- The limiting multiaffine tensor-product operator `L = B_1 ⊗ ⋯ ⊗ B_1` on `C([0, 1]^d, ℝ)`. -/
noncomputable def mvLimitOp (d : ℕ) :
    C(Fin d → unitInterval, ℝ) →L[ℝ] C(Fin d → unitInterval, ℝ) :=
  mvBernsteinOp (fun _ : Fin d ↦ 1)
/-- Definitional equation for `ContinuousMap.mvLimitOp`. -/
lemma mvLimitOp_def (d : ℕ) : mvLimitOp d = mvBernsteinOp (fun _ : Fin d ↦ 1) := rfl
/-- Vertex-sum representation of `mvLimitOp d`. -/
theorem mvLimitOp_apply_eq_sum_cubeVertices {d : ℕ} (f : C(Fin d → unitInterval, ℝ))
    (x : Fin d → unitInterval) :
    mvLimitOp d f x =
      ∑ ε ∈ cubeVertices d, f ε *
        ∏ δ : Fin d, (if ε δ = 0 then 1 - (x δ : ℝ) else (x δ : ℝ)) := by
  have hz1 : bernstein.z (1 : Fin 2) = 1 := bernstein.z_last one_ne_zero
  have h01 : (0 : unitInterval) ≠ 1 := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  rw [mvLimitOp_def, mvBernsteinOp_apply_eq_sum_prod]
  refine Finset.sum_bij (fun i _ ↦ fun δ ↦ bernstein.z (i δ)) ?_ ?_ ?_ ?_
  · intro i _; rw [mem_cubeVertices_iff]; intro δ
    rcases hfin2 (i δ) with h0 | h1
    · left; rw [h0, bernstein.z_zero]
    · right; rw [h1, hz1]
  · intro i₁ _ i₂ _ heq; funext δ; have hδ := congrFun heq δ
    rcases hfin2 (i₁ δ) with h1 | h1 <;> rcases hfin2 (i₂ δ) with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2, bernstein.z_zero, hz1] at hδ; exact absurd hδ h01
    · rw [h1, h2, bernstein.z_zero, hz1] at hδ; exact absurd hδ.symm h01
    · rw [h1, h2]
  · intro ε hε; rw [mem_cubeVertices_iff] at hε
    refine ⟨fun δ ↦ if ε δ = 0 then 0 else 1, Finset.mem_univ _, funext fun δ ↦ ?_⟩
    rcases hε δ with h0 | h1
    · simp [h0, bernstein.z_zero]
    · simp [h1, h01.symm, hz1]
  · intro i _; congr 1; refine Finset.prod_congr rfl fun δ _ ↦ ?_
    rcases hfin2 (i δ) with h0 | h1
    · have hi0 : bernstein.z (i δ) = 0 := by rw [h0, bernstein.z_zero]
      rw [h0]; simp [hi0, bernstein_apply]
    · have hi1 : bernstein.z (i δ) ≠ 0 := by rw [h1, hz1]; exact h01.symm
      rw [h1]; simp [hi1, bernstein_apply]
/-- Positive multi-iterates of `B_1 ⊗ ⋯ ⊗ B_1` coincide with `mvLimitOp d`. -/
theorem mvBernsteinIterOp_ones {d : ℕ} {n : Fin d → ℕ} (hn : ∀ δ, 1 ≤ n δ) :
    mvBernsteinIterOp (fun _ : Fin d ↦ 1) n = mvLimitOp d := by
  rw [mvBernsteinIterOp_def, mvLimitOp_def, mvBernsteinOp_def]
  congr 1; funext δ; ext f x
  have hpow := congrFun (FunLike.coe_pow_eq_iterate (bernsteinCLM 1) (n δ)) f
  rw [hpow, bernsteinCLM_one_iterate (hn δ)]
end MultivariateBernstein

end Papers.arxiv_2402_16485
