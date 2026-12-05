module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. M. Anguas, D. Barrios Rolanía, "New
   tools for the study of Bochner differential operators", arXiv:2410.07449 (v1),
   https://arxiv.org/abs/2410.07449. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre
public import Papers.arxiv_2410_07449.DirectProblem

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classical Orthogonal Polynomial Bochner Operators (Remark 1 Examples)

This module instantiates the general order-$2$ eigenvalue formula from
`Papers.arxiv_2410_07449.DirectProblem` on the three classical orthogonal polynomial families
discussed in Remark 1 of the paper: Jacobi, Laguerre, and Hermite polynomials.

## Main declarations

* `Papers.arxiv_2410_07449.jacobiBochnerOp`, `monicJacobiPoly`,
  `isEigenpolynomialSeq_jacobiBochnerOp`, `jacobi_eigenvalue_order_two`.
* `Papers.arxiv_2410_07449.laguerreBochnerOp`, `monicLaguerrePoly`,
  `isEigenpolynomialSeq_laguerreBochnerOp`, `laguerre_eigenvalue_order_two`.
* `Papers.arxiv_2410_07449.hermiteBochnerOp`, `monicHermitePoly`,
  `isEigenpolynomialSeq_hermiteBochnerOp`, `hermite_eigenvalue_order_two`.

## Source correspondence

* Remark 1 (`\label{eq-lambda2}` Jacobi, Laguerre, Hermite examples):
  `jacobiBochnerOp`, `laguerreBochnerOp`, `hermiteBochnerOp` and their eigenvalue verifications.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_07449

open scoped Nat Polynomial

namespace Polynomial

export PaperLib.Polynomial (laguerre natDegree_map_laguerre coeff_map_laguerre map_laguerre_ode)

/-- Physicists' Hermite polynomial $H_n(X) \in \mathbb{Z}[X]$, defined recursively by
$H_0 = 1$ and $H_{n+1} = 2 X H_n - H_n'$. -/
noncomputable def physicistsHermite : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => 2 * _root_.Polynomial.X * physicistsHermite n - (physicistsHermite n).derivative

private lemma physicistsHermite_deg_and_coeff (n : ℕ) :
    (physicistsHermite n).natDegree ≤ n ∧ (physicistsHermite n).coeff n = 2 ^ n := by
  induction n with
  | zero => simp [physicistsHermite]
  | succ n ih =>
    have hX : (2 * _root_.Polynomial.X * physicistsHermite n).natDegree ≤ n + 1 := by
      rw [show (2 : ℤ[X]) * _root_.Polynomial.X * physicistsHermite n =
          _root_.Polynomial.C 2 * (_root_.Polynomial.X * physicistsHermite n) by
        simp [mul_assoc]]
      exact (_root_.Polynomial.natDegree_C_mul_le _ _).trans
        (_root_.Polynomial.natDegree_mul_le.trans
          (by have := _root_.Polynomial.natDegree_X_le (R := ℤ); omega))
    have hd : (physicistsHermite n).derivative.natDegree ≤ n + 1 :=
      (_root_.Polynomial.natDegree_derivative_le _).trans (by omega)
    refine ⟨(_root_.Polynomial.natDegree_sub_le _ _).trans (max_le hX hd), ?_⟩
    rw [physicistsHermite, _root_.Polynomial.coeff_sub,
      show (2 : ℤ[X]) * _root_.Polynomial.X * physicistsHermite n =
        _root_.Polynomial.C 2 * (_root_.Polynomial.X * physicistsHermite n) by simp [mul_assoc],
      _root_.Polynomial.coeff_C_mul, _root_.Polynomial.coeff_X_mul,
      _root_.Polynomial.coeff_derivative,
      _root_.Polynomial.coeff_eq_zero_of_natDegree_lt
        (by omega : (physicistsHermite n).natDegree < n + 1 + 1),
      zero_mul, sub_zero, ih.2, pow_succ']

private lemma coeff_physicistsHermite_self (n : ℕ) :
    (physicistsHermite n).coeff n = 2 ^ n :=
  (physicistsHermite_deg_and_coeff n).2

private lemma natDegree_map_physicistsHermite {R : Type*} [Ring R] {n : ℕ} (h2 : (2 : R) ^ n ≠ 0) :
    ((physicistsHermite n).map (Int.castRingHom R)).natDegree = n := by
  refine le_antisymm
    (_root_.Polynomial.natDegree_map_le.trans (physicistsHermite_deg_and_coeff n).1)
    (_root_.Polynomial.le_natDegree_of_ne_zero ?_)
  rw [_root_.Polynomial.coeff_map, coeff_physicistsHermite_self]
  simpa using h2

private lemma derivative_physicistsHermite_succ (n : ℕ) :
    (physicistsHermite (n + 1)).derivative = ((2 : ℤ) * (n + 1 : ℕ)) • physicistsHermite n := by
  induction n with
  | zero =>
    simp [physicistsHermite]
  | succ n ih =>
    rw [physicistsHermite, _root_.Polynomial.derivative_sub, _root_.Polynomial.derivative_mul,
      _root_.Polynomial.derivative_mul, _root_.Polynomial.derivative_ofNat, zero_mul, zero_add,
      _root_.Polynomial.derivative_X, mul_one, ih, map_zsmul]
    simp only [zsmul_eq_mul]
    push_cast
    conv_rhs => rw [physicistsHermite]
    conv_lhs => lhs; lhs; rw [physicistsHermite]
    ring

private lemma physicistsHermite_ode (n : ℕ) :
    _root_.Polynomial.derivative^[2] (physicistsHermite n) -
      2 * _root_.Polynomial.X * (physicistsHermite n).derivative +
      ((2 : ℤ) * (n : ℤ)) • physicistsHermite n = 0 := by
  cases n with
  | zero => simp [physicistsHermite]
  | succ n =>
    rw [Function.iterate_succ_apply', Function.iterate_one, derivative_physicistsHermite_succ,
      map_zsmul]
    simp only [zsmul_eq_mul]
    push_cast
    conv_lhs => rhs; rw [physicistsHermite]
    ring

end Polynomial

section ClassicalExamples

/-- The order-`2` Jacobi Bochner differential operator
$(1 - X^2) \partial_X^2 + (\beta - \alpha - (\alpha + \beta + 2) X) \partial_X$. -/
noncomputable def jacobiBochnerOp (R : Type*) [CommRing R] (α β : R) : BochnerOperator R 2 where
  coeffPoly
    | 1 => Polynomial.C (β - α) - Polynomial.C (α + β + 2) * Polynomial.X
    | 2 => 1 - Polynomial.X ^ 2
    | _ => 0
  degree_coeffPoly_le i := by
    rcases i with _ | _ | _ | k
    · simp
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X_le])))
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        (Polynomial.natDegree_X_pow_le 2))
    · simp
  coeffPoly_eq_zero_of_gt i hi := by rcases i with _ | _ | _ | k <;> simp at hi ⊢

/-- Coefficient polynomials of `jacobiBochnerOp`. -/
@[simp, grind =]
theorem jacobiBochnerOp_coeffPoly {R : Type*} [CommRing R] (α β : R) (i : ℕ) :
    (jacobiBochnerOp R α β).coeffPoly i =
      match i with
      | 1 => Polynomial.C (β - α) - Polynomial.C (α + β + 2) * Polynomial.X
      | 2 => 1 - Polynomial.X ^ 2
      | _ => 0 := rfl

/-- `jacobiBochnerOp` is normalized ($a_0 = 0$). -/
theorem isNormalized_jacobiBochnerOp {R : Type*} [CommRing R] (α β : R) :
    (jacobiBochnerOp R α β).IsNormalized := by simp [BochnerOperator.isNormalized_iff]

/-- Monic rescaled Jacobi polynomial over a characteristic-zero field `K`. -/
noncomputable def monicJacobiPoly (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ) : K[X] :=
  Polynomial.C ((Polynomial.jacobiPoly K α β n).coeff n)⁻¹ * Polynomial.jacobiPoly K α β n

/-- Definitional formula for `monicJacobiPoly`. -/
theorem monicJacobiPoly_def (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ) :
    monicJacobiPoly K α β n =
      Polynomial.C ((Polynomial.jacobiPoly K α β n).coeff n)⁻¹ *
        Polynomial.jacobiPoly K α β n := rfl

/-- Under $\alpha + \beta + 2 + m \neq 0$, `monicJacobiPoly K α β` is monic degree-graded. -/
theorem isMonicDegSeq_monicJacobiPoly (K : Type*) [Field K] [CharZero K] (α β : K)
    (hreg : ∀ m : ℕ, α + β + 2 + (m : K) ≠ 0) : IsMonicDegSeq (monicJacobiPoly K α β) := by
  intro n
  have hreg_n : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0 := fun k hk => by
    have heq : (k : K) + n + α + β + 1 = α + β + 2 + ((k + n - 1 : ℕ) : K) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    exact heq ▸ hreg (k + n - 1)
  have hne := Polynomial.coeff_jacobiPoly_self_ne_zero α β n hreg_n
  have hdeg := Polynomial.natDegree_jacobiPoly α β n hreg_n
  have hnat : (monicJacobiPoly K α β n).natDegree = n := by
    rw [monicJacobiPoly_def, Polynomial.natDegree_C_mul (inv_ne_zero hne), hdeg]
  have hcn : (monicJacobiPoly K α β n).coeff n = 1 := by
    rw [monicJacobiPoly_def, Polynomial.coeff_C_mul, inv_mul_cancel₀ hne]
  exact ⟨by simp only [Polynomial.Monic, Polynomial.leadingCoeff, hnat, hcn], hnat⟩

/-- `monicJacobiPoly K α β` is an eigenpolynomial sequence of `jacobiBochnerOp K α β` with
eigenvalues $\mu_n = -n(n + 1 + \alpha + \beta)$. -/
theorem isEigenpolynomialSeq_jacobiBochnerOp (K : Type*) [Field K] [CharZero K] (α β : K)
    (hreg : ∀ m : ℕ, α + β + 2 + (m : K) ≠ 0) :
    (jacobiBochnerOp K α β).IsEigenpolynomialSeq (monicJacobiPoly K α β)
      (fun n => -(n : K) * ((n : K) + 1 + α + β)) := by
  refine ⟨isMonicDegSeq_monicJacobiPoly K α β hreg, fun n => ?_⟩
  rw [(jacobiBochnerOp K α β).toLinearMap_eq_sum_Icc_of_isNormalized
    (isNormalized_jacobiBochnerOp α β),
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp only [jacobiBochnerOp_coeffPoly, Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  rw [monicJacobiPoly_def, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
  have hmul := congrArg (Polynomial.C ((Polynomial.jacobiPoly K α β n).coeff n)⁻¹ * ·)
    (Polynomial.jacobiPoly_ode K α β n)
  have hC : Polynomial.C ((n : K) * ((n : K) + α + β + 1)) =
      -Polynomial.C (-(n : K) * ((n : K) + 1 + α + β)) := by
    rw [← Polynomial.C_neg]; congr 1; ring
  rw [mul_zero, hC] at hmul
  linear_combination hmul

/-- Real Jacobi specialization for $\alpha, \beta > -1$. -/
theorem isEigenpolynomialSeq_jacobiBochnerOp_real {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    (jacobiBochnerOp ℝ α β).IsEigenpolynomialSeq (monicJacobiPoly ℝ α β)
      (fun n => -(n : ℝ) * ((n : ℝ) + 1 + α + β)) :=
  isEigenpolynomialSeq_jacobiBochnerOp ℝ α β fun m => by linarith

/-- Order-`2` eigenvalue verification for Jacobi polynomials. -/
theorem jacobi_eigenvalue_order_two (K : Type*) [Field K] [CharZero K] (α β : K)
    (hreg : ∀ m : ℕ, α + β + 2 + (m : K) ≠ 0) (n : ℕ) :
    -(n : K) * ((n : K) + 1 + α + β) =
      -(n : K) * ((n : K) - 2) * (-(1 : K) * (1 + 1 + α + β)) +
        ((n : K) * ((n : K) - 1) / 2) * (-(2 : K) * (2 + 1 + α + β)) := by
  simpa using (jacobiBochnerOp K α β).eigenvalue_order_two_eq
    (isNormalized_jacobiBochnerOp α β) (isEigenpolynomialSeq_jacobiBochnerOp K α β hreg) n

/-- The order-`2` Laguerre Bochner differential operator $X \partial_X^2 + (1 - X) \partial_X$.
-/
noncomputable def laguerreBochnerOp (R : Type*) [CommRing R] : BochnerOperator R 2 where
  coeffPoly | 1 => 1 - Polynomial.X | 2 => Polynomial.X | _ => 0
  degree_coeffPoly_le i := by
    rcases i with _ | _ | _ | k
    · simp
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    · exact Polynomial.natDegree_X_le.trans (by omega)
    · simp
  coeffPoly_eq_zero_of_gt i hi := by rcases i with _ | _ | _ | k <;> simp at hi ⊢

/-- Coefficient polynomials of `laguerreBochnerOp`. -/
@[simp, grind =]
theorem laguerreBochnerOp_coeffPoly {R : Type*} [CommRing R] (i : ℕ) :
    (laguerreBochnerOp R).coeffPoly i =
      match i with | 1 => 1 - Polynomial.X | 2 => Polynomial.X | _ => 0 := rfl

/-- `laguerreBochnerOp` is normalized ($a_0 = 0$). -/
theorem isNormalized_laguerreBochnerOp (R : Type*) [CommRing R] :
    (laguerreBochnerOp R).IsNormalized := by simp [BochnerOperator.isNormalized_iff]

/-- Monic rescaled Laguerre polynomial $(-1)^n n!\, L_n(X)$ over a characteristic-zero field `K`.
-/
noncomputable def monicLaguerrePoly (K : Type*) [Field K] [CharZero K] (n : ℕ) : K[X] :=
  Polynomial.C ((-1 : K) ^ n * (n ! : K)) * (Polynomial.laguerre n).map (algebraMap ℚ K)

/-- Definitional formula for `monicLaguerrePoly`. -/
theorem monicLaguerrePoly_def (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    monicLaguerrePoly K n =
      Polynomial.C ((-1 : K) ^ n * (n ! : K)) * (Polynomial.laguerre n).map (algebraMap ℚ K) :=
  rfl

/-- `monicLaguerrePoly K` is monic degree-graded. -/
theorem isMonicDegSeq_monicLaguerrePoly (K : Type*) [Field K] [CharZero K] :
    IsMonicDegSeq (monicLaguerrePoly K) := by
  intro n
  have hnf : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hne : (-1 : K) ^ n * (n ! : K) ≠ 0 := mul_ne_zero (pow_ne_zero n (by norm_num)) hnf
  have hnat : (monicLaguerrePoly K n).natDegree = n := by
    rw [monicLaguerrePoly_def, Polynomial.natDegree_C_mul hne, Polynomial.natDegree_map_laguerre]
  have hcn : (monicLaguerrePoly K n).coeff n = 1 := by
    rw [monicLaguerrePoly_def, Polynomial.coeff_C_mul, Polynomial.coeff_map_laguerre,
      Nat.choose_self, Nat.cast_one, mul_one, map_div₀, map_pow, map_neg, map_one, map_natCast]
    have hsq : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    field_simp [hnf]; linear_combination hsq
  exact ⟨by simp only [Polynomial.Monic, Polynomial.leadingCoeff, hnat, hcn], hnat⟩

/-- `monicLaguerrePoly K` is an eigenpolynomial sequence of `laguerreBochnerOp K` with
eigenvalues $\mu_n = -n$. -/
theorem isEigenpolynomialSeq_laguerreBochnerOp (K : Type*) [Field K] [CharZero K] :
    (laguerreBochnerOp K).IsEigenpolynomialSeq (monicLaguerrePoly K) (fun n => -(n : K)) := by
  refine ⟨isMonicDegSeq_monicLaguerrePoly K, fun n => ?_⟩
  rw [(laguerreBochnerOp K).toLinearMap_eq_sum_Icc_of_isNormalized
    (isNormalized_laguerreBochnerOp K),
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp only [laguerreBochnerOp_coeffPoly, Function.iterate_succ_apply', Function.iterate_zero,
    id_eq]
  rw [monicLaguerrePoly_def, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
  have hode := Polynomial.map_laguerre_ode (R := K) n
  rw [Function.iterate_succ_apply', Function.iterate_one] at hode
  have hmul := congrArg (Polynomial.C ((-1 : K) ^ n * (n ! : K)) * ·) hode
  rw [mul_zero] at hmul; rw [map_neg]; linear_combination hmul

/-- Order-`2` eigenvalue verification for Laguerre polynomials. -/
theorem laguerre_eigenvalue_order_two (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    -(n : K) = -(n : K) * ((n : K) - 2) * (-1) + ((n : K) * ((n : K) - 1) / 2) * (-2) := by
  simpa using (laguerreBochnerOp K).eigenvalue_order_two_eq
    (isNormalized_laguerreBochnerOp K) (isEigenpolynomialSeq_laguerreBochnerOp K) n

/-- The order-`2` Hermite Bochner differential operator $\partial_X^2 - 2X \partial_X$. -/
noncomputable def hermiteBochnerOp (R : Type*) [CommRing R] : BochnerOperator R 2 where
  coeffPoly | 1 => -2 * Polynomial.X | 2 => 1 | _ => 0
  degree_coeffPoly_le i := by
    rcases i with _ | _ | _ | k
    · simp
    · rw [show (-2 * Polynomial.X : R[X]) = Polynomial.C (-2) * Polynomial.X by
        simp [Polynomial.C_neg, Polynomial.C_ofNat]]
      exact Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X_le])
    · simp
    · simp
  coeffPoly_eq_zero_of_gt i hi := by rcases i with _ | _ | _ | k <;> simp at hi ⊢

/-- Coefficient polynomials of `hermiteBochnerOp`. -/
@[simp, grind =]
theorem hermiteBochnerOp_coeffPoly {R : Type*} [CommRing R] (i : ℕ) :
    (hermiteBochnerOp R).coeffPoly i =
      match i with | 1 => -2 * Polynomial.X | 2 => 1 | _ => 0 := rfl

/-- `hermiteBochnerOp` is normalized ($a_0 = 0$). -/
theorem isNormalized_hermiteBochnerOp (R : Type*) [CommRing R] :
    (hermiteBochnerOp R).IsNormalized := by simp [BochnerOperator.isNormalized_iff]

/-- Monic rescaled physicists' Hermite polynomial $2^{-n} H_n(X)$ over a field `K`. -/
noncomputable def monicHermitePoly (K : Type*) [Field K] (n : ℕ) : K[X] :=
  Polynomial.C ((2 : K)⁻¹ ^ n) * (Polynomial.physicistsHermite n).map (Int.castRingHom K)

/-- Definitional formula for `monicHermitePoly`. -/
theorem monicHermitePoly_def (K : Type*) [Field K] (n : ℕ) :
    monicHermitePoly K n =
      Polynomial.C ((2 : K)⁻¹ ^ n) *
        (Polynomial.physicistsHermite n).map (Int.castRingHom K) := rfl

/-- `monicHermitePoly K` is monic degree-graded. -/
theorem isMonicDegSeq_monicHermitePoly (K : Type*) [Field K] [CharZero K] :
    IsMonicDegSeq (monicHermitePoly K) := by
  intro n
  have h2n : (2 : K) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h2i : (2 : K)⁻¹ ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero (by norm_num))
  have hnat : (monicHermitePoly K n).natDegree = n := by
    rw [monicHermitePoly_def, Polynomial.natDegree_C_mul h2i,
      Polynomial.natDegree_map_physicistsHermite h2n]
  have hcn : (monicHermitePoly K n).coeff n = 1 := by
    simp [monicHermitePoly_def, Polynomial.coeff_C_mul, Polynomial.coeff_physicistsHermite_self,
      inv_pow]
  exact ⟨by simp only [Polynomial.Monic, Polynomial.leadingCoeff, hnat, hcn], hnat⟩

/-- `monicHermitePoly K` is an eigenpolynomial sequence of `hermiteBochnerOp K` with
eigenvalues $\mu_n = -2n$. -/
theorem isEigenpolynomialSeq_hermiteBochnerOp (K : Type*) [Field K] [CharZero K] :
    (hermiteBochnerOp K).IsEigenpolynomialSeq (monicHermitePoly K) (fun n => -2 * (n : K)) := by
  refine ⟨isMonicDegSeq_monicHermitePoly K, fun n => ?_⟩
  rw [(hermiteBochnerOp K).toLinearMap_eq_sum_Icc_of_isNormalized
    (isNormalized_hermiteBochnerOp K),
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp only [hermiteBochnerOp_coeffPoly, Function.iterate_succ_apply', Function.iterate_zero,
    id_eq]
  rw [monicHermitePoly_def, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
  have hode := congrArg (Polynomial.map (Int.castRingHom K)) (Polynomial.physicistsHermite_ode n)
  rw [Polynomial.map_zero, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X,
    ← Polynomial.iterate_derivative_map, ← Polynomial.derivative_map,
    Function.iterate_succ_apply', Function.iterate_one] at hode
  simp only [zsmul_eq_mul, Polynomial.map_mul, Polynomial.map_intCast] at hode
  have hmul := congrArg (Polynomial.C ((2 : K)⁻¹ ^ n) * ·) hode
  have hC : ((↑((2 : ℤ) * ↑n) : K[X])) = -Polynomial.C (-2 * (n : K)) := by
    rw [← Polynomial.C_eq_intCast, ← Polynomial.C_neg]; congr 1; push_cast; ring
  rw [mul_zero, hC] at hmul
  linear_combination hmul

/-- Order-`2` eigenvalue verification for Hermite polynomials. -/
theorem hermite_eigenvalue_order_two (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    -2 * (n : K) = -(n : K) * ((n : K) - 2) * (-2) + ((n : K) * ((n : K) - 1) / 2) * (-4) := by
  have h := (hermiteBochnerOp K).eigenvalue_order_two_eq
    (isNormalized_hermiteBochnerOp K) (isEigenpolynomialSeq_hermiteBochnerOp K) n
  linear_combination h

end ClassicalExamples

end Papers.arxiv_2410_07449
