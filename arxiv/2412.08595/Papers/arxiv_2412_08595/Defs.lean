module

/- Source paper attribution (adapted work):
   Adapted from: Jaesung R. Park, Jaewook J. Suh, Youngjoon Hong, and Ernest K. Ryu,
   "Numerical Analysis of HiPPO-LegS ODE for Deep State Space Models",
   arXiv:2412.08595 (v2, 2025-06-09), https://arxiv.org/abs/2412.08595v2.
   Copyright (c) 2025 Jaesung R. Park, Jaewook J. Suh, Youngjoon Hong, and Ernest K. Ryu,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# HiPPO-LegS Definitions, Shifted Legendre Basis, and Spectral Structure

Defines the shifted Legendre polynomials on $[0, 1]$, proves their derivative recurrence and
$L^2([0, t])$ orthonormality, constructs the HiPPO-LegS state matrix $A$, input vector $B$,
first standard basis vector $e_1$, and explicit eigendecomposition $A = V D V^{-1}$, develops the
diagonalized spectral functional calculus `legsSpectralMap` and generating polynomial vector
`legsSpectralPolyVec`, and defines the Section 2 analytical predicates
(`IsAbsolutelyContinuousOnIoc`, `HasRightLebesguePointAtZero`, `IsLegSSolution`).

All finite-dimensional coordinates `i : Fin N` use `0`-based indexing (`i.1 ∈ {0, ..., N - 1}`),
corresponding to the source preprint's `1`-based indexing `j = i.1 + 1 ∈ {1, ..., N}` (so
`2 * j - 1 = 2 * i.1 + 1`).

## Main declarations

* **Shifted Legendre polynomials**: `Papers.arxiv_2412_08595.legsShiftedLegendre`,
  `Papers.arxiv_2412_08595.legsShiftedLegendre_def`,
  `Papers.arxiv_2412_08595.eval_legsShiftedLegendre`,
  `Papers.arxiv_2412_08595.legsShiftedLegendre_eval_one`,
  `Papers.arxiv_2412_08595.legsShiftedLegendre_eval_zero`,
  `Papers.arxiv_2412_08595.natDegree_legsShiftedLegendre`,
  `Papers.arxiv_2412_08595.degree_legsShiftedLegendre`,
  `Papers.arxiv_2412_08595.legsShiftedLegendre_eq_neg_one_pow_mul_shiftedLegendre`,
  `Papers.arxiv_2412_08595.coeff_legsShiftedLegendre`,
  `Papers.arxiv_2412_08595.eval_legsShiftedLegendre_eq_sum`,
  `Papers.arxiv_2412_08595.X_mul_derivative_legsShiftedLegendre`,
  `Papers.arxiv_2412_08595.mul_deriv_eval_legsShiftedLegendre`,
  `Papers.arxiv_2412_08595.integral_legsShiftedLegendre_mul`,
  `Papers.arxiv_2412_08595.scaled_legendre_orthonormal_on_Icc`.
* **HiPPO-LegS matrices & eigendecomposition**: `Papers.arxiv_2412_08595.legsMatrixA`,
  `Papers.arxiv_2412_08595.legsMatrixA_def`, `Papers.arxiv_2412_08595.legsMatrixA_apply`,
  `Papers.arxiv_2412_08595.legsVecB`, `Papers.arxiv_2412_08595.legsVecB_def`,
  `Papers.arxiv_2412_08595.legsVecB_apply`, `Papers.arxiv_2412_08595.legsBasisE1`,
  `Papers.arxiv_2412_08595.legsBasisE1_def`, `Papers.arxiv_2412_08595.legsBasisE1_apply`,
  `Papers.arxiv_2412_08595.legsDiagD`, `Papers.arxiv_2412_08595.legsDiagD_def`,
  `Papers.arxiv_2412_08595.legsDiagD_apply`, `Papers.arxiv_2412_08595.legsEigenV`,
  `Papers.arxiv_2412_08595.legsEigenV_def`, `Papers.arxiv_2412_08595.legsEigenV_apply`,
  `Papers.arxiv_2412_08595.legsEigenVInv`, `Papers.arxiv_2412_08595.legsEigenVInv_def`,
  `Papers.arxiv_2412_08595.legsEigenVInv_apply`,
  `Papers.arxiv_2412_08595.legsEigenV_mul_legsEigenVInv`,
  `Papers.arxiv_2412_08595.legsEigenVInv_mul_legsEigenV`,
  `Papers.arxiv_2412_08595.isUnit_legsEigenV`, `Papers.arxiv_2412_08595.legsEigenV_inv`,
  `Papers.arxiv_2412_08595.legsEigenV_of_lt`, `Papers.arxiv_2412_08595.legsEigenVInv_of_lt`,
  `Papers.arxiv_2412_08595.legsMatrixA_mul_legsEigenV`,
  `Papers.arxiv_2412_08595.legsMatrixA_eq_conj_diag`,
  `Papers.arxiv_2412_08595.legsEigenVInv_mul_legsMatrixA_mul_legsEigenV`,
  `Papers.arxiv_2412_08595.legsMatrixA_mulVec_e1`,
  `Papers.arxiv_2412_08595.legsEigenVInv_mulVec_e1`,
  `Papers.arxiv_2412_08595.legsEigenVInv_mulVec_vecB`.
* **Spectral calculus & generating vector**: `Papers.arxiv_2412_08595.legsSpectralMap`,
  `Papers.arxiv_2412_08595.legsSpectralMap_def`, `Papers.arxiv_2412_08595.legsSpectralMap_one`,
  `Papers.arxiv_2412_08595.legsSpectralMap_zero`, `Papers.arxiv_2412_08595.legsSpectralMap_add`,
  `Papers.arxiv_2412_08595.legsSpectralMap_sub`, `Papers.arxiv_2412_08595.legsSpectralMap_smul`,
  `Papers.arxiv_2412_08595.legsSpectralMap_mul`, `Papers.arxiv_2412_08595.legsSpectralMap_pow`,
  `Papers.arxiv_2412_08595.legsSpectralMap_list_prod`,
  `Papers.arxiv_2412_08595.isUnit_legsSpectralMap_iff`,
  `Papers.arxiv_2412_08595.legsSpectralMap_inv`,
  `Papers.arxiv_2412_08595.legsEigenVInv_mulVec_legsSpectralMap`,
  `Papers.arxiv_2412_08595.legsSpectralMap_lowerTriangular`,
  `Papers.arxiv_2412_08595.legsMatrixA_eq_legsSpectralMap`,
  `Papers.arxiv_2412_08595.isUnit_legsMatrixA`,
  `Papers.arxiv_2412_08595.legsMatrixA_inv_eq_legsSpectralMap`,
  `Papers.arxiv_2412_08595.legsMatrixA_inv_mulVec_vecB`,
  `Papers.arxiv_2412_08595.isUnit_one_add_smul_legsMatrixA`,
  `Papers.arxiv_2412_08595.one_add_smul_legsMatrixA_inv_eq_legsSpectralMap`,
  `Papers.arxiv_2412_08595.one_sub_smul_legsMatrixA_eq_legsSpectralMap`,
  `Papers.arxiv_2412_08595.exp_smul_legsMatrixA_eq_legsSpectralMap`,
  `Papers.arxiv_2412_08595.legsMatrixA_add_one_inv_mulVec_vecB_apply`,
  `Papers.arxiv_2412_08595.legsSpectralPolyVec`,
  `Papers.arxiv_2412_08595.legsSpectralPolyVec_def`,
  `Papers.arxiv_2412_08595.sum_legsEigenV_pow_eq_shiftedLegendre`,
  `Papers.arxiv_2412_08595.legsSpectralPolyVec_apply`.
* **Analytical predicates**: `Papers.arxiv_2412_08595.IsAbsolutelyContinuousOnIoc`,
  `Papers.arxiv_2412_08595.isAbsolutelyContinuousOnIoc_def`,
  `Papers.arxiv_2412_08595.isAbsolutelyContinuousOnIoc_iff`,
  `Papers.arxiv_2412_08595.isAbsolutelyContinuousOnIoc_euclideanSpace_iff`,
  `Papers.arxiv_2412_08595.isAbsolutelyContinuousOnIoc_comp_continuousLinearMap`,
  `Papers.arxiv_2412_08595.isAbsolutelyContinuousOnIoc_toEuclideanLin_iff`,
  `Papers.arxiv_2412_08595.HasRightLebesguePointAtZero`,
  `Papers.arxiv_2412_08595.hasRightLebesguePointAtZero_def`,
  `Papers.arxiv_2412_08595.hasRightLebesguePointAtZero_iff`,
  `Papers.arxiv_2412_08595.hasRightLebesguePointAtZero_of_continuousWithinAt`,
  `Papers.arxiv_2412_08595.IsLegSSolution`, `Papers.arxiv_2412_08595.isLegSSolution_def`,
  `Papers.arxiv_2412_08595.isLegSSolution_iff`.

## Source correspondence

`template.tex` (`arXiv:2412.08595v2`):
* Section `\label{sec:problem setting}`: `legsShiftedLegendre`, `eval_legsShiftedLegendre_eq_sum`,
  `X_mul_derivative_legsShiftedLegendre`,
  `scaled_legendre_orthonormal_on_Icc`, `legsMatrixA`, `legsVecB`, `legsDiagD`, `legsEigenV`,
  `legsEigenVInv`, `legsMatrixA_eq_conj_diag`, `IsAbsolutelyContinuousOnIoc`,
  `HasRightLebesguePointAtZero`, `hasRightLebesguePointAtZero_of_continuousWithinAt`.
* Section `\label{sec:well-posed}`: `IsLegSSolution`, `legsMatrixA_inv_mulVec_vecB`,
  `legsMatrixA_add_one_inv_mulVec_vecB_apply` (closed form `(A + I)⁻¹ B` in `\label{lem:t=0 calc}`).
* Section `\label{sec:error_analysis}` (`\label{lem:degree_bound}` & `\label{thm:conv_riemann}`):
  `legsSpectralMap`, `legsSpectralPolyVec`, `legsSpectralPolyVec_apply`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Polynomial PaperLib.Polynomial
open scoped BigOperators Interval

namespace Polynomial
export PaperLib.Polynomial (legendre)
end Polynomial

namespace Papers.arxiv_2412_08595

/-! ### 1. Shifted Legendre Polynomials on `[0, 1]` -/

section ShiftedLegendre

/-- The `j`-th shifted Legendre polynomial $\tilde{P}_j(x) = P_j(2x - 1) \in \mathbb{R}[X]$
on $[0, 1]$, obtained by affine pullback of `Polynomial.legendre j ∈ ℚ[X]`. -/
noncomputable def legsShiftedLegendre (j : ℕ) : ℝ[X] :=
  ((Polynomial.legendre j).map (algebraMap ℚ ℝ)).comp (2 * Polynomial.X - 1)

/-- Definitional equation for `legsShiftedLegendre`. -/
theorem legsShiftedLegendre_def (j : ℕ) :
    legsShiftedLegendre j =
      ((Polynomial.legendre j).map (algebraMap ℚ ℝ)).comp (2 * Polynomial.X - 1) :=
  rfl

/-- Evaluation of `legsShiftedLegendre j` at `x` in terms of `Polynomial.legendre j` at `2x - 1`. -/
theorem eval_legsShiftedLegendre (j : ℕ) (x : ℝ) :
    (legsShiftedLegendre j).eval x = Polynomial.aeval (2 * x - 1) (Polynomial.legendre j) := by
  rw [legsShiftedLegendre_def, eval_comp, eval_sub, eval_mul, eval_ofNat, eval_X, eval_one,
    aeval_def, eval₂_eq_eval_map]

/-- Evaluation of `legsShiftedLegendre j` at the right endpoint `1`. -/
@[simp, grind =]
theorem legsShiftedLegendre_eval_one (j : ℕ) : (legsShiftedLegendre j).eval 1 = 1 := by
  rw [eval_legsShiftedLegendre, show (2 : ℝ) * 1 - 1 = 1 by norm_num, aeval_one_legendre]

/-- Evaluation of `legsShiftedLegendre j` at the left endpoint `0`. -/
@[simp, grind =]
theorem legsShiftedLegendre_eval_zero (j : ℕ) :
    (legsShiftedLegendre j).eval 0 = (-1 : ℝ) ^ j := by
  rw [eval_legsShiftedLegendre, show (2 : ℝ) * 0 - 1 = -1 by norm_num, aeval_neg_one_legendre]

private theorem two_mul_X_sub_one_eq :
    (2 * Polynomial.X - 1 : ℝ[X]) =
      Polynomial.C (2 : ℝ) * Polynomial.X + Polynomial.C (-1 : ℝ) := by
  rw [map_neg, map_one, map_ofNat]; ring

private theorem degree_two_mul_X_sub_one : (2 * Polynomial.X - 1 : ℝ[X]).degree = 1 := by
  rw [two_mul_X_sub_one_eq,
    degree_add_C (by rw [degree_C_mul_X (by norm_num)]; exact zero_lt_one),
    degree_C_mul_X (by norm_num)]

/-- Degree of `legsShiftedLegendre j` as `WithBot ℕ`. -/
theorem degree_legsShiftedLegendre (j : ℕ) : (legsShiftedLegendre j).degree = j := by
  have hpos : (0 : WithBot ℕ) < (2 * Polynomial.X - 1 : ℝ[X]).degree := by
    rw [degree_two_mul_X_sub_one]; exact WithBot.coe_pos.mpr Nat.one_pos
  rw [legsShiftedLegendre_def, degree_comp hpos, degree_map_legendre,
    degree_two_mul_X_sub_one, mul_one]

/-- Natural degree of `legsShiftedLegendre j`. -/
@[simp, grind =]
theorem natDegree_legsShiftedLegendre (j : ℕ) : (legsShiftedLegendre j).natDegree = j :=
  natDegree_eq_of_degree_eq_some (degree_legsShiftedLegendre j)

/-- Bridge between `legsShiftedLegendre j` and Mathlib's `Polynomial.shiftedLegendre j`:
$\tilde{P}_j(X) = (-1)^j \, \mathtt{shiftedLegendre}_j(X)$. -/
theorem legsShiftedLegendre_eq_neg_one_pow_mul_shiftedLegendre (j : ℕ) :
    legsShiftedLegendre j =
      (-1 : ℝ) ^ j • (Polynomial.shiftedLegendre j).map (Int.castRingHom ℝ) := by
  have hq : (Polynomial.shiftedLegendre j).map (Int.castRingHom ℚ) =
      (Polynomial.legendre j).comp (1 - 2 * Polynomial.X) :=
    shiftedLegendre_map_eq_legendre_comp j
  have hmap : (Polynomial.shiftedLegendre j).map (Int.castRingHom ℝ) =
      ((Polynomial.legendre j).map (algebraMap ℚ ℝ)).comp (1 - 2 * Polynomial.X) := by
    have hcomp : Int.castRingHom ℝ = (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) := by ext x; simp
    have hr := congrArg (Polynomial.map (algebraMap ℚ ℝ)) hq
    rw [Polynomial.map_map, ← hcomp, Polynomial.map_comp] at hr
    simpa [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_X] using hr
  have hneg : ((Polynomial.legendre j).map (algebraMap ℚ ℝ)).comp (-(2 * Polynomial.X - 1)) =
      Polynomial.C ((-1 : ℝ) ^ j) * legsShiftedLegendre j := by
    have h1 := congrArg (fun p : ℝ[X] ↦ p.comp (2 * Polynomial.X - 1))
      (map_legendre_comp_neg (R := ℝ) j)
    rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp,
      Polynomial.mul_comp, Polynomial.C_comp, ← legsShiftedLegendre_def] at h1
    exact h1
  have hneg_arg : -(2 * Polynomial.X - 1 : ℝ[X]) = 1 - 2 * Polynomial.X := by ring
  rw [hneg_arg] at hneg
  rw [hmap, hneg, Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul, ← mul_pow,
    show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow, Polynomial.C_1, one_mul]

/-- Explicit coefficient formula for `legsShiftedLegendre j`:
$\mathrm{coeff}_k(\tilde{P}_j) = (-1)^{j+k} \binom{j}{k} \binom{j+k}{k}$. -/
theorem coeff_legsShiftedLegendre (j k : ℕ) :
    (legsShiftedLegendre j).coeff k =
      (-1 : ℝ) ^ (j + k) * (j.choose k : ℝ) * ((j + k).choose k : ℝ) := by
  rw [legsShiftedLegendre_eq_neg_one_pow_mul_shiftedLegendre, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre, smul_eq_mul]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  have hch : ((j + k).choose j : ℝ) = ((j + k).choose k : ℝ) := by
    congr 1; rw [← Nat.choose_symm_add, add_comm]
  rw [hch, pow_add]; ring

/-- Explicit binomial sum expansion of `(legsShiftedLegendre j).eval x`, matching
$\tilde{P}_j(x) = \sum_{k=0}^j (-1)^j \binom{j}{k} \binom{j+k}{k} (-x)^k$. -/
theorem eval_legsShiftedLegendre_eq_sum (j : ℕ) (x : ℝ) :
    (legsShiftedLegendre j).eval x =
      ∑ k ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ j * (j.choose k : ℝ) * ((j + k).choose k : ℝ) * (-x) ^ k := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_legsShiftedLegendre j).le)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_legsShiftedLegendre, neg_pow x k, pow_add]; ring

private theorem X_mul_derivative_legsShiftedLegendre_step (j : ℕ) :
    Polynomial.X * Polynomial.derivative (legsShiftedLegendre (j + 1)) -
      Polynomial.X * Polynomial.derivative (legsShiftedLegendre j) =
      Polynomial.C ((j : ℝ) + 1) * (legsShiftedLegendre (j + 1) + legsShiftedLegendre j) := by
  have h1 := sub_one_mul_derivative_legendre j
  have hq : (Polynomial.X + 1 : ℚ[X]) *
      (Polynomial.derivative (Polynomial.legendre (j + 1)) -
        Polynomial.derivative (Polynomial.legendre j)) =
      Polynomial.C ((j : ℚ) + 1) * (Polynomial.legendre (j + 1) + Polynomial.legendre j) := by
    have h1' : (Polynomial.X - 1 : ℚ[X]) * ((Polynomial.X + 1) *
        (Polynomial.derivative (Polynomial.legendre (j + 1)) -
          Polynomial.derivative (Polynomial.legendre j))) =
        (Polynomial.X - 1) * (Polynomial.C ((j : ℚ) + 1) *
          (Polynomial.legendre (j + 1) + Polynomial.legendre j)) := by
      have hs1 := sub_one_mul_derivative_legendre_succ j
      have hx_mul_sub : (Polynomial.X - 1 : ℚ[X]) *
          (Polynomial.legendre (j + 1) + Polynomial.legendre j) =
          (Polynomial.X * Polynomial.legendre (j + 1) - Polynomial.legendre j) -
            (Polynomial.legendre (j + 1) - Polynomial.X * Polynomial.legendre j) := by ring
      calc
        (Polynomial.X - 1) * ((Polynomial.X + 1) *
            (Polynomial.derivative (Polynomial.legendre (j + 1)) -
              Polynomial.derivative (Polynomial.legendre j)))
          = (Polynomial.X ^ 2 - 1) * Polynomial.derivative (Polynomial.legendre (j + 1)) -
              (Polynomial.X ^ 2 - 1) * Polynomial.derivative (Polynomial.legendre j) := by ring
        _ = Polynomial.C ((j : ℚ) + 1) *
              ((Polynomial.X * Polynomial.legendre (j + 1) - Polynomial.legendre j) -
                (Polynomial.legendre (j + 1) - Polynomial.X * Polynomial.legendre j)) := by
            rw [hs1, h1]; ring
        _ = (Polynomial.X - 1) * (Polynomial.C ((j : ℚ) + 1) *
              (Polynomial.legendre (j + 1) + Polynomial.legendre j)) := by
            rw [← hx_mul_sub]; ring
    exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero 1) h1'
  have hr := congrArg (Polynomial.map (algebraMap ℚ ℝ)) hq
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_X, ← Polynomial.derivative_map, map_add, map_natCast, map_one] at hr
  have hc := congrArg (fun p : ℝ[X] ↦ p.comp (2 * Polynomial.X - 1)) hr
  have hcomp_deriv (k : ℕ) :
      Polynomial.derivative (legsShiftedLegendre k) =
        2 * (Polynomial.derivative ((Polynomial.legendre k).map (algebraMap ℚ ℝ))).comp
          (2 * Polynomial.X - 1) := by
    rw [legsShiftedLegendre_def, Polynomial.derivative_comp]
    have hd : Polynomial.derivative (2 * Polynomial.X - 1 : ℝ[X]) = 2 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
        Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
        Polynomial.derivative_X, mul_one]
    rw [hd, mul_comm]
  have harg : (2 * Polynomial.X - 1 + 1 : ℝ[X]) = 2 * Polynomial.X := by ring
  simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.one_comp,
    Polynomial.X_comp, ← legsShiftedLegendre_def] at hc
  rw [harg] at hc
  have hCj_comp : ((Polynomial.map (algebraMap ℚ ℝ) (j : ℚ[X])).comp (2 * Polynomial.X - 1) + 1) =
      Polynomial.C ((j : ℝ) + 1) := by
    rw [Polynomial.map_natCast, Polynomial.natCast_comp, ← Polynomial.C_eq_natCast,
      ← Polynomial.C_1, ← Polynomial.C_add]
  have hL : 2 * Polynomial.X *
      ((Polynomial.derivative ((Polynomial.legendre (j + 1)).map (algebraMap ℚ ℝ))).comp
          (2 * Polynomial.X - 1) -
        (Polynomial.derivative ((Polynomial.legendre j).map (algebraMap ℚ ℝ))).comp
          (2 * Polynomial.X - 1)) =
      Polynomial.X * Polynomial.derivative (legsShiftedLegendre (j + 1)) -
        Polynomial.X * Polynomial.derivative (legsShiftedLegendre j) := by
    rw [hcomp_deriv (j + 1), hcomp_deriv j]; ring
  rw [hL, hCj_comp] at hc
  exact hc

/-- Polynomial-level shifted Legendre derivative recurrence:
$X \tilde{P}_j'(X) = j \tilde{P}_j(X) + \sum_{k=0}^{j-1} (2k + 1) \tilde{P}_k(X)$. -/
theorem X_mul_derivative_legsShiftedLegendre (j : ℕ) :
    Polynomial.X * Polynomial.derivative (legsShiftedLegendre j) =
      Polynomial.C (j : ℝ) * legsShiftedLegendre j +
        ∑ k ∈ Finset.range j, Polynomial.C (2 * (k : ℝ) + 1) * legsShiftedLegendre k := by
  induction j with
  | zero =>
    have h0 : legsShiftedLegendre 0 = 1 := by
      rw [legsShiftedLegendre_def, legendre_zero, Polynomial.map_one,
        Polynomial.one_comp]
    simp [h0]
  | succ j ih =>
    have hstep := X_mul_derivative_legsShiftedLegendre_step j
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have hsum : Polynomial.X * Polynomial.derivative (legsShiftedLegendre (j + 1)) =
        Polynomial.X * Polynomial.derivative (legsShiftedLegendre j) +
          Polynomial.C ((j : ℝ) + 1) * (legsShiftedLegendre (j + 1) + legsShiftedLegendre j) :=
      sub_eq_iff_eq_add'.mp hstep
    rw [hsum, ih]
    simp only [map_add, map_mul, map_ofNat, map_natCast, map_one]
    ring

/-- Pointwise shifted Legendre derivative recurrence:
$x \tilde{P}_j'(x) = j \tilde{P}_j(x) + \sum_{k=0}^{j-1} (2k + 1) \tilde{P}_k(x)$. -/
theorem mul_deriv_eval_legsShiftedLegendre (j : ℕ) (x : ℝ) :
    x * (Polynomial.derivative (legsShiftedLegendre j)).eval x =
      (j : ℝ) * (legsShiftedLegendre j).eval x +
        ∑ k ∈ Finset.range j, (2 * (k : ℝ) + 1) * (legsShiftedLegendre k).eval x := by
  have h := congrArg (Polynomial.eval x) (X_mul_derivative_legsShiftedLegendre j)
  simpa only [eval_mul, eval_X, eval_add, eval_C, eval_finsetSum] using h

private theorem integral_legsShiftedLegendre_mul_aux :
    ∀ s i j : ℕ, i + j = s →
      ∫ x in (0 : ℝ)..1, (legsShiftedLegendre i).eval x * (legsShiftedLegendre j).eval x =
        if i = j then 1 / (2 * (i : ℝ) + 1) else 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro i j hij
    let P := legsShiftedLegendre
    have hderiv (x : ℝ) :
        HasDerivAt (fun t ↦ t * (P i).eval t * (P j).eval t)
          ((P i).eval x * (P j).eval x +
            (x * (Polynomial.derivative (P i)).eval x) * (P j).eval x +
            (P i).eval x * (x * (Polynomial.derivative (P j)).eval x)) x := by
      have h1 := ((hasDerivAt_id x).mul ((P i).hasDerivAt x)).mul ((P j).hasDerivAt x)
      refine h1.congr_deriv ?_
      change (1 * (P i).eval x + x * (Polynomial.derivative (P i)).eval x) * (P j).eval x +
        (x * (P i).eval x) * (Polynomial.derivative (P j)).eval x =
        (P i).eval x * (P j).eval x +
          (x * (Polynomial.derivative (P i)).eval x) * (P j).eval x +
          (P i).eval x * (x * (Polynomial.derivative (P j)).eval x)
      ring
    have hcont_tot : Continuous (fun x : ℝ ↦
        (P i).eval x * (P j).eval x +
          (x * (Polynomial.derivative (P i)).eval x) * (P j).eval x +
          (P i).eval x * (x * (Polynomial.derivative (P j)).eval x)) :=
      (((P i).continuous.mul (P j).continuous).add
        ((continuous_id.mul (Polynomial.derivative (P i)).continuous).mul
          (P j).continuous)).add
        ((P i).continuous.mul (continuous_id.mul (Polynomial.derivative (P j)).continuous))
    have hint : ∫ x in (0 : ℝ)..1,
        ((P i).eval x * (P j).eval x +
          (x * (Polynomial.derivative (P i)).eval x) * (P j).eval x +
          (P i).eval x * (x * (Polynomial.derivative (P j)).eval x)) =
        (1 : ℝ) * (P i).eval 1 * (P j).eval 1 - 0 * (P i).eval 0 * (P j).eval 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
        (hcont_tot.intervalIntegrable 0 1)
    have hleft_int : IntervalIntegrable (fun x ↦ (P i).eval x * (P j).eval x) volume 0 1 :=
      ((P i).continuous.mul (P j).continuous).intervalIntegrable 0 1
    have hmid_int : IntervalIntegrable
        (fun x ↦ (x * (Polynomial.derivative (P i)).eval x) * (P j).eval x) volume 0 1 :=
      ((continuous_id.mul (Polynomial.derivative (P i)).continuous).mul
        (P j).continuous).intervalIntegrable 0 1
    have hright_int : IntervalIntegrable
        (fun x ↦ (P i).eval x * (x * (Polynomial.derivative (P j)).eval x)) volume 0 1 :=
      ((P i).continuous.mul
        (continuous_id.mul (Polynomial.derivative (P j)).continuous)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (hleft_int.add hmid_int) hright_int,
      intervalIntegral.integral_add hleft_int hmid_int] at hint
    have h1_val :
        (1 : ℝ) * (P i).eval 1 * (P j).eval 1 - 0 * (P i).eval 0 * (P j).eval 0 = 1 := by
      dsimp [P]; rw [legsShiftedLegendre_eval_one, legsShiftedLegendre_eval_one]; ring
    rw [h1_val] at hint
    have hterm_int (k l : ℕ) (c : ℝ) :
        IntervalIntegrable (fun x ↦ c * ((P k).eval x * (P l).eval x)) volume 0 1 :=
      (continuous_const.mul ((P k).continuous.mul (P l).continuous)).intervalIntegrable 0 1
    have hmid_eq : ∫ x in (0 : ℝ)..1,
        (x * (Polynomial.derivative (P i)).eval x) * (P j).eval x =
        (i : ℝ) * (∫ x in (0 : ℝ)..1, (P i).eval x * (P j).eval x) +
          ∑ k ∈ Finset.range i, (2 * (k : ℝ) + 1) *
            ∫ x in (0 : ℝ)..1, (P k).eval x * (P j).eval x := by
      have hfun : (fun x : ℝ ↦ (x * (Polynomial.derivative (P i)).eval x) * (P j).eval x) =
          fun x ↦ (i : ℝ) * ((P i).eval x * (P j).eval x) +
            ∑ k ∈ Finset.range i, (2 * (k : ℝ) + 1) * ((P k).eval x * (P j).eval x) := by
        ext x; dsimp [P]; rw [mul_deriv_eval_legsShiftedLegendre i x, add_mul, Finset.sum_mul]
        simp only [mul_assoc]
      have hsum_int : IntervalIntegrable (fun x ↦
          ∑ k ∈ Finset.range i, (2 * (k : ℝ) + 1) * ((P k).eval x * (P j).eval x)) volume 0 1 := by
        refine (continuous_finsetSum (Finset.range i) fun k _ ↦ ?_).intervalIntegrable 0 1
        exact continuous_const.mul ((P k).continuous.mul (P j).continuous)
      rw [hfun, intervalIntegral.integral_add (hterm_int i j i) hsum_int,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun k _ ↦ hterm_int k j (2 * (k : ℝ) + 1))]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
    have hright_eq : ∫ x in (0 : ℝ)..1,
        (P i).eval x * (x * (Polynomial.derivative (P j)).eval x) =
        (j : ℝ) * (∫ x in (0 : ℝ)..1, (P i).eval x * (P j).eval x) +
          ∑ l ∈ Finset.range j, (2 * (l : ℝ) + 1) *
            ∫ x in (0 : ℝ)..1, (P i).eval x * (P l).eval x := by
      have hfun : (fun x : ℝ ↦ (P i).eval x * (x * (Polynomial.derivative (P j)).eval x)) =
          fun x ↦ (j : ℝ) * ((P i).eval x * (P j).eval x) +
            ∑ l ∈ Finset.range j, (2 * (l : ℝ) + 1) * ((P i).eval x * (P l).eval x) := by
        ext x; dsimp [P]; rw [mul_deriv_eval_legsShiftedLegendre j x, mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
      have hsum_int : IntervalIntegrable (fun x ↦
          ∑ l ∈ Finset.range j, (2 * (l : ℝ) + 1) * ((P i).eval x * (P l).eval x)) volume 0 1 := by
        refine (continuous_finsetSum (Finset.range j) fun l _ ↦ ?_).intervalIntegrable 0 1
        exact continuous_const.mul ((P i).continuous.mul (P l).continuous)
      rw [hfun, intervalIntegral.integral_add (hterm_int i j j) hsum_int,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun l _ ↦ hterm_int i l (2 * (l : ℝ) + 1))]
      congr 1
      exact Finset.sum_congr rfl fun l _ ↦ intervalIntegral.integral_const_mul _ _
    rw [hmid_eq, hright_eq] at hint
    have hsum_k : ∑ k ∈ Finset.range i, (2 * (k : ℝ) + 1) *
        ∫ x in (0 : ℝ)..1, (P k).eval x * (P j).eval x = if j < i then 1 else 0 := by
      have hcongr : ∑ k ∈ Finset.range i, (2 * (k : ℝ) + 1) *
          ∫ x in (0 : ℝ)..1, (P k).eval x * (P j).eval x =
          ∑ k ∈ Finset.range i, if k = j then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k < i := Finset.mem_range.mp hk
        rw [ih (k + j) (by omega) k j rfl]
        split_ifs with hkj
        · subst hkj; have hpos : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hpos]
        · ring
      rw [hcongr, Finset.sum_ite_eq']
      by_cases hji : j < i <;> simp [Finset.mem_range, hji]
    have hsum_l : ∑ l ∈ Finset.range j, (2 * (l : ℝ) + 1) *
        ∫ x in (0 : ℝ)..1, (P i).eval x * (P l).eval x = if i < j then 1 else 0 := by
      have hcongr : ∑ l ∈ Finset.range j, (2 * (l : ℝ) + 1) *
          ∫ x in (0 : ℝ)..1, (P i).eval x * (P l).eval x =
          ∑ l ∈ Finset.range j, if i = l then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlj : l < j := Finset.mem_range.mp hl
        rw [ih (i + l) (by omega) i l rfl]
        split_ifs with hil
        · subst hil; have hpos : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hpos]
        · ring
      rw [hcongr, Finset.sum_ite_eq]
      by_cases hij' : i < j <;> simp [Finset.mem_range, hij']
    rw [hsum_k, hsum_l] at hint
    set Iij := ∫ x in (0 : ℝ)..1, (P i).eval x * (P j).eval x
    have hIij_fold : (∫ x in (0 : ℝ)..1, (P i).eval x * (P j).eval x) = Iij := rfl
    have hcoeff : ((i : ℝ) + (j : ℝ) + 1) ≠ 0 := by positivity
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [ite_eq_right hlt.not_gt, ite_eq_left hlt] at hint
      have hint' : (Iij + ((i : ℝ) * Iij + 0)) + ((j : ℝ) * Iij + 1) = 1 := by
        simpa only [hIij_fold] using hint
      have hzero : ((i : ℝ) + (j : ℝ) + 1) * Iij = 0 := by linarith
      rw [ite_eq_right hlt.ne]
      exact (mul_eq_zero.mp hzero).resolve_left hcoeff
    · rw [ite_eq_right (lt_irrefl i)] at hint
      rw [ite_eq_left rfl]
      have hint' : (Iij + ((i : ℝ) * Iij + 0)) + ((i : ℝ) * Iij + 0) = 1 := by
        simpa only [hIij_fold] using hint
      have hmul : (2 * (i : ℝ) + 1) * Iij = 1 := by linarith
      have hpos : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
      exact eq_div_of_mul_eq hpos (by linarith)
    · rw [ite_eq_left hgt, ite_eq_right hgt.not_gt] at hint
      have hint' : (Iij + ((i : ℝ) * Iij + 1)) + ((j : ℝ) * Iij + 0) = 1 := by
        simpa only [hIij_fold] using hint
      have hzero : ((i : ℝ) + (j : ℝ) + 1) * Iij = 0 := by linarith
      rw [ite_eq_right hgt.ne']
      exact (mul_eq_zero.mp hzero).resolve_left hcoeff

/-- $L^2([0, 1])$ orthogonality of `legsShiftedLegendre`:
$\int_0^1 \tilde{P}_i(x) \tilde{P}_j(x)\,dx = \frac{\delta_{ij}}{2i + 1}$. -/
theorem integral_legsShiftedLegendre_mul (i j : ℕ) :
    ∫ x in (0 : ℝ)..1, (legsShiftedLegendre i).eval x * (legsShiftedLegendre j).eval x =
      if i = j then 1 / (2 * (i : ℝ) + 1) else 0 :=
  integral_legsShiftedLegendre_mul_aux (i + j) i j rfl

/-- $L^2([0, t])$ orthonormality with normalized uniform measure $\frac{1}{t} ds$ for `0 < t`:
$\frac{1}{t} \int_0^t \sqrt{2i+1} P_i(2s/t - 1) \sqrt{2j+1} P_j(2s/t - 1)\,ds = \delta_{ij}$. -/
theorem scaled_legendre_orthonormal_on_Icc {t : ℝ} (ht : 0 < t) (i j : ℕ) :
    (1 / t) * ∫ s in (0 : ℝ)..t,
      (Real.sqrt (2 * (i : ℝ) + 1) * Polynomial.aeval (2 * s / t - 1) (Polynomial.legendre i)) *
      (Real.sqrt (2 * (j : ℝ) + 1) * Polynomial.aeval (2 * s / t - 1) (Polynomial.legendre j)) =
      if i = j then 1 else 0 := by
  have hfun : (fun s : ℝ ↦
      (Real.sqrt (2 * (i : ℝ) + 1) * Polynomial.aeval (2 * s / t - 1) (Polynomial.legendre i)) *
      (Real.sqrt (2 * (j : ℝ) + 1) * Polynomial.aeval (2 * s / t - 1) (Polynomial.legendre j))) =
      fun s ↦ (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) *
        ((legsShiftedLegendre i).eval (s / t) * (legsShiftedLegendre j).eval (s / t)) := by
    ext s
    rw [eval_legsShiftedLegendre, eval_legsShiftedLegendre,
      show 2 * (s / t) - 1 = 2 * s / t - 1 by ring]
    ring
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (f := fun x : ℝ ↦
      (legsShiftedLegendre i).eval x * (legsShiftedLegendre j).eval x) ht.ne',
    zero_div, div_self ht.ne', smul_eq_mul, integral_legsShiftedLegendre_mul]
  have ht_ne : t ≠ 0 := ht.ne'
  split_ifs with hij
  · subst hij
    have hpos : (0 : ℝ) < 2 * (i : ℝ) + 1 := by positivity
    rw [Real.mul_self_sqrt hpos.le]; field_simp [ht_ne, hpos.ne']
  · simp

end ShiftedLegendre

/-! ### 2. HiPPO-LegS Matrix, Vector, and Explicit Eigendecomposition -/

section MatrixAndEigen

/-- The HiPPO-LegS state transition matrix $A \in \mathbb{R}^{N \times N}$ (`0`-based `Fin N`,
corresponding to `1`-based indices $i' = i.1 + 1, j' = j.1 + 1$):
$A_{ij} = \sqrt{2i + 1}\sqrt{2j + 1}$ if $j < i$, $i + 1$ if $i = j$, and $0$ if $i < j$. -/
noncomputable def legsMatrixA (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if j < i then Real.sqrt (2 * (i.1 : ℝ) + 1) * Real.sqrt (2 * (j.1 : ℝ) + 1)
    else if i = j then (i.1 : ℝ) + 1
    else 0

/-- Definitional equation for `legsMatrixA`. -/
theorem legsMatrixA_def (N : ℕ) :
    legsMatrixA N = Matrix.of fun i j ↦
      if j < i then Real.sqrt (2 * (i.1 : ℝ) + 1) * Real.sqrt (2 * (j.1 : ℝ) + 1)
      else if i = j then (i.1 : ℝ) + 1
      else 0 :=
  rfl

/-- Matrix entry formula for `legsMatrixA N`. -/
@[simp, grind =]
theorem legsMatrixA_apply (N : ℕ) (i j : Fin N) :
    legsMatrixA N i j =
      if j < i then Real.sqrt (2 * (i.1 : ℝ) + 1) * Real.sqrt (2 * (j.1 : ℝ) + 1)
      else if i = j then (i.1 : ℝ) + 1
      else 0 := rfl

/-- The HiPPO-LegS input vector $B \in \mathbb{R}^N$, with `0`-based entry
$B_j = \sqrt{2j + 1}$ (matching $\sqrt{2(j+1)-1}$ in `1`-based notation). -/
noncomputable def legsVecB (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun j : Fin N ↦ Real.sqrt (2 * (j.1 : ℝ) + 1)

/-- Definitional equation for `legsVecB`. -/
theorem legsVecB_def (N : ℕ) :
    legsVecB N = WithLp.toLp 2 fun j : Fin N ↦ Real.sqrt (2 * (j.1 : ℝ) + 1) := rfl

/-- Coordinate formula for `legsVecB N`. -/
@[simp, grind =]
theorem legsVecB_apply (N : ℕ) (j : Fin N) :
    legsVecB N j = Real.sqrt (2 * (j.1 : ℝ) + 1) := rfl

/-- The first standard basis vector $e_1 \in \mathbb{R}^N$ (`0`-based index `0`),
when `[NeZero N]`. -/
noncomputable def legsBasisE1 (N : ℕ) [NeZero N] : EuclideanSpace ℝ (Fin N) :=
  EuclideanSpace.single ⟨0, NeZero.pos N⟩ (1 : ℝ)

/-- Definitional equation for `legsBasisE1`. -/
theorem legsBasisE1_def (N : ℕ) [NeZero N] :
    legsBasisE1 N = EuclideanSpace.single ⟨0, NeZero.pos N⟩ (1 : ℝ) := rfl

/-- Coordinate formula for `legsBasisE1 N`. -/
@[simp, grind =]
theorem legsBasisE1_apply (N : ℕ) [NeZero N] (i : Fin N) :
    legsBasisE1 N i = if i.1 = 0 then 1 else 0 := by
  rw [legsBasisE1_def, PiLp.single_apply]; congr 1; rw [Fin.ext_iff, eq_comm]

/-- Diagonal matrix of eigenvalues $D = \mathrm{diag}(1, 2, \dots, N)$ of `legsMatrixA N`. -/
noncomputable def legsDiagD (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N ↦ (i.1 : ℝ) + 1

/-- Definitional equation for `legsDiagD`. -/
theorem legsDiagD_def (N : ℕ) :
    legsDiagD N = Matrix.diagonal fun i : Fin N ↦ (i.1 : ℝ) + 1 := rfl

/-- Matrix entry formula for `legsDiagD N`. -/
@[simp, grind =]
theorem legsDiagD_apply (N : ℕ) (i j : Fin N) :
    legsDiagD N i j = if i = j then (i.1 : ℝ) + 1 else 0 := Matrix.diagonal_apply _ i j

/-- Explicit lower-triangular eigenvector matrix $V \in \mathbb{R}^{N \times N}$ with entries
$V_{i,k} = \sqrt{2i + 1}\,\mathrm{coeff}_k(\tilde{P}_i)$. -/
noncomputable def legsEigenV (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i k ↦ Real.sqrt (2 * (i.1 : ℝ) + 1) * (legsShiftedLegendre i.1).coeff k.1

/-- Definitional equation for `legsEigenV`. -/
theorem legsEigenV_def (N : ℕ) :
    legsEigenV N = Matrix.of fun i k ↦
      Real.sqrt (2 * (i.1 : ℝ) + 1) * (legsShiftedLegendre i.1).coeff k.1 := rfl

/-- Matrix entry formula for `legsEigenV N`. -/
@[simp, grind =]
theorem legsEigenV_apply (N : ℕ) (i k : Fin N) :
    legsEigenV N i k = Real.sqrt (2 * (i.1 : ℝ) + 1) * (legsShiftedLegendre i.1).coeff k.1 := rfl

/-- Explicit inverse eigenvector matrix $V^{-1} \in \mathbb{R}^{N \times N}$ with entries
$(V^{-1})_{k,j} = \sqrt{2j + 1} \int_0^1 x^k \tilde{P}_j(x)\,dx$. -/
noncomputable def legsEigenVInv (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k j ↦
    Real.sqrt (2 * (j.1 : ℝ) + 1) * ∫ x in (0 : ℝ)..1, x ^ k.1 * (legsShiftedLegendre j.1).eval x

/-- Definitional equation for `legsEigenVInv`. -/
theorem legsEigenVInv_def (N : ℕ) :
    legsEigenVInv N = Matrix.of fun k j ↦
      Real.sqrt (2 * (j.1 : ℝ) + 1) *
        ∫ x in (0 : ℝ)..1, x ^ k.1 * (legsShiftedLegendre j.1).eval x := rfl

/-- Matrix entry formula for `legsEigenVInv N`. -/
@[simp, grind =]
theorem legsEigenVInv_apply (N : ℕ) (k j : Fin N) :
    legsEigenVInv N k j =
      Real.sqrt (2 * (j.1 : ℝ) + 1) *
        ∫ x in (0 : ℝ)..1, x ^ k.1 * (legsShiftedLegendre j.1).eval x := rfl

/-- `legsEigenV N` is lower-triangular: `legsEigenV N i k = 0` for `i < k`. -/
theorem legsEigenV_of_lt {N : ℕ} {i k : Fin N} (hik : i < k) : legsEigenV N i k = 0 := by
  rw [legsEigenV_apply, Polynomial.coeff_eq_zero_of_natDegree_lt]
  · simp
  · rw [natDegree_legsShiftedLegendre]; exact hik

/-- `legsEigenV N` times `legsEigenVInv N` is the identity matrix. -/
theorem legsEigenV_mul_legsEigenVInv (N : ℕ) : legsEigenV N * legsEigenVInv N = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hdeg : (legsShiftedLegendre i.1).natDegree < N := by
    rw [natDegree_legsShiftedLegendre]; exact i.2
  have hsum_eval : ∀ x : ℝ, (legsShiftedLegendre i.1).eval x =
      ∑ k : Fin N, (legsShiftedLegendre i.1).coeff k.1 * x ^ k.1 := by
    intro x; rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
  have hpull_sum : ∑ k : Fin N, legsEigenV N i k * legsEigenVInv N k j =
      (Real.sqrt (2 * (i.1 : ℝ) + 1) * Real.sqrt (2 * (j.1 : ℝ) + 1)) *
        ∑ k : Fin N, ∫ x in (0 : ℝ)..1,
          ((legsShiftedLegendre i.1).coeff k.1 * x ^ k.1) * (legsShiftedLegendre j.1).eval x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [legsEigenV_apply, legsEigenVInv_apply]
    have hpull : (fun x : ℝ ↦
        ((legsShiftedLegendre i.1).coeff k.1 * x ^ k.1) * (legsShiftedLegendre j.1).eval x) =
        fun x ↦ (legsShiftedLegendre i.1).coeff k.1 *
          (x ^ k.1 * (legsShiftedLegendre j.1).eval x) := by ext x; ring
    rw [hpull, intervalIntegral.integral_const_mul]; ring
  rw [hpull_sum, ← intervalIntegral.integral_finsetSum]
  · have heval_int : ∫ x in (0 : ℝ)..1,
        ∑ k : Fin N,
          (legsShiftedLegendre i.1).coeff k.1 * x ^ k.1 * (legsShiftedLegendre j.1).eval x =
        ∫ x in (0 : ℝ)..1, (legsShiftedLegendre i.1).eval x * (legsShiftedLegendre j.1).eval x := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x _ ↦ ?_)
      rw [← Finset.sum_mul, ← hsum_eval x]
    rw [heval_int, integral_legsShiftedLegendre_mul]
    split_ifs with hij1 hij2 hij2
    · subst hij2
      have hpos : (0 : ℝ) < 2 * (i.1 : ℝ) + 1 := by positivity
      rw [Real.mul_self_sqrt hpos.le, mul_one_div_cancel hpos.ne']
    · exact False.elim (hij2 (Fin.ext hij1))
    · exact False.elim (hij1 (congrArg Fin.val hij2))
    · simp
  · intro k _
    exact ((continuous_const.mul (continuous_pow k.1)).mul
      (legsShiftedLegendre j.1).continuous).intervalIntegrable 0 1

/-- `legsEigenVInv N` is the left inverse of `legsEigenV N`. -/
theorem legsEigenVInv_mul_legsEigenV (N : ℕ) : legsEigenVInv N * legsEigenV N = 1 :=
  mul_eq_one_comm.mp (legsEigenV_mul_legsEigenVInv N)

/-- `legsEigenV N` is invertible in `Matrix (Fin N) (Fin N) ℝ`. -/
theorem isUnit_legsEigenV (N : ℕ) : IsUnit (legsEigenV N) :=
  Matrix.isUnit_iff_isUnit_det _ |>.mpr
    (Matrix.isUnit_det_of_right_inverse (legsEigenV_mul_legsEigenVInv N))

/-- The matrix inverse `(legsEigenV N)⁻¹` equals `legsEigenVInv N`. -/
theorem legsEigenV_inv (N : ℕ) : (legsEigenV N)⁻¹ = legsEigenVInv N := by
  have hdet := Matrix.isUnit_det_of_right_inverse (legsEigenV_mul_legsEigenVInv N)
  calc
    (legsEigenV N)⁻¹ = (legsEigenV N)⁻¹ * (legsEigenV N * legsEigenVInv N) := by
      rw [legsEigenV_mul_legsEigenVInv, Matrix.mul_one]
    _ = legsEigenVInv N := Matrix.nonsing_inv_mul_cancel_left _ _ hdet

private theorem integral_pow_mul_legsShiftedLegendre_eq_zero_of_lt {k j : ℕ} (hkj : k < j) :
    ∫ x in (0 : ℝ)..1, x ^ k * (legsShiftedLegendre j).eval x = 0 := by
  let fk : Fin (j + 1) := ⟨k, by omega⟩
  let fj : Fin (j + 1) := ⟨j, Nat.lt_succ_self j⟩
  have hN := congrArg (fun M : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ ↦ M fk fj)
    (legsEigenVInv_mul_legsEigenV (j + 1))
  rw [Matrix.mul_apply, Matrix.one_apply_ne (Fin.ne_of_lt (Fin.mk_lt_mk.mpr hkj))] at hN
  have hsum : ∑ m : Fin (j + 1), legsEigenVInv (j + 1) fk m * legsEigenV (j + 1) m fj =
      legsEigenVInv (j + 1) fk fj * legsEigenV (j + 1) fj fj := by
    refine Finset.sum_eq_single fj ?_ (by simp)
    intro m _ hm
    have hm_lt : m < fj :=
      Fin.lt_def.mpr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp m.2) (fun h ↦ hm (Fin.ext h)))
    rw [legsEigenV_of_lt hm_lt, mul_zero]
  rw [hsum] at hN
  have hV_jj : legsEigenV (j + 1) fj fj ≠ 0 := by
    rw [legsEigenV_apply, coeff_legsShiftedLegendre]
    have hs : Real.sqrt (2 * (fj.1 : ℝ) + 1) ≠ 0 := by positivity
    have hp : (-1 : ℝ) ^ (fj.1 + fj.1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hc1 : (fj.1.choose fj.1 : ℝ) ≠ 0 := by simp
    have hc2 : ((fj.1 + fj.1).choose fj.1 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    exact mul_ne_zero hs (mul_ne_zero (mul_ne_zero hp hc1) hc2)
  have hinv_zero : legsEigenVInv (j + 1) fk fj = 0 := (mul_eq_zero.mp hN).resolve_right hV_jj
  rw [legsEigenVInv_apply] at hinv_zero
  have hs : Real.sqrt (2 * (fj.1 : ℝ) + 1) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hinv_zero).resolve_left hs

/-- `legsEigenVInv N` is lower-triangular: `legsEigenVInv N k j = 0` for `k < j`. -/
theorem legsEigenVInv_of_lt {N : ℕ} {k j : Fin N} (hkj : k < j) : legsEigenVInv N k j = 0 := by
  rw [legsEigenVInv_apply, integral_pow_mul_legsShiftedLegendre_eq_zero_of_lt hkj, mul_zero]

/-- Eigenvector identity $A V = V D$ for the HiPPO-LegS matrix $A$. -/
theorem legsMatrixA_mul_legsEigenV (N : ℕ) :
    legsMatrixA N * legsEigenV N = legsEigenV N * legsDiagD N := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hD : ∑ m : Fin N, legsEigenV N i m * legsDiagD N m k =
      legsEigenV N i k * ((k.1 : ℝ) + 1) := by
    trans legsEigenV N i k * legsDiagD N k k
    · refine Finset.sum_eq_single_of_mem (f := fun m ↦ legsEigenV N i m * legsDiagD N m k) k
        (Finset.mem_univ k) fun m _ hmk ↦ ?_
      rw [legsDiagD_apply, ite_eq_right hmk, mul_zero]
    · rw [legsDiagD_apply, ite_eq_left rfl]
  rw [hD, legsEigenV_apply]
  have hpoly := congrArg (fun p : ℝ[X] ↦ p.coeff k.1) (X_mul_derivative_legsShiftedLegendre i.1)
  have hLHS_poly : (Polynomial.X * Polynomial.derivative (legsShiftedLegendre i.1)).coeff k.1 =
      (k.1 : ℝ) * (legsShiftedLegendre i.1).coeff k.1 := by
    cases hk : k.1 with
    | zero => simp
    | succ m =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one]; ring
  rw [hLHS_poly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff] at hpoly
  have hsub : ((k.1 : ℝ) + 1) * (legsShiftedLegendre i.1).coeff k.1 =
      ((i.1 : ℝ) + 1) * (legsShiftedLegendre i.1).coeff k.1 +
        ∑ m ∈ Finset.range i.1, (2 * (m : ℝ) + 1) * (legsShiftedLegendre m).coeff k.1 := by
    have hsum_coeff :
        (∑ m ∈ Finset.range i.1,
          (Polynomial.C (2 * (m : ℝ) + 1) * legsShiftedLegendre m).coeff k.1) =
        ∑ m ∈ Finset.range i.1, (2 * (m : ℝ) + 1) * (legsShiftedLegendre m).coeff k.1 :=
      Finset.sum_congr rfl fun m _ ↦ Polynomial.coeff_C_mul (legsShiftedLegendre m)
    rw [hsum_coeff] at hpoly
    linarith
  have hrange : ∑ m ∈ Finset.range i.1,
      (2 * (m : ℝ) + 1) * (legsShiftedLegendre m).coeff k.1 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i),
        Real.sqrt (2 * (j.1 : ℝ) + 1) *
          (Real.sqrt (2 * (j.1 : ℝ) + 1) * (legsShiftedLegendre j.1).coeff k.1) := by
    have hterm : ∑ m ∈ Finset.range i.1,
        (2 * (m : ℝ) + 1) * (legsShiftedLegendre m).coeff k.1 =
        ∑ j : Fin i.1, (2 * (j.1 : ℝ) + 1) * (legsShiftedLegendre j.1).coeff k.1 :=
      (Fin.sum_univ_eq_sum_range
        (fun m ↦ (2 * (m : ℝ) + 1) * (legsShiftedLegendre m).coeff k.1) i.1).symm
    rw [hterm]
    refine Finset.sum_bij (fun j _ ↦ ⟨j.1, lt_trans j.2 i.2⟩) ?_ ?_ ?_ ?_
    · intro j _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr j.2⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro j hj
      have hj_lt : j.1 < i.1 := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.1, hj_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _
      have hpos : (0 : ℝ) ≤ 2 * (j.1 : ℝ) + 1 := by positivity
      rw [← mul_assoc, Real.mul_self_sqrt hpos]
  have hA_eq : ∑ j : Fin N, legsMatrixA N i j * legsEigenV N j k =
      Real.sqrt (2 * (i.1 : ℝ) + 1) *
        (((i.1 : ℝ) + 1) * (legsShiftedLegendre i.1).coeff k.1 +
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i),
            Real.sqrt (2 * (j.1 : ℝ) + 1) *
              (Real.sqrt (2 * (j.1 : ℝ) + 1) * (legsShiftedLegendre j.1).coeff k.1)) := by
    have hsplit : ∑ j : Fin N, legsMatrixA N i j * legsEigenV N j k =
        legsMatrixA N i i * legsEigenV N i k +
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i),
            legsMatrixA N i j * legsEigenV N j k := by
      have hsum_ite : ∑ j : Fin N, legsMatrixA N i j * legsEigenV N j k =
          ∑ j : Fin N, ((if j = i then legsMatrixA N i j * legsEigenV N j k else 0) +
            (if j < i then legsMatrixA N i j * legsEigenV N j k else 0)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · rw [ite_eq_right hlt.ne, ite_eq_left hlt, zero_add]
        · rw [ite_eq_left rfl, ite_eq_right (lt_irrefl j), add_zero]
        · rw [ite_eq_right hgt.ne', ite_eq_right hgt.not_gt, add_zero,
            legsMatrixA_apply, ite_eq_right hgt.not_gt, ite_eq_right hgt.ne, zero_mul]
      rw [hsum_ite, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [Finset.sum_filter]
    rw [hsplit]
    have hii : legsMatrixA N i i * legsEigenV N i k =
        Real.sqrt (2 * (i.1 : ℝ) + 1) *
          (((i.1 : ℝ) + 1) * (legsShiftedLegendre i.1).coeff k.1) := by
      rw [legsMatrixA_apply, ite_eq_right (lt_irrefl i), ite_eq_left rfl, legsEigenV_apply]; ring
    have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i),
        legsMatrixA N i j * legsEigenV N j k =
        Real.sqrt (2 * (i.1 : ℝ) + 1) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i),
            Real.sqrt (2 * (j.1 : ℝ) + 1) *
              (Real.sqrt (2 * (j.1 : ℝ) + 1) * (legsShiftedLegendre j.1).coeff k.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j < i := (Finset.mem_filter.mp hj).2
      rw [legsMatrixA_apply, ite_eq_left hji, legsEigenV_apply]; ring
    rw [hii, hsum_eq, mul_add]
  rw [hA_eq, ← hrange, ← hsub]; ring

/-- Explicit eigendecomposition $A = V D V^{-1}$ of `legsMatrixA N`. -/
theorem legsMatrixA_eq_conj_diag (N : ℕ) :
    legsMatrixA N = legsEigenV N * legsDiagD N * legsEigenVInv N := by
  calc
    legsMatrixA N = (legsMatrixA N * legsEigenV N) * legsEigenVInv N := by
      rw [Matrix.mul_assoc, legsEigenV_mul_legsEigenVInv, Matrix.mul_one]
    _ = (legsEigenV N * legsDiagD N) * legsEigenVInv N := by
      rw [legsMatrixA_mul_legsEigenV]

/-- Similarity relation $V^{-1} A V = D$. -/
theorem legsEigenVInv_mul_legsMatrixA_mul_legsEigenV (N : ℕ) :
    legsEigenVInv N * legsMatrixA N * legsEigenV N = legsDiagD N := by
  calc
    legsEigenVInv N * legsMatrixA N * legsEigenV N
      = (legsEigenVInv N * legsEigenV N) * legsDiagD N := by
          rw [Matrix.mul_assoc, legsMatrixA_mul_legsEigenV, ← Matrix.mul_assoc]
    _ = legsDiagD N := by
          rw [legsEigenVInv_mul_legsEigenV, Matrix.one_mul]

/-- $A e_1 = B$ (`0`-based first standard basis vector `legsBasisE1`). -/
theorem legsMatrixA_mulVec_e1 (N : ℕ) [NeZero N] :
    Matrix.toEuclideanLin (legsMatrixA N) (legsBasisE1 N) = legsVecB N := by
  ext i
  rw [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  have hsum : ∑ j : Fin N, legsMatrixA N i j * (WithLp.ofLp (legsBasisE1 N) j) =
      legsMatrixA N i ⟨0, NeZero.pos N⟩ * 1 := by
    refine Finset.sum_eq_single (⟨0, NeZero.pos N⟩ : Fin N) ?_ ?_
    · intro j _ hj0
      have hj_ne : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      change legsMatrixA N i j * legsBasisE1 N j = 0
      rw [legsBasisE1_apply, ite_eq_right hj_ne, mul_zero]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  rw [hsum, mul_one, legsMatrixA_apply, legsVecB_apply]
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hi_eq : i = ⟨0, NeZero.pos N⟩ := Fin.ext hi0
    subst hi_eq; simp
  · have hlt : (⟨0, NeZero.pos N⟩ : Fin N) < i := Fin.mk_lt_mk.mpr hipos
    rw [ite_eq_left hlt]; simp

/-- $(V^{-1} e_1)_k = \frac{1}{k + 1}$ in `0`-based coordinates (matching $1/(k+1)$ for
$k = 0, \dots, N-1$, i.e. $1/j$ for $1$-based $j = 1, \dots, N$). -/
theorem legsEigenVInv_mulVec_e1 (N : ℕ) [NeZero N] (k : Fin N) :
    (Matrix.toEuclideanLin (legsEigenVInv N) (legsBasisE1 N)) k = 1 / ((k.1 : ℝ) + 1) := by
  rw [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  have hsum : ∑ j : Fin N, legsEigenVInv N k j * (WithLp.ofLp (legsBasisE1 N) j) =
      legsEigenVInv N k ⟨0, NeZero.pos N⟩ * 1 := by
    refine Finset.sum_eq_single (⟨0, NeZero.pos N⟩ : Fin N) ?_ ?_
    · intro j _ hj0
      have hj_ne : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      change legsEigenVInv N k j * legsBasisE1 N j = 0
      rw [legsBasisE1_apply, ite_eq_right hj_ne, mul_zero]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  rw [hsum, mul_one, legsEigenVInv_apply]
  have h0 : legsShiftedLegendre 0 = 1 := by
    rw [legsShiftedLegendre_def, legendre_zero, Polynomial.map_one, Polynomial.one_comp]
  simp [h0, integral_pow]

/-- $(V^{-1} B)_k = 1$ for every `k : Fin N`. -/
theorem legsEigenVInv_mulVec_vecB (N : ℕ) (k : Fin N) :
    (Matrix.toEuclideanLin (legsEigenVInv N) (legsVecB N)) k = 1 := by
  by_cases hN : N = 0
  · subst hN; exact Fin.elim0 k
  · have : NeZero N := ⟨hN⟩
    have hAV : Matrix.toEuclideanLin (legsEigenVInv N * legsMatrixA N) (legsBasisE1 N) k =
        (Matrix.toEuclideanLin (legsEigenVInv N) (legsVecB N)) k := by
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, legsMatrixA_mulVec_e1]
    have hDV : legsEigenVInv N * legsMatrixA N = legsDiagD N * legsEigenVInv N := by
      calc
        legsEigenVInv N * legsMatrixA N
          = legsEigenVInv N * (legsEigenV N * legsDiagD N * legsEigenVInv N) := by
              rw [← legsMatrixA_eq_conj_diag]
        _ = (legsEigenVInv N * legsEigenV N) * (legsDiagD N * legsEigenVInv N) := by
              simp only [Matrix.mul_assoc]
        _ = legsDiagD N * legsEigenVInv N := by
              rw [legsEigenVInv_mul_legsEigenV, Matrix.one_mul]
    rw [← hAV, hDV, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have hdiag : Matrix.toEuclideanLin (legsDiagD N)
        (Matrix.toEuclideanLin (legsEigenVInv N) (legsBasisE1 N)) k =
        ((k.1 : ℝ) + 1) * (Matrix.toEuclideanLin (legsEigenVInv N) (legsBasisE1 N)) k := by
      rw [Matrix.toLpLin_apply, PiLp.toLp_apply, legsDiagD_def, Matrix.mulVec_diagonal]
    rw [hdiag, legsEigenVInv_mulVec_e1]
    have hk : ((k.1 : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk]

end MatrixAndEigen

/-! ### 3. Spectral Functional Calculus and Shifted Legendre Generating Vector -/

section SpectralCalculus

/-- Diagonalized spectral functional calculus `V * diag(φ) * V⁻¹` for `legsMatrixA N`. -/
noncomputable def legsSpectralMap (N : ℕ) (φ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  legsEigenV N * Matrix.diagonal φ * legsEigenVInv N

/-- Definitional equation for `legsSpectralMap`. -/
theorem legsSpectralMap_def (N : ℕ) (φ : Fin N → ℝ) :
    legsSpectralMap N φ = legsEigenV N * Matrix.diagonal φ * legsEigenVInv N := rfl

/-- `legsSpectralMap` sends `1` to the identity matrix. -/
@[simp, grind =]
theorem legsSpectralMap_one (N : ℕ) : legsSpectralMap N 1 = 1 := by
  rw [legsSpectralMap_def, Matrix.diagonal_one', Matrix.mul_one, legsEigenV_mul_legsEigenVInv]

/-- `legsSpectralMap` sends `0` to the zero matrix. -/
@[simp, grind =]
theorem legsSpectralMap_zero (N : ℕ) : legsSpectralMap N 0 = 0 := by
  rw [legsSpectralMap_def, Matrix.diagonal_zero', Matrix.mul_zero, Matrix.zero_mul]

/-- `legsSpectralMap` preserves addition. -/
@[simp, grind =]
theorem legsSpectralMap_add (N : ℕ) (φ ψ : Fin N → ℝ) :
    legsSpectralMap N (φ + ψ) = legsSpectralMap N φ + legsSpectralMap N ψ := by
  rw [legsSpectralMap_def, legsSpectralMap_def, legsSpectralMap_def]
  have h : Matrix.diagonal (φ + ψ) = Matrix.diagonal φ + Matrix.diagonal ψ :=
    (Matrix.diagonal_add φ ψ).symm
  rw [h, Matrix.mul_add, Matrix.add_mul]

/-- `legsSpectralMap` preserves subtraction. -/
@[simp, grind =]
theorem legsSpectralMap_sub (N : ℕ) (φ ψ : Fin N → ℝ) :
    legsSpectralMap N (φ - ψ) = legsSpectralMap N φ - legsSpectralMap N ψ := by
  rw [legsSpectralMap_def, legsSpectralMap_def, legsSpectralMap_def]
  have h : Matrix.diagonal (φ - ψ) = Matrix.diagonal φ - Matrix.diagonal ψ :=
    (Matrix.diagonal_sub φ ψ).symm
  rw [h, Matrix.mul_sub, Matrix.sub_mul]

/-- `legsSpectralMap` preserves scalar multiplication. -/
@[simp, grind =]
theorem legsSpectralMap_smul (N : ℕ) (c : ℝ) (φ : Fin N → ℝ) :
    legsSpectralMap N (c • φ) = c • legsSpectralMap N φ := by
  simp only [legsSpectralMap_def, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- `legsSpectralMap` preserves pointwise multiplication. -/
@[simp, grind =]
theorem legsSpectralMap_mul (N : ℕ) (φ ψ : Fin N → ℝ) :
    legsSpectralMap N (φ * ψ) = legsSpectralMap N φ * legsSpectralMap N ψ := by
  have h : Matrix.diagonal (φ * ψ) = Matrix.diagonal φ * Matrix.diagonal ψ :=
    (Matrix.diagonal_mul_diagonal' φ ψ).symm
  calc
    legsSpectralMap N (φ * ψ)
      = legsEigenV N * (Matrix.diagonal φ * Matrix.diagonal ψ) * legsEigenVInv N := by
          rw [legsSpectralMap_def, h]
    _ = legsEigenV N * (Matrix.diagonal φ * (legsEigenVInv N * legsEigenV N) *
          Matrix.diagonal ψ) * legsEigenVInv N := by
          rw [legsEigenVInv_mul_legsEigenV, Matrix.mul_one]
    _ = legsSpectralMap N φ * legsSpectralMap N ψ := by
          simp only [legsSpectralMap_def, Matrix.mul_assoc]

/-- `legsSpectralMap` preserves natural powers. -/
@[simp, grind =]
theorem legsSpectralMap_pow (N : ℕ) (φ : Fin N → ℝ) (m : ℕ) :
    legsSpectralMap N (φ ^ m) = legsSpectralMap N φ ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, legsSpectralMap_mul, ih]

/-- `legsSpectralMap` preserves finite list products. -/
@[simp, grind =]
theorem legsSpectralMap_list_prod (N : ℕ) (φs : List (Fin N → ℝ)) :
    legsSpectralMap N φs.prod = (φs.map (legsSpectralMap N)).prod := by
  induction φs with
  | nil => simp
  | cons φ φs ih => simp [List.prod_cons, legsSpectralMap_mul, ih]

/-- Invertibility criterion for `legsSpectralMap N φ`: invertible iff `∀ k, φ k ≠ 0`. -/
theorem isUnit_legsSpectralMap_iff {N : ℕ} {φ : Fin N → ℝ} :
    IsUnit (legsSpectralMap N φ) ↔ ∀ k : Fin N, φ k ≠ 0 := by
  rw [legsSpectralMap_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal]
  have hVdet : IsUnit (legsEigenV N).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_legsEigenV N)
  have hVInvdet : IsUnit (legsEigenVInv N).det :=
    Matrix.isUnit_det_of_left_inverse (legsEigenV_mul_legsEigenVInv N)
  rw [IsUnit.mul_iff, IsUnit.mul_iff]
  simp only [hVdet, hVInvdet, true_and, and_true, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies]

/-- Inverse of `legsSpectralMap N φ` when `∀ k, φ k ≠ 0`. -/
theorem legsSpectralMap_inv {N : ℕ} {φ : Fin N → ℝ} (hφ : ∀ k : Fin N, φ k ≠ 0) :
    (legsSpectralMap N φ)⁻¹ = legsSpectralMap N (fun k ↦ (φ k)⁻¹) := by
  have hmul : legsSpectralMap N φ * legsSpectralMap N (fun k ↦ (φ k)⁻¹) = 1 := by
    rw [← legsSpectralMap_mul]
    have hone : φ * (fun k ↦ (φ k)⁻¹) = 1 := by ext k; simp [mul_inv_cancel₀ (hφ k)]
    rw [hone, legsSpectralMap_one]
  have hdet : IsUnit (legsSpectralMap N φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_legsSpectralMap_iff.mpr hφ)
  calc
    (legsSpectralMap N φ)⁻¹
      = (legsSpectralMap N φ)⁻¹ * (legsSpectralMap N φ * legsSpectralMap N (fun k ↦ (φ k)⁻¹)) := by
          rw [hmul, Matrix.mul_one]
    _ = legsSpectralMap N (fun k ↦ (φ k)⁻¹) :=
          Matrix.nonsing_inv_mul_cancel_left _ _ hdet

/-- Action of `legsSpectralMap N φ` in eigenvector coordinates:
$(V^{-1} (V \mathrm{diag}(\varphi) V^{-1}) v)_k = \varphi(k) \, (V^{-1} v)_k$. -/
theorem legsEigenVInv_mulVec_legsSpectralMap (N : ℕ) (φ : Fin N → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    Matrix.toEuclideanLin (legsEigenVInv N)
        (Matrix.toEuclideanLin (legsSpectralMap N φ) v) k =
      φ k * Matrix.toEuclideanLin (legsEigenVInv N) v k := by
  have hmul : legsEigenVInv N * legsSpectralMap N φ =
      Matrix.diagonal φ * legsEigenVInv N := by
    rw [legsSpectralMap_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      legsEigenVInv_mul_legsEigenV, Matrix.one_mul]
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmul, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec_diagonal]

/-- Every matrix `legsSpectralMap N φ` is lower-triangular:
if `i < j`, then `(legsSpectralMap N φ) i j = 0`. -/
theorem legsSpectralMap_lowerTriangular {N : ℕ} (φ : Fin N → ℝ) {i j : Fin N} (hij : i < j) :
    legsSpectralMap N φ i j = 0 := by
  rw [legsSpectralMap_def, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [Matrix.mul_apply]
  have hleft : ∑ k : Fin N, legsEigenV N i k * Matrix.diagonal φ k l =
      legsEigenV N i l * φ l := by
    trans legsEigenV N i l * Matrix.diagonal φ l l
    · refine Finset.sum_eq_single_of_mem (f := fun k ↦ legsEigenV N i k * Matrix.diagonal φ k l) l
        (Finset.mem_univ l) fun k _ hkl ↦ ?_
      rw [Matrix.diagonal_apply_ne _ hkl, mul_zero]
    · rw [Matrix.diagonal_apply_eq]
  rw [hleft]
  rcases lt_or_ge i l with hil | hli
  · rw [legsEigenV_of_lt hil, zero_mul, zero_mul]
  · rw [legsEigenVInv_of_lt (lt_of_le_of_lt hli hij), mul_zero]

/-- `legsMatrixA N` in the spectral calculus: $A = \mathrm{legsSpectralMap}(k \mapsto k + 1)$. -/
theorem legsMatrixA_eq_legsSpectralMap (N : ℕ) :
    legsMatrixA N = legsSpectralMap N (fun k : Fin N ↦ (k.1 : ℝ) + 1) :=
  legsMatrixA_eq_conj_diag N

/-- `legsMatrixA N` is invertible for every `N`. -/
theorem isUnit_legsMatrixA (N : ℕ) : IsUnit (legsMatrixA N) := by
  rw [legsMatrixA_eq_legsSpectralMap, isUnit_legsSpectralMap_iff]
  intro k; positivity

/-- Inverse of `legsMatrixA N` in the spectral calculus:
$A^{-1} = \mathrm{legsSpectralMap}(k \mapsto (k + 1)^{-1})$. -/
theorem legsMatrixA_inv_eq_legsSpectralMap (N : ℕ) :
    (legsMatrixA N)⁻¹ = legsSpectralMap N (fun k : Fin N ↦ ((k.1 : ℝ) + 1)⁻¹) := by
  rw [legsMatrixA_eq_legsSpectralMap]
  exact legsSpectralMap_inv (fun k ↦ by positivity)

/-- $A^{-1} B = e_1$ for every `N` with `[NeZero N]`. -/
theorem legsMatrixA_inv_mulVec_vecB (N : ℕ) [NeZero N] :
    Matrix.toEuclideanLin (legsMatrixA N)⁻¹ (legsVecB N) = legsBasisE1 N := by
  have hdet : IsUnit (legsMatrixA N).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_legsMatrixA N)
  calc
    Matrix.toEuclideanLin (legsMatrixA N)⁻¹ (legsVecB N)
      = Matrix.toEuclideanLin ((legsMatrixA N)⁻¹ * legsMatrixA N) (legsBasisE1 N) := by
          rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, legsMatrixA_mulVec_e1]
    _ = legsBasisE1 N := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.toLpLin_one, LinearMap.id_apply]

/-- $I + c A$ is invertible whenever `∀ k : Fin N, 1 + c * (k + 1) ≠ 0`
(in particular for `0 ≤ c`). -/
theorem isUnit_one_add_smul_legsMatrixA {N : ℕ} {c : ℝ}
    (hc : ∀ k : Fin N, 1 + c * ((k.1 : ℝ) + 1) ≠ 0) :
    IsUnit (1 + c • legsMatrixA N) := by
  rw [legsMatrixA_eq_legsSpectralMap, ← legsSpectralMap_one, ← legsSpectralMap_smul,
    ← legsSpectralMap_add, isUnit_legsSpectralMap_iff]
  exact hc

/-- $(I + c A)^{-1} = \mathrm{legsSpectralMap}(k \mapsto (1 + c (k + 1))^{-1})$ whenever
`∀ k : Fin N, 1 + c * (k + 1) ≠ 0`. -/
theorem one_add_smul_legsMatrixA_inv_eq_legsSpectralMap {N : ℕ} {c : ℝ}
    (hc : ∀ k : Fin N, 1 + c * ((k.1 : ℝ) + 1) ≠ 0) :
    (1 + c • legsMatrixA N)⁻¹ =
      legsSpectralMap N (fun k : Fin N ↦ (1 + c * ((k.1 : ℝ) + 1))⁻¹) := by
  rw [legsMatrixA_eq_legsSpectralMap, ← legsSpectralMap_one, ← legsSpectralMap_smul,
    ← legsSpectralMap_add]
  exact legsSpectralMap_inv hc

/-- $I - c A = \mathrm{legsSpectralMap}(k \mapsto 1 - c (k + 1))$. -/
theorem one_sub_smul_legsMatrixA_eq_legsSpectralMap (N : ℕ) (c : ℝ) :
    1 - c • legsMatrixA N = legsSpectralMap N (fun k : Fin N ↦ 1 - c * ((k.1 : ℝ) + 1)) := by
  rw [legsMatrixA_eq_legsSpectralMap, ← legsSpectralMap_one, ← legsSpectralMap_smul,
    ← legsSpectralMap_sub]
  rfl

/-- Matrix exponential of `s • legsMatrixA N`:
$\exp(s A) = V \mathrm{diag}(e^{s \cdot 1}, \dots, e^{s \cdot N}) V^{-1}$. -/
theorem exp_smul_legsMatrixA_eq_legsSpectralMap (N : ℕ) (s : ℝ) :
    NormedSpace.exp (s • legsMatrixA N) =
      legsSpectralMap N (fun k : Fin N ↦ Real.exp (s * ((k.1 : ℝ) + 1))) := by
  have hconj : s • legsMatrixA N =
      legsEigenV N * Matrix.diagonal (fun k : Fin N ↦ s * ((k.1 : ℝ) + 1)) * legsEigenVInv N := by
    rw [legsMatrixA_eq_legsSpectralMap, ← legsSpectralMap_smul, legsSpectralMap_def]
    rfl
  rw [hconj, ← legsEigenV_inv N, Matrix.exp_conj _ _ (isUnit_legsEigenV N),
    Matrix.exp_diagonal, legsEigenV_inv, legsSpectralMap_def]
  have hdiag : Matrix.diagonal (NormedSpace.exp fun k : Fin N ↦ s * ((k.1 : ℝ) + 1)) =
      Matrix.diagonal (fun k : Fin N ↦ Real.exp (s * ((k.1 : ℝ) + 1))) := by
    ext a b; simp [Matrix.diagonal_apply, Real.exp_eq_exp_ℝ]
  rw [hdiag]

/-- Explicit closed form for `(A + I)⁻¹ B` (`template.tex:1023`):
$((A + I)^{-1} B)_0 = 1/2$, $((A + I)^{-1} B)_1 = 1 / (2\sqrt{3})$, and $0$ for $i \ge 2$. -/
theorem legsMatrixA_add_one_inv_mulVec_vecB_apply (N : ℕ) (i : Fin N) :
    (Matrix.toEuclideanLin (legsMatrixA N + 1)⁻¹ (legsVecB N)) i =
      if i.1 = 0 then 1 / 2 else if i.1 = 1 then 1 / (2 * Real.sqrt 3) else 0 := by
  have hN : N ≠ 0 := Nat.pos_iff_ne_zero.mp (Fin.pos i)
  have : NeZero N := ⟨hN⟩
  have hdet : IsUnit (legsMatrixA N + 1).det := by
    have hc : ∀ k : Fin N, 1 + (1 : ℝ) * ((k.1 : ℝ) + 1) ≠ 0 := fun k ↦ by positivity
    have hunit := isUnit_one_add_smul_legsMatrixA hc
    rw [one_smul, add_comm] at hunit
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit
  let w : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun j : Fin N ↦
    if j.1 = 0 then 1 / 2 else if j.1 = 1 then 1 / (2 * Real.sqrt 3) else 0
  have hw_eq : Matrix.toEuclideanLin (legsMatrixA N + 1) w = legsVecB N := by
    ext j
    rw [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, legsVecB_apply]
    rcases Nat.lt_trichotomy j.1 1 with hj0 | hj1 | hjge
    · have hj_eq : j.1 = 0 := Nat.lt_one_iff.mp hj0
      have hsum : ∑ m : Fin N, (legsMatrixA N + 1) j m * WithLp.ofLp w m =
          (legsMatrixA N + 1) j ⟨0, NeZero.pos N⟩ * w ⟨0, NeZero.pos N⟩ := by
        refine Finset.sum_eq_single (⟨0, NeZero.pos N⟩ : Fin N) ?_ ?_
        · intro m _ hm
          have hm_gt : j < m := by
            rw [Fin.lt_def, hj_eq]; exact Nat.pos_of_ne_zero (fun h ↦ hm (Fin.ext h))
          rw [Matrix.add_apply, legsMatrixA_apply, ite_eq_right hm_gt.not_gt,
            ite_eq_right hm_gt.ne, Matrix.one_apply_ne hm_gt.ne, zero_add, zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [hsum]
      have hj_fin : j = ⟨0, NeZero.pos N⟩ := Fin.ext hj_eq
      subst hj_fin
      simp only [Matrix.add_apply, legsMatrixA_apply, Matrix.one_apply_eq, lt_irrefl, ↓reduceIte,
        CharP.cast_eq_zero, zero_add, mul_zero]
      have hw0 : WithLp.ofLp w ⟨0, NeZero.pos N⟩ = 1 / 2 := rfl
      rw [hw0]; norm_num
    · have h0_lt : (0 : ℕ) < N := NeZero.pos N
      have h1_lt : (1 : ℕ) < N := hj1 ▸ j.2
      have hsum : ∑ m : Fin N, (legsMatrixA N + 1) j m * WithLp.ofLp w m =
          (legsMatrixA N + 1) j ⟨0, h0_lt⟩ * w ⟨0, h0_lt⟩ +
            (legsMatrixA N + 1) j ⟨1, h1_lt⟩ * w ⟨1, h1_lt⟩ := by
        have hsub : ∀ m : Fin N, m ≠ ⟨0, h0_lt⟩ → m ≠ ⟨1, h1_lt⟩ →
            (legsMatrixA N + 1) j m * WithLp.ofLp w m = 0 := by
          intro m hm0 hm1
          have h0 : m.1 ≠ 0 := fun h ↦ hm0 (Fin.ext h)
          have h1 : m.1 ≠ 1 := fun h ↦ hm1 (Fin.ext h)
          change (legsMatrixA N + 1) j m * w m = 0
          simp [w, h0, h1]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, h0_lt⟩ : Fin N))]
        congr 1
        refine Finset.sum_eq_single (⟨1, h1_lt⟩ : Fin N) ?_ ?_
        · intro m hm hm1; exact hsub m (Finset.mem_erase.mp hm).1 hm1
        · intro hmem
          exact False.elim (hmem (Finset.mem_erase.mpr
            ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩))
      have hj_fin : j = ⟨1, h1_lt⟩ := Fin.ext hj1
      subst hj_fin
      rw [hsum]
      have h01 : (⟨0, h0_lt⟩ : Fin N) < ⟨1, h1_lt⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
      have h10 : (⟨1, h1_lt⟩ : Fin N) ≠ ⟨0, h0_lt⟩ := h01.ne'
      simp only [Matrix.add_apply, legsMatrixA_apply, Matrix.one_apply, ite_eq_left h01,
        ite_eq_right h10, lt_irrefl, ↓reduceIte]
      have hw0 : WithLp.ofLp w ⟨0, h0_lt⟩ = 1 / 2 := rfl
      have hw1 : WithLp.ofLp w ⟨1, h1_lt⟩ = 1 / (2 * Real.sqrt 3) := by
        change (if (⟨1, h1_lt⟩ : Fin N).1 = 0 then (1 / 2 : ℝ) else
          if (⟨1, h1_lt⟩ : Fin N).1 = 1 then 1 / (2 * Real.sqrt 3) else 0) = 1 / (2 * Real.sqrt 3)
        simp
      rw [hw0, hw1]
      have h3 : Real.sqrt 3 ≠ 0 := by positivity
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      norm_num; field_simp [h3]; linarith [hsq]
    · have h0_lt : (0 : ℕ) < N := NeZero.pos N
      have h1_lt : (1 : ℕ) < N := lt_of_lt_of_le Nat.one_lt_two (le_trans hjge (Nat.le_of_lt j.2))
      have hsum : ∑ m : Fin N, (legsMatrixA N + 1) j m * WithLp.ofLp w m =
          (legsMatrixA N + 1) j ⟨0, h0_lt⟩ * w ⟨0, h0_lt⟩ +
            (legsMatrixA N + 1) j ⟨1, h1_lt⟩ * w ⟨1, h1_lt⟩ := by
        have hsub : ∀ m : Fin N, m ≠ ⟨0, h0_lt⟩ → m ≠ ⟨1, h1_lt⟩ →
            (legsMatrixA N + 1) j m * WithLp.ofLp w m = 0 := by
          intro m hm0 hm1
          have h0 : m.1 ≠ 0 := fun h ↦ hm0 (Fin.ext h)
          have h1 : m.1 ≠ 1 := fun h ↦ hm1 (Fin.ext h)
          change (legsMatrixA N + 1) j m * w m = 0
          simp [w, h0, h1]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, h0_lt⟩ : Fin N))]
        congr 1
        refine Finset.sum_eq_single (⟨1, h1_lt⟩ : Fin N) ?_ ?_
        · intro m hm hm1; exact hsub m (Finset.mem_erase.mp hm).1 hm1
        · intro hmem
          exact False.elim (hmem (Finset.mem_erase.mpr
            ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩))
      rw [hsum]
      have hlt0 : (⟨0, h0_lt⟩ : Fin N) < j := Fin.mk_lt_mk.mpr (by omega)
      have hlt1 : (⟨1, h1_lt⟩ : Fin N) < j := Fin.mk_lt_mk.mpr (by omega)
      have hne0 : j ≠ ⟨0, h0_lt⟩ := hlt0.ne'
      have hne1 : j ≠ ⟨1, h1_lt⟩ := hlt1.ne'
      simp only [Matrix.add_apply, legsMatrixA_apply, Matrix.one_apply, ite_eq_left hlt0,
        ite_eq_left hlt1, ite_eq_right hne0, ite_eq_right hne1]
      have hw0 : WithLp.ofLp w ⟨0, h0_lt⟩ = 1 / 2 := rfl
      have hw1 : WithLp.ofLp w ⟨1, h1_lt⟩ = 1 / (2 * Real.sqrt 3) := by
        change (if (⟨1, h1_lt⟩ : Fin N).1 = 0 then (1 / 2 : ℝ) else
          if (⟨1, h1_lt⟩ : Fin N).1 = 1 then 1 / (2 * Real.sqrt 3) else 0) = 1 / (2 * Real.sqrt 3)
        simp
      rw [hw0, hw1]
      have h3 : Real.sqrt 3 ≠ 0 := by positivity
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hsqj : Real.sqrt (2 * (j.1 : ℝ) + 1) ≠ 0 := by positivity
      norm_num
      field_simp [h3, hsqj]
      nlinarith [hsq]
  have hsol : Matrix.toEuclideanLin (legsMatrixA N + 1)⁻¹ (legsVecB N) = w := by
    rw [← hw_eq, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul _ hdet, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hsol]

/-- The shifted Legendre generating vector
$F(x) = V \mathrm{diag}(1, 2x, \dots, N x^{N-1}) V^{-1} e_1$ (`template.tex:1490, 1714`). -/
noncomputable def legsSpectralPolyVec (N : ℕ) [NeZero N] (x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanLin
    (legsSpectralMap N (fun k : Fin N ↦ ((k.1 : ℝ) + 1) * x ^ k.1)) (legsBasisE1 N)

/-- Definitional equation for `legsSpectralPolyVec`. -/
theorem legsSpectralPolyVec_def (N : ℕ) [NeZero N] (x : ℝ) :
    legsSpectralPolyVec N x =
      Matrix.toEuclideanLin
        (legsSpectralMap N (fun k : Fin N ↦ ((k.1 : ℝ) + 1) * x ^ k.1)) (legsBasisE1 N) :=
  rfl

/-- Row-wise evaluation of `legsEigenV N` on monomials `(x ^ k)`:
$\sum_{k=0}^{N-1} V_{j,k} x^k = \sqrt{2j + 1}\,\tilde{P}_j(x)$. -/
theorem sum_legsEigenV_pow_eq_shiftedLegendre (N : ℕ) (x : ℝ) (j : Fin N) :
    ∑ k : Fin N, legsEigenV N j k * x ^ k.1 =
      Real.sqrt (2 * (j.1 : ℝ) + 1) * (legsShiftedLegendre j.1).eval x := by
  have hdeg : (legsShiftedLegendre j.1).natDegree < N := by
    rw [natDegree_legsShiftedLegendre]; exact j.2
  rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [legsEigenV_apply]; ring

/-- Exact evaluation of `legsSpectralPolyVec`:
$F_j(x) = \sqrt{2j + 1}\,\tilde{P}_j(x)$ (`0`-based `j : Fin N`, matching
$\sqrt{2j-1}\tilde{P}_{j-1}(x)$ in `1`-based indexing). -/
@[simp, grind =]
theorem legsSpectralPolyVec_apply (N : ℕ) [NeZero N] (x : ℝ) (j : Fin N) :
    legsSpectralPolyVec N x j =
      Real.sqrt (2 * (j.1 : ℝ) + 1) * (legsShiftedLegendre j.1).eval x := by
  rw [legsSpectralPolyVec_def, legsSpectralMap_def, Matrix.mul_assoc,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hdiag : Matrix.toEuclideanLin
      (Matrix.diagonal (fun k : Fin N ↦ ((k.1 : ℝ) + 1) * x ^ k.1) * legsEigenVInv N)
      (legsBasisE1 N) = WithLp.toLp 2 (fun k : Fin N ↦ x ^ k.1) := by
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.toLpLin_apply]
    ext k
    rw [PiLp.toLp_apply, Matrix.mulVec_diagonal]
    change (((k.1 : ℝ) + 1) * x ^ k.1) *
        (Matrix.toEuclideanLin (legsEigenVInv N) (legsBasisE1 N)) k = x ^ k.1
    rw [legsEigenVInv_mulVec_e1]
    have hk : ((k.1 : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk]
  rw [hdiag, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  exact sum_legsEigenV_pow_eq_shiftedLegendre N x j

end SpectralCalculus

/-! ### 4. Analytical Predicates from Section 2 -/

section AnalyticalPredicates

/-- Absolute continuity on the half-open interval $(0, T]$: restriction to $[\varepsilon, T]$
is absolutely continuous for every $\varepsilon \in (0, T)$ (`template.tex:506`). -/
def IsAbsolutelyContinuousOnIoc {X : Type*} [PseudoMetricSpace X] (c : ℝ → X) (T : ℝ) : Prop :=
  ∀ ε ∈ Set.Ioo 0 T, AbsolutelyContinuousOnInterval c ε T

/-- Definitional equation for `IsAbsolutelyContinuousOnIoc`. -/
theorem isAbsolutelyContinuousOnIoc_def {X : Type*} [PseudoMetricSpace X] (c : ℝ → X) (T : ℝ) :
    IsAbsolutelyContinuousOnIoc c T ↔ ∀ ε ∈ Set.Ioo 0 T, AbsolutelyContinuousOnInterval c ε T :=
  Iff.rfl

/-- Unfolding characterization of `IsAbsolutelyContinuousOnIoc`. -/
@[simp, grind =]
theorem isAbsolutelyContinuousOnIoc_iff {X : Type*} [PseudoMetricSpace X] (c : ℝ → X) (T : ℝ) :
    IsAbsolutelyContinuousOnIoc c T ↔ ∀ ε ∈ Set.Ioo 0 T, AbsolutelyContinuousOnInterval c ε T :=
  Iff.rfl

/-- Componentwise equivalence for `IsAbsolutelyContinuousOnIoc` in `EuclideanSpace ℝ (Fin N)`. -/
theorem isAbsolutelyContinuousOnIoc_euclideanSpace_iff {N : ℕ}
    (c : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    IsAbsolutelyContinuousOnIoc c T ↔
      ∀ i : Fin N, IsAbsolutelyContinuousOnIoc (fun t ↦ c t i) T := by
  constructor
  · intro hc i ε hε
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval
      (hc ε hε)
  · intro hcomp ε hε
    let e : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap
    have hcomp_pi : AbsolutelyContinuousOnInterval (fun t i ↦ c t i) ε T := by
      rw [absolutelyContinuousOnInterval_iff]
      intro η hη
      by_cases hN : N = 0
      · subst hN
        refine ⟨1, one_pos, fun E _ _ ↦ ?_⟩
        have hzero : ∑ k ∈ Finset.range E.1,
            dist (fun i : Fin 0 ↦ c (E.2 k).1 i) (fun i : Fin 0 ↦ c (E.2 k).2 i) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ dist_eq_zero.mpr (funext fun x ↦ Fin.elim0 x)
        linarith
      · have : NeZero N := ⟨hN⟩
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
        have hδ : ∀ i : Fin N, ∃ δ : ℝ, 0 < δ ∧
            ∀ E, E ∈ AbsolutelyContinuousOnInterval.disjWithin ε T →
              ∑ k ∈ Finset.range E.1, dist (E.2 k).1 (E.2 k).2 < δ →
              ∑ k ∈ Finset.range E.1, dist (c (E.2 k).1 i) (c (E.2 k).2 i) < η / N :=
          fun i ↦ (absolutelyContinuousOnInterval_iff _ _ _).mp (hcomp i ε hε) (η / N)
            (div_pos hη hN_pos)
        choose δ hδ_pos hδ_bd using hδ
        let δmin := Finset.univ.inf' Finset.univ_nonempty δ
        have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_pos i
        refine ⟨δmin, hδmin_pos, fun E hE hlen ↦ ?_⟩
        have hdist_le : ∀ k ∈ Finset.range E.1,
            dist (fun i ↦ c (E.2 k).1 i) (fun i ↦ c (E.2 k).2 i) ≤
              ∑ i : Fin N, dist (c (E.2 k).1 i) (c (E.2 k).2 i) := by
          intro k _
          rw [dist_pi_le_iff (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)]
          intro i
          exact Finset.single_le_sum (f := fun j ↦ dist (c (E.2 k).1 j) (c (E.2 k).2 j))
            (fun _ _ ↦ dist_nonneg) (Finset.mem_univ i)
        calc
          ∑ k ∈ Finset.range E.1, dist (fun i ↦ c (E.2 k).1 i) (fun i ↦ c (E.2 k).2 i)
            ≤ ∑ k ∈ Finset.range E.1, ∑ i : Fin N, dist (c (E.2 k).1 i) (c (E.2 k).2 i) :=
                Finset.sum_le_sum hdist_le
          _ = ∑ i : Fin N, ∑ k ∈ Finset.range E.1, dist (c (E.2 k).1 i) (c (E.2 k).2 i) :=
                Finset.sum_comm
          _ < ∑ _i : Fin N, (η / N) := by
                refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
                exact hδ_bd i E hE (lt_of_lt_of_le hlen (Finset.inf'_le _ (Finset.mem_univ i)))
          _ = η := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [hN_pos.ne']
    exact (e.lipschitzWith.comp_absolutelyContinuousOnInterval hcomp_pi).congr fun t _ ↦ rfl

/-- Post-composition with a continuous linear map preserves `IsAbsolutelyContinuousOnIoc`. -/
theorem isAbsolutelyContinuousOnIoc_comp_continuousLinearMap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {c : ℝ → E} {T : ℝ} (hc : IsAbsolutelyContinuousOnIoc c T) :
    IsAbsolutelyContinuousOnIoc (fun t ↦ L (c t)) T :=
  fun ε hε ↦ L.lipschitzWith.comp_absolutelyContinuousOnInterval (hc ε hε)

/-- An invertible matrix `V` preserves and reflects `IsAbsolutelyContinuousOnIoc` under
`Matrix.toEuclideanLin`. -/
theorem isAbsolutelyContinuousOnIoc_toEuclideanLin_iff {N : ℕ}
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : IsUnit V)
    (c : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    IsAbsolutelyContinuousOnIoc (fun t ↦ Matrix.toEuclideanLin V (c t)) T ↔
      IsAbsolutelyContinuousOnIoc c T := by
  let LV : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (Matrix.toEuclideanLin V).toContinuousLinearMap
  let LVInv : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (Matrix.toEuclideanLin V⁻¹).toContinuousLinearMap
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det _).mp hV
  constructor
  · intro hVc
    have hcomp : (fun t ↦ LVInv (Matrix.toEuclideanLin V (c t))) = c := by
      ext t i
      change (Matrix.toEuclideanLin V⁻¹ (Matrix.toEuclideanLin V (c t))) i = c t i
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hdet,
        Matrix.toLpLin_one, LinearMap.id_apply]
    simpa only [hcomp] using isAbsolutelyContinuousOnIoc_comp_continuousLinearMap LVInv hVc
  · intro hc
    exact isAbsolutelyContinuousOnIoc_comp_continuousLinearMap LV hc

/-- Right Lebesgue point condition at $t = 0$:
$\lim_{\varepsilon \to 0^+} \varepsilon^{-1} \int_0^\varepsilon |f(s) - f(0)|\,ds = 0$
(`template.tex:512`). -/
def HasRightLebesguePointAtZero (f : ℝ → ℝ) : Prop :=
  Filter.Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ s in (0 : ℝ)..ε, |f s - f 0|)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- Definitional equation for `HasRightLebesguePointAtZero`. -/
theorem hasRightLebesguePointAtZero_def (f : ℝ → ℝ) :
    HasRightLebesguePointAtZero f ↔
      Filter.Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ s in (0 : ℝ)..ε, |f s - f 0|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  Iff.rfl

/-- Unfolding characterization of `HasRightLebesguePointAtZero`. -/
@[simp, grind =]
theorem hasRightLebesguePointAtZero_iff (f : ℝ → ℝ) :
    HasRightLebesguePointAtZero f ↔
      Filter.Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ s in (0 : ℝ)..ε, |f s - f 0|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  Iff.rfl

/-- Any function `f : ℝ → ℝ` that is right-continuous at `0` (and locally integrable on `(0, δ)`
for some `δ > 0`) has a right Lebesgue point at `0` (`template.tex:514`). -/
theorem hasRightLebesguePointAtZero_of_continuousWithinAt {f : ℝ → ℝ}
    (hf : ContinuousWithinAt f (Set.Ici 0) 0)
    (hint : ∃ δ > (0 : ℝ), IntervalIntegrable f volume 0 δ) :
    HasRightLebesguePointAtZero f := by
  rw [hasRightLebesguePointAtZero_iff, Metric.tendsto_nhds]
  intro η hη
  rcases hint with ⟨δ, hδ_pos, hδ_int⟩
  have hcont_mem : ∀ᶠ s in nhdsWithin 0 (Set.Ici 0), |f s - f 0| < η / 2 := by
    have ht := Metric.tendsto_nhds.mp hf (η / 2) (half_pos hη)
    simpa [Real.dist_eq] using ht
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcont_mem
  rcases hcont_mem with ⟨r, hr_pos, hr⟩
  have hmin_pos : 0 < min δ r := lt_min hδ_pos hr_pos
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨Set.Ioo 0 (min δ r), Ioo_mem_nhdsGT hmin_pos, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt_δ : ε < δ := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε_lt_r : ε < r := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hsub : Set.uIcc 0 ε ⊆ Set.uIcc 0 δ :=
    Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hε_pos.le, hε_lt_δ.le⟩))
  have hint_ε : IntervalIntegrable (fun s ↦ |f s - f 0|) volume 0 ε :=
    ((hδ_int.mono_set hsub).sub intervalIntegrable_const).abs
  have hle : ∫ s in (0 : ℝ)..ε, |f s - f 0| ≤ ∫ _ in (0 : ℝ)..ε, (η / 2 : ℝ) := by
    refine intervalIntegral.integral_mono_on hε_pos.le hint_ε intervalIntegrable_const fun s hs ↦ ?_
    have hs_dist : dist s 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 hε_lt_r
    exact (hr hs_dist hs.1).le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  have hnonneg : 0 ≤ ε⁻¹ * ∫ s in (0 : ℝ)..ε, |f s - f 0| := by
    refine mul_nonneg (inv_nonneg.mpr hε_pos.le) ?_
    exact intervalIntegral.integral_nonneg hε_pos.le fun s _ ↦ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  calc
    ε⁻¹ * ∫ s in (0 : ℝ)..ε, |f s - f 0|
      ≤ ε⁻¹ * (ε * (η / 2)) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε_pos.le)
    _ = η / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hε_pos.ne', one_mul]
    _ < η := half_lt_self hη

/-- Solution of the HiPPO-LegS ODE in the extended sense (`template.tex:547-549`):
$c$ is continuous on $[0, T]$, absolutely continuous on $(0, T]$, satisfies
$c'(t) = -t^{-1} A c(t) + t^{-1} B f(t)$ for a.e. $t \in (0, T]$, and $c(0) = c_0$. -/
def IsLegSSolution (N : ℕ) (T : ℝ) (f : ℝ → ℝ) (c₀ : EuclideanSpace ℝ (Fin N))
    (c : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ContinuousOn c (Set.Icc 0 T) ∧
    IsAbsolutelyContinuousOnIoc c T ∧
    (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 T)),
      deriv c t = -(t⁻¹ • Matrix.toEuclideanLin (legsMatrixA N) (c t)) +
        t⁻¹ • (f t • legsVecB N)) ∧
    c 0 = c₀

/-- Definitional equation for `IsLegSSolution`. -/
theorem isLegSSolution_def (N : ℕ) (T : ℝ) (f : ℝ → ℝ) (c₀ : EuclideanSpace ℝ (Fin N))
    (c : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsLegSSolution N T f c₀ c ↔
      ContinuousOn c (Set.Icc 0 T) ∧
        IsAbsolutelyContinuousOnIoc c T ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 T)),
          deriv c t = -(t⁻¹ • Matrix.toEuclideanLin (legsMatrixA N) (c t)) +
            t⁻¹ • (f t • legsVecB N)) ∧
        c 0 = c₀ :=
  Iff.rfl

/-- Unfolding characterization of `IsLegSSolution`. -/
@[simp, grind =]
theorem isLegSSolution_iff (N : ℕ) (T : ℝ) (f : ℝ → ℝ) (c₀ : EuclideanSpace ℝ (Fin N))
    (c : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsLegSSolution N T f c₀ c ↔
      ContinuousOn c (Set.Icc 0 T) ∧
        IsAbsolutelyContinuousOnIoc c T ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 T)),
          deriv c t = -(t⁻¹ • Matrix.toEuclideanLin (legsMatrixA N) (c t)) +
            t⁻¹ • (f t • legsVecB N)) ∧
        c 0 = c₀ :=
  Iff.rfl

end AnalyticalPredicates

end Papers.arxiv_2412_08595
