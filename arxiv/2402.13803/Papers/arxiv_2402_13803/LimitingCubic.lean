module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Collapse of inelastic hard spheres in dimension $d \geq 2$", arXiv:2402.13803,
   https://arxiv.org/abs/2402.13803, DOI: https://doi.org/10.1007/s00332-024-10082-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2402_13803.LimitingMatrix

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Polynomial and Cubic Factor of the Limiting Velocity Matrix

Formalization of the characteristic polynomial factorization, coefficient reciprocity, strict
monotonicity, real root localization, quadratic quotient discriminant, complex conjugate roots,
and Viète root-product bounds for the cubic factor $Q_{\overline{\mathfrak{A}}_\infty}(\lambda)$
of the restricted limiting velocity matrix $\overline{\mathfrak{A}}_\infty$ from Section 3.5 and
Appendix A of Théophile Dolmaire and Juan J. L. Velázquez, *Collapse of inelastic hard spheres in
dimension $d \geq 2$* (`arXiv:2402.13803v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_13803.limitingCubicPoly`, `limitingCubicPoly_def`,
  `charpoly_restrictedLimitingMat`, `charpoly_restrictedLimitingOp`,
  `limitingCubicPoly_coeff_reciprocity`.
- `Papers.arxiv_2402_13803.limitingCubicCritPt`, `limitingCubicCritPt_def`,
  `eval_derivative_limitingCubicPoly_pos`, `strictMono_eval_limitingCubicPoly`,
  `eval_limitingCubicPoly_neg_self`, `eval_limitingCubicPoly_neg_cube`.
- `Papers.arxiv_2402_13803.limitingRealRoot`, `limitingRealRoot_def`,
  `eval_limitingCubicPoly_eq_zero_iff`, `limitingRealRoot_bounds`.
- `Papers.arxiv_2402_13803.limitingQuadLinCoeff`, `limitingQuadConstCoeff`,
  `limitingCubicPoly_eq_mul_quad`, `limitingQuadDiscr_neg`.
- `Papers.arxiv_2402_13803.limitingComplexRootPlus`, `limitingComplexRootMinus`,
  `map_limitingCubicPoly_eq_mul_roots`, `viete_limitingCubicPoly_roots`,
  `limitingComplexRoots_bounds`.

## Source correspondence

Corresponds to `main.tex`, Section 3.5 and Appendix A:
- `\label{THEORSS3.5SpectMatricVitLm}`, `\eqref{EQUATSS3.5Alim_PolynCarac}`,
  `\eqref{EQUATSS3.5Alim_DetaiPCarQ}`, `\label{APPENSS___PolynChara_Alim}`:
  `limitingCubicPoly`, `charpoly_restrictedLimitingMat`, `charpoly_restrictedLimitingOp`.
- Remark (`main.tex`, lines 2078–2083): `limitingCubicPoly_coeff_reciprocity`.
- Cubic monotonicity and root bounds `\eqref{EQUATSS3.5Alim_ContrRacRL}`,
  `\eqref{EQUATSS3.5Alim_ContrRacCx}` (`main.tex`, lines 2008–2073):
  `eval_derivative_limitingCubicPoly_pos`, `strictMono_eval_limitingCubicPoly`,
  `limitingRealRoot_bounds`, `viete_limitingCubicPoly_roots`, `limitingComplexRoots_bounds`.
-/

public section

namespace Papers.arxiv_2402_13803

open Polynomial

/-! ### 1. Characteristic polynomial and coefficient reciprocity -/

section Charpoly

/-- Monic cubic factor $Q_{\overline{\mathfrak{A}}_\infty}(\lambda)$ of the characteristic
polynomial of the restricted limiting velocity matrix. -/
noncomputable def limitingCubicPoly (r : ℝ) : Polynomial ℝ :=
  X ^ 3 + C ((r ^ 3 - 9 * r ^ 2 + 171 * r - 11) / 64) * X ^ 2 +
    C ((-11 * r ^ 3 + 171 * r ^ 2 - 9 * r + 1) / 64) * X + C (r ^ 3)

theorem limitingCubicPoly_def (r : ℝ) :
    limitingCubicPoly r =
      X ^ 3 + C ((r ^ 3 - 9 * r ^ 2 + 171 * r - 11) / 64) * X ^ 2 +
        C ((-11 * r ^ 3 + 171 * r ^ 2 - 9 * r + 1) / 64) * X + C (r ^ 3) := by
  rfl

@[simp, grind =]
theorem eval_limitingCubicPoly (r x : ℝ) :
    (limitingCubicPoly r).eval x =
      x ^ 3 + (r ^ 3 - 9 * r ^ 2 + 171 * r - 11) / 64 * x ^ 2 +
        (-11 * r ^ 3 + 171 * r ^ 2 - 9 * r + 1) / 64 * x + r ^ 3 := by
  simp [limitingCubicPoly_def]

@[simp]
theorem coeff_limitingCubicPoly_zero (r : ℝ) :
    (limitingCubicPoly r).coeff 0 = r ^ 3 := by
  rw [limitingCubicPoly_def]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

@[simp]
theorem coeff_limitingCubicPoly_one (r : ℝ) :
    (limitingCubicPoly r).coeff 1 = (-11 * r ^ 3 + 171 * r ^ 2 - 9 * r + 1) / 64 := by
  rw [limitingCubicPoly_def]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

@[simp]
theorem coeff_limitingCubicPoly_two (r : ℝ) :
    (limitingCubicPoly r).coeff 2 = (r ^ 3 - 9 * r ^ 2 + 171 * r - 11) / 64 := by
  rw [limitingCubicPoly_def]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

@[simp]
theorem coeff_limitingCubicPoly_three (r : ℝ) :
    (limitingCubicPoly r).coeff 3 = 1 := by
  rw [limitingCubicPoly_def]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

/-- Coefficient reciprocity $a_1(1/r) = a_2(r) / r^3$ between the linear and quadratic
coefficients of `limitingCubicPoly`. -/
theorem limitingCubicPoly_coeff_reciprocity {r : ℝ} (hr : r ≠ 0) :
    (limitingCubicPoly (1 / r)).coeff 1 = (limitingCubicPoly r).coeff 2 / r ^ 3 := by
  rw [coeff_limitingCubicPoly_one, coeff_limitingCubicPoly_two]
  field_simp [hr]
  ring

private theorem sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem restrictedLimitingMat_entries (r : ℝ) :
    restrictedLimitingMat r 0 0 = (-r ^ 3 + 5 * r ^ 2 - 59 * r - 1) / 64 ∧
    restrictedLimitingMat r 0 1 = Real.sqrt 3 * (r + 1) / 8 ∧
    restrictedLimitingMat r 0 2 = (r ^ 2 - 4 * r - 5) / 16 ∧
    restrictedLimitingMat r 0 3 = -(Real.sqrt 3 * (r + 1) / 8) ∧
    restrictedLimitingMat r 1 0 = Real.sqrt 3 * (r ^ 3 + 3 * r ^ 2 + 11 * r + 9) / 64 ∧
    restrictedLimitingMat r 1 1 = (5 - 3 * r) / 8 ∧
    restrictedLimitingMat r 1 2 = -(Real.sqrt 3 * (r ^ 2 + 4 * r + 3) / 16) ∧
    restrictedLimitingMat r 1 3 = (3 * r + 3) / 8 ∧
    restrictedLimitingMat r 2 0 = (-r ^ 3 + 17 * r ^ 2 + 13 * r - 5) / 64 ∧
    restrictedLimitingMat r 2 1 = Real.sqrt 3 * (r + 1) / 8 ∧
    restrictedLimitingMat r 2 2 = (r ^ 2 - 16 * r - 1) / 16 ∧
    restrictedLimitingMat r 2 3 = -(Real.sqrt 3 * (r + 1) / 8) ∧
    restrictedLimitingMat r 3 0 = Real.sqrt 3 * (-r ^ 3 + r ^ 2 + 13 * r + 11) / 64 ∧
    restrictedLimitingMat r 3 1 = (3 * r + 3) / 8 ∧
    restrictedLimitingMat r 3 2 = Real.sqrt 3 * (r ^ 2 - 1) / 16 ∧
    restrictedLimitingMat r 3 3 = (5 - 3 * r) / 8 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem det_fin_four (B : Matrix (Fin 4) (Fin 4) ℝ) :
    B.det =
      B 0 0 * (B 1 1 * (B 2 2 * B 3 3 - B 2 3 * B 3 2) -
               B 1 2 * (B 2 1 * B 3 3 - B 2 3 * B 3 1) +
               B 1 3 * (B 2 1 * B 3 2 - B 2 2 * B 3 1)) -
      B 0 1 * (B 1 0 * (B 2 2 * B 3 3 - B 2 3 * B 3 2) -
               B 1 2 * (B 2 0 * B 3 3 - B 2 3 * B 3 0) +
               B 1 3 * (B 2 0 * B 3 2 - B 2 2 * B 3 0)) +
      B 0 2 * (B 1 0 * (B 2 1 * B 3 3 - B 2 3 * B 3 1) -
               B 1 1 * (B 2 0 * B 3 3 - B 2 3 * B 3 0) +
               B 1 3 * (B 2 0 * B 3 1 - B 2 1 * B 3 0)) -
      B 0 3 * (B 1 0 * (B 2 1 * B 3 2 - B 2 2 * B 3 1) -
               B 1 1 * (B 2 0 * B 3 2 - B 2 2 * B 3 0) +
               B 1 2 * (B 2 0 * B 3 1 - B 2 1 * B 3 0)) := by
  have h12 : Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
  have h21 : Fin.succAbove (2 : Fin 4) 1 = 1 := by decide
  have h22 : Fin.succAbove (2 : Fin 4) 2 = 3 := by decide
  have h31 : Fin.succAbove (3 : Fin 4) 1 = 1 := by decide
  have h32 : Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, h12, h21, h22, h31, h32]
  ring

/-- Characteristic polynomial factorization
$\chi_{\overline{\mathfrak{A}}_\infty}(\lambda) = (\lambda - 1)
Q_{\overline{\mathfrak{A}}_\infty}(\lambda)$ of the $4 \times 4$ restricted limiting velocity
matrix. -/
theorem charpoly_restrictedLimitingMat (r : ℝ) :
    (restrictedLimitingMat r).charpoly = (X - 1) * limitingCubicPoly r := by
  apply Polynomial.funext
  intro x
  rw [Matrix.eval_charpoly, eval_mul, eval_sub, eval_X, eval_one, eval_limitingCubicPoly,
    det_fin_four]
  rcases restrictedLimitingMat_entries r with
    ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.reduceEq,
    ↓reduceIte, h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
  set s := Real.sqrt 3
  have hs2 : s ^ 2 = 3 := sq_sqrt_three
  ring_nf
  rw [hs2]
  ring

/-- Characteristic polynomial of the restricted limiting velocity operator `restrictedLimitingOp`
on `planeSpanSubspace ω₁ ω₂` for any equilateral unit pair. -/
theorem charpoly_restrictedLimitingOp {d : ℕ} (r : ℝ) {ω₁ ω₂ ω₃ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) (hω₃ : ω₃ = ω₂ - ω₁) :
    (restrictedLimitingOp r ω₁ ω₂ ω₃ hω₃).charpoly = (X - 1) * limitingCubicPoly r := by
  rw [← LinearMap.charpoly_toMatrix (restrictedLimitingOp r ω₁ ω₂ ω₃ hω₃)
    (equilateralPlaneBasis h₁ h₂ h₃),
    toMatrix_restrictedLimitingOp r h₁ h₂ h₃ hω₃, charpoly_restrictedLimitingMat]

end Charpoly

/-! ### 2. Monotonicity and root localization of `limitingCubicPoly` -/

section CubicRoots

/-- Critical point $\lambda_c = (-r^3 + 9r^2 - 171r + 11) / 192$ at which the second derivative
of `limitingCubicPoly r` vanishes. -/
noncomputable def limitingCubicCritPt (r : ℝ) : ℝ :=
  (-r ^ 3 + 9 * r ^ 2 - 171 * r + 11) / 192

theorem limitingCubicCritPt_def (r : ℝ) :
    limitingCubicCritPt r = (-r ^ 3 + 9 * r ^ 2 - 171 * r + 11) / 192 := by
  rfl

private def auxQuartic (s : ℝ) : ℝ :=
  s ^ 4 - 24 * s ^ 3 + 528 * s ^ 2 - 2880 * s + 2304

private theorem auxQuartic_second_deriv_pos (s : ℝ) :
    12 * s ^ 2 - 144 * s + 1056 > 0 := by
  have h : 12 * s ^ 2 - 144 * s + 1056 = 12 * (s - 6) ^ 2 + 624 := by ring
  nlinarith [sq_nonneg (s - 6)]

private theorem auxQuartic_neg_on_Icc {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 2) :
    auxQuartic s < 0 := by
  rcases hs with ⟨hs₁, hs₂⟩
  have hdecomp : auxQuartic s =
      -71 * (2 - s) - 1520 * (s - 1) -
        (s - 1) * (2 - s) * ((s - 21 / 2) ^ 2 + 1411 / 4) := by
    dsimp [auxQuartic]; ring
  have hnonneg : 0 ≤ (s - 1) * (2 - s) * ((s - 21 / 2) ^ 2 + 1411 / 4) := by
    refine mul_nonneg (mul_nonneg (by linarith) (by linarith)) ?_
    nlinarith [sq_nonneg (s - 21 / 2)]
  linarith

private theorem eval_derivative_limitingCubicPoly_eq (r x : ℝ) :
    (Polynomial.derivative (limitingCubicPoly r)).eval x =
      3 * x ^ 2 + 2 * ((r ^ 3 - 9 * r ^ 2 + 171 * r - 11) / 64) * x +
        (-11 * r ^ 3 + 171 * r ^ 2 - 9 * r + 1) / 64 := by
  rw [limitingCubicPoly_def]
  simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_X, derivative_C,
    Nat.cast_ofNat, zero_mul, add_zero, mul_one, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    eval_zero]
  ring

/-- Completing-the-square identity for the derivative of `limitingCubicPoly r` at
`limitingCubicCritPt r`. -/
theorem eval_derivative_limitingCubicPoly_complete_sq (r x : ℝ) :
    (Polynomial.derivative (limitingCubicPoly r)).eval x =
      3 * (x - limitingCubicCritPt r) ^ 2 -
        (r + 1) ^ 2 / 12288 *
          ((r + 1) ^ 4 - 24 * (r + 1) ^ 3 + 528 * (r + 1) ^ 2 - 2880 * (r + 1) + 2304) := by
  rw [eval_derivative_limitingCubicPoly_eq, limitingCubicCritPt_def]
  ring

/-- Strict positivity of the derivative of `limitingCubicPoly r` across `ℝ` for every
`r ∈ [0, 1]`. -/
theorem eval_derivative_limitingCubicPoly_pos {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    (Polynomial.derivative (limitingCubicPoly r)).eval x > 0 := by
  rcases hr with ⟨hr₀, hr₁⟩
  have hq : auxQuartic (r + 1) < 0 := auxQuartic_neg_on_Icc ⟨by linarith, by linarith⟩
  have hsq : (Polynomial.derivative (limitingCubicPoly r)).eval x =
      3 * (x - limitingCubicCritPt r) ^ 2 - (r + 1) ^ 2 / 12288 * auxQuartic (r + 1) := by
    simpa [auxQuartic] using eval_derivative_limitingCubicPoly_complete_sq r x
  have hpos : 0 < (r + 1) ^ 2 / 12288 := by positivity
  nlinarith [sq_nonneg (x - limitingCubicCritPt r)]

/-- Strict monotonicity of `x ↦ (limitingCubicPoly r).eval x` on `ℝ` for `r ∈ [0, 1]`. -/
theorem strictMono_eval_limitingCubicPoly {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    StrictMono (fun x ↦ (limitingCubicPoly r).eval x) := by
  intro x y hxy
  have hdiff : (limitingCubicPoly r).eval y - (limitingCubicPoly r).eval x =
      (y - x) * ((Polynomial.derivative (limitingCubicPoly r)).eval ((x + y) / 2) +
        (y - x) ^ 2 / 4) := by
    rw [eval_limitingCubicPoly, eval_limitingCubicPoly, eval_derivative_limitingCubicPoly_eq]
    ring
  have hderiv : 0 < (Polynomial.derivative (limitingCubicPoly r)).eval ((x + y) / 2) :=
    eval_derivative_limitingCubicPoly_pos hr ((x + y) / 2)
  have hpos : 0 < (y - x) * ((Polynomial.derivative (limitingCubicPoly r)).eval ((x + y) / 2) +
      (y - x) ^ 2 / 4) :=
    mul_pos (sub_pos.mpr hxy) (by nlinarith [sq_nonneg (y - x)])
  linarith

/-- Exact factorization of `(limitingCubicPoly r).eval (-r)`. -/
theorem eval_limitingCubicPoly_neg_self (r : ℝ) :
    (limitingCubicPoly r).eval (-r) = r / 64 * (r - 1) * (r + 1) ^ 3 := by
  rw [eval_limitingCubicPoly]
  ring

/-- Negativity `(limitingCubicPoly r).eval (-r) < 0` for `0 < r < 1`. -/
theorem eval_limitingCubicPoly_neg_self_lt_zero {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    (limitingCubicPoly r).eval (-r) < 0 := by
  rw [eval_limitingCubicPoly_neg_self]
  have h1 : 0 < r / 64 := by positivity
  have h2 : 0 < (r + 1) ^ 3 := by positivity
  have h3 : r - 1 < 0 := by linarith
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h3) h2

/-- Exact factorization of `(limitingCubicPoly r).eval (-r ^ 3)`. -/
theorem eval_limitingCubicPoly_neg_cube (r : ℝ) :
    (limitingCubicPoly r).eval (-r ^ 3) =
      -(9 * r ^ 3 / 64) * (r - 1) * (r + 1) ^ 3 * (7 * r ^ 2 - 13 * r + 7) := by
  rw [eval_limitingCubicPoly]
  ring

/-- Strict positivity `(limitingCubicPoly r).eval (-r ^ 3) > 0` for `0 < r < 1`. -/
theorem eval_limitingCubicPoly_neg_cube_pos {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    (limitingCubicPoly r).eval (-r ^ 3) > 0 := by
  rw [eval_limitingCubicPoly_neg_cube]
  have h1 : 0 < (9 * r ^ 3 / 64) * (1 - r) * (r + 1) ^ 3 :=
    mul_pos (mul_pos (by positivity) (by linarith)) (by positivity)
  have h2 : 0 < 7 * r ^ 2 - 13 * r + 7 := by
    have hsq : 7 * r ^ 2 - 13 * r + 7 = 7 * (r - 13 / 14) ^ 2 + 27 / 28 := by ring
    nlinarith [sq_nonneg (r - 13 / 14)]
  have heq : -(9 * r ^ 3 / 64) * (r - 1) * (r + 1) ^ 3 * (7 * r ^ 2 - 13 * r + 7) =
      ((9 * r ^ 3 / 64) * (1 - r) * (r + 1) ^ 3) * (7 * r ^ 2 - 13 * r + 7) := by ring
  rw [heq]
  exact mul_pos h1 h2

/-- Existence of a real root of the monic cubic `limitingCubicPoly r` for every `r : ℝ`. -/
theorem exists_eval_limitingCubicPoly_eq_zero (r : ℝ) :
    ∃ x : ℝ, (limitingCubicPoly r).eval x = 0 := by
  set a₂ := (r ^ 3 - 9 * r ^ 2 + 171 * r - 11) / 64
  set a₁ := (-11 * r ^ 3 + 171 * r ^ 2 - 9 * r + 1) / 64
  set a₀ := r ^ 3
  set M := 1 + |a₂| + |a₁| + |a₀|
  have hM1 : 1 ≤ M := by
    have hnn : 0 ≤ |a₂| + |a₁| + |a₀| := by positivity
    dsimp [M]; linarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have ha₂ : -|a₂| * M ^ 2 ≤ a₂ * M ^ 2 ∧ a₂ * M ^ 2 ≤ |a₂| * M ^ 2 := by
    constructor <;> nlinarith [neg_abs_le a₂, le_abs_self a₂, sq_nonneg M]
  have ha₁ : -|a₁| * M ^ 2 ≤ a₁ * M ∧ a₁ * M ≤ |a₁| * M ^ 2 := by
    have habs : -|a₁| * M ≤ a₁ * M ∧ a₁ * M ≤ |a₁| * M := by
      constructor <;> nlinarith [neg_abs_le a₁, le_abs_self a₁]
    constructor <;> nlinarith [abs_nonneg a₁]
  have ha₀ : -|a₀| * M ^ 2 ≤ a₀ ∧ a₀ ≤ |a₀| * M ^ 2 := by
    constructor <;> nlinarith [neg_abs_le a₀, le_abs_self a₀, abs_nonneg a₀]
  have hsum : (|a₂| + |a₁| + |a₀|) * M ^ 2 = M ^ 3 - M ^ 2 := by
    have hMdef : |a₂| + |a₁| + |a₀| = M - 1 := by dsimp [M]; ring
    rw [hMdef]; ring
  have hneg : (limitingCubicPoly r).eval (-M) < 0 := by
    have hev : (limitingCubicPoly r).eval (-M) = -M ^ 3 + a₂ * M ^ 2 - a₁ * M + a₀ := by
      rw [eval_limitingCubicPoly]; ring
    linarith
  have hpos : 0 < (limitingCubicPoly r).eval M := by
    have hev : (limitingCubicPoly r).eval M = M ^ 3 + a₂ * M ^ 2 + a₁ * M + a₀ := by
      rw [eval_limitingCubicPoly]
    linarith
  have hmem : (0 : ℝ) ∈ (fun x ↦ (limitingCubicPoly r).eval x) '' Set.Ioo (-M) M :=
    intermediate_value_Ioo (by linarith) (limitingCubicPoly r).continuous.continuousOn
      ⟨hneg, hpos⟩
  rcases hmem with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- Real root $\lambda_0(r)$ of `limitingCubicPoly r` (unique whenever `r ∈ [0, 1]`). -/
noncomputable def limitingRealRoot (r : ℝ) : ℝ :=
  Classical.choose (exists_eval_limitingCubicPoly_eq_zero r)

theorem limitingRealRoot_def (r : ℝ) :
    limitingRealRoot r = Classical.choose (exists_eval_limitingCubicPoly_eq_zero r) := by
  rfl

@[grind =]
theorem eval_limitingRealRoot (r : ℝ) :
    (limitingCubicPoly r).eval (limitingRealRoot r) = 0 :=
  Classical.choose_spec (exists_eval_limitingCubicPoly_eq_zero r)

/-- Uniqueness of the real root `limitingRealRoot r` of `limitingCubicPoly r` for `r ∈ [0, 1]`. -/
theorem eval_limitingCubicPoly_eq_zero_iff {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    (limitingCubicPoly r).eval x = 0 ↔ x = limitingRealRoot r := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ eval_limitingRealRoot r⟩
  exact (strictMono_eval_limitingCubicPoly hr).injective (hx.trans (eval_limitingRealRoot r).symm)

/-- Strict localization $-1 < -r < \lambda_0(r) < -r^3 < 0$ of the real root for $0 < r < 1$. -/
theorem limitingRealRoot_bounds {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    -1 < -r ∧ -r < limitingRealRoot r ∧ limitingRealRoot r < -r ^ 3 ∧ -r ^ 3 < 0 := by
  have hmono := strictMono_eval_limitingCubicPoly ⟨hr₀.le, hr₁.le⟩
  have hlt1 : -r < limitingRealRoot r := by
    apply hmono.lt_iff_lt.mp
    rw [eval_limitingRealRoot]
    exact eval_limitingCubicPoly_neg_self_lt_zero hr₀ hr₁
  have hlt2 : limitingRealRoot r < -r ^ 3 := by
    apply hmono.lt_iff_lt.mp
    rw [eval_limitingRealRoot]
    exact eval_limitingCubicPoly_neg_cube_pos hr₀ hr₁
  exact ⟨by linarith, hlt1, hlt2, by linarith [pow_pos hr₀ 3]⟩

/-- Linear coefficient of the monic quadratic quotient of `limitingCubicPoly r` by
`X - C (limitingRealRoot r)`. -/
noncomputable def limitingQuadLinCoeff (r : ℝ) : ℝ :=
  limitingRealRoot r + (r ^ 3 - 9 * r ^ 2 + 171 * r - 11) / 64

/-- Constant coefficient of the monic quadratic quotient of `limitingCubicPoly r` by
`X - C (limitingRealRoot r)`. -/
noncomputable def limitingQuadConstCoeff (r : ℝ) : ℝ :=
  limitingRealRoot r ^ 2 + (r ^ 3 - 9 * r ^ 2 + 171 * r - 11) / 64 * limitingRealRoot r +
    (-11 * r ^ 3 + 171 * r ^ 2 - 9 * r + 1) / 64

theorem limitingQuadLinCoeff_def (r : ℝ) :
    limitingQuadLinCoeff r = limitingRealRoot r + (r ^ 3 - 9 * r ^ 2 + 171 * r - 11) / 64 := by
  rfl

theorem limitingQuadConstCoeff_def (r : ℝ) :
    limitingQuadConstCoeff r =
      limitingRealRoot r ^ 2 + (r ^ 3 - 9 * r ^ 2 + 171 * r - 11) / 64 * limitingRealRoot r +
        (-11 * r ^ 3 + 171 * r ^ 2 - 9 * r + 1) / 64 := by
  rfl

/-- Exact factorization of `limitingCubicPoly r` over `ℝ` into `X - C (limitingRealRoot r)` times
a monic quadratic polynomial. -/
theorem limitingCubicPoly_eq_mul_quad (r : ℝ) :
    limitingCubicPoly r =
      (X - C (limitingRealRoot r)) *
        (X ^ 2 + C (limitingQuadLinCoeff r) * X + C (limitingQuadConstCoeff r)) := by
  apply Polynomial.funext
  intro x
  have h0 : (limitingCubicPoly r).eval (limitingRealRoot r) = 0 := eval_limitingRealRoot r
  rw [eval_limitingCubicPoly] at h0 ⊢
  simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_pow,
    limitingQuadLinCoeff_def, limitingQuadConstCoeff_def]
  linear_combination h0

theorem limitingQuadConstCoeff_mul_neg_realRoot (r : ℝ) :
    (-limitingRealRoot r) * limitingQuadConstCoeff r = r ^ 3 := by
  have h0 := eval_limitingRealRoot r
  rw [eval_limitingCubicPoly] at h0
  rw [limitingQuadConstCoeff_def]
  linear_combination -h0

/-- Formula $q(r) = r^3 / (-\lambda_0(r))$ for the constant term of the quadratic quotient when
$0 < r < 1$. -/
theorem limitingQuadConstCoeff_eq_div {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    limitingQuadConstCoeff r = r ^ 3 / (-limitingRealRoot r) := by
  have hb := limitingRealRoot_bounds hr₀ hr₁
  have hne : -limitingRealRoot r ≠ 0 := by linarith
  rw [eq_div_iff hne, mul_comm]
  exact limitingQuadConstCoeff_mul_neg_realRoot r

/-- Strict negativity of the discriminant $p(r)^2 - 4 q(r) < 0$ of the quadratic factor for
$r \in [0, 1]$. -/
theorem limitingQuadDiscr_neg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    limitingQuadLinCoeff r ^ 2 - 4 * limitingQuadConstCoeff r < 0 := by
  have hpos_quad : ∀ x : ℝ,
      0 < x ^ 2 + limitingQuadLinCoeff r * x + limitingQuadConstCoeff r := by
    intro x
    have hfac : (limitingCubicPoly r).eval x =
        (x - limitingRealRoot r) *
          (x ^ 2 + limitingQuadLinCoeff r * x + limitingQuadConstCoeff r) := by
      conv_lhs => rw [limitingCubicPoly_eq_mul_quad r]
      simp
    rcases lt_trichotomy x (limitingRealRoot r) with hlt | rfl | hgt
    · have hval : (limitingCubicPoly r).eval x < 0 := by
        rw [← eval_limitingRealRoot r]
        exact strictMono_eval_limitingCubicPoly hr hlt
      rw [hfac] at hval
      nlinarith
    · have hderiv := eval_derivative_limitingCubicPoly_pos hr (limitingRealRoot r)
      rw [eval_derivative_limitingCubicPoly_eq] at hderiv
      rw [limitingQuadLinCoeff_def, limitingQuadConstCoeff_def]
      linarith
    · have hval : 0 < (limitingCubicPoly r).eval x := by
        rw [← eval_limitingRealRoot r]
        exact strictMono_eval_limitingCubicPoly hr hgt
      rw [hfac] at hval
      nlinarith
  have hmin := hpos_quad (-limitingQuadLinCoeff r / 2)
  linarith

/-- Complex root $\lambda_i^+(r)$ of `limitingCubicPoly r` in the upper half-plane. -/
noncomputable def limitingComplexRootPlus (r : ℝ) : ℂ :=
  ⟨-limitingQuadLinCoeff r / 2,
    Real.sqrt (4 * limitingQuadConstCoeff r - limitingQuadLinCoeff r ^ 2) / 2⟩

/-- Complex conjugate root $\lambda_i^-(r) = \overline{\lambda_i^+(r)}$ in the lower
half-plane. -/
noncomputable def limitingComplexRootMinus (r : ℝ) : ℂ :=
  ⟨-limitingQuadLinCoeff r / 2,
    -(Real.sqrt (4 * limitingQuadConstCoeff r - limitingQuadLinCoeff r ^ 2) / 2)⟩

theorem limitingComplexRootPlus_def (r : ℝ) :
    limitingComplexRootPlus r =
      ⟨-limitingQuadLinCoeff r / 2,
        Real.sqrt (4 * limitingQuadConstCoeff r - limitingQuadLinCoeff r ^ 2) / 2⟩ := by
  rfl

theorem limitingComplexRootMinus_def (r : ℝ) :
    limitingComplexRootMinus r =
      ⟨-limitingQuadLinCoeff r / 2,
        -(Real.sqrt (4 * limitingQuadConstCoeff r - limitingQuadLinCoeff r ^ 2) / 2)⟩ := by
  rfl

@[simp, grind =]
theorem limitingComplexRootPlus_re (r : ℝ) :
    (limitingComplexRootPlus r).re = -limitingQuadLinCoeff r / 2 := by
  rfl

@[simp, grind =]
theorem limitingComplexRootPlus_im (r : ℝ) :
    (limitingComplexRootPlus r).im =
      Real.sqrt (4 * limitingQuadConstCoeff r - limitingQuadLinCoeff r ^ 2) / 2 := by
  rfl

@[simp, grind =]
theorem limitingComplexRootMinus_re (r : ℝ) :
    (limitingComplexRootMinus r).re = -limitingQuadLinCoeff r / 2 := by
  rfl

@[simp, grind =]
theorem limitingComplexRootMinus_im (r : ℝ) :
    (limitingComplexRootMinus r).im =
      -(Real.sqrt (4 * limitingQuadConstCoeff r - limitingQuadLinCoeff r ^ 2) / 2) := by
  rfl

@[simp]
theorem conj_limitingComplexRootPlus (r : ℝ) :
    starRingEnd ℂ (limitingComplexRootPlus r) = limitingComplexRootMinus r := by
  apply Complex.ext <;> simp

@[simp]
theorem conj_limitingComplexRootMinus (r : ℝ) :
    starRingEnd ℂ (limitingComplexRootMinus r) = limitingComplexRootPlus r := by
  apply Complex.ext <;> simp

/-- Strict positivity of `(limitingComplexRootPlus r).im` for `r ∈ [0, 1]`. -/
theorem limitingComplexRootPlus_im_pos {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (limitingComplexRootPlus r).im > 0 := by
  rw [limitingComplexRootPlus_im]
  have hdisc : 0 < 4 * limitingQuadConstCoeff r - limitingQuadLinCoeff r ^ 2 := by
    linarith [limitingQuadDiscr_neg hr]
  exact half_pos (Real.sqrt_pos.mpr hdisc)

/-- Strict negativity of `(limitingComplexRootMinus r).im` for `r ∈ [0, 1]`. -/
theorem limitingComplexRootMinus_im_neg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (limitingComplexRootMinus r).im < 0 := by
  rw [limitingComplexRootMinus_im, neg_lt_zero]
  exact limitingComplexRootPlus_im_pos hr

/-- Squared modulus identity `‖limitingComplexRootPlus r‖ ^ 2 = limitingQuadConstCoeff r` for
`r ∈ [0, 1]`. -/
theorem sq_norm_limitingComplexRootPlus {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ‖limitingComplexRootPlus r‖ ^ 2 = limitingQuadConstCoeff r := by
  have hdisc : 0 ≤ 4 * limitingQuadConstCoeff r - limitingQuadLinCoeff r ^ 2 := by
    linarith [limitingQuadDiscr_neg hr]
  rw [Complex.sq_norm, Complex.normSq_apply, limitingComplexRootPlus_re,
    limitingComplexRootPlus_im]
  have hsq : Real.sqrt (4 * limitingQuadConstCoeff r - limitingQuadLinCoeff r ^ 2) ^ 2 =
      4 * limitingQuadConstCoeff r - limitingQuadLinCoeff r ^ 2 := Real.sq_sqrt hdisc
  linear_combination hsq / 4

/-- Equal moduli of the conjugate roots `limitingComplexRootPlus r` and
`limitingComplexRootMinus r`. -/
theorem norm_limitingComplexRootPlus_eq_minus (r : ℝ) :
    ‖limitingComplexRootPlus r‖ = ‖limitingComplexRootMinus r‖ := by
  rw [← conj_limitingComplexRootPlus, Complex.norm_conj]

/-- Complete linear factorization of `limitingCubicPoly r` over `ℂ` for `r ∈ [0, 1]`. -/
theorem map_limitingCubicPoly_eq_mul_roots {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (limitingCubicPoly r).map (algebraMap ℝ ℂ) =
      (X - C (limitingRealRoot r : ℂ)) * (X - C (limitingComplexRootPlus r)) *
        (X - C (limitingComplexRootMinus r)) := by
  have hdisc : 0 ≤ 4 * limitingQuadConstCoeff r - limitingQuadLinCoeff r ^ 2 := by
    linarith [limitingQuadDiscr_neg hr]
  have hsum : limitingComplexRootPlus r + limitingComplexRootMinus r =
      -(limitingQuadLinCoeff r : ℂ) := by
    apply Complex.ext <;> simp
  have hprod : limitingComplexRootPlus r * limitingComplexRootMinus r =
      (limitingQuadConstCoeff r : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, limitingComplexRootPlus_re, limitingComplexRootMinus_re,
        limitingComplexRootPlus_im, limitingComplexRootMinus_im, Complex.ofReal_re]
      have hsq : Real.sqrt (4 * limitingQuadConstCoeff r - limitingQuadLinCoeff r ^ 2) ^ 2 =
          4 * limitingQuadConstCoeff r - limitingQuadLinCoeff r ^ 2 := Real.sq_sqrt hdisc
      linear_combination hsq / 4
    · simp only [Complex.mul_im, limitingComplexRootPlus_re, limitingComplexRootMinus_re,
        limitingComplexRootPlus_im, limitingComplexRootMinus_im, Complex.ofReal_im]
      ring
  have hquad : (X - C (limitingComplexRootPlus r)) * (X - C (limitingComplexRootMinus r)) =
      X ^ 2 + C (limitingQuadLinCoeff r : ℂ) * X + C (limitingQuadConstCoeff r : ℂ) := by
    calc (X - C (limitingComplexRootPlus r)) * (X - C (limitingComplexRootMinus r))
        = X ^ 2 - C (limitingComplexRootPlus r + limitingComplexRootMinus r) * X +
            C (limitingComplexRootPlus r * limitingComplexRootMinus r) := by
          simp only [map_add, map_mul]; ring
      _ = X ^ 2 + C (limitingQuadLinCoeff r : ℂ) * X + C (limitingQuadConstCoeff r : ℂ) := by
          rw [hsum, hprod, map_neg]; ring
  rw [limitingCubicPoly_eq_mul_quad r, Polynomial.map_mul, mul_assoc, hquad]
  simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

/-- Viète's root-product relation $|\lambda_0(r)| \cdot |\lambda_i^+(r)|^2 = r^3$ for
$0 < r < 1$. -/
theorem viete_limitingCubicPoly_roots {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    |limitingRealRoot r| * ‖limitingComplexRootPlus r‖ ^ 2 = r ^ 3 := by
  have hb := limitingRealRoot_bounds hr₀ hr₁
  have habs : |limitingRealRoot r| = -limitingRealRoot r := abs_of_neg (by linarith)
  rw [habs, sq_norm_limitingComplexRootPlus ⟨hr₀.le, hr₁.le⟩]
  exact limitingQuadConstCoeff_mul_neg_realRoot r

/-- Modulus ordering $0 < |\lambda_0(r)| < |\lambda_i^+(r)| = |\lambda_i^-(r)| < 1$ of the three
roots of `limitingCubicPoly r` for $0 < r < 1$. -/
theorem limitingComplexRoots_bounds {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    0 < |limitingRealRoot r| ∧ |limitingRealRoot r| < ‖limitingComplexRootPlus r‖ ∧
      ‖limitingComplexRootPlus r‖ = ‖limitingComplexRootMinus r‖ ∧
      ‖limitingComplexRootPlus r‖ < 1 := by
  rcases limitingRealRoot_bounds hr₀ hr₁ with ⟨_, hgt_r, hlt_r3, hneg_r3⟩
  have habs_eq : |limitingRealRoot r| = -limitingRealRoot r := abs_of_neg (by linarith)
  have habs_pos : 0 < |limitingRealRoot r| := by linarith
  have habs_lt_r : |limitingRealRoot r| < r := by linarith
  have hr3_lt_abs : r ^ 3 < |limitingRealRoot r| := by linarith
  have hviete := viete_limitingCubicPoly_roots hr₀ hr₁
  have hnorm_lt_one : ‖limitingComplexRootPlus r‖ < 1 := by
    have hsq_lt : ‖limitingComplexRootPlus r‖ ^ 2 < 1 := by nlinarith
    nlinarith [norm_nonneg (limitingComplexRootPlus r)]
  have habs_lt_norm : |limitingRealRoot r| < ‖limitingComplexRootPlus r‖ := by
    have hcube : |limitingRealRoot r| ^ 3 < r ^ 3 :=
      pow_lt_pow_left₀ habs_lt_r habs_pos.le (by decide)
    have hsq_lt : |limitingRealRoot r| ^ 2 < ‖limitingComplexRootPlus r‖ ^ 2 := by
      have hmul : |limitingRealRoot r| * |limitingRealRoot r| ^ 2 <
          |limitingRealRoot r| * ‖limitingComplexRootPlus r‖ ^ 2 := by
        calc |limitingRealRoot r| * |limitingRealRoot r| ^ 2
            = |limitingRealRoot r| ^ 3 := by ring
          _ < r ^ 3 := hcube
          _ = |limitingRealRoot r| * ‖limitingComplexRootPlus r‖ ^ 2 := hviete.symm
      exact lt_of_mul_lt_mul_left hmul habs_pos.le
    nlinarith [norm_nonneg (limitingComplexRootPlus r)]
  exact ⟨habs_pos, habs_lt_norm, norm_limitingComplexRootPlus_eq_minus r, hnorm_lt_one⟩

end CubicRoots

end Papers.arxiv_2402_13803
