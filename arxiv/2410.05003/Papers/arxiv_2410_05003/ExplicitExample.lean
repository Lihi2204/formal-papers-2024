module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Grandati, Christiane Quesne, "$m$-step
   rational extensions of the trigonometric Darboux-Pöschl-Teller potential based on para-Jacobi
   polynomials", arXiv:2410.05003, https://arxiv.org/abs/2410.05003. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ParaJacobi
public import Papers.arxiv_2410_05003.Basic
public import Papers.arxiv_2410_05003.SpectralTools

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Explicit `N = M = 3` Two-Step Rational Extension and Spectral Witness

Formalizes Section V.C of `arXiv:2410.05003v2` (*"$m$-step rational extensions of the trigonometric
Darboux–Pöschl–Teller potential based on para-Jacobi polynomials"*, Yves Grandati and Christiane
Quesne, J. Math. Phys. 66 (2025) 102101) for the explicit two-step state-adding chain with
`N = M = 3` and `(n₁, n₂) = (4, 3)`:

1. **Critical thresholds, para-Jacobi seeds, and TDPT baseline (Eqs. (5.35)–(5.38))**:
   `example_critParams`, `example_paraJacobi_p3`, `example_paraJacobi_p4`,
   `example_paraJacobi_p5`, `example_tdptPotential_1_1`, `example_tdptStepEnergy_3_3_2`,
   `example_tdptNegEnergy_3_3_4`, and `example_tdptNegEnergy_3_3_3`.
2. **Wronskian polynomial `Ω`, auxiliary polynomials `A, B`, and extended potential `V^{(-5,-4)}`**:
   `exampleOmegaPoly`, `exampleAPoly`, `exampleBPoly`, `exampleOmegaPoly_eq_polyWronskian`,
   `derivative_exampleOmegaPoly`, `exampleBPoly_eq`, `examplePotential54`, and
   `examplePotential54_eq_crum` (Eqs. (5.39)–(5.42)).
3. **Two-step regularity strip (Eq. (5.43))**:
   `paraJacobi4_neg_of_mem_Icc`, `paraJacobi4_ne_zero_Icc_iff`,
   `exampleOmega_ne_zero_Icc_iff_of_step1`, and `exampleOmega_ne_zero_Icc_iff` characterizing
   `(-2 < λ₁ < 0) ∧ (0 < λ₂ < 3)`.
4. **Joint non-vacuity and full `L²` spectral witness at `(λ₁, λ₂) = (-1, 1)`**:
   `exampleOmega_witness_neg`, `example_seed_witness`, `continuousOn_examplePotential54`,
   `exampleEOP`, `exampleEigenEnergy`, `exampleEigenPoly`, `exampleEigenWave`,
   `schrodingerOp_exampleEigenWave`, and `example_full_spectral_witness`.

## Source correspondence

* `arXiv:2410.05003v2` (J. Math. Phys. 66 (2025) 102101), Section V.C:
  - Eq. (5.35): `example_critParams`.
  - Eq. (5.36): `example_paraJacobi_p3`, `example_paraJacobi_p4`, `example_paraJacobi_p5`.
  - Eqs. (5.37)–(5.39): `example_tdptPotential_1_1`, `example_tdptStepEnergy_3_3_2`,
    `example_tdptNegEnergy_3_3_4`, `example_tdptNegEnergy_3_3_3`.
  - Eqs. (5.40)–(5.42): `exampleOmegaPoly`, `exampleAPoly`, `exampleBPoly`,
    `exampleOmegaPoly_eq_polyWronskian`, `derivative_exampleOmegaPoly`, `exampleBPoly_eq`,
    `examplePotential54`, `examplePotential54_eq_crum`.
  - Eq. (5.43) & Fig. 1: `exampleOmega_ne_zero_Icc_iff`, `exampleOmega_witness_neg`,
    `example_seed_witness`, `example_full_spectral_witness`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Polynomial Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2410_05003

/-! ### 1. Critical Thresholds, Explicit Para-Jacobi Seeds, and TDPT Baseline -/

/-- Explicit critical regularity thresholds for `N = M = 3` and `n ∈ {3, 4, 5}` (Eq. (5.35)):
`λ_3^{(3,3)} = 3`, `λ_4^{(3,3)} = 2`, and `λ_5^{(3,3)} = 1 / 6`. -/
theorem example_critParams :
    Polynomial.paraJacobiCritParam ℝ 3 3 3 = 3 ∧
      Polynomial.paraJacobiCritParam ℝ 3 3 4 = 2 ∧
      Polynomial.paraJacobiCritParam ℝ 3 3 5 = 1 / 6 := by
  simp only [Polynomial.paraJacobiCritParam_def]
  norm_num [Nat.factorial]

private lemma jacobiPoly_neg3_3_1 :
    Polynomial.jacobiPoly ℝ (-3) 3 1 = X - 3 := by
  rw [Polynomial.jacobiPoly_one]
  norm_num
  simp only [map_ofNat]
  ring

private lemma jacobiPoly_neg3_neg3_1 :
    Polynomial.jacobiPoly ℝ (-3) (-3) 1 = -2 * X := by
  rw [Polynomial.jacobiPoly_one]
  norm_num
  simp only [map_ofNat]

private lemma jacobiPoly_neg3_neg3_2 :
    Polynomial.jacobiPoly ℝ (-3) (-3) 2 = C (3 / 4 : ℝ) * X ^ 2 + C (1 / 4 : ℝ) := by
  have hc1 : Ring.choose (-1 : ℝ) 2 = 1 := by
    rw [Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
    norm_num
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Ring.choose_natCast]
    norm_num [Nat.choose]
  have hc2 : Ring.choose (-2 : ℝ) 2 = 3 := by
    rw [Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
    norm_num
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Ring.choose_natCast]
    norm_num [Nat.choose]
  rw [Polynomial.jacobiPoly_eq_sum_sub_one]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Ring.choose_zero_right]
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one]
  norm_num
  rw [hc1, hc2]
  ring

private lemma jacobiPoly_neg3_3_2 :
    Polynomial.jacobiPoly ℝ (-3) 3 2 =
      C (3 / 2 : ℝ) * X ^ 2 - C (9 / 2 : ℝ) * X + 4 := by
  have hc1 : Ring.choose (-1 : ℝ) 2 = 1 := by
    rw [Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
    norm_num
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Ring.choose_natCast]
    norm_num [Nat.choose]
  have hc2 : Ring.choose (4 : ℝ) 2 = 6 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Ring.choose_natCast]
    norm_num [Nat.choose]
  rw [Polynomial.jacobiPoly_eq_sum_sub_one]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Ring.choose_zero_right]
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat]
  norm_num
  rw [hc1, hc2]
  ring

/-- Explicit para-Jacobi polynomial `p_3^{(-3,-3)}(X; λ)` (Eq. (5.36)). -/
theorem example_paraJacobi_p3 (lam : ℝ) :
    Polynomial.paraJacobiPoly ℝ 3 3 3 lam =
      X ^ 3 + C (3 - 2 * lam) * X ^ 2 + 3 * X + C (1 - 2 / 3 * lam) := by
  rw [Polynomial.paraJacobiPoly_eq_jacobiPoly_of_lt ℝ 3 3 3
    (by decide) (by decide) (by decide) lam]
  norm_num [Nat.factorial]
  rw [jacobiPoly_neg3_neg3_2]
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C,
    eval_one, eval_ofNat]
  ring

/-- Explicit para-Jacobi polynomial `p_4^{(-3,-3)}(X; λ)` (Eq. (5.36)). -/
theorem example_paraJacobi_p4 (lam : ℝ) :
    Polynomial.paraJacobiPoly ℝ 3 3 4 lam =
      X ^ 4 - 6 * X ^ 2 - C (8 * (lam + 1)) * X - 3 := by
  rw [Polynomial.paraJacobiPoly_eq_jacobiPoly_of_lt ℝ 3 3 4
    (by decide) (by decide) (by decide) lam]
  norm_num [Nat.factorial]
  rw [jacobiPoly_neg3_3_1, jacobiPoly_neg3_neg3_1]
  simp only [map_ofNat]
  ring

/-- Explicit para-Jacobi polynomial `p_5^{(-3,-3)}(X; λ)` (Eq. (5.36)). -/
theorem example_paraJacobi_p5 (lam : ℝ) :
    Polynomial.paraJacobiPoly ℝ 3 3 5 lam =
      X ^ 5 - C (10 / 3) * X ^ 3 + 5 * X + C (8 * (1 / 3 - 4 * lam)) := by
  rw [Polynomial.paraJacobiPoly_eq_jacobiPoly_of_lt ℝ 3 3 5
    (by decide) (by decide) (by decide) lam]
  norm_num [Nat.factorial]
  rw [jacobiPoly_neg3_3_2]
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C,
    eval_one, eval_ofNat]
  ring

/-- Two-step shifted TDPT baseline potential `V(x; 1, 1) = 3 / (1 - cos² 2x) - 9` on `(0, π/2)`
(Eq. (5.38)). -/
theorem example_tdptPotential_1_1 {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    tdptPotential 1 1 x = 3 / (1 - Real.cos (2 * x) ^ 2) - 9 := by
  rw [tdptPotential_eq_cos_two_mul]
  have h1 : 1 - Real.cos (2 * x) ≠ 0 := (one_sub_cos_two_mul_pos hx).ne'
  have h2 : 1 + Real.cos (2 * x) ≠ 0 := (one_add_cos_two_mul_pos hx).ne'
  have h12 : 1 - Real.cos (2 * x) ^ 2 ≠ 0 := by
    rw [show 1 - Real.cos (2 * x) ^ 2 = (1 - Real.cos (2 * x)) * (1 + Real.cos (2 * x)) by ring]
    exact mul_ne_zero h1 h2
  field_simp [h1, h2, h12]
  ring

/-- Two-step shape-invariance energy shift `E_{-2}(3, 3) = -40` (Eq. (5.38)). -/
theorem example_tdptStepEnergy_3_3_2 : tdptStepEnergy 3 3 2 = -40 := by
  rw [tdptStepEnergy_def]
  norm_num

/-- First seed energy `E_{-5}(3, 3) = -40` for `N = M = 3, n₁ = 4`. -/
theorem example_tdptNegEnergy_3_3_4 : tdptNegEnergy 3 3 4 = -40 := by
  rw [tdptNegEnergy_def]
  norm_num

/-- Second seed energy `E_{-4}(3, 3) = -48` for `N = M = 3, n₂ = 3`. -/
theorem example_tdptNegEnergy_3_3_3 : tdptNegEnergy 3 3 3 = -48 := by
  rw [tdptNegEnergy_def]
  norm_num

/-! ### 2. Explicit Polynomials `Ω, A, B` and Extended Potential `V^{(-5,-4)}` -/

/-- Wronskian polynomial `Ω(X; λ₁, λ₂) = W(p_4^{(-3,-3)}(·; λ₁), p_3^{(-3,-3)}(·; λ₂))`
for `N = M = 3, (n₁, n₂) = (4, 3)` (Eq. (5.40)). -/
def exampleOmegaPoly (lam₁ lam₂ : ℝ) : ℝ[X] :=
  -X ^ 6 + C (4 * lam₂ - 6) * X ^ 5 - 15 * X ^ 4 +
    C (8 / 3 * lam₂ - 16 * lam₁ - 20) * X ^ 3 +
    C (16 * lam₂ * lam₁ - 24 * lam₁ + 16 * lam₂ - 15) * X ^ 2 +
    C (4 * lam₂ - 6) * X +
    C (8 * lam₁ - 16 / 3 * lam₂ - 16 / 3 * lam₁ * lam₂ - 1)

/-- Definitional expansion of `exampleOmegaPoly`. -/
theorem exampleOmegaPoly_def (lam₁ lam₂ : ℝ) :
    exampleOmegaPoly lam₁ lam₂ =
      -X ^ 6 + C (4 * lam₂ - 6) * X ^ 5 - 15 * X ^ 4 +
        C (8 / 3 * lam₂ - 16 * lam₁ - 20) * X ^ 3 +
        C (16 * lam₂ * lam₁ - 24 * lam₁ + 16 * lam₂ - 15) * X ^ 2 +
        C (4 * lam₂ - 6) * X +
        C (8 * lam₁ - 16 / 3 * lam₂ - 16 / 3 * lam₁ * lam₂ - 1) :=
  rfl

/-- Auxiliary degree-5 polynomial `A(X; λ₁, λ₂) = -(1/2) Ω'(X; λ₁, λ₂)` (Eq. (5.42)). -/
def exampleAPoly (lam₁ lam₂ : ℝ) : ℝ[X] :=
  3 * X ^ 5 + C (15 - 10 * lam₂) * X ^ 4 + 30 * X ^ 3 +
    C (24 * lam₁ - 4 * lam₂ + 30) * X ^ 2 +
    C (24 * lam₁ - 16 * lam₂ - 16 * lam₂ * lam₁ + 15) * X -
    C (2 * lam₂ - 3)

/-- Definitional expansion of `exampleAPoly`. -/
theorem exampleAPoly_def (lam₁ lam₂ : ℝ) :
    exampleAPoly lam₁ lam₂ =
      3 * X ^ 5 + C (15 - 10 * lam₂) * X ^ 4 + 30 * X ^ 3 +
        C (24 * lam₁ - 4 * lam₂ + 30) * X ^ 2 +
        C (24 * lam₁ - 16 * lam₂ - 16 * lam₂ * lam₁ + 15) * X -
        C (2 * lam₂ - 3) :=
  rfl

/-- Auxiliary degree-6 polynomial `B(X; λ₁, λ₂) = X A(X; λ₁, λ₂) - (1 - X²) A'(X; λ₁, λ₂)`
(Eq. (5.42)). -/
def exampleBPoly (lam₁ lam₂ : ℝ) : ℝ[X] :=
  18 * X ^ 6 - C (50 * lam₂ - 75) * X ^ 5 + 105 * X ^ 4 +
    C (28 * lam₂ + 72 * lam₁ + 30) * X ^ 3 +
    C (48 * lam₁ - 32 * lam₂ - 32 * lam₂ * lam₁ - 60) * X ^ 2 +
    C (6 * lam₂ - 48 * lam₁ - 57) * X +
    C (16 * lam₂ - 24 * lam₁ + 16 * lam₁ * lam₂ - 15)

/-- Definitional expansion of `exampleBPoly`. -/
theorem exampleBPoly_def (lam₁ lam₂ : ℝ) :
    exampleBPoly lam₁ lam₂ =
      18 * X ^ 6 - C (50 * lam₂ - 75) * X ^ 5 + 105 * X ^ 4 +
        C (28 * lam₂ + 72 * lam₁ + 30) * X ^ 3 +
        C (48 * lam₁ - 32 * lam₂ - 32 * lam₂ * lam₁ - 60) * X ^ 2 +
        C (6 * lam₂ - 48 * lam₁ - 57) * X +
        C (16 * lam₂ - 24 * lam₁ + 16 * lam₁ * lam₂ - 15) :=
  rfl

/-- Exact polynomial Wronskian identity `W(p_4^{(-3,-3)}(·; λ₁), p_3^{(-3,-3)}(·; λ₂)) = Ω`
(Eq. (5.40)). -/
theorem exampleOmegaPoly_eq_polyWronskian (lam₁ lam₂ : ℝ) :
    polyWronskian
        ![Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁,
          Polynomial.paraJacobiPoly ℝ 3 3 3 lam₂] =
      exampleOmegaPoly lam₁ lam₂ := by
  rw [polyWronskian_def, polyWronskianMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Function.iterate_zero,
    Function.iterate_one, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    example_paraJacobi_p4, example_paraJacobi_p3, exampleOmegaPoly_def]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
    derivative_pow, derivative_ofNat, zero_mul, add_zero, sub_zero,
    mul_one, Nat.cast_ofNat]
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C,
    eval_zero, eval_ofNat]
  ring

/-- Derivative identity `Ω'(X; λ₁, λ₂) = -2 A(X; λ₁, λ₂)`. -/
theorem derivative_exampleOmegaPoly (lam₁ lam₂ : ℝ) :
    (exampleOmegaPoly lam₁ lam₂).derivative = -2 * exampleAPoly lam₁ lam₂ := by
  rw [exampleOmegaPoly_def, exampleAPoly_def]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
    derivative_pow, derivative_neg, derivative_ofNat, zero_mul, add_zero,
    mul_one, Nat.cast_ofNat]
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C,
    eval_zero, eval_ofNat]
  ring

/-- Differential identity `B(X; λ₁, λ₂) = X A(X; λ₁, λ₂) - (1 - X²) A'(X; λ₁, λ₂)`. -/
theorem exampleBPoly_eq (lam₁ lam₂ : ℝ) :
    exampleBPoly lam₁ lam₂ =
      X * exampleAPoly lam₁ lam₂ - (1 - X ^ 2) * (exampleAPoly lam₁ lam₂).derivative := by
  rw [exampleBPoly_def, exampleAPoly_def]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
    derivative_pow, derivative_ofNat, zero_mul, sub_zero,
    mul_one, Nat.cast_ofNat]
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
    eval_one, eval_zero, eval_ofNat]
  ring

/-- Endpoint evaluation `Ω(-1; λ₁, λ₂) = (32 / 3) λ₁ λ₂`. -/
theorem eval_neg_one_exampleOmegaPoly (lam₁ lam₂ : ℝ) :
    (exampleOmegaPoly lam₁ lam₂).eval (-1) = 32 / 3 * lam₁ * lam₂ := by
  rw [exampleOmegaPoly_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C, eval_ofNat]
  ring

/-- Endpoint evaluation `Ω(1; λ₁, λ₂) = (32 / 3) (λ₁ + 2)(λ₂ - 3)`. -/
theorem eval_one_exampleOmegaPoly (lam₁ lam₂ : ℝ) :
    (exampleOmegaPoly lam₁ lam₂).eval 1 = 32 / 3 * (lam₁ + 2) * (lam₂ - 3) := by
  rw [exampleOmegaPoly_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C, eval_ofNat]
  ring

/-- Two-step rationally-extended TDPT potential `V^{(-5,-4)}(x; 3, 3; λ₁, λ₂)` defined via the
two-step Crum potential with para-Jacobi seed wavefunctions `ψ_{-5}` and `ψ_{-4}`. -/
def examplePotential54 (lam₁ lam₂ x : ℝ) : ℝ :=
  ODE.crumPotential (tdptPotential 3 3)
    ![tdptParaJacobiWave 3 3 4 lam₁, tdptParaJacobiWave 3 3 3 lam₂] x

/-- Definitional formula for `examplePotential54`. -/
theorem examplePotential54_def (lam₁ lam₂ x : ℝ) :
    examplePotential54 lam₁ lam₂ x =
      ODE.crumPotential (tdptPotential 3 3)
        ![tdptParaJacobiWave 3 3 4 lam₁, tdptParaJacobiWave 3 3 3 lam₂] x :=
  rfl

/-- Repaired rational form of `V^{(-5,-4)}(x; 3, 3; λ₁, λ₂)` (Eq. (5.41) with `-49` instead of
`-17`): wherever `Ω(cos 2x; λ₁, λ₂) ≠ 0` on `(0, π/2)`,
`V^{(-5,-4)}(x) = 3 / (1 - z²) - 49 + 32 (1 - z²)(A(z)/Ω(z))² - 16 B(z)/Ω(z)` with `z = cos 2x`.
-/
theorem examplePotential54_eq_crum (lam₁ lam₂ : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2))
    (hΩ : (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x)) ≠ 0) :
    examplePotential54 lam₁ lam₂ x =
      3 / (1 - Real.cos (2 * x) ^ 2) - 49 +
        32 * (1 - Real.cos (2 * x) ^ 2) *
          ((exampleAPoly lam₁ lam₂).eval (Real.cos (2 * x)) /
            (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x))) ^ 2 -
        16 * ((exampleBPoly lam₁ lam₂).eval (Real.cos (2 * x)) /
          (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x))) := by
  set z := Real.cos (2 * x)
  set Ω := exampleOmegaPoly lam₁ lam₂
  set A := exampleAPoly lam₁ lam₂
  set B := exampleBPoly lam₁ lam₂
  let F : Fin 2 → ℝ → ℝ :=
    ![fun t ↦ (Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁).eval t,
      fun t ↦ (Polynomial.paraJacobiPoly ℝ 3 3 3 lam₂).eval t]
  have hF_cd : ∀ j : Fin 2, ContDiffOn ℝ (2 + 1 : ℕ) (F j) (Ioo (-1) 1) := by
    intro j
    fin_cases j <;> exact (contDiff_poly_eval _).contDiffOn.of_le (by exact_mod_cast le_top)
  have hW_eq : ∀ t : ℝ, ODE.analyticWronskian F t = Ω.eval t := by
    intro t
    have hF_vec : F = fun j s ↦
        (![Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁,
           Polynomial.paraJacobiPoly ℝ 3 3 3 lam₂] j).eval s := by
      ext j s
      fin_cases j <;> rfl
    rw [hF_vec, ← eval_polyWronskian, exampleOmegaPoly_eq_polyWronskian]
  have hfn_eq : ![tdptParaJacobiWave 3 3 4 lam₁, tdptParaJacobiWave 3 3 3 lam₂] =
      fun j t ↦ tdptNegOne 3 3 t * F j (Real.cos (2 * t)) := by
    ext j t
    fin_cases j <;> rfl
  have hcrum := crumPotential_tdptNegOne_mul 3 3 (by decide) (by decide) (by decide)
    F hF_cd hx (by rw [hW_eq]; exact hΩ)
  simp only [Nat.cast_ofNat] at hcrum
  rw [examplePotential54_def, hfn_eq, hcrum]
  simp_rw [hW_eq]
  have hd_log : deriv (fun t ↦ Real.log |Ω.eval t|) =ᶠ[𝓝 z]
      fun t ↦ Ω.derivative.eval t / Ω.eval t := by
    filter_upwards [Ω.continuous.continuousAt.eventually_ne hΩ] with t ht
    have hd_sq : HasDerivAt (fun s ↦ Ω.eval s ^ 2)
        (2 * Ω.eval t * Ω.derivative.eval t) t := by
      simpa [pow_two, mul_comm, mul_assoc] using (Ω.hasDerivAt t).fun_pow 2
    have hlog_eq : (fun s ↦ Real.log |Ω.eval s|) = fun s ↦ Real.log (Ω.eval s ^ 2) / 2 := by
      ext s
      rw [← sq_abs, Real.log_pow]
      push_cast
      ring
    rw [hlog_eq, (hd_sq.log (pow_ne_zero 2 ht)).div_const 2 |>.deriv]
    field_simp [ht]
  have hd1 : deriv (fun t ↦ Real.log |Ω.eval t|) z = -2 * A.eval z / Ω.eval z := by
    rw [hd_log.eq_of_nhds, derivative_exampleOmegaPoly]
    simp only [eval_mul, eval_neg, eval_ofNat]
    ring
  have hd2 : deriv (deriv (fun t ↦ Real.log |Ω.eval t|)) z =
      -2 * (A.derivative.eval z / Ω.eval z) - 4 * (A.eval z / Ω.eval z) ^ 2 := by
    have hev : (fun t ↦ Ω.derivative.eval t / Ω.eval t) =ᶠ[𝓝 z]
        fun t ↦ -2 * A.eval t / Ω.eval t :=
      Eventually.of_forall fun t ↦ by
        rw [derivative_exampleOmegaPoly]
        simp only [eval_mul, eval_neg, eval_ofNat]
        ring
    have hq : HasDerivAt (fun t ↦ -2 * A.eval t / Ω.eval t)
        (((-2 * A.derivative.eval z) * Ω.eval z - (-2 * A.eval z) * Ω.derivative.eval z) /
          Ω.eval z ^ 2) z :=
      ((A.hasDerivAt z).const_mul (-2)).fun_div (Ω.hasDerivAt z) hΩ
    rw [(hd_log.trans hev).deriv_eq, hq.deriv, derivative_exampleOmegaPoly]
    simp only [eval_mul, eval_neg, eval_ofNat]
    field_simp [hΩ]
    ring
  have h1z2 : 1 - z ^ 2 ≠ 0 := by
    have h1 := (one_sub_cos_two_mul_pos hx).ne'
    have h2 := (one_add_cos_two_mul_pos hx).ne'
    rw [show 1 - z ^ 2 = (1 - Real.cos (2 * x)) * (1 + Real.cos (2 * x)) by ring]
    exact mul_ne_zero h1 h2
  have hB : B.eval z = z * A.eval z - (1 - z ^ 2) * A.derivative.eval z := by
    have := congrArg (eval z) (exampleBPoly_eq lam₁ lam₂)
    simpa [B, A] using this
  rw [show (3 - 2 : ℕ) = 1 by rfl, Nat.cast_one, example_tdptPotential_1_1 hx,
    example_tdptStepEnergy_3_3_2]
  change 3 / (1 - z ^ 2) - 9 + -40 -
      8 * (1 - z ^ 2) * deriv (deriv (fun t ↦ Real.log |Ω.eval t|)) z +
      8 * z * deriv (fun t ↦ Real.log |Ω.eval t|) z =
    3 / (1 - z ^ 2) - 49 + 32 * (1 - z ^ 2) * (A.eval z / Ω.eval z) ^ 2 -
      16 * (B.eval z / Ω.eval z)
  rw [hd1, hd2, hB]
  field_simp [hΩ, h1z2]
  ring

/-! ### 3. Two-Step Regularity Strip `-2 < λ₁ < 0, 0 < λ₂ < 3` (Eq. (5.43)) -/

/-- For `-2 < λ₁ < 0`, the degree-4 para-Jacobi polynomial `p_4^{(-3,-3)}(z; λ₁)` is strictly
negative on `[-1, 1]`. -/
theorem paraJacobi4_neg_of_mem_Icc {lam₁ z : ℝ} (h₁ : -2 < lam₁ ∧ lam₁ < 0)
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    (Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁).eval z < 0 := by
  rw [example_paraJacobi_p4]
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  rw [Set.mem_Icc] at hz
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · have hlt : -8 * (lam₁ + 1) * z < -8 * z := by nlinarith
    have hfac : z ^ 4 - 6 * z ^ 2 - 8 * z - 3 = (z + 1) ^ 2 * ((z + 1) * (z - 3)) := by ring
    have hle : (z + 1) ^ 2 * ((z + 1) * (z - 3)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    linarith
  · norm_num
  · have hlt : -8 * (lam₁ + 1) * z < 8 * z := by nlinarith
    have hfac : z ^ 4 - 6 * z ^ 2 + 8 * z - 3 = (z - 1) ^ 2 * ((z - 1) * (z + 3)) := by ring
    have hle : (z - 1) ^ 2 * ((z - 1) * (z + 3)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    linarith

/-- First-step regularity characterization: `p_4^{(-3,-3)}(·; λ₁)` is nonvanishing on `[-1, 1]`
iff `-2 < λ₁ < 0`. -/
theorem paraJacobi4_ne_zero_Icc_iff (lam₁ : ℝ) :
    (∀ z ∈ Icc (-1 : ℝ) 1, (Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁).eval z ≠ 0) ↔
      -2 < lam₁ ∧ lam₁ < 0 := by
  refine ⟨fun hnz ↦ ?_, fun h₁ z hz ↦ (paraJacobi4_neg_of_mem_Icc h₁ hz).ne⟩
  have hm1 : (Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁).eval (-1) = 8 * lam₁ := by
    rw [example_paraJacobi_p4]
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  have hp1 : (Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁).eval 1 = -8 * (lam₁ + 2) := by
    rw [example_paraJacobi_p4]
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  have hne_m1 : (Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁).eval (-1) ≠ 0 :=
    hnz (-1) ⟨le_rfl, by norm_num⟩
  have hne_p1 : (Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁).eval 1 ≠ 0 :=
    hnz 1 ⟨by norm_num, le_rfl⟩
  have hcont : ContinuousOn (fun z ↦ (Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁).eval z)
      (Icc (-1 : ℝ) 1) :=
    (Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁).continuous.continuousOn
  refine ⟨?_, ?_⟩
  · by_contra! hle
    have hlt : lam₁ < -2 := lt_of_le_of_ne hle (fun h ↦ hne_p1 (by rw [hp1, h]; ring))
    have hiv := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1) hcont
    rw [hm1, hp1] at hiv
    have h0 : (0 : ℝ) ∈ Ioo (8 * lam₁) (-8 * (lam₁ + 2)) := ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, hz0⟩ := hiv h0
    exact hnz z (Ioo_subset_Icc_self hz) hz0
  · by_contra! hge
    have hgt : 0 < lam₁ := lt_of_le_of_ne hge (fun h ↦ hne_m1 (by rw [hm1, ← h]; ring))
    have hiv := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 1) hcont
    rw [hm1, hp1] at hiv
    have h0 : (0 : ℝ) ∈ Ioo (-8 * (lam₁ + 2)) (8 * lam₁) := ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, hz0⟩ := hiv h0
    exact hnz z (Ioo_subset_Icc_self hz) hz0

private lemma contDiffOn_deriv_second_of_contDiffOn {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f (Ioo 0 (π / 2))) :
    ContDiffOn ℝ 2 (deriv f) (Ioo 0 (π / 2)) ∧
      ContinuousOn (deriv (deriv f)) (Ioo 0 (π / 2)) := by
  have hd1 : ContDiffOn ℝ 2 (deriv f) (Ioo 0 (π / 2)) :=
    ((hf.derivWithin isOpen_Ioo.uniqueDiffOn (by norm_num)).of_le
      (by exact_mod_cast le_top)).congr fun t ht ↦
        (derivWithin_of_isOpen isOpen_Ioo ht).symm
  have hd2 : ContinuousOn (deriv (deriv f)) (Ioo 0 (π / 2)) :=
    (hd1.derivWithin isOpen_Ioo.uniqueDiffOn
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousOn.congr fun t ht ↦
        (derivWithin_of_isOpen isOpen_Ioo ht).symm
  exact ⟨hd1, hd2⟩

private lemma continuousOn_darbouxPotential_of_ne_zero {U φ₀ : ℝ → ℝ}
    (hU : ContinuousOn U (Ioo 0 (π / 2)))
    (hφ₀ : ContDiffOn ℝ ⊤ φ₀ (Ioo 0 (π / 2)))
    (hne : ∀ x ∈ Ioo 0 (π / 2), φ₀ x ≠ 0) :
    ContinuousOn (ODE.darbouxPotential U φ₀) (Ioo 0 (π / 2)) := by
  obtain ⟨h1, h2⟩ := contDiffOn_deriv_second_of_contDiffOn hφ₀
  have heq : EqOn (ODE.darbouxPotential U φ₀)
      (fun x ↦ U x - 2 * ((deriv (deriv φ₀) x * φ₀ x - deriv φ₀ x ^ 2) / φ₀ x ^ 2))
      (Ioo 0 (π / 2)) := by
    intro x hx
    rw [ODE.darbouxPotential_def,
      ODE.deriv_deriv_log_abs ((hφ₀.contDiffAt (isOpen_Ioo.mem_nhds hx)).of_le
        (by exact_mod_cast le_top)) (hne x hx)]
  refine ContinuousOn.congr ?_ heq
  exact hU.sub (continuousOn_const.mul
    (((h2.mul hφ₀.continuousOn).sub (h1.continuousOn.pow 2)).div
      (hφ₀.continuousOn.pow 2) fun x hx ↦ pow_ne_zero 2 (hne x hx)))

private lemma analyticWronskian_seeds_eq (lam₁ lam₂ : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    ODE.analyticWronskian ![tdptParaJacobiWave 3 3 4 lam₁, tdptParaJacobiWave 3 3 3 lam₂] x =
      -2 * tdptNegOne 3 3 x ^ 2 * Real.sin (2 * x) *
        (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x)) := by
  let F : Fin 2 → ℝ → ℝ :=
    ![fun t ↦ (Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁).eval t,
      fun t ↦ (Polynomial.paraJacobiPoly ℝ 3 3 3 lam₂).eval t]
  have hfn : ![tdptParaJacobiWave 3 3 4 lam₁, tdptParaJacobiWave 3 3 3 lam₂] =
      fun j t ↦ tdptNegOne 3 3 t * F j (Real.cos (2 * t)) := by
    ext j t
    fin_cases j <;> rfl
  have hwr := analyticWronskian_tdptNegOne_mul_comp_cos2 3 3 F hx fun j ↦ by
    fin_cases j <;> exact (contDiff_poly_eval _).contDiffAt.of_le le_top
  have hF_vec : F = fun j t ↦
      (![Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁,
         Polynomial.paraJacobiPoly ℝ 3 3 3 lam₂] j).eval t := by
    ext j t
    fin_cases j <;> rfl
  rw [hfn, hwr, hF_vec, ← eval_polyWronskian, exampleOmegaPoly_eq_polyWronskian]
  simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, pow_one]

/-- Second-step regularity equivalence on `[-1, 1]` given first-step regularity `-2 < λ₁ < 0`:
`Ω(·; λ₁, λ₂)` has no roots on `[-1, 1]` iff `0 < λ₂ < 3`. -/
theorem exampleOmega_ne_zero_Icc_iff_of_step1 {lam₁ lam₂ : ℝ} (h₁ : -2 < lam₁ ∧ lam₁ < 0) :
    (∀ z ∈ Icc (-1 : ℝ) 1, (exampleOmegaPoly lam₁ lam₂).eval z ≠ 0) ↔
      0 < lam₂ ∧ lam₂ < 3 := by
  set Ω := exampleOmegaPoly lam₁ lam₂
  have hend : 0 < Ω.eval (-1) * Ω.eval 1 ↔ 0 < lam₂ ∧ lam₂ < 3 := by
    rw [eval_neg_one_exampleOmegaPoly, eval_one_exampleOmegaPoly]
    have hmul : (32 / 3 * lam₁ * lam₂) * (32 / 3 * (lam₁ + 2) * (lam₂ - 3)) =
        (1024 / 9) * (-lam₁ * (lam₁ + 2)) * (lam₂ * (3 - lam₂)) := by ring
    rw [hmul]
    have hpos1 : 0 < (1024 / 9 : ℝ) * (-lam₁ * (lam₁ + 2)) :=
      mul_pos (by norm_num) (mul_pos (by linarith) (by linarith))
    constructor
    · intro h
      have hpos2 : 0 < lam₂ * (3 - lam₂) := pos_of_mul_pos_right h hpos1.le
      refine ⟨?_, ?_⟩
      · by_contra! hle
        have : lam₂ * (3 - lam₂) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by linarith)
        linarith
      · by_contra! hge
        have : lam₂ * (3 - lam₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
    · intro h₂
      exact mul_pos hpos1 (mul_pos (by linarith) (by linarith))
  rw [← hend]
  constructor
  · intro hnz
    have hm1 : Ω.eval (-1) ≠ 0 := hnz (-1) ⟨le_rfl, by norm_num⟩
    have hp1 : Ω.eval 1 ≠ 0 := hnz 1 ⟨by norm_num, le_rfl⟩
    by_contra! hle
    have hlt : Ω.eval (-1) * Ω.eval 1 < 0 := lt_of_le_of_ne hle (mul_ne_zero hm1 hp1)
    rcases lt_or_gt_of_ne hm1 with hm_neg | hm_pos
    · have hp_pos : 0 < Ω.eval 1 := by nlinarith
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo (a := -1) (b := 1)
        (f := fun z ↦ Ω.eval z) (by norm_num) Ω.continuous.continuousOn ⟨hm_neg, hp_pos⟩
      exact hnz z (Ioo_subset_Icc_self hz) hz0
    · have hp_neg : Ω.eval 1 < 0 := by nlinarith
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo' (a := -1) (b := 1)
        (f := fun z ↦ Ω.eval z) (by norm_num) Ω.continuous.continuousOn ⟨hp_neg, hm_pos⟩
      exact hnz z (Ioo_subset_Icc_self hz) hz0
  · intro hmul_pos
    have hlam2_ne : lam₂ ≠ 0 := fun h ↦ by
      have hm1 := eval_neg_one_exampleOmegaPoly lam₁ lam₂
      dsimp only [Ω] at hmul_pos
      rw [hm1, h, mul_zero, zero_mul] at hmul_pos
      exact lt_irrefl 0 hmul_pos
    let u₁ : ℝ → ℝ := tdptParaJacobiWave 3 3 4 lam₁
    let u₂ : ℝ → ℝ := tdptParaJacobiWave 3 3 3 lam₂
    let V₁ : ℝ → ℝ := ODE.darbouxPotential (tdptPotential 3 3) u₁
    let g₁ : ℝ → ℝ := fun x ↦ (u₁ x)⁻¹
    let W : ℝ → ℝ := ODE.darbouxTransform u₁ u₂
    have hu₁_cd : ContDiffOn ℝ ⊤ u₁ (Ioo 0 (π / 2)) :=
      contDiffOn_tdptParaJacobiWave 3 3 4 lam₁
    have hu₂_cd : ContDiffOn ℝ ⊤ u₂ (Ioo 0 (π / 2)) :=
      contDiffOn_tdptParaJacobiWave 3 3 3 lam₂
    have hu₁_ne : ∀ x ∈ Ioo 0 (π / 2), u₁ x ≠ 0 := fun x hx ↦
      mul_ne_zero (tdptNegOne_ne_zero 3 3 hx)
        (paraJacobi4_neg_of_mem_Icc h₁ (cos_two_mul_mem_Icc x)).ne
    have hV₁_cont : ContinuousOn V₁ (Ioo 0 (π / 2)) :=
      continuousOn_darbouxPotential_of_ne_zero (continuousOn_tdptPotential 3 3) hu₁_cd hu₁_ne
    have hg₁_cd : ContDiffOn ℝ 2 g₁ (Ioo 0 (π / 2)) := fun x hx ↦
      ((hu₁_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)).of_le
        (by exact_mod_cast le_top)).inv (hu₁_ne x hx) |>.contDiffWithinAt
    have hg₁_nz : ∀ x ∈ Ioo 0 (π / 2), g₁ x ≠ 0 := fun x hx ↦ inv_ne_zero (hu₁_ne x hx)
    have hu₁_ode : ∀ x ∈ Ioo 0 (π / 2), ODE.schrodingerOp (tdptPotential 3 3) u₁ x = -40 * u₁ x :=
      fun x hx ↦ by
        have h := schrodingerOp_tdptParaJacobiWave 3 3 4 (by decide) (by decide) lam₁ hx
        rwa [example_tdptNegEnergy_3_3_4] at h
    have hu₂_ode : ∀ x ∈ Ioo 0 (π / 2), ODE.schrodingerOp (tdptPotential 3 3) u₂ x = -48 * u₂ x :=
      fun x hx ↦ by
        have h := schrodingerOp_tdptParaJacobiWave 3 3 3 (by decide) (by decide) lam₂ hx
        rwa [example_tdptNegEnergy_3_3_3] at h
    have hg₁_ode : ∀ x ∈ Ioo 0 (π / 2), ODE.schrodingerOp V₁ g₁ x = -40 * g₁ x := fun x hx ↦
      schrodingerOp_darbouxPotential_inv
        ((hu₁_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)).of_le (by exact_mod_cast le_top))
        (hu₁_ne x hx)
        (eventually_of_mem (isOpen_Ioo.mem_nhds hx) hu₁_ode)
    have hW_cd : ContDiffOn ℝ 2 W (Ioo 0 (π / 2)) := fun x hx ↦ by
      have hwr : ContDiffAt ℝ 2 (ODE.analyticWronskian ![u₁, u₂]) x :=
        ODE.contDiffAt_analyticWronskian fun j ↦ by
          fin_cases j
          · exact (hu₁_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)).of_le (by exact_mod_cast le_top)
          · exact (hu₂_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)).of_le (by exact_mod_cast le_top)
      exact (hwr.div ((hu₁_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)).of_le
        (by exact_mod_cast le_top)) (hu₁_ne x hx)).contDiffWithinAt
    have hW_ode : ∀ x ∈ Ioo 0 (π / 2), ODE.schrodingerOp V₁ W x = -48 * W x := fun x hx ↦
      ODE.schrodingerOp_darbouxTransform
        ((hu₁_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)).of_le (by exact_mod_cast le_top))
        ((hu₂_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)).of_le (by exact_mod_cast le_top))
        (hu₁_ne x hx)
        (eventually_of_mem (isOpen_Ioo.mem_nhds hx) hu₁_ode)
        (eventually_of_mem (isOpen_Ioo.mem_nhds hx) hu₂_ode)
    have hW_fac : ∀ x ∈ Ioo 0 (π / 2),
        W x = ((-2 * tdptNegOne 3 3 x ^ 2 * Real.sin (2 * x)) / u₁ x) *
          Ω.eval (Real.cos (2 * x)) := fun x hx ↦ by
      dsimp only [W]
      rw [ODE.darbouxTransform_def, analyticWronskian_seeds_eq lam₁ lam₂ hx]
      ring
    have hW_nz : ∃ x ∈ Ioo 0 (π / 2), W x ≠ 0 := by
      have hm1_ne : Ω.eval (-1) ≠ 0 := by
        rw [eval_neg_one_exampleOmegaPoly]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) hlam2_ne
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
        (Metric.tendsto_nhds.mp (Ω.continuous.continuousAt (x := -1)).tendsto
          |Ω.eval (-1)| (abs_pos.mpr hm1_ne))
      set z₀ := -1 + min (δ / 2) 1
      have hz₀_ioo : z₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [lt_min (half_pos hδ_pos) one_pos],
        by linarith [min_le_right (δ / 2) 1]⟩
      have hz₀_ne : Ω.eval z₀ ≠ 0 := by
        have hdist : dist z₀ (-1) < δ := by
          rw [Real.dist_eq, show z₀ - (-1) = min (δ / 2) 1 by ring,
            abs_of_pos (lt_min (half_pos hδ_pos) one_pos)]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
        have hlt : dist (Ω.eval z₀) (Ω.eval (-1)) < |Ω.eval (-1)| := hδ hdist
        rw [Real.dist_eq] at hlt
        intro h0
        rw [h0, zero_sub, abs_neg] at hlt
        exact lt_irrefl _ hlt
      obtain ⟨x₀, hx₀, hx₀_cos⟩ := exists_cos_two_mul_eq_of_mem_Ioo hz₀_ioo
      refine ⟨x₀, hx₀, ?_⟩
      rw [hW_fac x₀ hx₀, hx₀_cos]
      exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 (tdptNegOne_ne_zero 3 3 hx₀)))
        (sin_two_mul_pos_of_mem_Ioo hx₀).ne') (hu₁_ne x₀ hx₀)) hz₀_ne
    obtain ⟨hsimp, hsub⟩ := schrodinger_at_most_one_zero_and_simple_of_lt_energy
      (by norm_num : (-48 : ℝ) < -40) hV₁_cont hg₁_cd hW_cd hg₁_ode hW_ode hg₁_nz hW_nz
    have hc_diff : ∀ x ∈ Ioo 0 (π / 2),
        DifferentiableAt ℝ (fun t ↦ (-2 * tdptNegOne 3 3 t ^ 2 * Real.sin (2 * t)) / u₁ t) x :=
      fun x hx ↦ by
        have hnum : DifferentiableAt ℝ (fun t ↦ -2 * tdptNegOne 3 3 t ^ 2 * Real.sin (2 * t)) x :=
          (((contDiffAt_tdptNegOne 3 3 hx).differentiableAt (by simp)).pow 2 |>.const_mul
            (-2)).mul ((Real.hasDerivAt_sin (2 * x)).comp x
              (by simpa using (hasDerivAt_id x).const_mul 2)).differentiableAt
        exact hnum.div ((hu₁_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by simp))
          (hu₁_ne x hx)
    exact (poly_nodeless_Icc_of_wronskian_factor hW_fac hc_diff hsimp hsub).2 hmul_pos

/-- Combined two-step regularity equivalence on `[-1, 1]` (Eq. (5.43)): both `p_4^{(-3,-3)}(·; λ₁)`
and `Ω(·; λ₁, λ₂)` are nonvanishing on `[-1, 1]` iff `-2 < λ₁ < 0` and `0 < λ₂ < 3`. -/
theorem exampleOmega_ne_zero_Icc_iff (lam₁ lam₂ : ℝ) :
    ((∀ z ∈ Icc (-1 : ℝ) 1, (Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁).eval z ≠ 0) ∧
      (∀ z ∈ Icc (-1 : ℝ) 1, (exampleOmegaPoly lam₁ lam₂).eval z ≠ 0)) ↔
      (-2 < lam₁ ∧ lam₁ < 0) ∧ (0 < lam₂ ∧ lam₂ < 3) := by
  constructor
  · rintro ⟨hp4, hΩ⟩
    have h₁ : -2 < lam₁ ∧ lam₁ < 0 := (paraJacobi4_ne_zero_Icc_iff lam₁).1 hp4
    exact ⟨h₁, (exampleOmega_ne_zero_Icc_iff_of_step1 h₁).1 hΩ⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨(paraJacobi4_ne_zero_Icc_iff lam₁).2 h₁,
      (exampleOmega_ne_zero_Icc_iff_of_step1 h₁).2 h₂⟩

/-! ### 4. Joint Non-Vacuity and Full Spectral Witness at `(λ₁, λ₂) = (-1, 1)` -/

/-- At `(λ₁, λ₂) = (-1, 1)`, `Ω(z; -1, 1) < 0` for all `z ∈ [-1, 1]` (hence nonvanishing on
`[-1, 1]`). -/
theorem exampleOmega_witness_neg {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    (exampleOmegaPoly (-1) 1).eval z < 0 := by
  rw [exampleOmegaPoly_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C, eval_ofNat]
  rw [Set.mem_Icc] at hz
  have h1 : 0 ≤ z ^ 4 * (1 + z) := mul_nonneg (by positivity) (by linarith)
  have h2 : 0 ≤ z ^ 2 * (1 + z) := mul_nonneg (sq_nonneg z) (by linarith)
  have h3 : 0 ≤ (z ^ 2 - 1 / 2) ^ 2 := sq_nonneg _
  have h4 : 0 ≤ 1 - z ^ 2 := by nlinarith
  have h5 : 0 ≤ 1 + z := by linarith
  nlinarith

/-- Joint seed-wavefunction and Wronskian sign witness on `(0, π/2)` at `(λ₁, λ₂) = (-1, 1)`:
`ψ_{-5}(x; 3, 3; -1) < 0` and `0 < W(ψ_{-5}(·; -1), ψ_{-4}(·; 1) \mid x)`. -/
theorem example_seed_witness {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    tdptParaJacobiWave 3 3 4 (-1) x < 0 ∧
      0 < ODE.analyticWronskian
        ![tdptParaJacobiWave 3 3 4 (-1), tdptParaJacobiWave 3 3 3 1] x := by
  refine ⟨?_, ?_⟩
  · rw [tdptParaJacobiWave_def]
    exact mul_neg_of_pos_of_neg (tdptNegOne_pos 3 3 hx)
      (paraJacobi4_neg_of_mem_Icc ⟨by norm_num, by norm_num⟩ (cos_two_mul_mem_Icc x))
  · rw [analyticWronskian_seeds_eq (-1) 1 hx]
    have hpre : -2 * tdptNegOne 3 3 x ^ 2 * Real.sin (2 * x) < 0 :=
      mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (by norm_num) (pow_pos (tdptNegOne_pos 3 3 hx) 2))
        (sin_two_mul_pos_of_mem_Ioo hx)
    exact mul_pos_of_neg_of_neg hpre (exampleOmega_witness_neg (cos_two_mul_mem_Icc x))

/-- Continuity of `V^{(-5,-4)}(·; 3, 3; λ₁, λ₂)` on `(0, π/2)` whenever `Ω(·; λ₁, λ₂)` is
nonvanishing on `[-1, 1]`. -/
theorem continuousOn_examplePotential54 {lam₁ lam₂ : ℝ}
    (hΩ : ∀ z ∈ Icc (-1 : ℝ) 1, (exampleOmegaPoly lam₁ lam₂).eval z ≠ 0) :
    ContinuousOn (examplePotential54 lam₁ lam₂) (Ioo 0 (π / 2)) := by
  have heq : EqOn (examplePotential54 lam₁ lam₂)
      (fun x ↦ 3 / (1 - Real.cos (2 * x) ^ 2) - 49 +
        32 * (1 - Real.cos (2 * x) ^ 2) *
          ((exampleAPoly lam₁ lam₂).eval (Real.cos (2 * x)) /
            (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x))) ^ 2 -
        16 * ((exampleBPoly lam₁ lam₂).eval (Real.cos (2 * x)) /
          (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x))))
      (Ioo 0 (π / 2)) :=
    fun x hx ↦ examplePotential54_eq_crum lam₁ lam₂ hx (hΩ _ (cos_two_mul_mem_Icc x))
  refine ContinuousOn.congr ?_ heq
  have hc2 : Continuous (fun x : ℝ ↦ Real.cos (2 * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have h1c2 : Continuous (fun x : ℝ ↦ 1 - Real.cos (2 * x) ^ 2) :=
    continuous_const.sub (hc2.pow 2)
  have h1c2_ne : ∀ x ∈ Ioo 0 (π / 2), 1 - Real.cos (2 * x) ^ 2 ≠ 0 := fun x hx ↦ by
    rw [show 1 - Real.cos (2 * x) ^ 2 = (1 - Real.cos (2 * x)) * (1 + Real.cos (2 * x)) by ring]
    exact mul_ne_zero (one_sub_cos_two_mul_pos hx).ne' (one_add_cos_two_mul_pos hx).ne'
  have hΩ_ne : ∀ x ∈ Ioo 0 (π / 2), (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x)) ≠ 0 :=
    fun x _ ↦ hΩ _ (cos_two_mul_mem_Icc x)
  have hA : Continuous (fun x : ℝ ↦ (exampleAPoly lam₁ lam₂).eval (Real.cos (2 * x))) :=
    (exampleAPoly lam₁ lam₂).continuous.comp hc2
  have hB : Continuous (fun x : ℝ ↦ (exampleBPoly lam₁ lam₂).eval (Real.cos (2 * x))) :=
    (exampleBPoly lam₁ lam₂).continuous.comp hc2
  have hΩc : Continuous (fun x : ℝ ↦ (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x))) :=
    (exampleOmegaPoly lam₁ lam₂).continuous.comp hc2
  exact (((continuousOn_const.div h1c2.continuousOn h1c2_ne).sub continuousOn_const).add
    ((continuousOn_const.mul h1c2.continuousOn).mul
      ((hA.continuousOn.div hΩc.continuousOn hΩ_ne).pow 2))).sub
    (continuousOn_const.mul (hB.continuousOn.div hΩc.continuousOn hΩ_ne))

/-- Exceptional para-Jacobi polynomial `Q_k^{(4,3)}(X; 3, 3; λ₁, λ₂)` of degree `k + 8` for
`k : ℕ` (Eq. (5.28) with exact cofactor sign). -/
def exampleEOP (lam₁ lam₂ : ℝ) (k : ℕ) : ℝ[X] :=
  let p₁ := Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁
  let p₂ := Polynomial.paraJacobiPoly ℝ 3 3 3 lam₂
  let T := exampleOmegaPoly lam₁ lam₂
  let U := T.derivative
  let V := p₁.derivative * p₂.derivative.derivative - p₁.derivative.derivative * p₂.derivative
  C (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) * T * Polynomial.jacobiPoly ℝ 1 1 (k + 2) +
    C (2 * ((k : ℝ) + 1)) * U * (1 - X ^ 2) * Polynomial.jacobiPoly ℝ 2 2 (k + 1) +
    V * (1 - X ^ 2) ^ 2 * Polynomial.jacobiPoly ℝ 3 3 k

/-- Definitional expansion of `exampleEOP`. -/
theorem exampleEOP_def (lam₁ lam₂ : ℝ) (k : ℕ) :
    exampleEOP lam₁ lam₂ k =
      let p₁ := Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁
      let p₂ := Polynomial.paraJacobiPoly ℝ 3 3 3 lam₂
      let T := exampleOmegaPoly lam₁ lam₂
      let U := T.derivative
      let V := p₁.derivative * p₂.derivative.derivative - p₁.derivative.derivative * p₂.derivative
      C (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) * T * Polynomial.jacobiPoly ℝ 1 1 (k + 2) +
        C (2 * ((k : ℝ) + 1)) * U * (1 - X ^ 2) * Polynomial.jacobiPoly ℝ 2 2 (k + 1) +
        V * (1 - X ^ 2) ^ 2 * Polynomial.jacobiPoly ℝ 3 3 k :=
  rfl

/-- Exact `3 × 3` polynomial Wronskian factorization for `Q_k^{(4,3)}`:
`W(p_4^{(-3,-3)}(·; λ₁), p_3^{(-3,-3)}(·; λ₂), (1 - X)³ (1 + X)³ P_k^{(3,3)}) =
  (1 - X)(1 + X) Q_k^{(4,3)}(X; 3, 3; λ₁, λ₂)`. -/
theorem polyWronskian_seed_jacobi_eq (lam₁ lam₂ : ℝ) (k : ℕ) :
    polyWronskian
        ![Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁,
          Polynomial.paraJacobiPoly ℝ 3 3 3 lam₂,
          (1 - X) ^ 3 * (1 + X) ^ 3 * Polynomial.jacobiPoly ℝ 3 3 k] =
      (1 - X) * (1 + X) * exampleEOP lam₁ lam₂ k := by
  set p₁ := Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁
  set p₂ := Polynomial.paraJacobiPoly ℝ 3 3 3 lam₂
  set R : ℝ[X] := (1 - X) ^ 3 * (1 + X) ^ 3 * Polynomial.jacobiPoly ℝ 3 3 k
  have hdR1 : R.derivative =
      C (-2 * ((k : ℝ) + 1)) * (1 - X) ^ 2 * (1 + X) ^ 2 *
        Polynomial.jacobiPoly ℝ 2 2 (k + 1) := by
    have h := jacobiPoly_mul_pow_iteratedDeriv 1 3 3 k (by decide) (by decide)
    simp only [Function.iterate_one, Nat.reduceSub, Nat.cast_ofNat] at h
    rw [h]
    congr 4
    rw [Polynomial.paraJacobiFalling_def, Nat.descFactorial_one]
    push_cast
    ring
  have hdR2 : R.derivative.derivative =
      C (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) * (1 - X) * (1 + X) *
        Polynomial.jacobiPoly ℝ 1 1 (k + 2) := by
    have h := jacobiPoly_mul_pow_iteratedDeriv 2 3 3 k (by decide) (by decide)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.reduceSub,
      pow_one, Nat.cast_one, Nat.cast_ofNat] at h
    rw [h]
    congr 4
    rw [Polynomial.paraJacobiFalling_def,
      Nat.descFactorial_succ, Nat.descFactorial_one, show k + 2 - 1 = k + 1 by omega]
    push_cast
    ring
  have hT : exampleOmegaPoly lam₁ lam₂ = p₁ * p₂.derivative - p₁.derivative * p₂ := by
    have h0 := (exampleOmegaPoly_eq_polyWronskian lam₁ lam₂).symm
    rw [polyWronskian_def, polyWronskianMatrix_def, Matrix.det_fin_two] at h0
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Function.iterate_zero,
      Function.iterate_one, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    dsimp only [p₁, p₂]
    rw [h0]
    ring
  have hU : (exampleOmegaPoly lam₁ lam₂).derivative =
      p₁ * p₂.derivative.derivative - p₁.derivative.derivative * p₂ := by
    rw [hT, derivative_sub, derivative_mul, derivative_mul]
    ring
  rw [polyWronskian_def, polyWronskianMatrix_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Function.iterate_zero,
    Function.iterate_succ_apply', id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  dsimp only [p₁, p₂, R] at hT hU hdR1 hdR2 ⊢
  rw [exampleEOP_def]
  dsimp only
  rw [hU, hT, hdR2, hdR1]
  simp only [map_add, map_mul, map_neg, map_ofNat]
  ring

/-- Nonvanishing of `exampleEOP lam₁ lam₂ k` in `ℝ[X]` for all `lam₁, lam₂ : ℝ` and `k : ℕ`. -/
theorem exampleEOP_ne_zero (lam₁ lam₂ : ℝ) (k : ℕ) :
    exampleEOP lam₁ lam₂ k ≠ 0 := by
  let Q : Fin 3 → ℝ[X] :=
    ![Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁,
      Polynomial.paraJacobiPoly ℝ 3 3 3 lam₂,
      (1 - X) ^ 3 * (1 + X) ^ 3 * Polynomial.jacobiPoly ℝ 3 3 k]
  have h1mX : (1 - X : ℝ[X]) ≠ 0 := fun h ↦ by
    have := congrArg (eval 0) h
    simp at this
  have h1pX : (1 + X : ℝ[X]) ≠ 0 := fun h ↦ by
    have := congrArg (eval 0) h
    simp at this
  have hJk_ne : Polynomial.jacobiPoly ℝ 3 3 k ≠ 0 := fun h ↦ by
    have hev := Polynomial.eval_one_jacobiPoly ℝ 3 3 k
    rw [h, eval_zero, show (3 : ℝ) + (k : ℝ) = ((3 + k : ℕ) : ℝ) by push_cast; ring,
      Ring.choose_natCast] at hev
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne' hev.symm
  have hQ_ne : ∀ j : Fin 3, Q j ≠ 0 := fun j ↦ by
    fin_cases j
    · exact Polynomial.paraJacobiPoly_ne_zero ℝ 3 3 4 (by decide) (by decide) lam₁
    · exact Polynomial.paraJacobiPoly_ne_zero ℝ 3 3 3 (by decide) (by decide) lam₂
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h1mX) (pow_ne_zero 3 h1pX)) hJk_ne
  have hJk_deg : (Polynomial.jacobiPoly ℝ 3 3 k).natDegree = k := by
    refine le_antisymm (Polynomial.natDegree_jacobiPoly_le ℝ 3 3 k)
      (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [Polynomial.coeff_jacobiPoly_self,
      show (3 : ℝ) + 3 + 2 * (k : ℝ) = ((2 * k + 6 : ℕ) : ℝ) by push_cast; ring,
      Ring.choose_natCast]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') (by positivity)
  have hdeg2 : (Q 2).natDegree = k + 6 := by
    have h1 : ((1 - X : ℝ[X]) ^ 3).natDegree = 3 := by
      rw [natDegree_pow, show (1 - X : ℝ[X]) = -(X - C 1) by simp, natDegree_neg,
        natDegree_X_sub_C, mul_one]
    have h2 : ((1 + X : ℝ[X]) ^ 3).natDegree = 3 := by
      rw [natDegree_pow, show (1 + X : ℝ[X]) = X + C 1 by rw [C_1, add_comm],
        natDegree_X_add_C, mul_one]
    rw [show Q 2 = (1 - X) ^ 3 * (1 + X) ^ 3 * Polynomial.jacobiPoly ℝ 3 3 k from rfl,
      natDegree_mul (mul_ne_zero (pow_ne_zero 3 h1mX) (pow_ne_zero 3 h1pX)) hJk_ne,
      natDegree_mul (pow_ne_zero 3 h1mX) (pow_ne_zero 3 h1pX), h1, h2, hJk_deg]
    omega
  have hdeg : ∀ j : Fin 3, (Q j).natDegree = ![4, 3, k + 6] j := fun j ↦ by
    fin_cases j
    · exact Polynomial.natDegree_paraJacobiPoly ℝ 3 3 4 (by decide) (by decide) lam₁
    · exact Polynomial.natDegree_paraJacobiPoly ℝ 3 3 3 (by decide) (by decide) lam₂
    · exact hdeg2
  have hmin : ∀ j : Fin 3, 3 - 1 ≤ (Q j).natDegree := fun j ↦ by
    rw [hdeg j]
    fin_cases j <;> simp
  have hinj : Function.Injective (fun j : Fin 3 ↦ (Q j).natDegree) := by
    intro a b hab
    dsimp only at hab
    rw [hdeg a, hdeg b] at hab
    fin_cases a <;> fin_cases b <;> first | rfl | simp at hab
  have hW_ne := (natDegree_and_leadingCoeff_polyWronskian Q hQ_ne hmin hinj).1
  rw [show Q = ![Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁,
      Polynomial.paraJacobiPoly ℝ 3 3 3 lam₂,
      (1 - X) ^ 3 * (1 + X) ^ 3 * Polynomial.jacobiPoly ℝ 3 3 k] from rfl,
    polyWronskian_seed_jacobi_eq] at hW_ne
  exact right_ne_zero_of_mul hW_ne

/-- Complete eigenvalue sequence for `V^{(-5,-4)}(x; 3, 3; λ₁, λ₂)` indexed by `ℕ ⊕ Fin 2`:
`Sum.inl k ↦ E_k(3, 3) = 4k(k + 7)` (`k : ℕ`), `Sum.inr 0 ↦ E_{-5}(3, 3) = -40`, and
`Sum.inr 1 ↦ E_{-4}(3, 3) = -48`. -/
def exampleEigenEnergy : ℕ ⊕ Fin 2 → ℝ
  | Sum.inl k => tdptEnergy 3 3 k
  | Sum.inr 0 => tdptNegEnergy 3 3 4
  | Sum.inr 1 => tdptNegEnergy 3 3 3

/-- Definitional unfolding of `exampleEigenEnergy`. -/
theorem exampleEigenEnergy_def (idx : ℕ ⊕ Fin 2) :
    exampleEigenEnergy idx = match idx with
      | Sum.inl k => tdptEnergy 3 3 k
      | Sum.inr 0 => tdptNegEnergy 3 3 4
      | Sum.inr 1 => tdptNegEnergy 3 3 3 :=
  rfl

/-- Strict pairwise distinctness (`Function.Injective`) of the spectrum `exampleEigenEnergy`. -/
theorem exampleEigenEnergy_injective : Function.Injective exampleEigenEnergy := by
  have hnonneg : ∀ k : ℕ, 0 ≤ tdptEnergy 3 3 k := fun k ↦ by
    rw [tdptEnergy_def]
    positivity
  intro a b hab
  rcases a with ka | ia <;> rcases b with kb | ib
  · exact congrArg Sum.inl ((tdptEnergy_strictMono 3 3).injective hab)
  · fin_cases ib
    · rw [exampleEigenEnergy_def, exampleEigenEnergy_def, example_tdptNegEnergy_3_3_4] at hab
      linarith [hnonneg ka]
    · rw [exampleEigenEnergy_def, exampleEigenEnergy_def, example_tdptNegEnergy_3_3_3] at hab
      linarith [hnonneg ka]
  · fin_cases ia
    · rw [exampleEigenEnergy_def, exampleEigenEnergy_def, example_tdptNegEnergy_3_3_4] at hab
      linarith [hnonneg kb]
    · rw [exampleEigenEnergy_def, exampleEigenEnergy_def, example_tdptNegEnergy_3_3_3] at hab
      linarith [hnonneg kb]
  · fin_cases ia <;> fin_cases ib
    · rfl
    · rw [exampleEigenEnergy_def, exampleEigenEnergy_def, example_tdptNegEnergy_3_3_4,
        example_tdptNegEnergy_3_3_3] at hab
      norm_num at hab
    · rw [exampleEigenEnergy_def, exampleEigenEnergy_def, example_tdptNegEnergy_3_3_4,
        example_tdptNegEnergy_3_3_3] at hab
      norm_num at hab
    · rfl

/-- Complete orthogonal eigenpolynomial family for `V^{(-5,-4)}(x; 3, 3; λ₁, λ₂)` indexed by
`ℕ ⊕ Fin 2`: `Q_k^{(4,3)}` (`Sum.inl k`), `p_3^{(-3,-3)}(·; λ₂)` (`Sum.inr 0`, energy `E_{-5}`),
and `p_4^{(-3,-3)}(·; λ₁)` (`Sum.inr 1`, energy `E_{-4}`). -/
def exampleEigenPoly (lam₁ lam₂ : ℝ) : ℕ ⊕ Fin 2 → ℝ[X]
  | Sum.inl k => exampleEOP lam₁ lam₂ k
  | Sum.inr 0 => Polynomial.paraJacobiPoly ℝ 3 3 3 lam₂
  | Sum.inr 1 => Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁

/-- Definitional unfolding of `exampleEigenPoly`. -/
theorem exampleEigenPoly_def (lam₁ lam₂ : ℝ) (idx : ℕ ⊕ Fin 2) :
    exampleEigenPoly lam₁ lam₂ idx = match idx with
      | Sum.inl k => exampleEOP lam₁ lam₂ k
      | Sum.inr 0 => Polynomial.paraJacobiPoly ℝ 3 3 3 lam₂
      | Sum.inr 1 => Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁ :=
  rfl

/-- Complete physical eigenstate wavefunctions for `V^{(-5,-4)}(x; 3, 3; λ₁, λ₂)` indexed by
`ℕ ⊕ Fin 2`: `Sum.inl k` gives `ψ_k^{(-5,-4)}`, `Sum.inr 0` gives `ψ_{-5}^{(-5,-4)}`, and
`Sum.inr 1` gives `ψ_{-4}^{(-5,-4)}`. -/
def exampleEigenWave (lam₁ lam₂ : ℝ) : ℕ ⊕ Fin 2 → ℝ → ℝ
  | Sum.inl k => ODE.crumTransform
      ![tdptParaJacobiWave 3 3 4 lam₁, tdptParaJacobiWave 3 3 3 lam₂] (tdptWave 3 3 k)
  | Sum.inr 0 => fun x ↦ tdptParaJacobiWave 3 3 3 lam₂ x /
      ODE.analyticWronskian ![tdptParaJacobiWave 3 3 4 lam₁, tdptParaJacobiWave 3 3 3 lam₂] x
  | Sum.inr 1 => fun x ↦ tdptParaJacobiWave 3 3 4 lam₁ x /
      ODE.analyticWronskian ![tdptParaJacobiWave 3 3 4 lam₁, tdptParaJacobiWave 3 3 3 lam₂] x

/-- Definitional unfolding of `exampleEigenWave`. -/
theorem exampleEigenWave_def (lam₁ lam₂ : ℝ) (idx : ℕ ⊕ Fin 2) :
    exampleEigenWave lam₁ lam₂ idx = match idx with
      | Sum.inl k => ODE.crumTransform
          ![tdptParaJacobiWave 3 3 4 lam₁, tdptParaJacobiWave 3 3 3 lam₂] (tdptWave 3 3 k)
      | Sum.inr 0 => fun x ↦ tdptParaJacobiWave 3 3 3 lam₂ x /
          ODE.analyticWronskian ![tdptParaJacobiWave 3 3 4 lam₁, tdptParaJacobiWave 3 3 3 lam₂] x
      | Sum.inr 1 => fun x ↦ tdptParaJacobiWave 3 3 4 lam₁ x /
          ODE.analyticWronskian
            ![tdptParaJacobiWave 3 3 4 lam₁, tdptParaJacobiWave 3 3 3 lam₂] x :=
  rfl

private def exampleEigenCoeff : ℕ ⊕ Fin 2 → ℝ
  | Sum.inl _ => 4
  | Sum.inr _ => -1 / 2

private lemma exampleEigenCoeff_ne_zero (idx : ℕ ⊕ Fin 2) : exampleEigenCoeff idx ≠ 0 := by
  rcases idx with _ | i
  · norm_num [exampleEigenCoeff]
  · fin_cases i <;> norm_num [exampleEigenCoeff]

private lemma tdptNegOne_3_3_mul_sq_eq_tdptGround_1_1 {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    tdptNegOne 3 3 x * (1 - Real.cos (2 * x)) ^ 2 * (1 + Real.cos (2 * x)) ^ 2 =
      tdptGround 1 1 x := by
  have h1 := one_sub_cos_two_mul_pos hx
  have h2 := one_add_cos_two_mul_pos hx
  simp only [tdptNegOne_def, tdptGround_def, Nat.cast_ofNat]
  set z := Real.cos (2 * x)
  rw [← Real.rpow_natCast (1 - z) 2, ← Real.rpow_natCast (1 + z) 2]
  simp only [Nat.cast_ofNat]
  rw [show (1 - z) ^ ((-(3 : ℝ) + 1 / 2) / 2) * (1 + z) ^ ((-(3 : ℝ) + 1 / 2) / 2) *
        (1 - z) ^ (2 : ℝ) * (1 + z) ^ (2 : ℝ) =
      ((1 - z) ^ ((-(3 : ℝ) + 1 / 2) / 2) * (1 - z) ^ (2 : ℝ)) *
        ((1 + z) ^ ((-(3 : ℝ) + 1 / 2) / 2) * (1 + z) ^ (2 : ℝ)) by ring]
  rw [← Real.rpow_add h1, ← Real.rpow_add h2]
  norm_num

private lemma tdptNegOne_3_3_mul_sin_two_mul {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    tdptNegOne 3 3 x * Real.sin (2 * x) * tdptGround 1 1 x = 1 := by
  have h1 := one_sub_cos_two_mul_pos hx
  have h2 := one_add_cos_two_mul_pos hx
  have hs2 := sin_two_mul_pos_of_mem_Ioo hx
  have hsin : Real.sin (2 * x) =
      (1 - Real.cos (2 * x)) ^ (1 / 2 : ℝ) * (1 + Real.cos (2 * x)) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow h1.le h2.le,
      show (1 - Real.cos (2 * x)) * (1 + Real.cos (2 * x)) = Real.sin (2 * x) ^ 2 by
        have := Real.sin_sq_add_cos_sq (2 * x)
        linarith,
      ← Real.rpow_natCast (Real.sin (2 * x)) 2, ← Real.rpow_mul hs2.le]
    norm_num
  simp only [tdptNegOne_def, tdptGround_def, Nat.cast_ofNat]
  rw [hsin]
  set z := Real.cos (2 * x)
  rw [show (1 - z) ^ ((-(3 : ℝ) + 1 / 2) / 2) * (1 + z) ^ ((-(3 : ℝ) + 1 / 2) / 2) *
        ((1 - z) ^ (1 / 2 : ℝ) * (1 + z) ^ (1 / 2 : ℝ)) *
        ((1 - z) ^ (((1 : ℝ) + 1 / 2) / 2) * (1 + z) ^ (((1 : ℝ) + 1 / 2) / 2)) =
      ((1 - z) ^ ((-(3 : ℝ) + 1 / 2) / 2) * (1 - z) ^ (1 / 2 : ℝ) *
        (1 - z) ^ (((1 : ℝ) + 1 / 2) / 2)) *
      ((1 + z) ^ ((-(3 : ℝ) + 1 / 2) / 2) * (1 + z) ^ (1 / 2 : ℝ) *
        (1 + z) ^ (((1 : ℝ) + 1 / 2) / 2)) by ring]
  rw [← Real.rpow_add h1, ← Real.rpow_add h1, ← Real.rpow_add h2, ← Real.rpow_add h2]
  norm_num

private lemma exampleEigenWave_eq_ground_mul_div (lam₁ lam₂ : ℝ) (idx : ℕ ⊕ Fin 2)
    {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    exampleEigenWave lam₁ lam₂ idx x =
      exampleEigenCoeff idx * tdptGround 1 1 x *
        ((exampleEigenPoly lam₁ lam₂ idx).eval (Real.cos (2 * x)) /
          (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x))) := by
  have hid := tdptNegOne_3_3_mul_sin_two_mul hx
  have hsq := tdptNegOne_3_3_mul_sq_eq_tdptGround_1_1 hx
  have hs2 := sin_two_mul_pos_of_mem_Ioo hx
  have hneg_ne := tdptNegOne_ne_zero 3 3 hx
  rcases idx with k | i
  · dsimp only [exampleEigenWave, exampleEigenCoeff, exampleEigenPoly]
    rw [ODE.crumTransform_def, analyticWronskian_seeds_eq lam₁ lam₂ hx]
    let G : Fin 3 → ℝ → ℝ :=
      ![fun t ↦ (Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁).eval t,
        fun t ↦ (Polynomial.paraJacobiPoly ℝ 3 3 3 lam₂).eval t,
        fun t ↦ ((1 - X : ℝ[X]) ^ 3 * (1 + X : ℝ[X]) ^ 3 *
          Polynomial.jacobiPoly ℝ 3 3 k).eval t]
    have hsn : ∀ j : Fin 3,
        Fin.snoc (α := fun _ ↦ ℝ → ℝ)
          ![tdptParaJacobiWave 3 3 4 lam₁, tdptParaJacobiWave 3 3 3 lam₂]
          (tdptWave 3 3 k) j =ᶠ[𝓝 x] fun t ↦ tdptNegOne 3 3 t * G j (Real.cos (2 * t)) := by
      intro j
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      fin_cases j
      · rfl
      · rfl
      · change tdptWave 3 3 k t = tdptNegOne 3 3 t *
          ((1 - X : ℝ[X]) ^ 3 * (1 + X : ℝ[X]) ^ 3 *
            Polynomial.jacobiPoly ℝ 3 3 k).eval (Real.cos (2 * t))
        rw [tdptWave_def]
        simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X]
        have hgp := tdptNegOne_mul_pow_eq_tdptGround 3 3 ht
        simp only [Nat.cast_ofNat] at hgp
        rw [← mul_assoc (tdptNegOne 3 3 t), ← mul_assoc (tdptNegOne 3 3 t), hgp]
    have hwr3 := analyticWronskian_tdptNegOne_mul_comp_cos2 3 3 G hx fun j ↦ by
      fin_cases j <;> exact (contDiff_poly_eval _).contDiffAt.of_le le_top
    have hG_vec : G = fun j t ↦
        (![Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁,
           Polynomial.paraJacobiPoly ℝ 3 3 3 lam₂,
           (1 - X : ℝ[X]) ^ 3 * (1 + X : ℝ[X]) ^ 3 *
             Polynomial.jacobiPoly ℝ 3 3 k] j).eval t := by
      ext j t
      fin_cases j <;> rfl
    rw [ODE.analyticWronskian_congr hsn, hwr3, hG_vec, ← eval_polyWronskian,
      polyWronskian_seed_jacobi_eq]
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, eval_mul, eval_sub, eval_add,
      eval_one, eval_X]
    have hsin_sq : Real.sin (2 * x) ^ 2 = (1 - Real.cos (2 * x)) * (1 + Real.cos (2 * x)) := by
      have := Real.sin_sq_add_cos_sq (2 * x)
      linarith
    by_cases hΩ : (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x)) = 0
    · simp [hΩ]
    · field_simp [hneg_ne, hs2.ne', hΩ]
      calc
        2 ^ 2 * tdptNegOne 3 3 x * Real.sin (2 * x) ^ 2 *
            (1 - Real.cos (2 * x)) * (1 + Real.cos (2 * x)) *
            (exampleEOP lam₁ lam₂ k).eval (Real.cos (2 * x))
          = 4 * (tdptNegOne 3 3 x * (1 - Real.cos (2 * x)) ^ 2 *
              (1 + Real.cos (2 * x)) ^ 2) *
              (exampleEOP lam₁ lam₂ k).eval (Real.cos (2 * x)) := by
            rw [hsin_sq]
            ring
        _ = 4 * tdptGround 1 1 x * (exampleEOP lam₁ lam₂ k).eval (Real.cos (2 * x)) := by
            rw [hsq]
        _ = _ := by ring
  · fin_cases i
    · dsimp only [exampleEigenWave, exampleEigenCoeff, exampleEigenPoly]
      rw [analyticWronskian_seeds_eq lam₁ lam₂ hx, tdptParaJacobiWave_def]
      by_cases hΩ : (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x)) = 0
      · simp [hΩ]
      · field_simp [hneg_ne, hs2.ne', hΩ]
        calc
          -(Polynomial.paraJacobiPoly ℝ 3 3 3 lam₂).eval (Real.cos (2 * x))
            = -((tdptNegOne 3 3 x * Real.sin (2 * x) * tdptGround 1 1 x) *
                (Polynomial.paraJacobiPoly ℝ 3 3 3 lam₂).eval (Real.cos (2 * x))) := by
              rw [hid, one_mul]
          _ = _ := by ring
    · dsimp only [exampleEigenWave, exampleEigenCoeff, exampleEigenPoly]
      rw [analyticWronskian_seeds_eq lam₁ lam₂ hx, tdptParaJacobiWave_def]
      by_cases hΩ : (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x)) = 0
      · simp [hΩ]
      · field_simp [hneg_ne, hs2.ne', hΩ]
        calc
          -(Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁).eval (Real.cos (2 * x))
            = -((tdptNegOne 3 3 x * Real.sin (2 * x) * tdptGround 1 1 x) *
                (Polynomial.paraJacobiPoly ℝ 3 3 4 lam₁).eval (Real.cos (2 * x))) := by
              rw [hid, one_mul]
          _ = _ := by ring

private lemma schrodingerOp_crum_two_inv {a b : ℝ} {U f₀ f₁ : ℝ → ℝ} {E₀ E₁ x : ℝ}
    (hx : x ∈ Ioo a b)
    (hf₀ : ContDiffOn ℝ 3 f₀ (Ioo a b))
    (hf₁ : ContDiffOn ℝ 3 f₁ (Ioo a b))
    (hf₀_ne : ∀ t ∈ Ioo a b, f₀ t ≠ 0)
    (hW_ne : ∀ t ∈ Ioo a b, ODE.analyticWronskian ![f₀, f₁] t ≠ 0)
    (heig₀ : ∀ t ∈ Ioo a b, ODE.schrodingerOp U f₀ t = E₀ * f₀ t)
    (heig₁ : ∀ t ∈ Ioo a b, ODE.schrodingerOp U f₁ t = E₁ * f₁ t) :
    ODE.schrodingerOp (ODE.crumPotential U ![f₀, f₁])
      (fun t ↦ f₀ t / ODE.analyticWronskian ![f₀, f₁] t) x =
      E₁ * (f₀ x / ODE.analyticWronskian ![f₀, f₁] x) := by
  let w : ℝ → ℝ := ODE.darbouxTransform f₀ f₁
  have hf₀x : ContDiffAt ℝ 2 f₀ x :=
    (hf₀.contDiffAt (isOpen_Ioo.mem_nhds hx)).of_le (by norm_num)
  have hWx : ContDiffAt ℝ 2 (ODE.analyticWronskian ![f₀, f₁]) x :=
    ODE.contDiffAt_analyticWronskian fun j ↦ by
      fin_cases j
      · exact hf₀.contDiffAt (isOpen_Ioo.mem_nhds hx)
      · exact hf₁.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hwx : ContDiffAt ℝ 2 w x := hWx.div hf₀x (hf₀_ne x hx)
  have hw_ne : w x ≠ 0 := div_ne_zero (hW_ne x hx) (hf₀_ne x hx)
  have heig_w : ODE.schrodingerOp (ODE.darbouxPotential U f₀) w =ᶠ[𝓝 x] fun t ↦ E₁ * w t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact ODE.schrodingerOp_darbouxTransform
      ((hf₀.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by norm_num))
      ((hf₁.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by norm_num))
      (hf₀_ne t ht)
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) heig₀)
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) heig₁)
  have hinv := schrodingerOp_darbouxPotential_inv hwx hw_ne heig_w
  have hpot : ODE.darbouxPotential (ODE.darbouxPotential U f₀) w x =
      ODE.crumPotential U ![f₀, f₁] x := by
    dsimp only [w]
    rw [ODE.darbouxPotential_def, ODE.darbouxPotential_def, ODE.crumPotential_def]
    simp_rw [ODE.darbouxTransform_def]
    rw [ODE.deriv_deriv_log_abs_div hWx hf₀x (hW_ne x hx) (hf₀_ne x hx)]
    ring
  have hfn : (fun t ↦ (w t)⁻¹) =ᶠ[𝓝 x]
      fun t ↦ f₀ t / ODE.analyticWronskian ![f₀, f₁] t :=
    Eventually.of_forall fun t ↦ by
      dsimp only [w]
      rw [ODE.darbouxTransform_def, inv_div]
  rwa [ODE.schrodingerOp_congr hpot hfn, hfn.eq_of_nhds] at hinv

private lemma exists_mem_Ioo_poly_eval_ne_zero {a b : ℝ} (hab : a < b) {P : ℝ[X]} (hP : P ≠ 0) :
    ∃ z ∈ Ioo a b, P.eval z ≠ 0 := by
  have hfin : {z : ℝ | P.eval z = 0}.Finite :=
    P.roots.toFinset.finite_toSet.subset fun z hz ↦
      Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hz)
  obtain ⟨z, hz, hne⟩ := ((Set.Ioo_infinite hab).sdiff hfin).nonempty
  exact ⟨z, hz, hne⟩

/-- Every state in `exampleEigenWave (-1) 1` satisfies the Schrödinger eigenvalue equation for
`examplePotential54 (-1) 1` on `(0, π/2)` with energy `exampleEigenEnergy idx`. -/
theorem schrodingerOp_exampleEigenWave (idx : ℕ ⊕ Fin 2) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    ODE.schrodingerOp (examplePotential54 (-1) 1) (exampleEigenWave (-1) 1 idx) x =
      exampleEigenEnergy idx * exampleEigenWave (-1) 1 idx x := by
  let ψ₀ := tdptParaJacobiWave 3 3 4 (-1)
  let ψ₁ := tdptParaJacobiWave 3 3 3 1
  let W := ODE.analyticWronskian ![ψ₀, ψ₁]
  have hψ₀_cd : ContDiffOn ℝ ⊤ ψ₀ (Ioo 0 (π / 2)) :=
    contDiffOn_tdptParaJacobiWave 3 3 4 (-1)
  have hψ₁_cd : ContDiffOn ℝ ⊤ ψ₁ (Ioo 0 (π / 2)) :=
    contDiffOn_tdptParaJacobiWave 3 3 3 1
  have hψ₀_ode : ∀ t ∈ Ioo 0 (π / 2), ODE.schrodingerOp (tdptPotential 3 3) ψ₀ t = -40 * ψ₀ t :=
    fun t ht ↦ by
      have h := schrodingerOp_tdptParaJacobiWave 3 3 4 (by decide) (by decide) (-1) ht
      rwa [example_tdptNegEnergy_3_3_4] at h
  have hψ₁_ode : ∀ t ∈ Ioo 0 (π / 2), ODE.schrodingerOp (tdptPotential 3 3) ψ₁ t = -48 * ψ₁ t :=
    fun t ht ↦ by
      have h := schrodingerOp_tdptParaJacobiWave 3 3 3 (by decide) (by decide) 1 ht
      rwa [example_tdptNegEnergy_3_3_3] at h
  have hW_ne : ∀ t ∈ Ioo 0 (π / 2), W t ≠ 0 := fun t ht ↦ (example_seed_witness ht).2.ne'
  rcases idx with k | i
  · dsimp only [exampleEigenWave, exampleEigenEnergy]
    refine ODE.schrodingerOp_crumTransform (Eψ := ![-40, -48]) ?_ ?_ ?_ ?_ ?_
    · intro j
      fin_cases j
      · exact (contDiffAt_tdptParaJacobiWave 3 3 4 (-1) hx).of_le le_top
      · exact (contDiffAt_tdptParaJacobiWave 3 3 3 1 hx).of_le le_top
    · exact (contDiffAt_tdptWave 3 3 k hx).of_le le_top
    · intro j
      fin_cases j
      · exact eventually_of_mem (isOpen_Ioo.mem_nhds hx) hψ₀_ode
      · exact eventually_of_mem (isOpen_Ioo.mem_nhds hx) hψ₁_ode
    · exact eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ schrodingerOp_tdptWave 3 3 k ht
    · intro j hj
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · simp
      · rw [ODE.analyticWronskian_one]
        exact (example_seed_witness hx).1.ne
      · rw [show (fun i : Fin 2 ↦
              ![tdptParaJacobiWave 3 3 4 (-1), tdptParaJacobiWave 3 3 3 1] (Fin.castLE hj i)) =
            ![tdptParaJacobiWave 3 3 4 (-1), tdptParaJacobiWave 3 3 3 1] from by
          ext i t
          fin_cases i <;> rfl]
        exact (example_seed_witness hx).2.ne'
  · fin_cases i
    · change ODE.schrodingerOp (examplePotential54 (-1) 1) (fun t ↦ ψ₁ t / W t) x =
        tdptNegEnergy 3 3 4 * (ψ₁ x / W x)
      rw [example_tdptNegEnergy_3_3_4]
      let f : ℝ → ℝ := fun t ↦ ψ₁ t / W t
      have h_nz : ∀ y ∈ Ioo 0 (π / 2), ψ₁ y ≠ 0 →
          ODE.schrodingerOp (examplePotential54 (-1) 1) f y = -40 * f y := by
        intro y hy hψ₁y
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
          ((hψ₁_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hy)).eventually_ne hψ₁y)
        set δ' := min δ (min y (π / 2 - y))
        have hδ'pos : 0 < δ' := lt_min hδ_pos (lt_min hy.1 (sub_pos.mpr hy.2))
        have hsub : Ioo (y - δ') (y + δ') ⊆ Ioo 0 (π / 2) := Ioo_subset_Ioo
          (by linarith [le_trans (min_le_right δ _) (min_le_left y (π / 2 - y))])
          (by linarith [le_trans (min_le_right δ _) (min_le_right y (π / 2 - y))])
        have hy_sub : y ∈ Ioo (y - δ') (y + δ') := ⟨by linarith, by linarith⟩
        have hψ₁_sub : ∀ t ∈ Ioo (y - δ') (y + δ'), ψ₁ t ≠ 0 := fun t ht ↦ hball (by
          rw [Real.dist_eq, abs_lt]
          have h1 : δ' ≤ δ := min_le_left _ _
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        have hW_swap : ∀ t, ODE.analyticWronskian ![ψ₁, ψ₀] t = -W t := fun t ↦ by
          dsimp only [W]
          rw [ODE.analyticWronskian_pair, ODE.analyticWronskian_pair]
          ring
        have hinv := schrodingerOp_crum_two_inv hy_sub
          ((hψ₁_cd.mono hsub).of_le (by exact_mod_cast le_top))
          ((hψ₀_cd.mono hsub).of_le (by exact_mod_cast le_top))
          hψ₁_sub
          (fun t ht ↦ by rw [hW_swap]; exact neg_ne_zero.mpr (hW_ne t (hsub ht)))
          (fun t ht ↦ hψ₁_ode t (hsub ht))
          (fun t ht ↦ hψ₀_ode t (hsub ht))
        have hpot : ODE.crumPotential (tdptPotential 3 3) ![ψ₁, ψ₀] y =
            examplePotential54 (-1) 1 y := by
          rw [examplePotential54_def, ODE.crumPotential_def, ODE.crumPotential_def]
          simp only [hW_swap, abs_neg]
          rfl
        have hfn_eq : (fun t ↦ ψ₁ t / ODE.analyticWronskian ![ψ₁, ψ₀] t) = fun t ↦ -f t := by
          ext t
          rw [hW_swap, div_neg]
        have hinv' : ODE.schrodingerOp (examplePotential54 (-1) 1) (fun t ↦ -f t) y =
            -40 * (-f y) := by
          rw [← ODE.schrodingerOp_congr hpot (Eventually.of_forall fun t ↦ congrFun hfn_eq t),
            ← congrFun hfn_eq y]
          exact hinv
        rw [ODE.schrodingerOp_neg] at hinv'
        linarith
      have hdψ₀ : ContDiffOn ℝ ⊤ (deriv ψ₀) (Ioo 0 (π / 2)) :=
        (hψ₀_cd.derivWithin isOpen_Ioo.uniqueDiffOn le_top).congr fun t ht ↦
          (derivWithin_of_isOpen isOpen_Ioo ht).symm
      have hdψ₁ : ContDiffOn ℝ ⊤ (deriv ψ₁) (Ioo 0 (π / 2)) :=
        (hψ₁_cd.derivWithin isOpen_Ioo.uniqueDiffOn le_top).congr fun t ht ↦
          (derivWithin_of_isOpen isOpen_Ioo ht).symm
      have hW_cd : ContDiffOn ℝ ⊤ W (Ioo 0 (π / 2)) := by
        have hW_eq : EqOn W (fun t ↦ ψ₀ t * deriv ψ₁ t - deriv ψ₀ t * ψ₁ t) (Ioo 0 (π / 2)) :=
          fun t _ ↦ ODE.analyticWronskian_pair ψ₀ ψ₁ t
        exact ((hψ₀_cd.mul hdψ₁).sub (hdψ₀.mul hψ₁_cd)).congr hW_eq
      have hf_cd : ContDiffOn ℝ ⊤ f (Ioo 0 (π / 2)) :=
        hψ₁_cd.div hW_cd hW_ne
      obtain ⟨_, hf_dd⟩ := contDiffOn_deriv_second_of_contDiffOn hf_cd
      have hV_cont : ContinuousOn (examplePotential54 (-1) 1) (Ioo 0 (π / 2)) :=
        continuousOn_examplePotential54 fun z hz ↦ (exampleOmega_witness_neg hz).ne
      let lhs : ℝ → ℝ := fun t ↦ ODE.schrodingerOp (examplePotential54 (-1) 1) f t
      let rhs : ℝ → ℝ := fun t ↦ -40 * f t
      have hlhs_cont : ContinuousOn lhs (Ioo 0 (π / 2)) := by
        have heq : EqOn lhs (fun t ↦ -deriv (deriv f) t + examplePotential54 (-1) 1 t * f t)
            (Ioo 0 (π / 2)) := fun t _ ↦ ODE.schrodingerOp_def _ _ _
        exact ContinuousOn.congr (hf_dd.neg.add (hV_cont.mul hf_cd.continuousOn)) heq
      have hrhs_cont : ContinuousOn rhs (Ioo 0 (π / 2)) :=
        continuousOn_const.mul hf_cd.continuousOn
      refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp
        (hlhs_cont.continuousAt (isOpen_Ioo.mem_nhds hx)) (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp
        (hrhs_cont.continuousAt (isOpen_Ioo.mem_nhds hx)) (ε / 2) (half_pos hε)
      set δ := min (min δ₁ δ₂) (min x (π / 2 - x))
      have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hx.1 (sub_pos.mpr hx.2))
      have hsub : Ioo (x - δ) (x + δ) ⊆ Ioo 0 (π / 2) := Ioo_subset_Ioo
        (by linarith [le_trans (min_le_right (min δ₁ δ₂) _) (min_le_left x (π / 2 - x))])
        (by linarith [le_trans (min_le_right (min δ₁ δ₂) _) (min_le_right x (π / 2 - x))])
      have hcos_lt : Real.cos (2 * (x + δ)) < Real.cos (2 * (x - δ)) :=
        Real.strictAntiOn_cos
          ⟨by linarith [le_trans (min_le_right (min δ₁ δ₂) _) (min_le_left x (π / 2 - x))],
           by linarith [hx.2, hδ_pos]⟩
          ⟨by linarith [hx.1, hδ_pos],
           by linarith [le_trans (min_le_right (min δ₁ δ₂) _) (min_le_right x (π / 2 - x))]⟩
          (by linarith)
      obtain ⟨z, hz_ioo, hz_ne⟩ := exists_mem_Ioo_poly_eval_ne_zero hcos_lt
        (Polynomial.paraJacobiPoly_ne_zero ℝ 3 3 3 (by decide) (by decide) 1)
      have hiv := intermediate_value_Ioo' (by linarith : 2 * (x - δ) ≤ 2 * (x + δ))
        Real.continuous_cos.continuousOn
      obtain ⟨u, hu_ioo, hu_cos⟩ := hiv hz_ioo
      set y := u / 2
      have hy : y ∈ Ioo (x - δ) (x + δ) :=
        ⟨show x - δ < u / 2 by linarith [hu_ioo.1], show u / 2 < x + δ by linarith [hu_ioo.2]⟩
      have hy_ioo : y ∈ Ioo 0 (π / 2) := hsub hy
      have hψ₁y : ψ₁ y ≠ 0 := by
        dsimp only [ψ₁]
        rw [tdptParaJacobiWave_def, show 2 * y = u by ring, hu_cos]
        exact mul_ne_zero (tdptNegOne_ne_zero 3 3 hy_ioo) hz_ne
      have hy_eq : lhs y = rhs y := h_nz y hy_ioo hψ₁y
      have hd1 : dist (lhs y) (lhs x) < ε / 2 := hball₁ (by
        rw [Real.dist_eq, abs_lt]
        have h1 : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have hd2 : dist (rhs y) (rhs x) < ε / 2 := hball₂ (by
        rw [Real.dist_eq, abs_lt]
        have h2 : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      rw [Real.dist_eq, abs_lt] at hd1 hd2
      change |lhs x - rhs x| ≤ ε
      rw [abs_le]
      constructor <;> linarith
    · change ODE.schrodingerOp (examplePotential54 (-1) 1) (fun t ↦ ψ₀ t / W t) x =
        tdptNegEnergy 3 3 3 * (ψ₀ x / W x)
      rw [example_tdptNegEnergy_3_3_3]
      exact schrodingerOp_crum_two_inv hx
        (hψ₀_cd.of_le (by exact_mod_cast le_top))
        (hψ₁_cd.of_le (by exact_mod_cast le_top))
        (fun t ht ↦ (example_seed_witness ht).1.ne)
        hW_ne hψ₀_ode hψ₁_ode

/-- Complete spectral and `L²` orthogonal polynomial witness for `V^{(-5,-4)}(x; 3, 3; -1, 1)`
at `(λ₁, λ₂) = (-1, 1)`:
1. `examplePotential54 (-1) 1` is continuous on `(0, π/2)`.
2. Every `exampleEigenWave (-1) 1 idx` (`idx : ℕ ⊕ Fin 2`) solves the Schrödinger eigenvalue
   equation on `(0, π/2)` with energy `exampleEigenEnergy idx` (`-40` at `Sum.inr 0`,
   `-48` at `Sum.inr 1`, and `tdptEnergy 3 3 k = 4k(k + 7)` at `Sum.inl k`).
3. With respect to the rational Jacobi weight measure
   `μ = ((1 - z)(1 + z) / Ω(z; -1, 1)²) dz` on `(-1, 1)`, every eigenpolynomial
   `exampleEigenPoly (-1) 1 idx` belongs to `L²((-1, 1), μ)`, has strictly positive `L²` norm,
   and distinct indices are pairwise orthogonal in `L²((-1, 1), μ)`. -/
theorem example_full_spectral_witness :
    ContinuousOn (examplePotential54 (-1) 1) (Ioo 0 (π / 2)) ∧
      (∀ idx : ℕ ⊕ Fin 2, ∀ x ∈ Ioo 0 (π / 2),
        ODE.schrodingerOp (examplePotential54 (-1) 1) (exampleEigenWave (-1) 1 idx) x =
          exampleEigenEnergy idx * exampleEigenWave (-1) 1 idx x) ∧
      (let μ : Measure ℝ := Measure.withDensity (volume.restrict (Ioo (-1 : ℝ) 1))
        (fun z ↦ ENNReal.ofReal ((1 - z) * (1 + z) / (exampleOmegaPoly (-1) 1).eval z ^ 2))
       ∃ hLp : ∀ idx : ℕ ⊕ Fin 2,
         MemLp (fun z ↦ (exampleEigenPoly (-1) 1 idx).eval z) 2 μ,
         (∀ idx : ℕ ⊕ Fin 2,
           0 < ‖(hLp idx).toLp (fun z ↦ (exampleEigenPoly (-1) 1 idx).eval z)‖) ∧
         (∀ i j : ℕ ⊕ Fin 2, i ≠ j →
           @inner ℝ _ _
             ((hLp i).toLp (fun z ↦ (exampleEigenPoly (-1) 1 i).eval z))
             ((hLp j).toLp (fun z ↦ (exampleEigenPoly (-1) 1 j).eval z)) = 0)) := by
  have hΩ_ne : ∀ z ∈ Icc (-1 : ℝ) 1, (exampleOmegaPoly (-1) 1).eval z ≠ 0 :=
    fun z hz ↦ (exampleOmega_witness_neg hz).ne
  refine ⟨continuousOn_examplePotential54 hΩ_ne,
    fun idx x hx ↦ schrodingerOp_exampleEigenWave idx hx, ?_⟩
  have hQ_ne : ∀ idx : ℕ ⊕ Fin 2, exampleEigenPoly (-1) 1 idx ≠ 0 := by
    intro idx
    rcases idx with k | i
    · exact exampleEOP_ne_zero (-1) 1 k
    · fin_cases i
      · exact Polynomial.paraJacobiPoly_ne_zero ℝ 3 3 3 (by decide) (by decide) 1
      · exact Polynomial.paraJacobiPoly_ne_zero ℝ 3 3 4 (by decide) (by decide) (-1)
  have hQ_nz : ∀ idx : ℕ ⊕ Fin 2,
      ∃ z₀ ∈ Ioo (-1 : ℝ) 1, (exampleEigenPoly (-1) 1 idx).eval z₀ ≠ 0 :=
    fun idx ↦ exists_mem_Ioo_poly_eval_ne_zero (by norm_num) (hQ_ne idx)
  have hnorm_mem : ∀ idx : ℕ ⊕ Fin 2,
      0 < ∫ z in Ioo (-1 : ℝ) 1,
        ((1 - z) ^ (3 - 2) * (1 + z) ^ (3 - 2) / (exampleOmegaPoly (-1) 1).eval z ^ 2) *
          (exampleEigenPoly (-1) 1 idx).eval z ^ 2 ∧
      MemLp (fun z ↦ (exampleEigenPoly (-1) 1 idx).eval z) 2
        (Measure.withDensity (volume.restrict (Ioo (-1 : ℝ) 1))
          (fun z ↦ ENNReal.ofReal
            ((1 - z) ^ (3 - 2) * (1 + z) ^ (3 - 2) / (exampleOmegaPoly (-1) 1).eval z ^ 2))) :=
    fun idx ↦ normSq_pos_and_memLp_on_Ioo_neg_one_one (N := 3) (M := 3) (m := 2)
      hΩ_ne (exampleEigenPoly (-1) 1 idx) (hQ_nz idx)
  have hode_idx : ∀ idx : ℕ ⊕ Fin 2, ∀ x ∈ Ioo 0 (π / 2),
      ODE.schrodingerOp (examplePotential54 (-1) 1)
        (fun t ↦ exampleEigenCoeff idx * tdptGround ((3 : ℕ) - (2 : ℕ)) ((3 : ℕ) - (2 : ℕ)) t *
          ((exampleEigenPoly (-1) 1 idx).eval (Real.cos (2 * t)) /
            (exampleOmegaPoly (-1) 1).eval (Real.cos (2 * t)))) x =
      exampleEigenEnergy idx *
        (exampleEigenCoeff idx * tdptGround ((3 : ℕ) - (2 : ℕ)) ((3 : ℕ) - (2 : ℕ)) x *
          ((exampleEigenPoly (-1) 1 idx).eval (Real.cos (2 * x)) /
            (exampleOmegaPoly (-1) 1).eval (Real.cos (2 * x)))) := by
    intro idx x hx
    rw [show ((3 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) = 1 by norm_num]
    have hev : (fun t ↦ exampleEigenCoeff idx * tdptGround 1 1 t *
        ((exampleEigenPoly (-1) 1 idx).eval (Real.cos (2 * t)) /
          (exampleOmegaPoly (-1) 1).eval (Real.cos (2 * t)))) =ᶠ[𝓝 x]
        exampleEigenWave (-1) 1 idx := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact (exampleEigenWave_eq_ground_mul_div (-1) 1 idx ht).symm
    rw [ODE.schrodingerOp_congr rfl hev, hev.eq_of_nhds]
    exact schrodingerOp_exampleEigenWave idx hx
  have horth : ∀ i j : ℕ ⊕ Fin 2, i ≠ j →
      ∫ z in Ioo (-1 : ℝ) 1,
        ((1 - z) ^ (3 - 2) * (1 + z) ^ (3 - 2) / (exampleOmegaPoly (-1) 1).eval z ^ 2) *
          (exampleEigenPoly (-1) 1 i).eval z * (exampleEigenPoly (-1) 1 j).eval z = 0 :=
    fun i j hij ↦ orthogonality_on_Ioo_neg_one_one (N := 3) (M := 3) (m := 2)
      (by decide) (by decide) hΩ_ne
      (exampleEigenCoeff_ne_zero i) (exampleEigenCoeff_ne_zero j)
      (exampleEigenEnergy_injective.ne hij) (hode_idx i) (hode_idx j)
  have hμ_eq :
      Measure.withDensity (volume.restrict (Ioo (-1 : ℝ) 1))
        (fun z ↦ ENNReal.ofReal
          ((1 - z) ^ (3 - 2) * (1 + z) ^ (3 - 2) / (exampleOmegaPoly (-1) 1).eval z ^ 2)) =
      Measure.withDensity (volume.restrict (Ioo (-1 : ℝ) 1))
        (fun z ↦ ENNReal.ofReal ((1 - z) * (1 + z) / (exampleOmegaPoly (-1) 1).eval z ^ 2)) := by
    simp only [Nat.reduceSub, pow_one]
  dsimp only
  rw [← hμ_eq]
  refine ⟨fun idx ↦ (hnorm_mem idx).2, fun idx ↦ ?_, fun i j hij ↦ ?_⟩
  · let other : ℕ ⊕ Fin 2 := match idx with
      | Sum.inl k => Sum.inl (k + 1)
      | Sum.inr _ => Sum.inl 0
    have hne : idx ≠ other := by
      rcases idx with k | i
      · simp [other]
      · simp [other]
    exact (l2_inner_eq_zero_and_norm_pos (N := 3) (M := 3) (m := 2)
      (hnorm_mem idx).2 (hnorm_mem other).2 (horth idx other hne) (hnorm_mem idx).1).2
  · exact (l2_inner_eq_zero_and_norm_pos (N := 3) (M := 3) (m := 2)
      (hnorm_mem i).2 (hnorm_mem j).2 (horth i j hij) (hnorm_mem i).1).1

end Papers.arxiv_2410_05003
