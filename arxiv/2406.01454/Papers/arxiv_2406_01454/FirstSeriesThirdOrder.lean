module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Edery, "Two types of series
   expansions valid at strong coupling", arXiv:2406.01454 (v1),
   https://arxiv.org/abs/2406.01454, DOI: https://doi.org/10.1007/JHEP09(2024)063. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01454.FirstSeriesPerturbative

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Third-Order Zero-Endpoint Perturbative Coefficient `a₃(0, 0)`

This module completes the third-order zero-endpoint perturbative coefficient formalization for
Ariel Edery, *Two types of series expansions valid at strong coupling* (`arXiv:2406.01454v1`),
under standard Lean axioms:

1. Exact 12th mixed partial derivative `∂⁴_{s₁} ∂⁴_{s₂} ∂⁴_{s₃}` of the trivariate centered
   Gaussian generating function at `(0, 0, 0)`, matching `wickThreePoly`.
2. Definition of the printed 18-term hyperbolic expression `printedCoeffThreeZero` and proof that
   the non-time-ordered separable-kernel integral `separableCoeffThreeZero` evaluates identically
   to `printedCoeffThreeZero`.
3. Strict inequality `firstSeriesCoeffThreeZero < printedCoeffThreeZero` for all positive
   parameters and `τ_a < τ_b`, together with a concrete unit-parameter counterexample establishing
   `1 < printedCoeffThreeZero 1 1 1 1 < 2` while refuting equality with the true time-ordered
   coefficient `firstSeriesCoeffThreeZero 1 1 1 0 1`.
-/

public section

namespace Papers.arxiv_2406_01454

open MeasureTheory Set

/-! ### Part 1: Trivariate Gaussian 12th Mixed Derivative and Wick's Formula -/

private lemma deriv_poly8 (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ) :
    deriv (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4 +
        c₅ * s ^ 5 + c₆ * s ^ 6 + c₇ * s ^ 7 + c₈ * s ^ 8) =
      fun s ↦ c₁ + (2 * c₂) * s + (3 * c₃) * s ^ 2 + (4 * c₄) * s ^ 3 +
        (5 * c₅) * s ^ 4 + (6 * c₆) * s ^ 5 + (7 * c₇) * s ^ 6 + (8 * c₈) * s ^ 7 +
        0 * s ^ 8 := by
  ext s
  have h : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 +
        c₅ * t ^ 5 + c₆ * t ^ 6 + c₇ * t ^ 7 + c₈ * t ^ 8)
      (c₁ + (2 * c₂) * s + (3 * c₃) * s ^ 2 + (4 * c₄) * s ^ 3 +
        (5 * c₅) * s ^ 4 + (6 * c₆) * s ^ 5 + (7 * c₇) * s ^ 6 + (8 * c₈) * s ^ 7 +
        0 * s ^ 8) s := by
    convert ((((((((hasDerivAt_const s c₀).fun_add ((hasDerivAt_id' s).const_mul c₁)).fun_add
      ((hasDerivAt_pow 2 s).const_mul c₂)).fun_add
      ((hasDerivAt_pow 3 s).const_mul c₃)).fun_add
      ((hasDerivAt_pow 4 s).const_mul c₄)).fun_add
      ((hasDerivAt_pow 5 s).const_mul c₅)).fun_add
      ((hasDerivAt_pow 6 s).const_mul c₆)).fun_add
      ((hasDerivAt_pow 7 s).const_mul c₇)).fun_add
      ((hasDerivAt_pow 8 s).const_mul c₈) using 1
    ring
  exact h.deriv

private lemma iteratedDeriv_four_poly8_mul_quadExp_zero
    (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ g₀ g₁ g₂ : ℝ) :
    iteratedDeriv 4 (fun s : ℝ ↦
        (c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4 +
          c₅ * s ^ 5 + c₆ * s ^ 6 + c₇ * s ^ 7 + c₈ * s ^ 8) *
        Real.exp (g₀ + g₁ * s + (1 / 2) * g₂ * s ^ 2)) 0 =
      Real.exp g₀ * (c₀ * (g₁ ^ 4 + 6 * g₁ ^ 2 * g₂ + 3 * g₂ ^ 2) +
        4 * c₁ * (g₁ ^ 3 + 3 * g₁ * g₂) + 12 * c₂ * (g₁ ^ 2 + g₂) +
        24 * c₃ * g₁ + 24 * c₄) := by
  let P : ℝ → ℝ := fun s ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4 +
    c₅ * s ^ 5 + c₆ * s ^ 6 + c₇ * s ^ 7 + c₈ * s ^ 8
  let E : ℝ → ℝ := fun s ↦ Real.exp (g₀ + g₁ * s + (1 / 2) * g₂ * s ^ 2)
  have hP : ContDiffAt ℝ (4 : ℕ) P 0 := by dsimp only [P]; fun_prop
  have hE : ContDiffAt ℝ (4 : ℕ) E 0 := by dsimp only [E]; fun_prop
  have hmul := iteratedDeriv_mul (x := (0 : ℝ)) hP hE
  change iteratedDeriv 4 (P * E) 0 = _
  rw [hmul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hP0 : iteratedDeriv 0 P 0 = c₀ := by simp [P]
  have hP1 : iteratedDeriv 1 P 0 = c₁ := by
    rw [iteratedDeriv_one]; dsimp only [P]; rw [deriv_poly8]; norm_num
  have hP2 : iteratedDeriv 2 P 0 = 2 * c₂ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; dsimp only [P]
    rw [deriv_poly8, deriv_poly8]; norm_num
  have hP3 : iteratedDeriv 3 P 0 = 6 * c₃ := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]; dsimp only [P]
    rw [deriv_poly8, deriv_poly8, deriv_poly8]; norm_num; ring
  have hP4 : iteratedDeriv 4 P 0 = 24 * c₄ := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    dsimp only [P]; rw [deriv_poly8, deriv_poly8, deriv_poly8, deriv_poly8]; norm_num; ring
  have hE0 : iteratedDeriv 0 E 0 = Real.exp g₀ := by simp [E]
  have hE1 : iteratedDeriv 1 E 0 = Real.exp g₀ * g₁ := by
    simpa only [one_mul] using iteratedDeriv_one_quadExp_zero 1 g₀ g₁ g₂
  have hE2 : iteratedDeriv 2 E 0 = Real.exp g₀ * (g₁ ^ 2 + g₂) := by
    simpa only [one_mul] using iteratedDeriv_two_quadExp_zero 1 g₀ g₁ g₂
  have hE3 : iteratedDeriv 3 E 0 = Real.exp g₀ * (g₁ ^ 3 + 3 * g₁ * g₂) := by
    simpa only [one_mul] using iteratedDeriv_three_quadExp_zero 1 g₀ g₁ g₂
  have hE4 : iteratedDeriv 4 E 0 = Real.exp g₀ * (g₁ ^ 4 + 6 * g₁ ^ 2 * g₂ + 3 * g₂ ^ 2) := by
    simpa only [one_mul] using iteratedDeriv_four_quadExp_zero 1 g₀ g₁ g₂
  rw [hP0, hP1, hP2, hP3, hP4, hE0, hE1, hE2, hE3, hE4]
  norm_num [Nat.choose]; ring

/-- Exact 12th mixed partial derivative `∂⁴_{s₁} ∂⁴_{s₂} ∂⁴_{s₃}` of the trivariate centered
Gaussian `exp((1/2)(d₁ s₁² + d₂ s₂² + d₃ s₃² + 2 g₁₂ s₁ s₂ + 2 g₁₃ s₁ s₃ + 2 g₂₃ s₂ s₃))` at
`(0, 0, 0)`, yielding the third-order Wick contraction polynomial `wickThreePoly`. -/
theorem iteratedDeriv_four_four_four_trivariateGaussian_zero (d₁ d₂ d₃ g₁₂ g₁₃ g₂₃ : ℝ) :
    iteratedDeriv 4 (fun s₁ ↦ iteratedDeriv 4 (fun s₂ ↦ iteratedDeriv 4 (fun s₃ ↦
      Real.exp ((1 / 2) * (d₁ * s₁ ^ 2 + d₂ * s₂ ^ 2 + d₃ * s₃ ^ 2 +
        2 * g₁₂ * s₁ * s₂ + 2 * g₁₃ * s₁ * s₃ + 2 * g₂₃ * s₂ * s₃))) 0) 0) 0 =
      wickThreePoly d₁ d₂ d₃ g₁₂ g₁₃ g₂₃ := by
  have hs3 (s₁ s₂ : ℝ) : iteratedDeriv 4 (fun s₃ ↦
        Real.exp ((1 / 2) * (d₁ * s₁ ^ 2 + d₂ * s₂ ^ 2 + d₃ * s₃ ^ 2 +
          2 * g₁₂ * s₁ * s₂ + 2 * g₁₃ * s₁ * s₃ + 2 * g₂₃ * s₂ * s₃))) 0 =
      ((g₁₃ ^ 4 * s₁ ^ 4 + 6 * d₃ * g₁₃ ^ 2 * s₁ ^ 2 + 3 * d₃ ^ 2) +
        (4 * g₁₃ ^ 3 * g₂₃ * s₁ ^ 3 + 12 * d₃ * g₁₃ * g₂₃ * s₁) * s₂ +
        (6 * g₁₃ ^ 2 * g₂₃ ^ 2 * s₁ ^ 2 + 6 * d₃ * g₂₃ ^ 2) * s₂ ^ 2 +
        (4 * g₁₃ * g₂₃ ^ 3 * s₁) * s₂ ^ 3 + g₂₃ ^ 4 * s₂ ^ 4 +
        0 * s₂ ^ 5 + 0 * s₂ ^ 6 + 0 * s₂ ^ 7 + 0 * s₂ ^ 8) *
      Real.exp ((1 / 2) * d₁ * s₁ ^ 2 + (g₁₂ * s₁) * s₂ + (1 / 2) * d₂ * s₂ ^ 2) := by
    rw [show (fun s₃ ↦ Real.exp ((1 / 2) * (d₁ * s₁ ^ 2 + d₂ * s₂ ^ 2 + d₃ * s₃ ^ 2 +
          2 * g₁₂ * s₁ * s₂ + 2 * g₁₃ * s₁ * s₃ + 2 * g₂₃ * s₂ * s₃))) =
        fun s₃ ↦ 1 * Real.exp (((1 / 2) * d₁ * s₁ ^ 2 + (g₁₂ * s₁) * s₂ + (1 / 2) * d₂ * s₂ ^ 2) +
          (g₁₃ * s₁ + g₂₃ * s₂) * s₃ + (1 / 2) * d₃ * s₃ ^ 2) by
          ext s₃; rw [one_mul]; congr 1; ring,
      iteratedDeriv_four_quadExp_zero]
    ring
  let q₀ : ℝ := 9 * d₂ ^ 2 * d₃ ^ 2 + 72 * d₂ * d₃ * g₂₃ ^ 2 + 24 * g₂₃ ^ 4
  let q₂ : ℝ := 18 * d₂ ^ 2 * d₃ * g₁₃ ^ 2 + 18 * d₂ * d₃ ^ 2 * g₁₂ ^ 2 +
    144 * d₂ * d₃ * g₁₂ * g₁₃ * g₂₃ + 72 * d₂ * g₁₃ ^ 2 * g₂₃ ^ 2 +
    72 * d₃ * g₁₂ ^ 2 * g₂₃ ^ 2 + 96 * g₁₂ * g₁₃ * g₂₃ ^ 3
  let q₄ : ℝ := 3 * d₂ ^ 2 * g₁₃ ^ 4 + 36 * d₂ * d₃ * g₁₂ ^ 2 * g₁₃ ^ 2 +
    48 * d₂ * g₁₂ * g₁₃ ^ 3 * g₂₃ + 3 * d₃ ^ 2 * g₁₂ ^ 4 +
    48 * d₃ * g₁₂ ^ 3 * g₁₃ * g₂₃ + 72 * g₁₂ ^ 2 * g₁₃ ^ 2 * g₂₃ ^ 2
  let q₆ : ℝ := 6 * d₂ * g₁₂ ^ 2 * g₁₃ ^ 4 + 6 * d₃ * g₁₂ ^ 4 * g₁₃ ^ 2 +
    16 * g₁₂ ^ 3 * g₁₃ ^ 3 * g₂₃
  let q₈ : ℝ := g₁₂ ^ 4 * g₁₃ ^ 4
  have hs2 (s₁ : ℝ) : iteratedDeriv 4 (fun s₂ ↦ iteratedDeriv 4 (fun s₃ ↦
        Real.exp ((1 / 2) * (d₁ * s₁ ^ 2 + d₂ * s₂ ^ 2 + d₃ * s₃ ^ 2 +
          2 * g₁₂ * s₁ * s₂ + 2 * g₁₃ * s₁ * s₃ + 2 * g₂₃ * s₂ * s₃))) 0) 0 =
      (q₀ + 0 * s₁ + q₂ * s₁ ^ 2 + 0 * s₁ ^ 3 + q₄ * s₁ ^ 4 +
        0 * s₁ ^ 5 + q₆ * s₁ ^ 6 + 0 * s₁ ^ 7 + q₈ * s₁ ^ 8) *
      Real.exp (0 + 0 * s₁ + (1 / 2) * d₁ * s₁ ^ 2) := by
    simp_rw [hs3 s₁]
    rw [iteratedDeriv_four_poly8_mul_quadExp_zero]
    rw [show 0 + 0 * s₁ + (1 / 2) * d₁ * s₁ ^ 2 = (1 / 2) * d₁ * s₁ ^ 2 by ring]
    dsimp only [q₀, q₂, q₄, q₆, q₈]; ring
  simp_rw [hs2]
  rw [iteratedDeriv_four_poly8_mul_quadExp_zero, Real.exp_zero, wickThreePoly_def]
  dsimp only [q₀, q₂, q₄]; ring

/-! ### Part 2: Printed `a₃(0, 0)` Formula and Exact Separable-Kernel Evaluation -/

/-- Printed 18-term hyperbolic closed-form expression for the third-order zero-endpoint
perturbative coefficient `a₃(0, 0)`. -/
noncomputable def printedCoeffThreeZero (m ω ħ 𝒯 : ℝ) : ℝ :=
  let u := ω * 𝒯
  135 * ħ ^ 6 / (65536 * m ^ 6 * ω ^ 9 * Real.sinh u ^ 6) *
    (115200 * u ^ 3 + 576 * u ^ 3 * Real.cosh (6 * u) -
      225792 * u ^ 2 * Real.sinh (2 * u) - 80640 * u ^ 2 * Real.sinh (4 * u) -
      4032 * u ^ 2 * Real.sinh (6 * u) +
      12 * u * (10800 * u ^ 2 + 791) * Real.cosh (2 * u) +
      768 * u * (27 * u ^ 2 + 101) * Real.cosh (4 * u) -
      95928 * u + 39858 * Real.sinh (2 * u) - 11856 * Real.sinh (4 * u) -
      5427 * Real.sinh (6 * u) + 40 * Real.sinh (8 * u) - 5 * Real.sinh (10 * u) +
      8934 * u * Real.cosh (6 * u) - 72 * u * Real.cosh (8 * u) +
      6 * u * Real.cosh (10 * u))

/-- Definitional expansion of `printedCoeffThreeZero`. -/
theorem printedCoeffThreeZero_def (m ω ħ 𝒯 : ℝ) :
    printedCoeffThreeZero m ω ħ 𝒯 =
      let u := ω * 𝒯
      135 * ħ ^ 6 / (65536 * m ^ 6 * ω ^ 9 * Real.sinh u ^ 6) *
        (115200 * u ^ 3 + 576 * u ^ 3 * Real.cosh (6 * u) -
          225792 * u ^ 2 * Real.sinh (2 * u) - 80640 * u ^ 2 * Real.sinh (4 * u) -
          4032 * u ^ 2 * Real.sinh (6 * u) +
          12 * u * (10800 * u ^ 2 + 791) * Real.cosh (2 * u) +
          768 * u * (27 * u ^ 2 + 101) * Real.cosh (4 * u) -
          95928 * u + 39858 * Real.sinh (2 * u) - 11856 * Real.sinh (4 * u) -
          5427 * Real.sinh (6 * u) + 40 * Real.sinh (8 * u) - 5 * Real.sinh (10 * u) +
          8934 * u * Real.cosh (6 * u) - 72 * u * Real.cosh (8 * u) +
          6 * u * Real.cosh (10 * u)) := by rfl

private lemma integral_sinh4 (u : ℝ) :
    (∫ t in (0 : ℝ)..u, Real.sinh t ^ 4) =
      (1 / 32) * (12 * u - 8 * Real.sinh (2 * u) + Real.sinh (4 * u)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ (1 / 32) * (12 * x - 8 * Real.sinh (2 * x) + Real.sinh (4 * x))) (fun t _ ↦ by
      let d := hasDerivAt_id' t
      convert (((d.const_mul 12).fun_sub ((d.const_mul 2).sinh.const_mul 8)).fun_add
        (d.const_mul 4).sinh).const_mul (1 / 32) using 1
      simp only [Real.sinh_eq, Real.cosh_eq, show (2 : ℝ) * t = t + t by ring,
        show (4 : ℝ) * t = (t + t) + (t + t) by ring, Real.exp_add, Real.exp_neg]
      field_simp [Real.exp_ne_zero t]; ring)
    ((by fun_prop : Continuous fun t ↦ Real.sinh t ^ 4).intervalIntegrable 0 u)]
  simp

private lemma integral_sinh3_sub (u : ℝ) :
    (∫ t in (0 : ℝ)..u, Real.sinh t ^ 3 * Real.sinh (u - t)) =
      (1 / 32) * (9 * Real.sinh u + Real.sinh (3 * u) - 12 * u * Real.cosh u) := by
  let F : ℝ → ℝ := fun x ↦ -(1 / 32) * Real.sinh (4 * x - u) + (1 / 16) * Real.sinh (2 * x + u) +
    (3 / 16) * Real.sinh (2 * x - u) - (3 / 8) * x * Real.cosh u + (3 / 32) * Real.sinh u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun t _ ↦ by
    let d := hasDerivAt_id' t
    convert (((((((d.const_mul 4).sub_const u).sinh.const_mul (-(1 / 32))).fun_add
      (((d.const_mul 2).add_const u).sinh.const_mul (1 / 16))).fun_add
      (((d.const_mul 2).sub_const u).sinh.const_mul (3 / 16))).fun_sub
      ((d.const_mul (3 / 8)).mul_const (Real.cosh u))).add_const ((3 / 32) * Real.sinh u)) using 1
    simp only [Real.sinh_eq, Real.cosh_eq, show (4 : ℝ) * t = (t + t) + (t + t) by ring,
      show (2 : ℝ) * t = t + t by ring, Real.exp_sub, Real.exp_add, Real.exp_neg]
    field_simp [Real.exp_ne_zero t, Real.exp_ne_zero u]; ring)
    ((by fun_prop : Continuous fun t ↦ Real.sinh t ^ 3 * Real.sinh (u - t)).intervalIntegrable 0 u)]
  dsimp only [F]
  rw [show 4 * u - u = 3 * u by ring, show 2 * u + u = 3 * u by ring, show 2 * u - u = u by ring]
  simp only [mul_zero, zero_sub, zero_add, Real.sinh_neg, zero_mul, sub_zero]; ring

private lemma integral_sinh2_sub2 (u : ℝ) :
    (∫ t in (0 : ℝ)..u, Real.sinh t ^ 2 * Real.sinh (u - t) ^ 2) =
      (1 / 16) * (-3 * Real.sinh (2 * u) + 2 * u * Real.cosh (2 * u) + 4 * u) := by
  let F : ℝ → ℝ := fun x ↦ (1 / 32) * Real.sinh (4 * x - 2 * u) - (1 / 8) * Real.sinh (2 * x) -
    (1 / 8) * Real.sinh (2 * x - 2 * u) + (1 / 8) * x * Real.cosh (2 * u) + (1 / 4) * x -
    (3 / 32) * Real.sinh (2 * u)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun t _ ↦ by
    let d := hasDerivAt_id' t
    convert ((((((((d.const_mul 4).sub_const (2 * u)).sinh.const_mul (1 / 32)).fun_sub
      ((d.const_mul 2).sinh.const_mul (1 / 8))).fun_sub
      (((d.const_mul 2).sub_const (2 * u)).sinh.const_mul (1 / 8))).fun_add
      ((d.const_mul (1 / 8)).mul_const (Real.cosh (2 * u)))).fun_add
      (d.const_mul (1 / 4 : ℝ))).sub_const ((3 / 32) * Real.sinh (2 * u))) using 1
    simp only [Real.sinh_eq, Real.cosh_eq, show (4 : ℝ) * t = (t + t) + (t + t) by ring,
      show (2 : ℝ) * t = t + t by ring, show (2 : ℝ) * u = u + u by ring,
      Real.exp_sub, Real.exp_add, Real.exp_neg]
    field_simp [Real.exp_ne_zero t, Real.exp_ne_zero u]; ring)
    ((by fun_prop : Continuous fun t ↦ Real.sinh t ^ 2 * Real.sinh (u - t) ^ 2).intervalIntegrable
      0 u)]
  dsimp only [F]; rw [show 4 * u - 2 * u = 2 * u by ring, show 2 * u - 2 * u = 0 by ring]
  simp only [mul_zero, zero_sub, Real.sinh_neg, Real.sinh_zero, zero_mul, add_zero, sub_zero]; ring

private lemma integral_deg4_homog (u c40 c04 c31 c13 c22 : ℝ) :
    (∫ y in (0 : ℝ)..u,
        c40 * Real.sinh y ^ 4 + c04 * Real.sinh (u - y) ^ 4 +
        c31 * (Real.sinh y ^ 3 * Real.sinh (u - y)) +
        c13 * (Real.sinh (u - y) ^ 3 * Real.sinh y) +
        c22 * (Real.sinh y ^ 2 * Real.sinh (u - y) ^ 2)) =
      (c40 + c04) * (∫ y in (0 : ℝ)..u, Real.sinh y ^ 4) +
      (c31 + c13) * (∫ y in (0 : ℝ)..u, Real.sinh y ^ 3 * Real.sinh (u - y)) +
      c22 * (∫ y in (0 : ℝ)..u, Real.sinh y ^ 2 * Real.sinh (u - y) ^ 2) := by
  have h04 : (∫ y in (0 : ℝ)..u, Real.sinh (u - y) ^ 4) = ∫ y in (0 : ℝ)..u, Real.sinh y ^ 4 := by
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun t ↦ Real.sinh t ^ 4) u (a := (0 : ℝ)) (b := u)
  have h13 : (∫ y in (0 : ℝ)..u, Real.sinh (u - y) ^ 3 * Real.sinh y) =
      ∫ y in (0 : ℝ)..u, Real.sinh y ^ 3 * Real.sinh (u - y) := by
    simpa only [sub_self, sub_zero, sub_sub_cancel] using
      intervalIntegral.integral_comp_sub_left
        (fun t ↦ Real.sinh t ^ 3 * Real.sinh (u - t)) u (a := (0 : ℝ)) (b := u)
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 u)
      ((by fun_prop : Continuous _).intervalIntegrable 0 u),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 u)
      ((by fun_prop : Continuous _).intervalIntegrable 0 u),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 u)
      ((by fun_prop : Continuous _).intervalIntegrable 0 u),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 u)
      ((by fun_prop : Continuous _).intervalIntegrable 0 u)]
  simp_rw [intervalIntegral.integral_const_mul, h04, h13]; ring

private lemma integral_lin4 (u a b : ℝ) :
    (∫ y in (0 : ℝ)..u, (a * Real.sinh y + b * Real.sinh (u - y)) ^ 4) =
      (a ^ 4 + b ^ 4) * (∫ y in (0 : ℝ)..u, Real.sinh y ^ 4) +
      4 * (a ^ 3 * b + a * b ^ 3) * (∫ y in (0 : ℝ)..u, Real.sinh y ^ 3 * Real.sinh (u - y)) +
      6 * a ^ 2 * b ^ 2 * (∫ y in (0 : ℝ)..u, Real.sinh y ^ 2 * Real.sinh (u - y) ^ 2) := by
  rw [show (fun y ↦ (a * Real.sinh y + b * Real.sinh (u - y)) ^ 4) =
      fun y ↦ a ^ 4 * Real.sinh y ^ 4 + b ^ 4 * Real.sinh (u - y) ^ 4 +
        (4 * a ^ 3 * b) * (Real.sinh y ^ 3 * Real.sinh (u - y)) +
        (4 * a * b ^ 3) * (Real.sinh (u - y) ^ 3 * Real.sinh y) +
        (6 * a ^ 2 * b ^ 2) * (Real.sinh y ^ 2 * Real.sinh (u - y) ^ 2) by ext y; ring,
    integral_deg4_homog]; ring

private lemma integral_lin31 (u a b c d : ℝ) :
    (∫ y in (0 : ℝ)..u,
        (a * Real.sinh y + b * Real.sinh (u - y)) ^ 3 *
          (c * Real.sinh y + d * Real.sinh (u - y))) =
      (a ^ 3 * c + b ^ 3 * d) * (∫ y in (0 : ℝ)..u, Real.sinh y ^ 4) +
      (a ^ 3 * d + 3 * a ^ 2 * b * c + b ^ 3 * c + 3 * a * b ^ 2 * d) *
        (∫ y in (0 : ℝ)..u, Real.sinh y ^ 3 * Real.sinh (u - y)) +
      (3 * a ^ 2 * b * d + 3 * a * b ^ 2 * c) *
        (∫ y in (0 : ℝ)..u, Real.sinh y ^ 2 * Real.sinh (u - y) ^ 2) := by
  rw [show (fun y ↦ (a * Real.sinh y + b * Real.sinh (u - y)) ^ 3 *
        (c * Real.sinh y + d * Real.sinh (u - y))) =
      fun y ↦ (a ^ 3 * c) * Real.sinh y ^ 4 + (b ^ 3 * d) * Real.sinh (u - y) ^ 4 +
        (a ^ 3 * d + 3 * a ^ 2 * b * c) * (Real.sinh y ^ 3 * Real.sinh (u - y)) +
        (b ^ 3 * c + 3 * a * b ^ 2 * d) * (Real.sinh (u - y) ^ 3 * Real.sinh y) +
        (3 * a ^ 2 * b * d + 3 * a * b ^ 2 * c) *
          (Real.sinh y ^ 2 * Real.sinh (u - y) ^ 2) by ext y; ring,
    integral_deg4_homog]; ring

private lemma integral_lin22 (u a b c d : ℝ) :
    (∫ y in (0 : ℝ)..u,
        (a * Real.sinh y + b * Real.sinh (u - y)) ^ 2 *
          (c * Real.sinh y + d * Real.sinh (u - y)) ^ 2) =
      (a ^ 2 * c ^ 2 + b ^ 2 * d ^ 2) * (∫ y in (0 : ℝ)..u, Real.sinh y ^ 4) +
      (2 * a ^ 2 * c * d + 2 * a * b * c ^ 2 + 2 * b ^ 2 * c * d + 2 * a * b * d ^ 2) *
        (∫ y in (0 : ℝ)..u, Real.sinh y ^ 3 * Real.sinh (u - y)) +
      (a ^ 2 * d ^ 2 + 4 * a * b * c * d + b ^ 2 * c ^ 2) *
        (∫ y in (0 : ℝ)..u, Real.sinh y ^ 2 * Real.sinh (u - y) ^ 2) := by
  rw [show (fun y ↦ (a * Real.sinh y + b * Real.sinh (u - y)) ^ 2 *
        (c * Real.sinh y + d * Real.sinh (u - y)) ^ 2) =
      fun y ↦ (a ^ 2 * c ^ 2) * Real.sinh y ^ 4 + (b ^ 2 * d ^ 2) * Real.sinh (u - y) ^ 4 +
        (2 * a ^ 2 * c * d + 2 * a * b * c ^ 2) * (Real.sinh y ^ 3 * Real.sinh (u - y)) +
        (2 * b ^ 2 * c * d + 2 * a * b * d ^ 2) * (Real.sinh (u - y) ^ 3 * Real.sinh y) +
        (a ^ 2 * d ^ 2 + 4 * a * b * c * d + b ^ 2 * c ^ 2) *
          (Real.sinh y ^ 2 * Real.sinh (u - y) ^ 2) by ext y; ring,
    integral_deg4_homog]; ring

private lemma integral_diag_lin2 (u a b c d : ℝ) :
    (∫ y in (0 : ℝ)..u,
        (Real.sinh y * Real.sinh (u - y)) *
          (a * Real.sinh y + b * Real.sinh (u - y)) *
          (c * Real.sinh y + d * Real.sinh (u - y))) =
      (a * c + b * d) * (∫ y in (0 : ℝ)..u, Real.sinh y ^ 3 * Real.sinh (u - y)) +
      (a * d + b * c) * (∫ y in (0 : ℝ)..u, Real.sinh y ^ 2 * Real.sinh (u - y) ^ 2) := by
  rw [show (fun y ↦ (Real.sinh y * Real.sinh (u - y)) *
        (a * Real.sinh y + b * Real.sinh (u - y)) *
        (c * Real.sinh y + d * Real.sinh (u - y))) =
      fun y ↦ 0 * Real.sinh y ^ 4 + 0 * Real.sinh (u - y) ^ 4 +
        (a * c) * (Real.sinh y ^ 3 * Real.sinh (u - y)) +
        (b * d) * (Real.sinh (u - y) ^ 3 * Real.sinh y) +
        (a * d + b * c) * (Real.sinh y ^ 2 * Real.sinh (u - y) ^ 2) by ext y; ring,
    integral_deg4_homog]; ring

private lemma triple_integral_affine_scale {ω τ_a τ_b : ℝ} (hω : ω ≠ 0) (F : ℝ → ℝ → ℝ → ℝ) :
    (∫ τ₁ in τ_a..τ_b, ∫ τ₂ in τ_a..τ_b, ∫ τ₃ in τ_a..τ_b,
        F (ω * (τ₁ - τ_a)) (ω * (τ₂ - τ_a)) (ω * (τ₃ - τ_a))) =
      ω⁻¹ ^ 3 * ∫ y₁ in (0 : ℝ)..(ω * (τ_b - τ_a)),
        ∫ y₂ in (0 : ℝ)..(ω * (τ_b - τ_a)),
        ∫ y₃ in (0 : ℝ)..(ω * (τ_b - τ_a)), F y₁ y₂ y₃ := by
  have h1 (τ₁ τ₂ : ℝ) :
      (∫ τ₃ in τ_a..τ_b, F (ω * (τ₁ - τ_a)) (ω * (τ₂ - τ_a)) (ω * (τ₃ - τ_a))) =
        ω⁻¹ * ∫ y₃ in (0 : ℝ)..(ω * (τ_b - τ_a)),
          F (ω * (τ₁ - τ_a)) (ω * (τ₂ - τ_a)) y₃ := by
    rw [show (fun τ₃ ↦ F (ω * (τ₁ - τ_a)) (ω * (τ₂ - τ_a)) (ω * (τ₃ - τ_a))) =
        fun τ₃ ↦ F (ω * (τ₁ - τ_a)) (ω * (τ₂ - τ_a)) (ω * τ₃ + (-ω * τ_a)) by
          ext τ₃; congr 1; ring,
      intervalIntegral.integral_comp_mul_add _ hω (-ω * τ_a), smul_eq_mul,
      show ω * τ_a + -ω * τ_a = 0 by ring, show ω * τ_b + -ω * τ_a = ω * (τ_b - τ_a) by ring]
  have h2 (τ₁ : ℝ) :
      (∫ τ₂ in τ_a..τ_b, ∫ y₃ in (0 : ℝ)..(ω * (τ_b - τ_a)),
          F (ω * (τ₁ - τ_a)) (ω * (τ₂ - τ_a)) y₃) =
        ω⁻¹ * ∫ y₂ in (0 : ℝ)..(ω * (τ_b - τ_a)),
          ∫ y₃ in (0 : ℝ)..(ω * (τ_b - τ_a)), F (ω * (τ₁ - τ_a)) y₂ y₃ := by
    have hsub : (fun τ₂ ↦ ∫ y₃ in (0 : ℝ)..(ω * (τ_b - τ_a)),
          F (ω * (τ₁ - τ_a)) (ω * (τ₂ - τ_a)) y₃) =
        fun τ₂ ↦ (fun y₂ ↦ ∫ y₃ in (0 : ℝ)..(ω * (τ_b - τ_a)),
          F (ω * (τ₁ - τ_a)) y₂ y₃) (ω * τ₂ + (-ω * τ_a)) := by
      ext τ₂; simp only [show ω * τ₂ + -ω * τ_a = ω * (τ₂ - τ_a) by ring]
    rw [hsub, intervalIntegral.integral_comp_mul_add
        (fun y₂ ↦ ∫ y₃ in (0 : ℝ)..(ω * (τ_b - τ_a)), F (ω * (τ₁ - τ_a)) y₂ y₃) hω (-ω * τ_a),
      smul_eq_mul, show ω * τ_a + -ω * τ_a = 0 by ring,
      show ω * τ_b + -ω * τ_a = ω * (τ_b - τ_a) by ring]
  simp_rw [h1, intervalIntegral.integral_const_mul, h2, intervalIntegral.integral_const_mul]
  have hsub1 : (fun τ₁ ↦ ∫ y₂ in (0 : ℝ)..(ω * (τ_b - τ_a)),
        ∫ y₃ in (0 : ℝ)..(ω * (τ_b - τ_a)), F (ω * (τ₁ - τ_a)) y₂ y₃) =
      fun τ₁ ↦ (fun y₁ ↦ ∫ y₂ in (0 : ℝ)..(ω * (τ_b - τ_a)),
        ∫ y₃ in (0 : ℝ)..(ω * (τ_b - τ_a)), F y₁ y₂ y₃) (ω * τ₁ + (-ω * τ_a)) := by
    ext τ₁; simp only [show ω * τ₁ + -ω * τ_a = ω * (τ₁ - τ_a) by ring]
  rw [hsub1, intervalIntegral.integral_comp_mul_add
      (fun y₁ ↦ ∫ y₂ in (0 : ℝ)..(ω * (τ_b - τ_a)), ∫ y₃ in (0 : ℝ)..(ω * (τ_b - τ_a)),
        F y₁ y₂ y₃) hω (-ω * τ_a),
    smul_eq_mul, show ω * τ_a + -ω * τ_a = 0 by ring,
    show ω * τ_b + -ω * τ_a = ω * (τ_b - τ_a) by ring]
  ring

private lemma separableCoeffThreeZero_eq_cubic {m ω ħ τ_a τ_b : ℝ}
    (hm : m ≠ 0) (hω : 0 < ω) (hħ : ħ ≠ 0) (hτ : τ_a < τ_b) :
    let u := ω * (τ_b - τ_a)
    let I40 := ∫ y in (0 : ℝ)..u, Real.sinh y ^ 4
    let I31 := ∫ y in (0 : ℝ)..u, Real.sinh y ^ 3 * Real.sinh (u - y)
    let I22 := ∫ y in (0 : ℝ)..u, Real.sinh y ^ 2 * Real.sinh (u - y) ^ 2
    separableCoeffThreeZero m ω ħ τ_a τ_b =
      ħ ^ 6 / (m ^ 6 * ω ^ 9 * Real.sinh u ^ 6) *
        (2430 * I22 ^ 3 + 6480 * I22 * I31 ^ 2 + 405 * I22 * I40 ^ 2 + 1080 * I31 ^ 2 * I40) := by
  intro u I40 I31 I22
  have hu : 0 < u := mul_pos hω (sub_pos.mpr hτ)
  have hsh : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
  let D : ℝ := m * ω * ħ * Real.sinh u
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hm hω.ne') hħ) hsh
  let S : ℝ → ℝ := fun y ↦ Real.sinh y
  let T : ℝ → ℝ := fun y ↦ Real.sinh (u - y)
  let W : ℝ → ℝ → ℝ → ℝ := fun y₁ y₂ y₃ ↦
    wickThreePoly (S y₁ * T y₁) (S y₂ * T y₂) (S y₃ * T y₃)
      ((T y₁ * S y₂ + T y₂ * S y₁) / 2) ((T y₁ * S y₃ + T y₃ * S y₁) / 2)
      ((T y₂ * S y₃ + T y₃ * S y₂) / 2)
  have hscale : separableCoeffThreeZero m ω ħ τ_a τ_b =
      (ħ ^ 12 / (D ^ 6 * ω ^ 3)) * ∫ y₁ in (0 : ℝ)..u, ∫ y₂ in (0 : ℝ)..u,
        ∫ y₃ in (0 : ℝ)..u, W y₁ y₂ y₃ := by
    rw [separableCoeffThreeZero_def]
    have hpt : ∀ τ₁ τ₂ τ₃ : ℝ,
        ħ ^ 12 * wickThreePoly
          (separableGreenKernel m ω ħ τ_a τ_b τ₁ τ₁)
          (separableGreenKernel m ω ħ τ_a τ_b τ₂ τ₂)
          (separableGreenKernel m ω ħ τ_a τ_b τ₃ τ₃)
          (separableGreenKernel m ω ħ τ_a τ_b τ₁ τ₂)
          (separableGreenKernel m ω ħ τ_a τ_b τ₁ τ₃)
          (separableGreenKernel m ω ħ τ_a τ_b τ₂ τ₃) =
        (ħ ^ 12 / D ^ 6) * W (ω * (τ₁ - τ_a)) (ω * (τ₂ - τ_a)) (ω * (τ₃ - τ_a)) := by
      intro τ₁ τ₂ τ₃
      dsimp only [W, S, T]
      rw [show u - ω * (τ₁ - τ_a) = ω * (τ_b - τ₁) by dsimp only [u]; ring,
        show u - ω * (τ₂ - τ_a) = ω * (τ_b - τ₂) by dsimp only [u]; ring,
        show u - ω * (τ₃ - τ_a) = ω * (τ_b - τ₃) by dsimp only [u]; ring]
      simp only [wickThreePoly_def, separableGreenKernel_def]
      rw [show 2 * m * ω * ħ * Real.sinh (ω * (τ_b - τ_a)) = 2 * D by dsimp only [D, u]; ring]
      field_simp [hD]; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    rw [triple_integral_affine_scale hω.ne' W]; field_simp [hω.ne', hD]; ring
  have hInt3 (y₁ y₂ : ℝ) : (∫ y₃ in (0 : ℝ)..u, W y₁ y₂ y₃) =
      ((135 / 2) * I22 * T y₁ ^ 4 + 180 * I31 * (S y₁ * T y₁ ^ 3) +
        (135 / 2) * I40 * (S y₁ ^ 2 * T y₁ ^ 2)) * S y₂ ^ 4 +
      ((135 / 2) * I22 * S y₁ ^ 4 + 180 * I31 * (S y₁ ^ 3 * T y₁) +
        (135 / 2) * I40 * (S y₁ ^ 2 * T y₁ ^ 2)) * T y₂ ^ 4 +
      (1080 * I22 * (S y₁ * T y₁ ^ 3) + 1080 * I31 * (S y₁ ^ 2 * T y₁ ^ 2) +
        180 * I31 * T y₁ ^ 4 + 180 * I40 * (S y₁ ^ 3 * T y₁)) * (S y₂ ^ 3 * T y₂) +
      (1080 * I22 * (S y₁ ^ 3 * T y₁) + 1080 * I31 * (S y₁ ^ 2 * T y₁ ^ 2) +
        180 * I31 * S y₁ ^ 4 + 180 * I40 * (S y₁ * T y₁ ^ 3)) * (T y₂ ^ 3 * S y₂) +
      (2430 * I22 * (S y₁ ^ 2 * T y₁ ^ 2) + 1080 * I31 * (S y₁ ^ 3 * T y₁) +
        1080 * I31 * (S y₁ * T y₁ ^ 3) + (135 / 2) * I40 * S y₁ ^ 4 +
        (135 / 2) * I40 * T y₁ ^ 4) * (S y₂ ^ 2 * T y₂ ^ 2) := by
    let d₁ := S y₁ * T y₁; let d₂ := S y₂ * T y₂
    let g₁₂ := (T y₁ * S y₂ + T y₂ * S y₁) / 2
    let f1 : ℝ → ℝ := fun y₃ ↦
      (27 * d₁ ^ 2 * d₂ ^ 2 + 216 * d₁ * d₂ * g₁₂ ^ 2 + 72 * g₁₂ ^ 4) * (S y₃ ^ 2 * T y₃ ^ 2)
    let f2 : ℝ → ℝ := fun y₃ ↦
      (54 * d₁ ^ 2 * d₂ + 216 * d₁ * g₁₂ ^ 2) *
        ((S y₃ * T y₃) * (T y₂ * S y₃ + S y₂ * T y₃) * (T y₂ * S y₃ + S y₂ * T y₃))
    let f3 : ℝ → ℝ := fun y₃ ↦
      (54 * d₂ ^ 2 * d₁ + 216 * d₂ * g₁₂ ^ 2) *
        ((S y₃ * T y₃) * (T y₁ * S y₃ + S y₁ * T y₃) * (T y₁ * S y₃ + S y₁ * T y₃))
    let f4 : ℝ → ℝ := fun y₃ ↦
      (432 * d₁ * d₂ * g₁₂ + 288 * g₁₂ ^ 3) *
        ((S y₃ * T y₃) * (T y₁ * S y₃ + S y₁ * T y₃) * (T y₂ * S y₃ + S y₂ * T y₃))
    let f5 : ℝ → ℝ := fun y₃ ↦
      ((9 / 2) * d₁ ^ 2) * (T y₂ * S y₃ + S y₂ * T y₃) ^ 4
    let f6 : ℝ → ℝ := fun y₃ ↦
      ((9 / 2) * d₂ ^ 2) * (T y₁ * S y₃ + S y₁ * T y₃) ^ 4
    let f7 : ℝ → ℝ := fun y₃ ↦
      (72 * d₁ * g₁₂) * ((T y₂ * S y₃ + S y₂ * T y₃) ^ 3 * (T y₁ * S y₃ + S y₁ * T y₃))
    let f8 : ℝ → ℝ := fun y₃ ↦
      (72 * d₂ * g₁₂) * ((T y₁ * S y₃ + S y₁ * T y₃) ^ 3 * (T y₂ * S y₃ + S y₂ * T y₃))
    let f9 : ℝ → ℝ := fun y₃ ↦
      (54 * d₁ * d₂ + 108 * g₁₂ ^ 2) *
        ((T y₁ * S y₃ + S y₁ * T y₃) ^ 2 * (T y₂ * S y₃ + S y₂ * T y₃) ^ 2)
    have hW : (fun y₃ ↦ W y₁ y₂ y₃) =
        fun y₃ ↦ (((((((f1 y₃ + f2 y₃) + f3 y₃) + f4 y₃) + f5 y₃) + f6 y₃) + f7 y₃) + f8 y₃) +
          f9 y₃ := by
      ext y₃; dsimp only [W, f1, f2, f3, f4, f5, f6, f7, f8, f9, d₁, d₂, g₁₂]
      rw [wickThreePoly_def]; ring
    have hc1 : Continuous f1 := by dsimp only [f1, S, T]; fun_prop
    have hc2 : Continuous f2 := by dsimp only [f2, S, T]; fun_prop
    have hc3 : Continuous f3 := by dsimp only [f3, S, T]; fun_prop
    have hc4 : Continuous f4 := by dsimp only [f4, S, T]; fun_prop
    have hc5 : Continuous f5 := by dsimp only [f5, S, T]; fun_prop
    have hc6 : Continuous f6 := by dsimp only [f6, S, T]; fun_prop
    have hc7 : Continuous f7 := by dsimp only [f7, S, T]; fun_prop
    have hc8 : Continuous f8 := by dsimp only [f8, S, T]; fun_prop
    have hc9 : Continuous f9 := by dsimp only [f9, S, T]; fun_prop
    have hc12 := hc1.fun_add hc2
    have hc13 := hc12.fun_add hc3
    have hc14 := hc13.fun_add hc4
    have hc15 := hc14.fun_add hc5
    have hc16 := hc15.fun_add hc6
    have hc17 := hc16.fun_add hc7
    have hc18 := hc17.fun_add hc8
    rw [hW,
      intervalIntegral.integral_add (hc18.intervalIntegrable 0 u) (hc9.intervalIntegrable 0 u),
      intervalIntegral.integral_add (hc17.intervalIntegrable 0 u) (hc8.intervalIntegrable 0 u),
      intervalIntegral.integral_add (hc16.intervalIntegrable 0 u) (hc7.intervalIntegrable 0 u),
      intervalIntegral.integral_add (hc15.intervalIntegrable 0 u) (hc6.intervalIntegrable 0 u),
      intervalIntegral.integral_add (hc14.intervalIntegrable 0 u) (hc5.intervalIntegrable 0 u),
      intervalIntegral.integral_add (hc13.intervalIntegrable 0 u) (hc4.intervalIntegrable 0 u),
      intervalIntegral.integral_add (hc12.intervalIntegrable 0 u) (hc3.intervalIntegrable 0 u),
      intervalIntegral.integral_add (hc1.intervalIntegrable 0 u) (hc2.intervalIntegrable 0 u)]
    dsimp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, S, T]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [integral_diag_lin2, integral_diag_lin2, integral_diag_lin2,
      integral_lin4, integral_lin4, integral_lin31, integral_lin31, integral_lin22]
    change _ = _
    dsimp only [d₁, d₂, g₁₂, I40, I31, I22, S, T]; ring
  have hInt2 (y₁ : ℝ) : (∫ y₂ in (0 : ℝ)..u, ∫ y₃ in (0 : ℝ)..u, W y₁ y₂ y₃) =
      (135 * I22 * I40 + 180 * I31 ^ 2) * S y₁ ^ 4 +
      (135 * I22 * I40 + 180 * I31 ^ 2) * T y₁ ^ 4 +
      (2160 * I22 * I31 + 360 * I31 * I40) * (S y₁ ^ 3 * T y₁) +
      (2160 * I22 * I31 + 360 * I31 * I40) * (T y₁ ^ 3 * S y₁) +
      (2430 * I22 ^ 2 + 2160 * I31 ^ 2 + 135 * I40 ^ 2) * (S y₁ ^ 2 * T y₁ ^ 2) := by
    simp_rw [hInt3 y₁]
    dsimp only [S, T]
    rw [show (fun y₂ ↦
        ((135 / 2) * I22 * Real.sinh (u - y₁) ^ 4 +
          180 * I31 * (Real.sinh y₁ * Real.sinh (u - y₁) ^ 3) +
          (135 / 2) * I40 * (Real.sinh y₁ ^ 2 * Real.sinh (u - y₁) ^ 2)) * Real.sinh y₂ ^ 4 +
        ((135 / 2) * I22 * Real.sinh y₁ ^ 4 +
          180 * I31 * (Real.sinh y₁ ^ 3 * Real.sinh (u - y₁)) +
          (135 / 2) * I40 * (Real.sinh y₁ ^ 2 * Real.sinh (u - y₁) ^ 2)) *
          Real.sinh (u - y₂) ^ 4 +
        (1080 * I22 * (Real.sinh y₁ * Real.sinh (u - y₁) ^ 3) +
          1080 * I31 * (Real.sinh y₁ ^ 2 * Real.sinh (u - y₁) ^ 2) +
          180 * I31 * Real.sinh (u - y₁) ^ 4 +
          180 * I40 * (Real.sinh y₁ ^ 3 * Real.sinh (u - y₁))) *
          (Real.sinh y₂ ^ 3 * Real.sinh (u - y₂)) +
        (1080 * I22 * (Real.sinh y₁ ^ 3 * Real.sinh (u - y₁)) +
          1080 * I31 * (Real.sinh y₁ ^ 2 * Real.sinh (u - y₁) ^ 2) +
          180 * I31 * Real.sinh y₁ ^ 4 +
          180 * I40 * (Real.sinh y₁ * Real.sinh (u - y₁) ^ 3)) *
          (Real.sinh (u - y₂) ^ 3 * Real.sinh y₂) +
        (2430 * I22 * (Real.sinh y₁ ^ 2 * Real.sinh (u - y₁) ^ 2) +
          1080 * I31 * (Real.sinh y₁ ^ 3 * Real.sinh (u - y₁)) +
          1080 * I31 * (Real.sinh y₁ * Real.sinh (u - y₁) ^ 3) +
          (135 / 2) * I40 * Real.sinh y₁ ^ 4 +
          (135 / 2) * I40 * Real.sinh (u - y₁) ^ 4) *
          (Real.sinh y₂ ^ 2 * Real.sinh (u - y₂) ^ 2)) = _ from rfl,
      integral_deg4_homog]
    dsimp only [I40, I31, I22]; ring
  have hInt1 : (∫ y₁ in (0 : ℝ)..u, ∫ y₂ in (0 : ℝ)..u, ∫ y₃ in (0 : ℝ)..u, W y₁ y₂ y₃) =
      2430 * I22 ^ 3 + 6480 * I22 * I31 ^ 2 + 405 * I22 * I40 ^ 2 + 1080 * I31 ^ 2 * I40 := by
    simp_rw [hInt2]; dsimp only [S, T]; rw [integral_deg4_homog]
    dsimp only [I40, I31, I22]; ring
  rw [hscale, hInt1]; dsimp only [D]; field_simp [hm, hω.ne', hħ, hsh]

/-- Exact closed-form evaluation of `separableCoeffThreeZero`: the non-time-ordered separable
Green's function reproduces the printed 18-term hyperbolic expression `printedCoeffThreeZero`
identically. -/
theorem separableCoeffThreeZero_eq {m ω ħ τ_a τ_b : ℝ}
    (hm : m ≠ 0) (hω : 0 < ω) (hħ : ħ ≠ 0) (hτ : τ_a < τ_b) :
    separableCoeffThreeZero m ω ħ τ_a τ_b = printedCoeffThreeZero m ω ħ (τ_b - τ_a) := by
  rw [separableCoeffThreeZero_eq_cubic hm hω hħ hτ, printedCoeffThreeZero_def]
  set u : ℝ := ω * (τ_b - τ_a)
  rw [integral_sinh4 u, integral_sinh3_sub u, integral_sinh2_sub2 u]
  have he (n : ℕ) : Real.exp ((n : ℝ) * u) = Real.exp u ^ n := by rw [← Real.exp_nat_mul]
  have h2 : Real.exp (2 * u) = Real.exp u ^ 2 := by simpa using he 2
  have h3 : Real.exp (3 * u) = Real.exp u ^ 3 := by simpa using he 3
  have h4 : Real.exp (4 * u) = Real.exp u ^ 4 := by simpa using he 4
  have h6 : Real.exp (6 * u) = Real.exp u ^ 6 := by simpa using he 6
  have h8 : Real.exp (8 * u) = Real.exp u ^ 8 := by simpa using he 8
  have h10 : Real.exp (10 * u) = Real.exp u ^ 10 := by simpa using he 10
  have hsh : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hω (sub_pos.mpr hτ))).ne'
  have halg :
      2430 * ((1 / 16) * (-3 * Real.sinh (2 * u) + 2 * u * Real.cosh (2 * u) + 4 * u)) ^ 3 +
      6480 * ((1 / 16) * (-3 * Real.sinh (2 * u) + 2 * u * Real.cosh (2 * u) + 4 * u)) *
        ((1 / 32) * (9 * Real.sinh u + Real.sinh (3 * u) - 12 * u * Real.cosh u)) ^ 2 +
      405 * ((1 / 16) * (-3 * Real.sinh (2 * u) + 2 * u * Real.cosh (2 * u) + 4 * u)) *
        ((1 / 32) * (12 * u - 8 * Real.sinh (2 * u) + Real.sinh (4 * u))) ^ 2 +
      1080 * ((1 / 32) * (9 * Real.sinh u + Real.sinh (3 * u) - 12 * u * Real.cosh u)) ^ 2 *
        ((1 / 32) * (12 * u - 8 * Real.sinh (2 * u) + Real.sinh (4 * u))) =
      (135 / 65536) *
        (115200 * u ^ 3 + 576 * u ^ 3 * Real.cosh (6 * u) -
          225792 * u ^ 2 * Real.sinh (2 * u) - 80640 * u ^ 2 * Real.sinh (4 * u) -
          4032 * u ^ 2 * Real.sinh (6 * u) +
          12 * u * (10800 * u ^ 2 + 791) * Real.cosh (2 * u) +
          768 * u * (27 * u ^ 2 + 101) * Real.cosh (4 * u) -
          95928 * u + 39858 * Real.sinh (2 * u) - 11856 * Real.sinh (4 * u) -
          5427 * Real.sinh (6 * u) + 40 * Real.sinh (8 * u) - 5 * Real.sinh (10 * u) +
          8934 * u * Real.cosh (6 * u) - 72 * u * Real.cosh (8 * u) +
          6 * u * Real.cosh (10 * u)) := by
    simp only [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, h2, h3, h4, h6, h8, h10]
    field_simp [Real.exp_ne_zero u]; ring
  rw [halg]; field_simp [hm, hω.ne', hsh]

/-! ### Part 3: Strict Domination and Unit-Parameter Counterexample -/

/-- Strict domination of the true time-ordered third-order coefficient `firstSeriesCoeffThreeZero`
by the printed hyperbolic expression `printedCoeffThreeZero` for all positive parameters and
`τ_a < τ_b`. -/
theorem firstSeriesCoeffThreeZero_lt_printedCoeffThreeZero {m ω ħ τ_a τ_b : ℝ}
    (hm : 0 < m) (hω : 0 < ω) (hħ : 0 < ħ) (hτ : τ_a < τ_b) :
    firstSeriesCoeffThreeZero m ω ħ τ_a τ_b < printedCoeffThreeZero m ω ħ (τ_b - τ_a) := by
  rw [← separableCoeffThreeZero_eq hm.ne' hω hħ.ne' hτ]
  exact firstSeriesCoeffThreeZero_lt_separableCoeffThreeZero hm hω hħ hτ

/-- Concrete unit-parameter counterexample (`m = ω = ħ = 1`, `τ_a = 0`, `τ_b = 1`): the printed
third-order formula lies strictly between `1` and `2` (matching the reported value `1.67012`),
whereas the true time-ordered third-order coefficient is strictly smaller and therefore distinct
from the printed expression. -/
theorem a3_timeOrdered_vs_printed_counterexample :
    firstSeriesCoeffThreeZero 1 1 1 0 1 < printedCoeffThreeZero 1 1 1 1 ∧
      firstSeriesCoeffThreeZero 1 1 1 0 1 ≠ printedCoeffThreeZero 1 1 1 1 ∧
      1 < printedCoeffThreeZero 1 1 1 1 ∧ printedCoeffThreeZero 1 1 1 1 < 2 := by
  have hlt : firstSeriesCoeffThreeZero 1 1 1 0 1 < printedCoeffThreeZero 1 1 1 1 := by
    simpa only [sub_zero] using
      firstSeriesCoeffThreeZero_lt_printedCoeffThreeZero one_pos one_pos one_pos one_pos
  refine ⟨hlt, hlt.ne, ?_⟩
  rw [show printedCoeffThreeZero 1 1 1 1 = separableCoeffThreeZero 1 1 1 0 1 by
        simpa only [sub_zero] using
          (separableCoeffThreeZero_eq one_ne_zero one_pos one_ne_zero one_pos).symm,
    separableCoeffThreeZero_eq_cubic one_ne_zero one_pos one_ne_zero one_pos]
  simp only [sub_zero, one_pow, mul_one, one_mul, one_div]
  rw [integral_sinh4 1, integral_sinh3_sub 1, integral_sinh2_sub2 1]
  simp only [mul_one]
  set e : ℝ := Real.exp 1
  have hlo : (2718 / 1000 : ℝ) < e := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hhi : e < 2719 / 1000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hilo : (1000 / 2719 : ℝ) < e⁻¹ := by
    simpa only [show (1000 / 2719 : ℝ) = (2719 / 1000 : ℝ)⁻¹ by norm_num] using
      inv_strictAnti₀ (by positivity) hhi
  have hihi : e⁻¹ < 1000 / 2718 := by
    simpa only [show (1000 / 2718 : ℝ) = (2718 / 1000 : ℝ)⁻¹ by norm_num] using
      inv_strictAnti₀ (by norm_num) hlo
  have he2l : (7387 / 1000 : ℝ) < e ^ 2 := by nlinarith only [hlo]
  have he2h : e ^ 2 < 7393 / 1000 := by nlinarith only [hlo, hhi]
  have hi2l : (135 / 1000 : ℝ) < e⁻¹ ^ 2 := by nlinarith only [hilo]
  have hi2h : e⁻¹ ^ 2 < 136 / 1000 := by nlinarith only [hilo, hihi]
  have he3l : (20079 / 1000 : ℝ) < e ^ 3 := by
    nlinarith only [show e ^ 3 = e ^ 2 * e by ring, he2l, hlo]
  have he3h : e ^ 3 < 20102 / 1000 := by
    nlinarith only [show e ^ 3 = e ^ 2 * e by ring, he2l, he2h, hlo, hhi]
  have hi3l : (49 / 1000 : ℝ) < e⁻¹ ^ 3 := by
    nlinarith only [show e⁻¹ ^ 3 = e⁻¹ ^ 2 * e⁻¹ by ring, hi2l, hilo]
  have hi3h : e⁻¹ ^ 3 < 50 / 1000 := by
    nlinarith only [show e⁻¹ ^ 3 = e⁻¹ ^ 2 * e⁻¹ by ring, hi2l, hi2h, hilo, hihi]
  have he4l : (54567 / 1000 : ℝ) < e ^ 4 := by
    nlinarith only [show e ^ 4 = (e ^ 2) ^ 2 by ring, he2l]
  have he4h : e ^ 4 < 54657 / 1000 := by
    nlinarith only [show e ^ 4 = (e ^ 2) ^ 2 by ring, he2l, he2h]
  have hi4l : (18 / 1000 : ℝ) < e⁻¹ ^ 4 := by
    nlinarith only [show e⁻¹ ^ 4 = (e⁻¹ ^ 2) ^ 2 by ring, hi2l]
  have hi4h : e⁻¹ ^ 4 < 19 / 1000 := by
    nlinarith only [show e⁻¹ ^ 4 = (e⁻¹ ^ 2) ^ 2 by ring, hi2l, hi2h]
  have hr2 : Real.exp 2 = e ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hr3 : Real.exp 3 = e ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hr4 : Real.exp 4 = e ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hshl : (1175 / 1000 : ℝ) < Real.sinh 1 := by
    have h : Real.sinh 1 = (e - e⁻¹) / 2 := by rw [Real.sinh_eq, Real.exp_neg]
    linarith only [h, hlo, hihi]
  have hshh : Real.sinh 1 < 1176 / 1000 := by
    have h : Real.sinh 1 = (e - e⁻¹) / 2 := by rw [Real.sinh_eq, Real.exp_neg]
    linarith only [h, hhi, hilo]
  have hsh2l : (138 / 100 : ℝ) < Real.sinh 1 ^ 2 := by nlinarith only [hshl]
  have hsh2h : Real.sinh 1 ^ 2 < 139 / 100 := by nlinarith only [hshl, hshh]
  have hsh6l : (262 / 100 : ℝ) < Real.sinh 1 ^ 6 := by
    have h : Real.sinh 1 ^ 6 = (Real.sinh 1 ^ 2) ^ 3 := by ring
    nlinarith only [h, hsh2l, sq_nonneg (Real.sinh 1 ^ 2 - 138 / 100)]
  have hsh6h : Real.sinh 1 ^ 6 < 269 / 100 := by
    have h : Real.sinh 1 ^ 6 = (Real.sinh 1 ^ 2) ^ 3 := by ring
    have hsq : Real.sinh 1 ^ 4 < 194 / 100 := by
      nlinarith only [show Real.sinh 1 ^ 4 = (Real.sinh 1 ^ 2) ^ 2 by ring, hsh2l, hsh2h]
    nlinarith only [show Real.sinh 1 ^ 6 = Real.sinh 1 ^ 4 * Real.sinh 1 ^ 2 by ring,
      hsq, hsh2l, hsh2h, sq_nonneg (Real.sinh 1 ^ 2)]
  set I40 : ℝ := (1 / 32) * (12 - 8 * Real.sinh 2 + Real.sinh 4)
  set I31 : ℝ := (1 / 32) * (9 * Real.sinh 1 + Real.sinh 3 - 12 * Real.cosh 1)
  set I22 : ℝ := (1 / 16) * (-3 * Real.sinh 2 + 2 * Real.cosh 2 + 4)
  have hI40 : (102 / 320 : ℝ) < I40 ∧ I40 < 104 / 320 := by
    have h : 32 * I40 = 12 - 4 * e ^ 2 + 4 * e⁻¹ ^ 2 + (1 / 2) * e ^ 4 - (1 / 2) * e⁻¹ ^ 4 := by
      simp only [I40, Real.sinh_eq, Real.exp_neg, hr2, hr4, ← inv_pow]; ring
    exact ⟨by linarith only [h, he2h, hi2l, he4l, hi4h],
      by linarith only [h, he2l, hi2h, he4h, hi4l]⟩
  have hI31 : (207 / 3200 : ℝ) < I31 ∧ I31 < 210 / 3200 := by
    have h : 32 * I31 = -(3 / 2) * e - (21 / 2) * e⁻¹ + (1 / 2) * e ^ 3 - (1 / 2) * e⁻¹ ^ 3 := by
      simp only [I31, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hr3, ← inv_pow]; ring
    exact ⟨by linarith only [h, hhi, hihi, he3l, hi3h],
      by linarith only [h, hlo, hilo, he3h, hi3l]⟩
  have hI22 : (64 / 1600 : ℝ) < I22 ∧ I22 < 65 / 1600 := by
    have h : 16 * I22 = 4 - (1 / 2) * e ^ 2 + (5 / 2) * e⁻¹ ^ 2 := by
      simp only [I22, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hr2, ← inv_pow]; ring
    exact ⟨by linarith only [h, he2h, hi2l], by linarith only [h, he2l, hi2h]⟩
  have hI40_sq : (102 / 320 : ℝ) ^ 2 < I40 ^ 2 ∧ I40 ^ 2 < (104 / 320 : ℝ) ^ 2 :=
    ⟨by nlinarith only [hI40.1], by nlinarith only [hI40.1, hI40.2]⟩
  have hI31_sq : (207 / 3200 : ℝ) ^ 2 < I31 ^ 2 ∧ I31 ^ 2 < (210 / 3200 : ℝ) ^ 2 :=
    ⟨by nlinarith only [hI31.1], by nlinarith only [hI31.1, hI31.2]⟩
  have hI22_sq : (64 / 1600 : ℝ) ^ 2 < I22 ^ 2 ∧ I22 ^ 2 < (65 / 1600 : ℝ) ^ 2 :=
    ⟨by nlinarith only [hI22.1], by nlinarith only [hI22.1, hI22.2]⟩
  have hI22_cb : (64 / 1600 : ℝ) ^ 3 < I22 ^ 3 ∧ I22 ^ 3 < (65 / 1600 : ℝ) ^ 3 :=
    ⟨by nlinarith only [show I22 ^ 3 = I22 ^ 2 * I22 by ring, hI22_sq.1, hI22.1],
      by nlinarith only [show I22 ^ 3 = I22 ^ 2 * I22 by ring,
        hI22_sq.1, hI22_sq.2, hI22.1, hI22.2]⟩
  have hnum_lo : (4 : ℝ) <
      2430 * I22 ^ 3 + 6480 * I22 * I31 ^ 2 + 405 * I22 * I40 ^ 2 + 1080 * I31 ^ 2 * I40 := by
    have t1 : (64 / 1600 : ℝ) * (207 / 3200 : ℝ) ^ 2 < I22 * I31 ^ 2 :=
      by nlinarith only [hI22.1, hI31_sq.1]
    have t2 : (64 / 1600 : ℝ) * (102 / 320 : ℝ) ^ 2 < I22 * I40 ^ 2 :=
      by nlinarith only [hI22.1, hI40_sq.1]
    have t3 : (207 / 3200 : ℝ) ^ 2 * (102 / 320 : ℝ) < I31 ^ 2 * I40 :=
      by nlinarith only [hI31_sq.1, hI40.1]
    linarith only [hI22_cb.1, t1, t2, t3]
  have hnum_hi :
      2430 * I22 ^ 3 + 6480 * I22 * I31 ^ 2 + 405 * I22 * I40 ^ 2 + 1080 * I31 ^ 2 * I40 < 5 := by
    have t1 : I22 * I31 ^ 2 < (65 / 1600 : ℝ) * (210 / 3200 : ℝ) ^ 2 :=
      by nlinarith only [hI22.1, hI22.2, hI31_sq.1, hI31_sq.2]
    have t2 : I22 * I40 ^ 2 < (65 / 1600 : ℝ) * (104 / 320 : ℝ) ^ 2 :=
      by nlinarith only [hI22.1, hI22.2, hI40_sq.1, hI40_sq.2]
    have t3 : I31 ^ 2 * I40 < (210 / 3200 : ℝ) ^ 2 * (104 / 320 : ℝ) :=
      by nlinarith only [hI31_sq.1, hI31_sq.2, hI40.1, hI40.2]
    linarith only [hI22_cb.2, t1, t2, t3]
  have hden : 0 < Real.sinh 1 ^ 6 := by linarith only [hsh6l]
  rw [inv_mul_eq_div, lt_div_iff₀ hden, div_lt_iff₀ hden]
  exact ⟨by linarith only [hnum_lo, hsh6h], by linarith only [hnum_hi, hsh6l]⟩

end Papers.arxiv_2406_01454
