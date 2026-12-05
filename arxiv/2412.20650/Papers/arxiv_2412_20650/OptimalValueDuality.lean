module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.OptimalControl

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Duality Identity and Explicit Value Function Formula (`Theorem 3.5`)

This module defines `optimalValueFormula` (`\eqref{eq: optimal cost fuctional}`,
`lines 1098–1109`) and establishes the Hamiltonian–cost duality identity
`two_mul_quadraticCostOfTriple_eq_duality` (`lines 1159–1163`), together with product-measure
inner-product expectation and adjoint-splitting helpers used to complete Theorem 3.5 of Wencan
Wang and Huanjun Zhang, *Indefinite linear quadratic control
of mean-field backward stochastic differential equation* (`arXiv:2412.20650v1`).

## Main declarations

- `Papers.arxiv_2412_20650.optimalValueFormula` (`\eqref{eq: optimal cost fuctional}`),
- `Papers.arxiv_2412_20650.optimalValueFormula_def`,
- `Papers.arxiv_2412_20650.integral_prod_inner_det_split_right`,
- `Papers.arxiv_2412_20650.integral_prod_inner_det_split_left`,
- `Papers.arxiv_2412_20650.two_mul_quadraticCostOfTriple_eq_duality`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 3.3 (`\label{Th: no-feedback}`, `\eqref{eq: optimal cost fuctional}`,
    `lines 1098–1163`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section OptimalValueDuality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-! ### 1. Explicit Value Function Formula `\eqref{eq: optimal cost fuctional}` -/

/-- Explicit value function formula `\eqref{eq: optimal cost fuctional}` (`lines 1098–1109` of
`main.tex`) expressed in terms of `(Υ, ΥTilde)`, the auxiliary BSDE solution `(η, β)`, and
`NonhomogTerms`. -/
def optimalValueFormula (P : Measure Ω) (T : ℝ≥0) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (η β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (∫ ω, ⟪nh.g ω, 2 • η 0 ω - matVecMul (Υ 0) (nh.g ω - ∫ ω', nh.g ω' ∂P) -
      matVecMul (ΥTilde 0) (∫ ω', nh.g ω' ∂P)⟫_ℝ ∂P +
    ∫ p, (⟪nh.rho1 p.1 p.2,
        -matVecMul ((1 + Υ (p.1 : ℝ) * w.R11 (p.1 : ℝ))⁻¹ * Υ (p.1 : ℝ))
            (nh.rho1 p.1 p.2 - expectedProcess P nh.rho1 p.1) -
          matVecMul ((1 + Υ (p.1 : ℝ) * w.R11Tilde (p.1 : ℝ))⁻¹ * Υ (p.1 : ℝ))
            (expectedProcess P nh.rho1 p.1)⟫_ℝ -
      ⟪nh.rho2 p.1 p.2,
        matVecMul (w.R22 (p.1 : ℝ))⁻¹ (nh.rho2 p.1 p.2 - expectedProcess P nh.rho2 p.1) +
          matVecMul (w.R22Tilde (p.1 : ℝ))⁻¹ (expectedProcess P nh.rho2 p.1)⟫_ℝ +
      ⟪β p.1 p.2,
        matVecMul ((1 + w.R11 (p.1 : ℝ) * Υ (p.1 : ℝ))⁻¹ * w.R11 (p.1 : ℝ))
            (β p.1 p.2 - expectedProcess P β p.1) +
          matVecMul ((1 + w.R11Tilde (p.1 : ℝ) * Υ (p.1 : ℝ))⁻¹ * w.R11Tilde (p.1 : ℝ))
            (expectedProcess P β p.1)⟫_ℝ -
      ⟪η p.1 p.2,
        matVecMul (w.S1 (p.1 : ℝ) * (1 + Υ (p.1 : ℝ) * w.R11 (p.1 : ℝ))⁻¹ * Υ (p.1 : ℝ) *
            (w.S1 (p.1 : ℝ))ᵀ + w.S2 (p.1 : ℝ) * (w.R22 (p.1 : ℝ))⁻¹ * (w.S2 (p.1 : ℝ))ᵀ)
            (η p.1 p.2 - expectedProcess P η p.1) +
          matVecMul (w.S1Tilde (p.1 : ℝ) * (1 + Υ (p.1 : ℝ) * w.R11Tilde (p.1 : ℝ))⁻¹ *
              Υ (p.1 : ℝ) * (w.S1Tilde (p.1 : ℝ))ᵀ + w.S2Tilde (p.1 : ℝ) *
                (w.R22Tilde (p.1 : ℝ))⁻¹ * (w.S2Tilde (p.1 : ℝ))ᵀ)
            (expectedProcess P η p.1)⟫_ℝ +
      2 * ⟪nh.rho1 p.1 p.2,
        matVecMul (1 + Υ (p.1 : ℝ) * w.R11 (p.1 : ℝ))⁻¹ (β p.1 p.2 - expectedProcess P β p.1) +
          matVecMul (1 + Υ (p.1 : ℝ) * w.R11Tilde (p.1 : ℝ))⁻¹
            (expectedProcess P β p.1)⟫_ℝ -
      2 * ⟪η p.1 p.2,
        matVecMul (w.S1 (p.1 : ℝ) * (1 + Υ (p.1 : ℝ) * w.R11 (p.1 : ℝ))⁻¹)
            (matVecMul (Υ (p.1 : ℝ)) (nh.rho1 p.1 p.2 - expectedProcess P nh.rho1 p.1) -
              (β p.1 p.2 - expectedProcess P β p.1)) +
          matVecMul (w.S2 (p.1 : ℝ) * (w.R22 (p.1 : ℝ))⁻¹)
            (nh.rho2 p.1 p.2 - expectedProcess P nh.rho2 p.1)⟫_ℝ -
      2 * ⟪η p.1 p.2,
        matVecMul (w.S1Tilde (p.1 : ℝ) * (1 + Υ (p.1 : ℝ) * w.R11Tilde (p.1 : ℝ))⁻¹)
            (matVecMul (Υ (p.1 : ℝ)) (expectedProcess P nh.rho1 p.1) -
              expectedProcess P β p.1) +
          matVecMul (w.S2Tilde (p.1 : ℝ) * (w.R22Tilde (p.1 : ℝ))⁻¹)
            (expectedProcess P nh.rho2 p.1) - nh.q p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P))

/-- Definitional expansion of `optimalValueFormula`. -/
theorem optimalValueFormula_def (P : Measure Ω) (T : ℝ≥0) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (η β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    optimalValueFormula P T w nh Υ ΥTilde η β =
      (1 / 2 : ℝ) * (∫ ω, ⟪nh.g ω, 2 • η 0 ω - matVecMul (Υ 0) (nh.g ω - ∫ ω', nh.g ω' ∂P) -
          matVecMul (ΥTilde 0) (∫ ω', nh.g ω' ∂P)⟫_ℝ ∂P +
        ∫ p, (⟪nh.rho1 p.1 p.2,
            -matVecMul ((1 + Υ (p.1 : ℝ) * w.R11 (p.1 : ℝ))⁻¹ * Υ (p.1 : ℝ))
                (nh.rho1 p.1 p.2 - expectedProcess P nh.rho1 p.1) -
              matVecMul ((1 + Υ (p.1 : ℝ) * w.R11Tilde (p.1 : ℝ))⁻¹ * Υ (p.1 : ℝ))
                (expectedProcess P nh.rho1 p.1)⟫_ℝ -
          ⟪nh.rho2 p.1 p.2,
            matVecMul (w.R22 (p.1 : ℝ))⁻¹ (nh.rho2 p.1 p.2 - expectedProcess P nh.rho2 p.1) +
              matVecMul (w.R22Tilde (p.1 : ℝ))⁻¹ (expectedProcess P nh.rho2 p.1)⟫_ℝ +
          ⟪β p.1 p.2,
            matVecMul ((1 + w.R11 (p.1 : ℝ) * Υ (p.1 : ℝ))⁻¹ * w.R11 (p.1 : ℝ))
                (β p.1 p.2 - expectedProcess P β p.1) +
              matVecMul ((1 + w.R11Tilde (p.1 : ℝ) * Υ (p.1 : ℝ))⁻¹ * w.R11Tilde (p.1 : ℝ))
                (expectedProcess P β p.1)⟫_ℝ -
          ⟪η p.1 p.2,
            matVecMul (w.S1 (p.1 : ℝ) * (1 + Υ (p.1 : ℝ) * w.R11 (p.1 : ℝ))⁻¹ * Υ (p.1 : ℝ) *
                (w.S1 (p.1 : ℝ))ᵀ + w.S2 (p.1 : ℝ) * (w.R22 (p.1 : ℝ))⁻¹ * (w.S2 (p.1 : ℝ))ᵀ)
                (η p.1 p.2 - expectedProcess P η p.1) +
              matVecMul (w.S1Tilde (p.1 : ℝ) * (1 + Υ (p.1 : ℝ) * w.R11Tilde (p.1 : ℝ))⁻¹ *
                  Υ (p.1 : ℝ) * (w.S1Tilde (p.1 : ℝ))ᵀ + w.S2Tilde (p.1 : ℝ) *
                    (w.R22Tilde (p.1 : ℝ))⁻¹ * (w.S2Tilde (p.1 : ℝ))ᵀ)
                (expectedProcess P η p.1)⟫_ℝ +
          2 * ⟪nh.rho1 p.1 p.2,
            matVecMul (1 + Υ (p.1 : ℝ) * w.R11 (p.1 : ℝ))⁻¹ (β p.1 p.2 - expectedProcess P β p.1) +
              matVecMul (1 + Υ (p.1 : ℝ) * w.R11Tilde (p.1 : ℝ))⁻¹
                (expectedProcess P β p.1)⟫_ℝ -
          2 * ⟪η p.1 p.2,
            matVecMul (w.S1 (p.1 : ℝ) * (1 + Υ (p.1 : ℝ) * w.R11 (p.1 : ℝ))⁻¹)
                (matVecMul (Υ (p.1 : ℝ)) (nh.rho1 p.1 p.2 - expectedProcess P nh.rho1 p.1) -
                  (β p.1 p.2 - expectedProcess P β p.1)) +
              matVecMul (w.S2 (p.1 : ℝ) * (w.R22 (p.1 : ℝ))⁻¹)
                (nh.rho2 p.1 p.2 - expectedProcess P nh.rho2 p.1)⟫_ℝ -
          2 * ⟪η p.1 p.2,
            matVecMul (w.S1Tilde (p.1 : ℝ) * (1 + Υ (p.1 : ℝ) * w.R11Tilde (p.1 : ℝ))⁻¹)
                (matVecMul (Υ (p.1 : ℝ)) (expectedProcess P nh.rho1 p.1) -
                  expectedProcess P β p.1) +
              matVecMul (w.S2Tilde (p.1 : ℝ) * (w.R22Tilde (p.1 : ℝ))⁻¹)
                (expectedProcess P nh.rho2 p.1) - nh.q p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P)) := by
  rfl

/-! ### 2. Inner-Product Expectation & Resolvent Helpers -/

private lemma integrable_add' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma integrable_sub' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x - g x) μ := hf.sub hg

private lemma integrable_inner_prod' {T : ℝ≥0} {k : ℕ}
    {U V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)} (hU : MemProgressiveL2 ℱ P T U)
    (hV : MemProgressiveL2 ℱ P T V) :
    Integrable (fun p : ℝ≥0 × Ω ↦ ⟪U p.1 p.2, V p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) := by
  simpa only [Function.uncurry] using hU.2.integrable_inner (𝕜 := ℝ) hV.2

private lemma integral_timeMeasure_eq_prod [IsProbabilityMeasure P] {T : ℝ≥0} {φ : ℝ≥0 → ℝ}
    (hφ : Integrable (fun p : ℝ≥0 × Ω ↦ φ p.1) ((timeMeasure T).prod P)) :
    ∫ t, φ t ∂(timeMeasure T) = ∫ p, φ p.1 ∂((timeMeasure T).prod P) := by
  rw [integral_prod _ hφ]; simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma integral_prod_inner_expected_left [IsProbabilityMeasure P] {k : ℕ} {T : ℝ≥0}
    {U V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)} (hU : MemProgressiveL2 ℱ P T U)
    (hV : MemProgressiveL2 ℱ P T V) :
    ∫ p, ⟪expectedProcess P U p.1, V p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) =
      ∫ p, ⟪expectedProcess P U p.1, expectedProcess P V p.1⟫_ℝ ∂((timeMeasure T).prod P) := by
  have hi : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪expectedProcess P U p.1, V p.1 p.2⟫_ℝ)
      ((timeMeasure T).prod P) := integrable_inner_prod' hU.expectedProcess hV
  have hm : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪expectedProcess P U p.1, expectedProcess P V p.1⟫_ℝ)
      ((timeMeasure T).prod P) := integrable_inner_prod' hU.expectedProcess hV.expectedProcess
  rw [integral_prod _ hi, integral_prod _ hm]
  refine integral_congr_ae ((ae_memLp_two_of_memProgressiveL2 hV).mono fun t hVt ↦ ?_)
  dsimp only
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  let cl : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := innerSL ℝ (expectedProcess P U t)
  change ∫ ω, cl (V t ω) ∂P = cl (expectedProcess P V t)
  rw [expectedProcess_apply]
  exact cl.integral_comp_comm (hVt.integrable one_le_two)

private lemma integral_prod_inner_expected_right [IsProbabilityMeasure P] {k : ℕ} {T : ℝ≥0}
    {U V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)} (hU : MemProgressiveL2 ℱ P T U)
    (hV : MemProgressiveL2 ℱ P T V) :
    ∫ p, ⟪U p.1 p.2, expectedProcess P V p.1⟫_ℝ ∂((timeMeasure T).prod P) =
      ∫ p, ⟪expectedProcess P U p.1, expectedProcess P V p.1⟫_ℝ ∂((timeMeasure T).prod P) := by
  have h := integral_prod_inner_expected_left hV hU
  conv_lhs => arg 2; ext p; rw [real_inner_comm]
  conv_rhs => arg 2; ext p; rw [real_inner_comm]
  exact h

private lemma integral_prod_inner_matVecMul_expected_left [IsProbabilityMeasure P] {k l : ℕ}
    {T : ℝ≥0} {M : ℝ → Matrix (Fin k) (Fin l) ℝ} (hM : MemDetLinfty T M)
    {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin l)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)}
    (hU : MemProgressiveL2 ℱ P T U) (hV : MemProgressiveL2 ℱ P T V) :
    ∫ p, ⟪matVecMul (M (p.1 : ℝ)) (expectedProcess P U p.1), V p.1 p.2⟫_ℝ
        ∂((timeMeasure T).prod P) =
      ∫ p, ⟪matVecMul (M (p.1 : ℝ)) (expectedProcess P U p.1),
        expectedProcess P V p.1⟫_ℝ ∂((timeMeasure T).prod P) := by
  have hm := hU.expectedProcess.matVecMul hM
  have heq : expectedProcess P (fun (t : ℝ≥0) (_ : Ω) ↦
      matVecMul (M (t : ℝ)) (expectedProcess P U t)) =
      fun (t : ℝ≥0) ↦ matVecMul (M (t : ℝ)) (expectedProcess P U t) := by
    funext t; rw [expectedProcess_apply, integral_const, probReal_univ, one_smul]
  have h1 := integral_prod_inner_expected_left hm hV
  simpa only [heq] using h1

private lemma integral_prod_inner_matVecMul_expected_right [IsProbabilityMeasure P] {k l : ℕ}
    {T : ℝ≥0} {M : ℝ → Matrix (Fin k) (Fin l) ℝ} (hM : MemDetLinfty T M)
    {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin l)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)}
    (hU : MemProgressiveL2 ℱ P T U) (hV : MemProgressiveL2 ℱ P T V) :
    ∫ p, ⟪matVecMul (M (p.1 : ℝ)) (U p.1 p.2), expectedProcess P V p.1⟫_ℝ
        ∂((timeMeasure T).prod P) =
      ∫ p, ⟪matVecMul (M (p.1 : ℝ)) (expectedProcess P U p.1),
        expectedProcess P V p.1⟫_ℝ ∂((timeMeasure T).prod P) := by
  simp_rw [inner_matVecMul_left]
  have heq : expectedProcess P (fun (t : ℝ≥0) (_ : Ω) ↦
      matVecMul (M (t : ℝ))ᵀ (expectedProcess P V t)) =
      fun (t : ℝ≥0) ↦ matVecMul (M (t : ℝ))ᵀ (expectedProcess P V t) := by
    funext t; rw [expectedProcess_apply, integral_const, probReal_univ, one_smul]
  have h1 := integral_prod_inner_expected_right hU (hV.expectedProcess.matVecMul hM.transpose)
  simpa only [heq] using h1

/-- Transpose symmetry identity `((1 + Υ * R)⁻¹)ᵀ = (1 + R * Υ)⁻¹` for symmetric matrices. -/
theorem inv_one_add_mul_transpose {k : ℕ} {Υ R : Matrix (Fin k) (Fin k) ℝ}
    (hΥ : Υ.IsSymm) (hR : R.IsSymm) : ((1 + Υ * R)⁻¹)ᵀ = (1 + R * Υ)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_mul, hΥ.eq, hR.eq]

/-- Adjoint splitting of `⟪U, M₁(V - E[V]) + M₂ E[V]⟫` under the product measure. -/
theorem integral_prod_inner_det_split_right [IsProbabilityMeasure P] {k l : ℕ} {T : ℝ≥0}
    {M₁ M₂ : ℝ → Matrix (Fin k) (Fin l) ℝ} (hM₁ : MemDetLinfty T M₁) (hM₂ : MemDetLinfty T M₂)
    {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin l)}
    (hU : MemProgressiveL2 ℱ P T U) (hV : MemProgressiveL2 ℱ P T V) :
    ∫ p, ⟪U p.1 p.2, matVecMul (M₁ (p.1 : ℝ)) (V p.1 p.2 - expectedProcess P V p.1) +
        matVecMul (M₂ (p.1 : ℝ)) (expectedProcess P V p.1)⟫_ℝ ∂((timeMeasure T).prod P) =
      ∫ p, ⟪matVecMul (M₁ (p.1 : ℝ))ᵀ (U p.1 p.2 - expectedProcess P U p.1) +
        matVecMul (M₂ (p.1 : ℝ))ᵀ (expectedProcess P U p.1), V p.1 p.2⟫_ℝ
        ∂((timeMeasure T).prod P) := by
  have h := integral_prod_inner_det_shift hM₁.transpose hM₂.transpose hU hV
  simp only [Matrix.transpose_transpose] at h
  rw [h]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only; simp only [sub_matVecMul, matVecMul_sub]; congr 1; abel

/-- Symmetric adjoint splitting of `⟪M₁(V - E[V]) + M₂ E[V], U⟫` under the product measure. -/
theorem integral_prod_inner_det_split_left [IsProbabilityMeasure P] {k l : ℕ} {T : ℝ≥0}
    {M₁ M₂ : ℝ → Matrix (Fin k) (Fin l) ℝ} (hM₁ : MemDetLinfty T M₁) (hM₂ : MemDetLinfty T M₂)
    {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin l)}
    (hU : MemProgressiveL2 ℱ P T U) (hV : MemProgressiveL2 ℱ P T V) :
    ∫ p, ⟪matVecMul (M₁ (p.1 : ℝ)) (V p.1 p.2 - expectedProcess P V p.1) +
        matVecMul (M₂ (p.1 : ℝ)) (expectedProcess P V p.1), U p.1 p.2⟫_ℝ
        ∂((timeMeasure T).prod P) =
      ∫ p, ⟪V p.1 p.2, matVecMul (M₁ (p.1 : ℝ))ᵀ (U p.1 p.2 - expectedProcess P U p.1) +
        matVecMul (M₂ (p.1 : ℝ))ᵀ (expectedProcess P U p.1)⟫_ℝ ∂((timeMeasure T).prod P) := by
  have h := integral_prod_inner_det_split_right hM₁ hM₂ hU hV
  conv_lhs => arg 2; ext p; rw [real_inner_comm]
  conv_rhs => arg 2; ext p; rw [real_inner_comm]
  exact h

private lemma integral_prod_inner_hat_swap [IsProbabilityMeasure P] {k l : ℕ} {T : ℝ≥0}
    {M : ℝ → Matrix (Fin k) (Fin l) ℝ} (hM : MemDetLinfty T M)
    {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin l)}
    (hU : MemProgressiveL2 ℱ P T U) (hV : MemProgressiveL2 ℱ P T V) :
    ∫ p, ⟪U p.1 p.2, matVecMul (M (p.1 : ℝ)) (expectedProcess P V p.1)⟫_ℝ
        ∂((timeMeasure T).prod P) =
      ∫ p, ⟪matVecMul (M (p.1 : ℝ))ᵀ (expectedProcess P U p.1), V p.1 p.2⟫_ℝ
        ∂((timeMeasure T).prod P) := by
  have h := integral_prod_inner_det_split_right (memDetLinfty_zero T) hM hU hV
  simpa only [Pi.zero_apply, zero_matVecMul, zero_add, Matrix.transpose_zero] using h

/-! ### 3. Cost–Hamiltonian Duality Identity (`lines 1159–1163`) -/

/-- Duality identity expressing `2 * quadraticCostOfTriple` in terms of `⟨g, Y(0)⟩`, `⟨X(T), Y(T)⟩`,
and the linear source pairings along any optimal Hamiltonian FBSDE triple `(X, Y, Z, u*)`. -/
theorem two_mul_quadraticCostOfTriple_eq_duality (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {X Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hc : IsAssumptionA1 ℱ P T c f)
    (hnh : IsAssumptionA2 ℱ P T w nh)
    (hState : IsStateBSDESol hSW.isFilteredPreBrownian T c f ζ uStar Y Z)
    (hAdj : IsAdjointSDESol hSW.isFilteredPreBrownian T c w nh Y Z uStar X)
    (hStat : IsStationaryCondition P T c w nh X Y Z uStar) (huStar : MemProgressiveL2 ℱ P T uStar) :
    2 * quadraticCostOfTriple P T w nh Y Z uStar =
      ∫ ω, ⟪nh.g ω, Y 0 ω⟫_ℝ ∂P - ∫ ω, ⟪X T ω, Y T ω⟫_ℝ ∂P +
        ∫ p, (⟪f p.1 p.2, X p.1 p.2⟫_ℝ + ⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ +
          ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ + ⟪nh.rho2 p.1 p.2, uStar p.1 p.2⟫_ℝ)
          ∂((timeMeasure T).prod P) := by
  have := hSW.isProbabilityMeasure
  have hw := hnh.1
  have hX := hAdj.1.memProgressiveL2; have hY := hState.1.memProgressiveL2; have hZ := hState.2.1
  have hY0 := hState.1.memAtTimeL2 zero_le
  obtain ⟨Y₀, hY_ito⟩ := hState.2.2.2
  have hIto := hAdj.2.integral_inner_eq hSW.ae_continuous hY_ito le_rfl
  have h0_eq : ∫ ω, ⟪adjointInit P w nh Y ω, Y₀ ω⟫_ℝ ∂P =
      -(∫ ω, ⟪matVecMul w.G (Y 0 ω), Y 0 ω⟫_ℝ ∂P +
        ⟪matVecMul w.GHat (expectedProcess P Y 0), expectedProcess P Y 0⟫_ℝ +
        ∫ ω, ⟪nh.g ω, Y 0 ω⟫_ℝ ∂P) := by
    have hY0_ae := (hY_ito.zero_ae_eq hSW.ae_continuous).symm
    have iG : Integrable (fun ω ↦ ⟪matVecMul w.G (Y 0 ω), Y 0 ω⟫_ℝ) P :=
      (hY0.matVecMul w.G).2.integrable_inner (𝕜 := ℝ) hY0.2
    have iGH : Integrable (fun ω ↦ ⟪matVecMul w.GHat (expectedProcess P Y 0), Y 0 ω⟫_ℝ) P :=
      (memLp_const _).integrable_inner (𝕜 := ℝ) hY0.2
    have ig : Integrable (fun ω ↦ ⟪nh.g ω, Y 0 ω⟫_ℝ) P :=
      hnh.2.1.2.integrable_inner (𝕜 := ℝ) hY0.2
    have hae : (fun ω ↦ ⟪adjointInit P w nh Y ω, Y₀ ω⟫_ℝ) =ᵐ[P] fun ω ↦
        -(⟪matVecMul w.G (Y 0 ω), Y 0 ω⟫_ℝ +
          ⟪matVecMul w.GHat (expectedProcess P Y 0), Y 0 ω⟫_ℝ + ⟪nh.g ω, Y 0 ω⟫_ℝ) :=
      hY0_ae.mono fun ω hω ↦ by
        dsimp only; rw [hω, adjointInit_apply, inner_neg_left, inner_add_left, inner_add_left]
    have heGH : ∫ ω, ⟪matVecMul w.GHat (expectedProcess P Y 0), Y 0 ω⟫_ℝ ∂P =
        ⟪matVecMul w.GHat (expectedProcess P Y 0), expectedProcess P Y 0⟫_ℝ := by
      let cl : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
        innerSL ℝ (matVecMul w.GHat (expectedProcess P Y 0))
      change ∫ ω, cl (Y 0 ω) ∂P = cl (expectedProcess P Y 0)
      rw [expectedProcess_apply]
      exact cl.integral_comp_comm (hY0.2.integrable one_le_two)
    rw [integral_congr_ae hae, integral_neg, integral_add (integrable_add' iG iGH) ig,
      integral_add iG iGH, heGH]
  have hStat_int : ∫ p, ⟪stationarityExpr P c w nh X Y Z uStar p.1 p.2, uStar p.1 p.2⟫_ℝ
      ∂((timeMeasure T).prod P) = 0 := by
    refine integral_eq_zero_of_ae (hStat.mono fun p hp ↦ ?_)
    dsimp only [Function.uncurry] at hp
    change ⟪stationarityExpr P c w nh X Y Z uStar p.1 p.2, uStar p.1 p.2⟫_ℝ = 0
    rw [hp, Pi.zero_apply, inner_zero_left]
  let E_lin : ℝ := ∫ p, (⟪f p.1 p.2, X p.1 p.2⟫_ℝ + ⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ +
    ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ + ⟪nh.rho2 p.1 p.2, uStar p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P)
  have i_bY := integrable_inner_prod' hX hY_ito.memProgressiveL2_drift
  have i_bX := integrable_inner_prod' hAdj.2.memProgressiveL2_drift hY
  have i_sX := integrable_inner_prod' hAdj.2.memProgressiveL2_diffusion hZ
  have i_stat := integrable_inner_prod' (memProgressiveL2_stationarityExpr hc.1 hnh hX hY hZ huStar)
    huStar
  have i_lin : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪f p.1 p.2, X p.1 p.2⟫_ℝ +
      ⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ +
      ⟪nh.rho2 p.1 p.2, uStar p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
    (((hc.2.2.integrable_inner (𝕜 := ℝ) hX.2).add
      (hnh.2.2.1.2.integrable_inner (𝕜 := ℝ) hY.2)).add
      (hnh.2.2.2.1.2.integrable_inner (𝕜 := ℝ) hZ.2)).add
      (hnh.2.2.2.2.2.integrable_inner (𝕜 := ℝ) huStar.2)
  have i_rQ_prod : Integrable (fun p : ℝ≥0 × Ω ↦ runningQuadForm (w.Q (p.1 : ℝ))
      (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
      (Y p.1 p.2) (Z p.1 p.2) (uStar p.1 p.2)) ((timeMeasure T).prod P) := by
    have iq := (hY.matVecMul hw.memDetLinfty_Q).2.integrable_inner (𝕜 := ℝ) hY.2
    have is1 := ((hZ.matVecMul hw.memDetLinfty_S1).2.integrable_inner (𝕜 := ℝ) hY.2).const_mul 2
    have is2 := ((huStar.matVecMul hw.memDetLinfty_S2).2.integrable_inner (𝕜 := ℝ) hY.2).const_mul 2
    have ir11 := (hZ.matVecMul hw.memDetLinfty_R11).2.integrable_inner (𝕜 := ℝ) hZ.2
    have ir12 :=
      ((huStar.matVecMul hw.memDetLinfty_R12).2.integrable_inner (𝕜 := ℝ) hZ.2).const_mul 2
    have ir22 := (huStar.matVecMul hw.memDetLinfty_R22).2.integrable_inner (𝕜 := ℝ) huStar.2
    exact ((((iq.add is1).add is2).add ir11).add ir12).add ir22 |>.congr
      (.of_forall fun p ↦ (runningQuadForm_def _ _ _ _ _ _ _ _ _).symm)
  have i_rQ_hat_prod : Integrable (fun p : ℝ≥0 × Ω ↦ runningQuadForm (w.QHat (p.1 : ℝ))
      (w.S1Hat (p.1 : ℝ)) (w.S2Hat (p.1 : ℝ)) (w.R11Hat (p.1 : ℝ)) (w.R12Hat (p.1 : ℝ))
      (w.R22Hat (p.1 : ℝ)) (expectedProcess P Y p.1) (expectedProcess P Z p.1)
      (expectedProcess P uStar p.1)) ((timeMeasure T).prod P) := by
    have iq := (hY.expectedProcess.matVecMul hw.memDetLinfty_QHat).2.integrable_inner
      (𝕜 := ℝ) hY.expectedProcess.2
    have is1 := ((hZ.expectedProcess.matVecMul hw.memDetLinfty_S1Hat).2.integrable_inner
      (𝕜 := ℝ) hY.expectedProcess.2).const_mul 2
    have is2 := ((huStar.expectedProcess.matVecMul hw.memDetLinfty_S2Hat).2.integrable_inner
      (𝕜 := ℝ) hY.expectedProcess.2).const_mul 2
    have ir11 := (hZ.expectedProcess.matVecMul hw.memDetLinfty_R11Hat).2.integrable_inner
      (𝕜 := ℝ) hZ.expectedProcess.2
    have ir12 := ((huStar.expectedProcess.matVecMul hw.memDetLinfty_R12Hat).2.integrable_inner
      (𝕜 := ℝ) hZ.expectedProcess.2).const_mul 2
    have ir22 := (huStar.expectedProcess.matVecMul hw.memDetLinfty_R22Hat).2.integrable_inner
      (𝕜 := ℝ) huStar.expectedProcess.2
    exact ((((iq.add is1).add is2).add ir11).add ir12).add ir22 |>.congr
      (.of_forall fun p ↦ (runningQuadForm_def _ _ _ _ _ _ _ _ _).symm)
  have h_prod_id :
      ∫ p, (⟪X p.1 p.2, meanFieldBSDEDrift P c.A c.AHat c.C c.CHat
          (stateBSDEInhomog P c f uStar) Y Z p.1 p.2⟫_ℝ +
        ⟪meanFieldSDEDrift P (fun t ↦ -(c.A t)ᵀ) (fun t ↦ -(c.AHat t)ᵀ)
          (adjointInhomogDrift P w nh Y Z uStar) X p.1 p.2, Y p.1 p.2⟫_ℝ +
        ⟪meanFieldSDEDiff P (fun t ↦ -(c.C t)ᵀ) (fun t ↦ -(c.CHat t)ᵀ)
          (adjointInhomogDiff P w nh Y Z uStar) X p.1 p.2, Z p.1 p.2⟫_ℝ)
        ∂((timeMeasure T).prod P) -
      ∫ p, ⟪stationarityExpr P c w nh X Y Z uStar p.1 p.2, uStar p.1 p.2⟫_ℝ
        ∂((timeMeasure T).prod P) =
      E_lin -
        ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
          (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (Y p.1 p.2) (Z p.1 p.2)
          (uStar p.1 p.2) ∂((timeMeasure T).prod P) -
        ∫ t, runningQuadForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
          (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P Y t)
          (expectedProcess P Z t) (expectedProcess P uStar t) ∂(timeMeasure T) -
        2 * ∫ p, (⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ +
          ⟪nh.rho2 p.1 p.2, uStar p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) := by
    have hhat_int : ∫ p, (⟪matVecMul (w.QHat (p.1 : ℝ)) (expectedProcess P Y p.1), Y p.1 p.2⟫_ℝ +
          2 * ⟪matVecMul (w.S1Hat (p.1 : ℝ)) (expectedProcess P Z p.1), Y p.1 p.2⟫_ℝ +
          2 * ⟪matVecMul (w.S2Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), Y p.1 p.2⟫_ℝ +
          ⟪matVecMul (w.R11Hat (p.1 : ℝ)) (expectedProcess P Z p.1), Z p.1 p.2⟫_ℝ +
          2 * ⟪matVecMul (w.R12Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), Z p.1 p.2⟫_ℝ +
          ⟪matVecMul (w.R22Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), uStar p.1 p.2⟫_ℝ)
          ∂((timeMeasure T).prod P) =
        ∫ t, runningQuadForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
          (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P Y t)
          (expectedProcess P Z t) (expectedProcess P uStar t) ∂(timeMeasure T) := by
      rw [integral_timeMeasure_eq_prod i_rQ_hat_prod]
      have iq : Integrable (fun p : ℝ≥0 × Ω ↦
          ⟪matVecMul (w.QHat (p.1 : ℝ)) (expectedProcess P Y p.1), Y p.1 p.2⟫_ℝ)
          ((timeMeasure T).prod P) :=
        (hY.expectedProcess.matVecMul hw.memDetLinfty_QHat).2.integrable_inner (𝕜 := ℝ) hY.2
      have is1 : Integrable (fun p : ℝ≥0 × Ω ↦
          2 * ⟪matVecMul (w.S1Hat (p.1 : ℝ)) (expectedProcess P Z p.1), Y p.1 p.2⟫_ℝ)
          ((timeMeasure T).prod P) :=
        ((hZ.expectedProcess.matVecMul hw.memDetLinfty_S1Hat).2.integrable_inner
          (𝕜 := ℝ) hY.2).const_mul 2
      have is2 : Integrable (fun p : ℝ≥0 × Ω ↦
          2 * ⟪matVecMul (w.S2Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), Y p.1 p.2⟫_ℝ)
          ((timeMeasure T).prod P) :=
        ((huStar.expectedProcess.matVecMul hw.memDetLinfty_S2Hat).2.integrable_inner
          (𝕜 := ℝ) hY.2).const_mul 2
      have ir11 : Integrable (fun p : ℝ≥0 × Ω ↦
          ⟪matVecMul (w.R11Hat (p.1 : ℝ)) (expectedProcess P Z p.1), Z p.1 p.2⟫_ℝ)
          ((timeMeasure T).prod P) :=
        (hZ.expectedProcess.matVecMul hw.memDetLinfty_R11Hat).2.integrable_inner (𝕜 := ℝ) hZ.2
      have ir12 : Integrable (fun p : ℝ≥0 × Ω ↦
          2 * ⟪matVecMul (w.R12Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), Z p.1 p.2⟫_ℝ)
          ((timeMeasure T).prod P) :=
        ((huStar.expectedProcess.matVecMul hw.memDetLinfty_R12Hat).2.integrable_inner
          (𝕜 := ℝ) hZ.2).const_mul 2
      have ir22 : Integrable (fun p : ℝ≥0 × Ω ↦
          ⟪matVecMul (w.R22Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), uStar p.1 p.2⟫_ℝ)
          ((timeMeasure T).prod P) :=
        (huStar.expectedProcess.matVecMul hw.memDetLinfty_R22Hat).2.integrable_inner
          (𝕜 := ℝ) huStar.2
      have mq : Integrable (fun p : ℝ≥0 × Ω ↦
          ⟪matVecMul (w.QHat (p.1 : ℝ)) (expectedProcess P Y p.1),
            expectedProcess P Y p.1⟫_ℝ) ((timeMeasure T).prod P) :=
        (hY.expectedProcess.matVecMul hw.memDetLinfty_QHat).2.integrable_inner
          (𝕜 := ℝ) hY.expectedProcess.2
      have ms1 : Integrable (fun p : ℝ≥0 × Ω ↦
          2 * ⟪matVecMul (w.S1Hat (p.1 : ℝ)) (expectedProcess P Z p.1),
            expectedProcess P Y p.1⟫_ℝ) ((timeMeasure T).prod P) :=
        ((hZ.expectedProcess.matVecMul hw.memDetLinfty_S1Hat).2.integrable_inner
          (𝕜 := ℝ) hY.expectedProcess.2).const_mul 2
      have ms2 : Integrable (fun p : ℝ≥0 × Ω ↦
          2 * ⟪matVecMul (w.S2Hat (p.1 : ℝ)) (expectedProcess P uStar p.1),
            expectedProcess P Y p.1⟫_ℝ) ((timeMeasure T).prod P) :=
        ((huStar.expectedProcess.matVecMul hw.memDetLinfty_S2Hat).2.integrable_inner
          (𝕜 := ℝ) hY.expectedProcess.2).const_mul 2
      have mr11 : Integrable (fun p : ℝ≥0 × Ω ↦
          ⟪matVecMul (w.R11Hat (p.1 : ℝ)) (expectedProcess P Z p.1),
            expectedProcess P Z p.1⟫_ℝ) ((timeMeasure T).prod P) :=
        (hZ.expectedProcess.matVecMul hw.memDetLinfty_R11Hat).2.integrable_inner
          (𝕜 := ℝ) hZ.expectedProcess.2
      have mr12 : Integrable (fun p : ℝ≥0 × Ω ↦
          2 * ⟪matVecMul (w.R12Hat (p.1 : ℝ)) (expectedProcess P uStar p.1),
            expectedProcess P Z p.1⟫_ℝ) ((timeMeasure T).prod P) :=
        ((huStar.expectedProcess.matVecMul hw.memDetLinfty_R12Hat).2.integrable_inner
          (𝕜 := ℝ) hZ.expectedProcess.2).const_mul 2
      have mr22 : Integrable (fun p : ℝ≥0 × Ω ↦
          ⟪matVecMul (w.R22Hat (p.1 : ℝ)) (expectedProcess P uStar p.1),
            expectedProcess P uStar p.1⟫_ℝ) ((timeMeasure T).prod P) :=
        (huStar.expectedProcess.matVecMul hw.memDetLinfty_R22Hat).2.integrable_inner
          (𝕜 := ℝ) huStar.expectedProcess.2
      have i12 := integrable_add' iq is1
      have i13 := integrable_add' i12 is2
      have i14 := integrable_add' i13 ir11
      have i15 := integrable_add' i14 ir12
      have m12 := integrable_add' mq ms1
      have m13 := integrable_add' m12 ms2
      have m14 := integrable_add' m13 mr11
      have m15 := integrable_add' m14 mr12
      rw [integral_add i15 ir22, integral_add i14 ir12, integral_add i13 ir11,
        integral_add i12 is2, integral_add iq is1, integral_const_mul, integral_const_mul,
        integral_const_mul]
      rw [integral_prod_inner_matVecMul_expected_left hw.memDetLinfty_QHat hY hY,
        integral_prod_inner_matVecMul_expected_left hw.memDetLinfty_S1Hat hZ hY,
        integral_prod_inner_matVecMul_expected_left hw.memDetLinfty_S2Hat huStar hY,
        integral_prod_inner_matVecMul_expected_left hw.memDetLinfty_R11Hat hZ hZ,
        integral_prod_inner_matVecMul_expected_left hw.memDetLinfty_R12Hat huStar hZ,
        integral_prod_inner_matVecMul_expected_left hw.memDetLinfty_R22Hat huStar huStar]
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add mq ms1, ← integral_add m12 ms2, ← integral_add m13 mr11,
        ← integral_add m14 mr12, ← integral_add m15 mr22]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only; simp only [runningQuadForm_def]
    have h_ah : ∫ p, ⟪X p.1 p.2, matVecMul (c.AHat (p.1 : ℝ)) (expectedProcess P Y p.1)⟫_ℝ
          ∂((timeMeasure T).prod P) =
        ∫ p, ⟪matVecMul (c.AHat (p.1 : ℝ))ᵀ (expectedProcess P X p.1), Y p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod P) :=
      integral_prod_inner_hat_swap hc.1.2.1 hX hY
    have h_bh : ∫ p, ⟪X p.1 p.2, matVecMul (c.BHat (p.1 : ℝ)) (expectedProcess P uStar p.1)⟫_ℝ
          ∂((timeMeasure T).prod P) =
        ∫ p, ⟪matVecMul (c.BHat (p.1 : ℝ))ᵀ (expectedProcess P X p.1), uStar p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod P) :=
      integral_prod_inner_hat_swap hc.1.2.2.2.1 hX huStar
    have h_ch : ∫ p, ⟪X p.1 p.2, matVecMul (c.CHat (p.1 : ℝ)) (expectedProcess P Z p.1)⟫_ℝ
          ∂((timeMeasure T).prod P) =
        ∫ p, ⟪matVecMul (c.CHat (p.1 : ℝ))ᵀ (expectedProcess P X p.1), Z p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod P) :=
      integral_prod_inner_hat_swap hc.1.2.2.2.2.2 hX hZ
    have h_s1h : ∫ p, ⟪matVecMul (w.S1Hat (p.1 : ℝ))ᵀ (expectedProcess P Y p.1), Z p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod P) =
        ∫ p, ⟪matVecMul (w.S1Hat (p.1 : ℝ)) (expectedProcess P Z p.1), Y p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod P) := by
      rw [integral_prod_inner_matVecMul_expected_left hw.memDetLinfty_S1Hat.transpose hY hZ,
        integral_prod_inner_matVecMul_expected_left hw.memDetLinfty_S1Hat hZ hY]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only; rw [inner_matVecMul_left, Matrix.transpose_transpose, real_inner_comm]
    have h_s2h : ∫ p, ⟪matVecMul (w.S2Hat (p.1 : ℝ))ᵀ (expectedProcess P Y p.1), uStar p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod P) =
        ∫ p, ⟪matVecMul (w.S2Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), Y p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod P) := by
      rw [integral_prod_inner_matVecMul_expected_left hw.memDetLinfty_S2Hat.transpose hY huStar,
        integral_prod_inner_matVecMul_expected_left hw.memDetLinfty_S2Hat huStar hY]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only; rw [inner_matVecMul_left, Matrix.transpose_transpose, real_inner_comm]
    have h_r12h : ∫ p, ⟪matVecMul (w.R12Hat (p.1 : ℝ))ᵀ (expectedProcess P Z p.1), uStar p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod P) =
        ∫ p, ⟪matVecMul (w.R12Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), Z p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod P) := by
      rw [integral_prod_inner_matVecMul_expected_left hw.memDetLinfty_R12Hat.transpose hZ huStar,
        integral_prod_inner_matVecMul_expected_left hw.memDetLinfty_R12Hat huStar hZ]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only; rw [inner_matVecMul_left, Matrix.transpose_transpose, real_inner_comm]
    have h_c_lhs :
        ∫ p, (⟪X p.1 p.2, matVecMul (c.AHat (p.1 : ℝ)) (expectedProcess P Y p.1)⟫_ℝ +
          ⟪X p.1 p.2, matVecMul (c.CHat (p.1 : ℝ)) (expectedProcess P Z p.1)⟫_ℝ +
          ⟪X p.1 p.2, matVecMul (c.BHat (p.1 : ℝ)) (expectedProcess P uStar p.1)⟫_ℝ)
          ∂((timeMeasure T).prod P) =
        ∫ p, (⟪matVecMul (c.AHat (p.1 : ℝ))ᵀ (expectedProcess P X p.1), Y p.1 p.2⟫_ℝ +
          ⟪matVecMul (c.CHat (p.1 : ℝ))ᵀ (expectedProcess P X p.1), Z p.1 p.2⟫_ℝ +
          ⟪matVecMul (c.BHat (p.1 : ℝ))ᵀ (expectedProcess P X p.1), uStar p.1 p.2⟫_ℝ)
          ∂((timeMeasure T).prod P) := by
      have ia := integrable_inner_prod' hX (hY.expectedProcess.matVecMul hc.1.2.1)
      have ic := integrable_inner_prod' hX (hZ.expectedProcess.matVecMul hc.1.2.2.2.2.2)
      have ib := integrable_inner_prod' hX (huStar.expectedProcess.matVecMul hc.1.2.2.2.1)
      have ia' := integrable_inner_prod' (hX.expectedProcess.matVecMul hc.1.2.1.transpose) hY
      have ic' :=
        integrable_inner_prod' (hX.expectedProcess.matVecMul hc.1.2.2.2.2.2.transpose) hZ
      have ib' :=
        integrable_inner_prod' (hX.expectedProcess.matVecMul hc.1.2.2.2.1.transpose) huStar
      rw [integral_add (integrable_add' ia ic) ib, integral_add ia ic, h_ah, h_ch, h_bh,
        ← integral_add ia' ic', ← integral_add (integrable_add' ia' ic') ib']
    have h_w_lhs :
        ∫ p, (⟪matVecMul (w.S1Hat (p.1 : ℝ))ᵀ (expectedProcess P Y p.1), Z p.1 p.2⟫_ℝ +
          ⟪matVecMul (w.S2Hat (p.1 : ℝ))ᵀ (expectedProcess P Y p.1), uStar p.1 p.2⟫_ℝ +
          ⟪matVecMul (w.R12Hat (p.1 : ℝ))ᵀ (expectedProcess P Z p.1), uStar p.1 p.2⟫_ℝ)
          ∂((timeMeasure T).prod P) =
        ∫ p, (⟪matVecMul (w.S1Hat (p.1 : ℝ)) (expectedProcess P Z p.1), Y p.1 p.2⟫_ℝ +
          ⟪matVecMul (w.S2Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), Y p.1 p.2⟫_ℝ +
          ⟪matVecMul (w.R12Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), Z p.1 p.2⟫_ℝ)
          ∂((timeMeasure T).prod P) := by
      have i1 := integrable_inner_prod'
        (hY.expectedProcess.matVecMul hw.memDetLinfty_S1Hat.transpose) hZ
      have i2 := integrable_inner_prod'
        (hY.expectedProcess.matVecMul hw.memDetLinfty_S2Hat.transpose) huStar
      have i3 := integrable_inner_prod'
        (hZ.expectedProcess.matVecMul hw.memDetLinfty_R12Hat.transpose) huStar
      have j1 := integrable_inner_prod' (hZ.expectedProcess.matVecMul hw.memDetLinfty_S1Hat) hY
      have j2 := integrable_inner_prod' (huStar.expectedProcess.matVecMul hw.memDetLinfty_S2Hat) hY
      have j3 := integrable_inner_prod' (huStar.expectedProcess.matVecMul hw.memDetLinfty_R12Hat) hZ
      rw [integral_add (integrable_add' i1 i2) i3, integral_add i1 i2, h_s1h, h_s2h, h_r12h,
        ← integral_add j1 j2, ← integral_add (integrable_add' j1 j2) j3]
    have i_hat_rhs : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪matVecMul (w.QHat (p.1 : ℝ)) (expectedProcess P Y p.1), Y p.1 p.2⟫_ℝ +
        2 * ⟪matVecMul (w.S1Hat (p.1 : ℝ)) (expectedProcess P Z p.1), Y p.1 p.2⟫_ℝ +
        2 * ⟪matVecMul (w.S2Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), Y p.1 p.2⟫_ℝ +
        ⟪matVecMul (w.R11Hat (p.1 : ℝ)) (expectedProcess P Z p.1), Z p.1 p.2⟫_ℝ +
        2 * ⟪matVecMul (w.R12Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), Z p.1 p.2⟫_ℝ +
        ⟪matVecMul (w.R22Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), uStar p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) := by
      have iq := (hY.expectedProcess.matVecMul hw.memDetLinfty_QHat).2.integrable_inner
        (𝕜 := ℝ) hY.2
      have is1 := ((hZ.expectedProcess.matVecMul hw.memDetLinfty_S1Hat).2.integrable_inner
        (𝕜 := ℝ) hY.2).const_mul 2
      have is2 := ((huStar.expectedProcess.matVecMul hw.memDetLinfty_S2Hat).2.integrable_inner
        (𝕜 := ℝ) hY.2).const_mul 2
      have ir11 :=
        (hZ.expectedProcess.matVecMul hw.memDetLinfty_R11Hat).2.integrable_inner (𝕜 := ℝ) hZ.2
      have ir12 := ((huStar.expectedProcess.matVecMul hw.memDetLinfty_R12Hat).2.integrable_inner
        (𝕜 := ℝ) hZ.2).const_mul 2
      have ir22 := (huStar.expectedProcess.matVecMul hw.memDetLinfty_R22Hat).2.integrable_inner
        (𝕜 := ℝ) huStar.2
      exact ((((iq.add is1).add is2).add ir11).add ir12).add ir22
    have i_qrl : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ +
        ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ + ⟪nh.rho2 p.1 p.2, uStar p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) :=
      ((hnh.2.2.1.2.integrable_inner (𝕜 := ℝ) hY.2).add
        (hnh.2.2.2.1.2.integrable_inner (𝕜 := ℝ) hZ.2)).add
        (hnh.2.2.2.2.2.integrable_inner (𝕜 := ℝ) huStar.2)
    have i_c_l : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪X p.1 p.2, matVecMul (c.AHat (p.1 : ℝ)) (expectedProcess P Y p.1)⟫_ℝ +
        ⟪X p.1 p.2, matVecMul (c.CHat (p.1 : ℝ)) (expectedProcess P Z p.1)⟫_ℝ +
        ⟪X p.1 p.2, matVecMul (c.BHat (p.1 : ℝ)) (expectedProcess P uStar p.1)⟫_ℝ)
        ((timeMeasure T).prod P) :=
      ((hX.2.integrable_inner (𝕜 := ℝ) (hY.expectedProcess.matVecMul hc.1.2.1).2).add
        (hX.2.integrable_inner (𝕜 := ℝ) (hZ.expectedProcess.matVecMul hc.1.2.2.2.2.2).2)).add
        (hX.2.integrable_inner (𝕜 := ℝ) (huStar.expectedProcess.matVecMul hc.1.2.2.2.1).2)
    have i_c_r : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪matVecMul (c.AHat (p.1 : ℝ))ᵀ (expectedProcess P X p.1), Y p.1 p.2⟫_ℝ +
        ⟪matVecMul (c.CHat (p.1 : ℝ))ᵀ (expectedProcess P X p.1), Z p.1 p.2⟫_ℝ +
        ⟪matVecMul (c.BHat (p.1 : ℝ))ᵀ (expectedProcess P X p.1), uStar p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) :=
      (((hX.expectedProcess.matVecMul hc.1.2.1.transpose).2.integrable_inner (𝕜 := ℝ) hY.2).add
        ((hX.expectedProcess.matVecMul hc.1.2.2.2.2.2.transpose).2.integrable_inner
          (𝕜 := ℝ) hZ.2)).add
        ((hX.expectedProcess.matVecMul hc.1.2.2.2.1.transpose).2.integrable_inner (𝕜 := ℝ) huStar.2)
    have i_w_l : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪matVecMul (w.S1Hat (p.1 : ℝ))ᵀ (expectedProcess P Y p.1), Z p.1 p.2⟫_ℝ +
        ⟪matVecMul (w.S2Hat (p.1 : ℝ))ᵀ (expectedProcess P Y p.1), uStar p.1 p.2⟫_ℝ +
        ⟪matVecMul (w.R12Hat (p.1 : ℝ))ᵀ (expectedProcess P Z p.1), uStar p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) :=
      (((hY.expectedProcess.matVecMul hw.memDetLinfty_S1Hat.transpose).2.integrable_inner
          (𝕜 := ℝ) hZ.2).add
        ((hY.expectedProcess.matVecMul hw.memDetLinfty_S2Hat.transpose).2.integrable_inner
          (𝕜 := ℝ) huStar.2)).add
        ((hZ.expectedProcess.matVecMul hw.memDetLinfty_R12Hat.transpose).2.integrable_inner
          (𝕜 := ℝ) huStar.2)
    have i_w_r : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪matVecMul (w.S1Hat (p.1 : ℝ)) (expectedProcess P Z p.1), Y p.1 p.2⟫_ℝ +
        ⟪matVecMul (w.S2Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), Y p.1 p.2⟫_ℝ +
        ⟪matVecMul (w.R12Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), Z p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) :=
      (((hZ.expectedProcess.matVecMul hw.memDetLinfty_S1Hat).2.integrable_inner (𝕜 := ℝ) hY.2).add
        ((huStar.expectedProcess.matVecMul hw.memDetLinfty_S2Hat).2.integrable_inner
          (𝕜 := ℝ) hY.2)).add
        ((huStar.expectedProcess.matVecMul hw.memDetLinfty_R12Hat).2.integrable_inner (𝕜 := ℝ) hZ.2)
    have hpt : ∫ p, ((⟪X p.1 p.2, meanFieldBSDEDrift P c.A c.AHat c.C c.CHat
          (stateBSDEInhomog P c f uStar) Y Z p.1 p.2⟫_ℝ +
        ⟪meanFieldSDEDrift P (fun t ↦ -(c.A t)ᵀ) (fun t ↦ -(c.AHat t)ᵀ)
          (adjointInhomogDrift P w nh Y Z uStar) X p.1 p.2, Y p.1 p.2⟫_ℝ +
        ⟪meanFieldSDEDiff P (fun t ↦ -(c.C t)ᵀ) (fun t ↦ -(c.CHat t)ᵀ)
          (adjointInhomogDiff P w nh Y Z uStar) X p.1 p.2, Z p.1 p.2⟫_ℝ) -
        ⟪stationarityExpr P c w nh X Y Z uStar p.1 p.2, uStar p.1 p.2⟫_ℝ)
        ∂((timeMeasure T).prod P) =
        ∫ p, ((⟪f p.1 p.2, X p.1 p.2⟫_ℝ + ⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ +
          ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ + ⟪nh.rho2 p.1 p.2, uStar p.1 p.2⟫_ℝ) -
          runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
            (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
            (Y p.1 p.2) (Z p.1 p.2) (uStar p.1 p.2) -
          (⟪matVecMul (w.QHat (p.1 : ℝ)) (expectedProcess P Y p.1), Y p.1 p.2⟫_ℝ +
            2 * ⟪matVecMul (w.S1Hat (p.1 : ℝ)) (expectedProcess P Z p.1), Y p.1 p.2⟫_ℝ +
            2 * ⟪matVecMul (w.S2Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), Y p.1 p.2⟫_ℝ +
            ⟪matVecMul (w.R11Hat (p.1 : ℝ)) (expectedProcess P Z p.1), Z p.1 p.2⟫_ℝ +
            2 * ⟪matVecMul (w.R12Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), Z p.1 p.2⟫_ℝ +
            ⟪matVecMul (w.R22Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), uStar p.1 p.2⟫_ℝ) -
          2 * (⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ +
            ⟪nh.rho2 p.1 p.2, uStar p.1 p.2⟫_ℝ) +
          (⟪X p.1 p.2, matVecMul (c.AHat (p.1 : ℝ)) (expectedProcess P Y p.1)⟫_ℝ +
            ⟪X p.1 p.2, matVecMul (c.CHat (p.1 : ℝ)) (expectedProcess P Z p.1)⟫_ℝ +
            ⟪X p.1 p.2, matVecMul (c.BHat (p.1 : ℝ)) (expectedProcess P uStar p.1)⟫_ℝ) -
          (⟪matVecMul (c.AHat (p.1 : ℝ))ᵀ (expectedProcess P X p.1), Y p.1 p.2⟫_ℝ +
            ⟪matVecMul (c.CHat (p.1 : ℝ))ᵀ (expectedProcess P X p.1), Z p.1 p.2⟫_ℝ +
            ⟪matVecMul (c.BHat (p.1 : ℝ))ᵀ (expectedProcess P X p.1), uStar p.1 p.2⟫_ℝ) -
          (⟪matVecMul (w.S1Hat (p.1 : ℝ))ᵀ (expectedProcess P Y p.1), Z p.1 p.2⟫_ℝ +
            ⟪matVecMul (w.S2Hat (p.1 : ℝ))ᵀ (expectedProcess P Y p.1), uStar p.1 p.2⟫_ℝ +
            ⟪matVecMul (w.R12Hat (p.1 : ℝ))ᵀ (expectedProcess P Z p.1), uStar p.1 p.2⟫_ℝ) +
          (⟪matVecMul (w.S1Hat (p.1 : ℝ)) (expectedProcess P Z p.1), Y p.1 p.2⟫_ℝ +
            ⟪matVecMul (w.S2Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), Y p.1 p.2⟫_ℝ +
            ⟪matVecMul (w.R12Hat (p.1 : ℝ)) (expectedProcess P uStar p.1), Z p.1 p.2⟫_ℝ))
          ∂((timeMeasure T).prod P) := by
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only
      simp only [meanFieldBSDEDrift_apply, stateBSDEInhomog_apply, meanFieldSDEDrift_apply,
        meanFieldSDEDiff_apply, adjointInhomogDrift_apply, adjointInhomogDiff_apply,
        stationarityExpr_apply, runningQuadForm_def, neg_matVecMul, inner_add_left,
        inner_add_right, inner_neg_left,
        inner_matVecMul_left (c.A (p.1 : ℝ))ᵀ, inner_matVecMul_left (c.C (p.1 : ℝ))ᵀ,
        inner_matVecMul_left (c.B (p.1 : ℝ))ᵀ, inner_matVecMul_left (w.S1 (p.1 : ℝ))ᵀ,
        inner_matVecMul_left (w.S2 (p.1 : ℝ))ᵀ, inner_matVecMul_left (w.R12 (p.1 : ℝ))ᵀ,
        Matrix.transpose_transpose,
        real_inner_comm (X p.1 p.2) (f p.1 p.2),
        real_inner_comm (Y p.1 p.2) (nh.q p.1 p.2),
        real_inner_comm (Z p.1 p.2) (nh.rho1 p.1 p.2),
        real_inner_comm (uStar p.1 p.2) (nh.rho2 p.1 p.2),
        real_inner_comm (Y p.1 p.2) (matVecMul (w.S1 (p.1 : ℝ)) (Z p.1 p.2)),
        real_inner_comm (Y p.1 p.2) (matVecMul (w.S2 (p.1 : ℝ)) (uStar p.1 p.2)),
        real_inner_comm (Z p.1 p.2) (matVecMul (w.R12 (p.1 : ℝ)) (uStar p.1 p.2))]
      ring
    have u1 := integrable_sub' i_lin i_rQ_prod
    have u2 := integrable_sub' u1 i_hat_rhs
    have u3 := integrable_sub' u2 (i_qrl.const_mul 2)
    have u4 := integrable_add' u3 i_c_l
    have u5 := integrable_sub' u4 i_c_r
    have u6 := integrable_sub' u5 i_w_l
    rw [← integral_sub (integrable_add' (integrable_add' i_bY i_bX) i_sX) i_stat, hpt,
      integral_add u6 i_w_r, integral_sub u5 i_w_l, integral_sub u4 i_c_r,
      integral_add u3 i_c_l, integral_sub u2 (i_qrl.const_mul 2),
      integral_sub u1 i_hat_rhs, integral_sub i_lin i_rQ_prod,
      integral_const_mul, h_c_lhs, h_w_lhs, hhat_int]
    dsimp only [E_lin]; ring
  rw [h0_eq] at hIto
  rw [quadraticCostOfTriple_def]
  change ∫ ω, ⟪X T ω, Y T ω⟫_ℝ ∂P = _ at hIto
  linarith

end OptimalValueDuality

end Papers.arxiv_2412_20650

end
