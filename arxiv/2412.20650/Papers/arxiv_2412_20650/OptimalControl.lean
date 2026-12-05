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

public import Papers.arxiv_2412_20650.BackwardRecovery
public import Papers.arxiv_2412_20650.EquivCost

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Optimal Control and Recovered Hamiltonian FBSDE (`Theorem 3.5`)

This module formalizes Theorem 3.5 (`\label{Th: no-feedback}`, `lines 1070–1179`), the non-feedback
optimal control `\eqref{optimal control}`, and the recovered Hamiltonian FBSDE solution `(X, Y, Z)`
of Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic control of mean-field backward
stochastic differential equation* (`arXiv:2412.20650v1`), under standard Lean axioms. (The explicit
value function formula `\eqref{eq: optimal cost fuctional}` is proved in `OptimalValue.lean`.)

## Main declarations

- `Papers.arxiv_2412_20650.optimalControlOfAux` (`\eqref{optimal control}`),
- `Papers.arxiv_2412_20650.recoveredStateY`, `Papers.arxiv_2412_20650.recoveredStateZ`,
- `Papers.arxiv_2412_20650.isStationaryCondition_optimalControlOfAux`,
- `Papers.arxiv_2412_20650.isAdjointSDESol_of_isDecoupledAdjointSDESol`,
- `Papers.arxiv_2412_20650.isStateBSDESol_recoveredState`,
- `Papers.arxiv_2412_20650.isHamiltonianFBSDESol_of_aux`,
- `Papers.arxiv_2412_20650.isOptimalControl_optimalControlOfAux`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 3.3 (`\label{Th: no-feedback}`, `\eqref{optimal control}`, `lines 1070–1179`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section OptimalControl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m d d₁ d₂ : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-! ### 1. Optimal Control and Recovered State `(Y, Z)` -/

/-- Non-feedback optimal control `u*` `\eqref{optimal control}` (`lines 1072–1077` of `main.tex`)
expressed in terms of `(Υ, ΥTilde)`, the auxiliary BSDE solution `(η, β)`, and the decoupled
adjoint SDE solution `X`. -/
def optimalControlOfAux (P : Measure Ω) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (η X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin m) :=
  -(matVecMul (w.R22 (t : ℝ))⁻¹
      (matVecMul ((c.B (t : ℝ))ᵀ + (w.S2 (t : ℝ))ᵀ * Υ (t : ℝ))
          (X t ω - expectedProcess P X t) +
        matVecMul (w.S2 (t : ℝ))ᵀ (η t ω - expectedProcess P η t) +
        (nh.rho2 t ω - expectedProcess P nh.rho2 t)) +
    matVecMul (w.R22Tilde (t : ℝ))⁻¹
      (matVecMul ((c.BTilde (t : ℝ))ᵀ + (w.S2Tilde (t : ℝ))ᵀ * ΥTilde (t : ℝ))
          (expectedProcess P X t) +
        matVecMul (w.S2Tilde (t : ℝ))ᵀ (expectedProcess P η t) +
        expectedProcess P nh.rho2 t))

/-- Recovered state process `Y = Υ(X - \mathbb{E}[X]) + \widetilde{\Upsilon}\mathbb{E}[X] + \eta`
(`line 1110` of `main.tex`). -/
def recoveredStateY (P : Measure Ω) (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (η X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  matVecMul (Υ (t : ℝ)) (X t ω - expectedProcess P X t) +
    matVecMul (ΥTilde (t : ℝ)) (expectedProcess P X t) + η t ω

/-- Recovered martingale process `Z` (`lines 1112–1115` of `main.tex`). -/
def recoveredStateZ (P : Measure Ω) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (η β X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  -(matVecMul (1 + Υ (t : ℝ) * w.R11 (t : ℝ))⁻¹
      (matVecMul (Υ (t : ℝ) * ((c.C (t : ℝ))ᵀ + (w.S1 (t : ℝ))ᵀ * Υ (t : ℝ)))
          (X t ω - expectedProcess P X t) +
        matVecMul (Υ (t : ℝ) * (w.S1 (t : ℝ))ᵀ) (η t ω - expectedProcess P η t) +
        matVecMul (Υ (t : ℝ)) (nh.rho1 t ω - expectedProcess P nh.rho1 t) -
        (β t ω - expectedProcess P β t)) +
    matVecMul (1 + Υ (t : ℝ) * w.R11Tilde (t : ℝ))⁻¹
      (matVecMul (Υ (t : ℝ) * ((c.CTilde (t : ℝ))ᵀ + (w.S1Tilde (t : ℝ))ᵀ * ΥTilde (t : ℝ)))
          (expectedProcess P X t) +
        matVecMul (Υ (t : ℝ) * (w.S1Tilde (t : ℝ))ᵀ) (expectedProcess P η t) +
        matVecMul (Υ (t : ℝ)) (expectedProcess P nh.rho1 t) -
        expectedProcess P β t))

/-- Pointwise evaluation of `optimalControlOfAux`. -/
theorem optimalControlOfAux_apply (P : Measure Ω) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (η X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ≥0) (ω : Ω) :
    optimalControlOfAux P c w nh Υ ΥTilde η X t ω =
      -(matVecMul (w.R22 (t : ℝ))⁻¹
          (matVecMul ((c.B (t : ℝ))ᵀ + (w.S2 (t : ℝ))ᵀ * Υ (t : ℝ))
              (X t ω - expectedProcess P X t) +
            matVecMul (w.S2 (t : ℝ))ᵀ (η t ω - expectedProcess P η t) +
            (nh.rho2 t ω - expectedProcess P nh.rho2 t)) +
        matVecMul (w.R22Tilde (t : ℝ))⁻¹
          (matVecMul ((c.BTilde (t : ℝ))ᵀ + (w.S2Tilde (t : ℝ))ᵀ * ΥTilde (t : ℝ))
              (expectedProcess P X t) +
            matVecMul (w.S2Tilde (t : ℝ))ᵀ (expectedProcess P η t) +
            expectedProcess P nh.rho2 t)) := by rfl

/-- Pointwise evaluation of `recoveredStateY`. -/
theorem recoveredStateY_apply (P : Measure Ω) (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (η X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ≥0) (ω : Ω) :
    recoveredStateY P Υ ΥTilde η X t ω =
      matVecMul (Υ (t : ℝ)) (X t ω - expectedProcess P X t) +
        matVecMul (ΥTilde (t : ℝ)) (expectedProcess P X t) + η t ω := by rfl

/-- Pointwise evaluation of `recoveredStateZ`. -/
theorem recoveredStateZ_apply (P : Measure Ω) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (η β X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ≥0) (ω : Ω) :
    recoveredStateZ P c w nh Υ ΥTilde η β X t ω =
      -(matVecMul (1 + Υ (t : ℝ) * w.R11 (t : ℝ))⁻¹
          (matVecMul (Υ (t : ℝ) * ((c.C (t : ℝ))ᵀ + (w.S1 (t : ℝ))ᵀ * Υ (t : ℝ)))
              (X t ω - expectedProcess P X t) +
            matVecMul (Υ (t : ℝ) * (w.S1 (t : ℝ))ᵀ) (η t ω - expectedProcess P η t) +
            matVecMul (Υ (t : ℝ)) (nh.rho1 t ω - expectedProcess P nh.rho1 t) -
            (β t ω - expectedProcess P β t)) +
        matVecMul (1 + Υ (t : ℝ) * w.R11Tilde (t : ℝ))⁻¹
          (matVecMul (Υ (t : ℝ) * ((c.CTilde (t : ℝ))ᵀ + (w.S1Tilde (t : ℝ))ᵀ * ΥTilde (t : ℝ)))
              (expectedProcess P X t) +
            matVecMul (Υ (t : ℝ) * (w.S1Tilde (t : ℝ))ᵀ) (expectedProcess P η t) +
            matVecMul (Υ (t : ℝ)) (expectedProcess P nh.rho1 t) -
            expectedProcess P β t)) := by rfl

/-! ### 2. Measurability, Expectation, and Resolvent Helpers -/

private lemma ae_timeMeasure_of_ae_Icc' {T : ℝ≥0} {p : ℝ → Prop}
    (hp : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) T), p r) :
    ∀ᵐ u : ℝ≥0 ∂(timeMeasure T), p (u : ℝ) := by
  have hmap : ∀ᵐ r : ℝ ∂Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure T), p r := by
    rw [map_coe_timeMeasure T]
    exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hp
  exact ae_of_ae_map NNReal.continuous_coe.aemeasurable hmap

/-- Progressive $L^2$ membership of `optimalControlOfAux`. -/
theorem memProgressiveL2_optimalControlOfAux [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {η X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hc : IsBoundedCoeffs T c)
    (hnh : IsAssumptionA2 ℱ P T w nh) (hR22 : IsUniformlyPosDefOn T w.R22)
    (hR22T : IsUniformlyPosDefOn T w.R22Tilde) (hsol1 : IsBackwardRiccati1Sol T c w Υ)
    (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde) (hη : MemProgressiveL2 ℱ P T η)
    (hX : MemProgressiveL2 ℱ P T X) :
    MemProgressiveL2 ℱ P T (optimalControlOfAux P c w nh Υ ΥTilde η X) := by
  have hΥ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  have hΥT := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol2.1.continuousOn)
  have hXf := hX.sub hX.expectedProcess; have hηf := hη.sub hη.expectedProcess
  have hr2f := hnh.2.2.2.2.sub hnh.2.2.2.2.expectedProcess
  have ht1 := ((hXf.matVecMul (hc.2.2.1.transpose.add
    (hnh.1.memDetLinfty_S2.transpose.mul hΥ))).add
    (hηf.matVecMul hnh.1.memDetLinfty_S2.transpose)).add hr2f |>.matVecMul
    (hR22.memDetLinfty_inv hnh.1.memDetLinfty_R22)
  have ht2 := ((hX.expectedProcess.matVecMul (hc.memDetLinfty_BTilde.transpose.add
    (hnh.1.memDetLinfty_S2Tilde.transpose.mul hΥT))).add
    (hη.expectedProcess.matVecMul hnh.1.memDetLinfty_S2Tilde.transpose)).add
    hnh.2.2.2.2.expectedProcess |>.matVecMul
    (hR22T.memDetLinfty_inv hnh.1.memDetLinfty_R22Tilde)
  exact (ht1.add ht2).neg

/-- Progressive $L^2$ membership of `recoveredStateY`. -/
theorem memProgressiveL2_recoveredStateY [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {η X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hsol1 : IsBackwardRiccati1Sol T c w Υ)
    (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde) (hη : MemProgressiveL2 ℱ P T η)
    (hX : MemProgressiveL2 ℱ P T X) :
    MemProgressiveL2 ℱ P T (recoveredStateY P Υ ΥTilde η X) := by
  have hΥ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  have hΥT := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol2.1.continuousOn)
  exact (((hX.sub hX.expectedProcess).matVecMul hΥ).add
    (hX.expectedProcess.matVecMul hΥT)).add hη

/-- Progressive $L^2$ membership of `recoveredStateZ`. -/
theorem memProgressiveL2_recoveredStateZ [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {η β X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hc : IsBoundedCoeffs T c)
    (hnh : IsAssumptionA2 ℱ P T w nh) (hsol1 : IsBackwardRiccati1Sol T c w Υ)
    (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde) (hη : MemProgressiveL2 ℱ P T η)
    (hβ : MemProgressiveL2 ℱ P T β) (hX : MemProgressiveL2 ℱ P T X) :
    MemProgressiveL2 ℱ P T (recoveredStateZ P c w nh Υ ΥTilde η β X) := by
  have hΥ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  have hΥT := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol2.1.continuousOn)
  have hXf := hX.sub hX.expectedProcess; have hηf := hη.sub hη.expectedProcess
  have hβf := hβ.sub hβ.expectedProcess
  have hr1f := hnh.2.2.2.1.sub hnh.2.2.2.1.expectedProcess
  have ht1 := ((((hXf.matVecMul (hΥ.mul (hc.2.2.2.2.1.transpose.add
    (hnh.1.memDetLinfty_S1.transpose.mul hΥ)))).add
    (hηf.matVecMul (hΥ.mul hnh.1.memDetLinfty_S1.transpose))).add
    (hr1f.matVecMul hΥ)).sub hβf).matVecMul hsol1.2.2.2.2.1
  have ht2 := ((((hX.expectedProcess.matVecMul (hΥ.mul (hc.memDetLinfty_CTilde.transpose.add
    (hnh.1.memDetLinfty_S1Tilde.transpose.mul hΥT)))).add
    (hη.expectedProcess.matVecMul (hΥ.mul hnh.1.memDetLinfty_S1Tilde.transpose))).add
    (hnh.2.2.2.1.expectedProcess.matVecMul hΥ)).sub hβ.expectedProcess).matVecMul
    hsol2.2.2.2.2.1
  exact (ht1.add ht2).neg

private lemma integrable_sub_expected [IsProbabilityMeasure P] {k : ℕ}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)} {t : ℝ≥0} (hv : MemLp (v t) 2 P) :
    Integrable (fun ω ↦ v t ω - expectedProcess P v t) P := by
  rw [expectedProcess_apply]; exact (hv.integrable one_le_two).sub (integrable_const _)

private lemma integral_sub_expected_eq_zero [IsProbabilityMeasure P] {k : ℕ}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)} {t : ℝ≥0} (hv : MemLp (v t) 2 P) :
    ∫ ω, (v t ω - expectedProcess P v t) ∂P = 0 := by
  rw [expectedProcess_apply, integral_sub (hv.integrable one_le_two) (integrable_const _),
    integral_const, probReal_univ, one_smul, sub_self]

private lemma integrable_matVecMul_sub_expected [IsProbabilityMeasure P] {k l : ℕ}
    (M : Matrix (Fin k) (Fin l) ℝ) {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin l)} {t : ℝ≥0}
    (hv : MemLp (v t) 2 P) :
    Integrable (fun ω ↦ matVecMul M (v t ω - expectedProcess P v t)) P := by
  simpa only [matVecCLM_apply] using (matVecCLM M).integrable_comp (integrable_sub_expected hv)

private lemma integral_matVecMul_fluct [IsProbabilityMeasure P] {k l : ℕ}
    (M : Matrix (Fin k) (Fin l) ℝ) {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin l)} {t : ℝ≥0}
    (hv : MemLp (v t) 2 P) :
    ∫ ω, matVecMul M (v t ω - expectedProcess P v t) ∂P = 0 := by
  simpa only [matVecCLM_apply, integral_sub_expected_eq_zero hv, map_zero] using
    (matVecCLM M).integral_comp_comm (integrable_sub_expected hv)

private lemma inv_one_add_mul_swap_mul {k : ℕ} (Υ R : Matrix (Fin k) (Fin k) ℝ) :
    (1 + R * Υ)⁻¹ * R = R * (1 + Υ * R)⁻¹ := by
  by_cases h : IsUnit (1 + Υ * R)
  · have hd1 := (Matrix.isUnit_iff_isUnit_det _).mp h
    have hd2 := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_swap h)
    have hcomm : (1 + R * Υ) * R = R * (1 + Υ * R) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    calc (1 + R * Υ)⁻¹ * R = (1 + R * Υ)⁻¹ * (R * (1 + Υ * R)) * (1 + Υ * R)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc R, Matrix.mul_nonsing_inv _ hd1, Matrix.mul_one]
      _ = ((1 + R * Υ)⁻¹ * (1 + R * Υ)) * R * (1 + Υ * R)⁻¹ := by
          rw [← hcomm]; simp only [Matrix.mul_assoc]
      _ = R * (1 + Υ * R)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hd2, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ (fun hd ↦ h ((isUnit_one_add_mul_comm Υ R).mpr
          ((Matrix.isUnit_iff_isUnit_det _).mpr hd))),
      Matrix.nonsing_inv_apply_not_isUnit _ (fun hd ↦ h ((Matrix.isUnit_iff_isUnit_det _).mpr hd)),
      Matrix.zero_mul, Matrix.mul_zero]

/-! ### 3. Expectation Laws & Recovery of Hamiltonian FBSDE (`Theorem 3.5`) -/

/-- Expected-value law `E[Y] = \widetilde{\Upsilon} E[X] + E[\eta]` for `recoveredStateY`. -/
theorem expected_recoveredStateY [IsProbabilityMeasure P] {T : ℝ≥0}
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {η X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hη : MemProgressiveL2 ℱ P T η)
    (hX : MemProgressiveL2 ℱ P T X) :
    ∀ᵐ t ∂(timeMeasure T),
      expectedProcess P (recoveredStateY P Υ ΥTilde η X) t =
        matVecMul (ΥTilde (t : ℝ)) (expectedProcess P X t) + expectedProcess P η t := by
  filter_upwards [ae_memLp_two_of_memProgressiveL2 hX,
    ae_memLp_two_of_memProgressiveL2 hη] with t hXt hηt
  have i1 := integrable_matVecMul_sub_expected (Υ (t : ℝ)) hXt
  have i2 : Integrable (fun ω ↦ matVecMul (Υ (t : ℝ)) (X t ω - expectedProcess P X t) +
      matVecMul (ΥTilde (t : ℝ)) (expectedProcess P X t)) P := i1.add (integrable_const _)
  have heq : (fun ω ↦ recoveredStateY P Υ ΥTilde η X t ω) = fun ω ↦
      (matVecMul (Υ (t : ℝ)) (X t ω - expectedProcess P X t) +
        matVecMul (ΥTilde (t : ℝ)) (expectedProcess P X t)) + η t ω := rfl
  rw [expectedProcess_apply, heq, integral_add i2 (hηt.integrable one_le_two),
    integral_add i1 (integrable_const _), integral_matVecMul_fluct (Υ (t : ℝ)) hXt, zero_add,
    integral_const, probReal_univ, one_smul, expectedProcess_apply, expectedProcess_apply]

/-- Expected-value law `E[u*]` for `optimalControlOfAux`. -/
theorem expected_optimalControlOfAux [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    (hnh : IsAssumptionA2 ℱ P T w nh) (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {η X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hη : MemProgressiveL2 ℱ P T η)
    (hX : MemProgressiveL2 ℱ P T X) :
    ∀ᵐ t ∂(timeMeasure T),
      expectedProcess P (optimalControlOfAux P c w nh Υ ΥTilde η X) t =
        -(matVecMul (w.R22Tilde (t : ℝ))⁻¹
          (matVecMul ((c.BTilde (t : ℝ))ᵀ + (w.S2Tilde (t : ℝ))ᵀ * ΥTilde (t : ℝ))
              (expectedProcess P X t) +
            matVecMul (w.S2Tilde (t : ℝ))ᵀ (expectedProcess P η t) +
            expectedProcess P nh.rho2 t)) := by
  filter_upwards [ae_memLp_two_of_memProgressiveL2 hX, ae_memLp_two_of_memProgressiveL2 hη,
    ae_memLp_two_of_memProgressiveL2 hnh.2.2.2.2] with t hXt hηt hr2t
  have i1 := integrable_matVecMul_sub_expected ((c.B (t : ℝ))ᵀ + (w.S2 (t : ℝ))ᵀ * Υ (t : ℝ)) hXt
  have i2 := integrable_matVecMul_sub_expected (w.S2 (t : ℝ))ᵀ hηt
  have i3 := integrable_sub_expected hr2t
  have i12 : Integrable (fun ω ↦
      matVecMul ((c.B (t : ℝ))ᵀ + (w.S2 (t : ℝ))ᵀ * Υ (t : ℝ)) (X t ω - expectedProcess P X t) +
      matVecMul (w.S2 (t : ℝ))ᵀ (η t ω - expectedProcess P η t)) P := i1.add i2
  have i123 : Integrable (fun ω ↦
      matVecMul ((c.B (t : ℝ))ᵀ + (w.S2 (t : ℝ))ᵀ * Υ (t : ℝ)) (X t ω - expectedProcess P X t) +
      matVecMul (w.S2 (t : ℝ))ᵀ (η t ω - expectedProcess P η t) +
      (nh.rho2 t ω - expectedProcess P nh.rho2 t)) P := i12.add i3
  have im : Integrable (fun ω ↦ matVecMul (w.R22 (t : ℝ))⁻¹
      (matVecMul ((c.B (t : ℝ))ᵀ + (w.S2 (t : ℝ))ᵀ * Υ (t : ℝ))
          (X t ω - expectedProcess P X t) +
        matVecMul (w.S2 (t : ℝ))ᵀ (η t ω - expectedProcess P η t) +
        (nh.rho2 t ω - expectedProcess P nh.rho2 t))) P := by
    simpa only [matVecCLM_apply] using (matVecCLM (w.R22 (t : ℝ))⁻¹).integrable_comp i123
  have h0_in : ∫ ω, (matVecMul ((c.B (t : ℝ))ᵀ + (w.S2 (t : ℝ))ᵀ * Υ (t : ℝ))
        (X t ω - expectedProcess P X t) +
      matVecMul (w.S2 (t : ℝ))ᵀ (η t ω - expectedProcess P η t) +
      (nh.rho2 t ω - expectedProcess P nh.rho2 t)) ∂P = 0 := by
    rw [integral_add i12 i3, integral_add i1 i2, integral_matVecMul_fluct _ hXt,
      integral_matVecMul_fluct _ hηt, integral_sub_expected_eq_zero hr2t, add_zero, add_zero]
  have h0_out : ∫ ω, matVecMul (w.R22 (t : ℝ))⁻¹
      (matVecMul ((c.B (t : ℝ))ᵀ + (w.S2 (t : ℝ))ᵀ * Υ (t : ℝ))
          (X t ω - expectedProcess P X t) +
        matVecMul (w.S2 (t : ℝ))ᵀ (η t ω - expectedProcess P η t) +
        (nh.rho2 t ω - expectedProcess P nh.rho2 t)) ∂P = 0 := by
    simpa only [matVecCLM_apply, h0_in, map_zero] using
      (matVecCLM (w.R22 (t : ℝ))⁻¹).integral_comp_comm i123
  have heq : (fun ω ↦ optimalControlOfAux P c w nh Υ ΥTilde η X t ω) = fun ω ↦
      -(matVecMul (w.R22 (t : ℝ))⁻¹
          (matVecMul ((c.B (t : ℝ))ᵀ + (w.S2 (t : ℝ))ᵀ * Υ (t : ℝ))
              (X t ω - expectedProcess P X t) +
            matVecMul (w.S2 (t : ℝ))ᵀ (η t ω - expectedProcess P η t) +
            (nh.rho2 t ω - expectedProcess P nh.rho2 t)) +
        matVecMul (w.R22Tilde (t : ℝ))⁻¹
          (matVecMul ((c.BTilde (t : ℝ))ᵀ + (w.S2Tilde (t : ℝ))ᵀ * ΥTilde (t : ℝ))
              (expectedProcess P X t) +
            matVecMul (w.S2Tilde (t : ℝ))ᵀ (expectedProcess P η t) +
            expectedProcess P nh.rho2 t)) := rfl
  rw [expectedProcess_apply, heq, integral_neg, integral_add im (integrable_const _), h0_out,
    zero_add, integral_const, probReal_univ, one_smul]

/-- Expected-value law `E[Z]` for `recoveredStateZ`. -/
theorem expected_recoveredStateZ [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    (hnh : IsAssumptionA2 ℱ P T w nh) (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {η β X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hη : MemProgressiveL2 ℱ P T η)
    (hβ : MemProgressiveL2 ℱ P T β) (hX : MemProgressiveL2 ℱ P T X) :
    ∀ᵐ t ∂(timeMeasure T),
      expectedProcess P (recoveredStateZ P c w nh Υ ΥTilde η β X) t =
        -(matVecMul (1 + Υ (t : ℝ) * w.R11Tilde (t : ℝ))⁻¹
          (matVecMul (Υ (t : ℝ) * ((c.CTilde (t : ℝ))ᵀ + (w.S1Tilde (t : ℝ))ᵀ * ΥTilde (t : ℝ)))
              (expectedProcess P X t) +
            matVecMul (Υ (t : ℝ) * (w.S1Tilde (t : ℝ))ᵀ) (expectedProcess P η t) +
            matVecMul (Υ (t : ℝ)) (expectedProcess P nh.rho1 t) - expectedProcess P β t)) := by
  filter_upwards [ae_memLp_two_of_memProgressiveL2 hX, ae_memLp_two_of_memProgressiveL2 hη,
    ae_memLp_two_of_memProgressiveL2 hβ, ae_memLp_two_of_memProgressiveL2 hnh.2.2.2.1]
    with t hXt hηt hβt hr1t
  have i1 := integrable_matVecMul_sub_expected
    (Υ (t : ℝ) * ((c.C (t : ℝ))ᵀ + (w.S1 (t : ℝ))ᵀ * Υ (t : ℝ))) hXt
  have i2 := integrable_matVecMul_sub_expected (Υ (t : ℝ) * (w.S1 (t : ℝ))ᵀ) hηt
  have i3 := integrable_matVecMul_sub_expected (Υ (t : ℝ)) hr1t
  have i4 := integrable_sub_expected hβt
  have i12 : Integrable (fun ω ↦
      matVecMul (Υ (t : ℝ) * ((c.C (t : ℝ))ᵀ + (w.S1 (t : ℝ))ᵀ * Υ (t : ℝ)))
          (X t ω - expectedProcess P X t) +
        matVecMul (Υ (t : ℝ) * (w.S1 (t : ℝ))ᵀ) (η t ω - expectedProcess P η t)) P := i1.add i2
  have i123 : Integrable (fun ω ↦
      matVecMul (Υ (t : ℝ) * ((c.C (t : ℝ))ᵀ + (w.S1 (t : ℝ))ᵀ * Υ (t : ℝ)))
          (X t ω - expectedProcess P X t) +
        matVecMul (Υ (t : ℝ) * (w.S1 (t : ℝ))ᵀ) (η t ω - expectedProcess P η t) +
        matVecMul (Υ (t : ℝ)) (nh.rho1 t ω - expectedProcess P nh.rho1 t)) P := i12.add i3
  have i1234 : Integrable (fun ω ↦
      matVecMul (Υ (t : ℝ) * ((c.C (t : ℝ))ᵀ + (w.S1 (t : ℝ))ᵀ * Υ (t : ℝ)))
          (X t ω - expectedProcess P X t) +
        matVecMul (Υ (t : ℝ) * (w.S1 (t : ℝ))ᵀ) (η t ω - expectedProcess P η t) +
        matVecMul (Υ (t : ℝ)) (nh.rho1 t ω - expectedProcess P nh.rho1 t) -
        (β t ω - expectedProcess P β t)) P := i123.sub i4
  have im : Integrable (fun ω ↦ matVecMul (1 + Υ (t : ℝ) * w.R11 (t : ℝ))⁻¹
      (matVecMul (Υ (t : ℝ) * ((c.C (t : ℝ))ᵀ + (w.S1 (t : ℝ))ᵀ * Υ (t : ℝ)))
          (X t ω - expectedProcess P X t) +
        matVecMul (Υ (t : ℝ) * (w.S1 (t : ℝ))ᵀ) (η t ω - expectedProcess P η t) +
        matVecMul (Υ (t : ℝ)) (nh.rho1 t ω - expectedProcess P nh.rho1 t) -
        (β t ω - expectedProcess P β t))) P := by
    simpa only [matVecCLM_apply] using
      (matVecCLM (1 + Υ (t : ℝ) * w.R11 (t : ℝ))⁻¹).integrable_comp i1234
  have h0_in : ∫ ω, (matVecMul (Υ (t : ℝ) * ((c.C (t : ℝ))ᵀ + (w.S1 (t : ℝ))ᵀ * Υ (t : ℝ)))
          (X t ω - expectedProcess P X t) +
        matVecMul (Υ (t : ℝ) * (w.S1 (t : ℝ))ᵀ) (η t ω - expectedProcess P η t) +
        matVecMul (Υ (t : ℝ)) (nh.rho1 t ω - expectedProcess P nh.rho1 t) -
        (β t ω - expectedProcess P β t)) ∂P = 0 := by
    rw [integral_sub i123 i4, integral_add i12 i3, integral_add i1 i2,
      integral_matVecMul_fluct _ hXt, integral_matVecMul_fluct _ hηt,
      integral_matVecMul_fluct _ hr1t, integral_sub_expected_eq_zero hβt, add_zero, add_zero,
      sub_zero]
  have h0_out : ∫ ω, matVecMul (1 + Υ (t : ℝ) * w.R11 (t : ℝ))⁻¹
      (matVecMul (Υ (t : ℝ) * ((c.C (t : ℝ))ᵀ + (w.S1 (t : ℝ))ᵀ * Υ (t : ℝ)))
          (X t ω - expectedProcess P X t) +
        matVecMul (Υ (t : ℝ) * (w.S1 (t : ℝ))ᵀ) (η t ω - expectedProcess P η t) +
        matVecMul (Υ (t : ℝ)) (nh.rho1 t ω - expectedProcess P nh.rho1 t) -
        (β t ω - expectedProcess P β t)) ∂P = 0 := by
    simpa only [matVecCLM_apply, h0_in, map_zero] using
      (matVecCLM (1 + Υ (t : ℝ) * w.R11 (t : ℝ))⁻¹).integral_comp_comm i1234
  have heq : (fun ω ↦ recoveredStateZ P c w nh Υ ΥTilde η β X t ω) = fun ω ↦
      -(matVecMul (1 + Υ (t : ℝ) * w.R11 (t : ℝ))⁻¹
          (matVecMul (Υ (t : ℝ) * ((c.C (t : ℝ))ᵀ + (w.S1 (t : ℝ))ᵀ * Υ (t : ℝ)))
              (X t ω - expectedProcess P X t) +
            matVecMul (Υ (t : ℝ) * (w.S1 (t : ℝ))ᵀ) (η t ω - expectedProcess P η t) +
            matVecMul (Υ (t : ℝ)) (nh.rho1 t ω - expectedProcess P nh.rho1 t) -
            (β t ω - expectedProcess P β t)) +
        matVecMul (1 + Υ (t : ℝ) * w.R11Tilde (t : ℝ))⁻¹
          (matVecMul (Υ (t : ℝ) * ((c.CTilde (t : ℝ))ᵀ + (w.S1Tilde (t : ℝ))ᵀ * ΥTilde (t : ℝ)))
              (expectedProcess P X t) +
            matVecMul (Υ (t : ℝ) * (w.S1Tilde (t : ℝ))ᵀ) (expectedProcess P η t) +
            matVecMul (Υ (t : ℝ)) (expectedProcess P nh.rho1 t) -
            expectedProcess P β t)) := rfl
  rw [expectedProcess_apply, heq, integral_neg, integral_add im (integrable_const _), h0_out,
    zero_add, integral_const, probReal_univ, one_smul]

/-- **Stationarity condition (`Theorem 3.5`, `lines 1109–1116`)**: `optimalControlOfAux`
satisfies `IsStationaryCondition` with `(X, Y, Z)` under `IsSimplifiedWeights` and `A3`. -/
theorem isStationaryCondition_optimalControlOfAux (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {η β X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hc : IsBoundedCoeffs T c)
    (hnh : IsAssumptionA2 ℱ P T w nh) (hsimp : IsSimplifiedWeights T w)
    (ha3 : IsAssumptionA3 hSW T c w) (hη : MemProgressiveL2 ℱ P T η)
    (hX : MemProgressiveL2 ℱ P T X) :
    IsStationaryCondition P T c w nh X (recoveredStateY P Υ ΥTilde η X)
      (recoveredStateZ P c w nh Υ ΥTilde η β X) (optimalControlOfAux P c w nh Υ ΥTilde η X) := by
  have := hSW.isProbabilityMeasure
  have hR22 := isUniformlyPosDefOn_R22_of_isAssumptionA3 hSW hc hnh.1 ha3
  have hR22T := isUniformlyPosDefOn_R22Tilde_of_isAssumptionA3 hSW hc hnh.1 ha3
  rw [isStationaryCondition_iff]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_of_ae_Icc' hsimp.2.2),
    Measure.quasiMeasurePreserving_fst.ae
      (ae_timeMeasure_of_ae_Icc' hR22.ae_isUnit_and_inv_norm_le.1),
    Measure.quasiMeasurePreserving_fst.ae
      (ae_timeMeasure_of_ae_Icc' hR22T.ae_isUnit_and_inv_norm_le.1),
    Measure.quasiMeasurePreserving_fst.ae (expected_recoveredStateY Υ ΥTilde hη hX),
    Measure.quasiMeasurePreserving_fst.ae
      (expected_optimalControlOfAux (c := c) hnh Υ ΥTilde hη hX)]
    with p ⟨_, _, hR12, hR12T⟩ hu22 hu22T heY heu
  have hd22 := (Matrix.isUnit_iff_isUnit_det _).mp hu22
  have hd22T := (Matrix.isUnit_iff_isUnit_det _).mp hu22T
  have hR12H : w.R12Hat (p.1 : ℝ) = 0 := by
    rw [eq_sub_of_add_eq' (MeanFieldWeights.R12Tilde_apply w (p.1 : ℝ)).symm, hR12, hR12T, sub_self]
  have hBH : c.BHat (p.1 : ℝ) = c.BTilde (p.1 : ℝ) - c.B (p.1 : ℝ) :=
    eq_sub_of_add_eq' (MeanFieldCoeffs.BTilde_apply c (p.1 : ℝ)).symm
  have hS2H : w.S2Hat (p.1 : ℝ) = w.S2Tilde (p.1 : ℝ) - w.S2 (p.1 : ℝ) :=
    eq_sub_of_add_eq' (MeanFieldWeights.S2Tilde_apply w (p.1 : ℝ)).symm
  have hR22H : w.R22Hat (p.1 : ℝ) = w.R22Tilde (p.1 : ℝ) - w.R22 (p.1 : ℝ) :=
    eq_sub_of_add_eq' (MeanFieldWeights.R22Tilde_apply w (p.1 : ℝ)).symm
  simp only [Function.uncurry, stationarityExpr_apply, Pi.zero_apply, hR12, hR12H,
    Matrix.transpose_zero, zero_matVecMul, add_zero, heY, heu, hBH, hS2H, hR22H,
    optimalControlOfAux, recoveredStateY, Matrix.transpose_sub, matVecMul_sub, matVecMul_add,
    matVecMul_neg, matVecMul_matVecMul, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hd22, Matrix.one_mul]
  simp only [Matrix.sub_mul, Matrix.mul_add, add_matVecMul, sub_matVecMul, one_matVecMul,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd22T, Matrix.one_mul]
  abel

/-- **Adjoint SDE equivalence (`Theorem 3.5`, `lines 1117–1135`)**: any solution `X` of the
decoupled adjoint SDE `\eqref{adjoint decouple}` solves the coupled adjoint SDE
`\eqref{eq: Hamiltonian}` for `(Y, Z, u*)`. -/
theorem isAdjointSDESol_of_isDecoupledAdjointSDESol (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ} {η β X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hc : IsBoundedCoeffs T c) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hsimp : IsSimplifiedWeights T w) (ha3 : IsAssumptionA3 hSW T c w)
    (hsol1 : IsBackwardRiccati1Sol T c w Υ) (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde)
    (hη : MemProgressiveL2 ℱ P T η) (hβ : MemProgressiveL2 ℱ P T β)
    (hX : IsDecoupledAdjointSDESol hSW.isFilteredPreBrownian T c w nh Υ ΥTilde η β X) :
    IsAdjointSDESol hSW.isFilteredPreBrownian T c w nh (recoveredStateY P Υ ΥTilde η X)
      (recoveredStateZ P c w nh Υ ΥTilde η β X) (optimalControlOfAux P c w nh Υ ΥTilde η X) X := by
  have := hSW.isProbabilityMeasure
  have hR22 := isUniformlyPosDefOn_R22_of_isAssumptionA3 hSW hc hnh.1 ha3
  have hR22T := isUniformlyPosDefOn_R22Tilde_of_isAssumptionA3 hSW hc hnh.1 ha3
  have hXp := hX.1.memProgressiveL2
  have hYp := memProgressiveL2_recoveredStateY hsol1 hsol2 hη hXp
  have hZp := memProgressiveL2_recoveredStateZ hc hnh hsol1 hsol2 hη hβ hXp
  have hup := memProgressiveL2_optimalControlOfAux hc hnh hR22 hR22T hsol1 hsol2 hη hXp
  have hinit_eq : (fun ω ↦ -nh.g ω) =
      adjointInit P w nh (recoveredStateY P Υ ΥTilde η X) := by
    ext ω i; simp [adjointInit_apply, hsimp.1,
      show w.GHat = 0 from by
        rw [eq_sub_of_add_eq' (MeanFieldWeights.GTilde_def w).symm, hsimp.1, hsimp.2.1, sub_zero]]
  have hinit_m : MemAtTimeL2 ℱ P 0 (adjointInit P w nh (recoveredStateY P Υ ΥTilde η X)) :=
    hinit_eq ▸ hnh.2.1.neg
  have hadj_dr : MemProgressiveL2 ℱ P T (adjointInhomogDrift P w nh
      (recoveredStateY P Υ ΥTilde η X) (recoveredStateZ P c w nh Υ ΥTilde η β X)
      (optimalControlOfAux P c w nh Υ ΥTilde η X)) := by
    rw [adjointInhomogDrift_def]
    exact (((((((hYp.matVecMul hnh.1.memDetLinfty_Q).add
      (hYp.expectedProcess.matVecMul hnh.1.memDetLinfty_QHat)).add
      (hZp.matVecMul hnh.1.memDetLinfty_S1)).add
      (hZp.expectedProcess.matVecMul hnh.1.memDetLinfty_S1Hat)).add
      (hup.matVecMul hnh.1.memDetLinfty_S2)).add
      (hup.expectedProcess.matVecMul hnh.1.memDetLinfty_S2Hat)).add hnh.2.2.1).neg
  have hadj_df : MemProgressiveL2 ℱ P T (adjointInhomogDiff P w nh
      (recoveredStateY P Υ ΥTilde η X) (recoveredStateZ P c w nh Υ ΥTilde η β X)
      (optimalControlOfAux P c w nh Υ ΥTilde η X)) := by
    rw [adjointInhomogDiff_def]
    exact (((((((hYp.matVecMul hnh.1.memDetLinfty_S1.transpose).add
      (hYp.expectedProcess.matVecMul hnh.1.memDetLinfty_S1Hat.transpose)).add
      (hZp.matVecMul hnh.1.memDetLinfty_R11)).add
      (hZp.expectedProcess.matVecMul hnh.1.memDetLinfty_R11Hat)).add
      (hup.matVecMul hnh.1.memDetLinfty_R12)).add
      (hup.expectedProcess.matVecMul hnh.1.memDetLinfty_R12Hat)).add hnh.2.2.2.1).neg
  have hb_m : MemProgressiveL2 ℱ P T (meanFieldSDEDrift P (fun t ↦ -(c.A t)ᵀ)
      (fun t ↦ -(c.AHat t)ᵀ) (adjointInhomogDrift P w nh (recoveredStateY P Υ ΥTilde η X)
        (recoveredStateZ P c w nh Υ ΥTilde η β X)
        (optimalControlOfAux P c w nh Υ ΥTilde η X)) X) := by
    rw [meanFieldSDEDrift_def]
    exact ((hXp.matVecMul hc.1.transpose.neg).add
      (hXp.expectedProcess.matVecMul hc.2.1.transpose.neg)).add hadj_dr
  have hσ_m : MemProgressiveL2 ℱ P T (meanFieldSDEDiff P (fun t ↦ -(c.C t)ᵀ)
      (fun t ↦ -(c.CHat t)ᵀ) (adjointInhomogDiff P w nh (recoveredStateY P Υ ΥTilde η X)
        (recoveredStateZ P c w nh Υ ΥTilde η β X)
        (optimalControlOfAux P c w nh Υ ΥTilde η X)) X) := by
    rw [meanFieldSDEDiff_def]
    exact ((hXp.matVecMul hc.2.2.2.2.1.transpose.neg).add
      (hXp.expectedProcess.matVecMul hc.2.2.2.2.2.transpose.neg)).add hadj_df
  have hb_ae : Function.uncurry (meanFieldSDEDrift P (decoupledAdjointA c w Υ)
        (decoupledAdjointAHat c w Υ ΥTilde) (decoupledAdjointDrift P w nh Υ η β) X) =ᵐ[(timeMeasure
          T).prod P] Function.uncurry (meanFieldSDEDrift P (fun t ↦ -(c.A t)ᵀ)
        (fun t ↦ -(c.AHat t)ᵀ) (adjointInhomogDrift P w nh (recoveredStateY P Υ ΥTilde η X)
          (recoveredStateZ P c w nh Υ ΥTilde η β X) (optimalControlOfAux P c w nh Υ ΥTilde η X))
        X) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_of_ae_Icc' hsimp.2.2),
      Measure.quasiMeasurePreserving_fst.ae (expected_recoveredStateY Υ ΥTilde hη hXp),
      Measure.quasiMeasurePreserving_fst.ae
        (expected_recoveredStateZ (c := c) hnh Υ ΥTilde hη hβ hXp),
      Measure.quasiMeasurePreserving_fst.ae
        (expected_optimalControlOfAux (c := c) hnh Υ ΥTilde hη hXp)]
      with p ⟨hQ, hQT, _, _⟩ heY heZ heu
    have hQH : w.QHat (p.1 : ℝ) = 0 := by
      rw [eq_sub_of_add_eq' (MeanFieldWeights.QTilde_apply w (p.1 : ℝ)).symm, hQ, hQT, sub_self]
    have hAH : c.AHat (p.1 : ℝ) = c.ATilde (p.1 : ℝ) - c.A (p.1 : ℝ) :=
      eq_sub_of_add_eq' (MeanFieldCoeffs.ATilde_apply c (p.1 : ℝ)).symm
    have hS1H : w.S1Hat (p.1 : ℝ) = w.S1Tilde (p.1 : ℝ) - w.S1 (p.1 : ℝ) :=
      eq_sub_of_add_eq' (MeanFieldWeights.S1Tilde_apply w (p.1 : ℝ)).symm
    have hS2H : w.S2Hat (p.1 : ℝ) = w.S2Tilde (p.1 : ℝ) - w.S2 (p.1 : ℝ) :=
      eq_sub_of_add_eq' (MeanFieldWeights.S2Tilde_apply w (p.1 : ℝ)).symm
    simp only [Function.uncurry, meanFieldSDEDrift_apply, decoupledAdjointA_apply,
      decoupledAdjointATilde_apply, decoupledAdjointAHat_apply, decoupledAdjointDrift_apply,
      adjointInhomogDrift_apply, hQ, hQH, zero_matVecMul, zero_add, heY, heZ, heu, hAH, hS1H,
      hS2H, recoveredStateZ, optimalControlOfAux, Matrix.transpose_sub, neg_sub]
    simp only [Matrix.sub_mul, Matrix.mul_add, add_matVecMul, sub_matVecMul, neg_matVecMul,
      matVecMul_add, matVecMul_sub, matVecMul_neg, matVecMul_matVecMul, Matrix.mul_assoc]
    abel
  have hσ_ae : Function.uncurry (meanFieldSDEDiff P (decoupledAdjointC c w Υ)
        (decoupledAdjointCHat c w Υ ΥTilde) (decoupledAdjointDiff P w nh Υ η β) X) =ᵐ[(timeMeasure
          T).prod P] Function.uncurry (meanFieldSDEDiff P (fun t ↦ -(c.C t)ᵀ)
        (fun t ↦ -(c.CHat t)ᵀ) (adjointInhomogDiff P w nh (recoveredStateY P Υ ΥTilde η X)
          (recoveredStateZ P c w nh Υ ΥTilde η β X) (optimalControlOfAux P c w nh Υ ΥTilde η X))
        X) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_of_ae_Icc' hsimp.2.2),
      Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_of_ae_Icc' hsol1.2.2.2.1),
      Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_of_ae_Icc' hsol2.2.2.2.1),
      Measure.quasiMeasurePreserving_fst.ae (expected_recoveredStateY Υ ΥTilde hη hXp),
      Measure.quasiMeasurePreserving_fst.ae
        (expected_recoveredStateZ (c := c) hnh Υ ΥTilde hη hβ hXp),
      Measure.quasiMeasurePreserving_fst.ae
        (expected_optimalControlOfAux (c := c) hnh Υ ΥTilde hη hXp)]
      with p ⟨_, _, hR12, hR12T⟩ hu1 hu2 heY heZ heu
    have hR12H : w.R12Hat (p.1 : ℝ) = 0 := by
      rw [eq_sub_of_add_eq' (MeanFieldWeights.R12Tilde_apply w (p.1 : ℝ)).symm,
        hR12, hR12T, sub_self]
    have hCH : c.CHat (p.1 : ℝ) = c.CTilde (p.1 : ℝ) - c.C (p.1 : ℝ) :=
      eq_sub_of_add_eq' (MeanFieldCoeffs.CTilde_apply c (p.1 : ℝ)).symm
    have hS1H : w.S1Hat (p.1 : ℝ) = w.S1Tilde (p.1 : ℝ) - w.S1 (p.1 : ℝ) :=
      eq_sub_of_add_eq' (MeanFieldWeights.S1Tilde_apply w (p.1 : ℝ)).symm
    have hR11H : w.R11Hat (p.1 : ℝ) = w.R11Tilde (p.1 : ℝ) - w.R11 (p.1 : ℝ) :=
      eq_sub_of_add_eq' (MeanFieldWeights.R11Tilde_apply w (p.1 : ℝ)).symm
    have hsub1 : (1 + w.R11 (p.1 : ℝ) * Υ (p.1 : ℝ))⁻¹ =
        1 - w.R11 (p.1 : ℝ) * (1 + Υ (p.1 : ℝ) * w.R11 (p.1 : ℝ))⁻¹ * Υ (p.1 : ℝ) :=
      inv_one_add_mul_swap_eq_sub hu1
    have hsub2 : (1 + w.R11Tilde (p.1 : ℝ) * Υ (p.1 : ℝ))⁻¹ =
        1 - w.R11Tilde (p.1 : ℝ) * (1 + Υ (p.1 : ℝ) * w.R11Tilde (p.1 : ℝ))⁻¹ * Υ (p.1 : ℝ) :=
      inv_one_add_mul_swap_eq_sub hu2
    have hm1' : (1 + Υ (p.1 : ℝ) * w.R11 (p.1 : ℝ))⁻¹ * (Υ (p.1 : ℝ) * w.R11 (p.1 : ℝ)) =
        1 - (1 + Υ (p.1 : ℝ) * w.R11 (p.1 : ℝ))⁻¹ := by
      have h1 : (1 + Υ (p.1 : ℝ) * w.R11 (p.1 : ℝ))⁻¹ *
          (1 + Υ (p.1 : ℝ) * w.R11 (p.1 : ℝ)) = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu1)
      rw [Matrix.mul_add, Matrix.mul_one] at h1
      exact eq_sub_of_add_eq' h1
    have hm2' : (1 + Υ (p.1 : ℝ) * w.R11Tilde (p.1 : ℝ))⁻¹ *
          (Υ (p.1 : ℝ) * w.R11Tilde (p.1 : ℝ)) =
        1 - (1 + Υ (p.1 : ℝ) * w.R11Tilde (p.1 : ℝ))⁻¹ := by
      have h1 : (1 + Υ (p.1 : ℝ) * w.R11Tilde (p.1 : ℝ))⁻¹ *
          (1 + Υ (p.1 : ℝ) * w.R11Tilde (p.1 : ℝ)) = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu2)
      rw [Matrix.mul_add, Matrix.mul_one] at h1
      exact eq_sub_of_add_eq' h1
    simp only [Function.uncurry, meanFieldSDEDiff_apply, decoupledAdjointC_apply,
      decoupledAdjointCTilde_apply, decoupledAdjointCHat_apply, decoupledAdjointDiff_apply,
      adjointInhomogDiff_apply, hR12, hR12H, zero_matVecMul, add_zero, heY, heZ, heu, hCH, hS1H,
      hR11H, recoveredStateY, recoveredStateZ, Matrix.transpose_sub, neg_sub, hsub1, hsub2]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, add_matVecMul, sub_matVecMul,
      neg_matVecMul, one_matVecMul, matVecMul_add, matVecMul_sub, matVecMul_neg,
      matVecMul_matVecMul, Matrix.mul_assoc]
    simp only [hm1', hm2', Matrix.mul_sub, Matrix.mul_one, sub_matVecMul]
    abel
  exact ⟨hX.1, hX.2.congr hinit_m (hinit_eq ▸ .rfl) hb_m hb_ae hσ_m hσ_ae hX.1.1 hX.1.2.1
    fun _ _ ↦ .rfl⟩

/-- **State BSDE recovery (`Theorem 3.5`, `lines 1136–1160`)**: `(recoveredStateY, recoveredStateZ)`
solves the controlled state BSDE `\label{station 1}` under `optimalControlOfAux`. -/
theorem isStateBSDESol_recoveredState (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ} {ζ : Ω → EuclideanSpace ℝ (Fin n)}
    {η β X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hc : IsAssumptionA1 ℱ P T c f)
    (hnh : IsAssumptionA2 ℱ P T w nh) (hsimp : IsSimplifiedWeights T w)
    (ha3 : IsAssumptionA3 hSW T c w) (hsol1 : IsBackwardRiccati1Sol T c w Υ)
    (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde)
    (hη : IsAuxBSDESol hSW.isFilteredPreBrownian T c w f nh Υ ΥTilde ζ η β)
    (hX : IsDecoupledAdjointSDESol hSW.isFilteredPreBrownian T c w nh Υ ΥTilde η β X) :
    IsStateBSDESol hSW.isFilteredPreBrownian T c f ζ (optimalControlOfAux P c w nh Υ ΥTilde η X)
      (recoveredStateY P Υ ΥTilde η X) (recoveredStateZ P c w nh Υ ΥTilde η β X) := by
  have := hSW.isProbabilityMeasure
  have hR22 := isUniformlyPosDefOn_R22_of_isAssumptionA3 hSW hc.1 hnh.1 ha3
  have hR22T := isUniformlyPosDefOn_R22Tilde_of_isAssumptionA3 hSW hc.1 hnh.1 ha3
  have hXp := hX.1.memProgressiveL2; have hηp := hη.1.memProgressiveL2; have hβp := hη.2.1
  let uStar := optimalControlOfAux P c w nh Υ ΥTilde η X
  let Y := recoveredStateY P Υ ΥTilde η X
  let Z := recoveredStateZ P c w nh Υ ΥTilde η β X
  have hYp := memProgressiveL2_recoveredStateY hsol1 hsol2 hηp hXp
  have hZp := memProgressiveL2_recoveredStateZ hc.1 hnh hsol1 hsol2 hηp hβp hXp
  have hup := memProgressiveL2_optimalControlOfAux hc.1 hnh hR22 hR22T hsol1 hsol2 hηp hXp
  have hAdj := isAdjointSDESol_of_isDecoupledAdjointSDESol hSW hc.1 hnh hsimp ha3 hsol1 hsol2
    hηp hβp hX
  have hEX_ito := isVecItoProcessOn_expectedProcess hSW.ae_continuous hAdj.2
  have hXf_ito := hAdj.2.sub hSW.ae_continuous hEX_ito
  have hΥ_m : MemDetLinfty T Υ :=
    memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  have hΥT_m : MemDetLinfty T ΥTilde :=
    memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol2.1.continuousOn)
  have hrhs1_m : MemDetLinfty T (fun t ↦ backwardRiccati1RHS c w t (Υ t)) := by
    have heq : (fun t ↦ backwardRiccati1RHS c w t (Υ t)) =
        fun t ↦ backwardRiccati2RHS c.singlePop w.singlePop t (Υ t) (Υ t) :=
      funext fun t ↦ backwardRiccati1RHS_eq_singlePop c w t (Υ t)
    rw [heq]
    exact memDetLinfty_backwardRiccati2RHS hc.1.singlePop hnh.1.singlePop
      (MeanFieldWeights.singlePop_R22Tilde w ▸ hR22) hΥ_m hΥ_m
      (MeanFieldWeights.singlePop_R11Tilde w ▸ hsol1.2.2.2.2.1)
  have hrhs2_m : MemDetLinfty T (fun t ↦ backwardRiccati2RHS c w t (Υ t) (ΥTilde t)) :=
    memDetLinfty_backwardRiccati2RHS hc.1 hnh.1 hR22T hΥ_m hΥT_m hsol2.2.2.2.2.1
  have hΥXf := isVecItoProcessOn_matVecMul_ac hSW.ae_continuous hXf_ito hsol1.1 hrhs1_m
    hsol1.2.2.2.2.2
  have hΥTXm := isVecItoProcessOn_matVecMul_ac hSW.ae_continuous hEX_ito hsol2.1 hrhs2_m
    hsol2.2.2.2.2.2
  obtain ⟨η₀, hη_ito⟩ := hη.2.2.2
  have hSum_ito := ((hΥXf.add hSW.ae_continuous hΥTXm).add hSW.ae_continuous hη_ito)
  have hYT : Y T =ᵐ[P] ζ := hη.2.2.1.mono fun ω hω ↦ by
    dsimp only [Y, recoveredStateY]
    rw [show (T : ℝ) = (T : ℝ) from rfl, hsol1.2.2.1, hsol2.2.2.1, zero_matVecMul,
      zero_matVecMul, zero_add, zero_add, hω]
  let bX := meanFieldSDEDrift P (fun t ↦ -(c.A t)ᵀ) (fun t ↦ -(c.AHat t)ᵀ)
    (adjointInhomogDrift P w nh Y Z uStar) X
  let σX := meanFieldSDEDiff P (fun t ↦ -(c.C t)ᵀ) (fun t ↦ -(c.CHat t)ᵀ)
    (adjointInhomogDiff P w nh Y Z uStar) X
  have he_bX : ∀ᵐ t ∂(timeMeasure T), expectedProcess P bX t =
      -(matVecMul (c.ATilde (t : ℝ))ᵀ (expectedProcess P X t) +
        matVecMul (w.QTilde (t : ℝ)) (expectedProcess P Y t) +
        matVecMul (w.S1Tilde (t : ℝ)) (expectedProcess P Z t) +
        matVecMul (w.S2Tilde (t : ℝ)) (expectedProcess P uStar t) +
        expectedProcess P nh.q t) := by
    filter_upwards [ae_memLp_two_of_memProgressiveL2 hXp, ae_memLp_two_of_memProgressiveL2 hYp,
      ae_memLp_two_of_memProgressiveL2 hZp, ae_memLp_two_of_memProgressiveL2 hup,
      ae_memLp_two_of_memProgressiveL2 hnh.2.2.1] with t hXt hYt hZt hut hqt
    have mM {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {v : Ω → EuclideanSpace ℝ (Fin l)}
        (hv : MemLp v 2 P) : Integrable (fun ω ↦ matVecMul M (v ω)) P := by
      simpa only [matVecCLM_apply] using (matVecCLM M).integrable_comp (hv.integrable one_le_two)
    have eM {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {v : Ω → EuclideanSpace ℝ (Fin l)}
        (hv : MemLp v 2 P) : ∫ ω, matVecMul M (v ω) ∂P = matVecMul M (∫ ω, v ω ∂P) := by
      simpa only [matVecCLM_apply] using (matVecCLM M).integral_comp_comm (hv.integrable one_le_two)
    have a1 := mM (-(c.A (t : ℝ))ᵀ) hXt
    have a2 : Integrable (fun _ ↦ matVecMul (-(c.AHat (t : ℝ))ᵀ) (expectedProcess P X t)) P :=
      integrable_const _
    have a3 := mM (w.Q (t : ℝ)) hYt
    have a4 : Integrable (fun _ ↦ matVecMul (w.QHat (t : ℝ)) (expectedProcess P Y t)) P :=
      integrable_const _
    have a5 := mM (w.S1 (t : ℝ)) hZt
    have a6 : Integrable (fun _ ↦ matVecMul (w.S1Hat (t : ℝ)) (expectedProcess P Z t)) P :=
      integrable_const _
    have a7 := mM (w.S2 (t : ℝ)) hut
    have a8 : Integrable (fun _ ↦ matVecMul (w.S2Hat (t : ℝ)) (expectedProcess P uStar t)) P :=
      integrable_const _
    have a9 := hqt.integrable one_le_two
    have j12 : Integrable (fun ω ↦ matVecMul (-(c.A (t : ℝ))ᵀ) (X t ω) +
        matVecMul (-(c.AHat (t : ℝ))ᵀ) (expectedProcess P X t)) P := a1.add a2
    have k12 : Integrable (fun ω ↦ matVecMul (w.Q (t : ℝ)) (Y t ω) +
        matVecMul (w.QHat (t : ℝ)) (expectedProcess P Y t)) P := a3.add a4
    have k3 : Integrable (fun ω ↦ matVecMul (w.Q (t : ℝ)) (Y t ω) +
        matVecMul (w.QHat (t : ℝ)) (expectedProcess P Y t) +
        matVecMul (w.S1 (t : ℝ)) (Z t ω)) P := k12.add a5
    have k4 : Integrable (fun ω ↦ matVecMul (w.Q (t : ℝ)) (Y t ω) +
        matVecMul (w.QHat (t : ℝ)) (expectedProcess P Y t) +
        matVecMul (w.S1 (t : ℝ)) (Z t ω) +
        matVecMul (w.S1Hat (t : ℝ)) (expectedProcess P Z t)) P := k3.add a6
    have k5 : Integrable (fun ω ↦ matVecMul (w.Q (t : ℝ)) (Y t ω) +
        matVecMul (w.QHat (t : ℝ)) (expectedProcess P Y t) +
        matVecMul (w.S1 (t : ℝ)) (Z t ω) +
        matVecMul (w.S1Hat (t : ℝ)) (expectedProcess P Z t) +
        matVecMul (w.S2 (t : ℝ)) (uStar t ω)) P := k4.add a7
    have k6 : Integrable (fun ω ↦ matVecMul (w.Q (t : ℝ)) (Y t ω) +
        matVecMul (w.QHat (t : ℝ)) (expectedProcess P Y t) +
        matVecMul (w.S1 (t : ℝ)) (Z t ω) +
        matVecMul (w.S1Hat (t : ℝ)) (expectedProcess P Z t) +
        matVecMul (w.S2 (t : ℝ)) (uStar t ω) +
        matVecMul (w.S2Hat (t : ℝ)) (expectedProcess P uStar t)) P := k5.add a8
    have k7 : Integrable (fun ω ↦ matVecMul (w.Q (t : ℝ)) (Y t ω) +
        matVecMul (w.QHat (t : ℝ)) (expectedProcess P Y t) +
        matVecMul (w.S1 (t : ℝ)) (Z t ω) +
        matVecMul (w.S1Hat (t : ℝ)) (expectedProcess P Z t) +
        matVecMul (w.S2 (t : ℝ)) (uStar t ω) +
        matVecMul (w.S2Hat (t : ℝ)) (expectedProcess P uStar t) + nh.q t ω) P := k6.add a9
    have hk7_neg : Integrable (fun ω ↦ -(matVecMul (w.Q (t : ℝ)) (Y t ω) +
        matVecMul (w.QHat (t : ℝ)) (expectedProcess P Y t) +
        matVecMul (w.S1 (t : ℝ)) (Z t ω) +
        matVecMul (w.S1Hat (t : ℝ)) (expectedProcess P Z t) +
        matVecMul (w.S2 (t : ℝ)) (uStar t ω) +
        matVecMul (w.S2Hat (t : ℝ)) (expectedProcess P uStar t) + nh.q t ω)) P := k7.neg
    have heq_f : (fun ω ↦ bX t ω) = fun ω ↦
        (matVecMul (-(c.A (t : ℝ))ᵀ) (X t ω) +
          matVecMul (-(c.AHat (t : ℝ))ᵀ) (expectedProcess P X t)) +
        -(matVecMul (w.Q (t : ℝ)) (Y t ω) +
          matVecMul (w.QHat (t : ℝ)) (expectedProcess P Y t) +
          matVecMul (w.S1 (t : ℝ)) (Z t ω) +
          matVecMul (w.S1Hat (t : ℝ)) (expectedProcess P Z t) +
          matVecMul (w.S2 (t : ℝ)) (uStar t ω) +
          matVecMul (w.S2Hat (t : ℝ)) (expectedProcess P uStar t) + nh.q t ω) := by
      funext ω; dsimp only [bX]; rw [meanFieldSDEDrift_apply, adjointInhomogDrift_apply]
    rw [expectedProcess_apply, heq_f, integral_add j12 hk7_neg, integral_add a1 a2, integral_neg,
      integral_add k6 a9, integral_add k5 a8, integral_add k4 a7, integral_add k3 a6,
      integral_add k12 a5, integral_add a3 a4, eM _ hXt, eM _ hYt, eM _ hZt, eM _ hut]
    simp only [integral_const, probReal_univ, one_smul, ← expectedProcess_apply,
      MeanFieldCoeffs.ATilde_apply, MeanFieldWeights.QTilde_apply, MeanFieldWeights.S1Tilde_apply,
      MeanFieldWeights.S2Tilde_apply, Matrix.transpose_add, neg_add, add_matVecMul,
      neg_matVecMul, Y, Z, uStar]
    abel
  have hb_target := memProgressiveL2_meanFieldBSDEDrift hc.1.1 hc.1.2.1 hc.1.2.2.2.2.1
    hc.1.2.2.2.2.2 (memProgressiveL2_stateBSDEInhomog hc hup) hYp hZp
  have hb_ae : Function.uncurry ((fun (t : ℝ≥0) (ω : Ω) ↦
        matVecMul (backwardRiccati1RHS c w (t : ℝ) (Υ (t : ℝ))) (X t ω - expectedProcess P X t) +
        matVecMul (Υ (t : ℝ)) ((bX - fun s (_ : Ω) ↦ expectedProcess P bX s) t ω)) +
        (fun (t : ℝ≥0) (ω : Ω) ↦
          matVecMul (backwardRiccati2RHS c w (t : ℝ) (Υ (t : ℝ)) (ΥTilde (t : ℝ)))
            (expectedProcess P X t) +
          matVecMul (ΥTilde (t : ℝ)) (expectedProcess P bX t)) +
        meanFieldBSDEDrift P (auxBSDEA c w Υ) (auxBSDEAHat c w Υ ΥTilde) (auxBSDEC c w Υ)
          (auxBSDECHat c w Υ ΥTilde) (auxBSDEInhomog P c w f nh Υ ΥTilde) η β) =ᵐ[(timeMeasure
        T).prod P]
      Function.uncurry (meanFieldBSDEDrift P c.A c.AHat c.C c.CHat (stateBSDEInhomog P c f uStar)
        Y Z) := by
    filter_upwards [ae_prod_le_of_timeMeasure P T,
      Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_of_ae_Icc' hsimp.2.2),
      Measure.quasiMeasurePreserving_fst.ae he_bX,
      Measure.quasiMeasurePreserving_fst.ae (expected_recoveredStateY Υ ΥTilde hηp hXp),
      Measure.quasiMeasurePreserving_fst.ae
        (expected_recoveredStateZ (c := c) hnh Υ ΥTilde hηp hβp hXp),
      Measure.quasiMeasurePreserving_fst.ae
        (expected_optimalControlOfAux (c := c) hnh Υ ΥTilde hηp hXp)]
      with p hpT ⟨hQ, hQT, _, _⟩ hebX heY heZ heu
    have hpt : (p.1 : ℝ) ∈ Icc (0 : ℝ) T := ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr hpT⟩
    have hQH : w.QHat (p.1 : ℝ) = 0 := by
      rw [eq_sub_of_add_eq' (MeanFieldWeights.QTilde_apply w (p.1 : ℝ)).symm, hQ, hQT, sub_self]
    have hAH : c.AHat (p.1 : ℝ) = c.ATilde (p.1 : ℝ) - c.A (p.1 : ℝ) :=
      eq_sub_of_add_eq' (MeanFieldCoeffs.ATilde_apply c (p.1 : ℝ)).symm
    have hBH : c.BHat (p.1 : ℝ) = c.BTilde (p.1 : ℝ) - c.B (p.1 : ℝ) :=
      eq_sub_of_add_eq' (MeanFieldCoeffs.BTilde_apply c (p.1 : ℝ)).symm
    have hCH : c.CHat (p.1 : ℝ) = c.CTilde (p.1 : ℝ) - c.C (p.1 : ℝ) :=
      eq_sub_of_add_eq' (MeanFieldCoeffs.CTilde_apply c (p.1 : ℝ)).symm
    have hS1H : w.S1Hat (p.1 : ℝ) = w.S1Tilde (p.1 : ℝ) - w.S1 (p.1 : ℝ) :=
      eq_sub_of_add_eq' (MeanFieldWeights.S1Tilde_apply w (p.1 : ℝ)).symm
    have hS2H : w.S2Hat (p.1 : ℝ) = w.S2Tilde (p.1 : ℝ) - w.S2 (p.1 : ℝ) :=
      eq_sub_of_add_eq' (MeanFieldWeights.S2Tilde_apply w (p.1 : ℝ)).symm
    have hΥs : (Υ (p.1 : ℝ))ᵀ = Υ (p.1 : ℝ) := (hsol1.2.1 (p.1 : ℝ) hpt).eq
    have hΥTs : (ΥTilde (p.1 : ℝ))ᵀ = ΥTilde (p.1 : ℝ) := (hsol2.2.1 (p.1 : ℝ) hpt).eq
    simp only [Function.uncurry, Pi.add_apply, Pi.sub_apply, auxBSDE_drift_apply]
    simp only [bX, meanFieldSDEDrift_apply, adjointInhomogDrift_apply, hebX,
      backwardRiccati1RHS_def, backwardRiccati2RHS_def, meanFieldBSDEDrift_apply,
      stateBSDEInhomog_apply, Y, Z, uStar, recoveredStateY, recoveredStateZ, optimalControlOfAux,
      hQ, hQT, hQH, heY, heZ, heu, hAH, hBH, hCH, hS1H, hS2H, Matrix.transpose_add,
      Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hΥs, hΥTs,
      zero_matVecMul, zero_add]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, add_matVecMul, sub_matVecMul,
      neg_matVecMul, matVecMul_add, matVecMul_sub, matVecMul_neg, matVecMul_zero,
      matVecMul_matVecMul, Matrix.mul_assoc]
    abel
  have hσ_ae : Function.uncurry ((fun (t : ℝ≥0) (ω : Ω) ↦
        matVecMul (Υ (t : ℝ)) ((σX - (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))) t ω) +
        matVecMul (ΥTilde (t : ℝ)) ((0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) t ω)) + β) =ᵐ[(
          timeMeasure T).prod P] Function.uncurry Z := by
    have hmul1 (A B : Matrix (Fin n) (Fin n) ℝ) (h : IsUnit (1 + A * B)) :
        (A * B) * (1 + A * B)⁻¹ = 1 - (1 + A * B)⁻¹ := by
      have h1 : (1 + A * B) * (1 + A * B)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)
      rw [Matrix.add_mul, Matrix.one_mul] at h1
      exact eq_sub_of_add_eq' h1
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_of_ae_Icc' hsimp.2.2),
      Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_of_ae_Icc' hsol1.2.2.2.1),
      Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_of_ae_Icc' hsol2.2.2.2.1),
      Measure.quasiMeasurePreserving_fst.ae (expected_recoveredStateY Υ ΥTilde hηp hXp),
      Measure.quasiMeasurePreserving_fst.ae
        (expected_recoveredStateZ (c := c) hnh Υ ΥTilde hηp hβp hXp),
      Measure.quasiMeasurePreserving_fst.ae
        (expected_optimalControlOfAux (c := c) hnh Υ ΥTilde hηp hXp)]
      with p ⟨_, _, hR12, hR12T⟩ hu1 hu2 heY heZ heu
    have hR12H : w.R12Hat (p.1 : ℝ) = 0 := by
      rw [eq_sub_of_add_eq' (MeanFieldWeights.R12Tilde_apply w (p.1 : ℝ)).symm,
        hR12, hR12T, sub_self]
    have hCH : c.CHat (p.1 : ℝ) = c.CTilde (p.1 : ℝ) - c.C (p.1 : ℝ) :=
      eq_sub_of_add_eq' (MeanFieldCoeffs.CTilde_apply c (p.1 : ℝ)).symm
    have hS1H : w.S1Hat (p.1 : ℝ) = w.S1Tilde (p.1 : ℝ) - w.S1 (p.1 : ℝ) :=
      eq_sub_of_add_eq' (MeanFieldWeights.S1Tilde_apply w (p.1 : ℝ)).symm
    have hR11H : w.R11Hat (p.1 : ℝ) = w.R11Tilde (p.1 : ℝ) - w.R11 (p.1 : ℝ) :=
      eq_sub_of_add_eq' (MeanFieldWeights.R11Tilde_apply w (p.1 : ℝ)).symm
    have hm1 := hmul1 (Υ (p.1 : ℝ)) (w.R11 (p.1 : ℝ)) hu1
    have hm2 := hmul1 (Υ (p.1 : ℝ)) (w.R11Tilde (p.1 : ℝ)) hu2
    simp only [Function.uncurry, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, sub_zero,
      matVecMul_zero, add_zero, σX, meanFieldSDEDiff_apply, adjointInhomogDiff_apply,
      hR12, hR12H, zero_matVecMul, heY, heZ, hCH, hS1H, hR11H, Matrix.transpose_sub,
      Z, Y, recoveredStateY, recoveredStateZ]
    simp only [Matrix.sub_mul, Matrix.mul_add,
      add_matVecMul, sub_matVecMul, neg_matVecMul, matVecMul_add, matVecMul_sub, matVecMul_neg,
      matVecMul_matVecMul, ← Matrix.mul_assoc, hm1, hm2]
    simp only [Matrix.one_mul, one_matVecMul, Matrix.mul_assoc]
    abel
  have hY_ito := hSum_ito.congr hSum_ito.memAtTimeL2_init .rfl hb_target hb_ae hZp hσ_ae
    hYp.1 (hSum_ito.memContinuousL2 hSW.ae_continuous).2.1 fun _ _ ↦ .rfl
  exact ⟨hY_ito.memContinuousL2 hSW.ae_continuous, hZp, hYT, _, hY_ito⟩

/-- **Hamiltonian FBSDE recovery (`Theorem 3.5`)**: combining `IsAuxBSDESol` and
`IsDecoupledAdjointSDESol` produces a solution `(X, recoveredStateY, recoveredStateZ)` of the
coupled Hamiltonian FBSDE `\eqref{eq: Hamiltonian}` at control `optimalControlOfAux`. -/
theorem isHamiltonianFBSDESol_of_aux (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ} {ζ : Ω → EuclideanSpace ℝ (Fin n)}
    {η β X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hc : IsAssumptionA1 ℱ P T c f)
    (hnh : IsAssumptionA2 ℱ P T w nh) (hsimp : IsSimplifiedWeights T w)
    (ha3 : IsAssumptionA3 hSW T c w) (hsol1 : IsBackwardRiccati1Sol T c w Υ)
    (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde)
    (hη : IsAuxBSDESol hSW.isFilteredPreBrownian T c w f nh Υ ΥTilde ζ η β)
    (hX : IsDecoupledAdjointSDESol hSW.isFilteredPreBrownian T c w nh Υ ΥTilde η β X) :
    IsHamiltonianFBSDESol hSW.isFilteredPreBrownian T c w f nh ζ
      (optimalControlOfAux P c w nh Υ ΥTilde η X) X (recoveredStateY P Υ ΥTilde η X)
      (recoveredStateZ P c w nh Υ ΥTilde η β X) := by
  have := hSW.isProbabilityMeasure
  exact ⟨isStateBSDESol_recoveredState hSW hc hnh hsimp ha3 hsol1 hsol2 hη hX,
   isAdjointSDESol_of_isDecoupledAdjointSDESol hSW hc.1 hnh hsimp ha3 hsol1 hsol2
     hη.1.memProgressiveL2 hη.2.1 hX⟩

/-- **Optimality of `\eqref{optimal control}` (`Theorem 3.5`,
`lines 1070–1179`)**: under Assumptions `A1`–`A3`, `\eqref{eq: simcoeff}`, and regular backward
Riccati solutions `(Υ, ΥTilde)`, the control `optimalControlOfAux` constructed from the auxiliary
BSDE `(η, β)` and decoupled adjoint SDE `X` is optimal for Problem `(BLQ)`. -/
theorem isOptimalControl_optimalControlOfAux (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ} {ζ : Ω → EuclideanSpace ℝ (Fin n)}
    {η β X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hc : IsAssumptionA1 ℱ P T c f)
    (hnh : IsAssumptionA2 ℱ P T w nh) (hsimp : IsSimplifiedWeights T w)
    (ha3 : IsAssumptionA3 hSW T c w) (hsol1 : IsBackwardRiccati1Sol T c w Υ)
    (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde) (hζ : MemAtTimeL2 ℱ P T ζ)
    (hη : IsAuxBSDESol hSW.isFilteredPreBrownian T c w f nh Υ ΥTilde ζ η β)
    (hX : IsDecoupledAdjointSDESol hSW.isFilteredPreBrownian T c w nh Υ ΥTilde η β X) :
    IsOptimalControl hSW T c w f nh ζ (optimalControlOfAux P c w nh Υ ΥTilde η X) := by
  have := hSW.isProbabilityMeasure
  have hR22 := isUniformlyPosDefOn_R22_of_isAssumptionA3 hSW hc.1 hnh.1 ha3
  have hR22T := isUniformlyPosDefOn_R22Tilde_of_isAssumptionA3 hSW hc.1 hnh.1 ha3
  have hu := memProgressiveL2_optimalControlOfAux hc.1 hnh hR22 hR22T hsol1 hsol2
    hη.1.memProgressiveL2 hX.1.memProgressiveL2
  have hconv : ∀ u, MemProgressiveL2 ℱ P T u → 0 ≤ homogCostFunctional hSW T c w 0 u := by
    obtain ⟨α, hα, hcoerc⟩ := ha3
    intro u hu'
    exact (mul_nonneg hα.le (expectedTimeEnergy_nonneg P T u)).trans (hcoerc u hu')
  exact isOptimalControl_of_hamiltonian_stationary hSW hc hnh hζ hu hconv
    (isHamiltonianFBSDESol_of_aux hSW hc hnh hsimp ha3 hsol1 hsol2 hη hX)
    (isStationaryCondition_optimalControlOfAux hSW hc.1 hnh hsimp ha3 hη.1.memProgressiveL2
      hX.1.memProgressiveL2)

end OptimalControl

end Papers.arxiv_2412_20650

end
