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

public import Papers.arxiv_2412_20650.OptimalValueDuality

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Explicit Value Function Formula `\eqref{eq: optimal cost fuctional}` (`Theorem 3.5`)

This module completes the proof of the explicit value function representation
`\eqref{eq: optimal cost fuctional}` (`lines 1098–1109`) and the combined main Theorem 3.5
(`\label{Th: no-feedback}`, `lines 1070–1179`) of Wencan Wang and Huanjun Zhang, *Indefinite linear
quadratic control of mean-field backward stochastic differential equation* (`arXiv:2412.20650v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_20650.valueFunction_eq_optimalValueFormula`,
- `Papers.arxiv_2412_20650.theorem_backward_optimalControl_and_valueFunction`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 3.3 (`\label{Th: no-feedback}`, `\eqref{eq: optimal cost fuctional}`,
    `lines 1070–1179`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section OptimalValue

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma integrable_add' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma integrable_sub' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x - g x) μ := hf.sub hg

private lemma integrable_inner_prod' {T : ℝ≥0} {k : ℕ}
    {U V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)} (hU : MemProgressiveL2 ℱ P T U)
    (hV : MemProgressiveL2 ℱ P T V) :
    Integrable (fun p : ℝ≥0 × Ω ↦ ⟪U p.1 p.2, V p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) := by
  simpa only [Function.uncurry] using hU.2.integrable_inner (𝕜 := ℝ) hV.2

private lemma integrable_inner_split_right [IsProbabilityMeasure P] {T : ℝ≥0} {k l : ℕ}
    {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin l)}
    {M₁ M₂ : ℝ → Matrix (Fin k) (Fin l) ℝ}
    (hU : MemProgressiveL2 ℱ P T U) (hV : MemProgressiveL2 ℱ P T V)
    (hM₁ : MemDetLinfty T M₁) (hM₂ : MemDetLinfty T M₂) :
    Integrable (fun p : ℝ≥0 × Ω ↦ ⟪U p.1 p.2,
      matVecMul (M₁ (p.1 : ℝ)) (V p.1 p.2 - expectedProcess P V p.1) +
      matVecMul (M₂ (p.1 : ℝ)) (expectedProcess P V p.1)⟫_ℝ) ((timeMeasure T).prod P) := by
  simpa only [Pi.add_apply, Pi.sub_apply] using
    integrable_inner_prod' hU
      (((hV.sub hV.expectedProcess).matVecMul hM₁).add (hV.expectedProcess.matVecMul hM₂))

private lemma integrable_inner_neg_split_right [IsProbabilityMeasure P] {T : ℝ≥0} {k l : ℕ}
    {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin l)}
    {M₁ M₂ : ℝ → Matrix (Fin k) (Fin l) ℝ}
    (hU : MemProgressiveL2 ℱ P T U) (hV : MemProgressiveL2 ℱ P T V)
    (hM₁ : MemDetLinfty T M₁) (hM₂ : MemDetLinfty T M₂) :
    Integrable (fun p : ℝ≥0 × Ω ↦ ⟪U p.1 p.2,
      -(matVecMul (M₁ (p.1 : ℝ)) (V p.1 p.2 - expectedProcess P V p.1) +
        matVecMul (M₂ (p.1 : ℝ)) (expectedProcess P V p.1))⟫_ℝ) ((timeMeasure T).prod P) := by
  simpa only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply] using
    integrable_inner_prod' hU
      (((hV.sub hV.expectedProcess).matVecMul hM₁).add (hV.expectedProcess.matVecMul hM₂)).neg

private lemma integrable_inner_split_left [IsProbabilityMeasure P] {T : ℝ≥0} {k l : ℕ}
    {M₁ M₂ : ℝ → Matrix (Fin k) (Fin l) ℝ}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin l)} {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)}
    (hM₁ : MemDetLinfty T M₁) (hM₂ : MemDetLinfty T M₂)
    (hV : MemProgressiveL2 ℱ P T V) (hU : MemProgressiveL2 ℱ P T U) :
    Integrable (fun p : ℝ≥0 × Ω ↦ ⟪matVecMul (M₁ (p.1 : ℝ))
        (V p.1 p.2 - expectedProcess P V p.1) +
      matVecMul (M₂ (p.1 : ℝ)) (expectedProcess P V p.1), U p.1 p.2⟫_ℝ)
      ((timeMeasure T).prod P) := by
  simpa only [Pi.add_apply, Pi.sub_apply] using
    integrable_inner_prod'
      (((hV.sub hV.expectedProcess).matVecMul hM₁).add (hV.expectedProcess.matVecMul hM₂)) hU

private lemma integral_X_part_eq_zero (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ} {ζ : Ω → EuclideanSpace ℝ (Fin n)}
    {η β X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hc : IsAssumptionA1 ℱ P T c f)
    (hnh : IsAssumptionA2 ℱ P T w nh) (hR22 : IsUniformlyPosDefOn T w.R22)
    (hR22T : IsUniformlyPosDefOn T w.R22Tilde) (hsol1 : IsBackwardRiccati1Sol T c w Υ)
    (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde)
    (hη : IsAuxBSDESol hSW.isFilteredPreBrownian T c w f nh Υ ΥTilde ζ η β)
    (hX : IsDecoupledAdjointSDESol hSW.isFilteredPreBrownian T c w nh Υ ΥTilde η β X) :
    let I1 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 + Υ t * w.R11 t)⁻¹
    let I2 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 + Υ t * w.R11Tilde t)⁻¹
    let M_ZX1 : ℝ → Matrix (Fin n) (Fin n) ℝ :=
      fun t ↦ I1 t * Υ t * ((c.C t)ᵀ + (w.S1 t)ᵀ * Υ t)
    let M_ZX2 : ℝ → Matrix (Fin n) (Fin n) ℝ :=
      fun t ↦ I2 t * Υ t * ((c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * ΥTilde t)
    let M_uX1 : ℝ → Matrix (Fin m) (Fin n) ℝ :=
      fun t ↦ (w.R22 t)⁻¹ * ((c.B t)ᵀ + (w.S2 t)ᵀ * Υ t)
    let M_uX2 : ℝ → Matrix (Fin m) (Fin n) ℝ :=
      fun t ↦ (w.R22Tilde t)⁻¹ * ((c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * ΥTilde t)
    let M_dA1 := decoupledAdjointA c w Υ
    let M_dA2 := decoupledAdjointATilde c w Υ ΥTilde
    let M_dC1 := decoupledAdjointC c w Υ
    let M_dC2 := decoupledAdjointCTilde c w Υ ΥTilde
    ∫ p, (⟪f p.1 p.2, X p.1 p.2⟫_ℝ -
        ⟪X p.1 p.2, meanFieldBSDEDrift P (auxBSDEA c w Υ) (auxBSDEAHat c w Υ ΥTilde)
          (auxBSDEC c w Υ) (auxBSDECHat c w Υ ΥTilde)
          (auxBSDEInhomog P c w f nh Υ ΥTilde) η β p.1 p.2⟫_ℝ +
      ⟪nh.q p.1 p.2, matVecMul (Υ (p.1 : ℝ)) (X p.1 p.2 - expectedProcess P X p.1) +
        matVecMul (ΥTilde (p.1 : ℝ)) (expectedProcess P X p.1)⟫_ℝ +
      ⟪nh.rho1 p.1 p.2, -(matVecMul (M_ZX1 (p.1 : ℝ)) (X p.1 p.2 - expectedProcess P X p.1) +
        matVecMul (M_ZX2 (p.1 : ℝ)) (expectedProcess P X p.1))⟫_ℝ +
      ⟪nh.rho2 p.1 p.2, -(matVecMul (M_uX1 (p.1 : ℝ)) (X p.1 p.2 - expectedProcess P X p.1) +
        matVecMul (M_uX2 (p.1 : ℝ)) (expectedProcess P X p.1))⟫_ℝ -
      ⟪matVecMul (M_dA1 (p.1 : ℝ)) (X p.1 p.2 - expectedProcess P X p.1) +
        matVecMul (M_dA2 (p.1 : ℝ)) (expectedProcess P X p.1), η p.1 p.2⟫_ℝ -
      ⟪matVecMul (M_dC1 (p.1 : ℝ)) (X p.1 p.2 - expectedProcess P X p.1) +
        matVecMul (M_dC2 (p.1 : ℝ)) (expectedProcess P X p.1), β p.1 p.2⟫_ℝ)
      ∂((timeMeasure T).prod P) = 0 := by
  have := hSW.isProbabilityMeasure
  intro I1 I2 M_ZX1 M_ZX2 M_uX1 M_uX2 M_dA1 M_dA2 M_dC1 M_dC2
  have hXp := hX.1.memProgressiveL2; have hηp := hη.1.memProgressiveL2; have hβp := hη.2.1
  have hΥ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  have hΥT := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol2.1.continuousOn)
  have hI1 : MemDetLinfty T I1 := hsol1.2.2.2.2.1
  have hI2 : MemDetLinfty T I2 := hsol2.2.2.2.2.1
  have hR22_i := hR22.memDetLinfty_inv hnh.1.memDetLinfty_R22
  have hR22T_i := hR22T.memDetLinfty_inv hnh.1.memDetLinfty_R22Tilde
  have hq := hnh.2.2.1; have hr1 := hnh.2.2.2.1; have hr2 := hnh.2.2.2.2
  let I1_sw : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 + w.R11 t * Υ t)⁻¹
  let I2_sw : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 + w.R11Tilde t * Υ t)⁻¹
  have h_inv_symm1 : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      (I1 (p.1 : ℝ) * Υ (p.1 : ℝ))ᵀ = I1 (p.1 : ℝ) * Υ (p.1 : ℝ) := by
    filter_upwards [ae_prod_le_of_timeMeasure P T,
      Measure.quasiMeasurePreserving_fst.ae
        (ae_timeMeasure_of_ae_Icc hnh.1.ae_isSymm_R11)] with p hpT hR
    exact (isSymm_inv_one_add_mul_mul (hsol1.2.1 _ ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr hpT⟩)
      hR).eq
  have h_inv_symm2 : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      (I2 (p.1 : ℝ) * Υ (p.1 : ℝ))ᵀ = I2 (p.1 : ℝ) * Υ (p.1 : ℝ) := by
    filter_upwards [ae_prod_le_of_timeMeasure P T,
      Measure.quasiMeasurePreserving_fst.ae
        (ae_timeMeasure_of_ae_Icc hnh.1.ae_isSymm_R11Tilde)] with p hpT hR
    exact (isSymm_inv_one_add_mul_mul (hsol1.2.1 _ ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr hpT⟩)
      hR).eq
  have h_inv_tr1 : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      (I1_sw (p.1 : ℝ))ᵀ = I1 (p.1 : ℝ) := by
    filter_upwards [ae_prod_le_of_timeMeasure P T,
      Measure.quasiMeasurePreserving_fst.ae
        (ae_timeMeasure_of_ae_Icc hnh.1.ae_isSymm_R11)] with p hpT hR
    exact inv_one_add_mul_transpose hR (hsol1.2.1 _ ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr hpT⟩)
  have h_inv_tr2 : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      (I2_sw (p.1 : ℝ))ᵀ = I2 (p.1 : ℝ) := by
    filter_upwards [ae_prod_le_of_timeMeasure P T,
      Measure.quasiMeasurePreserving_fst.ae
        (ae_timeMeasure_of_ae_Icc hnh.1.ae_isSymm_R11Tilde)] with p hpT hR
    exact inv_one_add_mul_transpose hR (hsol1.2.1 _ ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr hpT⟩)
  have h_R22_symm : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      ((w.R22 (p.1 : ℝ))⁻¹)ᵀ = (w.R22 (p.1 : ℝ))⁻¹ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_timeMeasure_of_ae_Icc hnh.1.ae_isSymm_R22)] with p hR
    rw [Matrix.transpose_nonsing_inv, hR.eq]
  have h_R22T_symm : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      ((w.R22Tilde (p.1 : ℝ))⁻¹)ᵀ = (w.R22Tilde (p.1 : ℝ))⁻¹ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_timeMeasure_of_ae_Icc hnh.1.ae_isSymm_R22Tilde)] with p hR
    rw [Matrix.transpose_nonsing_inv, hR.eq]
  obtain ⟨_, hη_ito⟩ := hη.2.2.2
  have hM_ZX1 : MemDetLinfty T M_ZX1 := (hI1.mul hΥ).mul
    (hc.1.2.2.2.2.1.transpose.add (hnh.1.memDetLinfty_S1.transpose.mul hΥ))
  have hM_ZX2 : MemDetLinfty T M_ZX2 := (hI2.mul hΥ).mul
    (hc.1.memDetLinfty_CTilde.transpose.add (hnh.1.memDetLinfty_S1Tilde.transpose.mul hΥT))
  have hM_uX1 : MemDetLinfty T M_uX1 :=
    hR22_i.mul (hc.1.2.2.1.transpose.add (hnh.1.memDetLinfty_S2.transpose.mul hΥ))
  have hM_uX2 : MemDetLinfty T M_uX2 := hR22T_i.mul
    (hc.1.memDetLinfty_BTilde.transpose.add (hnh.1.memDetLinfty_S2Tilde.transpose.mul hΥT))
  have hM_dA1 : MemDetLinfty T M_dA1 := memDetLinfty_decoupledAdjointA hc.1 hnh.1 hR22 hsol1
  have hM_dA2 : MemDetLinfty T M_dA2 :=
    memDetLinfty_decoupledAdjointATilde hc.1 hnh.1 hR22T hsol1 hsol2
  have hM_dC1 : MemDetLinfty T M_dC1 := memDetLinfty_decoupledAdjointC hc.1 hnh.1 hsol1
  have hM_dC2 : MemDetLinfty T M_dC2 := memDetLinfty_decoupledAdjointCTilde hc.1 hnh.1 hsol1 hsol2
  have h_flip_q :
      ∫ p, ⟪nh.q p.1 p.2, matVecMul (Υ (p.1 : ℝ)) (X p.1 p.2 - expectedProcess P X p.1) +
          matVecMul (ΥTilde (p.1 : ℝ)) (expectedProcess P X p.1)⟫_ℝ
          ∂((timeMeasure T).prod P) =
        ∫ p, ⟪X p.1 p.2, matVecMul (Υ (p.1 : ℝ)) (nh.q p.1 p.2 - expectedProcess P nh.q p.1) +
          matVecMul (ΥTilde (p.1 : ℝ)) (expectedProcess P nh.q p.1)⟫_ℝ
          ∂((timeMeasure T).prod P) := by
    rw [integral_prod_inner_det_split_right hΥ hΥT hq hXp]
    refine integral_congr_ae (ae_prod_le_of_timeMeasure P T |>.mono fun p hpT ↦ ?_)
    have hpt : (p.1 : ℝ) ∈ Icc (0 : ℝ) T := ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr hpT⟩
    dsimp only; rw [real_inner_comm, (hsol1.2.1 (p.1 : ℝ) hpt).eq, (hsol2.2.1 (p.1 : ℝ) hpt).eq]
  have h_flip_ZX :
      ∫ p, ⟪nh.rho1 p.1 p.2, -(matVecMul (M_ZX1 (p.1 : ℝ)) (X p.1 p.2 - expectedProcess P X p.1) +
          matVecMul (M_ZX2 (p.1 : ℝ)) (expectedProcess P X p.1))⟫_ℝ
          ∂((timeMeasure T).prod P) =
        ∫ p, ⟪X p.1 p.2, -(matVecMul (auxBSDEC c w Υ (p.1 : ℝ) * Υ (p.1 : ℝ))
            (nh.rho1 p.1 p.2 - expectedProcess P nh.rho1 p.1) +
          matVecMul (auxBSDECTilde c w Υ ΥTilde (p.1 : ℝ) * Υ (p.1 : ℝ))
            (expectedProcess P nh.rho1 p.1))⟫_ℝ ∂((timeMeasure T).prod P) := by
    simp_rw [inner_neg_right, integral_neg]
    rw [integral_prod_inner_det_split_right hM_ZX1 hM_ZX2 hr1 hXp]
    congr 1
    refine integral_congr_ae ((h_inv_symm1.and h_inv_symm2).mono fun p ⟨hs1, hs2⟩ ↦ ?_)
    dsimp only; rw [real_inner_comm]
    refine congrArg (⟪X p.1 p.2, ·⟫_ℝ) (congrArg₂ (· + ·) ?_ ?_)
    · dsimp only [M_ZX1]
      rw [Matrix.transpose_mul (I1 (p.1 : ℝ) * Υ (p.1 : ℝ)), hs1, auxBSDEC_apply, Matrix.mul_assoc]
    · dsimp only [M_ZX2]
      rw [Matrix.transpose_mul (I2 (p.1 : ℝ) * Υ (p.1 : ℝ)), hs2, auxBSDECTilde_apply,
        Matrix.mul_assoc]
  have h_flip_uX :
      ∫ p, ⟪nh.rho2 p.1 p.2, -(matVecMul (M_uX1 (p.1 : ℝ)) (X p.1 p.2 - expectedProcess P X p.1) +
          matVecMul (M_uX2 (p.1 : ℝ)) (expectedProcess P X p.1))⟫_ℝ
          ∂((timeMeasure T).prod P) =
        ∫ p, ⟪X p.1 p.2, -(matVecMul (((c.B (p.1 : ℝ))ᵀ + (w.S2 (p.1 : ℝ))ᵀ * Υ (p.1 : ℝ))ᵀ *
              (w.R22 (p.1 : ℝ))⁻¹) (nh.rho2 p.1 p.2 - expectedProcess P nh.rho2 p.1) +
          matVecMul (((c.BTilde (p.1 : ℝ))ᵀ + (w.S2Tilde (p.1 : ℝ))ᵀ * ΥTilde (p.1 : ℝ))ᵀ *
              (w.R22Tilde (p.1 : ℝ))⁻¹) (expectedProcess P nh.rho2 p.1))⟫_ℝ
          ∂((timeMeasure T).prod P) := by
    simp_rw [inner_neg_right, integral_neg]
    rw [integral_prod_inner_det_split_right hM_uX1 hM_uX2 hr2 hXp]
    congr 1
    refine integral_congr_ae ((h_R22_symm.and h_R22T_symm).mono fun p ⟨hs1, hs2⟩ ↦ ?_)
    dsimp only; rw [real_inner_comm]
    refine congrArg (⟪X p.1 p.2, ·⟫_ℝ) (congrArg₂ (· + ·) ?_ ?_)
    · dsimp only [M_uX1]; rw [Matrix.transpose_mul, hs1]
    · dsimp only [M_uX2]; rw [Matrix.transpose_mul, hs2]
  have h_flip_dA :
      ∫ p, ⟪matVecMul (M_dA1 (p.1 : ℝ)) (X p.1 p.2 - expectedProcess P X p.1) +
          matVecMul (M_dA2 (p.1 : ℝ)) (expectedProcess P X p.1), η p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod P) =
        ∫ p, ⟪X p.1 p.2, matVecMul ((M_dA1 (p.1 : ℝ))ᵀ) (η p.1 p.2 - expectedProcess P η p.1) +
          matVecMul ((M_dA2 (p.1 : ℝ))ᵀ) (expectedProcess P η p.1)⟫_ℝ
          ∂((timeMeasure T).prod P) :=
    integral_prod_inner_det_split_left hM_dA1 hM_dA2 hηp hXp
  have h_flip_dC :
      ∫ p, ⟪matVecMul (M_dC1 (p.1 : ℝ)) (X p.1 p.2 - expectedProcess P X p.1) +
          matVecMul (M_dC2 (p.1 : ℝ)) (expectedProcess P X p.1), β p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod P) =
        ∫ p, ⟪X p.1 p.2, matVecMul ((M_dC1 (p.1 : ℝ))ᵀ) (β p.1 p.2 - expectedProcess P β p.1) +
          matVecMul ((M_dC2 (p.1 : ℝ))ᵀ) (expectedProcess P β p.1)⟫_ℝ
          ∂((timeMeasure T).prod P) :=
    integral_prod_inner_det_split_left hM_dC1 hM_dC2 hβp hXp
  have hX_zero_aux :
      ∫ p, (⟪f p.1 p.2, X p.1 p.2⟫_ℝ -
          ⟪X p.1 p.2, meanFieldBSDEDrift P (auxBSDEA c w Υ) (auxBSDEAHat c w Υ ΥTilde)
            (auxBSDEC c w Υ) (auxBSDECHat c w Υ ΥTilde)
            (auxBSDEInhomog P c w f nh Υ ΥTilde) η β p.1 p.2⟫_ℝ +
        ⟪X p.1 p.2, matVecMul (Υ (p.1 : ℝ)) (nh.q p.1 p.2 - expectedProcess P nh.q p.1) +
          matVecMul (ΥTilde (p.1 : ℝ)) (expectedProcess P nh.q p.1)⟫_ℝ +
        ⟪X p.1 p.2, -(matVecMul (auxBSDEC c w Υ (p.1 : ℝ) * Υ (p.1 : ℝ))
            (nh.rho1 p.1 p.2 - expectedProcess P nh.rho1 p.1) +
          matVecMul (auxBSDECTilde c w Υ ΥTilde (p.1 : ℝ) * Υ (p.1 : ℝ))
            (expectedProcess P nh.rho1 p.1))⟫_ℝ +
        ⟪X p.1 p.2, -(matVecMul (((c.B (p.1 : ℝ))ᵀ + (w.S2 (p.1 : ℝ))ᵀ * Υ (p.1 : ℝ))ᵀ *
              (w.R22 (p.1 : ℝ))⁻¹) (nh.rho2 p.1 p.2 - expectedProcess P nh.rho2 p.1) +
          matVecMul (((c.BTilde (p.1 : ℝ))ᵀ + (w.S2Tilde (p.1 : ℝ))ᵀ * ΥTilde (p.1 : ℝ))ᵀ *
              (w.R22Tilde (p.1 : ℝ))⁻¹) (expectedProcess P nh.rho2 p.1))⟫_ℝ -
        ⟪X p.1 p.2, matVecMul ((M_dA1 (p.1 : ℝ))ᵀ) (η p.1 p.2 - expectedProcess P η p.1) +
          matVecMul ((M_dA2 (p.1 : ℝ))ᵀ) (expectedProcess P η p.1)⟫_ℝ -
        ⟪X p.1 p.2, matVecMul ((M_dC1 (p.1 : ℝ))ᵀ) (β p.1 p.2 - expectedProcess P β p.1) +
          matVecMul ((M_dC2 (p.1 : ℝ))ᵀ) (expectedProcess P β p.1)⟫_ℝ)
        ∂((timeMeasure T).prod P) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h_inv_symm1, h_inv_symm2, h_inv_tr1, h_inv_tr2, h_R22_symm, h_R22T_symm]
      with p hi1 hi2 ht1 ht2 hr1' hr2'
    rw [show ⟪f p.1 p.2, X p.1 p.2⟫_ℝ = ⟪X p.1 p.2, f p.1 p.2⟫_ℝ from real_inner_comm _ _,
      ← inner_sub_right, ← inner_add_right, ← inner_add_right, ← inner_add_right,
      ← inner_sub_right, ← inner_sub_right]
    have hkill : f p.1 p.2 - meanFieldBSDEDrift P (auxBSDEA c w Υ) (auxBSDEAHat c w Υ ΥTilde)
          (auxBSDEC c w Υ) (auxBSDECHat c w Υ ΥTilde)
          (auxBSDEInhomog P c w f nh Υ ΥTilde) η β p.1 p.2 +
        (matVecMul (Υ (p.1 : ℝ)) (nh.q p.1 p.2 - expectedProcess P nh.q p.1) +
          matVecMul (ΥTilde (p.1 : ℝ)) (expectedProcess P nh.q p.1)) +
        -(matVecMul (auxBSDEC c w Υ (p.1 : ℝ) * Υ (p.1 : ℝ))
            (nh.rho1 p.1 p.2 - expectedProcess P nh.rho1 p.1) +
          matVecMul (auxBSDECTilde c w Υ ΥTilde (p.1 : ℝ) * Υ (p.1 : ℝ))
            (expectedProcess P nh.rho1 p.1)) +
        -(matVecMul (((c.B (p.1 : ℝ))ᵀ + (w.S2 (p.1 : ℝ))ᵀ * Υ (p.1 : ℝ))ᵀ *
              (w.R22 (p.1 : ℝ))⁻¹) (nh.rho2 p.1 p.2 - expectedProcess P nh.rho2 p.1) +
          matVecMul (((c.BTilde (p.1 : ℝ))ᵀ + (w.S2Tilde (p.1 : ℝ))ᵀ * ΥTilde (p.1 : ℝ))ᵀ *
              (w.R22Tilde (p.1 : ℝ))⁻¹) (expectedProcess P nh.rho2 p.1)) -
        (matVecMul ((M_dA1 (p.1 : ℝ))ᵀ) (η p.1 p.2 - expectedProcess P η p.1) +
          matVecMul ((M_dA2 (p.1 : ℝ))ᵀ) (expectedProcess P η p.1)) -
        (matVecMul ((M_dC1 (p.1 : ℝ))ᵀ) (β p.1 p.2 - expectedProcess P β p.1) +
          matVecMul ((M_dC2 (p.1 : ℝ))ᵀ) (expectedProcess P β p.1)) = 0 := by
      have hi1' : (I1 (p.1 : ℝ) * Υ (p.1 : ℝ))ᵀ = I1 (p.1 : ℝ) * Υ (p.1 : ℝ) := hi1
      have hi2' : (I2 (p.1 : ℝ) * Υ (p.1 : ℝ))ᵀ = I2 (p.1 : ℝ) * Υ (p.1 : ℝ) := hi2
      have ht1' : (I1_sw (p.1 : ℝ))ᵀ = I1 (p.1 : ℝ) := ht1
      have ht2' : (I2_sw (p.1 : ℝ))ᵀ = I2 (p.1 : ℝ) := ht2
      have hm_dA1_eq : (M_dA1 (p.1 : ℝ))ᵀ = -(c.A (p.1 : ℝ) -
          ((c.C (p.1 : ℝ))ᵀ + (w.S1 (p.1 : ℝ))ᵀ * Υ (p.1 : ℝ))ᵀ *
            (I1 (p.1 : ℝ) * Υ (p.1 : ℝ)) * (w.S1 (p.1 : ℝ))ᵀ -
          ((c.B (p.1 : ℝ))ᵀ + (w.S2 (p.1 : ℝ))ᵀ * Υ (p.1 : ℝ))ᵀ *
            (w.R22 (p.1 : ℝ))⁻¹ * (w.S2 (p.1 : ℝ))ᵀ) := by
        dsimp only [M_dA1, I1] at hi1' ⊢
        simp only [decoupledAdjointA_apply, Matrix.transpose_neg, Matrix.transpose_sub,
          Matrix.transpose_mul, Matrix.transpose_transpose, hr1']
        rw [← Matrix.mul_assoc (Υ (p.1 : ℝ))ᵀ ((1 + Υ (p.1 : ℝ) * w.R11 (p.1 : ℝ))⁻¹ᵀ),
          ← Matrix.transpose_mul ((1 + Υ (p.1 : ℝ) * w.R11 (p.1 : ℝ))⁻¹) (Υ (p.1 : ℝ)), hi1',
          ← Matrix.mul_assoc ((c.C (p.1 : ℝ))ᵀ + (w.S1 (p.1 : ℝ))ᵀ * Υ (p.1 : ℝ))ᵀ,
          ← Matrix.mul_assoc ((c.B (p.1 : ℝ))ᵀ + (w.S2 (p.1 : ℝ))ᵀ * Υ (p.1 : ℝ))ᵀ]
      have hm_dA2_eq : (M_dA2 (p.1 : ℝ))ᵀ = -(c.ATilde (p.1 : ℝ) -
          ((c.CTilde (p.1 : ℝ))ᵀ + (w.S1Tilde (p.1 : ℝ))ᵀ * ΥTilde (p.1 : ℝ))ᵀ *
            (I2 (p.1 : ℝ) * Υ (p.1 : ℝ)) * (w.S1Tilde (p.1 : ℝ))ᵀ -
          ((c.BTilde (p.1 : ℝ))ᵀ + (w.S2Tilde (p.1 : ℝ))ᵀ * ΥTilde (p.1 : ℝ))ᵀ *
            (w.R22Tilde (p.1 : ℝ))⁻¹ * (w.S2Tilde (p.1 : ℝ))ᵀ) := by
        dsimp only [M_dA2, I2] at hi2' ⊢
        simp only [decoupledAdjointATilde_apply, Matrix.transpose_neg, Matrix.transpose_sub,
          Matrix.transpose_mul, Matrix.transpose_transpose, hr2']
        rw [← Matrix.mul_assoc (Υ (p.1 : ℝ))ᵀ ((1 + Υ (p.1 : ℝ) * w.R11Tilde (p.1 : ℝ))⁻¹ᵀ),
          ← Matrix.transpose_mul ((1 + Υ (p.1 : ℝ) * w.R11Tilde (p.1 : ℝ))⁻¹) (Υ (p.1 : ℝ)), hi2',
          ← Matrix.mul_assoc ((c.CTilde (p.1 : ℝ))ᵀ + (w.S1Tilde (p.1 : ℝ))ᵀ * ΥTilde (p.1 : ℝ))ᵀ,
          ← Matrix.mul_assoc ((c.BTilde (p.1 : ℝ))ᵀ + (w.S2Tilde (p.1 : ℝ))ᵀ * ΥTilde (p.1 : ℝ))ᵀ]
      have hm_dC1_eq : (M_dC1 (p.1 : ℝ))ᵀ =
          -(((c.C (p.1 : ℝ))ᵀ + (w.S1 (p.1 : ℝ))ᵀ * Υ (p.1 : ℝ))ᵀ * I1 (p.1 : ℝ)) := by
        dsimp only [M_dC1, I1, I1_sw] at ht1' ⊢
        simp only [decoupledAdjointC_apply, Matrix.transpose_neg, Matrix.transpose_mul, ht1']
      have hm_dC2_eq : (M_dC2 (p.1 : ℝ))ᵀ = -(((c.CTilde (p.1 : ℝ))ᵀ +
          (w.S1Tilde (p.1 : ℝ))ᵀ * ΥTilde (p.1 : ℝ))ᵀ * I2 (p.1 : ℝ)) := by
        dsimp only [M_dC2, I2, I2_sw] at ht2' ⊢
        simp only [decoupledAdjointCTilde_apply, Matrix.transpose_neg, Matrix.transpose_mul, ht2']
      rw [auxBSDE_drift_apply, hm_dA1_eq, hm_dA2_eq, hm_dC1_eq, hm_dC2_eq]
      dsimp only [I1, I2]
      simp only [auxBSDEC_apply, auxBSDECTilde_apply, neg_matVecMul, sub_matVecMul,
        matVecMul_sub, matVecMul_add, matVecMul_matVecMul, Matrix.mul_assoc]
      abel
    rw [hkill, inner_zero_right]; rfl
  have i_fX := integrable_inner_prod' hc.2 hXp
  have i_X_bη := integrable_inner_prod' hXp hη_ito.memProgressiveL2_drift
  have i_q_X := integrable_inner_split_right hq hXp hΥ hΥT
  have i_r1_ZX := integrable_inner_neg_split_right hr1 hXp hM_ZX1 hM_ZX2
  have i_r2_uX := integrable_inner_neg_split_right hr2 hXp hM_uX1 hM_uX2
  have i_dAX_η := integrable_inner_split_left hM_dA1 hM_dA2 hXp hηp
  have i_dCX_β := integrable_inner_split_left hM_dC1 hM_dC2 hXp hβp
  have j_q := integrable_inner_split_right hXp hq hΥ hΥT
  have j_r1 := integrable_inner_neg_split_right hXp hr1
    ((memDetLinfty_auxBSDEC hc.1 hnh.1 hsol1).mul hΥ)
    ((memDetLinfty_auxBSDECTilde hc.1 hnh.1 hsol2).mul hΥ)
  have j_r2 : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪X p.1 p.2,
      -(matVecMul (((c.B (p.1 : ℝ))ᵀ + (w.S2 (p.1 : ℝ))ᵀ * Υ (p.1 : ℝ))ᵀ *
          (w.R22 (p.1 : ℝ))⁻¹) (nh.rho2 p.1 p.2 - expectedProcess P nh.rho2 p.1) +
        matVecMul (((c.BTilde (p.1 : ℝ))ᵀ + (w.S2Tilde (p.1 : ℝ))ᵀ * ΥTilde (p.1 : ℝ))ᵀ *
          (w.R22Tilde (p.1 : ℝ))⁻¹) (expectedProcess P nh.rho2 p.1))⟫_ℝ)
      ((timeMeasure T).prod P) := by
    simpa only [Pi.add_apply] using integrable_inner_neg_split_right hXp hr2
      ((hc.1.2.2.1.transpose.add (hnh.1.memDetLinfty_S2.transpose.mul hΥ)).transpose.mul hR22_i)
      ((hc.1.memDetLinfty_BTilde.transpose.add
        (hnh.1.memDetLinfty_S2Tilde.transpose.mul hΥT)).transpose.mul hR22T_i)
  have j_dA := integrable_inner_split_right hXp hηp hM_dA1.transpose hM_dA2.transpose
  have j_dC := integrable_inner_split_right hXp hβp hM_dC1.transpose hM_dC2.transpose
  have s1 := integrable_sub' i_fX i_X_bη
  have s2 := integrable_add' s1 i_q_X
  have s3 := integrable_add' s2 i_r1_ZX
  have s4 := integrable_add' s3 i_r2_uX
  have s5 := integrable_sub' s4 i_dAX_η
  have t2 := integrable_add' s1 j_q
  have t3 := integrable_add' t2 j_r1
  have t4 := integrable_add' t3 j_r2
  have t5 := integrable_sub' t4 j_dA
  rw [integral_sub s5 i_dCX_β, integral_sub s4 i_dAX_η, integral_add s3 i_r2_uX,
    integral_add s2 i_r1_ZX, integral_add s1 i_q_X,
    h_flip_q, h_flip_ZX, h_flip_uX, h_flip_dA, h_flip_dC,
    ← integral_add s1 j_q, ← integral_add t2 j_r1, ← integral_add t3 j_r2,
    ← integral_sub t4 j_dA, ← integral_sub t5 j_dC]
  exact hX_zero_aux

private lemma integral_nonX_part_eq (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ} {ζ : Ω → EuclideanSpace ℝ (Fin n)}
    {η β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hnh : IsAssumptionA2 ℱ P T w nh)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hR22T : IsUniformlyPosDefOn T w.R22Tilde)
    (hsol1 : IsBackwardRiccati1Sol T c w Υ) (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde)
    (hη : IsAuxBSDESol hSW.isFilteredPreBrownian T c w f nh Υ ΥTilde ζ η β) :
    let I1 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 + Υ t * w.R11 t)⁻¹
    let I2 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 + Υ t * w.R11Tilde t)⁻¹
    let I1_sw : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 + w.R11 t * Υ t)⁻¹
    let I2_sw : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 + w.R11Tilde t * Υ t)⁻¹
    let M_Zη1 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ I1 t * (Υ t * (w.S1 t)ᵀ)
    let M_Zη2 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ I2 t * (Υ t * (w.S1Tilde t)ᵀ)
    let M_uη1 : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ (w.R22 t)⁻¹ * (w.S2 t)ᵀ
    let M_uη2 : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ (w.R22Tilde t)⁻¹ * (w.S2Tilde t)ᵀ
    let M_sR1 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ I1_sw t * w.R11 t
    let M_sR2 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ I2_sw t * w.R11Tilde t
    let M_sS1 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ I1_sw t * (w.S1 t)ᵀ
    let M_sS2 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ I2_sw t * (w.S1Tilde t)ᵀ
    ∫ p, (⟪nh.q p.1 p.2, η p.1 p.2⟫_ℝ +
      ⟪nh.rho1 p.1 p.2, -(matVecMul (M_Zη1 (p.1 : ℝ)) (η p.1 p.2 - expectedProcess P η p.1) +
        matVecMul (M_Zη2 (p.1 : ℝ)) (expectedProcess P η p.1))⟫_ℝ +
      ⟪nh.rho1 p.1 p.2, -(matVecMul (I1 (p.1 : ℝ) * Υ (p.1 : ℝ))
          (nh.rho1 p.1 p.2 - expectedProcess P nh.rho1 p.1) +
        matVecMul (I2 (p.1 : ℝ) * Υ (p.1 : ℝ)) (expectedProcess P nh.rho1 p.1) -
        (matVecMul (I1 (p.1 : ℝ)) (β p.1 p.2 - expectedProcess P β p.1) +
          matVecMul (I2 (p.1 : ℝ)) (expectedProcess P β p.1)))⟫_ℝ +
      ⟪nh.rho2 p.1 p.2, -(matVecMul (M_uη1 (p.1 : ℝ)) (η p.1 p.2 - expectedProcess P η p.1) +
        matVecMul (M_uη2 (p.1 : ℝ)) (expectedProcess P η p.1))⟫_ℝ +
      ⟪nh.rho2 p.1 p.2, -(matVecMul (w.R22 (p.1 : ℝ))⁻¹
          (nh.rho2 p.1 p.2 - expectedProcess P nh.rho2 p.1) +
        matVecMul (w.R22Tilde (p.1 : ℝ))⁻¹ (expectedProcess P nh.rho2 p.1))⟫_ℝ -
      ⟪decoupledAdjointDrift P w nh Υ η β p.1 p.2, η p.1 p.2⟫_ℝ +
      ⟪matVecMul (M_sS1 (p.1 : ℝ)) (η p.1 p.2 - expectedProcess P η p.1) +
        matVecMul (M_sS2 (p.1 : ℝ)) (expectedProcess P η p.1), β p.1 p.2⟫_ℝ +
      ⟪matVecMul (I1_sw (p.1 : ℝ)) (nh.rho1 p.1 p.2 - expectedProcess P nh.rho1 p.1) +
        matVecMul (I2_sw (p.1 : ℝ)) (expectedProcess P nh.rho1 p.1), β p.1 p.2⟫_ℝ +
      ⟪matVecMul (M_sR1 (p.1 : ℝ)) (β p.1 p.2 - expectedProcess P β p.1) +
        matVecMul (M_sR2 (p.1 : ℝ)) (expectedProcess P β p.1), β p.1 p.2⟫_ℝ)
      ∂((timeMeasure T).prod P) =
    2 * optimalValueFormula P T w nh Υ ΥTilde η β -
      ∫ ω, ⟪nh.g ω, 2 • η 0 ω - matVecMul (Υ 0) (nh.g ω - ∫ ω', nh.g ω' ∂P) -
        matVecMul (ΥTilde 0) (∫ ω', nh.g ω' ∂P)⟫_ℝ ∂P := by
  have := hSW.isProbabilityMeasure
  intro I1 I2 I1_sw I2_sw M_Zη1 M_Zη2 M_uη1 M_uη2 M_sR1 M_sR2 M_sS1 M_sS2
  have hηp := hη.1.memProgressiveL2; have hβp := hη.2.1
  have hΥ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  have hI1 : MemDetLinfty T I1 := hsol1.2.2.2.2.1
  have hI2 : MemDetLinfty T I2 := hsol2.2.2.2.2.1
  have hI1_sw : MemDetLinfty T I1_sw :=
    memDetLinfty_inv_one_add_mul_swap hΥ hnh.1.memDetLinfty_R11 hsol1.2.2.2.1 hI1
  have hI2_sw : MemDetLinfty T I2_sw :=
    memDetLinfty_inv_one_add_mul_swap hΥ hnh.1.memDetLinfty_R11Tilde hsol2.2.2.2.1 hI2
  have hR22_i := hR22.memDetLinfty_inv hnh.1.memDetLinfty_R22
  have hR22T_i := hR22T.memDetLinfty_inv hnh.1.memDetLinfty_R22Tilde
  have hq := hnh.2.2.1; have hr1 := hnh.2.2.2.1; have hr2 := hnh.2.2.2.2
  have h_inv_symm1 : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      (I1 (p.1 : ℝ) * Υ (p.1 : ℝ))ᵀ = I1 (p.1 : ℝ) * Υ (p.1 : ℝ) := by
    filter_upwards [ae_prod_le_of_timeMeasure P T,
      Measure.quasiMeasurePreserving_fst.ae
        (ae_timeMeasure_of_ae_Icc hnh.1.ae_isSymm_R11)] with p hpT hR
    exact (isSymm_inv_one_add_mul_mul (hsol1.2.1 _ ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr hpT⟩)
      hR).eq
  have h_inv_symm2 : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      (I2 (p.1 : ℝ) * Υ (p.1 : ℝ))ᵀ = I2 (p.1 : ℝ) * Υ (p.1 : ℝ) := by
    filter_upwards [ae_prod_le_of_timeMeasure P T,
      Measure.quasiMeasurePreserving_fst.ae
        (ae_timeMeasure_of_ae_Icc hnh.1.ae_isSymm_R11Tilde)] with p hpT hR
    exact (isSymm_inv_one_add_mul_mul (hsol1.2.1 _ ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr hpT⟩)
      hR).eq
  have h_inv_tr1 : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      (I1_sw (p.1 : ℝ))ᵀ = I1 (p.1 : ℝ) := by
    filter_upwards [ae_prod_le_of_timeMeasure P T,
      Measure.quasiMeasurePreserving_fst.ae
        (ae_timeMeasure_of_ae_Icc hnh.1.ae_isSymm_R11)] with p hpT hR
    exact inv_one_add_mul_transpose hR (hsol1.2.1 _ ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr hpT⟩)
  have h_inv_tr2 : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      (I2_sw (p.1 : ℝ))ᵀ = I2 (p.1 : ℝ) := by
    filter_upwards [ae_prod_le_of_timeMeasure P T,
      Measure.quasiMeasurePreserving_fst.ae
        (ae_timeMeasure_of_ae_Icc hnh.1.ae_isSymm_R11Tilde)] with p hpT hR
    exact inv_one_add_mul_transpose hR (hsol1.2.1 _ ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr hpT⟩)
  have h_R22_symm : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      ((w.R22 (p.1 : ℝ))⁻¹)ᵀ = (w.R22 (p.1 : ℝ))⁻¹ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_timeMeasure_of_ae_Icc hnh.1.ae_isSymm_R22)] with p hR
    rw [Matrix.transpose_nonsing_inv, hR.eq]
  have h_R22T_symm : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      ((w.R22Tilde (p.1 : ℝ))⁻¹)ᵀ = (w.R22Tilde (p.1 : ℝ))⁻¹ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_timeMeasure_of_ae_Icc hnh.1.ae_isSymm_R22Tilde)] with p hR
    rw [Matrix.transpose_nonsing_inv, hR.eq]
  have hM_Zη1 : MemDetLinfty T M_Zη1 := hI1.mul (hΥ.mul hnh.1.memDetLinfty_S1.transpose)
  have hM_Zη2 : MemDetLinfty T M_Zη2 := hI2.mul (hΥ.mul hnh.1.memDetLinfty_S1Tilde.transpose)
  have hM_uη1 : MemDetLinfty T M_uη1 := hR22_i.mul hnh.1.memDetLinfty_S2.transpose
  have hM_uη2 : MemDetLinfty T M_uη2 := hR22T_i.mul hnh.1.memDetLinfty_S2Tilde.transpose
  have hM_sR1 : MemDetLinfty T M_sR1 := hI1_sw.mul hnh.1.memDetLinfty_R11
  have hM_sR2 : MemDetLinfty T M_sR2 := hI2_sw.mul hnh.1.memDetLinfty_R11Tilde
  have hM_sS1 : MemDetLinfty T M_sS1 := hI1_sw.mul hnh.1.memDetLinfty_S1.transpose
  have hM_sS2 : MemDetLinfty T M_sS2 := hI2_sw.mul hnh.1.memDetLinfty_S1Tilde.transpose
  have h_flip_Zη :
      ∫ p, ⟪nh.rho1 p.1 p.2, -(matVecMul (M_Zη1 (p.1 : ℝ)) (η p.1 p.2 - expectedProcess P η p.1) +
          matVecMul (M_Zη2 (p.1 : ℝ)) (expectedProcess P η p.1))⟫_ℝ
          ∂((timeMeasure T).prod P) =
        ∫ p, ⟪η p.1 p.2, -(matVecMul (w.S1 (p.1 : ℝ) * I1 (p.1 : ℝ) * Υ (p.1 : ℝ))
            (nh.rho1 p.1 p.2 - expectedProcess P nh.rho1 p.1) +
          matVecMul (w.S1Tilde (p.1 : ℝ) * I2 (p.1 : ℝ) * Υ (p.1 : ℝ))
            (expectedProcess P nh.rho1 p.1))⟫_ℝ ∂((timeMeasure T).prod P) := by
    simp_rw [inner_neg_right, integral_neg]
    rw [integral_prod_inner_det_split_right hM_Zη1 hM_Zη2 hr1 hηp]
    congr 1
    refine integral_congr_ae ((h_inv_symm1.and h_inv_symm2).mono fun p ⟨hs1, hs2⟩ ↦ ?_)
    dsimp only; rw [real_inner_comm]
    refine congrArg (⟪η p.1 p.2, ·⟫_ℝ) (congrArg₂ (· + ·) ?_ ?_)
    · dsimp only [M_Zη1]
      rw [← Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose, hs1,
        Matrix.mul_assoc]
    · dsimp only [M_Zη2]
      rw [← Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose, hs2,
        Matrix.mul_assoc]
  have h_flip_uη :
      ∫ p, ⟪nh.rho2 p.1 p.2, -(matVecMul (M_uη1 (p.1 : ℝ)) (η p.1 p.2 - expectedProcess P η p.1) +
          matVecMul (M_uη2 (p.1 : ℝ)) (expectedProcess P η p.1))⟫_ℝ
          ∂((timeMeasure T).prod P) =
        ∫ p, ⟪η p.1 p.2, -(matVecMul (w.S2 (p.1 : ℝ) * (w.R22 (p.1 : ℝ))⁻¹)
            (nh.rho2 p.1 p.2 - expectedProcess P nh.rho2 p.1) +
          matVecMul (w.S2Tilde (p.1 : ℝ) * (w.R22Tilde (p.1 : ℝ))⁻¹)
            (expectedProcess P nh.rho2 p.1))⟫_ℝ ∂((timeMeasure T).prod P) := by
    simp_rw [inner_neg_right, integral_neg]
    rw [integral_prod_inner_det_split_right hM_uη1 hM_uη2 hr2 hηp]
    congr 1
    refine integral_congr_ae ((h_R22_symm.and h_R22T_symm).mono fun p ⟨hs1, hs2⟩ ↦ ?_)
    dsimp only; rw [real_inner_comm]
    refine congrArg (⟪η p.1 p.2, ·⟫_ℝ) (congrArg₂ (· + ·) ?_ ?_)
    · dsimp only [M_uη1]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, hs1]
    · dsimp only [M_uη2]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, hs2]
  have h_flip_sS :
      ∫ p, ⟪matVecMul (M_sS1 (p.1 : ℝ)) (η p.1 p.2 - expectedProcess P η p.1) +
          matVecMul (M_sS2 (p.1 : ℝ)) (expectedProcess P η p.1), β p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod P) =
        ∫ p, ⟪η p.1 p.2, matVecMul (w.S1 (p.1 : ℝ) * I1 (p.1 : ℝ))
            (β p.1 p.2 - expectedProcess P β p.1) +
          matVecMul (w.S1Tilde (p.1 : ℝ) * I2 (p.1 : ℝ)) (expectedProcess P β p.1)⟫_ℝ
          ∂((timeMeasure T).prod P) := by
    rw [integral_prod_inner_det_split_left hM_sS1 hM_sS2 hβp hηp]
    refine integral_congr_ae ((h_inv_tr1.and h_inv_tr2).mono fun p ⟨ht1, ht2⟩ ↦ ?_)
    dsimp only
    refine congrArg (⟪η p.1 p.2, ·⟫_ℝ) (congrArg₂ (· + ·) ?_ ?_)
    · dsimp only [M_sS1]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, ht1]
    · dsimp only [M_sS2]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, ht2]
  have h_flip_sr1 :
      ∫ p, ⟪matVecMul (I1_sw (p.1 : ℝ)) (nh.rho1 p.1 p.2 - expectedProcess P nh.rho1 p.1) +
          matVecMul (I2_sw (p.1 : ℝ)) (expectedProcess P nh.rho1 p.1), β p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod P) =
        ∫ p, ⟪nh.rho1 p.1 p.2, matVecMul (I1 (p.1 : ℝ)) (β p.1 p.2 - expectedProcess P β p.1) +
          matVecMul (I2 (p.1 : ℝ)) (expectedProcess P β p.1)⟫_ℝ ∂((timeMeasure T).prod P) := by
    rw [integral_prod_inner_det_split_left hI1_sw hI2_sw hβp hr1]
    refine integral_congr_ae ((h_inv_tr1.and h_inv_tr2).mono fun p ⟨ht1, ht2⟩ ↦ ?_)
    dsimp only; rw [ht1, ht2]
  have hm_Znr := ((hr1.sub hr1.expectedProcess).matVecMul (hI1.mul hΥ)).add
    (hr1.expectedProcess.matVecMul (hI2.mul hΥ))
  have hm_Znb := ((hβp.sub hβp.expectedProcess).matVecMul hI1).add
    (hβp.expectedProcess.matVecMul hI2)
  have i_q_η := integrable_inner_prod' hq hηp
  have i_r1_Zη := integrable_inner_neg_split_right hr1 hηp hM_Zη1 hM_Zη2
  have i_r1_Zrb : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪nh.rho1 p.1 p.2,
      -(matVecMul (I1 (p.1 : ℝ) * Υ (p.1 : ℝ)) (nh.rho1 p.1 p.2 - expectedProcess P nh.rho1 p.1) +
        matVecMul (I2 (p.1 : ℝ) * Υ (p.1 : ℝ)) (expectedProcess P nh.rho1 p.1) -
        (matVecMul (I1 (p.1 : ℝ)) (β p.1 p.2 - expectedProcess P β p.1) +
          matVecMul (I2 (p.1 : ℝ)) (expectedProcess P β p.1)))⟫_ℝ) ((timeMeasure T).prod P) := by
    simpa only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply] using
      integrable_inner_prod' hr1 (hm_Znr.sub hm_Znb).neg
  have i_r2_uη := integrable_inner_neg_split_right hr2 hηp hM_uη1 hM_uη2
  have i_r2_ur := integrable_inner_neg_split_right hr2 hr2 hR22_i hR22T_i
  have i_dAdr_η := integrable_inner_prod'
    (memProgressiveL2_decoupledAdjointDrift hnh hR22 hR22T hsol1 hsol2 hηp hβp) hηp
  have i_sS_β := integrable_inner_split_left hM_sS1 hM_sS2 hηp hβp
  have i_sr1_β := integrable_inner_split_left hI1_sw hI2_sw hr1 hβp
  have i_sR_β := integrable_inner_split_left hM_sR1 hM_sR2 hβp hβp
  have k_Zη := integrable_inner_neg_split_right hηp hr1
    ((hnh.1.memDetLinfty_S1.mul hI1).mul hΥ) ((hnh.1.memDetLinfty_S1Tilde.mul hI2).mul hΥ)
  have k_uη := integrable_inner_neg_split_right hηp hr2
    (hnh.1.memDetLinfty_S2.mul hR22_i) (hnh.1.memDetLinfty_S2Tilde.mul hR22T_i)
  have k_sS := integrable_inner_split_right hηp hβp
    (hnh.1.memDetLinfty_S1.mul hI1) (hnh.1.memDetLinfty_S1Tilde.mul hI2)
  have k_sr1 := integrable_inner_split_right hr1 hβp hI1 hI2
  have p1 := integrable_add' i_q_η i_r1_Zη
  have p2 := integrable_add' p1 i_r1_Zrb
  have p3 := integrable_add' p2 i_r2_uη
  have p4 := integrable_add' p3 i_r2_ur
  have p5 := integrable_sub' p4 i_dAdr_η
  have p6 := integrable_add' p5 i_sS_β
  have p7 := integrable_add' p6 i_sr1_β
  have q1 := integrable_add' i_q_η k_Zη
  have q2 := integrable_add' q1 i_r1_Zrb
  have q3 := integrable_add' q2 k_uη
  have q4 := integrable_add' q3 i_r2_ur
  have q5 := integrable_sub' q4 i_dAdr_η
  have q6 := integrable_add' q5 k_sS
  have q7 := integrable_add' q6 k_sr1
  rw [integral_add p7 i_sR_β, integral_add p6 i_sr1_β, integral_add p5 i_sS_β,
    integral_sub p4 i_dAdr_η, integral_add p3 i_r2_ur, integral_add p2 i_r2_uη,
    integral_add p1 i_r1_Zrb, integral_add i_q_η i_r1_Zη,
    h_flip_Zη, h_flip_uη, h_flip_sS, h_flip_sr1,
    ← integral_add i_q_η k_Zη, ← integral_add q1 i_r1_Zrb, ← integral_add q2 k_uη,
    ← integral_add q3 i_r2_ur, ← integral_sub q4 i_dAdr_η, ← integral_add q5 k_sS,
    ← integral_add q6 k_sr1, ← integral_add q7 i_sR_β]
  have h_half (a b : ℝ) : 2 * ((1 / 2 : ℝ) * (a + b)) - a = b := by ring
  rw [optimalValueFormula_def, h_half]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only [M_sR1, M_sR2, I1, I2, I1_sw, I2_sw]
  simp only [decoupledAdjointDrift_apply, add_matVecMul,
    matVecMul_add, matVecMul_sub, matVecMul_matVecMul, Matrix.mul_assoc,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_neg_right,
    real_inner_comm (matVecMul _ _) (β p.1 p.2),
    real_inner_comm (matVecMul _ _) (η p.1 p.2),
    real_inner_comm (nh.q p.1 p.2) (η p.1 p.2)]
  ring

private lemma integral_X_eta_terminal_eq (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ} {ζ : Ω → EuclideanSpace ℝ (Fin n)}
    {η β X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hc : IsAssumptionA1 ℱ P T c f)
    (hnh : IsAssumptionA2 ℱ P T w nh) (ha3 : IsAssumptionA3 hSW T c w)
    (hsol1 : IsBackwardRiccati1Sol T c w Υ) (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde)
    (hη : IsAuxBSDESol hSW.isFilteredPreBrownian T c w f nh Υ ΥTilde ζ η β)
    (hX : IsDecoupledAdjointSDESol hSW.isFilteredPreBrownian T c w nh Υ ΥTilde η β X) :
    let Y := recoveredStateY P Υ ΥTilde η X
    let Z := recoveredStateZ P c w nh Υ ΥTilde η β X
    let uStar := optimalControlOfAux P c w nh Υ ΥTilde η X
    ∫ ω, ⟪nh.g ω, Y 0 ω⟫_ℝ ∂P - ∫ ω, ⟪X T ω, Y T ω⟫_ℝ ∂P +
        ∫ p, (⟪f p.1 p.2, X p.1 p.2⟫_ℝ + ⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ +
          ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ + ⟪nh.rho2 p.1 p.2, uStar p.1 p.2⟫_ℝ)
          ∂((timeMeasure T).prod P) =
      2 * optimalValueFormula P T w nh Υ ΥTilde η β := by
  have := hSW.isProbabilityMeasure
  intro Y Z uStar
  have hR22 := isUniformlyPosDefOn_R22_of_isAssumptionA3 hSW hc.1 hnh.1 ha3
  have hR22T := isUniformlyPosDefOn_R22Tilde_of_isAssumptionA3 hSW hc.1 hnh.1 ha3
  have hXp := hX.1.memProgressiveL2; have hηp := hη.1.memProgressiveL2; have hβp := hη.2.1
  have hΥ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  have hΥT := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol2.1.continuousOn)
  let I1 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 + Υ t * w.R11 t)⁻¹
  let I2 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 + Υ t * w.R11Tilde t)⁻¹
  let I1_sw : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 + w.R11 t * Υ t)⁻¹
  let I2_sw : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 + w.R11Tilde t * Υ t)⁻¹
  have hI1 : MemDetLinfty T I1 := hsol1.2.2.2.2.1
  have hI2 : MemDetLinfty T I2 := hsol2.2.2.2.2.1
  have hI1_sw : MemDetLinfty T I1_sw :=
    memDetLinfty_inv_one_add_mul_swap hΥ hnh.1.memDetLinfty_R11 hsol1.2.2.2.1 hI1
  have hI2_sw : MemDetLinfty T I2_sw :=
    memDetLinfty_inv_one_add_mul_swap hΥ hnh.1.memDetLinfty_R11Tilde hsol2.2.2.2.1 hI2
  have hR22_i := hR22.memDetLinfty_inv hnh.1.memDetLinfty_R22
  have hR22T_i := hR22T.memDetLinfty_inv hnh.1.memDetLinfty_R22Tilde
  have hq := hnh.2.2.1; have hr1 := hnh.2.2.2.1; have hr2 := hnh.2.2.2.2
  obtain ⟨η₀, hη_ito⟩ := hη.2.2.2
  have hIto := hX.2.integral_inner_eq hSW.ae_continuous hη_ito le_rfl
  have hXT_eq : ∫ ω, ⟪X T ω, Y T ω⟫_ℝ ∂P = ∫ ω, ⟪X T ω, η T ω⟫_ℝ ∂P := by
    refine integral_congr_ae (hη.2.2.1.mono fun ω _ ↦ ?_)
    dsimp only [Y]; rw [recoveredStateY_apply]
    rw [hsol1.2.2.1, hsol2.2.2.1, zero_matVecMul, zero_matVecMul, zero_add, zero_add]
  have hbd0 : ∫ ω, ⟪nh.g ω, Y 0 ω⟫_ℝ ∂P - ∫ ω, ⟪-nh.g ω, η₀ ω⟫_ℝ ∂P =
      ∫ ω, ⟪nh.g ω, 2 • η 0 ω - matVecMul (Υ 0) (nh.g ω - ∫ ω', nh.g ω' ∂P) -
        matVecMul (ΥTilde 0) (∫ ω', nh.g ω' ∂P)⟫_ℝ ∂P := by
    have hX0_ae := hX.2.zero_ae_eq hSW.ae_continuous
    have hη0_ae := hη_ito.zero_ae_eq hSW.ae_continuous
    have hEX0 : expectedProcess P X 0 = -(∫ ω', nh.g ω' ∂P) := by
      rw [expectedProcess_apply, integral_congr_ae hX0_ae, integral_neg]
    have hg0 := hnh.2.1; have hη0 := hη.1.memAtTimeL2 zero_le
    have hg_sub : MemAtTimeL2 ℱ P 0 (fun ω ↦ nh.g ω - ∫ ω', nh.g ω' ∂P) :=
      hg0.sub (memAtTimeL2_const ℱ P 0 _)
    have hY0_m : MemAtTimeL2 ℱ P 0 (fun ω ↦
        -matVecMul (Υ 0) (nh.g ω - ∫ ω', nh.g ω' ∂P) -
          matVecMul (ΥTilde 0) (∫ ω', nh.g ω' ∂P) + η 0 ω) :=
      ((hg_sub.matVecMul (Υ 0)).neg.sub (memAtTimeL2_const ℱ P 0 _)).add hη0
    have hY0_eq : Y 0 =ᵐ[P] fun ω ↦ -matVecMul (Υ 0) (nh.g ω - ∫ ω', nh.g ω' ∂P) -
        matVecMul (ΥTilde 0) (∫ ω', nh.g ω' ∂P) + η 0 ω :=
      hX0_ae.mono fun ω hω ↦ by
        dsimp only [Y]; rw [recoveredStateY_apply, hω, hEX0]
        change matVecMul (Υ 0) (-nh.g ω - -(∫ ω', nh.g ω' ∂P)) +
          matVecMul (ΥTilde 0) (-(∫ ω', nh.g ω' ∂P)) + η 0 ω = _
        rw [show (-nh.g ω - -(∫ ω', nh.g ω' ∂P)) = -(nh.g ω - ∫ ω', nh.g ω' ∂P) by abel,
          matVecMul_neg, matVecMul_neg]
        abel
    have igY : Integrable (fun ω ↦ ⟪nh.g ω, Y 0 ω⟫_ℝ) P :=
      (hg0.2.integrable_inner (𝕜 := ℝ) hY0_m.2).congr
        (hY0_eq.symm.mono fun ω h ↦ by
          change ⟪nh.g ω, _⟫_ℝ = ⟪nh.g ω, Y 0 ω⟫_ℝ
          exact congrArg (⟪nh.g ω, ·⟫_ℝ) h)
    have igη : Integrable (fun ω ↦ ⟪nh.g ω, η 0 ω⟫_ℝ) P :=
      hg0.2.integrable_inner (𝕜 := ℝ) hη0.2
    have h1 : ∫ ω, ⟪-nh.g ω, η₀ ω⟫_ℝ ∂P = -(∫ ω, ⟪nh.g ω, η 0 ω⟫_ℝ ∂P) := by
      rw [integral_congr_ae (hη0_ae.mono fun ω hω ↦ by rw [← hω, inner_neg_left]),
        integral_neg]
    rw [h1, sub_neg_eq_add, ← integral_add igY igη]
    refine integral_congr_ae (hY0_eq.mono fun ω hω ↦ ?_)
    dsimp only; rw [hω, ← inner_add_right]; congr 1
    simp only [two_smul]; abel
  let M_ZX1 : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ I1 t * Υ t * ((c.C t)ᵀ + (w.S1 t)ᵀ * Υ t)
  let M_ZX2 : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ I2 t * Υ t * ((c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * ΥTilde t)
  let M_Zη1 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ I1 t * (Υ t * (w.S1 t)ᵀ)
  let M_Zη2 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ I2 t * (Υ t * (w.S1Tilde t)ᵀ)
  let M_uX1 : ℝ → Matrix (Fin m) (Fin n) ℝ :=
    fun t ↦ (w.R22 t)⁻¹ * ((c.B t)ᵀ + (w.S2 t)ᵀ * Υ t)
  let M_uX2 : ℝ → Matrix (Fin m) (Fin n) ℝ :=
    fun t ↦ (w.R22Tilde t)⁻¹ * ((c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * ΥTilde t)
  let M_uη1 : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ (w.R22 t)⁻¹ * (w.S2 t)ᵀ
  let M_uη2 : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ (w.R22Tilde t)⁻¹ * (w.S2Tilde t)ᵀ
  let M_dA1 := decoupledAdjointA c w Υ
  let M_dA2 := decoupledAdjointATilde c w Υ ΥTilde
  let M_dC1 := decoupledAdjointC c w Υ
  let M_dC2 := decoupledAdjointCTilde c w Υ ΥTilde
  let M_sR1 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ I1_sw t * w.R11 t
  let M_sR2 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ I2_sw t * w.R11Tilde t
  let M_sS1 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ I1_sw t * (w.S1 t)ᵀ
  let M_sS2 : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ I2_sw t * (w.S1Tilde t)ᵀ
  have hM_ZX1 : MemDetLinfty T M_ZX1 := (hI1.mul hΥ).mul
    (hc.1.2.2.2.2.1.transpose.add (hnh.1.memDetLinfty_S1.transpose.mul hΥ))
  have hM_ZX2 : MemDetLinfty T M_ZX2 := (hI2.mul hΥ).mul
    (hc.1.memDetLinfty_CTilde.transpose.add (hnh.1.memDetLinfty_S1Tilde.transpose.mul hΥT))
  have hM_Zη1 : MemDetLinfty T M_Zη1 := hI1.mul (hΥ.mul hnh.1.memDetLinfty_S1.transpose)
  have hM_Zη2 : MemDetLinfty T M_Zη2 := hI2.mul (hΥ.mul hnh.1.memDetLinfty_S1Tilde.transpose)
  have hM_uX1 : MemDetLinfty T M_uX1 :=
    hR22_i.mul (hc.1.2.2.1.transpose.add (hnh.1.memDetLinfty_S2.transpose.mul hΥ))
  have hM_uX2 : MemDetLinfty T M_uX2 := hR22T_i.mul
    (hc.1.memDetLinfty_BTilde.transpose.add (hnh.1.memDetLinfty_S2Tilde.transpose.mul hΥT))
  have hM_uη1 : MemDetLinfty T M_uη1 := hR22_i.mul hnh.1.memDetLinfty_S2.transpose
  have hM_uη2 : MemDetLinfty T M_uη2 := hR22T_i.mul hnh.1.memDetLinfty_S2Tilde.transpose
  have hM_dA1 : MemDetLinfty T M_dA1 := memDetLinfty_decoupledAdjointA hc.1 hnh.1 hR22 hsol1
  have hM_dA2 : MemDetLinfty T M_dA2 :=
    memDetLinfty_decoupledAdjointATilde hc.1 hnh.1 hR22T hsol1 hsol2
  have hM_dC1 : MemDetLinfty T M_dC1 := memDetLinfty_decoupledAdjointC hc.1 hnh.1 hsol1
  have hM_dC2 : MemDetLinfty T M_dC2 := memDetLinfty_decoupledAdjointCTilde hc.1 hnh.1 hsol1 hsol2
  have hM_sR1 : MemDetLinfty T M_sR1 := hI1_sw.mul hnh.1.memDetLinfty_R11
  have hM_sR2 : MemDetLinfty T M_sR2 := hI2_sw.mul hnh.1.memDetLinfty_R11Tilde
  have hM_sS1 : MemDetLinfty T M_sS1 := hI1_sw.mul hnh.1.memDetLinfty_S1.transpose
  have hM_sS2 : MemDetLinfty T M_sS2 := hI2_sw.mul hnh.1.memDetLinfty_S1Tilde.transpose
  have hm_Znr := ((hr1.sub hr1.expectedProcess).matVecMul (hI1.mul hΥ)).add
    (hr1.expectedProcess.matVecMul (hI2.mul hΥ))
  have hm_Znb := ((hβp.sub hβp.expectedProcess).matVecMul hI1).add
    (hβp.expectedProcess.matVecMul hI2)
  have i_fX := integrable_inner_prod' hc.2 hXp
  have i_X_bη := integrable_inner_prod' hXp hη_ito.memProgressiveL2_drift
  have i_q_X := integrable_inner_split_right hq hXp hΥ hΥT
  have i_r1_ZX := integrable_inner_neg_split_right hr1 hXp hM_ZX1 hM_ZX2
  have i_r2_uX := integrable_inner_neg_split_right hr2 hXp hM_uX1 hM_uX2
  have i_dAX_η := integrable_inner_split_left hM_dA1 hM_dA2 hXp hηp
  have i_dCX_β := integrable_inner_split_left hM_dC1 hM_dC2 hXp hβp
  have i_q_η := integrable_inner_prod' hq hηp
  have i_r1_Zη := integrable_inner_neg_split_right hr1 hηp hM_Zη1 hM_Zη2
  have i_r1_Zrb : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪nh.rho1 p.1 p.2,
      -(matVecMul (I1 (p.1 : ℝ) * Υ (p.1 : ℝ)) (nh.rho1 p.1 p.2 - expectedProcess P nh.rho1 p.1) +
        matVecMul (I2 (p.1 : ℝ) * Υ (p.1 : ℝ)) (expectedProcess P nh.rho1 p.1) -
        (matVecMul (I1 (p.1 : ℝ)) (β p.1 p.2 - expectedProcess P β p.1) +
          matVecMul (I2 (p.1 : ℝ)) (expectedProcess P β p.1)))⟫_ℝ) ((timeMeasure T).prod P) := by
    simpa only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply] using
      integrable_inner_prod' hr1 (hm_Znr.sub hm_Znb).neg
  have i_r2_uη := integrable_inner_neg_split_right hr2 hηp hM_uη1 hM_uη2
  have i_r2_ur := integrable_inner_neg_split_right hr2 hr2 hR22_i hR22T_i
  have i_dAdr_η := integrable_inner_prod'
    (memProgressiveL2_decoupledAdjointDrift hnh hR22 hR22T hsol1 hsol2 hηp hβp) hηp
  have i_sS_β := integrable_inner_split_left hM_sS1 hM_sS2 hηp hβp
  have i_sr1_β := integrable_inner_split_left hI1_sw hI2_sw hr1 hβp
  have i_sR_β := integrable_inner_split_left hM_sR1 hM_sR2 hβp hβp
  have hsplit_full :
      ∫ p, (⟪f p.1 p.2, X p.1 p.2⟫_ℝ + ⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ +
          ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ + ⟪nh.rho2 p.1 p.2, uStar p.1 p.2⟫_ℝ -
          (⟪X p.1 p.2, meanFieldBSDEDrift P (auxBSDEA c w Υ) (auxBSDEAHat c w Υ ΥTilde)
              (auxBSDEC c w Υ) (auxBSDECHat c w Υ ΥTilde)
              (auxBSDEInhomog P c w f nh Υ ΥTilde) η β p.1 p.2⟫_ℝ +
            ⟪meanFieldSDEDrift P (decoupledAdjointA c w Υ) (decoupledAdjointAHat c w Υ ΥTilde)
              (decoupledAdjointDrift P w nh Υ η β) X p.1 p.2, η p.1 p.2⟫_ℝ +
            ⟪meanFieldSDEDiff P (decoupledAdjointC c w Υ) (decoupledAdjointCHat c w Υ ΥTilde)
              (decoupledAdjointDiff P w nh Υ η β) X p.1 p.2, β p.1 p.2⟫_ℝ))
          ∂((timeMeasure T).prod P) =
        ∫ p, (⟪f p.1 p.2, X p.1 p.2⟫_ℝ -
            ⟪X p.1 p.2, meanFieldBSDEDrift P (auxBSDEA c w Υ) (auxBSDEAHat c w Υ ΥTilde)
              (auxBSDEC c w Υ) (auxBSDECHat c w Υ ΥTilde)
              (auxBSDEInhomog P c w f nh Υ ΥTilde) η β p.1 p.2⟫_ℝ +
          ⟪nh.q p.1 p.2, matVecMul (Υ (p.1 : ℝ)) (X p.1 p.2 - expectedProcess P X p.1) +
            matVecMul (ΥTilde (p.1 : ℝ)) (expectedProcess P X p.1)⟫_ℝ +
          ⟪nh.rho1 p.1 p.2, -(matVecMul (M_ZX1 (p.1 : ℝ)) (X p.1 p.2 - expectedProcess P X p.1) +
            matVecMul (M_ZX2 (p.1 : ℝ)) (expectedProcess P X p.1))⟫_ℝ +
          ⟪nh.rho2 p.1 p.2, -(matVecMul (M_uX1 (p.1 : ℝ)) (X p.1 p.2 - expectedProcess P X p.1) +
            matVecMul (M_uX2 (p.1 : ℝ)) (expectedProcess P X p.1))⟫_ℝ -
          ⟪matVecMul (M_dA1 (p.1 : ℝ)) (X p.1 p.2 - expectedProcess P X p.1) +
            matVecMul (M_dA2 (p.1 : ℝ)) (expectedProcess P X p.1), η p.1 p.2⟫_ℝ -
          ⟪matVecMul (M_dC1 (p.1 : ℝ)) (X p.1 p.2 - expectedProcess P X p.1) +
            matVecMul (M_dC2 (p.1 : ℝ)) (expectedProcess P X p.1), β p.1 p.2⟫_ℝ)
          ∂((timeMeasure T).prod P) +
        ∫ p, (⟪nh.q p.1 p.2, η p.1 p.2⟫_ℝ +
          ⟪nh.rho1 p.1 p.2, -(matVecMul (M_Zη1 (p.1 : ℝ)) (η p.1 p.2 - expectedProcess P η p.1) +
            matVecMul (M_Zη2 (p.1 : ℝ)) (expectedProcess P η p.1))⟫_ℝ +
          ⟪nh.rho1 p.1 p.2, -(matVecMul (I1 (p.1 : ℝ) * Υ (p.1 : ℝ))
              (nh.rho1 p.1 p.2 - expectedProcess P nh.rho1 p.1) +
            matVecMul (I2 (p.1 : ℝ) * Υ (p.1 : ℝ)) (expectedProcess P nh.rho1 p.1) -
            (matVecMul (I1 (p.1 : ℝ)) (β p.1 p.2 - expectedProcess P β p.1) +
              matVecMul (I2 (p.1 : ℝ)) (expectedProcess P β p.1)))⟫_ℝ +
          ⟪nh.rho2 p.1 p.2, -(matVecMul (M_uη1 (p.1 : ℝ)) (η p.1 p.2 - expectedProcess P η p.1) +
            matVecMul (M_uη2 (p.1 : ℝ)) (expectedProcess P η p.1))⟫_ℝ +
          ⟪nh.rho2 p.1 p.2, -(matVecMul (w.R22 (p.1 : ℝ))⁻¹
              (nh.rho2 p.1 p.2 - expectedProcess P nh.rho2 p.1) +
            matVecMul (w.R22Tilde (p.1 : ℝ))⁻¹ (expectedProcess P nh.rho2 p.1))⟫_ℝ -
          ⟪decoupledAdjointDrift P w nh Υ η β p.1 p.2, η p.1 p.2⟫_ℝ +
          ⟪matVecMul (M_sS1 (p.1 : ℝ)) (η p.1 p.2 - expectedProcess P η p.1) +
            matVecMul (M_sS2 (p.1 : ℝ)) (expectedProcess P η p.1), β p.1 p.2⟫_ℝ +
          ⟪matVecMul (I1_sw (p.1 : ℝ)) (nh.rho1 p.1 p.2 - expectedProcess P nh.rho1 p.1) +
            matVecMul (I2_sw (p.1 : ℝ)) (expectedProcess P nh.rho1 p.1), β p.1 p.2⟫_ℝ +
          ⟪matVecMul (M_sR1 (p.1 : ℝ)) (β p.1 p.2 - expectedProcess P β p.1) +
            matVecMul (M_sR2 (p.1 : ℝ)) (expectedProcess P β p.1), β p.1 p.2⟫_ℝ)
          ∂((timeMeasure T).prod P) := by
    have iA := integrable_sub' (integrable_sub' (integrable_add' (integrable_add'
      (integrable_add' (integrable_sub' i_fX i_X_bη) i_q_X) i_r1_ZX) i_r2_uX) i_dAX_η) i_dCX_β
    have iB := integrable_add' (integrable_add' (integrable_add' (integrable_sub'
      (integrable_add' (integrable_add' (integrable_add' (integrable_add' i_q_η i_r1_Zη)
        i_r1_Zrb) i_r2_uη) i_r2_ur) i_dAdr_η) i_sS_β) i_sr1_β) i_sR_β
    rw [← integral_add iA iB]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [Y, Z, uStar, M_ZX1, M_ZX2, M_Zη1, M_Zη2, M_uX1, M_uX2, M_uη1, M_uη2,
      M_dA1, M_dA2, M_dC1, M_dC2, M_sS1, M_sS2, M_sR1, M_sR2, I1, I2, I1_sw, I2_sw]
    simp only [recoveredStateY_apply, recoveredStateZ_apply, optimalControlOfAux_apply,
      meanFieldSDEDrift_apply, meanFieldSDEDiff_apply, decoupledAdjointAHat_apply,
      decoupledAdjointCHat_apply, decoupledAdjointDiff_apply,
      sub_matVecMul, matVecMul_add, matVecMul_sub, matVecMul_matVecMul, Matrix.mul_assoc,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_neg_left, inner_neg_right]
    ring
  have i_left : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪f p.1 p.2, X p.1 p.2⟫_ℝ +
      ⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ +
      ⟪nh.rho2 p.1 p.2, uStar p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
    (((hc.2.2.integrable_inner (𝕜 := ℝ) hXp.2).add
      (hq.2.integrable_inner (𝕜 := ℝ)
        (memProgressiveL2_recoveredStateY hsol1 hsol2 hηp hXp).2)).add
      (hr1.2.integrable_inner (𝕜 := ℝ)
        (memProgressiveL2_recoveredStateZ hc.1 hnh hsol1 hsol2 hηp hβp hXp).2)).add
      (hr2.2.integrable_inner (𝕜 := ℝ)
        (memProgressiveL2_optimalControlOfAux hc.1 hnh hR22 hR22T hsol1 hsol2 hηp hXp).2)
  have i_right : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪X p.1 p.2, meanFieldBSDEDrift P (auxBSDEA c w Υ) (auxBSDEAHat c w Υ ΥTilde)
        (auxBSDEC c w Υ) (auxBSDECHat c w Υ ΥTilde)
        (auxBSDEInhomog P c w f nh Υ ΥTilde) η β p.1 p.2⟫_ℝ +
      ⟪meanFieldSDEDrift P (decoupledAdjointA c w Υ) (decoupledAdjointAHat c w Υ ΥTilde)
        (decoupledAdjointDrift P w nh Υ η β) X p.1 p.2, η p.1 p.2⟫_ℝ +
      ⟪meanFieldSDEDiff P (decoupledAdjointC c w Υ) (decoupledAdjointCHat c w Υ ΥTilde)
        (decoupledAdjointDiff P w nh Υ η β) X p.1 p.2, β p.1 p.2⟫_ℝ)
      ((timeMeasure T).prod P) :=
    (i_X_bη.add ((hX.2.memProgressiveL2_drift).2.integrable_inner (𝕜 := ℝ) hηp.2)).add
      ((hX.2.memProgressiveL2_diffusion).2.integrable_inner (𝕜 := ℝ) hβp.2)
  have hX_part0 := integral_X_part_eq_zero hSW hc hnh hR22 hR22T hsol1 hsol2 hη hX
  have hNonX_part := integral_nonX_part_eq hSW hnh hR22 hR22T hsol1 hsol2 hη
  dsimp only at hX_part0 hNonX_part
  have hIto_sub :
      ∫ p, (⟪f p.1 p.2, X p.1 p.2⟫_ℝ + ⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ +
          ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ + ⟪nh.rho2 p.1 p.2, uStar p.1 p.2⟫_ℝ)
          ∂((timeMeasure T).prod P) -
        ∫ p, (⟪X p.1 p.2, meanFieldBSDEDrift P (auxBSDEA c w Υ) (auxBSDEAHat c w Υ ΥTilde)
            (auxBSDEC c w Υ) (auxBSDECHat c w Υ ΥTilde)
            (auxBSDEInhomog P c w f nh Υ ΥTilde) η β p.1 p.2⟫_ℝ +
          ⟪meanFieldSDEDrift P (decoupledAdjointA c w Υ) (decoupledAdjointAHat c w Υ ΥTilde)
            (decoupledAdjointDrift P w nh Υ η β) X p.1 p.2, η p.1 p.2⟫_ℝ +
          ⟪meanFieldSDEDiff P (decoupledAdjointC c w Υ) (decoupledAdjointCHat c w Υ ΥTilde)
            (decoupledAdjointDiff P w nh Υ η β) X p.1 p.2, β p.1 p.2⟫_ℝ)
          ∂((timeMeasure T).prod P) =
      2 * optimalValueFormula P T w nh Υ ΥTilde η β -
        ∫ ω, ⟪nh.g ω, 2 • η 0 ω - matVecMul (Υ 0) (nh.g ω - ∫ ω', nh.g ω' ∂P) -
          matVecMul (ΥTilde 0) (∫ ω', nh.g ω' ∂P)⟫_ℝ ∂P := by
    rw [← integral_sub i_left i_right, hsplit_full, hX_part0, zero_add, hNonX_part]
  rw [hXT_eq]
  change ∫ ω, ⟪X T ω, η T ω⟫_ℝ ∂P = _ at hIto
  linarith

/-! ### 3. Explicit Value Function Formula & Combined Theorem 3.5 -/

/-- **Explicit value function formula (`Theorem 3.5`, `\eqref{eq: optimal cost fuctional}`,
`lines 1098–1109` of `main.tex`)**: under Assumptions `A1`–`A3`, `\eqref{eq: simcoeff}`, and
regular backward Riccati solutions `(Υ, ΥTilde)`, `valueFunction` equals
`optimalValueFormula`. -/
theorem valueFunction_eq_optimalValueFormula (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ} {ζ : Ω → EuclideanSpace ℝ (Fin n)}
    {η β X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hc : IsAssumptionA1 ℱ P T c f)
    (hnh : IsAssumptionA2 ℱ P T w nh) (hsimp : IsSimplifiedWeights T w)
    (ha3 : IsAssumptionA3 hSW T c w) (hsol1 : IsBackwardRiccati1Sol T c w Υ)
    (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde) (hζ : MemAtTimeL2 ℱ P T ζ)
    (hη : IsAuxBSDESol hSW.isFilteredPreBrownian T c w f nh Υ ΥTilde ζ η β)
    (hX : IsDecoupledAdjointSDESol hSW.isFilteredPreBrownian T c w nh Υ ΥTilde η β X) :
    valueFunction hSW T c w f nh ζ = optimalValueFormula P T w nh Υ ΥTilde η β := by
  have := hSW.isProbabilityMeasure
  let uStar := optimalControlOfAux P c w nh Υ ΥTilde η X
  let Y := recoveredStateY P Υ ΥTilde η X
  let Z := recoveredStateZ P c w nh Υ ΥTilde η β X
  have hopt := isOptimalControl_optimalControlOfAux hSW hc hnh hsimp ha3 hsol1 hsol2 hζ hη hX
  have hState := isStateBSDESol_recoveredState hSW hc hnh hsimp ha3 hsol1 hsol2 hη hX
  have hAdj := isAdjointSDESol_of_isDecoupledAdjointSDESol hSW hc.1 hnh hsimp ha3 hsol1 hsol2
    hη.1.memProgressiveL2 hη.2.1 hX
  have hStat := isStationaryCondition_optimalControlOfAux hSW hc.1 hnh hsimp ha3
    (Υ := Υ) (ΥTilde := ΥTilde) (β := β) hη.1.memProgressiveL2 hX.1.memProgressiveL2
  have hState_def := isStateBSDESol_stateBSDE hSW hc hζ hopt.1
  have hY_eq := hState_def.ae_eq_on_Icc hSW.ae_continuous hc.1 hState
  have hZ_eq := hState_def.ae_eq_prod hSW.ae_continuous hc.1 hState
  have hV : valueFunction hSW T c w f nh ζ = quadraticCostOfTriple P T w nh Y Z uStar := by
    rw [valueFunction_eq_of_isOptimalControl hopt, costFunctional_def]
    exact quadraticCostOfTriple_congr_on_Icc hY_eq hZ_eq .rfl
  have h1 := two_mul_quadraticCostOfTriple_eq_duality hSW hc hnh hState hAdj hStat hopt.1
  have h2 := integral_X_eta_terminal_eq hSW hc hnh ha3 hsol1 hsol2 hη hX
  dsimp only at h2
  linarith

/-- **Theorem 3.5 (`\label{Th: no-feedback}`, `lines 1070–1179` of `main.tex`)**: under
Assumptions `A1`–`A3`, `\eqref{eq: simcoeff}`, and regular backward Riccati solutions
`(Υ, ΥTilde)`, the auxiliary BSDE `\eqref{eq.BSDE1}` and decoupled adjoint SDE
`\eqref{adjoint decouple}` admit unique solutions `(η, β)` and `X`, `optimalControlOfAux` is the
unique optimal control for Problem `(BLQ)`, and `valueFunction` is given by
`optimalValueFormula`. -/
theorem theorem_backward_optimalControl_and_valueFunction (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ} {ζ : Ω → EuclideanSpace ℝ (Fin n)}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hsimp : IsSimplifiedWeights T w) (ha3 : IsAssumptionA3 hSW T c w)
    (hsol1 : IsBackwardRiccati1Sol T c w Υ) (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde)
    (hζ : MemAtTimeL2 ℱ P T ζ) :
    ∃ η β X,
      IsAuxBSDESol hSW.isFilteredPreBrownian T c w f nh Υ ΥTilde ζ η β ∧
      IsDecoupledAdjointSDESol hSW.isFilteredPreBrownian T c w nh Υ ΥTilde η β X ∧
      IsOptimalControl hSW T c w f nh ζ (optimalControlOfAux P c w nh Υ ΥTilde η X) ∧
      (∀ u', IsOptimalControl hSW T c w f nh ζ u' →
        Function.uncurry u' =ᵐ[(timeMeasure T).prod P]
          Function.uncurry (optimalControlOfAux P c w nh Υ ΥTilde η X)) ∧
      valueFunction hSW T c w f nh ζ = optimalValueFormula P T w nh Υ ΥTilde η β := by
  have := hSW.isProbabilityMeasure
  obtain ⟨η, β, hη, _⟩ := existsUnique_isAuxBSDESol hSW hc hnh ha3 hsol1 hsol2 hζ
  obtain ⟨X, hX, _⟩ := existsUnique_isDecoupledAdjointSDESol hSW hc.1 hnh ha3 hsol1 hsol2
    hη.1.memProgressiveL2 hη.2.1
  have hopt := isOptimalControl_optimalControlOfAux hSW hc hnh hsimp ha3 hsol1 hsol2 hζ hη hX
  exact ⟨η, β, X, hη, hX, hopt,
    fun u' hu' ↦ ae_eq_of_isOptimalControl_of_isAssumptionA3 hSW hc hnh ha3 hζ hu' hopt,
    valueFunction_eq_optimalValueFormula hSW hc hnh hsimp ha3 hsol1 hsol2 hζ hη hX⟩

end OptimalValue

end Papers.arxiv_2412_20650

end
