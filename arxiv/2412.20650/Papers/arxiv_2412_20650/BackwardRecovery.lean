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

public import Papers.arxiv_2412_20650.ACMatrixIto
public import Papers.arxiv_2412_20650.BackwardRiccatiExistence
public import Papers.arxiv_2412_20650.Hamiltonian

/-!
# Auxiliary BSDE `\eqref{eq.BSDE1}` and Decoupled Adjoint SDE `\eqref{adjoint decouple}`

This module establishes well-posedness of the auxiliary mean-field BSDE `\eqref{eq.BSDE1}`
(`lines 1061–1069`) and the decoupled adjoint mean-field SDE `\eqref{adjoint decouple}`
(`lines 1080–1095`) under standard Lean axioms, for Wencan Wang and Huanjun Zhang,
*Indefinite linear quadratic control of mean-field backward stochastic differential equation*
(`arXiv:2412.20650v1`).

## Main declarations

- **Resolvent & auxiliary BSDE (`\eqref{eq.BSDE1}`, `lines 1061–1069`)**:
  `Papers.arxiv_2412_20650.memDetLinfty_inv_one_add_mul_swap`,
  `Papers.arxiv_2412_20650.auxBSDEA`, `Papers.arxiv_2412_20650.auxBSDEATilde`,
  `Papers.arxiv_2412_20650.auxBSDEAHat`, `Papers.arxiv_2412_20650.auxBSDEC`,
  `Papers.arxiv_2412_20650.auxBSDECTilde`, `Papers.arxiv_2412_20650.auxBSDECHat`,
  `Papers.arxiv_2412_20650.auxBSDEInhomog`, `Papers.arxiv_2412_20650.IsAuxBSDESol`,
  `Papers.arxiv_2412_20650.auxBSDE_drift_apply`,
  `Papers.arxiv_2412_20650.existsUnique_isAuxBSDESol`.
- **Decoupled adjoint SDE (`\eqref{adjoint decouple}`, `lines 1080–1095`)**:
  `Papers.arxiv_2412_20650.decoupledAdjointA`,
  `Papers.arxiv_2412_20650.decoupledAdjointATilde`,
  `Papers.arxiv_2412_20650.decoupledAdjointAHat`,
  `Papers.arxiv_2412_20650.decoupledAdjointC`,
  `Papers.arxiv_2412_20650.decoupledAdjointCTilde`,
  `Papers.arxiv_2412_20650.decoupledAdjointCHat`,
  `Papers.arxiv_2412_20650.decoupledAdjointDrift`,
  `Papers.arxiv_2412_20650.decoupledAdjointDiff`,
  `Papers.arxiv_2412_20650.IsDecoupledAdjointSDESol`,
  `Papers.arxiv_2412_20650.existsUnique_isDecoupledAdjointSDESol`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 3.3 (`\eqref{eq.BSDE1}`, `\eqref{adjoint decouple}`, `lines 1061–1095`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 2. Auxiliary Mean-Field BSDE `\eqref{eq.BSDE1}` (`lines 1061–1069`) -/

section AuxBSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Swap-order resolvent `(1 + R(t) Υ(t))⁻¹` belongs to `MemDetLinfty T` whenever `Υ`, `R`, and
`(1 + Υ(t) R(t))⁻¹` do and `1 + Υ(t) R(t)` is a.e. invertible on `[0, T]`. -/
theorem memDetLinfty_inv_one_add_mul_swap {n : ℕ} {T : ℝ≥0}
    {Υ R : ℝ → Matrix (Fin n) (Fin n) ℝ} (hΥ : MemDetLinfty T Υ) (hR : MemDetLinfty T R)
    (hu : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), IsUnit (1 + Υ t * R t))
    (hres : MemDetLinfty T (fun t ↦ (1 + Υ t * R t)⁻¹)) :
    MemDetLinfty T (fun t ↦ (1 + R t * Υ t)⁻¹) := by
  have hm : MemDetLinfty T (fun t ↦ (1 : Matrix (Fin n) (Fin n) ℝ) -
      R t * (1 + Υ t * R t)⁻¹ * Υ t) :=
    (memDetLinfty_const T 1).sub ((hR.mul hres).mul hΥ)
  obtain ⟨C, hC0, hC⟩ := hm.exists_ae_norm_le
  refine ((memDetLinfty_const T (1 : Matrix (Fin n) (Fin n) ℝ)).add
    (hR.mul hΥ)).inv_of_ae_norm_le ⟨C, hC0, ?_⟩
  filter_upwards [hu, hC] with t htu hCt
  change ‖(1 + R t * Υ t)⁻¹‖ ≤ C
  rwa [inv_one_add_mul_swap_eq_sub htu]

/-- Fluctuation state coefficient `A_η(t)` of the auxiliary BSDE `\eqref{eq.BSDE1}`
(`lines 1064–1066` of `main.tex`). -/
def auxBSDEA (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  c.A t - ((c.C t)ᵀ + (w.S1 t)ᵀ * Υ t)ᵀ * (1 + Υ t * w.R11 t)⁻¹ * Υ t * (w.S1 t)ᵀ -
    ((c.B t)ᵀ + (w.S2 t)ᵀ * Υ t)ᵀ * (w.R22 t)⁻¹ * (w.S2 t)ᵀ

/-- Aggregate mean-field state coefficient `\widetilde{A}_η(t)` of the auxiliary BSDE
`\eqref{eq.BSDE1}`. -/
def auxBSDEATilde (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  c.ATilde t -
    ((c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * ΥTilde t)ᵀ * (1 + Υ t * w.R11Tilde t)⁻¹ * Υ t *
      (w.S1Tilde t)ᵀ -
    ((c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * ΥTilde t)ᵀ * (w.R22Tilde t)⁻¹ * (w.S2Tilde t)ᵀ

/-- Mean-field state coefficient `\widehat{A}_η(t) = \widetilde{A}_η(t) - A_η(t)` of the
auxiliary BSDE `\eqref{eq.BSDE1}`. -/
def auxBSDEAHat (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  auxBSDEATilde c w Υ ΥTilde t - auxBSDEA c w Υ t

/-- Fluctuation diffusion coefficient `C_η(t)` of the auxiliary BSDE `\eqref{eq.BSDE1}`. -/
def auxBSDEC (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((c.C t)ᵀ + (w.S1 t)ᵀ * Υ t)ᵀ * (1 + Υ t * w.R11 t)⁻¹

/-- Aggregate mean-field diffusion coefficient `\widetilde{C}_η(t)` of `\eqref{eq.BSDE1}`. -/
def auxBSDECTilde (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * ΥTilde t)ᵀ * (1 + Υ t * w.R11Tilde t)⁻¹

/-- Mean-field diffusion coefficient `\widehat{C}_η(t) = \widetilde{C}_η(t) - C_η(t)` of
`\eqref{eq.BSDE1}`. -/
def auxBSDECHat (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  auxBSDECTilde c w Υ ΥTilde t - auxBSDEC c w Υ t

/-- Nonhomogeneous forcing term `g_η(t)` of the auxiliary BSDE `\eqref{eq.BSDE1}`
(`lines 1064–1066` of `main.tex`). -/
def auxBSDEInhomog (P : Measure Ω) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (nh : NonhomogTerms Ω n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  f t ω + matVecMul (Υ (t : ℝ)) (nh.q t ω - expectedProcess P nh.q t) +
    matVecMul (ΥTilde (t : ℝ)) (expectedProcess P nh.q t) -
    matVecMul (auxBSDEC c w Υ (t : ℝ) * Υ (t : ℝ)) (nh.rho1 t ω - expectedProcess P nh.rho1 t) -
    matVecMul (((c.B (t : ℝ))ᵀ + (w.S2 (t : ℝ))ᵀ * Υ (t : ℝ))ᵀ * (w.R22 (t : ℝ))⁻¹)
      (nh.rho2 t ω - expectedProcess P nh.rho2 t) -
    matVecMul (auxBSDECTilde c w Υ ΥTilde (t : ℝ) * Υ (t : ℝ)) (expectedProcess P nh.rho1 t) -
    matVecMul (((c.BTilde (t : ℝ))ᵀ + (w.S2Tilde (t : ℝ))ᵀ * ΥTilde (t : ℝ))ᵀ *
        (w.R22Tilde (t : ℝ))⁻¹)
      (expectedProcess P nh.rho2 t)

/-- Pointwise evaluation of `auxBSDEA`. -/
theorem auxBSDEA_apply (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    auxBSDEA c w Υ t = c.A t - ((c.C t)ᵀ + (w.S1 t)ᵀ * Υ t)ᵀ * (1 + Υ t * w.R11 t)⁻¹ * Υ t *
      (w.S1 t)ᵀ - ((c.B t)ᵀ + (w.S2 t)ᵀ * Υ t)ᵀ * (w.R22 t)⁻¹ * (w.S2 t)ᵀ := by rfl

/-- Pointwise evaluation of `auxBSDEATilde`. -/
theorem auxBSDEATilde_apply (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    auxBSDEATilde c w Υ ΥTilde t = c.ATilde t - ((c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * ΥTilde t)ᵀ *
      (1 + Υ t * w.R11Tilde t)⁻¹ * Υ t * (w.S1Tilde t)ᵀ -
      ((c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * ΥTilde t)ᵀ * (w.R22Tilde t)⁻¹ * (w.S2Tilde t)ᵀ := by rfl

/-- Pointwise evaluation of `auxBSDEAHat`. -/
theorem auxBSDEAHat_apply (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    auxBSDEAHat c w Υ ΥTilde t = auxBSDEATilde c w Υ ΥTilde t - auxBSDEA c w Υ t := by rfl

/-- Pointwise evaluation of `auxBSDEC`. -/
theorem auxBSDEC_apply (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    auxBSDEC c w Υ t = ((c.C t)ᵀ + (w.S1 t)ᵀ * Υ t)ᵀ * (1 + Υ t * w.R11 t)⁻¹ := by rfl

/-- Pointwise evaluation of `auxBSDECTilde`. -/
theorem auxBSDECTilde_apply (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    auxBSDECTilde c w Υ ΥTilde t =
      ((c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * ΥTilde t)ᵀ * (1 + Υ t * w.R11Tilde t)⁻¹ := by rfl

/-- Pointwise evaluation of `auxBSDECHat`. -/
theorem auxBSDECHat_apply (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    auxBSDECHat c w Υ ΥTilde t = auxBSDECTilde c w Υ ΥTilde t - auxBSDEC c w Υ t := by rfl

/-- Pointwise evaluation of `auxBSDEInhomog`. -/
theorem auxBSDEInhomog_apply (P : Measure Ω) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (nh : NonhomogTerms Ω n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ≥0) (ω : Ω) :
    auxBSDEInhomog P c w f nh Υ ΥTilde t ω =
      f t ω + matVecMul (Υ (t : ℝ)) (nh.q t ω - expectedProcess P nh.q t) +
        matVecMul (ΥTilde (t : ℝ)) (expectedProcess P nh.q t) -
        matVecMul (auxBSDEC c w Υ (t : ℝ) * Υ (t : ℝ))
          (nh.rho1 t ω - expectedProcess P nh.rho1 t) -
        matVecMul (((c.B (t : ℝ))ᵀ + (w.S2 (t : ℝ))ᵀ * Υ (t : ℝ))ᵀ * (w.R22 (t : ℝ))⁻¹)
          (nh.rho2 t ω - expectedProcess P nh.rho2 t) -
        matVecMul (auxBSDECTilde c w Υ ΥTilde (t : ℝ) * Υ (t : ℝ)) (expectedProcess P nh.rho1 t) -
        matVecMul (((c.BTilde (t : ℝ))ᵀ + (w.S2Tilde (t : ℝ))ᵀ * ΥTilde (t : ℝ))ᵀ *
            (w.R22Tilde (t : ℝ))⁻¹)
          (expectedProcess P nh.rho2 t) := by rfl

/-- Solution predicate for the auxiliary mean-field BSDE `\eqref{eq.BSDE1}` (`lines 1061–1069`). -/
@[expose] def IsAuxBSDESol (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (nh : NonhomogTerms Ω n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (ζ : Ω → EuclideanSpace ℝ (Fin n))
    (η β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsLinearMeanFieldBSDESol hW T (auxBSDEA c w Υ) (auxBSDEAHat c w Υ ΥTilde)
    (auxBSDEC c w Υ) (auxBSDECHat c w Υ ΥTilde) (auxBSDEInhomog P c w f nh Υ ΥTilde) ζ η β

theorem memDetLinfty_auxBSDEC {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {Υ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hsol1 : IsBackwardRiccati1Sol T c w Υ) : MemDetLinfty T (auxBSDEC c w Υ) :=
  let hΥ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  (hc.2.2.2.2.1.transpose.add (hw.memDetLinfty_S1.transpose.mul hΥ)).transpose.mul hsol1.2.2.2.2.1

theorem memDetLinfty_auxBSDECTilde {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ} (hc : IsBoundedCoeffs T c)
    (hw : IsBoundedSymmWeights T w) (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde) :
    MemDetLinfty T (auxBSDECTilde c w Υ ΥTilde) :=
  let hΥT := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol2.1.continuousOn)
  (hc.memDetLinfty_CTilde.transpose.add
    (hw.memDetLinfty_S1Tilde.transpose.mul hΥT)).transpose.mul hsol2.2.2.2.2.1

theorem memDetLinfty_auxBSDEA {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {Υ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hsol1 : IsBackwardRiccati1Sol T c w Υ) :
    MemDetLinfty T (auxBSDEA c w Υ) :=
  let hΥ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  (hc.1.sub (((memDetLinfty_auxBSDEC hc hw hsol1).mul hΥ).mul
    hw.memDetLinfty_S1.transpose)).sub
    ((((hc.2.2.1.transpose.add (hw.memDetLinfty_S2.transpose.mul hΥ)).transpose.mul
      (hR22.memDetLinfty_inv hw.memDetLinfty_R22)).mul hw.memDetLinfty_S2.transpose))

theorem memDetLinfty_auxBSDEATilde {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hR22T : IsUniformlyPosDefOn T w.R22Tilde)
    (hsol1 : IsBackwardRiccati1Sol T c w Υ) (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde) :
    MemDetLinfty T (auxBSDEATilde c w Υ ΥTilde) :=
  let hΥ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  let hΥT := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol2.1.continuousOn)
  (hc.memDetLinfty_ATilde.sub (((memDetLinfty_auxBSDECTilde hc hw hsol2).mul hΥ).mul
    hw.memDetLinfty_S1Tilde.transpose)).sub
    ((((hc.memDetLinfty_BTilde.transpose.add
      (hw.memDetLinfty_S2Tilde.transpose.mul hΥT)).transpose.mul
      (hR22T.memDetLinfty_inv hw.memDetLinfty_R22Tilde)).mul hw.memDetLinfty_S2Tilde.transpose))

theorem memProgressiveL2_auxBSDEInhomog [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hR22T : IsUniformlyPosDefOn T w.R22Tilde)
    (hsol1 : IsBackwardRiccati1Sol T c w Υ) (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde) :
    MemProgressiveL2 ℱ P T (auxBSDEInhomog P c w f nh Υ ΥTilde) :=
  let hΥ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  let hΥT := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol2.1.continuousOn)
  let hq := hnh.2.2.1; let hr1 := hnh.2.2.2.1; let hr2 := hnh.2.2.2.2
  ((((((hc.2.add ((hq.sub hq.expectedProcess).matVecMul hΥ)).add
    (hq.expectedProcess.matVecMul hΥT)).sub
    ((hr1.sub hr1.expectedProcess).matVecMul ((memDetLinfty_auxBSDEC hc.1 hnh.1 hsol1).mul hΥ))).sub
    ((hr2.sub hr2.expectedProcess).matVecMul
      ((hc.1.2.2.1.transpose.add (hnh.1.memDetLinfty_S2.transpose.mul hΥ)).transpose.mul
        (hR22.memDetLinfty_inv hnh.1.memDetLinfty_R22)))).sub
    (hr1.expectedProcess.matVecMul ((memDetLinfty_auxBSDECTilde hc.1 hnh.1 hsol2).mul hΥ))).sub
    (hr2.expectedProcess.matVecMul
      ((hc.1.memDetLinfty_BTilde.transpose.add
        (hnh.1.memDetLinfty_S2Tilde.transpose.mul hΥT)).transpose.mul
        (hR22T.memDetLinfty_inv hnh.1.memDetLinfty_R22Tilde))))

/-- Pointwise identity showing `meanFieldBSDEDrift` of `IsAuxBSDESol` agrees with the exact
block formula `\eqref{eq.BSDE1}` (`lines 1064–1066` of `main.tex`). -/
theorem auxBSDE_drift_apply (P : Measure Ω) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (nh : NonhomogTerms Ω n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (η β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ≥0) (ω : Ω) :
    meanFieldBSDEDrift P (auxBSDEA c w Υ) (auxBSDEAHat c w Υ ΥTilde)
        (auxBSDEC c w Υ) (auxBSDECHat c w Υ ΥTilde) (auxBSDEInhomog P c w f nh Υ ΥTilde)
        η β t ω =
      matVecMul (c.A (t : ℝ)) (η t ω - expectedProcess P η t) +
        matVecMul (c.ATilde (t : ℝ)) (expectedProcess P η t) + f t ω +
        matVecMul (Υ (t : ℝ)) (nh.q t ω - expectedProcess P nh.q t) +
        matVecMul (ΥTilde (t : ℝ)) (expectedProcess P nh.q t) -
        (matVecMul (((c.C (t : ℝ))ᵀ + (w.S1 (t : ℝ))ᵀ * Υ (t : ℝ))ᵀ *
            (1 + Υ (t : ℝ) * w.R11 (t : ℝ))⁻¹)
          (matVecMul (Υ (t : ℝ) * (w.S1 (t : ℝ))ᵀ) (η t ω - expectedProcess P η t) +
            matVecMul (Υ (t : ℝ)) (nh.rho1 t ω - expectedProcess P nh.rho1 t) -
            (β t ω - expectedProcess P β t)) +
         matVecMul (((c.B (t : ℝ))ᵀ + (w.S2 (t : ℝ))ᵀ * Υ (t : ℝ))ᵀ * (w.R22 (t : ℝ))⁻¹)
          (matVecMul (w.S2 (t : ℝ))ᵀ (η t ω - expectedProcess P η t) +
            (nh.rho2 t ω - expectedProcess P nh.rho2 t))) -
        (matVecMul (((c.CTilde (t : ℝ))ᵀ + (w.S1Tilde (t : ℝ))ᵀ * ΥTilde (t : ℝ))ᵀ *
            (1 + Υ (t : ℝ) * w.R11Tilde (t : ℝ))⁻¹)
          (matVecMul (Υ (t : ℝ) * (w.S1Tilde (t : ℝ))ᵀ) (expectedProcess P η t) +
            matVecMul (Υ (t : ℝ)) (expectedProcess P nh.rho1 t) - expectedProcess P β t) +
         matVecMul (((c.BTilde (t : ℝ))ᵀ + (w.S2Tilde (t : ℝ))ᵀ * ΥTilde (t : ℝ))ᵀ *
            (w.R22Tilde (t : ℝ))⁻¹)
          (matVecMul (w.S2Tilde (t : ℝ))ᵀ (expectedProcess P η t) +
            expectedProcess P nh.rho2 t)) := by
  simp only [meanFieldBSDEDrift_apply, auxBSDEA, auxBSDEATilde, auxBSDEAHat, auxBSDEC,
    auxBSDECTilde, auxBSDECHat, auxBSDEInhomog, sub_matVecMul, matVecMul_sub, matVecMul_add,
    matVecMul_matVecMul, Matrix.mul_assoc]
  abel

/-- Existence and uniqueness for the auxiliary mean-field BSDE `\eqref{eq.BSDE1}` under
Assumptions `A1`–`A3` and regular backward Riccati solutions `(Υ, ΥTilde)`. -/
theorem existsUnique_isAuxBSDESol (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ} {ζ : Ω → EuclideanSpace ℝ (Fin n)}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (ha3 : IsAssumptionA3 hSW T c w) (hsol1 : IsBackwardRiccati1Sol T c w Υ)
    (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde) (hζ : MemAtTimeL2 ℱ P T ζ) :
    ∃ η β, IsAuxBSDESol hSW.isFilteredPreBrownian T c w f nh Υ ΥTilde ζ η β ∧
      ∀ η' β', IsAuxBSDESol hSW.isFilteredPreBrownian T c w f nh Υ ΥTilde ζ η' β' →
        (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, η' t ω = η t ω) ∧
          Function.uncurry β' =ᵐ[(timeMeasure T).prod P] Function.uncurry β := by
  have := hSW.isProbabilityMeasure
  have hR22 := isUniformlyPosDefOn_R22_of_isAssumptionA3 hSW hc.1 hnh.1 ha3
  have hR22T := isUniformlyPosDefOn_R22Tilde_of_isAssumptionA3 hSW hc.1 hnh.1 ha3
  have hA := memDetLinfty_auxBSDEA hc.1 hnh.1 hR22 hsol1
  have hAT := memDetLinfty_auxBSDEATilde hc.1 hnh.1 hR22T hsol1 hsol2
  have hAH := hAT.sub hA
  have hC := memDetLinfty_auxBSDEC hc.1 hnh.1 hsol1
  have hCT := memDetLinfty_auxBSDECTilde hc.1 hnh.1 hsol2
  have hCH := hCT.sub hC
  have hg := memProgressiveL2_auxBSDEInhomog hc hnh hR22 hR22T hsol1 hsol2
  obtain ⟨η, β, hsol⟩ := exists_isLinearMeanFieldBSDESol hSW hA hAH hC hCH hg hζ
  exact ⟨η, β, hsol, fun η' β' hsol' ↦
    ⟨hsol'.ae_eq_on_Icc hSW.ae_continuous hA hAH hC hCH hsol,
     hsol'.ae_eq_prod hSW.ae_continuous hA hAH hC hCH hsol⟩⟩

end AuxBSDE

/-! ### 3. Decoupled Adjoint Mean-Field SDE `\eqref{adjoint decouple}` (`lines 1080–1095`) -/

section DecoupledAdjoint

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Fluctuation drift coefficient `A_X(t)` of `\eqref{adjoint decouple}` (`line 1082`). -/
def decoupledAdjointA (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -((c.A t)ᵀ - w.S1 t * (1 + Υ t * w.R11 t)⁻¹ * Υ t * ((c.C t)ᵀ + (w.S1 t)ᵀ * Υ t) -
    w.S2 t * (w.R22 t)⁻¹ * ((c.B t)ᵀ + (w.S2 t)ᵀ * Υ t))

/-- Aggregate mean-field drift coefficient `\widetilde{A}_X(t)` of `\eqref{adjoint decouple}`
(`line 1084`). -/
def decoupledAdjointATilde (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -((c.ATilde t)ᵀ -
    w.S1Tilde t * (1 + Υ t * w.R11Tilde t)⁻¹ * Υ t * ((c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * ΥTilde t) -
    w.S2Tilde t * (w.R22Tilde t)⁻¹ * ((c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * ΥTilde t))

/-- Mean-field drift difference `\widehat{A}_X(t) = \widetilde{A}_X(t) - A_X(t)` of
`\eqref{adjoint decouple}`. -/
def decoupledAdjointAHat (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  decoupledAdjointATilde c w Υ ΥTilde t - decoupledAdjointA c w Υ t

/-- Fluctuation diffusion coefficient `C_X(t)` of `\eqref{adjoint decouple}` (`line 1086`). -/
def decoupledAdjointC (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -((1 + w.R11 t * Υ t)⁻¹ * ((c.C t)ᵀ + (w.S1 t)ᵀ * Υ t))

/-- Aggregate mean-field diffusion coefficient `\widetilde{C}_X(t)` of `\eqref{adjoint decouple}`
(`line 1089`). -/
def decoupledAdjointCTilde (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -((1 + w.R11Tilde t * Υ t)⁻¹ * ((c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * ΥTilde t))

/-- Mean-field diffusion difference `\widehat{C}_X(t) = \widetilde{C}_X(t) - C_X(t)` of
`\eqref{adjoint decouple}`. -/
def decoupledAdjointCHat (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  decoupledAdjointCTilde c w Υ ΥTilde t - decoupledAdjointC c w Υ t

/-- Inhomogeneous drift forcing term `b_X(t)` of `\eqref{adjoint decouple}` (`lines 1083–1085`). -/
def decoupledAdjointDrift (P : Measure Ω) (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ) (η β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  matVecMul (w.S1 (t : ℝ) * (1 + Υ (t : ℝ) * w.R11 (t : ℝ))⁻¹)
    (matVecMul (Υ (t : ℝ) * (w.S1 (t : ℝ))ᵀ) (η t ω - expectedProcess P η t) +
      matVecMul (Υ (t : ℝ)) (nh.rho1 t ω - expectedProcess P nh.rho1 t) -
      (β t ω - expectedProcess P β t)) +
  matVecMul (w.S2 (t : ℝ) * (w.R22 (t : ℝ))⁻¹)
    (matVecMul (w.S2 (t : ℝ))ᵀ (η t ω - expectedProcess P η t) +
      (nh.rho2 t ω - expectedProcess P nh.rho2 t)) +
  matVecMul (w.S1Tilde (t : ℝ) * (1 + Υ (t : ℝ) * w.R11Tilde (t : ℝ))⁻¹)
    (matVecMul (Υ (t : ℝ) * (w.S1Tilde (t : ℝ))ᵀ) (expectedProcess P η t) +
      matVecMul (Υ (t : ℝ)) (expectedProcess P nh.rho1 t) - expectedProcess P β t) +
  matVecMul (w.S2Tilde (t : ℝ) * (w.R22Tilde (t : ℝ))⁻¹)
    (matVecMul (w.S2Tilde (t : ℝ))ᵀ (expectedProcess P η t) + expectedProcess P nh.rho2 t) -
  nh.q t ω

/-- Inhomogeneous diffusion forcing term `σ_X(t)` of `\eqref{adjoint decouple}`
(`lines 1086–1092`). -/
def decoupledAdjointDiff (P : Measure Ω) (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ) (η β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  -(matVecMul ((1 + w.R11 (t : ℝ) * Υ (t : ℝ))⁻¹)
      (matVecMul (w.S1 (t : ℝ))ᵀ (η t ω - expectedProcess P η t) +
        (nh.rho1 t ω - expectedProcess P nh.rho1 t) +
        matVecMul (w.R11 (t : ℝ)) (β t ω - expectedProcess P β t)) +
    matVecMul ((1 + w.R11Tilde (t : ℝ) * Υ (t : ℝ))⁻¹)
      (matVecMul (w.S1Tilde (t : ℝ))ᵀ (expectedProcess P η t) + expectedProcess P nh.rho1 t +
        matVecMul (w.R11Tilde (t : ℝ)) (expectedProcess P β t)))

/-- Pointwise evaluation of `decoupledAdjointA`. -/
theorem decoupledAdjointA_apply (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    decoupledAdjointA c w Υ t = -((c.A t)ᵀ -
      w.S1 t * (1 + Υ t * w.R11 t)⁻¹ * Υ t * ((c.C t)ᵀ + (w.S1 t)ᵀ * Υ t) -
      w.S2 t * (w.R22 t)⁻¹ * ((c.B t)ᵀ + (w.S2 t)ᵀ * Υ t)) := by rfl

/-- Pointwise evaluation of `decoupledAdjointATilde`. -/
theorem decoupledAdjointATilde_apply (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    decoupledAdjointATilde c w Υ ΥTilde t = -((c.ATilde t)ᵀ -
      w.S1Tilde t * (1 + Υ t * w.R11Tilde t)⁻¹ * Υ t * ((c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * ΥTilde t) -
      w.S2Tilde t * (w.R22Tilde t)⁻¹ * ((c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * ΥTilde t)) := by rfl

/-- Pointwise evaluation of `decoupledAdjointAHat`. -/
theorem decoupledAdjointAHat_apply (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    decoupledAdjointAHat c w Υ ΥTilde t =
      decoupledAdjointATilde c w Υ ΥTilde t - decoupledAdjointA c w Υ t := by rfl

/-- Pointwise evaluation of `decoupledAdjointC`. -/
theorem decoupledAdjointC_apply (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    decoupledAdjointC c w Υ t =
      -((1 + w.R11 t * Υ t)⁻¹ * ((c.C t)ᵀ + (w.S1 t)ᵀ * Υ t)) := by rfl

/-- Pointwise evaluation of `decoupledAdjointCTilde`. -/
theorem decoupledAdjointCTilde_apply (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    decoupledAdjointCTilde c w Υ ΥTilde t =
      -((1 + w.R11Tilde t * Υ t)⁻¹ * ((c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * ΥTilde t)) := by rfl

/-- Pointwise evaluation of `decoupledAdjointCHat`. -/
theorem decoupledAdjointCHat_apply (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    decoupledAdjointCHat c w Υ ΥTilde t =
      decoupledAdjointCTilde c w Υ ΥTilde t - decoupledAdjointC c w Υ t := by rfl

/-- Pointwise evaluation of `decoupledAdjointDrift`. -/
theorem decoupledAdjointDrift_apply (P : Measure Ω) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (η β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ≥0) (ω : Ω) :
    decoupledAdjointDrift P w nh Υ η β t ω =
      matVecMul (w.S1 (t : ℝ) * (1 + Υ (t : ℝ) * w.R11 (t : ℝ))⁻¹)
        (matVecMul (Υ (t : ℝ) * (w.S1 (t : ℝ))ᵀ) (η t ω - expectedProcess P η t) +
          matVecMul (Υ (t : ℝ)) (nh.rho1 t ω - expectedProcess P nh.rho1 t) -
          (β t ω - expectedProcess P β t)) +
      matVecMul (w.S2 (t : ℝ) * (w.R22 (t : ℝ))⁻¹)
        (matVecMul (w.S2 (t : ℝ))ᵀ (η t ω - expectedProcess P η t) +
          (nh.rho2 t ω - expectedProcess P nh.rho2 t)) +
      matVecMul (w.S1Tilde (t : ℝ) * (1 + Υ (t : ℝ) * w.R11Tilde (t : ℝ))⁻¹)
        (matVecMul (Υ (t : ℝ) * (w.S1Tilde (t : ℝ))ᵀ) (expectedProcess P η t) +
          matVecMul (Υ (t : ℝ)) (expectedProcess P nh.rho1 t) - expectedProcess P β t) +
      matVecMul (w.S2Tilde (t : ℝ) * (w.R22Tilde (t : ℝ))⁻¹)
        (matVecMul (w.S2Tilde (t : ℝ))ᵀ (expectedProcess P η t) + expectedProcess P nh.rho2 t) -
      nh.q t ω := by rfl

/-- Pointwise evaluation of `decoupledAdjointDiff`. -/
theorem decoupledAdjointDiff_apply (P : Measure Ω) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (η β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ≥0) (ω : Ω) :
    decoupledAdjointDiff P w nh Υ η β t ω =
      -(matVecMul ((1 + w.R11 (t : ℝ) * Υ (t : ℝ))⁻¹)
          (matVecMul (w.S1 (t : ℝ))ᵀ (η t ω - expectedProcess P η t) +
            (nh.rho1 t ω - expectedProcess P nh.rho1 t) +
            matVecMul (w.R11 (t : ℝ)) (β t ω - expectedProcess P β t)) +
        matVecMul ((1 + w.R11Tilde (t : ℝ) * Υ (t : ℝ))⁻¹)
          (matVecMul (w.S1Tilde (t : ℝ))ᵀ (expectedProcess P η t) + expectedProcess P nh.rho1 t +
            matVecMul (w.R11Tilde (t : ℝ)) (expectedProcess P β t))) := by rfl

/-- Solution predicate for the decoupled adjoint mean-field SDE `\eqref{adjoint decouple}`
(`lines 1080–1095`). -/
@[expose] def IsDecoupledAdjointSDESol (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (η β X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  IsMeanFieldLinearSDESol hW T (decoupledAdjointA c w Υ) (decoupledAdjointAHat c w Υ ΥTilde)
    (decoupledAdjointC c w Υ) (decoupledAdjointCHat c w Υ ΥTilde) (fun ω ↦ -nh.g ω)
    (decoupledAdjointDrift P w nh Υ η β) (decoupledAdjointDiff P w nh Υ η β) X

theorem memDetLinfty_decoupledAdjointA {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {Υ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hsol1 : IsBackwardRiccati1Sol T c w Υ) :
    MemDetLinfty T (decoupledAdjointA c w Υ) :=
  let hΥ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  ((hc.1.transpose.sub ((((hw.memDetLinfty_S1.mul hsol1.2.2.2.2.1).mul hΥ).mul
    (hc.2.2.2.2.1.transpose.add (hw.memDetLinfty_S1.transpose.mul hΥ))))).sub
    ((hw.memDetLinfty_S2.mul (hR22.memDetLinfty_inv hw.memDetLinfty_R22)).mul
      (hc.2.2.1.transpose.add (hw.memDetLinfty_S2.transpose.mul hΥ)))).neg

theorem memDetLinfty_decoupledAdjointATilde {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hR22T : IsUniformlyPosDefOn T w.R22Tilde)
    (hsol1 : IsBackwardRiccati1Sol T c w Υ) (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde) :
    MemDetLinfty T (decoupledAdjointATilde c w Υ ΥTilde) :=
  let hΥ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  let hΥT := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol2.1.continuousOn)
  ((hc.memDetLinfty_ATilde.transpose.sub
    ((((hw.memDetLinfty_S1Tilde.mul hsol2.2.2.2.2.1).mul hΥ).mul
      (hc.memDetLinfty_CTilde.transpose.add (hw.memDetLinfty_S1Tilde.transpose.mul hΥT))))).sub
    ((hw.memDetLinfty_S2Tilde.mul (hR22T.memDetLinfty_inv hw.memDetLinfty_R22Tilde)).mul
      (hc.memDetLinfty_BTilde.transpose.add (hw.memDetLinfty_S2Tilde.transpose.mul hΥT)))).neg

theorem memDetLinfty_decoupledAdjointC {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {Υ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hsol1 : IsBackwardRiccati1Sol T c w Υ) : MemDetLinfty T (decoupledAdjointC c w Υ) :=
  let hΥ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  let hinv := memDetLinfty_inv_one_add_mul_swap hΥ hw.memDetLinfty_R11 hsol1.2.2.2.1
    hsol1.2.2.2.2.1
  (hinv.mul (hc.2.2.2.2.1.transpose.add (hw.memDetLinfty_S1.transpose.mul hΥ))).neg

theorem memDetLinfty_decoupledAdjointCTilde {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hsol1 : IsBackwardRiccati1Sol T c w Υ) (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde) :
    MemDetLinfty T (decoupledAdjointCTilde c w Υ ΥTilde) :=
  let hΥ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  let hΥT := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol2.1.continuousOn)
  let hinv := memDetLinfty_inv_one_add_mul_swap hΥ hw.memDetLinfty_R11Tilde hsol2.2.2.2.1
    hsol2.2.2.2.2.1
  (hinv.mul (hc.memDetLinfty_CTilde.transpose.add
    (hw.memDetLinfty_S1Tilde.transpose.mul hΥT))).neg

theorem memProgressiveL2_decoupledAdjointDrift [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    {Υ : ℝ → Matrix (Fin n) (Fin n) ℝ} {η β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hnh : IsAssumptionA2 ℱ P T w nh) (hR22 : IsUniformlyPosDefOn T w.R22)
    (hR22T : IsUniformlyPosDefOn T w.R22Tilde)
    (hsol1 : IsBackwardRiccati1Sol T c w Υ) {ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde)
    (hη : MemProgressiveL2 ℱ P T η) (hβ : MemProgressiveL2 ℱ P T β) :
    MemProgressiveL2 ℱ P T (decoupledAdjointDrift P w nh Υ η β) := by
  have hΥ : MemDetLinfty T Υ :=
    memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  have hq := hnh.2.2.1; have hr1 := hnh.2.2.2.1; have hr2 := hnh.2.2.2.2
  have hηf := hη.sub hη.expectedProcess; have hβf := hβ.sub hβ.expectedProcess
  have hr1f := hr1.sub hr1.expectedProcess; have hr2f := hr2.sub hr2.expectedProcess
  have hηm := hη.expectedProcess; have hβm := hβ.expectedProcess
  have hr1m := hr1.expectedProcess; have hr2m := hr2.expectedProcess
  have ht1 : MemProgressiveL2 ℱ P T (fun t ω ↦
      matVecMul (w.S1 (t : ℝ) * (1 + Υ (t : ℝ) * w.R11 (t : ℝ))⁻¹)
        (matVecMul (Υ (t : ℝ) * (w.S1 (t : ℝ))ᵀ) (η t ω - expectedProcess P η t) +
          matVecMul (Υ (t : ℝ)) (nh.rho1 t ω - expectedProcess P nh.rho1 t) -
          (β t ω - expectedProcess P β t))) :=
    ((hηf.matVecMul (hΥ.mul hnh.1.memDetLinfty_S1.transpose)).add
      (hr1f.matVecMul hΥ)).sub hβf |>.matVecMul (hnh.1.memDetLinfty_S1.mul hsol1.2.2.2.2.1)
  have ht2 : MemProgressiveL2 ℱ P T (fun t ω ↦
      matVecMul (w.S2 (t : ℝ) * (w.R22 (t : ℝ))⁻¹)
        (matVecMul (w.S2 (t : ℝ))ᵀ (η t ω - expectedProcess P η t) +
          (nh.rho2 t ω - expectedProcess P nh.rho2 t))) :=
    ((hηf.matVecMul hnh.1.memDetLinfty_S2.transpose).add hr2f).matVecMul
      (hnh.1.memDetLinfty_S2.mul (hR22.memDetLinfty_inv hnh.1.memDetLinfty_R22))
  have ht3 : MemProgressiveL2 ℱ P T (fun t ω ↦
      matVecMul (w.S1Tilde (t : ℝ) * (1 + Υ (t : ℝ) * w.R11Tilde (t : ℝ))⁻¹)
        (matVecMul (Υ (t : ℝ) * (w.S1Tilde (t : ℝ))ᵀ) (expectedProcess P η t) +
          matVecMul (Υ (t : ℝ)) (expectedProcess P nh.rho1 t) - expectedProcess P β t)) :=
    ((hηm.matVecMul (hΥ.mul hnh.1.memDetLinfty_S1Tilde.transpose)).add
      (hr1m.matVecMul hΥ)).sub hβm |>.matVecMul
        (hnh.1.memDetLinfty_S1Tilde.mul hsol2.2.2.2.2.1)
  have ht4 : MemProgressiveL2 ℱ P T (fun t ω ↦
      matVecMul (w.S2Tilde (t : ℝ) * (w.R22Tilde (t : ℝ))⁻¹)
        (matVecMul (w.S2Tilde (t : ℝ))ᵀ (expectedProcess P η t) +
          expectedProcess P nh.rho2 t)) :=
    ((hηm.matVecMul hnh.1.memDetLinfty_S2Tilde.transpose).add hr2m).matVecMul
      (hnh.1.memDetLinfty_S2Tilde.mul (hR22T.memDetLinfty_inv hnh.1.memDetLinfty_R22Tilde))
  exact (((ht1.add ht2).add ht3).add ht4).sub hq

theorem memProgressiveL2_decoupledAdjointDiff [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    {Υ : ℝ → Matrix (Fin n) (Fin n) ℝ} {η β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hnh : IsAssumptionA2 ℱ P T w nh) (hsol1 : IsBackwardRiccati1Sol T c w Υ)
    {ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ} (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde)
    (hη : MemProgressiveL2 ℱ P T η) (hβ : MemProgressiveL2 ℱ P T β) :
    MemProgressiveL2 ℱ P T (decoupledAdjointDiff P w nh Υ η β) := by
  have hΥ : MemDetLinfty T Υ :=
    memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  have hinv1 := memDetLinfty_inv_one_add_mul_swap hΥ hnh.1.memDetLinfty_R11 hsol1.2.2.2.1
    hsol1.2.2.2.2.1
  have hinv2 := memDetLinfty_inv_one_add_mul_swap hΥ hnh.1.memDetLinfty_R11Tilde hsol2.2.2.2.1
    hsol2.2.2.2.2.1
  have hr1 := hnh.2.2.2.1
  have hηf := hη.sub hη.expectedProcess; have hβf := hβ.sub hβ.expectedProcess
  have hr1f := hr1.sub hr1.expectedProcess
  have ht1 : MemProgressiveL2 ℱ P T (fun t ω ↦
      matVecMul ((1 + w.R11 (t : ℝ) * Υ (t : ℝ))⁻¹)
        (matVecMul (w.S1 (t : ℝ))ᵀ (η t ω - expectedProcess P η t) +
          (nh.rho1 t ω - expectedProcess P nh.rho1 t) +
          matVecMul (w.R11 (t : ℝ)) (β t ω - expectedProcess P β t))) :=
    (((hηf.matVecMul hnh.1.memDetLinfty_S1.transpose).add hr1f).add
      (hβf.matVecMul hnh.1.memDetLinfty_R11)).matVecMul hinv1
  have ht2 : MemProgressiveL2 ℱ P T (fun t ω ↦
      matVecMul ((1 + w.R11Tilde (t : ℝ) * Υ (t : ℝ))⁻¹)
        (matVecMul (w.S1Tilde (t : ℝ))ᵀ (expectedProcess P η t) + expectedProcess P nh.rho1 t +
          matVecMul (w.R11Tilde (t : ℝ)) (expectedProcess P β t))) :=
    (((hη.expectedProcess.matVecMul hnh.1.memDetLinfty_S1Tilde.transpose).add
      hr1.expectedProcess).add (hβ.expectedProcess.matVecMul
        hnh.1.memDetLinfty_R11Tilde)).matVecMul hinv2
  exact (ht1.add ht2).neg

/-- Existence and uniqueness for the decoupled adjoint mean-field SDE `\eqref{adjoint decouple}`
(`lines 1080–1095` of `main.tex`). -/
theorem existsUnique_isDecoupledAdjointSDESol (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ} {η β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hc : IsBoundedCoeffs T c) (hnh : IsAssumptionA2 ℱ P T w nh)
    (ha3 : IsAssumptionA3 hSW T c w) (hsol1 : IsBackwardRiccati1Sol T c w Υ)
    (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde)
    (hη : MemProgressiveL2 ℱ P T η) (hβ : MemProgressiveL2 ℱ P T β) :
    ∃ X, IsDecoupledAdjointSDESol hSW.isFilteredPreBrownian T c w nh Υ ΥTilde η β X ∧
      ∀ X', IsDecoupledAdjointSDESol hSW.isFilteredPreBrownian T c w nh Υ ΥTilde η β X' →
        ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X' t ω = X t ω := by
  have := hSW.isProbabilityMeasure
  have hR22 := isUniformlyPosDefOn_R22_of_isAssumptionA3 hSW hc hnh.1 ha3
  have hR22T := isUniformlyPosDefOn_R22Tilde_of_isAssumptionA3 hSW hc hnh.1 ha3
  have hA := memDetLinfty_decoupledAdjointA hc hnh.1 hR22 hsol1
  have hAT := memDetLinfty_decoupledAdjointATilde hc hnh.1 hR22T hsol1 hsol2
  have hAH := hAT.sub hA
  have hC := memDetLinfty_decoupledAdjointC hc hnh.1 hsol1
  have hCT := memDetLinfty_decoupledAdjointCTilde hc hnh.1 hsol1 hsol2
  have hCH := hCT.sub hC
  have hb := memProgressiveL2_decoupledAdjointDrift hnh hR22 hR22T hsol1 hsol2 hη hβ
  have hσ := memProgressiveL2_decoupledAdjointDiff hnh hsol1 hsol2 hη hβ
  obtain ⟨X, hX⟩ := exists_isMeanFieldLinearSDESol hSW.isFilteredPreBrownian hSW.ae_continuous
    hA hAH hC hCH hnh.2.1.neg hb hσ
  exact ⟨X, hX, fun X' hX' ↦ hX'.ae_eq_on_Icc hSW.ae_continuous hA hAH hC hCH hX⟩

end DecoupledAdjoint

end Papers.arxiv_2412_20650

end
