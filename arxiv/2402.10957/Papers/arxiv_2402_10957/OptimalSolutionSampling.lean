/-
Copyright (c) 2026 Joseph Hart, Bart van Bloemen Waanders, and the Formal Papers contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   "Hyper-differential sensitivity analysis with respect to model discrepancy: Posterior Optimal
   Solution Sampling", arXiv:2402.10957, https://arxiv.org/abs/2402.10957. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10957.DiscrepancySampling
public import Papers.arxiv_2402_10957.HessianProjectionAndLaplacian

import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
import Mathlib.Tactic.Ring

/-!
# Posterior Optimal Solution Action, Sampling, and Variance Scaling (`arXiv:2402.10957`)

Closed-form action of the post-optimality mixed-sensitivity matrix `B = ∇_{z,θ} J(z̃, 0)` on the
posterior mean and sample components (Section 4.5), low-rank orthogonal-projector sampling law for
`B θ̆` (Theorem 4.4 and Appendix B), and the uninformed-subspace prior-variance scaling identities
for `γ(z)` (Section 5.2) of Hart and van Bloemen Waanders (`arXiv:2402.10957`).

## Main declarations

- **Posterior optimal solution action & Theorem 4.4 (Section 4.5)**:
  `sensitivityMixedMatrix_mulVec_posteriorMeanFormula`,
  `sensitivityMixedMatrix_mulVec_posteriorHatVec`,
  `sensitivityMixedMatrix_mulVec_posteriorBreveVec`, `optimalBreveGammaMat`,
  `optimalBreveGammaMat_mul_inv_mul_transpose`, `hasLaw_B_mulVec_posteriorBreveVec_only`,
  `hasLaw_optimalBreveGammaMat`, `hasLaw_B_mulVec_posteriorBreveVec`.
- **Uninformed-subspace variance scaling (Section 5.2)**:
  `mem_orthogonal_dataCenteredSubspace_iff`,
  `deltaBreveGamma_of_transpose_mulVec_eq_zero`, `deltaBreveGamma_of_mem_orthogonal`,
  `deltaBreveGamma_laplacianPrecision_transpose_of_mem_orthogonal`,
  `deltaBreveGamma_laplacianPrecision_of_mem_orthogonal`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10957`):
- Section 4.5 (`Posterior optimal solution`): equations `\eqref{eqn:B_thetabar}`–
  `\eqref{eqn:B_theta_tilde}` and Theorem 4.4.
- Section 5.2 (`Optimization variable variance`, line 652): uninformed-subspace identity
  `γ(z) = √((z - z̃)ᵀ W_z⁻¹ (z - z̃)) = √α_z ‖E_z⁻¹ (z - z̃)‖_{M_z}`.
- Appendix B (lines 1067–1081): proof of Theorem 4.4.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2402_10957

/-! ### 1. Posterior Optimal Solution Action and Theorem 4.4 (Section 4.5) -/

section PosteriorOptimalSolution

variable {m n N : ℕ}

private lemma isSymm_cfc_sqrt_inv (W_z : Matrix (Fin n) (Fin n) ℝ) :
    ((CFC.sqrt W_z)⁻¹).IsSymm :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W_z)).isHermitian.isSymm.inv

private lemma vecMul_dotProduct_inv_mulVec {M_z : Matrix (Fin n) (Fin n) ℝ} (hMz : IsUnit M_z)
    (x y : Fin n → ℝ) : (x ᵥ* M_z) ⬝ᵥ (M_z⁻¹ *ᵥ y) = x ⬝ᵥ y := by
  have hdet : IsUnit M_z.det := (Matrix.isUnit_iff_isUnit_det M_z).mp hMz
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M_z hdet,
    Matrix.vecMul_one]

private lemma dotProduct_symm_mulVec {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (x y : Fin n → ℝ) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

/-- Action of `B = sensitivityMixedMatrix J_u J_uu S_z M_z ztilde` on the posterior mean `θ̄`
(`\eqref{eqn:B_thetabar}`, lines 539–541). -/
theorem sensitivityMixedMatrix_mulVec_posteriorMeanFormula (α_d : ℝ)
    (W_u M_u : Matrix (Fin m) (Fin m) ℝ) {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hWz : W_z.IsSymm) (hMz : IsUnit M_z)
    (J_u : Fin m → ℝ) (J_uu : Matrix (Fin m) (Fin m) ℝ) (S_z : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) (Γ : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (d : Fin N × Fin m → ℝ) :
    sensitivityMixedMatrix J_u J_uu S_z M_z ztilde *ᵥ
        posteriorMeanFormula α_d W_u M_u W_z M_z z ztilde Γ μ d =
      α_d⁻¹ • ((S_zᵀ * J_uu) *ᵥ
        ∑ ℓ : Fin N,
          (let u_ℓ := precondDataU W_u M_u (fun r ↦ d (ℓ, r))
           u_ℓ - ∑ i : Fin N,
             let g_i : Fin N → ℝ := fun r ↦ Γ r i
             (meanScalarB W_z z ztilde (z ℓ) g_i * ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ g_i)) •
               shiftedDataU α_d (μ i) W_u M_u u_ℓ)) +
      α_d⁻¹ • ∑ ℓ : Fin N,
        (J_u ⬝ᵥ precondDataU W_u M_u (fun r ↦ d (ℓ, r))) • (W_z⁻¹ *ᵥ (z ℓ - ztilde)) -
      α_d⁻¹ • ∑ ℓ : Fin N, ∑ i : Fin N,
        (let u_ℓ := precondDataU W_u M_u (fun r ↦ d (ℓ, r))
         let g_i : Fin N → ℝ := fun r ↦ Γ r i
         let u_iℓ := shiftedDataU α_d (μ i) W_u M_u u_ℓ
         (meanScalarB W_z z ztilde (z ℓ) g_i * (J_u ⬝ᵥ u_iℓ)) •
           (W_z⁻¹ *ᵥ gramVecY z ztilde g_i)) := by
  have hdet : IsUnit M_z.det := (Matrix.isUnit_iff_isUnit_det M_z).mp hMz
  have hMz_cancel : ∀ v : Fin n → ℝ, M_z *ᵥ (M_z⁻¹ *ᵥ v) = v := fun v ↦ by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv M_z hdet, one_mulVec]
  rw [posteriorMeanFormula_def, mulVec_smul, mulVec_sum]
  have hterm : ∀ ℓ : Fin N,
      sensitivityMixedMatrix J_u J_uu S_z M_z ztilde *ᵥ
        (let u_ℓ := precondDataU W_u M_u (fun r ↦ d (ℓ, r))
         vec2 (meanScalarA W_z ztilde (z ℓ) • u_ℓ)
           (kronVec u_ℓ (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ (z ℓ - ztilde)))) -
         ∑ i : Fin N,
           let g_i : Fin N → ℝ := fun r ↦ Γ r i
           let u_iℓ := shiftedDataU α_d (μ i) W_u M_u u_ℓ
           meanScalarB W_z z ztilde (z ℓ) g_i •
             vec2 (gramScalarS W_z z ztilde g_i • u_iℓ)
               (kronVec u_iℓ (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ gramVecY z ztilde g_i)))) =
      ((S_zᵀ * J_uu) *ᵥ
        (let u_ℓ := precondDataU W_u M_u (fun r ↦ d (ℓ, r))
         u_ℓ - ∑ i : Fin N,
           let g_i : Fin N → ℝ := fun r ↦ Γ r i
           (meanScalarB W_z z ztilde (z ℓ) g_i * ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ g_i)) •
             shiftedDataU α_d (μ i) W_u M_u u_ℓ)) +
      (J_u ⬝ᵥ precondDataU W_u M_u (fun r ↦ d (ℓ, r))) • (W_z⁻¹ *ᵥ (z ℓ - ztilde)) -
      ∑ i : Fin N,
        (let u_ℓ := precondDataU W_u M_u (fun r ↦ d (ℓ, r))
         let g_i : Fin N → ℝ := fun r ↦ Γ r i
         let u_iℓ := shiftedDataU α_d (μ i) W_u M_u u_ℓ
         (meanScalarB W_z z ztilde (z ℓ) g_i * (J_u ⬝ᵥ u_iℓ)) •
           (W_z⁻¹ *ᵥ gramVecY z ztilde g_i)) := fun ℓ ↦ by
    let B := sensitivityMixedMatrix J_u J_uu S_z M_z ztilde
    let u_ℓ := precondDataU W_u M_u (fun r ↦ d (ℓ, r))
    have h1 : B *ᵥ vec2 (meanScalarA W_z ztilde (z ℓ) • u_ℓ)
        (kronVec u_ℓ (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ (z ℓ - ztilde)))) =
        (S_zᵀ * J_uu) *ᵥ u_ℓ + (J_u ⬝ᵥ u_ℓ) • (W_z⁻¹ *ᵥ (z ℓ - ztilde)) := by
      dsimp only [B]
      rw [sensitivityMixedMatrix_mulVec_vec2_kronVec, vecMul_dotProduct_inv_mulVec hMz, hMz_cancel,
        meanScalarA_def, sub_add_cancel, one_smul]
    have hinner : ∀ i : Fin N,
        B *ᵥ (meanScalarB W_z z ztilde (z ℓ) (fun r ↦ Γ r i) •
          vec2 (gramScalarS W_z z ztilde (fun r ↦ Γ r i) • shiftedDataU α_d (μ i) W_u M_u u_ℓ)
            (kronVec (shiftedDataU α_d (μ i) W_u M_u u_ℓ)
              (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ gramVecY z ztilde (fun r ↦ Γ r i))))) =
        (S_zᵀ * J_uu) *ᵥ
          ((meanScalarB W_z z ztilde (z ℓ) (fun r ↦ Γ r i) *
            ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ fun r ↦ Γ r i)) •
            shiftedDataU α_d (μ i) W_u M_u u_ℓ) +
        (meanScalarB W_z z ztilde (z ℓ) (fun r ↦ Γ r i) *
          (J_u ⬝ᵥ shiftedDataU α_d (μ i) W_u M_u u_ℓ)) •
          (W_z⁻¹ *ᵥ gramVecY z ztilde (fun r ↦ Γ r i)) := fun i ↦ by
      dsimp only [B]
      rw [mulVec_smul, sensitivityMixedMatrix_mulVec_vec2_kronVec,
        vecMul_dotProduct_inv_mulVec hMz, hMz_cancel, gramScalarS_def,
        dotProduct_symm_mulVec hWz.inv ztilde, sub_add_cancel, smul_add, smul_smul, smul_smul,
        mulVec_smul]
    change B *ᵥ (vec2 (meanScalarA W_z ztilde (z ℓ) • u_ℓ)
        (kronVec u_ℓ (M_z⁻¹ *ᵥ (W_z⁻¹ *ᵥ (z ℓ - ztilde)))) - ∑ i : Fin N, _) =
      (S_zᵀ * J_uu) *ᵥ (u_ℓ - ∑ i : Fin N, _) + (J_u ⬝ᵥ u_ℓ) • (W_z⁻¹ *ᵥ (z ℓ - ztilde)) -
      ∑ i : Fin N, _
    rw [Matrix.mulVec_sub B, h1, Matrix.mulVec_sum B, Finset.sum_congr rfl fun i _ ↦ hinner i,
      Finset.sum_add_distrib, Matrix.mulVec_sub (S_zᵀ * J_uu), Matrix.mulVec_sum (S_zᵀ * J_uu)]
    ext r
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← mulVec_sum, smul_sub, smul_add]

/-- Action of `B = sensitivityMixedMatrix J_u J_uu S_z M_z ztilde` on the data-informed sample
component `θ̂` (`\eqref{eqn:B_thetahat}`, line 545). -/
theorem sensitivityMixedMatrix_mulVec_posteriorHatVec (α_d : ℝ)
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} (hWz : W_z.IsSymm) (hMz : IsUnit M_z)
    (J_u : Fin m → ℝ) (J_uu : Matrix (Fin m) (Fin m) ℝ) (S_z : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) (Γ : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (u_hat : Fin N → Fin m → ℝ) :
    sensitivityMixedMatrix J_u J_uu S_z M_z ztilde *ᵥ
        posteriorHatVec α_d W_z M_z z ztilde Γ μ u_hat =
      Real.sqrt α_d • ((S_zᵀ * J_uu) *ᵥ
        ∑ i : Fin N,
          (((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ fun r ↦ Γ r i) / Real.sqrt (μ i)) • u_hat i) +
      Real.sqrt α_d • ∑ i : Fin N,
        ((J_u ⬝ᵥ u_hat i) / Real.sqrt (μ i)) •
          (W_z⁻¹ *ᵥ gramVecY z ztilde (fun r ↦ Γ r i)) := by
  have hdet : IsUnit M_z.det := (Matrix.isUnit_iff_isUnit_det M_z).mp hMz
  have hMz_cancel : ∀ v : Fin n → ℝ, M_z *ᵥ (M_z⁻¹ *ᵥ v) = v := fun v ↦ by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv M_z hdet, one_mulVec]
  rw [posteriorHatVec_def, mulVec_smul, mulVec_sum, mulVec_sum, ← smul_add]
  congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [mulVec_smul, sensitivityMixedMatrix_mulVec_vec2_kronVec,
    vecMul_dotProduct_inv_mulVec hMz, hMz_cancel, gramScalarS_def,
    dotProduct_symm_mulVec hWz.inv ztilde, sub_add_cancel, smul_add, smul_smul, smul_smul,
    mulVec_smul]
  simp only [div_eq_inv_mul]

/-- Action of `B = sensitivityMixedMatrix J_u J_uu S_z M_z ztilde` on the complement sample
component `θ̆` (`\eqref{eqn:B_thetatilde}`, line 550): the `S_zᵀ * J_uu` term cancels
identically. -/
theorem sensitivityMixedMatrix_mulVec_posteriorBreveVec (W_z : Matrix (Fin n) (Fin n) ℝ)
    {M_z : Matrix (Fin n) (Fin n) ℝ} (hMz : IsUnit M_z)
    (J_u : Fin m → ℝ) (J_uu : Matrix (Fin m) (Fin m) ℝ) (S_z : Matrix (Fin m) (Fin n) ℝ)
    (ztilde : Fin n → ℝ) (z_breve : Fin (n - N + 1) → Fin n → ℝ)
    (u_breve : Fin (n - N + 1) → Fin m → ℝ) :
    sensitivityMixedMatrix J_u J_uu S_z M_z ztilde *ᵥ
        posteriorBreveVec W_z M_z ztilde z_breve u_breve =
      ∑ k : Fin (n - N + 1), (J_u ⬝ᵥ u_breve k) • ((CFC.sqrt W_z)⁻¹ *ᵥ z_breve k) := by
  have hdet : IsUnit M_z.det := (Matrix.isUnit_iff_isUnit_det M_z).mp hMz
  rw [posteriorBreveVec_def, mulVec_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sensitivityMixedMatrix_mulVec_vec2_kronVec, breveVecY_def,
    vecMul_dotProduct_inv_mulVec hMz, breveScalarS_def, neg_add_cancel, zero_smul, zero_add,
    mulVec_mulVec, Matrix.mul_nonsing_inv M_z hdet, one_mulVec]

/-- Efficient sampling matrix
`Γ(z) = √(∇_u J W_u⁻¹ ∇_u Jᵀ) (I_n - W_z⁻¹ Z_c (Z_cᵀ W_z⁻¹ Z_c)⁻¹ Z_cᵀ)`
for `B θ̆` in Theorem 4.4 (`\eqref{eqn:B_theta_tilde}`, line 560). -/
def optimalBreveGammaMat (W_u : Matrix (Fin m) (Fin m) ℝ) (W_z : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) (J_u : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let Zc := centeredDataMatrix z ztilde
  Real.sqrt (J_u ⬝ᵥ (W_u⁻¹ *ᵥ J_u)) • (1 - W_z⁻¹ * Zc * (Zcᵀ * W_z⁻¹ * Zc)⁻¹ * Zcᵀ)

/-- Definitional unfolding of `optimalBreveGammaMat`. -/
theorem optimalBreveGammaMat_def (W_u : Matrix (Fin m) (Fin m) ℝ)
    (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (J_u : Fin m → ℝ) :
    optimalBreveGammaMat W_u W_z z ztilde J_u =
      let Zc := centeredDataMatrix z ztilde
      Real.sqrt (J_u ⬝ᵥ (W_u⁻¹ *ᵥ J_u)) • (1 - W_z⁻¹ * Zc * (Zcᵀ * W_z⁻¹ * Zc)⁻¹ * Zcᵀ) := by
  rfl

/-- Covariance congruence identity
`Γ(z) * W_z⁻¹ * Γ(z)ᵀ = (J_uᵀ W_u⁻¹ J_u) • (W_z⁻¹ - W_z⁻¹ Z_c (Z_cᵀ W_z⁻¹ Z_c)⁻¹ Z_cᵀ W_z⁻¹)`. -/
theorem optimalBreveGammaMat_mul_inv_mul_transpose
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    (hWu : W_u.PosDef) (hWz : W_z.PosDef) (hz : LinearIndependent ℝ z) (hN : 0 < N)
    (hz0 : z ⟨0, hN⟩ = ztilde) (J_u : Fin m → ℝ) :
    let Zc := centeredDataMatrix z ztilde
    optimalBreveGammaMat W_u W_z z ztilde J_u * W_z⁻¹ *
        (optimalBreveGammaMat W_u W_z z ztilde J_u)ᵀ =
      (J_u ⬝ᵥ (W_u⁻¹ *ᵥ J_u)) •
        (W_z⁻¹ - W_z⁻¹ * Zc * (Zcᵀ * W_z⁻¹ * Zc)⁻¹ * Zcᵀ * W_z⁻¹) := by
  intro Zc
  let Gc := Zcᵀ * W_z⁻¹ * Zc
  have hGc : Gc.PosDef := posDef_centeredDataGram hWz hz hN hz0
  have hGc_det : IsUnit Gc.det := (Matrix.isUnit_iff_isUnit_det Gc).mp hGc.isUnit
  have hGc_inv_symm : (Gc⁻¹).IsSymm := hGc.inv.isHermitian.isSymm
  have hWz_inv_symm : (W_z⁻¹).IsSymm := hWz.inv.isHermitian.isSymm
  have hc_nn : 0 ≤ J_u ⬝ᵥ (W_u⁻¹ *ᵥ J_u) := hWu.inv.posSemidef.dotProduct_mulVec_nonneg J_u
  rw [optimalBreveGammaMat_def]
  change (Real.sqrt (J_u ⬝ᵥ (W_u⁻¹ *ᵥ J_u)) • (1 - W_z⁻¹ * Zc * Gc⁻¹ * Zcᵀ)) * W_z⁻¹ *
      (Real.sqrt (J_u ⬝ᵥ (W_u⁻¹ *ᵥ J_u)) • (1 - W_z⁻¹ * Zc * Gc⁻¹ * Zcᵀ))ᵀ =
    (J_u ⬝ᵥ (W_u⁻¹ *ᵥ J_u)) • (W_z⁻¹ - W_z⁻¹ * Zc * Gc⁻¹ * Zcᵀ * W_z⁻¹)
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Real.mul_self_sqrt hc_nn]
  congr 1
  have hQt : (1 - W_z⁻¹ * Zc * Gc⁻¹ * Zcᵀ)ᵀ = 1 - Zc * Gc⁻¹ * Zcᵀ * W_z⁻¹ := by
    simp only [Matrix.transpose_sub, transpose_one, Matrix.transpose_mul, transpose_transpose,
      hGc_inv_symm.eq, hWz_inv_symm.eq, Matrix.mul_assoc]
  rw [hQt, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  have hcancel : (W_z⁻¹ * Zc * Gc⁻¹ * Zcᵀ * W_z⁻¹) * (Zc * Gc⁻¹ * Zcᵀ * W_z⁻¹) =
      W_z⁻¹ * Zc * Gc⁻¹ * Zcᵀ * W_z⁻¹ := by
    calc (W_z⁻¹ * Zc * Gc⁻¹ * Zcᵀ * W_z⁻¹) * (Zc * Gc⁻¹ * Zcᵀ * W_z⁻¹)
      _ = W_z⁻¹ * Zc * (Gc⁻¹ * (Zcᵀ * W_z⁻¹ * Zc)) * Gc⁻¹ * Zcᵀ * W_z⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = W_z⁻¹ * Zc * Gc⁻¹ * Zcᵀ * W_z⁻¹ := by
          change W_z⁻¹ * Zc * (Gc⁻¹ * Gc) * Gc⁻¹ * Zcᵀ * W_z⁻¹ = _
          rw [Matrix.nonsing_inv_mul Gc hGc_det, Matrix.mul_one]
  rw [hcancel]
  simp only [Matrix.mul_assoc]
  rw [sub_self, sub_zero]

private lemma vecMulVec_mul_mul_transpose (a : Fin n → ℝ) (b : Fin m → ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) :
    vecMulVec a b * S * (vecMulVec a b)ᵀ = (b ⬝ᵥ (S *ᵥ b)) • vecMulVec a a := by
  ext r s
  simp only [Matrix.mul_apply, transpose_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Gaussian law of `B *ᵥ posteriorBreveVec` for i.i.d. `u_breve k ~ N(0, W_u⁻¹)`
(Theorem 4.4, LHS). -/
theorem hasLaw_B_mulVec_posteriorBreveVec_only {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hWu : W_u.PosDef) (hWz : W_z.PosDef) (hMz : IsUnit M_z)
    (hz : LinearIndependent ℝ z) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (hb : IsComplementBasis W_z z ztilde z_breve)
    (J_u : Fin m → ℝ) (J_uu : Matrix (Fin m) (Fin m) ℝ) (S_z : Matrix (Fin m) (Fin n) ℝ)
    {u_breve : Fin (n - N + 1) → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun u_breve P)
    (hu : ∀ k, HasLaw (u_breve k) (multivariateGaussian 0 W_u⁻¹) P) :
    let Zc := centeredDataMatrix z ztilde
    HasLaw
      (fun ω ↦ WithLp.toLp 2
        (sensitivityMixedMatrix J_u J_uu S_z M_z ztilde *ᵥ
          posteriorBreveVec W_z M_z ztilde z_breve (fun k ↦ (u_breve k ω).ofLp)))
      (multivariateGaussian 0
        ((J_u ⬝ᵥ (W_u⁻¹ *ᵥ J_u)) •
          (W_z⁻¹ - W_z⁻¹ * Zc * (Zcᵀ * W_z⁻¹ * Zc)⁻¹ * Zcᵀ * W_z⁻¹))) P := by
  intro Zc
  let L : Fin (n - N + 1) → Matrix (Fin n) (Fin m) ℝ :=
    fun k ↦ vecMulVec ((CFC.sqrt W_z)⁻¹ *ᵥ z_breve k) J_u
  let Y : Fin (n - N + 1) → Ω → EuclideanSpace ℝ (Fin n) :=
    fun k ω ↦ (L k).toEuclideanLin (u_breve k ω)
  have hS : W_u⁻¹.PosSemidef := hWu.inv.posSemidef
  have hmeas : ∀ k, Measurable (fun x ↦ (L k).toEuclideanLin x) :=
    fun k ↦ (L k).toEuclideanLin.toContinuousLinearMap.measurable
  have hindep_Y : iIndepFun Y P := hindep.comp (fun k x ↦ (L k).toEuclideanLin x) hmeas
  have hY_law : ∀ k, HasLaw (Y k) (multivariateGaussian 0 (L k * W_u⁻¹ * (L k)ᵀ)) P := fun k ↦ by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin m)) hS (L k) 0
    simp only [map_zero, add_zero] at hmap
    refine ⟨(hmeas k).aemeasurable.comp_aemeasurable (hu k).aemeasurable, ?_⟩
    change Measure.map ((fun x ↦ (L k).toEuclideanLin x) ∘ u_breve k) P = _
    rw [← AEMeasurable.map_map_of_aemeasurable (hmeas k).aemeasurable (hu k).aemeasurable,
      (hu k).map_eq, hmap]
  have hY_psd : ∀ k, (L k * W_u⁻¹ * (L k)ᵀ).PosSemidef := fun k ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same (L k)
  have hsum := hindep_Y.hasLaw_sum_multivariateGaussian_zero hY_law hY_psd
  have hfun : (∑ k : Fin (n - N + 1), Y k) =
      fun ω ↦ WithLp.toLp 2
        (sensitivityMixedMatrix J_u J_uu S_z M_z ztilde *ᵥ
          posteriorBreveVec W_z M_z ztilde z_breve (fun k ↦ (u_breve k ω).ofLp)) := by
    funext ω
    rw [sensitivityMixedMatrix_mulVec_posteriorBreveVec W_z hMz]
    ext r
    simp only [Finset.sum_apply, Y, L, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_sum, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, vecMulVec_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  have hS_inv : (CFC.sqrt W_z)⁻¹ = hWz.invSqrt := hWz.invSqrt_def.symm
  have houter : ∀ k : Fin (n - N + 1),
      vecMulVec ((CFC.sqrt W_z)⁻¹ *ᵥ z_breve k) ((CFC.sqrt W_z)⁻¹ *ᵥ z_breve k) =
        (CFC.sqrt W_z)⁻¹ * vecMulVec (z_breve k) (z_breve k) * (CFC.sqrt W_z)⁻¹ := fun k ↦ by
    ext r s
    have hsymm := isSymm_cfc_sqrt_inv W_z
    simp only [vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← hsymm.apply s a]
    ring
  have hcov : (∑ k : Fin (n - N + 1), L k * W_u⁻¹ * (L k)ᵀ) =
      (J_u ⬝ᵥ (W_u⁻¹ *ᵥ J_u)) •
        (W_z⁻¹ - W_z⁻¹ * Zc * (Zcᵀ * W_z⁻¹ * Zc)⁻¹ * Zcᵀ * W_z⁻¹) := by
    have hL : ∀ k, L k * W_u⁻¹ * (L k)ᵀ =
        (J_u ⬝ᵥ (W_u⁻¹ *ᵥ J_u)) •
          ((CFC.sqrt W_z)⁻¹ * vecMulVec (z_breve k) (z_breve k) * (CFC.sqrt W_z)⁻¹) := fun k ↦ by
      rw [vecMulVec_mul_mul_transpose, houter k]
    rw [Finset.sum_congr rfl fun k _ ↦ hL k, ← Finset.smul_sum]
    congr 1
    have hsum_mul : (∑ k : Fin (n - N + 1),
        (CFC.sqrt W_z)⁻¹ * vecMulVec (z_breve k) (z_breve k) * (CFC.sqrt W_z)⁻¹) =
      (CFC.sqrt W_z)⁻¹ * (∑ k : Fin (n - N + 1), vecMulVec (z_breve k) (z_breve k)) *
        (CFC.sqrt W_z)⁻¹ := by rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [hsum_mul, sum_vecMulVec_z_breve_eq hWz hz hN hz0 hb]
    let M := (CFC.sqrt W_z)⁻¹ * Zc
    change (CFC.sqrt W_z)⁻¹ * (1 - M * (Mᵀ * M)⁻¹ * Mᵀ) * (CFC.sqrt W_z)⁻¹ = _
    have hMtM : Mᵀ * M = Zcᵀ * W_z⁻¹ * Zc := by
      calc Mᵀ * M
        _ = Zcᵀ * (hWz.invSqrt * hWz.invSqrt) * Zc := by
            simp only [M, Matrix.transpose_mul, hS_inv, hWz.isSymm_invSqrt.eq, Matrix.mul_assoc]
        _ = Zcᵀ * W_z⁻¹ * Zc := by rw [hWz.invSqrt_mul_invSqrt]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hMtM]
    have h1 : (CFC.sqrt W_z)⁻¹ * (CFC.sqrt W_z)⁻¹ = W_z⁻¹ := by
      rw [hS_inv, hWz.invSqrt_mul_invSqrt]
    have h2 : (CFC.sqrt W_z)⁻¹ * M = W_z⁻¹ * Zc := by dsimp only [M]; rw [← Matrix.mul_assoc, h1]
    have h3 : Mᵀ * (CFC.sqrt W_z)⁻¹ = Zcᵀ * W_z⁻¹ := by
      dsimp only [M]
      rw [Matrix.transpose_mul, (isSymm_cfc_sqrt_inv W_z).eq, Matrix.mul_assoc, h1]
    rw [h1]; congr 1
    calc (CFC.sqrt W_z)⁻¹ * (M * (Zcᵀ * W_z⁻¹ * Zc)⁻¹ * Mᵀ) * (CFC.sqrt W_z)⁻¹
      _ = ((CFC.sqrt W_z)⁻¹ * M) * (Zcᵀ * W_z⁻¹ * Zc)⁻¹ * (Mᵀ * (CFC.sqrt W_z)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = W_z⁻¹ * Zc * (Zcᵀ * W_z⁻¹ * Zc)⁻¹ * Zcᵀ * W_z⁻¹ := by
          rw [h2, h3]; simp only [Matrix.mul_assoc]
  rwa [hfun, hcov] at hsum

/-- Gaussian law of `Γ(z) ν_z` for `ν_z ~ N(0, W_z⁻¹)` (Theorem 4.4, RHS). -/
theorem hasLaw_optimalBreveGammaMat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    (hWu : W_u.PosDef) (hWz : W_z.PosDef) (hz : LinearIndependent ℝ z) (hN : 0 < N)
    (hz0 : z ⟨0, hN⟩ = ztilde) (J_u : Fin m → ℝ)
    {ν_z : Ω → EuclideanSpace ℝ (Fin n)}
    (hν : HasLaw ν_z (multivariateGaussian 0 W_z⁻¹) P) :
    let Zc := centeredDataMatrix z ztilde
    HasLaw (fun ω ↦ (optimalBreveGammaMat W_u W_z z ztilde J_u).toEuclideanLin (ν_z ω))
      (multivariateGaussian 0
        ((J_u ⬝ᵥ (W_u⁻¹ *ᵥ J_u)) •
          (W_z⁻¹ - W_z⁻¹ * Zc * (Zcᵀ * W_z⁻¹ * Zc)⁻¹ * Zcᵀ * W_z⁻¹))) P := by
  intro Zc
  let Γ_mat := optimalBreveGammaMat W_u W_z z ztilde J_u
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) hWz.inv.posSemidef Γ_mat 0
  simp only [map_zero, add_zero] at hmap
  rw [optimalBreveGammaMat_mul_inv_mul_transpose hWu hWz hz hN hz0 J_u] at hmap
  have hmeas : Measurable (fun x ↦ Γ_mat.toEuclideanLin x) :=
    Γ_mat.toEuclideanLin.toContinuousLinearMap.measurable
  refine ⟨hmeas.aemeasurable.comp_aemeasurable hν.aemeasurable, ?_⟩
  change Measure.map ((fun x ↦ Γ_mat.toEuclideanLin x) ∘ ν_z) P = _
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hν.aemeasurable, hν.map_eq, hmap]

/-- **Theorem 4.4**: `B θ̆` and `Γ(z) ν_z` share the exact centered
Gaussian law `N(0, (∇_u J W_u⁻¹ ∇_u Jᵀ) (W_z⁻¹ - W_z⁻¹ Z_c (Z_cᵀ W_z⁻¹ Z_c)⁻¹ Z_cᵀ W_z⁻¹))`
and hence have identical distributions. -/
theorem hasLaw_B_mulVec_posteriorBreveVec
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hWu : W_u.PosDef) (hWz : W_z.PosDef) (hMz : IsUnit M_z)
    (hz : LinearIndependent ℝ z) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (hb : IsComplementBasis W_z z ztilde z_breve)
    (J_u : Fin m → ℝ) (J_uu : Matrix (Fin m) (Fin m) ℝ) (S_z : Matrix (Fin m) (Fin n) ℝ)
    {u_breve : Fin (n - N + 1) → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun u_breve P)
    (hu : ∀ k, HasLaw (u_breve k) (multivariateGaussian 0 W_u⁻¹) P)
    {ν_z : Ω' → EuclideanSpace ℝ (Fin n)}
    (hν : HasLaw ν_z (multivariateGaussian 0 W_z⁻¹) P') :
    let Zc := centeredDataMatrix z ztilde
    let S_B := (J_u ⬝ᵥ (W_u⁻¹ *ᵥ J_u)) •
      (W_z⁻¹ - W_z⁻¹ * Zc * (Zcᵀ * W_z⁻¹ * Zc)⁻¹ * Zcᵀ * W_z⁻¹)
    HasLaw
        (fun ω ↦ WithLp.toLp 2
          (sensitivityMixedMatrix J_u J_uu S_z M_z ztilde *ᵥ
            posteriorBreveVec W_z M_z ztilde z_breve (fun k ↦ (u_breve k ω).ofLp)))
        (multivariateGaussian 0 S_B) P ∧
      HasLaw (fun ω ↦ (optimalBreveGammaMat W_u W_z z ztilde J_u).toEuclideanLin (ν_z ω))
        (multivariateGaussian 0 S_B) P' ∧
      P.map (fun ω ↦ WithLp.toLp 2
          (sensitivityMixedMatrix J_u J_uu S_z M_z ztilde *ᵥ
            posteriorBreveVec W_z M_z ztilde z_breve (fun k ↦ (u_breve k ω).ofLp))) =
        P'.map (fun ω ↦ (optimalBreveGammaMat W_u W_z z ztilde J_u).toEuclideanLin (ν_z ω)) := by
  intro Zc S_B
  have h₁ := hasLaw_B_mulVec_posteriorBreveVec_only hWu hWz hMz hz hN hz0 hb J_u J_uu S_z hindep hu
  have h₂ := hasLaw_optimalBreveGammaMat hWu hWz hz hN hz0 J_u hν
  exact ⟨h₁, h₂, h₁.map_eq.trans h₂.map_eq.symm⟩

end PosteriorOptimalSolution

/-! ### 2. Uninformed-Subspace Variance Scaling (Section 5.2) -/

section UninformedSubspaceScaling

variable {n N : ℕ}

/-- Equivalence between `W_z^{-1/2} (z_eval - z̃) ∈ (dataCenteredSubspace W_z z ztilde)ᗮ` and
`Z_cᵀ W_z⁻¹ (z_eval - z̃) = 0`. -/
theorem mem_orthogonal_dataCenteredSubspace_iff {W_z : Matrix (Fin n) (Fin n) ℝ}
    (hWz : W_z.PosDef) (z : Fin N → Fin n → ℝ) (ztilde z_eval : Fin n → ℝ) :
    WithLp.toLp 2 ((CFC.sqrt W_z)⁻¹ *ᵥ (z_eval - ztilde)) ∈
        (dataCenteredSubspace W_z z ztilde)ᗮ ↔
      (centeredDataMatrix z ztilde)ᵀ *ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde)) = 0 := by
  have hS : (CFC.sqrt W_z)⁻¹ = hWz.invSqrt := hWz.invSqrt_def.symm
  have hj_entry : ∀ j : Fin (N - 1),
      ((centeredDataMatrix z ztilde)ᵀ *ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))) j =
        ⟪WithLp.toLp 2 ((CFC.sqrt W_z)⁻¹ *ᵥ (z ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ - ztilde)),
          WithLp.toLp 2 ((CFC.sqrt W_z)⁻¹ *ᵥ (z_eval - ztilde))⟫ := fun j ↦ by
    have hdot :
        ((CFC.sqrt W_z)⁻¹ *ᵥ (z ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ - ztilde)) ⬝ᵥ
            ((CFC.sqrt W_z)⁻¹ *ᵥ (z_eval - ztilde)) =
          (z ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ - ztilde) ⬝ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde)) := by
      rw [hS, ← Matrix.vecMul_transpose, hWz.isSymm_invSqrt.eq, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, hWz.invSqrt_mul_invSqrt, ← Matrix.dotProduct_mulVec]
    have hinner :
        ⟪WithLp.toLp 2 ((CFC.sqrt W_z)⁻¹ *ᵥ (z ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ - ztilde)),
          WithLp.toLp 2 ((CFC.sqrt W_z)⁻¹ *ᵥ (z_eval - ztilde))⟫ =
        ((CFC.sqrt W_z)⁻¹ *ᵥ (z ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ - ztilde)) ⬝ᵥ
          ((CFC.sqrt W_z)⁻¹ *ᵥ (z_eval - ztilde)) := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hinner, hdot]; simp [mulVec, dotProduct]
  constructor
  · intro hmem; ext j; rw [Pi.zero_apply, hj_entry j]
    exact (Submodule.mem_orthogonal _ _).mp hmem _
      (by rw [dataCenteredSubspace_def]; exact Submodule.subset_span ⟨j, rfl⟩)
  · intro hzero; rw [Submodule.mem_orthogonal]; intro u hu; rw [dataCenteredSubspace_def] at hu
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun a x _ hx ↦ by simp [inner_smul_left, hx]) hu
    rintro _ ⟨j, rfl⟩
    rw [← hj_entry j, hzero, Pi.zero_apply]

/-- When `Z_cᵀ W_z⁻¹ (z_eval - z̃) = 0`, `γ(z_eval)` simplifies to
`√((z_eval - z̃)ᵀ W_z⁻¹ (z_eval - z̃))` (Section 5.2, line 652). -/
theorem deltaBreveGamma_of_transpose_mulVec_eq_zero (W_z : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin N → Fin n → ℝ) (ztilde z_eval : Fin n → ℝ)
    (hZc0 : (centeredDataMatrix z ztilde)ᵀ *ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde)) = 0) :
    deltaBreveGamma W_z z ztilde z_eval =
      Real.sqrt ((z_eval - ztilde) ⬝ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))) := by
  rw [deltaBreveGamma_def, deltaBreveGammaSq_def]
  dsimp only
  have hkill : (W_z⁻¹ * centeredDataMatrix z ztilde *
      ((centeredDataMatrix z ztilde)ᵀ * W_z⁻¹ * centeredDataMatrix z ztilde)⁻¹ *
      (centeredDataMatrix z ztilde)ᵀ * W_z⁻¹) *ᵥ (z_eval - ztilde) = 0 := by
    simp only [Matrix.mul_assoc, ← mulVec_mulVec, hZc0, mulVec_zero]
  rw [sub_mulVec, hkill, sub_zero]

/-- On the `(n - N + 1)`-dimensional data-uninformed subspace, `γ(z_eval)` reduces to
`√((z_eval - z̃)ᵀ W_z⁻¹ (z_eval - z̃))` (Section 5.2, line 652). -/
theorem deltaBreveGamma_of_mem_orthogonal {W_z : Matrix (Fin n) (Fin n) ℝ}
    (hWz : W_z.PosDef) (z : Fin N → Fin n → ℝ) (ztilde z_eval : Fin n → ℝ)
    (horth : WithLp.toLp 2 ((CFC.sqrt W_z)⁻¹ *ᵥ (z_eval - ztilde)) ∈
      (dataCenteredSubspace W_z z ztilde)ᗮ) :
    deltaBreveGamma W_z z ztilde z_eval =
      Real.sqrt ((z_eval - ztilde) ⬝ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))) :=
  deltaBreveGamma_of_transpose_mulVec_eq_zero W_z z ztilde z_eval
    ((mem_orthogonal_dataCenteredSubspace_iff hWz z ztilde z_eval).mp horth)

private lemma laplacianPrecision_inv_eq {α_z β_z : ℝ} {K_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hα : 0 < α_z) (hMz : IsUnit M_z) (hEz : IsUnit (laplacianOp β_z K_z M_z)) :
    (laplacianPrecision α_z β_z K_z M_z)⁻¹ =
      α_z • ((laplacianOp β_z K_z M_z)⁻¹ * M_z * ((laplacianOp β_z K_z M_z)⁻¹)ᵀ) := by
  let E := laplacianOp β_z K_z M_z
  have hM_det : IsUnit M_z.det := (Matrix.isUnit_iff_isUnit_det M_z).mp hMz
  have hE_det : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).mp hEz
  have hEtEinv : E⁻¹ᵀ * Eᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv E hE_det, transpose_one]
  rw [laplacianPrecision_def]
  refine Matrix.inv_eq_left_inv ?_
  calc (α_z • (E⁻¹ * M_z * E⁻¹ᵀ)) * (α_z⁻¹ • (Eᵀ * M_z⁻¹ * E))
    _ = (α_z * α_z⁻¹) • (E⁻¹ * M_z * (E⁻¹ᵀ * Eᵀ) * M_z⁻¹ * E) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp only [E, Matrix.mul_assoc]
    _ = E⁻¹ * (M_z * M_z⁻¹) * E := by
        rw [mul_inv_cancel₀ hα.ne', one_smul, hEtEinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.mul_nonsing_inv M_z hM_det, Matrix.mul_one, Matrix.nonsing_inv_mul E hE_det]

/-- General Laplacian-like variance-scaling identity without symmetry of `K_z`: on the
data-uninformed subspace, `γ(z_eval) = √α_z ‖E_z⁻ᵀ (z_eval - z̃)‖_{M_z}`. -/
theorem deltaBreveGamma_laplacianPrecision_transpose_of_mem_orthogonal {α_z β_z : ℝ}
    {K_z M_z : Matrix (Fin n) (Fin n) ℝ} (hα : 0 < α_z) (hMz : M_z.PosDef)
    (hEz : IsUnit (laplacianOp β_z K_z M_z))
    (z : Fin N → Fin n → ℝ) (ztilde z_eval : Fin n → ℝ)
    (horth : WithLp.toLp 2
      ((CFC.sqrt (laplacianPrecision α_z β_z K_z M_z))⁻¹ *ᵥ (z_eval - ztilde)) ∈
        (dataCenteredSubspace (laplacianPrecision α_z β_z K_z M_z) z ztilde)ᗮ) :
    deltaBreveGamma (laplacianPrecision α_z β_z K_z M_z) z ztilde z_eval =
      Real.sqrt α_z *
        Real.sqrt ((((laplacianOp β_z K_z M_z)⁻¹)ᵀ *ᵥ (z_eval - ztilde)) ⬝ᵥ
          (M_z *ᵥ (((laplacianOp β_z K_z M_z)⁻¹)ᵀ *ᵥ (z_eval - ztilde)))) := by
  let E := laplacianOp β_z K_z M_z
  have hWz : (laplacianPrecision α_z β_z K_z M_z).PosDef := by
    rw [laplacianPrecision_def]
    have hstar : star E = Eᵀ := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hcongr : (Eᵀ * M_z⁻¹ * E).PosDef := by
      rw [← hstar]; exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hEz).mpr hMz.inv
    exact hcongr.smul (inv_pos.mpr hα)
  rw [deltaBreveGamma_of_mem_orthogonal hWz z ztilde z_eval horth,
    laplacianPrecision_inv_eq hα hMz.isUnit hEz, smul_mulVec, dotProduct_smul, smul_eq_mul,
    Real.sqrt_mul hα.le]
  congr 2
  change (z_eval - ztilde) ⬝ᵥ ((E⁻¹ * M_z * E⁻¹ᵀ) *ᵥ (z_eval - ztilde)) = _
  simp only [Matrix.mul_assoc, ← mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- **Section 5.2 variance-scaling identity** (line 652): for Laplacian-like prior precision
`W_z = α_z⁻¹ E_zᵀ M_z⁻¹ E_z` with symmetric stiffness `K_z`, on the data-uninformed subspace,
`γ(z_eval) = √α_z ‖E_z⁻¹ (z_eval - z̃)‖_{M_z}`. -/
theorem deltaBreveGamma_laplacianPrecision_of_mem_orthogonal {α_z β_z : ℝ}
    {K_z M_z : Matrix (Fin n) (Fin n) ℝ} (hα : 0 < α_z) (hKz : K_z.IsSymm) (hMz : M_z.PosDef)
    (hEz : IsUnit (laplacianOp β_z K_z M_z))
    (z : Fin N → Fin n → ℝ) (ztilde z_eval : Fin n → ℝ)
    (horth : WithLp.toLp 2
      ((CFC.sqrt (laplacianPrecision α_z β_z K_z M_z))⁻¹ *ᵥ (z_eval - ztilde)) ∈
        (dataCenteredSubspace (laplacianPrecision α_z β_z K_z M_z) z ztilde)ᗮ) :
    deltaBreveGamma (laplacianPrecision α_z β_z K_z M_z) z ztilde z_eval =
      Real.sqrt α_z *
        Real.sqrt (((laplacianOp β_z K_z M_z)⁻¹ *ᵥ (z_eval - ztilde)) ⬝ᵥ
          (M_z *ᵥ ((laplacianOp β_z K_z M_z)⁻¹ *ᵥ (z_eval - ztilde)))) := by
  have hEsymm : (laplacianOp β_z K_z M_z).IsSymm := by
    rw [laplacianOp_def]; exact (hKz.smul β_z).add hMz.isHermitian.isSymm
  rw [deltaBreveGamma_laplacianPrecision_transpose_of_mem_orthogonal hα hMz hEz z ztilde z_eval
    horth, hEsymm.inv.eq]

end UninformedSubspaceScaling

end Papers.arxiv_2402_10957
