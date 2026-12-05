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

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2402_10957.GramAndComplement
public import TauCeti.Probability.Distributions.Gaussian.Continuity

import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Posterior Model Discrepancy Decomposition and Sampling (`arXiv:2402.10957`)

Decomposition, subspace invariance, small-noise convergence, and low-rank orthogonal-projector
sampling laws for the posterior model discrepancy (Section 4.4 and Appendix B) of Hart and
van Bloemen Waanders (`arXiv:2402.10957`).

## Main declarations

- **Posterior model discrepancy (Section 4.4)**: `deltaBar`, `deltaHat`, `deltaBreve`,
  `discrepancy_posteriorMeanFormula_eq_deltaBar`, `discrepancy_posteriorHatVec_eq_deltaHat`,
  `discrepancy_posteriorBreveVec_eq_deltaBreve`, `discrepancy_posterior_add_eq`,
  `deltaBreve_at_data_eq_zero`, `deltaBar_add_sqrt_z_breve_eq`, `deltaHat_add_sqrt_z_breve_eq`,
  `deltaHatCov`, `hasLaw_deltaHat`, `tendsto_deltaHatCov_zero`,
  `tendsto_multivariateGaussian_deltaHatCov`, `tendsto_multivariateGaussian_deltaHatCov_dirac`.
- **Centered data projector & Theorem 4.3**:
  `centeredDataMatrix`, `deltaBreveGammaSq`, `deltaBreveGamma`, `posDef_centeredDataGram`,
  `sum_vecMulVec_z_breve_eq`, `sum_sq_z_breve_dotProduct_eq_deltaBreveGammaSq`,
  `deltaBreveGammaSq_nonneg`, `deltaBreveGammaSq_at_ztilde`, `deltaBreveGamma_at_ztilde`,
  `hasLaw_deltaBreve`, `hasLaw_deltaBreveGamma_smul`, `hasLaw_deltaBreve_eq_gamma_smul`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10957`):
- Section 4.4 (`Posterior model discrepancy`): equations `\eqref{eqn:delta_post}`–
  `\eqref{eqn:delta_breve}`, subspace properties (lines 517–521), small-noise limit `α_d → 0`,
  and Theorem 4.3.
- Appendix B (lines 1044–1065): orthogonal-projector Parseval proof of Theorem 4.3.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2402_10957

/-! ### 1. Posterior Model Discrepancy (Section 4.4) -/

section PosteriorDiscrepancy

variable {m n N : ℕ}

/-- Mean posterior model discrepancy `δ̄(z_eval)` (`\eqref{eqn:delta_bar}`, lines 501–503). -/
def deltaBar (α_d : ℝ) (W_u M_u : Matrix (Fin m) (Fin m) ℝ)
    (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (d : Fin N × Fin m → ℝ)
    (z_eval : Fin n → ℝ) : Fin m → ℝ :=
  α_d⁻¹ • ∑ ℓ : Fin N, (let u_ℓ := precondDataU W_u M_u (fun r ↦ d (ℓ, r))
    (1 + (z ℓ - ztilde) ⬝ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))) • u_ℓ -
      ∑ i : Fin N, let g_i : Fin N → ℝ := fun r ↦ Γ r i
        meanScalarB W_z z ztilde (z ℓ) g_i • (((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ g_i +
          gramVecY z ztilde g_i ⬝ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))) •
            shiftedDataU α_d (μ i) W_u M_u u_ℓ))

/-- Definitional unfolding of `deltaBar`. -/
theorem deltaBar_def (α_d : ℝ) (W_u M_u : Matrix (Fin m) (Fin m) ℝ)
    (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (d : Fin N × Fin m → ℝ)
    (z_eval : Fin n → ℝ) :
    deltaBar α_d W_u M_u W_z z ztilde Γ μ d z_eval = α_d⁻¹ • ∑ ℓ : Fin N,
      (let u_ℓ := precondDataU W_u M_u (fun r ↦ d (ℓ, r))
       (1 + (z ℓ - ztilde) ⬝ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))) • u_ℓ -
         ∑ i : Fin N, let g_i : Fin N → ℝ := fun r ↦ Γ r i
           meanScalarB W_z z ztilde (z ℓ) g_i • (((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ g_i +
             gramVecY z ztilde g_i ⬝ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))) •
               shiftedDataU α_d (μ i) W_u M_u u_ℓ)) := by rfl

/-- Data-informed posterior discrepancy sample component `δ̂(z_eval)` (`\eqref{eqn:delta_hat}`,
line 508). -/
def deltaHat (α_d : ℝ) (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde : Fin n → ℝ) (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ)
    (u_hat : Fin N → Fin m → ℝ) (z_eval : Fin n → ℝ) : Fin m → ℝ :=
  Real.sqrt α_d • ∑ i : Fin N, (Real.sqrt (μ i))⁻¹ • (let g_i : Fin N → ℝ := fun r ↦ Γ r i
    ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ g_i +
      gramVecY z ztilde g_i ⬝ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))) • u_hat i)

/-- Definitional unfolding of `deltaHat`. -/
theorem deltaHat_def (α_d : ℝ) (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde : Fin n → ℝ) (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ)
    (u_hat : Fin N → Fin m → ℝ) (z_eval : Fin n → ℝ) :
    deltaHat α_d W_z z ztilde Γ μ u_hat z_eval = Real.sqrt α_d • ∑ i : Fin N,
      (Real.sqrt (μ i))⁻¹ • (let g_i : Fin N → ℝ := fun r ↦ Γ r i
        ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ g_i +
          gramVecY z ztilde g_i ⬝ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))) • u_hat i) := by rfl

/-- Prior-informed complement posterior discrepancy sample component `δ̆(z_eval)`
(`\eqref{eqn:delta_breve}`, line 513). -/
def deltaBreve (W_z : Matrix (Fin n) (Fin n) ℝ) (ztilde : Fin n → ℝ)
    (z_breve : Fin (n - N + 1) → Fin n → ℝ) (u_breve : Fin (n - N + 1) → Fin m → ℝ)
    (z_eval : Fin n → ℝ) : Fin m → ℝ :=
  ∑ k : Fin (n - N + 1), (z_breve k ⬝ᵥ ((CFC.sqrt W_z)⁻¹ *ᵥ (z_eval - ztilde))) • u_breve k

/-- Definitional unfolding of `deltaBreve`. -/
theorem deltaBreve_def (W_z : Matrix (Fin n) (Fin n) ℝ) (ztilde : Fin n → ℝ)
    (z_breve : Fin (n - N + 1) → Fin n → ℝ) (u_breve : Fin (n - N + 1) → Fin m → ℝ)
    (z_eval : Fin n → ℝ) :
    deltaBreve W_z ztilde z_breve u_breve z_eval =
      ∑ k : Fin (n - N + 1),
        (z_breve k ⬝ᵥ ((CFC.sqrt W_z)⁻¹ *ᵥ (z_eval - ztilde))) • u_breve k := by rfl

private lemma isSymm_cfc_sqrt_inv (W_z : Matrix (Fin n) (Fin n) ℝ) :
    ((CFC.sqrt W_z)⁻¹).IsSymm :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W_z)).isHermitian.isSymm.inv

private lemma vecMul_dotProduct_inv_mulVec {M_z : Matrix (Fin n) (Fin n) ℝ} (hMz : IsUnit M_z)
    (x y : Fin n → ℝ) : (x ᵥ* M_z) ⬝ᵥ (M_z⁻¹ *ᵥ y) = x ⬝ᵥ y := by
  have hdet : IsUnit M_z.det := (Matrix.isUnit_iff_isUnit_det M_z).mp hMz
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M_z hdet,
    Matrix.vecMul_one]

private lemma discrepancy_sum_right {ι : Type*} (s : Finset ι) (M_z : Matrix (Fin n) (Fin n) ℝ)
    (z_eval : Fin n → ℝ) (f : ι → ThetaIdx m n → ℝ) :
    discrepancy M_z z_eval (∑ i ∈ s, f i) = ∑ i ∈ s, discrepancy M_z z_eval (f i) := by
  simp only [discrepancy_def, mulVec_sum]

private lemma dotProduct_symm_mulVec {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (x y : Fin n → ℝ) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

/-- Discrepancy evaluation on the posterior mean `θ̄` yields `δ̄` (`\eqref{eqn:delta_bar}`). -/
theorem discrepancy_posteriorMeanFormula_eq_deltaBar (α_d : ℝ)
    (W_u M_u : Matrix (Fin m) (Fin m) ℝ) {W_z M_z : Matrix (Fin n) (Fin n) ℝ}
    (hWz : W_z.IsSymm) (hMz : IsUnit M_z) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (d : Fin N × Fin m → ℝ)
    (z_eval : Fin n → ℝ) :
    discrepancy M_z z_eval (posteriorMeanFormula α_d W_u M_u W_z M_z z ztilde Γ μ d) =
      deltaBar α_d W_u M_u W_z z ztilde Γ μ d z_eval := by
  rw [posteriorMeanFormula_def, deltaBar_def, discrepancy_smul_right, discrepancy_sum_right]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hsub : ∀ θ₁ θ₂ : ThetaIdx m n → ℝ,
      discrepancy M_z z_eval (θ₁ - θ₂) = discrepancy M_z z_eval θ₁ - discrepancy M_z z_eval θ₂ :=
    fun _ _ ↦ by simp only [discrepancy_def, mulVec_sub]
  rw [hsub, discrepancy_vec2_kronVec, vecMul_dotProduct_inv_mulVec hMz, discrepancy_sum_right]
  congr 1
  · rw [← add_smul]; congr 1
    rw [meanScalarA_def, dotProduct_symm_mulVec hWz.inv z_eval,
      dotProduct_symm_mulVec hWz.inv ztilde, mulVec_sub, dotProduct_sub]; ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only
    rw [discrepancy_smul_right, discrepancy_vec2_kronVec, vecMul_dotProduct_inv_mulVec hMz,
      ← add_smul]; congr 2
    rw [gramScalarS_def, dotProduct_symm_mulVec hWz.inv z_eval, mulVec_sub, dotProduct_sub]; ring

/-- Discrepancy evaluation on the data-informed sample component `θ̂` yields `δ̂`
(`\eqref{eqn:delta_hat}`). -/
theorem discrepancy_posteriorHatVec_eq_deltaHat (α_d : ℝ)
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} (hWz : W_z.IsSymm) (hMz : IsUnit M_z)
    (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) (Γ : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (u_hat : Fin N → Fin m → ℝ) (z_eval : Fin n → ℝ) :
    discrepancy M_z z_eval (posteriorHatVec α_d W_z M_z z ztilde Γ μ u_hat) =
      deltaHat α_d W_z z ztilde Γ μ u_hat z_eval := by
  rw [posteriorHatVec_def, deltaHat_def, discrepancy_smul_right, discrepancy_sum_right]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only
  rw [discrepancy_smul_right, discrepancy_vec2_kronVec, vecMul_dotProduct_inv_mulVec hMz,
    ← add_smul]; congr 2
  rw [gramScalarS_def, dotProduct_symm_mulVec hWz.inv z_eval, mulVec_sub, dotProduct_sub]; ring

/-- Discrepancy evaluation on the complement sample component `θ̆` yields `δ̆`
(`\eqref{eqn:delta_breve}`). -/
theorem discrepancy_posteriorBreveVec_eq_deltaBreve (W_z : Matrix (Fin n) (Fin n) ℝ)
    {M_z : Matrix (Fin n) (Fin n) ℝ} (hMz : IsUnit M_z) (ztilde : Fin n → ℝ)
    (z_breve : Fin (n - N + 1) → Fin n → ℝ) (u_breve : Fin (n - N + 1) → Fin m → ℝ)
    (z_eval : Fin n → ℝ) :
    discrepancy M_z z_eval (posteriorBreveVec W_z M_z ztilde z_breve u_breve) =
      deltaBreve W_z ztilde z_breve u_breve z_eval := by
  rw [posteriorBreveVec_def, deltaBreve_def, discrepancy_sum_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [discrepancy_vec2_kronVec, breveVecY_def, vecMul_dotProduct_inv_mulVec hMz, ← add_smul]
  congr 1; have hsymm := isSymm_cfc_sqrt_inv W_z
  rw [breveScalarS_def, dotProduct_symm_mulVec hsymm z_eval, dotProduct_symm_mulVec hsymm ztilde,
    mulVec_sub, dotProduct_sub]; ring

/-- **Posterior model discrepancy decomposition** (`\eqref{eqn:delta_post}`, line 497):
`δ(z_eval, θ̄ + θ̂ + θ̆) = δ̄(z_eval) + δ̂(z_eval) + δ̆(z_eval)`. -/
theorem discrepancy_posterior_add_eq (α_d : ℝ) (W_u M_u : Matrix (Fin m) (Fin m) ℝ)
    {W_z M_z : Matrix (Fin n) (Fin n) ℝ} (hWz : W_z.IsSymm) (hMz : IsUnit M_z)
    (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) (Γ : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (d : Fin N × Fin m → ℝ) (u_hat : Fin N → Fin m → ℝ)
    (z_breve : Fin (n - N + 1) → Fin n → ℝ) (u_breve : Fin (n - N + 1) → Fin m → ℝ)
    (z_eval : Fin n → ℝ) :
    discrepancy M_z z_eval
        (posteriorMeanFormula α_d W_u M_u W_z M_z z ztilde Γ μ d +
          posteriorHatVec α_d W_z M_z z ztilde Γ μ u_hat +
          posteriorBreveVec W_z M_z ztilde z_breve u_breve) =
      deltaBar α_d W_u M_u W_z z ztilde Γ μ d z_eval +
        deltaHat α_d W_z z ztilde Γ μ u_hat z_eval +
        deltaBreve W_z ztilde z_breve u_breve z_eval := by
  rw [discrepancy_add_right, discrepancy_add_right,
    discrepancy_posteriorMeanFormula_eq_deltaBar α_d W_u M_u hWz hMz,
    discrepancy_posteriorHatVec_eq_deltaHat α_d hWz hMz,
    discrepancy_posteriorBreveVec_eq_deltaBreve W_z hMz]

/-- `δ̆` vanishes at every high-fidelity evaluation input `z ℓ` under Assumption 2 (line 517). -/
theorem deltaBreve_at_data_eq_zero {W_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ}
    {ztilde : Fin n → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde) (hb : IsComplementBasis W_z z ztilde z_breve)
    (u_breve : Fin (n - N + 1) → Fin m → ℝ) (ℓ : Fin N) :
    deltaBreve W_z ztilde z_breve u_breve (z ℓ) = 0 := by
  rw [deltaBreve_def]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [hb.dotProduct_inv_sqrt_sub_eq_zero hN hz0 k ℓ, zero_smul]

private lemma data_dotProduct_inv_sqrt_z_breve_eq_zero {W_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hWz : W_z.PosDef) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (hb : IsComplementBasis W_z z ztilde z_breve) (k : Fin (n - N + 1)) (ℓ : Fin N) :
    (z ℓ - ztilde) ⬝ᵥ (W_z⁻¹ *ᵥ (CFC.sqrt W_z *ᵥ z_breve k)) = 0 := by
  have hinv : W_z⁻¹ *ᵥ (CFC.sqrt W_z *ᵥ z_breve k) = (CFC.sqrt W_z)⁻¹ *ᵥ z_breve k := by
    rw [mulVec_mulVec, ← hWz.invSqrt_mul_invSqrt, Matrix.mul_assoc, hWz.invSqrt_mul_sqrt,
      Matrix.mul_one, hWz.invSqrt_def]
  rw [hinv, dotProduct_symm_mulVec (isSymm_cfc_sqrt_inv W_z)]
  exact hb.dotProduct_inv_sqrt_sub_eq_zero hN hz0 k ℓ

private lemma gramVecY_dotProduct_inv_sqrt_z_breve_eq_zero {W_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hWz : W_z.PosDef) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (hb : IsComplementBasis W_z z ztilde z_breve) (g_i : Fin N → ℝ) (k : Fin (n - N + 1)) :
    gramVecY z ztilde g_i ⬝ᵥ (W_z⁻¹ *ᵥ (CFC.sqrt W_z *ᵥ z_breve k)) = 0 := by
  rw [gramVecY_eq_sum, sum_dotProduct]
  exact Finset.sum_eq_zero fun ℓ _ ↦ by
    rw [smul_dotProduct, data_dotProduct_inv_sqrt_z_breve_eq_zero hWz hN hz0 hb k ℓ, smul_zero]

/-- Invariance of the mean discrepancy `δ̄` along complement directions `z̃ + W_z^{1/2} z̆_k`
(line 519). -/
theorem deltaBar_add_sqrt_z_breve_eq (α_d : ℝ) (W_u M_u : Matrix (Fin m) (Fin m) ℝ)
    {W_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hWz : W_z.PosDef) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (hb : IsComplementBasis W_z z ztilde z_breve)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (d : Fin N × Fin m → ℝ)
    (k : Fin (n - N + 1)) :
    deltaBar α_d W_u M_u W_z z ztilde Γ μ d (ztilde + CFC.sqrt W_z *ᵥ z_breve k) =
      deltaBar α_d W_u M_u W_z z ztilde Γ μ d ztilde := by
  rw [deltaBar_def, deltaBar_def, add_sub_cancel_left, sub_self, mulVec_zero]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; dsimp only
  rw [data_dotProduct_inv_sqrt_z_breve_eq_zero hWz hN hz0 hb k ℓ, dotProduct_zero (z ℓ - ztilde)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gramVecY_dotProduct_inv_sqrt_z_breve_eq_zero hWz hN hz0 hb (fun r ↦ Γ r i) k,
    dotProduct_zero (gramVecY z ztilde fun r ↦ Γ r i)]

/-- Invariance of the data-informed discrepancy component `δ̂` along complement directions
`z̃ + W_z^{1/2} z̆_k` (line 519). -/
theorem deltaHat_add_sqrt_z_breve_eq (α_d : ℝ) {W_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hWz : W_z.PosDef) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (hb : IsComplementBasis W_z z ztilde z_breve)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (u_hat : Fin N → Fin m → ℝ)
    (k : Fin (n - N + 1)) :
    deltaHat α_d W_z z ztilde Γ μ u_hat (ztilde + CFC.sqrt W_z *ᵥ z_breve k) =
      deltaHat α_d W_z z ztilde Γ μ u_hat ztilde := by
  rw [deltaHat_def, deltaHat_def, add_sub_cancel_left, sub_self, mulVec_zero]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only
  rw [gramVecY_dotProduct_inv_sqrt_z_breve_eq_zero hWz hN hz0 hb (fun r ↦ Γ r i) k,
    dotProduct_zero (gramVecY z ztilde fun r ↦ Γ r i)]

/-- Covariance matrix of `δ̂(z_eval)` when `u_hat i ~ N(0, (α_d • W_u + μ_i • M_u)⁻¹)` are
mutually independent (`\eqref{eqn:delta_hat}`, lines 508, 515, 521). -/
def deltaHatCov (α_d : ℝ) (W_u M_u : Matrix (Fin m) (Fin m) ℝ)
    (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (z_eval : Fin n → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  α_d • ∑ i : Fin N, (let g_i : Fin N → ℝ := fun r ↦ Γ r i
    ((μ i)⁻¹ * ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ g_i +
      gramVecY z ztilde g_i ⬝ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))) ^ 2) •
        (α_d • W_u + μ i • M_u)⁻¹)

/-- Definitional unfolding of `deltaHatCov`. -/
theorem deltaHatCov_def (α_d : ℝ) (W_u M_u : Matrix (Fin m) (Fin m) ℝ)
    (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (z_eval : Fin n → ℝ) :
    deltaHatCov α_d W_u M_u W_z z ztilde Γ μ z_eval = α_d • ∑ i : Fin N,
      (let g_i : Fin N → ℝ := fun r ↦ Γ r i
       ((μ i)⁻¹ * ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ g_i +
         gramVecY z ztilde g_i ⬝ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))) ^ 2) •
           (α_d • W_u + μ i • M_u)⁻¹) := by rfl

private lemma posDef_shifted_state_precision {α_d μ_i : ℝ} {W_u M_u : Matrix (Fin m) (Fin m) ℝ}
    (hα : 0 ≤ α_d) (hWu : W_u.PosSemidef) (hMu : M_u.PosDef) (hμ : 0 < μ_i) :
    (α_d • W_u + μ_i • M_u).PosDef := by
  rw [add_comm]; exact (hMu.smul hμ).add_posSemidef (hWu.smul hα)

private lemma posSemidef_deltaHatCov {α_d : ℝ} {W_u M_u : Matrix (Fin m) (Fin m) ℝ}
    (hα : 0 ≤ α_d) (hWu : W_u.PosSemidef) (hMu : M_u.PosDef)
    (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) (z_eval : Fin n → ℝ) :
    (deltaHatCov α_d W_u M_u W_z z ztilde Γ μ z_eval).PosSemidef := by
  rw [deltaHatCov_def]; refine (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_).smul hα
  exact (posDef_shifted_state_precision hα hWu hMu (hμ i)).inv.posSemidef.smul
    (mul_nonneg (inv_nonneg.mpr (hμ i).le) (sq_nonneg _))

private lemma hasLaw_const_smul_multivariateGaussian_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : Ω → EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (c : ℝ)
    (hX : HasLaw X (multivariateGaussian 0 S) P) :
    HasLaw (fun ω ↦ c • X ω) (multivariateGaussian 0 (c ^ 2 • S)) P := by
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) hS (0 : EuclideanSpace ℝ ι) c
  simp only [smul_zero, add_zero, zero_add] at hmap
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ c • x) := measurable_const_smul c
  refine ⟨hmeas.aemeasurable.comp_aemeasurable hX.aemeasurable, ?_⟩
  change Measure.map ((fun x : EuclideanSpace ℝ ι ↦ c • x) ∘ X) P = _
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hX.aemeasurable, hX.map_eq, hmap]

/-- Gaussian law of `δ̂(z_eval)` for independent `u_hat i ~ N(0, (α_d • W_u + μ_i • M_u)⁻¹)`
(`\eqref{eqn:delta_hat}`). -/
theorem hasLaw_deltaHat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α_d : ℝ} {W_u M_u : Matrix (Fin m) (Fin m) ℝ}
    (hα : 0 < α_d) (hWu : W_u.PosSemidef) (hMu : M_u.PosDef)
    (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i)
    (z_eval : Fin n → ℝ) {u_hat : Fin N → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun u_hat P)
    (hu : ∀ i, HasLaw (u_hat i) (multivariateGaussian 0 (α_d • W_u + μ i • M_u)⁻¹) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (deltaHat α_d W_z z ztilde Γ μ (fun i ↦ (u_hat i ω).ofLp) z_eval))
      (multivariateGaussian 0 (deltaHatCov α_d W_u M_u W_z z ztilde Γ μ z_eval)) P := by
  let w : Fin N → ℝ := fun i ↦ (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (fun r ↦ Γ r i) +
    gramVecY z ztilde (fun r ↦ Γ r i) ⬝ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))
  let c : Fin N → ℝ := fun i ↦ Real.sqrt α_d * ((Real.sqrt (μ i))⁻¹ * w i)
  let Y : Fin N → Ω → EuclideanSpace ℝ (Fin m) := fun i ω ↦ c i • u_hat i ω
  have hindep_Y : iIndepFun Y P := hindep.comp _ fun i ↦ measurable_const_smul (c i)
  have hS : ∀ i, (α_d • W_u + μ i • M_u)⁻¹.PosSemidef := fun i ↦
    (posDef_shifted_state_precision hα.le hWu hMu (hμ i)).inv.posSemidef
  have hsum := hindep_Y.hasLaw_sum_multivariateGaussian_zero
    (fun i ↦ hasLaw_const_smul_multivariateGaussian_zero (hS i) (c i) (hu i))
    (fun i ↦ (hS i).smul (sq_nonneg (c i)))
  have hfun : (∑ i : Fin N, Y i) = fun ω ↦ WithLp.toLp 2
      (deltaHat α_d W_z z ztilde Γ μ (fun i ↦ (u_hat i ω).ofLp) z_eval) := by
    funext ω; ext r
    simp only [Finset.sum_apply, Y, deltaHat_def, Pi.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      smul_eq_mul, Finset.mul_sum, c, w]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcov : (∑ i : Fin N, (c i) ^ 2 • (α_d • W_u + μ i • M_u)⁻¹) =
      deltaHatCov α_d W_u M_u W_z z ztilde Γ μ z_eval := by
    rw [deltaHatCov_def, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]; congr 1; dsimp only [c, w]
    rw [mul_pow, mul_pow, Real.sq_sqrt hα.le, inv_pow, Real.sq_sqrt (hμ i).le]
  rwa [hfun, hcov] at hsum

private lemma continuousOn_deltaHatCov {W_u M_u : Matrix (Fin m) (Fin m) ℝ}
    (hWu : W_u.PosSemidef) (hMu : M_u.PosDef)
    (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) (z_eval : Fin n → ℝ) :
    ContinuousOn (fun α_d ↦ deltaHatCov α_d W_u M_u W_z z ztilde Γ μ z_eval) (Set.Ici 0) := by
  intro α_d hα
  have hterm : ∀ i : Fin N, ContinuousAt (fun t : ℝ ↦
      ((μ i)⁻¹ * ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (fun r ↦ Γ r i) +
        gramVecY z ztilde (fun r ↦ Γ r i) ⬝ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))) ^ 2) •
        (t • W_u + μ i • M_u)⁻¹) α_d := fun i ↦ by
    have hlin : Continuous (fun t : ℝ ↦ t • W_u + μ i • M_u) :=
      (continuous_id.smul continuous_const).add continuous_const
    have hdet_ne : (α_d • W_u + μ i • M_u).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp
      (posDef_shifted_state_precision hα hWu hMu (hμ i)).isUnit).ne_zero
    have hinv : ContinuousAt Inv.inv (α_d • W_u + μ i • M_u) :=
      continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet_ne)
    exact ContinuousAt.const_smul
      (ContinuousAt.comp (f := fun t : ℝ ↦ t • W_u + μ i • M_u) (x := α_d) hinv hlin.continuousAt)
      ((μ i)⁻¹ * ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (fun r ↦ Γ r i) +
        gramVecY z ztilde (fun r ↦ Γ r i) ⬝ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))) ^ 2)
  have hsum : ∀ s : Finset (Fin N), ContinuousAt (fun t : ℝ ↦ ∑ i ∈ s,
      ((μ i)⁻¹ * ((fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (fun r ↦ Γ r i) +
        gramVecY z ztilde (fun r ↦ Γ r i) ⬝ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))) ^ 2) •
        (t • W_u + μ i • M_u)⁻¹) α_d := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hterm i).add ih
  exact ContinuousAt.continuousWithinAt (continuousAt_id.smul (hsum Finset.univ))

/-- **Small-noise covariance convergence** (Section 4.4, line 521): as `α_d → 0⁺`, the covariance
matrix `deltaHatCov α_d` of `δ̂(z_eval)` converges to `0`. -/
theorem tendsto_deltaHatCov_zero {W_u M_u : Matrix (Fin m) (Fin m) ℝ}
    (hWu : W_u.PosSemidef) (hMu : M_u.PosDef)
    (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) (z_eval : Fin n → ℝ) :
    Filter.Tendsto (fun α_d ↦ deltaHatCov α_d W_u M_u W_z z ztilde Γ μ z_eval)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont : Filter.Tendsto (fun α_d ↦ deltaHatCov α_d W_u M_u W_z z ztilde Γ μ z_eval)
      (nhdsWithin 0 (Set.Ici 0))
      (nhds (deltaHatCov 0 W_u M_u W_z z ztilde Γ μ z_eval)) :=
    (continuousOn_deltaHatCov hWu hMu W_z z ztilde Γ hμ z_eval) 0 (Set.mem_Ici.mpr le_rfl)
  have hzero : deltaHatCov 0 W_u M_u W_z z ztilde Γ μ z_eval = 0 := by simp [deltaHatCov_def]
  rw [hzero] at hcont; exact hcont.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- **Small-noise weak convergence of `δ̂(z_eval)`** (Section 4.4, line 521): as `α_d → 0⁺`, the
Gaussian law of `δ̂(z_eval)` converges weakly in `ProbabilityMeasure (EuclideanSpace ℝ (Fin m))`
to `(multivariateGaussian 0 0).toProbabilityMeasure`. -/
theorem tendsto_multivariateGaussian_deltaHatCov {W_u M_u : Matrix (Fin m) (Fin m) ℝ}
    (hWu : W_u.PosSemidef) (hMu : M_u.PosDef)
    (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) (z_eval : Fin n → ℝ) :
    Filter.Tendsto
      (fun α_d : ℝ ↦ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
        (deltaHatCov α_d W_u M_u W_z z ztilde Γ μ z_eval)).toProbabilityMeasure)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 0).toProbabilityMeasure)) := by
  have hP_cont : ContinuousOn (fun α_d : ℝ ↦ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
      (deltaHatCov α_d W_u M_u W_z z ztilde Γ μ z_eval)).toProbabilityMeasure) (Set.Ici 0) :=
    continuousOn_iff_continuous_domRestrict.mpr (Continuous.multivariateGaussian continuous_const
      (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_deltaHatCov hWu hMu W_z z ztilde Γ hμ z_eval))
      (fun t ↦ posSemidef_deltaHatCov t.2 hWu hMu W_z z ztilde Γ hμ z_eval))
  have hwithin : Filter.Tendsto (fun α_d : ℝ ↦ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
        (deltaHatCov α_d W_u M_u W_z z ztilde Γ μ z_eval)).toProbabilityMeasure)
      (nhdsWithin 0 (Set.Ici 0))
      (nhds ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
        (deltaHatCov 0 W_u M_u W_z z ztilde Γ μ z_eval)).toProbabilityMeasure)) :=
    hP_cont 0 (Set.mem_Ici.mpr le_rfl)
  have hzero : deltaHatCov 0 W_u M_u W_z z ztilde Γ μ z_eval = 0 := by simp [deltaHatCov_def]
  rw [hzero] at hwithin; exact hwithin.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- Equivalent Dirac-at-zero formulation of `tendsto_multivariateGaussian_deltaHatCov`. -/
theorem tendsto_multivariateGaussian_deltaHatCov_dirac {W_u M_u : Matrix (Fin m) (Fin m) ℝ}
    (hWu : W_u.PosSemidef) (hMu : M_u.PosDef)
    (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) (z_eval : Fin n → ℝ) :
    Filter.Tendsto
      (fun α_d : ℝ ↦ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
        (deltaHatCov α_d W_u M_u W_z z ztilde Γ μ z_eval)).toProbabilityMeasure)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Measure.dirac (0 : EuclideanSpace ℝ (Fin m))).toProbabilityMeasure)) := by
  have heq : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 0).toProbabilityMeasure =
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin m))).toProbabilityMeasure := by
    ext s hs; simp [TauCeti.Probability.multivariateGaussian_zero_right]
  rw [← heq]; exact tendsto_multivariateGaussian_deltaHatCov hWu hMu W_z z ztilde Γ hμ z_eval

end PosteriorDiscrepancy

/-! ### 2. Centered Data Projector and Theorem 4.3 -/

section ComplementDiscrepancySampling

variable {m n N : ℕ}

/-- Centered high-fidelity input matrix `Z_c = [z_2 - z̃, ..., z_N - z̃] ∈ ℝ^{n × (N - 1)}`
(Theorem 4.3, line 531). -/
def centeredDataMatrix (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) :
    Matrix (Fin n) (Fin (N - 1)) ℝ :=
  Matrix.of fun r j ↦ z ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ r - ztilde r

/-- Definitional unfolding of `centeredDataMatrix`. -/
theorem centeredDataMatrix_def (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) :
    centeredDataMatrix z ztilde =
      Matrix.of fun r j ↦ z ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ r - ztilde r := by rfl

@[simp] theorem centeredDataMatrix_apply (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ)
    (r : Fin n) (j : Fin (N - 1)) :
    centeredDataMatrix z ztilde r j =
      z ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ r - ztilde r := by rfl

/-- Squared scaling factor
`γ(z_eval)² = (z_eval - z̃)ᵀ (W_z⁻¹ - W_z⁻¹ Z_c (Z_cᵀ W_z⁻¹ Z_c)⁻¹ Z_cᵀ W_z⁻¹) (z_eval - z̃)`
in Theorem 4.3 (line 529). -/
def deltaBreveGammaSq (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde z_eval : Fin n → ℝ) : ℝ :=
  let Zc := centeredDataMatrix z ztilde
  (z_eval - ztilde) ⬝ᵥ
    ((W_z⁻¹ - W_z⁻¹ * Zc * (Zcᵀ * W_z⁻¹ * Zc)⁻¹ * Zcᵀ * W_z⁻¹) *ᵥ (z_eval - ztilde))

/-- Definitional unfolding of `deltaBreveGammaSq`. -/
theorem deltaBreveGammaSq_def (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde z_eval : Fin n → ℝ) :
    deltaBreveGammaSq W_z z ztilde z_eval = let Zc := centeredDataMatrix z ztilde
      (z_eval - ztilde) ⬝ᵥ ((W_z⁻¹ - W_z⁻¹ * Zc * (Zcᵀ * W_z⁻¹ * Zc)⁻¹ * Zcᵀ * W_z⁻¹) *ᵥ
        (z_eval - ztilde)) := by rfl

/-- Scaling coefficient `γ(z_eval) = √(deltaBreveGammaSq W_z z ztilde z_eval)` in Theorem 4.3
(, line 529). -/
def deltaBreveGamma (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde z_eval : Fin n → ℝ) : ℝ := Real.sqrt (deltaBreveGammaSq W_z z ztilde z_eval)

/-- Definitional unfolding of `deltaBreveGamma`. -/
theorem deltaBreveGamma_def (W_z : Matrix (Fin n) (Fin n) ℝ) (z : Fin N → Fin n → ℝ)
    (ztilde z_eval : Fin n → ℝ) :
    deltaBreveGamma W_z z ztilde z_eval = Real.sqrt (deltaBreveGammaSq W_z z ztilde z_eval) := by
  rfl

private lemma centeredDataMatrix_mulVec_injective {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    (hz : LinearIndependent ℝ z) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde) :
    Function.Injective (centeredDataMatrix z ztilde).mulVec := by
  intro c₁ c₂ hc
  have hsub : centeredDataMatrix z ztilde *ᵥ (c₁ - c₂) = 0 := by rw [mulVec_sub, hc, sub_self]
  let coeff : Fin N → ℝ := fun ℓ ↦
    if h0 : ℓ.1 = 0 then -∑ j : Fin (N - 1), (c₁ - c₂) j else (c₁ - c₂) ⟨ℓ.1 - 1, by omega⟩
  have hcomb : ∑ ℓ : Fin N, coeff ℓ • z ℓ = 0 := by
    have hsplit : ∑ ℓ : Fin N, coeff ℓ • z ℓ = coeff ⟨0, hN⟩ • z ⟨0, hN⟩ +
        ∑ j : Fin (N - 1), coeff ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ •
          z ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ := by
      cases N with
      | zero => exact absurd hN (lt_irrefl 0)
      | succ M => exact Fin.sum_univ_succ fun ℓ : Fin (M + 1) ↦ coeff ℓ • z ℓ
    rw [hsplit]
    have h0_c : coeff ⟨0, hN⟩ = -∑ j : Fin (N - 1), (c₁ - c₂) j := by simp [coeff]
    have hj_c : ∀ j : Fin (N - 1),
        coeff ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ = (c₁ - c₂) j := fun j ↦ by simp [coeff]
    simp only [h0_c, hj_c, hz0, neg_smul]; ext r; have hr := congr_fun hsub r
    simp only [mulVec, dotProduct, centeredDataMatrix_apply, Pi.zero_apply,
      mul_comm _ ((c₁ - c₂) _), mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hr ⊢
    linarith
  ext j; have hj := Fintype.linearIndependent_iff.mp hz coeff hcomb
    ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
  exact sub_eq_zero.mp (by simpa [coeff] using hj)

/-- **Positive definiteness of the `(N - 1) × (N - 1)` centered data Gram matrix
`Z_cᵀ W_z⁻¹ Z_c`** under Assumptions 1 and 2. -/
theorem posDef_centeredDataGram {W_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ}
    {ztilde : Fin n → ℝ} (hWz : W_z.PosDef) (hz : LinearIndependent ℝ z) (hN : 0 < N)
    (hz0 : z ⟨0, hN⟩ = ztilde) :
    ((centeredDataMatrix z ztilde)ᵀ * W_z⁻¹ * centeredDataMatrix z ztilde).PosDef := by
  have hZcT_row : (centeredDataMatrix z ztilde)ᵀ.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective, transpose_transpose]
    exact centeredDataMatrix_mulVec_injective hz hN hz0
  exact hZcT_row.posDef_mul_mul_transpose hWz.inv

private lemma norm_centered_gram_eq {W_z : Matrix (Fin n) (Fin n) ℝ} (hWz : W_z.PosDef)
    (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) :
    let M := (CFC.sqrt W_z)⁻¹ * centeredDataMatrix z ztilde
    Mᵀ * M = (centeredDataMatrix z ztilde)ᵀ * W_z⁻¹ * centeredDataMatrix z ztilde := by
  intro M; have hS : (CFC.sqrt W_z)⁻¹ = hWz.invSqrt := hWz.invSqrt_def.symm
  calc Mᵀ * M
    _ = (centeredDataMatrix z ztilde)ᵀ * (hWz.invSqrt * hWz.invSqrt) *
          centeredDataMatrix z ztilde := by
        simp only [M, Matrix.transpose_mul, hS, hWz.isSymm_invSqrt.eq, Matrix.mul_assoc]
    _ = (centeredDataMatrix z ztilde)ᵀ * W_z⁻¹ * centeredDataMatrix z ztilde := by
        rw [hWz.invSqrt_mul_invSqrt]

/-- **Orthogonal projector representation onto `span {z̆_k}`** (Appendix B, lines 1061–1064):
`∑ k, z̆_k z̆_kᵀ = I_n - M (Mᵀ M)⁻¹ Mᵀ` where `M = W_z^{-1/2} Z_c`. -/
theorem sum_vecMulVec_z_breve_eq {W_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hWz : W_z.PosDef) (hz : LinearIndependent ℝ z) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (hb : IsComplementBasis W_z z ztilde z_breve) :
    let M := (CFC.sqrt W_z)⁻¹ * centeredDataMatrix z ztilde
    (∑ k : Fin (n - N + 1), vecMulVec (z_breve k) (z_breve k)) =
      1 - M * (Mᵀ * M)⁻¹ * Mᵀ := by
  intro M
  have hGram : (Mᵀ * M).PosDef := by
    rw [norm_centered_gram_eq hWz z ztilde]; exact posDef_centeredDataGram hWz hz hN hz0
  have hGram_det : IsUnit (Mᵀ * M).det := (Matrix.isUnit_iff_isUnit_det _).mp hGram.isUnit
  have hGram_inv_symm : (Mᵀ * M)⁻¹.IsSymm := hGram.inv.isHermitian.isSymm
  let P_data : Matrix (Fin n) (Fin n) ℝ := M * (Mᵀ * M)⁻¹ * Mᵀ
  let P_orth : Matrix (Fin n) (Fin n) ℝ := 1 - P_data
  have hP_data_symm : P_data.IsSymm := by
    rw [Matrix.IsSymm]
    simp only [P_data, Matrix.transpose_mul, transpose_transpose, hGram_inv_symm.eq,
      Matrix.mul_assoc]
  have hP_orth_symm : P_orth.IsSymm := Matrix.IsSymm.sub isSymm_one hP_data_symm
  have hMt_Porth : Mᵀ * P_orth = 0 := by
    calc Mᵀ * P_orth = Mᵀ - ((Mᵀ * M) * (Mᵀ * M)⁻¹) * Mᵀ := by
          simp only [P_orth, P_data, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.mul_nonsing_inv _ hGram_det, Matrix.one_mul, sub_self]
  have hPorth_sq : P_orth * P_orth = P_orth := by
    have h0 : P_data * P_orth = 0 := by
      calc P_data * P_orth = M * (Mᵀ * M)⁻¹ * (Mᵀ * P_orth) := by simp [P_data, Matrix.mul_assoc]
        _ = 0 := by rw [hMt_Porth, Matrix.mul_zero]
    calc P_orth * P_orth = P_orth - P_data * P_orth := by
          dsimp only [P_orth]; rw [Matrix.sub_mul, Matrix.one_mul]
      _ = P_orth := by rw [h0, sub_zero]
  have hcol_eq : ∀ j : Fin (N - 1), (fun r ↦ M r j) =
      (CFC.sqrt W_z)⁻¹ *ᵥ (z ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ - ztilde) := by
    intro j; ext r; simp [M, Matrix.mul_apply, mulVec, dotProduct]
  have hPdata_mem : ∀ x : Fin n → ℝ,
      WithLp.toLp 2 (P_data *ᵥ x) ∈ dataCenteredSubspace W_z z ztilde := fun x ↦ by
    let c : Fin (N - 1) → ℝ := (Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ x)
    have hexp : WithLp.toLp 2 (P_data *ᵥ x) =
        ∑ j : Fin (N - 1), c j • WithLp.toLp 2 (fun r ↦ M r j) := by
      ext r; have hPx : P_data *ᵥ x = M *ᵥ c := by
        simp only [P_data, c, mulVec_mulVec, Matrix.mul_assoc]
      rw [WithLp.ofLp_toLp, hPx]; simp [mulVec, dotProduct, mul_comm]
    rw [hexp]; refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    rw [dataCenteredSubspace_def, hcol_eq j]; exact Submodule.subset_span ⟨j, rfl⟩
  have hPorth_mem : ∀ x : Fin n → ℝ,
      WithLp.toLp 2 (P_orth *ᵥ x) ∈ (dataCenteredSubspace W_z z ztilde)ᗮ := fun x ↦ by
    rw [Submodule.mem_orthogonal]; intro u hu; rw [dataCenteredSubspace_def] at hu
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by simp [inner_smul_left, ha]) hu
    rintro _ ⟨j, rfl⟩
    have hj_col : (CFC.sqrt W_z)⁻¹ *ᵥ (z ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ - ztilde) =
        M *ᵥ Pi.single j 1 := by
      rw [← hcol_eq j]; ext r; simp [mulVec, dotProduct, Pi.single_apply]
    have hinner : ⟪WithLp.toLp 2 ((CFC.sqrt W_z)⁻¹ *ᵥ
          (z ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ - ztilde)), WithLp.toLp 2 (P_orth *ᵥ x)⟫ =
        (P_orth *ᵥ x) ⬝ᵥ (M *ᵥ Pi.single j 1) := by
      rw [hj_col]; simp [PiLp.inner_apply, dotProduct]
    rw [hinner, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hMt_Porth, zero_mulVec, zero_dotProduct]
  let B := orthonormalBasis_orthogonal_of_isComplementBasis hWz hz hN hz0 hb
  have hB_dot : ∀ (k : Fin (n - N + 1)) (x : Fin n → ℝ),
      z_breve k ⬝ᵥ x = z_breve k ⬝ᵥ (P_orth *ᵥ x) := fun k x ↦ by
    have hx_split : x = P_data *ᵥ x + P_orth *ᵥ x := by ext r; simp [P_orth, sub_mulVec]
    conv_lhs => rw [hx_split, dotProduct_add]
    have horth := (Submodule.mem_orthogonal _ _).mp (B k).2 _ (hPdata_mem x)
    have hcoe := coe_orthonormalBasis_orthogonal_of_isComplementBasis hWz hz hN hz0 hb k
    have hzero : z_breve k ⬝ᵥ (P_data *ᵥ x) = 0 := by
      change ⟪WithLp.toLp 2 (P_data *ᵥ x),
        ((B k : (dataCenteredSubspace W_z z ztilde)ᗮ) : EuclideanSpace ℝ (Fin n))⟫ = 0 at horth
      rw [hcoe] at horth
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct] using horth
    rw [hzero, zero_add]
  ext r s
  let x : Fin n → ℝ := Pi.single r 1; let y : Fin n → ℝ := Pi.single s 1
  let ux : (dataCenteredSubspace W_z z ztilde)ᗮ := ⟨WithLp.toLp 2 (P_orth *ᵥ x), hPorth_mem x⟩
  let uy : (dataCenteredSubspace W_z z ztilde)ᗮ := ⟨WithLp.toLp 2 (P_orth *ᵥ y), hPorth_mem y⟩
  have hparseval := B.sum_inner_mul_inner ux uy
  have hterm : ∀ k : Fin (n - N + 1),
      ⟪ux, B k⟫ * ⟪B k, uy⟫ = z_breve k r * z_breve k s := fun k ↦ by
    have hcoe := coe_orthonormalBasis_orthogonal_of_isComplementBasis hWz hz hN hz0 hb k
    have h1 : ⟪ux, B k⟫ = z_breve k ⬝ᵥ (P_orth *ᵥ x) := by
      change ⟪WithLp.toLp 2 (P_orth *ᵥ x),
        ((B k : (dataCenteredSubspace W_z z ztilde)ᗮ) : EuclideanSpace ℝ (Fin n))⟫ = _
      rw [hcoe]; simp [PiLp.inner_apply, dotProduct]
    have h2 : ⟪B k, uy⟫ = z_breve k ⬝ᵥ (P_orth *ᵥ y) := by
      change ⟪((B k : (dataCenteredSubspace W_z z ztilde)ᗮ) : EuclideanSpace ℝ (Fin n)),
        WithLp.toLp 2 (P_orth *ᵥ y)⟫ = _
      rw [hcoe]; simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [h1, h2, ← hB_dot k x, ← hB_dot k y]; simp [x, y, dotProduct_single]
  have hrhs : ⟪ux, uy⟫ = P_orth r s := by
    have hdot : ⟪ux, uy⟫ = (P_orth *ᵥ x) ⬝ᵥ (P_orth *ᵥ y) := by
      change ⟪WithLp.toLp 2 (P_orth *ᵥ x), WithLp.toLp 2 (P_orth *ᵥ y)⟫ = _
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP_orth_symm.eq,
      Matrix.mulVec_mulVec, hPorth_sq]
    simpa [x, y, dotProduct_single, mulVec_single] using (hP_orth_symm.apply s r).symm
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, hrhs] at hparseval
  simpa only [Finset.sum_apply, Matrix.sum_apply, vecMulVec_apply, P_orth, P_data] using hparseval

/-- **Orthogonal-projection Parseval identity** (Appendix B lines 1058–1064):
`∑ k, (z̆_kᵀ W_z^{-1/2} (z_eval - z̃))² = γ(z_eval)²`. -/
theorem sum_sq_z_breve_dotProduct_eq_deltaBreveGammaSq {W_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hWz : W_z.PosDef) (hz : LinearIndependent ℝ z) (hN : 0 < N) (hz0 : z ⟨0, hN⟩ = ztilde)
    (hb : IsComplementBasis W_z z ztilde z_breve) (z_eval : Fin n → ℝ) :
    ∑ k : Fin (n - N + 1), (z_breve k ⬝ᵥ ((CFC.sqrt W_z)⁻¹ *ᵥ (z_eval - ztilde))) ^ 2 =
      deltaBreveGammaSq W_z z ztilde z_eval := by
  let v := (CFC.sqrt W_z)⁻¹ *ᵥ (z_eval - ztilde)
  let M := (CFC.sqrt W_z)⁻¹ * centeredDataMatrix z ztilde
  have hquad := congrArg (fun A ↦ v ⬝ᵥ (A *ᵥ v)) (sum_vecMulVec_z_breve_eq hWz hz hN hz0 hb)
  have hlhs : v ⬝ᵥ ((∑ k : Fin (n - N + 1), vecMulVec (z_breve k) (z_breve k)) *ᵥ v) =
      ∑ k : Fin (n - N + 1), (z_breve k ⬝ᵥ v) ^ 2 := by
    rw [sum_mulVec, dotProduct_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mulVec, dotProduct, vecMulVec_apply, Finset.sum_mul, Finset.mul_sum, sq]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_; ring
  have hS : (CFC.sqrt W_z)⁻¹ = hWz.invSqrt := hWz.invSqrt_def.symm
  have hMtM : Mᵀ * M = (centeredDataMatrix z ztilde)ᵀ * W_z⁻¹ * centeredDataMatrix z ztilde :=
    norm_centered_gram_eq hWz z ztilde
  have hv_dot_v : v ⬝ᵥ v = (z_eval - ztilde) ⬝ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde)) := by
    dsimp only [v]; rw [hS, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hWz.isSymm_invSqrt.eq, Matrix.mulVec_mulVec, hWz.invSqrt_mul_invSqrt, dotProduct_comm]
  have hMtv : Mᵀ *ᵥ v = (centeredDataMatrix z ztilde)ᵀ *ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde)) := by
    dsimp only [M, v]; rw [Matrix.transpose_mul, hS, hWz.isSymm_invSqrt.eq, mulVec_mulVec,
      mulVec_mulVec, Matrix.mul_assoc, hWz.invSqrt_mul_invSqrt]
  have hrhs : v ⬝ᵥ ((1 - M * (Mᵀ * M)⁻¹ * Mᵀ) *ᵥ v) =
      deltaBreveGammaSq W_z z ztilde z_eval := by
    rw [sub_mulVec, one_mulVec, dotProduct_sub, hv_dot_v, deltaBreveGammaSq_def]
    dsimp only; rw [sub_mulVec, dotProduct_sub]; congr 1
    have h1 : v ⬝ᵥ ((M * (Mᵀ * M)⁻¹ * Mᵀ) *ᵥ v) = (Mᵀ *ᵥ v) ⬝ᵥ ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ v)) := by
      have hmul' : (M * (Mᵀ * M)⁻¹ * Mᵀ) *ᵥ v = M *ᵥ ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ v)) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hmul', Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have h2 : (z_eval - ztilde) ⬝ᵥ
        ((W_z⁻¹ * centeredDataMatrix z ztilde *
          ((centeredDataMatrix z ztilde)ᵀ * W_z⁻¹ * centeredDataMatrix z ztilde)⁻¹ *
          (centeredDataMatrix z ztilde)ᵀ * W_z⁻¹) *ᵥ (z_eval - ztilde)) =
        ((centeredDataMatrix z ztilde)ᵀ *ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))) ⬝ᵥ
          (((centeredDataMatrix z ztilde)ᵀ * W_z⁻¹ * centeredDataMatrix z ztilde)⁻¹ *ᵥ
            ((centeredDataMatrix z ztilde)ᵀ *ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde)))) := by
      let Zc := centeredDataMatrix z ztilde; let Gc := Zcᵀ * W_z⁻¹ * Zc
      have hWsymm : (W_z⁻¹).IsSymm := hWz.inv.isHermitian.isSymm
      change (z_eval - ztilde) ⬝ᵥ ((W_z⁻¹ * Zc * Gc⁻¹ * Zcᵀ * W_z⁻¹) *ᵥ (z_eval - ztilde)) =
        (Zcᵀ *ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))) ⬝ᵥ (Gc⁻¹ *ᵥ (Zcᵀ *ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))))
      have hmul : (W_z⁻¹ * Zc * Gc⁻¹ * Zcᵀ * W_z⁻¹) *ᵥ (z_eval - ztilde) =
          W_z⁻¹ *ᵥ (Zc *ᵥ (Gc⁻¹ *ᵥ (Zcᵀ *ᵥ (W_z⁻¹ *ᵥ (z_eval - ztilde))))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWsymm.eq,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1, h2, hMtv, hMtM]
  rw [hlhs, hrhs] at hquad; exact hquad

/-- Nonnegativity `0 ≤ γ(z_eval)²` under Assumptions 1 and 2. -/
theorem deltaBreveGammaSq_nonneg {W_z : Matrix (Fin n) (Fin n) ℝ} {z : Fin N → Fin n → ℝ}
    {ztilde : Fin n → ℝ} (hWz : W_z.PosDef) (hz : LinearIndependent ℝ z) (hN : 0 < N)
    (hz0 : z ⟨0, hN⟩ = ztilde) (z_eval : Fin n → ℝ) :
    0 ≤ deltaBreveGammaSq W_z z ztilde z_eval := by
  obtain ⟨z_breve, hb⟩ := exists_isComplementBasis hWz hz hN hz0
  rw [← sum_sq_z_breve_dotProduct_eq_deltaBreveGammaSq hWz hz hN hz0 hb z_eval]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `γ(z̃)² = 0`. -/
@[simp] theorem deltaBreveGammaSq_at_ztilde (W_z : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) :
    deltaBreveGammaSq W_z z ztilde ztilde = 0 := by simp [deltaBreveGammaSq_def]

/-- `γ(z̃) = 0` (Section 4.4, line 533). -/
@[simp] theorem deltaBreveGamma_at_ztilde (W_z : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin N → Fin n → ℝ) (ztilde : Fin n → ℝ) :
    deltaBreveGamma W_z z ztilde ztilde = 0 := by simp [deltaBreveGamma_def]

/-- Gaussian law of `δ̆(z_eval)` for i.i.d. `u_breve k ~ N(0, W_u⁻¹)` (Theorem 4.3, LHS). -/
theorem hasLaw_deltaBreve {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hWu : W_u.PosDef) (hWz : W_z.PosDef) (hz : LinearIndependent ℝ z) (hN : 0 < N)
    (hz0 : z ⟨0, hN⟩ = ztilde) (hb : IsComplementBasis W_z z ztilde z_breve)
    (z_eval : Fin n → ℝ) {u_breve : Fin (n - N + 1) → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun u_breve P)
    (hu : ∀ k, HasLaw (u_breve k) (multivariateGaussian 0 W_u⁻¹) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2
        (deltaBreve W_z ztilde z_breve (fun k ↦ (u_breve k ω).ofLp) z_eval))
      (multivariateGaussian 0 (deltaBreveGammaSq W_z z ztilde z_eval • W_u⁻¹)) P := by
  let c : Fin (n - N + 1) → ℝ := fun k ↦ z_breve k ⬝ᵥ ((CFC.sqrt W_z)⁻¹ *ᵥ (z_eval - ztilde))
  let Y : Fin (n - N + 1) → Ω → EuclideanSpace ℝ (Fin m) := fun k ω ↦ c k • u_breve k ω
  have hS : W_u⁻¹.PosSemidef := hWu.inv.posSemidef
  have hindep_Y : iIndepFun Y P := hindep.comp _ fun k ↦ measurable_const_smul (c k)
  have hsum := hindep_Y.hasLaw_sum_multivariateGaussian_zero
    (fun k ↦ hasLaw_const_smul_multivariateGaussian_zero hS (c k) (hu k))
    (fun k ↦ hS.smul (sq_nonneg (c k)))
  have hfun : (∑ k : Fin (n - N + 1), Y k) = fun ω ↦ WithLp.toLp 2
      (deltaBreve W_z ztilde z_breve (fun k ↦ (u_breve k ω).ofLp) z_eval) := by
    funext ω; ext r; simp [Y, c, deltaBreve_def]
  have hcov : (∑ k : Fin (n - N + 1), (c k) ^ 2 • W_u⁻¹) =
      deltaBreveGammaSq W_z z ztilde z_eval • W_u⁻¹ := by
    rw [← Finset.sum_smul, sum_sq_z_breve_dotProduct_eq_deltaBreveGammaSq hWz hz hN hz0 hb z_eval]
  rwa [hfun, hcov] at hsum

/-- Gaussian law of `γ(z_eval) • ν_u` for `ν_u ~ N(0, W_u⁻¹)` (Theorem 4.3, RHS). -/
theorem hasLaw_deltaBreveGamma_smul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ}
    (hWu : W_u.PosDef) (hWz : W_z.PosDef) (hz : LinearIndependent ℝ z) (hN : 0 < N)
    (hz0 : z ⟨0, hN⟩ = ztilde) (z_eval : Fin n → ℝ) {ν_u : Ω → EuclideanSpace ℝ (Fin m)}
    (hν : HasLaw ν_u (multivariateGaussian 0 W_u⁻¹) P) :
    HasLaw (fun ω ↦ deltaBreveGamma W_z z ztilde z_eval • ν_u ω)
      (multivariateGaussian 0 (deltaBreveGammaSq W_z z ztilde z_eval • W_u⁻¹)) P := by
  have hlaw := hasLaw_const_smul_multivariateGaussian_zero hWu.inv.posSemidef
    (deltaBreveGamma W_z z ztilde z_eval) hν
  rwa [deltaBreveGamma_def, Real.sq_sqrt (deltaBreveGammaSq_nonneg hWz hz hN hz0 z_eval)] at hlaw

/-- **Theorem 4.3**: `δ̆(z_eval)` and `γ(z_eval) • ν_u` share
the exact centered Gaussian law `N(0, γ(z_eval)² W_u⁻¹)` and hence have identical distributions. -/
theorem hasLaw_deltaBreve_eq_gamma_smul
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {W_u : Matrix (Fin m) (Fin m) ℝ} {W_z : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin N → Fin n → ℝ} {ztilde : Fin n → ℝ} {z_breve : Fin (n - N + 1) → Fin n → ℝ}
    (hWu : W_u.PosDef) (hWz : W_z.PosDef) (hz : LinearIndependent ℝ z) (hN : 0 < N)
    (hz0 : z ⟨0, hN⟩ = ztilde) (hb : IsComplementBasis W_z z ztilde z_breve)
    (z_eval : Fin n → ℝ) {u_breve : Fin (n - N + 1) → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun u_breve P)
    (hu : ∀ k, HasLaw (u_breve k) (multivariateGaussian 0 W_u⁻¹) P)
    {ν_u : Ω' → EuclideanSpace ℝ (Fin m)} (hν : HasLaw ν_u (multivariateGaussian 0 W_u⁻¹) P') :
    HasLaw (fun ω ↦ WithLp.toLp 2
          (deltaBreve W_z ztilde z_breve (fun k ↦ (u_breve k ω).ofLp) z_eval))
        (multivariateGaussian 0 (deltaBreveGammaSq W_z z ztilde z_eval • W_u⁻¹)) P ∧
      HasLaw (fun ω ↦ deltaBreveGamma W_z z ztilde z_eval • ν_u ω)
        (multivariateGaussian 0 (deltaBreveGammaSq W_z z ztilde z_eval • W_u⁻¹)) P' ∧
      P.map (fun ω ↦ WithLp.toLp 2
          (deltaBreve W_z ztilde z_breve (fun k ↦ (u_breve k ω).ofLp) z_eval)) =
        P'.map (fun ω ↦ deltaBreveGamma W_z z ztilde z_eval • ν_u ω) := by
  have h₁ := hasLaw_deltaBreve hWu hWz hz hN hz0 hb z_eval hindep hu
  have h₂ := hasLaw_deltaBreveGamma_smul hWu hWz hz hN hz0 z_eval hν
  exact ⟨h₁, h₂, h₁.map_eq.trans h₂.map_eq.symm⟩

end ComplementDiscrepancySampling

end Papers.arxiv_2402_10957
