module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mikhail Moklyachuk, "Prediction
   problem for continuous time stochastic processes with periodically correlated increments
   observed with noise", arXiv:2401.08642v1, https://arxiv.org/abs/2401.08642. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08642.SpectralFactorization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Factored Algebraic Mean-Square Error, Theorem 4.1, and Eq. (25) Discrepancy

Completes the spectral factorization prediction theory (Section 4, Part B) of Maksym Luz and
Mikhail Moklyachuk, *Prediction problem for continuous time stochastic processes with periodically
correlated increments observed with noise*, `arXiv:2401.08642v1`
(`main.tex`, L1142–1171), on the shared sequence Hilbert space
`HVec ι` under standard Lean axioms.

## Main declarations

- **Factored algebraic MSE & Theorem 4.1**: `factoredIntegralMse_hTildeTau_intervalIntegrable`,
  `factoredIntegralMse_eq_repairedAlgebraicMse`, `predictionMSE_eq_repairedAlgebraicMse`,
  `optimalSpectralChar_predictionMSE_eq_repairedAlgebraicMse`, `theorem_4_1_factored_prediction`.
- **Printed Eq. (25) discrepancy counterexample (`HVec (Fin 2)`)**: `printedEq25Mse`, `cexTheta`,
  `cexPsi`, `cexPhi`, `cexA`, `cexB`, `cexATau`, `cexG`, `cexF`, `cexPInv`, `cex_f_pos`,
  `cex_f_tendsto`, `cex_g_pos`, `cex_repairedAlgebraicMse_eq`, `cex_predictionMSE_eq`,
  `cex_admissible_and_optimal`, `cex_printedEq25Mse_eq`, `cex_printedEq25Mse_ne_true_mse`.

## Source correspondence

Cites `main.tex` (`arXiv:2401.08642v1`):
`\label{simple_poh A_e_n_c}` (L1142–1163) and Theorem 4.1 (`\label{thm3_e_n_c}`, L1168–1171).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08642

open Complex Filter InnerProductSpace MeasureTheory Set
open scoped ComplexConjugate Topology

/-! ### 1. Private Integrability, Continuity, and Parseval Bridge Helpers -/

section Helpers

private abbrev Iocπ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
private abbrev uIocπ : Measure ℝ := volume.restrict (Set.uIoc (-Real.pi) Real.pi)
private abbrev IIπ {E : Type*} [NormedAddCommGroup E] (φ : ℝ → E) : Prop :=
  IntervalIntegrable φ volume (-Real.pi) Real.pi

private lemma pi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]

private lemma clm_comp_one {ι : Type*} (M : HOp ι) : M ∘L 1 = M := by ext1 v; simp

private lemma clm_one_comp {ι : Type*} (M : HOp ι) : 1 ∘L M = M := by ext1 v; simp

private lemma inner_re_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E) :
    (inner ℂ v v).re = ‖v‖ ^ 2 := by
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]

private lemma sub_cexp_ne_zero {τ : ℕ} {x : ℝ} (h : cexp (I * x * τ) ≠ 1) :
    (1 : ℂ) - cexp (I * x * τ) ≠ 0 :=
  sub_ne_zero.mpr h.symm

private lemma sub_cexp_neg_ne_zero {τ : ℕ} {x : ℝ} (h : cexp (I * x * τ) ≠ 1) :
    (1 : ℂ) - cexp (-I * x * τ) ≠ 0 := by
  rw [show (1 : ℂ) - cexp (-I * x * τ) = starRingEnd ℂ ((1 : ℂ) - cexp (I * x * τ)) by
    simp [← exp_conj]]
  exact star_ne_zero.mpr (sub_cexp_ne_zero h)

private lemma integrand1_ae {ι : Type*} {φ : ℕ → HOp ι} {a : ℕ → HVec ι} {g : ℝ → HOp ι}
    (hφ : Summable fun m ↦ ‖φ m‖) (ha : Summable fun j ↦ ‖a j‖)
    (hg : ∀ᵐ x ∂Iocπ, g x = causalSeries φ x ∘L (causalSeries φ x).adjoint) :
    (fun x ↦ (spectralPairing (g x) (trigSeries a x) (trigSeries a x)).re) =ᵐ[uIocπ]
      fun x ↦ ‖∑' n : ℤ, cexp (I * x * n) •
        twoSidedSeq (rTauCoeff φ a) (cTauOneCoeff φ a) n‖ ^ 2 := by
  dsimp only [uIocπ]; rw [Set.uIoc_of_le pi_le]
  filter_upwards [hg] with x hgx
  rw [hgx, spectralPairing_comp_adjoint_self_re, causalTranspose_trigSeries_eq hφ ha x]

private lemma integrand2_ae {ι : Type*} {d τ : ℕ} {ψ θ φ : ℕ → HOp ι}
    {b a_tau : ℕ → HVec ι} {f g : ℝ → HOp ι} (hτ : 0 < τ)
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hφ : Summable fun m ↦ ‖φ m‖) (hb : Summable fun j ↦ ‖b j‖)
    (hat : Summable fun j ↦ ‖a_tau j‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hfact : ∀ᵐ x ∂Iocπ, (incWeight d τ x : ℂ) • combinedDensity d f g x =
      causalSeries θ x ∘L (causalSeries θ x).adjoint) :
    (fun x ↦ (spectralPairing (combinedDensity d f g x)
        (hTildeTau d τ ψ θ φ b a_tau x) (hTildeTau d τ ψ θ φ b a_tau x)).re) =ᵐ[uIocπ]
      fun x ↦ ‖∑' n : ℤ, cexp (I * x * n) •
        twoSidedSeq (rTauCoeff θ b) (cTauGCoeff ψ φ a_tau) n‖ ^ 2 := by
  have hrc := summable_rTau_and_cTauOne hθ hb
  have hzg := summable_zAction_and_cTauGCoeff hψ hφ hat
  dsimp only [uIocπ]; rw [Set.uIoc_of_le pi_le]
  filter_upwards [ae_ne_zero_and_cexp_ne_one hτ, hfact] with x ⟨hx, hexp⟩ hfx
  let S := ∑' n : ℤ, cexp (I * x * n) • twoSidedSeq (rTauCoeff θ b) (cTauGCoeff ψ φ a_tau) n
  have hF_eq : factoredR0F θ ψ φ b a_tau x = S := by
    rw [factoredR0F_def, ← tsum_exp_twoSidedSeq hrc.1 hzg.2.1 x]
  have hhx : hTildeTau d τ ψ θ φ b a_tau x =
      incFactor d τ x • transposeOp (causalSeries ψ x) S := by
    rw [hTildeTau_eq_factoredR0F, hF_eq]
  have hw0 : (incWeight d τ x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (incWeight_ne_zero hx hexp)
  have hcomb : combinedDensity d f g x =
      ((incWeight d τ x : ℂ)⁻¹) • (causalSeries θ x ∘L (causalSeries θ x).adjoint) := by
    have hsc := congrArg (((incWeight d τ x : ℂ)⁻¹) • ·) hfx
    rwa [smul_smul, inv_mul_cancel₀ hw0, one_smul] at hsc
  have hprod : causalSeries ψ x ∘L (causalSeries θ x ∘L (causalSeries θ x).adjoint) ∘L
      (causalSeries ψ x).adjoint = 1 := by
    calc causalSeries ψ x ∘L (causalSeries θ x ∘L (causalSeries θ x).adjoint) ∘L
          (causalSeries ψ x).adjoint
        = (causalSeries ψ x ∘L causalSeries θ x) ∘L
            ((causalSeries θ x).adjoint ∘L (causalSeries ψ x).adjoint) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (causalSeries ψ x ∘L causalSeries θ x) ∘L
            (causalSeries ψ x ∘L causalSeries θ x).adjoint := by
          rw [ContinuousLinearMap.adjoint_comp]
      _ = 1 := by
          rw [causalSeries_comp_eq_one hψ hθ hψθ x, ContinuousLinearMap.adjoint_one, clm_comp_one]
  rw [hhx, spectralPairing_smul_left, spectralPairing_smul_right, ← mul_assoc,
    incFactor_mul_star_self, hcomb, spectralPairing_op_smul, ← mul_assoc, mul_inv_cancel₀ hw0,
    one_mul, spectralPairing_transposeOp_both, hprod, spectralPairing_one, inner_re_self]

private lemma integrand3_pt {ι : Type*} {d τ : ℕ} {ψ θ φ : ℕ → HOp ι}
    {b a_tau : ℕ → HVec ι} {g : ℝ → HOp ι} {x : ℝ}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hφ : Summable fun m ↦ ‖φ m‖) (hb : Summable fun j ↦ ‖b j‖)
    (hat : Summable fun j ↦ ‖a_tau j‖)
    (hx : x ≠ 0) (hexp : cexp (I * x * τ) ≠ 1)
    (hgx : g x = causalSeries φ x ∘L (causalSeries φ x).adjoint) :
    ((I * x) ^ d / (1 - cexp (-I * x * τ)) ^ d) *
        spectralPairing (g x) (hTildeTau d τ ψ θ φ b a_tau x) (trigSeries a_tau x) =
      inner ℂ (∑' n : ℤ, cexp (I * x * n) •
          twoSidedSeq (zAction ψ φ a_tau) (cTauGCoeff ψ φ a_tau) n)
        (∑' n : ℤ, cexp (I * x * n) •
          twoSidedSeq (rTauCoeff θ b) (cTauGCoeff ψ φ a_tau) n) := by
  have hrc := summable_rTau_and_cTauOne hθ hb
  have hzg := summable_zAction_and_cTauGCoeff hψ hφ hat
  let S_F := ∑' n : ℤ, cexp (I * x * n) • twoSidedSeq (rTauCoeff θ b) (cTauGCoeff ψ φ a_tau) n
  have hhx : hTildeTau d τ ψ θ φ b a_tau x =
      incFactor d τ x • transposeOp (causalSeries ψ x) S_F := by
    rw [hTildeTau_eq_factoredR0F, factoredR0F_def, ← tsum_exp_twoSidedSeq hrc.1 hzg.2.1 x]
  have hcn : ((1 : ℂ) - cexp (-(I * x * τ))) ^ d ≠ 0 := by
    simpa [neg_mul] using pow_ne_zero d (sub_cexp_neg_ne_zero hexp)
  have hdiv : ((I * (x : ℂ)) ^ d / (1 - cexp (-I * x * τ)) ^ d) * incFactor d τ x = 1 := by
    rw [incFactor_def]
    field_simp [pow_ne_zero d (by simp [hx] : I * (x : ℂ) ≠ 0),
      pow_ne_zero d (sub_cexp_neg_ne_zero hexp), hcn]
  have hconj : ∀ (M : HOp ι) (v : HVec ι), M (conjVec v) = conjVec (conjOp M v) :=
    fun M v ↦ by rw [conjOp_apply, conjVec_conjVec]
  rw [hhx, spectralPairing_smul_left, ← mul_assoc, hdiv, one_mul, hgx,
    spectralPairing_transposeOp_left, spectralPairing_def, hconj, inner_conjVec_conjVec,
    conjOp_comp, ContinuousLinearMap.comp_apply, conjOp_causal_g_trigSeries_eq hψ hφ hat x]

private lemma integrand3_and_4_ae {ι : Type*} {d τ : ℕ} {ψ θ φ : ℕ → HOp ι}
    {b a_tau : ℕ → HVec ι} {g : ℝ → HOp ι} (hτ : 0 < τ)
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hφ : Summable fun m ↦ ‖φ m‖) (hb : Summable fun j ↦ ‖b j‖)
    (hat : Summable fun j ↦ ‖a_tau j‖)
    (hg : ∀ᵐ x ∂Iocπ, g x = causalSeries φ x ∘L (causalSeries φ x).adjoint) :
    ((fun x : ℝ ↦ (((I * x) ^ d / (1 - cexp (-I * x * τ)) ^ d) *
        spectralPairing (g x) (hTildeTau d τ ψ θ φ b a_tau x) (trigSeries a_tau x)).re) =ᵐ[uIocπ]
      fun x : ℝ ↦ (inner ℂ (∑' n : ℤ, cexp (I * x * n) •
          twoSidedSeq (zAction ψ φ a_tau) (cTauGCoeff ψ φ a_tau) n)
        (∑' n : ℤ, cexp (I * x * n) •
          twoSidedSeq (rTauCoeff θ b) (cTauGCoeff ψ φ a_tau) n)).re) ∧
    ((fun x : ℝ ↦ (((-I * x) ^ d / (1 - cexp (I * x * τ)) ^ d) *
        spectralPairing (g x) (trigSeries a_tau x) (hTildeTau d τ ψ θ φ b a_tau x)).re) =ᵐ[uIocπ]
      fun x : ℝ ↦ (inner ℂ (∑' n : ℤ, cexp (I * x * n) •
          twoSidedSeq (zAction ψ φ a_tau) (cTauGCoeff ψ φ a_tau) n)
        (∑' n : ℤ, cexp (I * x * n) •
          twoSidedSeq (rTauCoeff θ b) (cTauGCoeff ψ φ a_tau) n)).re) := by
  dsimp only [uIocπ]; rw [Set.uIoc_of_le pi_le]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_ne_zero_and_cexp_ne_one hτ, hg] with x ⟨hx, hexp⟩ hgx
    rw [integrand3_pt hψ hθ hφ hb hat hx hexp hgx]
  · filter_upwards [ae_ne_zero_and_cexp_ne_one hτ, hg] with x ⟨hx, hexp⟩ hgx
    have hstar_fac : star ((I * (x : ℂ)) ^ d / (1 - cexp (-I * x * τ)) ^ d) =
        (-I * x) ^ d / (1 - cexp (I * x * τ)) ^ d := by
      simp [star_div₀, ← exp_conj, neg_mul]
    have hgsa : IsSelfAdjoint (g x) := by
      rw [hgx]; exact (isSelfAdjoint_comp_adjoint (causalSeries φ x)).1
    have hstar_sp : star (spectralPairing (g x) (hTildeTau d τ ψ θ φ b a_tau x)
          (trigSeries a_tau x)) =
        spectralPairing (g x) (trigSeries a_tau x) (hTildeTau d τ ψ θ φ b a_tau x) := by
      rw [spectralPairing_def, spectralPairing_def, RCLike.star_def, inner_conj_symm,
        ← ContinuousLinearMap.adjoint_inner_right, hgsa.adjoint_eq]
    have hfull : ((-I * x) ^ d / (1 - cexp (I * x * τ)) ^ d) *
          spectralPairing (g x) (trigSeries a_tau x) (hTildeTau d τ ψ θ φ b a_tau x) =
        star (((I * x) ^ d / (1 - cexp (-I * x * τ)) ^ d) *
          spectralPairing (g x) (hTildeTau d τ ψ θ φ b a_tau x) (trigSeries a_tau x)) := by
      rw [star_mul, mul_comm (star _), hstar_fac, hstar_sp]
    rw [hfull, RCLike.star_def, conj_re, integrand3_pt hψ hθ hφ hb hat hx hexp hgx]

private lemma hpInv_ae_of {ι : Type*} {d τ : ℕ} {ψ θ : ℕ → HOp ι}
    {f g pInv : ℝ → HOp ι} (hτ : 0 < τ)
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (hinv : ∀ᵐ x ∂Iocπ, combinedDensity d f g x ∘L pInv x = 1)
    (hfact : ∀ᵐ x ∂Iocπ, (incWeight d τ x : ℂ) • combinedDensity d f g x =
      causalSeries θ x ∘L (causalSeries θ x).adjoint) :
    ∀ᵐ x ∂Iocπ, ((incWeight d τ x)⁻¹ : ℂ) • pInv x =
      (causalSeries ψ x).adjoint ∘L causalSeries ψ x := by
  filter_upwards [ae_ne_zero_and_cexp_ne_one hτ, hinv, hfact] with x ⟨hx, hexp⟩ hi hf
  exact inv_incWeight_smul_inv_eq_adjoint_comp hψ hθ hψθ hθψ hx hexp hf hi

private lemma hP_int_of {ι : Type*} {d τ : ℕ} {ψ θ : ℕ → HOp ι}
    {f g pInv : ℝ → HOp ι} (hτ : 0 < τ)
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (hinv : ∀ᵐ x ∂Iocπ, combinedDensity d f g x ∘L pInv x = 1)
    (hfact : ∀ᵐ x ∂Iocπ, (incWeight d τ x : ℂ) • combinedDensity d f g x =
      causalSeries θ x ∘L (causalSeries θ x).adjoint) :
    IIπ (fun x ↦ ((incWeight d τ x)⁻¹ : ℂ) • pInv x) := by
  have hp := hpInv_ae_of hτ hψ hθ hψθ hθψ hinv hfact
  have hc : Continuous fun x : ℝ ↦ (causalSeries ψ x).adjoint ∘L causalSeries ψ x :=
    (ContinuousLinearMap.adjoint.continuous.comp (continuous_causalSeries hψ)).mul
      (continuous_causalSeries hψ)
  refine (hc.intervalIntegrable (-Real.pi) Real.pi).congr_ae ?_
  rw [Set.uIoc_of_le pi_le]
  exact Filter.EventuallyEq.symm hp

private lemma hT_int_of {ι : Type*} {d τ : ℕ} {ψ θ φ : ℕ → HOp ι}
    {f g pInv : ℝ → HOp ι} (hτ : 0 < τ)
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hφ : Summable fun m ↦ ‖φ m‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (hg : ∀ᵐ x ∂Iocπ, g x = causalSeries φ x ∘L (causalSeries φ x).adjoint)
    (hinv : ∀ᵐ x ∂Iocπ, combinedDensity d f g x ∘L pInv x = 1)
    (hfact : ∀ᵐ x ∂Iocπ, (incWeight d τ x : ℂ) • combinedDensity d f g x =
      causalSeries θ x ∘L (causalSeries θ x).adjoint) :
    IIπ (fun x ↦ ((incWeight d τ x)⁻¹ : ℂ) • (g x ∘L pInv x)) := by
  have hp := hpInv_ae_of hτ hψ hθ hψθ hθψ hinv hfact
  have hcφ : Continuous fun x : ℝ ↦ causalSeries φ x ∘L (causalSeries φ x).adjoint :=
    (continuous_causalSeries hφ).mul
      (ContinuousLinearMap.adjoint.continuous.comp (continuous_causalSeries hφ))
  have hcψ : Continuous fun x : ℝ ↦ (causalSeries ψ x).adjoint ∘L causalSeries ψ x :=
    (ContinuousLinearMap.adjoint.continuous.comp (continuous_causalSeries hψ)).mul
      (continuous_causalSeries hψ)
  refine ((hcφ.mul hcψ).intervalIntegrable (-Real.pi) Real.pi).congr_ae ?_
  rw [Set.uIoc_of_le pi_le]
  filter_upwards [hg, hp] with x hgx hpx
  dsimp only [Pi.mul_apply]
  rw [← hgx, ← hpx]
  change g x ∘L (((incWeight d τ x)⁻¹ : ℂ) • pInv x) = _
  rw [ContinuousLinearMap.comp_smul]

private lemma hQ_int_of {ι : Type*} {d τ : ℕ} {ψ θ φ : ℕ → HOp ι}
    {f g pInv : ℝ → HOp ι} (hτ : 0 < τ)
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hφ : Summable fun m ↦ ‖φ m‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (hg : ∀ᵐ x ∂Iocπ, g x = causalSeries φ x ∘L (causalSeries φ x).adjoint)
    (hinv : ∀ᵐ x ∂Iocπ, combinedDensity d f g x ∘L pInv x = 1)
    (hfact : ∀ᵐ x ∂Iocπ, (incWeight d τ x : ℂ) • combinedDensity d f g x =
      causalSeries θ x ∘L (causalSeries θ x).adjoint) :
    IIπ (fun x ↦ f x ∘L pInv x ∘L g x) := by
  have hp := hpInv_ae_of hτ hψ hθ hψθ hθψ hinv hfact
  have hcφ : Continuous fun x : ℝ ↦ causalSeries φ x ∘L (causalSeries φ x).adjoint :=
    (continuous_causalSeries hφ).mul
      (ContinuousLinearMap.adjoint.continuous.comp (continuous_causalSeries hφ))
  have hcψ : Continuous fun x : ℝ ↦ (causalSeries ψ x).adjoint ∘L causalSeries ψ x :=
    (ContinuousLinearMap.adjoint.continuous.comp (continuous_causalSeries hψ)).mul
      (continuous_causalSeries hψ)
  have hcw : Continuous fun x : ℝ ↦ ((‖(1 : ℂ) - cexp (I * x * τ)‖ ^ (2 * d) : ℝ) : ℂ) := by
    fun_prop
  have hc : Continuous fun x : ℝ ↦
      (causalSeries φ x ∘L (causalSeries φ x).adjoint) -
        ((‖(1 : ℂ) - cexp (I * x * τ)‖ ^ (2 * d) : ℝ) : ℂ) •
          ((causalSeries φ x ∘L (causalSeries φ x).adjoint) ∘L
            ((causalSeries ψ x).adjoint ∘L causalSeries ψ x) ∘L
            (causalSeries φ x ∘L (causalSeries φ x).adjoint)) :=
    hcφ.sub (hcw.smul (hcφ.mul (hcψ.mul hcφ)))
  refine (hc.intervalIntegrable (-Real.pi) Real.pi).congr_ae ?_
  rw [Set.uIoc_of_le pi_le]
  filter_upwards [ae_ne_zero_and_cexp_ne_one hτ, hg, hinv, hp] with x ⟨hx, hexp⟩ hgx hix hpx
  have hw0 : incWeight d τ x ≠ 0 := incWeight_ne_zero hx hexp
  have hf_eq : f x = combinedDensity d f g x - ((x : ℂ) ^ (2 * d)) • g x := by
    rw [combinedDensity_def]; abel
  have hpinv_eq : pInv x = (incWeight d τ x : ℂ) • ((causalSeries ψ x).adjoint ∘L
      causalSeries ψ x) := by
    rw [← hpx, smul_smul, mul_inv_cancel₀ (ofReal_ne_zero.mpr hw0), one_smul]
  have hwx : (x : ℂ) ^ (2 * d) * (incWeight d τ x : ℂ) =
      ((‖(1 : ℂ) - cexp (I * x * τ)‖ ^ (2 * d) : ℝ) : ℂ) := by
    rw [incWeight_def, ofReal_div, ofReal_pow, ofReal_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ (ofReal_ne_zero.mpr hx))]
  have hrhs : f x ∘L pInv x ∘L g x =
      g x - ((‖(1 : ℂ) - cexp (I * x * τ)‖ ^ (2 * d) : ℝ) : ℂ) •
        (g x ∘L ((causalSeries ψ x).adjoint ∘L causalSeries ψ x) ∘L g x) := by
    rw [hf_eq, ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp]
    congr 1
    · rw [← ContinuousLinearMap.comp_assoc, hix, clm_one_comp]
    · rw [hpinv_eq, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        smul_smul, hwx]
  rw [← hgx, hrhs]

end Helpers

/-! ### 2. Factored Algebraic MSE Formula and Theorem 4.1 -/

section Theorem41MSE

variable {ι : Type*} {d τ : ℕ} {ψ θ φ : ℕ → HOp ι} {a b a_tau : ℕ → HVec ι}
  {f g pInv : ℝ → HOp ι}

/-- Interval integrability of all four integrals in `factoredIntegralMse` evaluated at
`hTildeTau`. -/
theorem factoredIntegralMse_hTildeTau_intervalIntegrable (hτ : 0 < τ)
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖) (hφ : Summable fun m ↦ ‖φ m‖)
    (ha : Summable fun j ↦ ‖a j‖) (hb : Summable fun j ↦ ‖b j‖)
    (hat : Summable fun j ↦ ‖a_tau j‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hg : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      g x = causalSeries φ x ∘L (causalSeries φ x).adjoint)
    (hfact : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ x : ℂ) • combinedDensity d f g x =
        causalSeries θ x ∘L (causalSeries θ x).adjoint) :
    IntervalIntegrable (fun x ↦ (spectralPairing (g x) (trigSeries a x) (trigSeries a x)).re)
      volume (-Real.pi) Real.pi ∧
    IntervalIntegrable (fun x ↦ (spectralPairing (combinedDensity d f g x)
        (hTildeTau d τ ψ θ φ b a_tau x) (hTildeTau d τ ψ θ φ b a_tau x)).re)
      volume (-Real.pi) Real.pi ∧
    IntervalIntegrable (fun x : ℝ ↦ (((I * x) ^ d / (1 - cexp (-I * x * τ)) ^ d) *
        spectralPairing (g x) (hTildeTau d τ ψ θ φ b a_tau x) (trigSeries a_tau x)).re)
      volume (-Real.pi) Real.pi ∧
    IntervalIntegrable (fun x : ℝ ↦ (((-I * x) ^ d / (1 - cexp (I * x * τ)) ^ d) *
        spectralPairing (g x) (trigSeries a_tau x) (hTildeTau d τ ψ θ φ b a_tau x)).re)
      volume (-Real.pi) Real.pi := by
  have hrcφ := summable_rTau_and_cTauOne hφ ha
  have hrcθ := summable_rTau_and_cTauOne hθ hb
  have hzg := summable_zAction_and_cTauGCoeff hψ hφ hat
  have h1 := integrand1_ae hφ ha hg
  have h2 := integrand2_ae (f := f) (g := g) hτ hψ hθ hφ hb hat hψθ hfact
  obtain ⟨h3, h4⟩ := integrand3_and_4_ae (d := d) (τ := τ) hτ hψ hθ hφ hb hat hg
  have hc1 : Continuous fun x : ℝ ↦ ‖∑' n : ℤ, cexp (I * x * n) •
      twoSidedSeq (rTauCoeff φ a) (cTauOneCoeff φ a) n‖ ^ 2 :=
    (continuous_twoSided_fourier hrcφ.1 hrcφ.2).norm.pow 2
  have hc2 : Continuous fun x : ℝ ↦ ‖∑' n : ℤ, cexp (I * x * n) •
      twoSidedSeq (rTauCoeff θ b) (cTauGCoeff ψ φ a_tau) n‖ ^ 2 :=
    (continuous_twoSided_fourier hrcθ.1 hzg.2.1).norm.pow 2
  have hc3 : Continuous fun x : ℝ ↦ (inner ℂ
      (∑' n : ℤ, cexp (I * x * n) • twoSidedSeq (zAction ψ φ a_tau) (cTauGCoeff ψ φ a_tau) n)
      (∑' n : ℤ, cexp (I * x * n) •
        twoSidedSeq (rTauCoeff θ b) (cTauGCoeff ψ φ a_tau) n)).re :=
    Complex.continuous_re.comp (continuous_inner.comp
      ((continuous_twoSided_fourier hzg.1 hzg.2.1).prodMk
        (continuous_twoSided_fourier hrcθ.1 hzg.2.1)))
  exact ⟨(hc1.intervalIntegrable (-Real.pi) Real.pi).congr_ae h1.symm,
    (hc2.intervalIntegrable (-Real.pi) Real.pi).congr_ae h2.symm,
    (hc3.intervalIntegrable (-Real.pi) Real.pi).congr_ae h3.symm,
    (hc3.intervalIntegrable (-Real.pi) Real.pi).congr_ae h4.symm⟩

/-- Exact Parseval evaluation `factoredIntegralMse ... (hTildeTau ...) = repairedAlgebraicMse`. -/
theorem factoredIntegralMse_eq_repairedAlgebraicMse (hτ : 0 < τ)
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖) (hφ : Summable fun m ↦ ‖φ m‖)
    (ha : Summable fun j ↦ ‖a j‖) (hb : Summable fun j ↦ ‖b j‖)
    (hat : Summable fun j ↦ ‖a_tau j‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hg : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      g x = causalSeries φ x ∘L (causalSeries φ x).adjoint)
    (hfact : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ x : ℂ) • combinedDensity d f g x =
        causalSeries θ x ∘L (causalSeries θ x).adjoint) :
    factoredIntegralMse d τ a a_tau f g (hTildeTau d τ ψ θ φ b a_tau) =
      repairedAlgebraicMse ψ φ θ a b a_tau := by
  have hrcφ := summable_rTau_and_cTauOne hφ ha
  have hrcθ := summable_rTau_and_cTauOne hθ hb
  have hzg := summable_zAction_and_cTauGCoeff hψ hφ hat
  have h1 := integrand1_ae hφ ha hg
  have h2 := integrand2_ae (f := f) (g := g) hτ hψ hθ hφ hb hat hψθ hfact
  obtain ⟨h3, h4⟩ := integrand3_and_4_ae (d := d) (τ := τ) hτ hψ hθ hφ hb hat hg
  have hp1 := parseval_twoSided_norm_sq hrcφ.1 hrcφ.2
  have hp2 := parseval_twoSided_norm_sq hrcθ.1 hzg.2.1
  have hp3 := parseval_twoSided_inner_re hzg.1 hrcθ.1 hzg.2.1
  rw [factoredIntegralMse_def,
    intervalIntegral.integral_congr_ae_restrict h1,
    intervalIntegral.integral_congr_ae_restrict h2,
    intervalIntegral.integral_congr_ae_restrict h3,
    intervalIntegral.integral_congr_ae_restrict h4,
    hp1, hp2, hp3, repairedAlgebraicMse_def,
    show (∑' n : ℕ, ‖rTauCoeff φ a n‖ ^ 2) = ∑' n : ℕ, ‖phiTransposeAction φ a n‖ ^ 2 from
      tsum_congr fun n ↦ by rw [rTauCoeff_def, phiTransposeAction_def],
    show (∑' m : ℕ, ‖cTauOneCoeff φ a (m + 1)‖ ^ 2) =
        ∑' m : ℕ, ‖phiTildeAction φ a (m + 1)‖ ^ 2 from
      tsum_congr fun m ↦ by rw [cTauOneCoeff_def, phiTildeAction_def]]
  ring

/-- Algebraic mean-square error evaluation for any spectral characteristic `hTau` satisfying
`incFactor • trigSeries b - hTau = hTildeTau` a.e. on `(-π, π]`. -/
theorem predictionMSE_eq_repairedAlgebraicMse {hTau : ℝ → HVec ι} (hτ : 0 < τ)
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖) (hφ : Summable fun m ↦ ‖φ m‖)
    (ha : Summable fun j ↦ ‖a j‖) (hb : Summable fun j ↦ ‖b j‖)
    (hat : Summable fun j ↦ ‖a_tau j‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hg : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      g x = causalSeries φ x ∘L (causalSeries φ x).adjoint)
    (hfact : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ x : ℂ) • combinedDensity d f g x =
        causalSeries θ x ∘L (causalSeries θ x).adjoint)
    (hA : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      trigSeries a_tau x = (1 - cexp (I * x * τ)) ^ d • trigSeries a x)
    (hh : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      incFactor d τ x • trigSeries b x - hTau x = hTildeTau d τ ψ θ φ b a_tau x) :
    predictionMSE d τ f g (trigSeries b) (trigSeries a) hTau =
      repairedAlgebraicMse ψ φ θ a b a_tau := by
  obtain ⟨hI1, hI2, hI3, hI4⟩ :=
    factoredIntegralMse_hTildeTau_intervalIntegrable (f := f) (g := g)
      hτ hψ hθ hφ ha hb hat hψθ hg hfact
  rw [predictionMSE_eq_factoredIntegralMse hτ hA hh hI1 hI2 hI3 hI4,
    factoredIntegralMse_eq_repairedAlgebraicMse hτ hψ hθ hφ ha hb hat hψθ hg hfact]

/-- Evaluation of `predictionMSE` at the factored `optimalSpectralChar` equals
`repairedAlgebraicMse`. -/
theorem optimalSpectralChar_predictionMSE_eq_repairedAlgebraicMse (hτ : 0 < τ)
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖) (hφ : Summable fun m ↦ ‖φ m‖)
    (ha : Summable fun j ↦ ‖a j‖) (hb : Summable fun j ↦ ‖b j‖)
    (hat : Summable fun j ↦ ‖a_tau j‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (hinv : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      combinedDensity d f g x ∘L pInv x = 1)
    (hg : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      g x = causalSeries φ x ∘L (causalSeries φ x).adjoint)
    (hfact : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ x : ℂ) • combinedDensity d f g x =
        causalSeries θ x ∘L (causalSeries θ x).adjoint)
    (hA : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      trigSeries a_tau x = (1 - cexp (I * x * τ)) ^ d • trigSeries a x) :
    predictionMSE d τ f g (trigSeries b) (trigSeries a)
        (optimalSpectralChar d τ g pInv (trigSeries b) (trigSeries a_tau)
          (trigSeries (pInvAction θ (fun j ↦ b j - tAction ψ φ a_tau j)))) =
      repairedAlgebraicMse ψ φ θ a b a_tau := by
  refine predictionMSE_eq_repairedAlgebraicMse hτ hψ hθ hφ ha hb hat hψθ hg hfact hA ?_
  filter_upwards [ae_ne_zero_and_cexp_ne_one hτ, hg, hfact, hinv]
    with x ⟨hx, hexp⟩ hgx hfx hix
  have hopt := (optimalSpectralChar_eq_factored_and_sub_hTilde
    hψ hθ hφ hb hat hψθ hθψ hgx hx hexp hfx hix).2
  rw [hopt]; abel

/-- Theorem 4.1 (`\label{thm3_e_n_c}`, `main.tex` L1168–1171): under canonical factorizations of
`f + x^{2d} g` and `g`, `optimalSpectralChar` admits the strictly negative-frequency factored
representation, satisfies orthogonality to the past and admissibility, achieves minimum
`predictionMSE` among all past-admissible spectral characteristics, and has MSE equal to
`repairedAlgebraicMse`. -/
theorem theorem_4_1_factored_prediction (hτ : 0 < τ)
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖) (hφ : Summable fun m ↦ ‖φ m‖)
    (ha : Summable fun j ↦ ‖a j‖) (hb : Summable fun j ↦ ‖b j‖)
    (hat : Summable fun j ↦ ‖a_tau j‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (hspec : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f x).IsPositive ∧ (g x).IsPositive ∧
      pInv x ∘L combinedDensity d f g x = 1 ∧ combinedDensity d f g x ∘L pInv x = 1)
    (hg : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      g x = causalSeries φ x ∘L (causalSeries φ x).adjoint)
    (hfact : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (incWeight d τ x : ℂ) • combinedDensity d f g x =
        causalSeries θ x ∘L (causalSeries θ x).adjoint)
    (hA : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      trigSeries a_tau x = (1 - cexp (I * x * τ)) ^ d • trigSeries a x) :
    let hStar := optimalSpectralChar d τ g pInv (trigSeries b) (trigSeries a_tau)
      (trigSeries (pInvAction θ (fun j ↦ b j - tAction ψ φ a_tau j)))
    (∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      hStar x = incFactor d τ x • transposeOp (causalSeries ψ x)
        (vecSeriesMinusOne (cTauOneCoeff θ b) x - vecSeriesMinusOne (cTauGCoeff ψ φ a_tau) x) ∧
      hStar x = incFactor d τ x • trigSeries b x - hTildeTau d τ ψ θ φ b a_tau x) ∧
    IsOrthogonalToPast d τ f g (trigSeries b) (trigSeries a) hStar ∧
    IsPastAdmissible d τ hStar ∧
    (∀ h : ℝ → HVec ι, IsPastAdmissible d τ h →
      IntervalIntegrable (mseIntegrand d τ f g (trigSeries b) (trigSeries a) h)
        volume (-Real.pi) Real.pi →
      predictionMSE d τ f g (trigSeries b) (trigSeries a) hStar ≤
        predictionMSE d τ f g (trigSeries b) (trigSeries a) h) ∧
    predictionMSE d τ f g (trigSeries b) (trigSeries a) hStar =
      repairedAlgebraicMse ψ φ θ a b a_tau := by
  intro hStar
  have hinv := hspec.mono fun _ h ↦ h.2.2.2
  have hpInv := hpInv_ae_of hτ hψ hθ hψθ hθψ hinv hfact
  have hP_int := hP_int_of hτ hψ hθ hψθ hθψ hinv hfact
  have hT_int := hT_int_of hτ hψ hθ hφ hψθ hθψ hg hinv hfact
  have hQ_int := hQ_int_of hτ hψ hθ hφ hψθ hθψ hg hinv hfact
  let c_seq := pInvAction θ (fun j ↦ b j - tAction ψ φ a_tau j)
  have hc_sum : Summable fun l ↦ ‖c_seq l‖ :=
    summable_norm_pInvAction_sub_tAction hψ hθ hφ hb hat hψθ
  let Cb : ℝ := ∑' m : ℕ, ‖b m‖
  let Ct : ℝ := ((∑' n, ‖ψ n‖) * ((∑' n, ‖ψ n‖) * (∑' r : ℤ, ‖gFourierCoeff φ r‖))) *
    (∑' m, ‖a_tau m‖)
  have hC : 0 ≤ Cb + Ct := add_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)
    (mul_nonneg (mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)
      (mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)
        (tsum_nonneg fun _ ↦ norm_nonneg _))) (tsum_nonneg fun _ ↦ norm_nonneg _))
  have hbd : ∀ j : ℕ, ‖b j - tAction ψ φ a_tau j‖ ≤ Cb + Ct := fun j ↦
    (norm_sub_le _ _).trans (add_le_add (hb.le_tsum j fun _ _ ↦ norm_nonneg _)
      (norm_tAction_le hψ hφ hat j))
  have hsolve : ∀ l : ℕ, b l - ∑' j : ℕ, tBlock d τ g pInv l j (a_tau j) =
      ∑' j : ℕ, pBlock d τ pInv l j (c_seq j) := fun l ↦ by
    have ht_eq : (∑' j : ℕ, tBlock d τ g pInv l j (a_tau j)) = tAction ψ φ a_tau l := by
      rw [tAction_def]
      exact tsum_congr fun j ↦ by rw [tBlockFactored_eq_tBlock hψ hφ hg hpInv l j]
    have hp_eq : (∑' j : ℕ, pBlock d τ pInv l j (c_seq j)) =
        ∑' j : ℕ, pBlockFactored ψ l j (c_seq j) :=
      tsum_congr fun j ↦ by rw [pBlockFactored_eq_pBlock hψ hpInv l j]
    rw [ht_eq, hp_eq]
    exact (tsum_pBlockFactored_pInvAction_eq_self hψ hθ hψθ hθψ hC hbd l).symm
  have hrepr : ∀ᵐ x ∂Iocπ,
      hStar x = incFactor d τ x • transposeOp (causalSeries ψ x)
        (vecSeriesMinusOne (cTauOneCoeff θ b) x - vecSeriesMinusOne (cTauGCoeff ψ φ a_tau) x) ∧
      hStar x = incFactor d τ x • trigSeries b x - hTildeTau d τ ψ θ φ b a_tau x := by
    filter_upwards [ae_ne_zero_and_cexp_ne_one hτ, hg, hfact, hinv]
      with x ⟨hx, hexp⟩ hgx hfx hix
    exact optimalSpectralChar_eq_factored_and_sub_hTilde
      hψ hθ hφ hb hat hψθ hθψ hgx hx hexp hfx hix
  refine ⟨hrepr,
    theorem_3_1_isOrthogonalToPast hτ hc_sum rfl (hspec.mono fun _ h ↦ h.2.2.1) hA,
    theorem_3_1_isPastAdmissible hτ hb hat hc_sum rfl rfl rfl hP_int hT_int hsolve,
    fun _ hh_adm hh_int ↦ theorem_3_1_pythagorean_optimality hτ ha hb hat hc_sum
      rfl rfl rfl rfl hspec hA hP_int hT_int hQ_int hsolve hh_adm hh_int,
    optimalSpectralChar_predictionMSE_eq_repairedAlgebraicMse
      hτ hψ hθ hφ ha hb hat hψθ hθψ hinv hg hfact hA⟩

end Theorem41MSE

/-! ### 3. Printed Eq. (25) Counterexample on `HVec (Fin 2)` (`d = 1`, `τ = 1`) -/

/-- Printed Eq. (25) algebraic mean-square error expression (`\label{simple_poh A_e_n_c}`,
`main.tex` L1156–1160), using `a_tau` in the leading `Φ` norms, the strictly positive-index
projection `C_{τ,g}^-`, and unweighted inner products. -/
def printedEq25Mse {ι : Type*} (ψ φ θ : ℕ → HOp ι) (b a_tau : ℕ → HVec ι) : ℝ :=
  (∑' n : ℕ, ‖phiTransposeAction φ a_tau n‖ ^ 2) +
  (∑' m : ℕ, ‖phiTildeAction φ a_tau (m + 1)‖ ^ 2) +
  (∑' m : ℕ, inner ℂ (rTauCoeff θ b m)
    (rTauCoeff θ b m - if m = 0 then 0 else cTauGCoeff ψ φ a_tau m)).re -
  (∑' m : ℕ, inner ℂ (zAction ψ φ a_tau m) (rTauCoeff θ b m)).re -
  (∑' m : ℕ, inner ℂ (cTauGCoeff ψ φ a_tau (m + 1)) (zAction ψ φ a_tau (m + 1))).re

theorem printedEq25Mse_def {ι : Type*} (ψ φ θ : ℕ → HOp ι) (b a_tau : ℕ → HVec ι) :
    printedEq25Mse ψ φ θ b a_tau =
      (∑' n : ℕ, ‖phiTransposeAction φ a_tau n‖ ^ 2) +
      (∑' m : ℕ, ‖phiTildeAction φ a_tau (m + 1)‖ ^ 2) +
      (∑' m : ℕ, inner ℂ (rTauCoeff θ b m)
        (rTauCoeff θ b m - if m = 0 then 0 else cTauGCoeff ψ φ a_tau m)).re -
      (∑' m : ℕ, inner ℂ (zAction ψ φ a_tau m) (rTauCoeff θ b m)).re -
      (∑' m : ℕ, inner ℂ (cTauGCoeff ψ φ a_tau (m + 1)) (zAction ψ φ a_tau (m + 1))).re := by
  rfl

/-- Counterexample canonical factor `Θ_τ` on `HVec (Fin 2)` (`5 • 1` at `0`, `1` at `1`). -/
def cexTheta : ℕ → HOp (Fin 2)
  | 0 => (5 : ℂ) • 1
  | 1 => 1
  | _ + 2 => 0

theorem cexTheta_def (k : ℕ) :
    cexTheta k = match k with | 0 => (5 : ℂ) • 1 | 1 => 1 | _ + 2 => 0 := by
  cases k with | zero => rfl | succ k => cases k <;> rfl

/-- Counterexample inverse canonical factor `Ψ_τ` (`(-1/5)^k • (1/5 • 1)`). -/
def cexPsi (k : ℕ) : HOp (Fin 2) := ((-1 / 5 : ℂ) ^ k * (1 / 5 : ℂ)) • 1

theorem cexPsi_def (k : ℕ) :
    cexPsi k = ((-1 / 5 : ℂ) ^ k * (1 / 5 : ℂ)) • 1 := by rfl

/-- Counterexample noise factor `Φ` (`1` at `0`, `0` elsewhere). -/
def cexPhi : ℕ → HOp (Fin 2)
  | 0 => 1
  | _ + 1 => 0

theorem cexPhi_def (k : ℕ) : cexPhi k = match k with | 0 => 1 | _ + 1 => 0 := by
  cases k <;> rfl

/-- Counterexample noise functional sequence `a` (`stdBasis 0` at `0`, `0` elsewhere). -/
def cexA : ℕ → HVec (Fin 2)
  | 0 => stdBasis 0
  | _ + 1 => 0

theorem cexA_def (k : ℕ) : cexA k = match k with | 0 => stdBasis 0 | _ + 1 => 0 := by
  cases k <;> rfl

/-- Counterexample observed-increment functional sequence `b = D¹ a` on `HVec (Fin 2)`. -/
def cexB : ℕ → HVec (Fin 2)
  | 0 => stdBasis 0
  | _ + 1 => 0

theorem cexB_def (k : ℕ) : cexB k = match k with | 0 => stdBasis 0 | _ + 1 => 0 := by
  cases k <;> rfl

/-- Counterexample differenced noise sequence `a^τ` (`e₀` at `0`, `-e₀` at `1`). -/
def cexATau : ℕ → HVec (Fin 2)
  | 0 => stdBasis 0
  | 1 => -stdBasis 0
  | _ + 2 => 0

theorem cexATau_def (k : ℕ) :
    cexATau k = match k with | 0 => stdBasis 0 | 1 => -stdBasis 0 | _ + 2 => 0 := by
  cases k with | zero => rfl | succ k => cases k <;> rfl

/-- Counterexample noise spectral density `g(x) = 1` on `HVec (Fin 2)`. -/
def cexG (_ : ℝ) : HOp (Fin 2) := 1

theorem cexG_def (x : ℝ) : cexG x = 1 := by rfl

/-- Counterexample signal spectral density `f(x)` on `HVec (Fin 2)` for `d = 1`, `τ = 1`, extended
continuously across `e^{ix} = 1` by `36 • 1`. -/
def cexF (x : ℝ) : HOp (Fin 2) :=
  if cexp (I * x) = 1 then (36 : ℂ) • 1
  else ((x ^ 2 * (‖(5 : ℂ) + cexp (-I * x)‖ ^ 2 / ‖(1 : ℂ) - cexp (I * x)‖ ^ 2 - 1) : ℝ) : ℂ) • 1

theorem cexF_def (x : ℝ) :
    cexF x = if cexp (I * x) = 1 then (36 : ℂ) • 1
      else ((x ^ 2 * (‖(5 : ℂ) + cexp (-I * x)‖ ^ 2 /
        ‖(1 : ℂ) - cexp (I * x)‖ ^ 2 - 1) : ℝ) : ℂ) • 1 := by rfl

/-- Pointwise inverse of `combinedDensity 1 cexF cexG` on `HVec (Fin 2)`. -/
def cexPInv (x : ℝ) : HOp (Fin 2) :=
  ((incWeight 1 1 x * (‖(5 : ℂ) + cexp (-I * x)‖ ^ 2)⁻¹ : ℝ) : ℂ) • 1

theorem cexPInv_def (x : ℝ) :
    cexPInv x = ((incWeight 1 1 x * (‖(5 : ℂ) + cexp (-I * x)‖ ^ 2)⁻¹ : ℝ) : ℂ) • 1 := by rfl

section Eq25Counterexample

private lemma norm_one_sub_cexp_sq (x : ℝ) :
    ‖(1 : ℂ) - cexp (I * x)‖ ^ 2 = 2 * (1 - Real.cos x) := by
  have heq : (1 : ℂ) - cexp (I * x) =
      ((1 - Real.cos x : ℝ) : ℂ) + ((-Real.sin x : ℝ) : ℂ) * I := by
    rw [mul_comm I, exp_mul_I]; push_cast; ring
  rw [← normSq_eq_norm_sq, heq, normSq_add_mul_I]; nlinarith [Real.cos_sq_add_sin_sq x]

private lemma norm_cexp_I_mul_real (r : ℝ) : ‖cexp (I * r)‖ = 1 := by
  rw [mul_comm]; exact norm_exp_ofReal_mul_I r

private lemma scalar_op_isPositive {ι : Type*} {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : HOp ι)).IsPositive := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · change inner ℂ (((c : ℂ) • (1 : HOp ι)) u) v = inner ℂ u (((c : ℂ) • (1 : HOp ι)) v)
    rw [smul_apply, smul_apply, one_apply_eq_self, one_apply_eq_self, inner_smul_left,
      inner_smul_right, conj_ofReal]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply, one_apply_eq_self,
      inner_smul_left, conj_ofReal, RCLike.re_to_complex, re_ofReal_mul]
    exact mul_nonneg hc
      (by simpa [RCLike.re_to_complex] using inner_self_nonneg (𝕜 := ℂ) (x := u))

private lemma norm_five_add_ge (x : ℝ) : 4 ≤ ‖(5 : ℂ) + cexp (-I * x)‖ := by
  have h1 : ‖cexp (-I * x)‖ = 1 := by
    simpa [neg_mul] using norm_cexp_I_mul_real (-x)
  have hrev := norm_sub_norm_le (5 : ℂ) (-cexp (-I * x))
  rw [sub_neg_eq_add, norm_neg, h1, show ‖(5 : ℂ)‖ = 5 by norm_num] at hrev
  linarith

/-- `cexF x` is a positive-semidefinite operator at every frequency `x : ℝ`. -/
theorem cex_f_pos (x : ℝ) : (cexF x).IsPositive := by
  rw [cexF_def]
  split_ifs with h1
  · exact scalar_op_isPositive (by norm_num)
  · refine scalar_op_isPositive ?_
    have hpos_d : 0 < ‖(1 : ℂ) - cexp (I * x)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h1)))
    have hle2 : ‖(1 : ℂ) - cexp (I * x)‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq (by rw [norm_one, norm_cexp_I_mul_real]; norm_num)
    have hle4 : ‖(1 : ℂ) - cexp (I * x)‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg ((1 : ℂ) - cexp (I * x))]
    have hge16 : 16 ≤ ‖(5 : ℂ) + cexp (-I * x)‖ ^ 2 := by
      nlinarith [norm_five_add_ge x]
    have hdiv : 1 ≤ ‖(5 : ℂ) + cexp (-I * x)‖ ^ 2 / ‖(1 : ℂ) - cexp (I * x)‖ ^ 2 :=
      (one_le_div hpos_d).mpr (by linarith)
    exact mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hdiv)

/-- Removable singularity limit `cexF x → 36 • 1` as `x → 0` (`x ≠ 0`). -/
theorem cex_f_tendsto : Tendsto cexF (𝓝[≠] 0) (𝓝 ((36 : ℂ) • 1)) := by
  have hev_ne : ∀ᶠ x : ℝ in 𝓝[≠] 0, cexp (I * x) ≠ 1 := by
    have hball : Metric.ball (0 : ℝ) (2 * Real.pi) ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (by positivity))
    filter_upwards [hball, self_mem_nhdsWithin] with x hx hne
    intro hexp
    rw [exp_eq_one_iff] at hexp
    rcases hexp with ⟨k, hk⟩
    have h1 : (x : ℂ) = (k : ℂ) * (2 * Real.pi) :=
      mul_left_cancel₀ I_ne_zero (by linear_combination hk)
    have hx_eq : x = (k : ℝ) * (2 * Real.pi) := ofReal_injective (by simpa using h1)
    have hk0 : k ≠ 0 := fun hk0 ↦ hne (by simp [hx_eq, hk0])
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have hbd : |x| < 2 * Real.pi := by simpa [Real.dist_eq] using hx
    have hge : 2 * Real.pi ≤ |x| := by
      rw [hx_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    linarith
  have hden_eq : ∀ x : ℝ, ‖(1 : ℂ) - cexp (I * x)‖ ^ 2 = 4 * Real.sin (x / 2) ^ 2 := fun x ↦ by
    rw [norm_one_sub_cexp_sq]
    have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have h := Real.cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring, Real.cos_sq'] at h
      linarith
    linarith
  have hsin : Tendsto (fun y : ℝ ↦ Real.sin y / y) (𝓝[≠] 0) (𝓝 1) := by
    have h0 := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simp only [Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul] at h0
    exact h0.congr fun t ↦ by ring
  have hhalf0 : Tendsto (fun x : ℝ ↦ x / 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using ((continuous_id : Continuous fun x : ℝ ↦ x).div_const 2).continuousAt
      (x := (0 : ℝ)).tendsto
  have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hhalf0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun x (hx : x ≠ 0) ↦ div_ne_zero hx two_ne_zero⟩
  have hsin_sq : Tendsto (fun x : ℝ ↦ (Real.sin (x / 2) / (x / 2))⁻¹ ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    simpa using ((hsin.comp hhalf).inv₀ one_ne_zero).pow 2
  have hratio : Tendsto (fun x : ℝ ↦ x ^ 2 / ‖(1 : ℂ) - cexp (I * x)‖ ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    refine hsin_sq.congr fun x ↦ ?_
    rw [hden_eq, inv_div, div_pow, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, div_div,
      mul_comm (4 : ℝ)]
  have hnum0 : Tendsto (fun x : ℝ ↦ ‖(5 : ℂ) + cexp (-I * x)‖ ^ 2) (𝓝 (0 : ℝ)) (𝓝 36) := by
    have hc : Continuous fun x : ℝ ↦ ‖(5 : ℂ) + cexp (-I * x)‖ ^ 2 := by fun_prop
    convert (hc.continuousAt (x := (0 : ℝ))).tendsto
    simp only [ofReal_zero, mul_zero, exp_zero]; norm_num
  have hnum : Tendsto (fun x : ℝ ↦ ‖(5 : ℂ) + cexp (-I * x)‖ ^ 2) (𝓝[≠] 0) (𝓝 36) :=
    hnum0.mono_left nhdsWithin_le_nhds
  have hx20 : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
    convert ((continuous_pow 2 : Continuous fun x : ℝ ↦ x ^ 2).continuousAt
      (x := (0 : ℝ))).tendsto
    norm_num
  have hx2 : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[≠] 0) (𝓝 0) :=
    hx20.mono_left nhdsWithin_le_nhds
  have hreal : Tendsto (fun x : ℝ ↦
      x ^ 2 * (‖(5 : ℂ) + cexp (-I * x)‖ ^ 2 / ‖(1 : ℂ) - cexp (I * x)‖ ^ 2 - 1))
      (𝓝[≠] 0) (𝓝 36) := by
    have hsub : Tendsto (fun x : ℝ ↦
        x ^ 2 * (‖(5 : ℂ) + cexp (-I * x)‖ ^ 2 / ‖(1 : ℂ) - cexp (I * x)‖ ^ 2 - 1))
        (𝓝[≠] 0) (𝓝 (36 * 1 - 0)) :=
      ((hnum.mul hratio).sub hx2).congr fun x ↦ by ring
    simpa using hsub
  have hsc : Tendsto (fun x : ℝ ↦
      ((x ^ 2 * (‖(5 : ℂ) + cexp (-I * x)‖ ^ 2 / ‖(1 : ℂ) - cexp (I * x)‖ ^ 2 - 1) : ℝ) : ℂ) •
        (1 : HOp (Fin 2))) (𝓝[≠] 0) (𝓝 ((36 : ℂ) • 1)) := by
    simpa using (continuous_ofReal.continuousAt.tendsto.comp hreal).smul_const (1 : HOp (Fin 2))
  refine hsc.congr' ?_
  filter_upwards [hev_ne] with x hx
  rw [cexF_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)]

/-- `cexG x = 1` is positive-semidefinite at every frequency `x : ℝ`. -/
theorem cex_g_pos (x : ℝ) : (cexG x).IsPositive := by
  rw [cexG_def]; exact ContinuousLinearMap.isPositive_one

private lemma norm_one_fin2 : ‖(1 : HOp (Fin 2))‖ = 1 :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp)
    (by simpa [norm_stdBasis] using (1 : HOp (Fin 2)).le_opNorm (stdBasis 0))

private lemma cexTheta_sum : Summable fun k ↦ ‖cexTheta k‖ :=
  summable_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [cexTheta_def]; simp

private lemma cexPsi_sum : Summable fun k ↦ ‖cexPsi k‖ := by
  have heq : (fun k : ℕ ↦ ‖cexPsi k‖) = fun k ↦ ((1 / 5 : ℝ) ^ k) * (1 / 5 : ℝ) :=
    funext fun k ↦ by
      rw [cexPsi_def, norm_smul, norm_one_fin2, mul_one, norm_mul, norm_pow,
        show ‖(-1 / 5 : ℂ)‖ = 1 / 5 by norm_num, show ‖(1 / 5 : ℂ)‖ = 1 / 5 by norm_num]
  rw [heq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 5 : ℝ) < 1)).mul_right _

private lemma cexPhi_sum : Summable fun k ↦ ‖cexPhi k‖ :=
  summable_of_ne_finset_zero (s := Finset.range 1) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [cexPhi_def]; simp

private lemma cexA_sum : Summable fun k ↦ ‖cexA k‖ :=
  summable_of_ne_finset_zero (s := Finset.range 1) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [cexA_def]; simp

private lemma cexB_sum : Summable fun k ↦ ‖cexB k‖ :=
  summable_of_ne_finset_zero (s := Finset.range 1) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [cexB_def]; simp

private lemma cexATau_sum : Summable fun k ↦ ‖cexATau k‖ :=
  summable_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [cexATau_def]; simp

private lemma cex_psi_theta_conv (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), cexPsi r ∘L cexTheta (n - r) = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    simp [cexPsi_def, cexTheta_def, ContinuousLinearMap.smul_comp, clm_comp_one, smul_smul]
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero (fun r hr ↦ by
      rw [Finset.mem_range] at hr
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ m + 1 - r)
      rw [ht, cexTheta_def]; simp), zero_add]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_self, show m + 1 - m = 1 by omega,
      cexPsi_def, cexTheta_def, clm_comp_one, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp, smul_smul, ← add_smul]
    rw [show ((-1 / 5 : ℂ) ^ m * (1 / 5) + 5 * ((-1 / 5 : ℂ) ^ (m + 1) * (1 / 5))) = 0 by
      rw [pow_succ]; ring, zero_smul, ite_eq_right_iff.mpr (by omega)]

private lemma cex_theta_psi_conv (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), cexTheta r ∘L cexPsi (n - r) = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    simp [cexPsi_def, cexTheta_def, clm_comp_one, smul_smul]
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero (fun r _ ↦ by
      rw [cexTheta_def]; simp), zero_add]
    simp only [Nat.sub_zero, show m + 1 - (0 + 1) = m by omega, cexPsi_def, cexTheta_def,
      clm_one_comp, ContinuousLinearMap.smul_comp, smul_smul, ← add_smul]
    rw [show ((-1 / 5 : ℂ) ^ m * (1 / 5) + (5 : ℂ) * ((-1 / 5 : ℂ) ^ (m + 1) * (1 / 5))) = 0 by
      rw [pow_succ]; ring, zero_smul, ite_eq_right_iff.mpr (by omega)]

private lemma cex_hg :
    ∀ᵐ x ∂Iocπ, cexG x = causalSeries cexPhi x ∘L (causalSeries cexPhi x).adjoint :=
  Eventually.of_forall fun x ↦ by
    have hphi : causalSeries cexPhi x = 1 := by
      rw [causalSeries_def, tsum_eq_sum (s := Finset.range 1) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [cexPhi_def]; simp]
      simp [cexPhi_def]
    rw [cexG_def, hphi, ContinuousLinearMap.adjoint_one, clm_comp_one]

private lemma cex_hfact :
    ∀ᵐ x ∂Iocπ, (incWeight 1 1 x : ℂ) • combinedDensity 1 cexF cexG x =
      causalSeries cexTheta x ∘L (causalSeries cexTheta x).adjoint := by
  filter_upwards [ae_ne_zero_and_cexp_ne_one Nat.one_pos] with x ⟨hx, hexp⟩
  have hexp1 : cexp (I * x) ≠ 1 := by simpa using hexp
  have hnorm_sub : ‖(1 : ℂ) - cexp (I * x)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr hexp1.symm)
  have hth : causalSeries cexTheta x = ((5 : ℂ) + cexp (-I * x)) • (1 : HOp (Fin 2)) := by
    rw [causalSeries_def, tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [cexTheta_def]; simp]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [cexTheta_def, add_smul]
  have hrhs : causalSeries cexTheta x ∘L (causalSeries cexTheta x).adjoint =
      ((‖(5 : ℂ) + cexp (-I * x)‖ ^ 2 : ℝ) : ℂ) • (1 : HOp (Fin 2)) := by
    rw [hth, ContinuousLinearMap.adjoint.map_smulₛₗ, ContinuousLinearMap.adjoint_one,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, clm_comp_one, smul_smul,
      mul_comm ((starRingEnd ℂ) _), mul_conj, normSq_eq_norm_sq, ofReal_pow]
  have hlhs : (incWeight 1 1 x : ℂ) • combinedDensity 1 cexF cexG x =
      ((‖(5 : ℂ) + cexp (-I * x)‖ ^ 2 : ℝ) : ℂ) • (1 : HOp (Fin 2)) := by
    rw [combinedDensity_def, cexF_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hexp1 h)),
      cexG_def, show (x : ℂ) ^ (2 * 1) = ((x ^ 2 : ℝ) : ℂ) by rw [mul_one]; push_cast; rfl,
      ← add_smul, smul_smul, ← ofReal_add, ← ofReal_mul, incWeight_def]
    congr 2; simp only [Nat.cast_one, mul_one]; field_simp [hx, hnorm_sub]; ring
  rw [hlhs, hrhs]

private lemma cex_hspec : ∀ᵐ x ∂Iocπ, (cexF x).IsPositive ∧ (cexG x).IsPositive ∧
    cexPInv x ∘L combinedDensity 1 cexF cexG x = 1 ∧
    combinedDensity 1 cexF cexG x ∘L cexPInv x = 1 := by
  filter_upwards [ae_ne_zero_and_cexp_ne_one Nat.one_pos] with x ⟨hx, hexp⟩
  have hexp1 : cexp (I * x) ≠ 1 := by simpa using hexp
  have hnorm_sub : ‖(1 : ℂ) - cexp (I * x)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr hexp1.symm)
  have hnorm5 : ‖(5 : ℂ) + cexp (-I * x)‖ ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (norm_five_add_ge x))
  have hnorm5' : ‖(5 : ℂ) + cexp (-(I * x))‖ ≠ 0 := by simpa [neg_mul] using hnorm5
  have hw0 : incWeight 1 1 x ≠ 0 := incWeight_ne_zero (d := 1) hx hexp
  have hcomb : combinedDensity 1 cexF cexG x =
      ((‖(5 : ℂ) + cexp (-I * x)‖ ^ 2 * (incWeight 1 1 x)⁻¹ : ℝ) : ℂ) • (1 : HOp (Fin 2)) := by
    rw [combinedDensity_def, cexF_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hexp1 h)),
      cexG_def, show (x : ℂ) ^ (2 * 1) = ((x ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      ← add_smul, ← ofReal_add, incWeight_def]
    congr 2; simp only [Nat.cast_one, mul_one]; field_simp [hx, hnorm_sub]; ring
  have hprod : ((incWeight 1 1 x * (‖(5 : ℂ) + cexp (-I * x)‖ ^ 2)⁻¹ : ℝ) : ℂ) *
      ((‖(5 : ℂ) + cexp (-I * x)‖ ^ 2 * (incWeight 1 1 x)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, show incWeight 1 1 x * (‖(5 : ℂ) + cexp (-I * x)‖ ^ 2)⁻¹ *
        (‖(5 : ℂ) + cexp (-I * x)‖ ^ 2 * (incWeight 1 1 x)⁻¹) = 1 by
          field_simp [hw0, hnorm5, hnorm5'],
      ofReal_one]
  refine ⟨cex_f_pos x, cex_g_pos x, ?_, ?_⟩
  · rw [cexPInv_def, hcomb, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      clm_comp_one, smul_smul, mul_comm, hprod, one_smul]
  · rw [cexPInv_def, hcomb, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      clm_comp_one, smul_smul, hprod, one_smul]

private lemma cex_hA : ∀ᵐ x ∂Iocπ,
    trigSeries cexATau x = (1 - cexp (I * x * (1 : ℕ))) ^ 1 • trigSeries cexA x :=
  Eventually.of_forall fun x ↦ by
    have hA0 : trigSeries cexA x = stdBasis 0 := by
      rw [trigSeries_def, tsum_eq_sum (s := Finset.range 1) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [cexA_def]; simp]
      simp [cexA_def]
    have hAt0 : trigSeries cexATau x = (1 - cexp (I * x)) • stdBasis 0 := by
      rw [trigSeries_def, tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [cexATau_def]; simp]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [cexATau_def, sub_eq_add_neg, add_smul, neg_smul]
    rw [hA0, hAt0]; simp

private lemma cex_phiTransposeAction_a (n : ℕ) :
    phiTransposeAction cexPhi cexA n = if n = 0 then stdBasis 0 else 0 := by
  rw [phiTransposeAction_def, tsum_eq_sum (s := Finset.range 1) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [cexPhi_def]; simp]
  rw [Finset.sum_range_one, cexPhi_def, zero_add]
  cases n with
  | zero => simp [cexA_def]
  | succ m => simp [cexA_def]

private lemma cex_phiTildeAction_a (m : ℕ) : phiTildeAction cexPhi cexA (m + 1) = 0 := by
  rw [phiTildeAction_def, tsum_eq_sum (s := Finset.range 1) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [cexA_def]; simp]
  rw [Finset.sum_range_one, add_zero, cexPhi_def]; simp

private lemma cex_phiTransposeAction_aTau (n : ℕ) :
    phiTransposeAction cexPhi cexATau n =
      if n = 0 then stdBasis 0 else if n = 1 then -stdBasis 0 else 0 := by
  rw [phiTransposeAction_def, tsum_eq_sum (s := Finset.range 1) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [cexPhi_def]; simp]
  rw [Finset.sum_range_one, cexPhi_def, zero_add, transposeOp_one, one_apply_eq_self]
  rcases n with _ | _ | n <;> simp [cexATau_def]

private lemma cex_phiTildeAction_aTau (m : ℕ) : phiTildeAction cexPhi cexATau (m + 1) = 0 := by
  rw [phiTildeAction_def, tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [cexATau_def]; simp]
  rw [Finset.sum_range_succ, Finset.sum_range_one, add_zero]
  simp [cexPhi_def]

private lemma cex_rTauCoeff (m : ℕ) :
    rTauCoeff cexTheta cexB m = if m = 0 then (5 : ℂ) • stdBasis 0 else 0 := by
  rw [rTauCoeff_def, tsum_eq_sum (s := Finset.range 1) fun p hp ↦ by
    rw [Finset.mem_range, not_lt] at hp
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hp
    cases m with
    | zero => simp [cexB_def]
    | succ q => simp [cexB_def]]
  rw [Finset.sum_range_one, zero_add]
  cases m with
  | zero => simp [cexTheta_def, cexB_def, transposeOp_smul]
  | succ q => simp [cexB_def]

private lemma cex_gFourierCoeff (k : ℤ) :
    gFourierCoeff cexPhi k = if k = 0 then 1 else 0 := by
  rw [gFourierCoeff_def, tsum_eq_sum (s := Finset.range 1) fun m hm ↦ by
    rw [Finset.mem_range, not_lt] at hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp [cexPhi_def]]
  rw [Finset.sum_range_one, Int.ofNat_zero, add_zero, cexPhi_def]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr hk) h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hk.ne h))]
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)), Int.toNat_zero, cexPhi_def]
    simp [ContinuousLinearMap.adjoint_one, clm_comp_one]
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, Int.toNat k = r + 1 := ⟨Int.toNat k - 1, by omega⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk.le)), hr, cexPhi_def]
    simp [hk.ne']

private lemma cex_cTauGCoeff_succ (m : ℕ) :
    cTauGCoeff cexPsi cexPhi cexATau (m + 1) = 0 := by
  have hgv : ∀ r : ℕ, cTauGVec cexPhi cexATau (r + (m + 1)) = 0 := fun r ↦ by
    have hz : ∀ k : ℕ,
        (conjOp (gFourierCoeff cexPhi (↑(r + (m + 1)) + ↑k))) (cexATau k) = 0 := fun k ↦ by
      rw [cex_gFourierCoeff, ite_eq_right_iff.mpr (by omega), conjOp_zero]; rfl
    rw [cTauGVec_def, tsum_congr hz, tsum_zero]
  have hzc : ∀ k : ℕ, conjOp (cexPsi k) (cTauGVec cexPhi cexATau (k + (m + 1))) = 0 := fun k ↦ by
    rw [hgv k, map_zero]
  rw [cTauGCoeff_def, tsum_congr hzc, tsum_zero]

private lemma cex_zAction_zero :
    zAction cexPsi cexPhi cexATau 0 = (1 / 5 : ℂ) • stdBasis 0 := by
  have hz0 : zBlock cexPsi cexPhi 0 0 = (1 / 5 : ℂ) • 1 := by
    rw [zBlock_def, tsum_eq_sum (s := Finset.range 1) fun l hl ↦ by
      rw [Finset.mem_range, not_lt] at hl
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hl
      rw [cex_gFourierCoeff, ite_eq_right_iff.mpr (by omega), conjOp_zero,
        ContinuousLinearMap.comp_zero]]
    rw [Finset.sum_range_one, Int.ofNat_zero, add_zero, sub_zero, cex_gFourierCoeff,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), conjOp_one, clm_comp_one, cexPsi_def,
      pow_zero, one_mul, conjOp_smul, conjOp_one]
    congr 1; norm_num
  have hzj : ∀ j : ℕ, j ≠ 0 → zBlock cexPsi cexPhi 0 j = 0 := fun j hj ↦ by
    have hz : ∀ l : ℕ,
        conjOp (cexPsi l) ∘L conjOp (gFourierCoeff cexPhi (↑l + ↑j - ↑(0 : ℕ))) = 0 :=
      fun l ↦ by
        rw [cex_gFourierCoeff, ite_eq_right_iff.mpr (by omega), conjOp_zero,
          ContinuousLinearMap.comp_zero]
    rw [zBlock_def, tsum_congr hz, tsum_zero]
  rw [zAction_def, tsum_eq_sum (s := Finset.range 1) fun j hj ↦ by
    rw [Finset.mem_range, not_lt] at hj
    rw [hzj j (by omega), zero_apply]]
  rw [Finset.sum_range_one, hz0, smul_apply, one_apply_eq_self, cexATau_def]

/-- Exact true algebraic MSE evaluation `repairedAlgebraicMse = 24` on the `HVec (Fin 2)`
counterexample. -/
theorem cex_repairedAlgebraicMse_eq :
    repairedAlgebraicMse cexPsi cexPhi cexTheta cexA cexB cexATau = 24 := by
  have h1 : (∑' n : ℕ, ‖phiTransposeAction cexPhi cexA n‖ ^ 2) = 1 := by
    simp_rw [cex_phiTransposeAction_a]
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn]),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), norm_stdBasis, one_pow]
  have h2 : (∑' m : ℕ, ‖phiTildeAction cexPhi cexA (m + 1)‖ ^ 2) = 0 := by
    simp_rw [cex_phiTildeAction_a, norm_zero]; simp
  have h3 : (∑' m : ℕ, ‖rTauCoeff cexTheta cexB m‖ ^ 2) = 25 := by
    simp_rw [cex_rTauCoeff]
    rw [tsum_eq_single 0 (fun m hm ↦ by simp [hm]),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), norm_smul, norm_stdBasis, mul_one,
      show ‖(5 : ℂ)‖ = 5 by norm_num]; norm_num
  have h4 : (∑' m : ℕ, ‖cTauGCoeff cexPsi cexPhi cexATau (m + 1)‖ ^ 2) = 0 := by
    simp_rw [cex_cTauGCoeff_succ, norm_zero]; simp
  have h5 : (∑' m : ℕ, inner ℂ (zAction cexPsi cexPhi cexATau m)
      (rTauCoeff cexTheta cexB m)).re = 1 := by
    rw [tsum_eq_single 0 (fun m hm ↦ by
        rw [cex_rTauCoeff, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h)), inner_zero_right]),
      cex_zAction_zero, cex_rTauCoeff, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      inner_smul_left, inner_smul_right, inner_stdBasis_left, stdBasis_self]
    norm_num
  rw [repairedAlgebraicMse_def, h1, h2, h3, h4, h5]; norm_num

private lemma cex_theorem_4_1 :
    let hStar := optimalSpectralChar 1 1 cexG cexPInv (trigSeries cexB) (trigSeries cexATau)
      (trigSeries (pInvAction cexTheta (fun j ↦ cexB j - tAction cexPsi cexPhi cexATau j)))
    (∀ᵐ x ∂Iocπ,
      hStar x = incFactor 1 1 x • transposeOp (causalSeries cexPsi x)
        (vecSeriesMinusOne (cTauOneCoeff cexTheta cexB) x -
          vecSeriesMinusOne (cTauGCoeff cexPsi cexPhi cexATau) x) ∧
      hStar x = incFactor 1 1 x • trigSeries cexB x -
        hTildeTau 1 1 cexPsi cexTheta cexPhi cexB cexATau x) ∧
    IsOrthogonalToPast 1 1 cexF cexG (trigSeries cexB) (trigSeries cexA) hStar ∧
    IsPastAdmissible 1 1 hStar ∧
    (∀ h : ℝ → HVec (Fin 2), IsPastAdmissible 1 1 h →
      IntervalIntegrable (mseIntegrand 1 1 cexF cexG (trigSeries cexB) (trigSeries cexA) h)
        volume (-Real.pi) Real.pi →
      predictionMSE 1 1 cexF cexG (trigSeries cexB) (trigSeries cexA) hStar ≤
        predictionMSE 1 1 cexF cexG (trigSeries cexB) (trigSeries cexA) h) ∧
    predictionMSE 1 1 cexF cexG (trigSeries cexB) (trigSeries cexA) hStar =
      repairedAlgebraicMse cexPsi cexPhi cexTheta cexA cexB cexATau :=
  theorem_4_1_factored_prediction Nat.one_pos cexPsi_sum cexTheta_sum cexPhi_sum
    cexA_sum cexB_sum cexATau_sum cex_psi_theta_conv cex_theta_psi_conv
    cex_hspec cex_hg cex_hfact cex_hA

/-- True optimal `predictionMSE` on the `HVec (Fin 2)` counterexample equals `24`. -/
theorem cex_predictionMSE_eq :
    predictionMSE 1 1 cexF cexG (trigSeries cexB) (trigSeries cexA)
        (optimalSpectralChar 1 1 cexG cexPInv (trigSeries cexB) (trigSeries cexATau)
          (trigSeries (pInvAction cexTheta
            (fun j ↦ cexB j - tAction cexPsi cexPhi cexATau j)))) = 24 :=
  cex_theorem_4_1.2.2.2.2.trans cex_repairedAlgebraicMse_eq

/-- All factorization, admissibility, orthogonality, and Pythagorean optimality hypotheses of
Theorem 4.1 hold on the `HVec (Fin 2)` counterexample. -/
theorem cex_admissible_and_optimal :
    let hStar := optimalSpectralChar 1 1 cexG cexPInv (trigSeries cexB) (trigSeries cexATau)
      (trigSeries (pInvAction cexTheta (fun j ↦ cexB j - tAction cexPsi cexPhi cexATau j)))
    (∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (cexF x).IsPositive ∧ (cexG x).IsPositive ∧
      cexPInv x ∘L combinedDensity 1 cexF cexG x = 1 ∧
      combinedDensity 1 cexF cexG x ∘L cexPInv x = 1) ∧
    IsOrthogonalToPast 1 1 cexF cexG (trigSeries cexB) (trigSeries cexA) hStar ∧
    IsPastAdmissible 1 1 hStar ∧
    (∀ h : ℝ → HVec (Fin 2), IsPastAdmissible 1 1 h →
      IntervalIntegrable (mseIntegrand 1 1 cexF cexG (trigSeries cexB) (trigSeries cexA) h)
        volume (-Real.pi) Real.pi →
      predictionMSE 1 1 cexF cexG (trigSeries cexB) (trigSeries cexA) hStar ≤
        predictionMSE 1 1 cexF cexG (trigSeries cexB) (trigSeries cexA) h) :=
  ⟨cex_hspec, cex_theorem_4_1.2.1, cex_theorem_4_1.2.2.1, cex_theorem_4_1.2.2.2.1⟩

/-- Printed Eq. (25) algebraic MSE expression evaluates to `26` on the `HVec (Fin 2)`
counterexample. -/
theorem cex_printedEq25Mse_eq :
    printedEq25Mse cexPsi cexPhi cexTheta cexB cexATau = 26 := by
  have h1 : (∑' n : ℕ, ‖phiTransposeAction cexPhi cexATau n‖ ^ 2) = 2 := by
    simp_rw [cex_phiTransposeAction_aTau]
    rw [tsum_eq_sum (s := Finset.range 2) fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      simp [show n ≠ 0 by omega, show n ≠ 1 by omega],
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [norm_stdBasis]; norm_num
  have h2 : (∑' m : ℕ, ‖phiTildeAction cexPhi cexATau (m + 1)‖ ^ 2) = 0 := by
    simp_rw [cex_phiTildeAction_aTau, norm_zero]; simp
  have h3 : (∑' m : ℕ, inner ℂ (rTauCoeff cexTheta cexB m)
      (rTauCoeff cexTheta cexB m -
        if m = 0 then 0 else cTauGCoeff cexPsi cexPhi cexATau m)).re = 25 := by
    rw [tsum_eq_single 0 (fun m hm ↦ by
        rw [cex_rTauCoeff, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h)), inner_zero_left]),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), sub_zero, cex_rTauCoeff,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), inner_smul_left, inner_smul_right,
      inner_stdBasis_left, stdBasis_self]
    norm_num
  have h4 : (∑' m : ℕ, inner ℂ (zAction cexPsi cexPhi cexATau m)
      (rTauCoeff cexTheta cexB m)).re = 1 := by
    rw [tsum_eq_single 0 (fun m hm ↦ by
        rw [cex_rTauCoeff, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h)), inner_zero_right]),
      cex_zAction_zero, cex_rTauCoeff, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      inner_smul_left, inner_smul_right, inner_stdBasis_left, stdBasis_self]
    norm_num
  have h5 : (∑' m : ℕ, inner ℂ (cTauGCoeff cexPsi cexPhi cexATau (m + 1))
      (zAction cexPsi cexPhi cexATau (m + 1))).re = 0 := by
    simp_rw [cex_cTauGCoeff_succ, inner_zero_left]; rw [tsum_zero, zero_re]
  rw [printedEq25Mse_def, h1, h2, h3, h4, h5]; norm_num

/-- Discrepancy theorem: printed Eq. (25) (`26`) strictly disagrees with the true optimal
`predictionMSE` (`24`) on `HVec (Fin 2)` under all Theorem 4.1 hypotheses. -/
theorem cex_printedEq25Mse_ne_true_mse :
    printedEq25Mse cexPsi cexPhi cexTheta cexB cexATau ≠
      predictionMSE 1 1 cexF cexG (trigSeries cexB) (trigSeries cexA)
        (optimalSpectralChar 1 1 cexG cexPInv (trigSeries cexB) (trigSeries cexATau)
          (trigSeries (pInvAction cexTheta
            (fun j ↦ cexB j - tAction cexPsi cexPhi cexATau j)))) := by
  rw [cex_printedEq25Mse_eq, cex_predictionMSE_eq]
  norm_num

end Eq25Counterexample

end Papers.arxiv_2401_08642

