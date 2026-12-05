module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "On the role of
   parametrization in models with a misspecified nuisance component", arXiv:2402.05708,
   https://arxiv.org/abs/2402.05708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2402_05708.Defs
public import Papers.arxiv_2402_05708.FisherInfo
public import Papers.arxiv_2402_05708.GLMsAndOverstratification
public import Papers.arxiv_2402_05708.GeneralConsistency
public import Papers.arxiv_2402_05708.InformationOrthog
public import Papers.arxiv_2402_05708.SandwichAndBartlett
public import Papers.arxiv_2402_05708.TwoGroupPoisson

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Concrete Non-Degenerate Witnesses for Battey–Reid (`arXiv:2402.05708`)

This module constructs concrete, non-degenerate, standard-Lean-axiom witnesses verifying the
joint satisfiability of the hypotheses across theorems of `Papers.arxiv_2402_05708` and
exhibiting the misspecified Bartlett second-identity failure (`main.tex:597`).

## Main declarations

- `misspecified_bartlett_second_identity_fails`: misspecified 1D Gaussian `Y ~ N(ψ*, 2)` under
  assumed `N(ψ, 1)` where `expectedScorePsi = 0` at `ψ = ψ*` while `-i + q ≠ 0`.
- `assumedModel_bartlett_identities_witness`: 1D Gaussian `N(θ, 1)` witness for
  `assumedModel_bartlett_identities`.
- `hasFDerivAt_expectedScoreVec_and_sandwich_witness`: joint `Fin 2 × Fin 2` witness for
  `hasFDerivAt_expectedScoreVec`, `sandwich_asymptotic_normality_of_orthogonal`, and
  `sandwich_asymptotic_normality_of_orthogonal_recovery` with `q ≠ i` and `q_{ψψ} i^{ψψ} = 1`.
- `propCoxWong_univ_witness`: `Fin 2 × Fin 2` quadratic witness with `i_pl ≠ 0`, `g_ψ ≠ 0`,
  `g_λ ≠ 0`, and `i^{ψψ} g_ψ + i^{ψλ} g_λ = 0` for `propCoxWong_univ`.
- `propConsistency_second_nuisance_witness`: `Fin 2 × Fin 2 × Fin 2` witness for
  `propConsistency_second_nuisance` without a parameter cut.
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Matrix ENNReal NNReal RealInnerProductSpace InnerProductSpace

public section

section GaussianHelpers

private noncomputable def coordCLM {ι : Type*} (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ where
  toFun v := v i; map_add' _ _ := rfl; map_smul' _ _ := rfl; cont := PiLp.continuous_apply 2 _ i

private lemma coordCLM_apply {ι : Type*} (i : ι) (v : EuclideanSpace ℝ ι) : coordCLM i v = v i :=
  rfl

private lemma integral_sq_sub_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ y, (y - m) ^ 2 ∂gaussianReal m v = v := by
  have hvar := variance_fun_id_gaussianReal (μ := m) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simpa [integral_id_gaussianReal] using hvar

private lemma hasDerivAt_gaussian1DLogLik (y θ : ℝ) :
    HasDerivAt (fun θ' : ℝ ↦ -Real.log (Real.sqrt (2 * Real.pi)) - (y - θ') ^ 2 / 2)
      (y - θ) θ :=
  ((hasDerivAt_const θ _).fun_sub
    ((((hasDerivAt_const θ y).fun_sub (hasDerivAt_id' θ)).fun_pow 2).div_const 2)).congr_deriv
    (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)

private lemma integrable_mul_gaussianPDFReal02 {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 2)) :
    Integrable (fun y : ℝ ↦ gaussianPDFReal 0 2 y * f y) volume := by
  rw [gaussianReal_of_var_ne_zero 0 two_ne_zero, integrable_withDensity_iff_integrable_smul₀'
    (measurable_gaussianPDF 0 2).aemeasurable (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
    at hf
  simpa [toReal_gaussianPDF, smul_eq_mul] using hf

end GaussianHelpers

/-! ### 1. Misspecified Bartlett second-identity failure (`main.tex:597`) -/

/-- Concrete misspecified 1D Gaussian example (`Y ~ N(ψ*, 2)` under assumed `N(ψ, 1)`):
`expectedScorePsi = 0`, `expectedScoreLambda = 0`, and `expectedScoreVec = 0` at
`(ψStar, lam₀) = (1, 1)`, yet Bartlett's second identity fails with
`-i_{ψψ} + q_{ψψ} = -1 + 2 = 1 ≠ 0` and `-i + q ≠ 0`. -/
theorem misspecified_bartlett_second_identity_fails :
    let ψStar : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let lam₀ : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let μ : Measure ℝ := gaussianReal (ψStar ()) 2
    let ℓ : EuclideanSpace ℝ Unit → EuclideanSpace ℝ Unit → ℝ → ℝ := fun ψ lam y ↦
      -Real.log (Real.sqrt (2 * Real.pi)) - (y - (ψ () + 2 * (lam () - 1))) ^ 2 / 2
    expectedScorePsi μ ℓ ψStar lam₀ = 0 ∧ expectedScoreLambda μ ℓ ψStar lam₀ = 0 ∧
      expectedScoreVec μ ℓ (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)) = 0 ∧
      fisherInfoPsiPsi μ ℓ ψStar lam₀ () () = 1 ∧
      (trueOuterScoreMatrix μ ℓ ψStar lam₀).toBlocks₁₁ () () = 2 ∧
      -(fisherInfoPsiPsi μ ℓ ψStar lam₀) +
        (trueOuterScoreMatrix μ ℓ ψStar lam₀).toBlocks₁₁ = Matrix.of (fun _ _ ↦ 1) ∧
      -(fisherInfoPsiPsi μ ℓ ψStar lam₀) +
        (trueOuterScoreMatrix μ ℓ ψStar lam₀).toBlocks₁₁ ≠ 0 ∧
      -(fisherInfoMatrix μ ℓ ψStar lam₀) + trueOuterScoreMatrix μ ℓ ψStar lam₀ ≠ 0 := by
  intro ψStar lam₀ μ ℓ
  let α_psi := coordCLM (); let α_lam := (2 : ℝ) • coordCLM ()
  have hy_sub_zero : ∫ y, (y - 1) ∂μ = 0 := by
    have hid : Integrable (fun y : ℝ ↦ y) μ := (memLp_id_gaussianReal 1).integrable le_rfl
    have hmean : ∫ y, y ∂μ = 1 := by
      change ∫ y, id y ∂gaussianReal (ψStar ()) 2 = 1; simp [ψStar, integral_id_gaussianReal]
    rw [integral_sub hid (integrable_const 1), integral_const, hmean]; simp
  have hfd_psi (ψ' lam' : EuclideanSpace ℝ Unit) (y : ℝ) :
      HasFDerivAt (fun ψ'' ↦ ℓ ψ'' lam' y) ((y - (ψ' () + 2 * (lam' () - 1))) • α_psi) ψ' :=
    ((hasDerivAt_gaussian1DLogLik y _).comp_hasFDerivAt ψ'
      ((coordCLM ()).hasFDerivAt.add_const _)).congr_fderiv
      (by ext v; simp [α_psi, coordCLM_apply, smul_eq_mul])
  have hfd_lam (ψ' lam' : EuclideanSpace ℝ Unit) (y : ℝ) :
      HasFDerivAt (fun lam'' ↦ ℓ ψ' lam'' y) ((y - (ψ' () + 2 * (lam' () - 1))) • α_lam) lam' :=
    ((hasDerivAt_gaussian1DLogLik y _).comp_hasFDerivAt lam'
      (((coordCLM ()).hasFDerivAt.sub_const 1 |>.const_mul 2).const_add _)).congr_fderiv
      (by ext v; simp [α_lam, coordCLM_apply, smul_eq_mul])
  have hscore_psi : expectedScorePsi μ ℓ ψStar lam₀ = 0 := by
    rw [expectedScorePsi_def]; simp_rw [fun y ↦ (hfd_psi ψStar lam₀ y).fderiv]
    rw [integral_smul_const, show ψStar () + 2 * (lam₀ () - 1) = 1 by simp [ψStar, lam₀],
      hy_sub_zero, zero_smul]
  have hscore_lam : expectedScoreLambda μ ℓ ψStar lam₀ = 0 := by
    rw [expectedScoreLambda_def]; simp_rw [fun y ↦ (hfd_lam ψStar lam₀ y).fderiv]
    rw [integral_smul_const, show ψStar () + 2 * (lam₀ () - 1) = 1 by simp [ψStar, lam₀],
      hy_sub_zero, zero_smul]
  have h2psi (y : ℝ) : fderiv ℝ (fun ψ' ↦ fderiv ℝ (fun ψ'' ↦ ℓ ψ'' lam₀ y) ψ') ψStar =
      -(α_psi.smulRight α_psi) := by
    simp_rw [fun ψ' ↦ (hfd_psi ψ' lam₀ y).fderiv]
    have hsub : HasFDerivAt (fun ψ' : EuclideanSpace ℝ Unit ↦ y - (ψ' () + 2 * (lam₀ () - 1)))
        (-α_psi) ψStar :=
      ((hasFDerivAt_const y ψStar).fun_sub ((coordCLM ()).hasFDerivAt.add_const _)).congr_fderiv
        (by ext v; simp [α_psi, coordCLM_apply])
    exact (hsub.smul_const α_psi).fderiv.trans (by ext u v; simp [α_psi, coordCLM_apply])
  have hi_pp : fisherInfoPsiPsi μ ℓ ψStar lam₀ () () = 1 := by
    rw [fisherInfoPsiPsi_apply]; simp_rw [h2psi]; rw [integral_const]; simp [α_psi, coordCLM_apply]
  have hs_psi (y : ℝ) : scorePsiVec ℓ ψStar lam₀ y () = y - 1 := by
    rw [scorePsiVec_apply, (hfd_psi ψStar lam₀ y).fderiv]; simp [α_psi, coordCLM_apply, ψStar, lam₀]
  have hq_pp : (trueOuterScoreMatrix μ ℓ ψStar lam₀).toBlocks₁₁ () () = 2 := by
    rw [trueOuterScoreMatrix_def, outerScoreMatrix_toBlocks₁₁, Matrix.of_apply]
    simp_rw [hs_psi, ← sq]; simpa [μ, ψStar] using integral_sq_sub_gaussianReal 1 2
  have hdiff_pp : -(fisherInfoPsiPsi μ ℓ ψStar lam₀) +
      (trueOuterScoreMatrix μ ℓ ψStar lam₀).toBlocks₁₁ = Matrix.of (fun _ _ ↦ 1) := by
    ext ⟨⟩ ⟨⟩; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.of_apply, hi_pp, hq_pp]
    norm_num
  have hdiff_pp_ne : -(fisherInfoPsiPsi μ ℓ ψStar lam₀) +
      (trueOuterScoreMatrix μ ℓ ψStar lam₀).toBlocks₁₁ ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun (hdiff_pp.symm.trans h0) ()) (); norm_num at h
  have hdiff_full_ne : -(fisherInfoMatrix μ ℓ ψStar lam₀) +
      trueOuterScoreMatrix μ ℓ ψStar lam₀ ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun h0 (Sum.inl ())) (Sum.inl ())
    have h1 := congrFun (congrFun hdiff_pp ()) ()
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.of_apply,
      fisherInfoMatrix_def, blockInfo_def, Matrix.fromBlocks_apply₁₁, trueOuterScoreMatrix_def,
      outerScoreMatrix_def, Matrix.toBlocks_fromBlocks₁₁] at h h1
    rw [h] at h1; norm_num at h1
  exact ⟨hscore_psi, hscore_lam, (expectedScoreVec_eq_zero_iff μ ℓ ψStar lam₀).mpr
    ⟨hscore_psi, hscore_lam⟩, hi_pp, hq_pp, hdiff_pp, hdiff_pp_ne, hdiff_full_ne⟩

/-! ### 2. Assumed-model Bartlett identities witness -/

private noncomputable def bartlett1DAlpha : EuclideanSpace ℝ (Unit ⊕ Unit) →L[ℝ] ℝ :=
  coordCLM (Sum.inl ()) + (2 : ℝ) • coordCLM (Sum.inr ())

private noncomputable def b1DL (θ : EuclideanSpace ℝ (Unit ⊕ Unit)) (y : ℝ) : ℝ :=
  -Real.log (Real.sqrt (2 * Real.pi)) - (y - bartlett1DAlpha θ) ^ 2 / 2

private lemma bartlett1DAlpha_norm (v : EuclideanSpace ℝ (Unit ⊕ Unit)) :
    |bartlett1DAlpha v| ≤ 3 * ‖v‖ := by
  have h1 : |v (Sum.inl ())| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v _
  have h2 : |v (Sum.inr ())| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v _
  calc |bartlett1DAlpha v| = |v (Sum.inl ()) + 2 * v (Sum.inr ())| := by
        simp [bartlett1DAlpha, coordCLM_apply]
    _ ≤ |v (Sum.inl ())| + 2 * |v (Sum.inr ())| := (abs_add_le _ _).trans (by rw [abs_mul, abs_two])
    _ ≤ 3 * ‖v‖ := by linarith

private lemma b1DL_ball_bound {θ₀ θ : EuclideanSpace ℝ (Unit ⊕ Unit)}
    (hθ₀ : |bartlett1DAlpha θ₀| = 3) (hθ : θ ∈ Metric.ball θ₀ 1) :
    |bartlett1DAlpha θ| ≤ 6 := by
  have hsub : |bartlett1DAlpha θ - bartlett1DAlpha θ₀| ≤ 3 * ‖θ - θ₀‖ := by
    simpa [map_sub] using bartlett1DAlpha_norm (θ - θ₀)
  linarith [mem_ball_iff_norm.mp hθ,
    (abs_add_le (bartlett1DAlpha θ₀) (bartlett1DAlpha θ -
      bartlett1DAlpha θ₀)).trans' (by ring_nf; rfl)]

private lemma b1DL_exp_bound {θ₀ θ : EuclideanSpace ℝ (Unit ⊕ Unit)}
    (hθ₀ : |bartlett1DAlpha θ₀| = 3) (hθ : θ ∈ Metric.ball θ₀ 1) (y : ℝ) :
    Real.exp (b1DL θ y) ≤ (Real.exp 18 * Real.sqrt 2) * gaussianPDFReal 0 2 y := by
  have hm := b1DL_ball_bound hθ₀ hθ
  have hsq : -(y - bartlett1DAlpha θ) ^ 2 / 2 ≤ -(y ^ 2 / (2 * 2)) + 18 := by
    have h2 : (bartlett1DAlpha θ) ^ 2 ≤ 36 := by nlinarith [abs_le.mp hm]
    nlinarith [sq_nonneg (y - 2 * bartlett1DAlpha θ)]
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≤ Real.sqrt 2 * (Real.sqrt (2 * Real.pi * 2))⁻¹ := by
    rw [Real.sqrt_mul (by positivity) 2, mul_inv, mul_left_comm,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), mul_one]
  rw [b1DL, sub_eq_add_neg, Real.exp_add, Real.exp_neg,
    Real.exp_log (Real.sqrt_pos.mpr (by positivity)), ← neg_div, gaussianPDFReal_def]
  simp only [NNReal.coe_ofNat, sub_zero]
  have hexp : Real.exp (-(y - bartlett1DAlpha θ) ^ 2 / 2) ≤
      Real.exp 18 * Real.exp (-y ^ 2 / (2 * 2)) :=
    (Real.exp_le_exp.mpr hsq).trans_eq (by rw [Real.exp_add, mul_comm, neg_div])
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y - bartlett1DAlpha θ) ^ 2 / 2)
      ≤ Real.exp 18 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / (2 * 2))) :=
        (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring)
    _ ≤ Real.exp 18 * ((Real.sqrt 2 * (Real.sqrt (2 * Real.pi * 2))⁻¹) *
          Real.exp (-y ^ 2 / (2 * 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos _).le)
          (by positivity)
    _ = Real.exp 18 * Real.sqrt 2 * ((Real.sqrt (2 * Real.pi * 2))⁻¹ *
          Real.exp (-y ^ 2 / (2 * 2))) := by ring

private lemma b1DL_fderiv (θ : EuclideanSpace ℝ (Unit ⊕ Unit)) (y : ℝ) :
    fderiv ℝ (fun θ' ↦ b1DL θ' y) θ = (y - bartlett1DAlpha θ) • bartlett1DAlpha :=
  ((hasDerivAt_gaussian1DLogLik y (bartlett1DAlpha θ)).comp_hasFDerivAt θ
    (bartlett1DAlpha.hasFDerivAt (x := θ))).fderiv

private lemma b1DL_sndFDeriv (θ : EuclideanSpace ℝ (Unit ⊕ Unit)) (y : ℝ) :
    fderiv ℝ (fderiv ℝ (fun θ' ↦ b1DL θ' y)) θ = -(bartlett1DAlpha.smulRight bartlett1DAlpha) := by
  rw [show fderiv ℝ (fun θ' ↦ b1DL θ' y) = fun θ' ↦ (y - bartlett1DAlpha θ') • bartlett1DAlpha
    from funext fun θ' ↦ b1DL_fderiv θ' y]
  exact (((hasFDerivAt_const y θ).fun_sub bartlett1DAlpha.hasFDerivAt).smul_const
    bartlett1DAlpha).fderiv.trans (by ext u v; simp)

/-- Concrete 1D Gaussian `N(θ, 1)` witness (`θ = ψ + 2 lam`) verifying every hypothesis and
conclusion of `assumedModel_bartlett_identities` with nonzero Fisher and outer-score matrices. -/
theorem assumedModel_bartlett_identities_witness :
    let ψ₀ : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let lam₀ : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let ν_fam : EuclideanSpace ℝ Unit → EuclideanSpace ℝ Unit → Measure ℝ :=
      fun ψ lam ↦ gaussianReal (ψ () + 2 * lam ()) 1
    let ℓ : EuclideanSpace ℝ Unit → EuclideanSpace ℝ Unit → ℝ → ℝ := fun ψ lam y ↦
      -Real.log (Real.sqrt (2 * Real.pi)) - (y - (ψ () + 2 * lam ())) ^ 2 / 2
    expectedScorePsi (ν_fam ψ₀ lam₀) ℓ ψ₀ lam₀ = 0 ∧
      expectedScoreLambda (ν_fam ψ₀ lam₀) ℓ ψ₀ lam₀ = 0 ∧
      expectedScoreVec (ν_fam ψ₀ lam₀) ℓ (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀)) = 0 ∧
      -assumedFisherInfoMatrix ν_fam ℓ ψ₀ lam₀ + assumedOuterScoreMatrix ν_fam ℓ ψ₀ lam₀ = 0 ∧
      assumedFisherInfoMatrix ν_fam ℓ ψ₀ lam₀ = assumedOuterScoreMatrix ν_fam ℓ ψ₀ lam₀ ∧
      assumedFisherInfoMatrix ν_fam ℓ ψ₀ lam₀ ≠ 0 := by
  intro ψ₀ lam₀ ν_fam ℓ
  let θ₀ := EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀); let C := Real.exp 18 * Real.sqrt 2
  have hL_eq : ∀ θ y, ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y =
      b1DL θ y := fun θ y ↦ by
    simp [ℓ, b1DL, bartlett1DAlpha, coordCLM_apply, EuclideanSpace.sumEquivProd]
  have hα₀ : |bartlett1DAlpha θ₀| = 3 := by
    simp [bartlett1DAlpha, coordCLM_apply, θ₀, ψ₀, lam₀]; norm_num
  have hν : ∀ θ ∈ Metric.ball θ₀ 1,
      ν_fam (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 =
        volume.withDensity (fun y ↦ ENNReal.ofReal (Real.exp
          (ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y))) := by
    intro θ _; dsimp only [ν_fam]; rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
    congr 1; funext y; rw [gaussianPDF, gaussianPDFReal]; congr 1
    simp only [NNReal.coe_one, mul_one]; rw [hL_eq, b1DL,
      show -Real.log (Real.sqrt (2 * Real.pi)) - (y - bartlett1DAlpha θ) ^ 2 / 2 =
        -Real.log (Real.sqrt (2 * Real.pi)) + (-(y - bartlett1DAlpha θ) ^ 2 / 2) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr (by positivity))]
    simp [bartlett1DAlpha, coordCLM_apply, EuclideanSpace.sumEquivProd, sub_eq_add_neg]
  have hrew : ∀ θ y, fderiv ℝ (fun θ' ↦ ℓ (EuclideanSpace.sumEquivProd θ').1
      (EuclideanSpace.sumEquivProd θ').2 y) θ = fderiv ℝ (fun θ' ↦ b1DL θ' y) θ :=
    fun θ y ↦ congrArg (fderiv ℝ · θ) (funext (hL_eq · y))
  have hrew2 : ∀ θ y, fderiv ℝ (fderiv ℝ (fun θ' ↦ ℓ (EuclideanSpace.sumEquivProd θ').1
      (EuclideanSpace.sumEquivProd θ').2 y)) θ = fderiv ℝ (fderiv ℝ (fun θ' ↦ b1DL θ' y)) θ :=
    fun θ y ↦ congrArg (fderiv ℝ · θ) (funext fun θ' ↦ hrew θ' y)
  have hα : ‖bartlett1DAlpha‖ ≤ 3 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
    simpa [Real.norm_eq_abs] using bartlett1DAlpha_norm v
  have h_abs : Integrable (fun y : ℝ ↦ gaussianPDFReal 0 2 y * |y|) volume :=
    integrable_mul_gaussianPDFReal02 ((memLp_id_gaussianReal 2).integrable one_le_two).norm
  have h_sq : Integrable (fun y : ℝ ↦ gaussianPDFReal 0 2 y * y ^ 2) volume :=
    integrable_mul_gaussianPDFReal02 (by
      simpa [Real.norm_eq_abs, sq_abs] using (memLp_id_gaussianReal (μ := (0 : ℝ))
        (v := (2 : ℝ≥0)) 2).integrable_norm_rpow (by norm_num) (by norm_num))
  have hyn_bd : ∀ y, ∀ θ ∈ Metric.ball θ₀ 1, |y - bartlett1DAlpha θ| * ‖bartlett1DAlpha‖ ≤
    3 * |y| + 18 :=
    fun y θ hθ ↦ (mul_le_mul ((abs_sub y _).trans (add_le_add_right (b1DL_ball_bound hα₀ hθ) _))
      hα (norm_nonneg _) (by positivity)).trans_eq (by ring)
  obtain ⟨hs1, hs2, hs3, hbar, heq⟩ := assumedModel_bartlett_identities
    (b₁ := fun y ↦ C * (3 * (gaussianPDFReal 0 2 y * |y|) + 18 * gaussianPDFReal 0 2 y))
    (bHess := fun y ↦ C * ‖bartlett1DAlpha.smulRight bartlett1DAlpha‖ * gaussianPDFReal 0 2 y)
    (bSq := fun y ↦ C * (18 * (gaussianPDFReal 0 2 y * y ^ 2) + 648 * gaussianPDFReal 0 2 y))
    zero_lt_one hν (fun _ _ ↦ inferInstance)
    (Eventually.of_forall fun y θ _ ↦ by
      simp_rw [hL_eq, b1DL]
      exact (contDiff_const.sub
        (((contDiff_const.sub bartlett1DAlpha.contDiff).pow 2).div_const 2)).contDiffAt)
    (fun θ _ ↦ by simp_rw [hL_eq, b1DL]; exact (continuous_const.sub
      (((continuous_id.sub continuous_const).pow 2).div_const 2)).aestronglyMeasurable)
    (fun θ _ ↦ by simp_rw [hrew, b1DL_fderiv]; exact
      ((continuous_id.sub continuous_const).smul continuous_const).aestronglyMeasurable)
    (by simp_rw [hrew2, b1DL_sndFDeriv]; exact aestronglyMeasurable_const)
    (((h_abs.const_mul 3).add ((integrable_gaussianPDFReal 0 2).const_mul 18)).const_mul C)
    ((integrable_gaussianPDFReal 0 2).const_mul _)
    (((h_sq.const_mul 18).add ((integrable_gaussianPDFReal 0 2).const_mul 648)).const_mul C)
    (Eventually.of_forall fun y θ hθ ↦ by
      rw [hL_eq, hrew, b1DL_fderiv, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (b1DL_exp_bound hα₀ hθ y) (hyn_bd y θ hθ) (by positivity)
        (mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 2 y))).trans_eq
        (by simp only [C]; ring))
    (Eventually.of_forall fun y θ hθ ↦ by
      rw [hL_eq, hrew2, b1DL_sndFDeriv, norm_neg]
      exact (mul_le_mul_of_nonneg_right (b1DL_exp_bound hα₀ hθ y) (norm_nonneg _)).trans_eq
        (by simp only [C]; ring))
    (Eventually.of_forall fun y θ hθ ↦ by
      rw [hL_eq, hrew, b1DL_fderiv, norm_smul, Real.norm_eq_abs]
      have h3 : (|y - bartlett1DAlpha θ| * ‖bartlett1DAlpha‖) ^ 2 ≤ 18 * y ^ 2 + 648 :=
        (pow_le_pow_left₀ (by positivity) (hyn_bd y θ hθ) 2).trans
          (by nlinarith [sq_nonneg (3 * |y| - 18), sq_abs y])
      exact (mul_le_mul (b1DL_exp_bound hα₀ hθ y) h3 (sq_nonneg _)
        (mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 2 y))).trans_eq
        (by simp only [C]; ring))
  have hfi_ne : assumedFisherInfoMatrix ν_fam ℓ ψ₀ lam₀ ≠ 0 := fun h0 ↦ by
    have h11 := congrFun (congrFun h0 (Sum.inl ())) (Sum.inl ())
    rw [assumedFisherInfoMatrix_def, fisherInfoMatrix_def, blockInfo_def,
      Matrix.fromBlocks_apply₁₁, fisherInfoPsiPsi_apply, Matrix.zero_apply] at h11
    have h2psi (y : ℝ) : fderiv ℝ (fun ψ' ↦ fderiv ℝ (fun ψ'' ↦ ℓ ψ'' lam₀ y) ψ') ψ₀ =
        -((coordCLM ()).smulRight (coordCLM ())) := by
      have hc (ψ' : EuclideanSpace ℝ Unit) :
          HasFDerivAt (fun ψ'' : EuclideanSpace ℝ Unit ↦ ψ'' () + 2 * lam₀ ())
            (coordCLM ()) ψ' :=
        (coordCLM ()).hasFDerivAt.add_const (2 * lam₀ ())
      have hfd1 (ψ' : EuclideanSpace ℝ Unit) :
          HasFDerivAt (fun ψ'' ↦ ℓ ψ'' lam₀ y)
            ((y - (ψ' () + 2 * lam₀ ())) • coordCLM ()) ψ' := by
        rw [show (fun ψ'' ↦ ℓ ψ'' lam₀ y) =
            (fun θ' : ℝ ↦ -Real.log (Real.sqrt (2 * Real.pi)) - (y - θ') ^ 2 / 2) ∘
              fun ψ'' : EuclideanSpace ℝ Unit ↦ ψ'' () + 2 * lam₀ () from rfl]
        exact ((hasDerivAt_gaussian1DLogLik y (ψ' () + 2 * lam₀ ())).comp_hasFDerivAt ψ'
          (hc ψ')).congr_fderiv (by ext v; simp [coordCLM_apply, smul_eq_mul])
      simp_rw [fun ψ' ↦ (hfd1 ψ').fderiv]
      have hsub : HasFDerivAt (fun ψ' : EuclideanSpace ℝ Unit ↦ y - (ψ' () + 2 * lam₀ ()))
          (-coordCLM ()) ψ₀ :=
        ((hasFDerivAt_const y ψ₀).fun_sub (hc ψ₀)).congr_fderiv (by ext v; simp [coordCLM_apply])
      exact (hsub.smul_const (coordCLM ())).fderiv.trans (by ext u v; simp [coordCLM_apply])
    simp_rw [h2psi] at h11; rw [integral_const] at h11; simp [coordCLM_apply] at h11
  exact ⟨hs1, hs2, hs3, hbar, heq, hfi_ne⟩

section QuadModel

private noncomputable def quadLogLik {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix (p ⊕ q) (p ⊕ q) ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q)
    (y : EuclideanSpace ℝ (p ⊕ q)) : ℝ :=
  -(1 / 2 : ℝ) * ⟪y - EuclideanSpace.sumEquivProd.symm (ψ, lam),
    Matrix.toEuclideanCLM (𝕜 := ℝ) A (y - EuclideanSpace.sumEquivProd.symm (ψ, lam))⟫_ℝ

private lemma inner_toEuclideanCLM_symm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (u v : EuclideanSpace ℝ n) :
    ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫_ℝ = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A u, v⟫_ℝ := by
  rw [Matrix.inner_toEuclideanCLM, real_inner_comm, Matrix.inner_toEuclideanCLM, dotProduct_comm,
    Matrix.dotProduct_mulVec]
  conv_rhs => rw [← hA.eq]; simp [Matrix.vecMul_transpose]

private lemma sumEquivProd_symm_single_inl {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (j : p) :
    EuclideanSpace.sumEquivProd.symm (EuclideanSpace.single j (1 : ℝ), (0 : EuclideanSpace ℝ q)) =
      EuclideanSpace.single (Sum.inl j) 1 := by
  ext x; rcases x with j' | k' <;> simp [EuclideanSpace.single, PiLp.single_apply]

private lemma sumEquivProd_symm_single_inr {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (k : q) :
    EuclideanSpace.sumEquivProd.symm ((0 : EuclideanSpace ℝ p), EuclideanSpace.single k (1 : ℝ)) =
      EuclideanSpace.single (Sum.inr k) 1 := by
  ext x; rcases x with j' | k' <;> simp [EuclideanSpace.single, PiLp.single_apply]

private lemma quadLogLik_contDiffAt {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (A : Matrix (p ⊕ q) (p ⊕ q) ℝ) (y θ : EuclideanSpace ℝ (p ⊕ q)) :
    ContDiffAt ℝ 2 (fun θ' ↦ quadLogLik A (EuclideanSpace.sumEquivProd θ').1
      (EuclideanSpace.sumEquivProd θ').2 y) θ := by
  have hfn : (fun θ' ↦ quadLogLik A (EuclideanSpace.sumEquivProd θ').1
      (EuclideanSpace.sumEquivProd θ').2 y) =
      fun θ' ↦ -(1 / 2 : ℝ) * ⟪y - θ', Matrix.toEuclideanCLM (𝕜 := ℝ) A (y - θ')⟫_ℝ := by
    ext θ'; dsimp only [quadLogLik]; rw [ContinuousLinearEquiv.symm_apply_apply]
  have hu : ContDiff ℝ 2 (fun θ' : EuclideanSpace ℝ (p ⊕ q) ↦ y - θ') :=
    contDiff_const.sub contDiff_id
  rw [hfn]; exact (contDiff_const.mul (hu.inner ℝ
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).contDiff.comp hu))).contDiffAt

private lemma quadLogLik_hasFDerivAt {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hA : A.IsSymm)
    (y θ : EuclideanSpace ℝ (p ⊕ q)) :
    HasFDerivAt (fun θ' ↦ quadLogLik A (EuclideanSpace.sumEquivProd θ').1
        (EuclideanSpace.sumEquivProd θ').2 y)
      (innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A (y - θ))) θ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hu : HasFDerivAt (fun θ' : EuclideanSpace ℝ (p ⊕ q) ↦ y -
    θ') (-ContinuousLinearMap.id ℝ _) θ :=
    ((hasFDerivAt_const y θ).fun_sub (hasFDerivAt_id (𝕜 := ℝ) θ)).congr_fderiv (by ext v; simp)
  have hTu : HasFDerivAt (fun θ' ↦ T (y - θ')) (-T) θ :=
    ((T.hasFDerivAt (x := y - θ)).comp θ hu).congr_fderiv (by ext v; simp)
  have hfn : (fun θ' ↦ -(1 / 2 : ℝ) * ⟪y - θ', T (y - θ')⟫_ℝ) = fun θ' ↦
      quadLogLik A (EuclideanSpace.sumEquivProd θ').1 (EuclideanSpace.sumEquivProd θ').2 y := by
    ext θ'; dsimp only [quadLogLik, T]; rw [ContinuousLinearEquiv.symm_apply_apply]
  refine (hfn ▸ (hu.inner ℝ hTu).const_mul (-(1 / 2 : ℝ))).congr_fderiv ?_; ext v
  simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, Pi.smul_apply, smul_eq_mul,
    innerSL_apply_apply, inner_neg_right, inner_neg_left]
  rw [inner_toEuclideanCLM_symm hA (y - θ) v, real_inner_comm v (T (y - θ))]; ring

private lemma quadLogLik_sndFDeriv {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hA : A.IsSymm)
    (y θ : EuclideanSpace ℝ (p ⊕ q)) :
    fderiv ℝ (fderiv ℝ (fun θ' ↦ quadLogLik A (EuclideanSpace.sumEquivProd θ').1
        (EuclideanSpace.sumEquivProd θ').2 y)) θ =
      -((innerSL ℝ).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) A)) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  rw [show fderiv ℝ (fun θ' ↦ quadLogLik A (EuclideanSpace.sumEquivProd θ').1
      (EuclideanSpace.sumEquivProd θ').2 y) = fun θ' ↦ innerSL ℝ (T (y - θ')) from
    funext fun θ' ↦ (quadLogLik_hasFDerivAt hA y θ').fderiv]
  have hu : HasFDerivAt (fun θ' : EuclideanSpace ℝ (p ⊕ q) ↦ y -
    θ') (-ContinuousLinearMap.id ℝ _) θ :=
    ((hasFDerivAt_const y θ).fun_sub (hasFDerivAt_id (𝕜 := ℝ) θ)).congr_fderiv (by ext v; simp)
  have hlin : HasFDerivAt (fun θ' ↦ T (y - θ')) (-T) θ :=
    ((T.hasFDerivAt (x := y - θ)).comp θ hu).congr_fderiv (by ext v; simp)
  exact (((innerSL ℝ (E := EuclideanSpace ℝ (p ⊕ q))).hasFDerivAt (x := T (y - θ))).comp θ
    hlin).fderiv.trans (by
      ext u v
      change ⟪-T u, v⟫_ℝ = -⟪T u, v⟫_ℝ
      exact inner_neg_left (T u) v)

private lemma quadLogLik_fderiv_psi {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hA : A.IsSymm)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : EuclideanSpace ℝ (p ⊕ q)) :
    fderiv ℝ (fun ψ' ↦ quadLogLik A ψ' lam y) ψ =
      (innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A
        (y - EuclideanSpace.sumEquivProd.symm (ψ, lam)))).comp
        (EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ _ _)) := by
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)
  have haff : HasFDerivAt (fun ψ' ↦ e.symm (ψ', lam))
      (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)) ψ :=
    (e.symm.toContinuousLinearMap.hasFDerivAt (x := (ψ, lam))).comp ψ
      ((hasFDerivAt_id ψ).prodMk (hasFDerivAt_const lam ψ))
  rw [show (fun ψ' ↦ quadLogLik A ψ' lam y) =
      (fun θ' ↦ quadLogLik A (e θ').1 (e θ').2 y) ∘ fun ψ' ↦ e.symm (ψ', lam) from
    funext fun ψ' ↦ by simp [e]]
  exact ((quadLogLik_hasFDerivAt hA y _).comp ψ haff).fderiv

private lemma quadLogLik_fderiv_lam {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hA : A.IsSymm)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : EuclideanSpace ℝ (p ⊕ q)) :
    fderiv ℝ (fun lam' ↦ quadLogLik A ψ lam' y) lam =
      (innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A
        (y - EuclideanSpace.sumEquivProd.symm (ψ, lam)))).comp
        (EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ _ _)) := by
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)
  have haff : HasFDerivAt (fun lam' ↦ e.symm (ψ, lam'))
      (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)) lam :=
    (e.symm.toContinuousLinearMap.hasFDerivAt (x := (ψ, lam))).comp lam
      ((hasFDerivAt_const ψ lam).prodMk (hasFDerivAt_id lam))
  rw [show (fun lam' ↦ quadLogLik A ψ lam' y) =
      (fun θ' ↦ quadLogLik A (e θ').1 (e θ').2 y) ∘ fun lam' ↦ e.symm (ψ, lam') from
    funext fun lam' ↦ by simp [e]]
  exact ((quadLogLik_hasFDerivAt hA y _).comp lam haff).fderiv

private lemma quadLogLik_scores_and_info {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hA : A.IsSymm)
    {μ_y : EuclideanSpace ℝ (p ⊕ q)} (μ : Measure (EuclideanSpace ℝ (p ⊕ q)))
    (hprob : IsProbabilityMeasure μ) (hy_int : Integrable (fun y : EuclideanSpace ℝ (p ⊕ q) ↦ y) μ)
    (hy_mean : ∫ y, y ∂μ = μ_y) :
    (∀ ψ lam, expectedScoreVec μ (quadLogLik A) (EuclideanSpace.sumEquivProd.symm (ψ, lam)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) A (μ_y - EuclideanSpace.sumEquivProd.symm (ψ, lam))) ∧
      (∀ ψ lam, expectedScorePsi μ (quadLogLik A) ψ lam =
        (innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A
          (μ_y - EuclideanSpace.sumEquivProd.symm (ψ, lam)))).comp
          ((EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap).comp
            (ContinuousLinearMap.inl ℝ _ _))) ∧
      (∀ ψ lam, expectedScoreLambda μ (quadLogLik A) ψ lam =
        (innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A
          (μ_y - EuclideanSpace.sumEquivProd.symm (ψ, lam)))).comp
          ((EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap).comp
            (ContinuousLinearMap.inr ℝ _ _))) ∧
      (∀ ψ lam, fisherInfoMatrix μ (quadLogLik A) ψ lam = A) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)
  let inlCLM := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
  let inrCLM := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
  have hsub_int (θ : EuclideanSpace ℝ (p ⊕ q)) : Integrable (fun y ↦ y - θ) μ :=
    hy_int.sub (integrable_const θ)
  have hI_mean (θ : EuclideanSpace ℝ (p ⊕ q)) : ∫ y, T (y - θ) ∂μ = T (μ_y - θ) := by
    rw [T.integral_comp_comm (hsub_int θ),
      integral_sub hy_int (integrable_const θ), hy_mean, integral_const]; simp
  have hscore_psi (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
      expectedScorePsi μ (quadLogLik A) ψ lam =
        (innerSL ℝ (T (μ_y - e.symm (ψ, lam)))).comp inlCLM := by
    rw [expectedScorePsi_def]; simp_rw [quadLogLik_fderiv_psi hA]
    let M := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ p) _ ℝ).flip inlCLM).comp (innerSL ℝ)
    change ∫ y, M (T (y - e.symm (ψ, lam))) ∂μ = M (T (μ_y - e.symm (ψ, lam)))
    rw [M.integral_comp_comm (T.integrable_comp (hsub_int _)), hI_mean]
  have hscore_lam (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
      expectedScoreLambda μ (quadLogLik A) ψ lam =
        (innerSL ℝ (T (μ_y - e.symm (ψ, lam)))).comp inrCLM := by
    rw [expectedScoreLambda_def]; simp_rw [quadLogLik_fderiv_lam hA]
    let M := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ q) _ ℝ).flip inrCLM).comp (innerSL ℝ)
    change ∫ y, M (T (y - e.symm (ψ, lam))) ∂μ = M (T (μ_y - e.symm (ψ, lam)))
    rw [M.integral_comp_comm (T.integrable_comp (hsub_int _)), hI_mean]
  refine ⟨fun ψ lam ↦ ?_, hscore_psi, hscore_lam, fun ψ lam ↦ ?_⟩
  · ext a; rcases a with j | k
    · rw [expectedScoreVec_apply_inl, e.apply_symm_apply, hscore_psi]
      change ⟪T (μ_y - e.symm (ψ, lam)), e.symm (EuclideanSpace.single j 1, 0)⟫_ℝ = _
      rw [sumEquivProd_symm_single_inl, real_inner_comm]
      simp [PiLp.inner_apply, EuclideanSpace.single]; rfl
    · rw [expectedScoreVec_apply_inr, e.apply_symm_apply, hscore_lam]
      change ⟪T (μ_y - e.symm (ψ, lam)), e.symm (0, EuclideanSpace.single k 1)⟫_ℝ = _
      rw [sumEquivProd_symm_single_inr, real_inner_comm]
      simp [PiLp.inner_apply, EuclideanSpace.single]; rfl
  · have hC2 : ∀ᵐ y ∂μ, ContDiffAt ℝ 2 (fun θ' ↦ quadLogLik A (e θ').1 (e θ').2 y)
        (e.symm (ψ, lam)) := Eventually.of_forall fun y ↦ quadLogLik_contDiffAt A y _
    have hy_pl := integrable_crossDeriv_of_contDiffAt hC2 fun _ _ ↦ by
      simp_rw [quadLogLik_sndFDeriv hA]; exact integrable_const _
    ext a b; rw [fisherInfoMatrix_apply_of_contDiffAt hC2 hy_pl a b]
    simp_rw [quadLogLik_sndFDeriv hA]; rw [integral_const]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, neg_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, neg_neg]
    change ⟪T (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ = A a b
    rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
    simp [EuclideanSpace.single, PiLp.single_apply, Matrix.mulVec, dotProduct]

private lemma quadLogLik_trueOuterScoreMatrix {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hA : A.IsSymm)
    {ψStar : EuclideanSpace ℝ p} {lam₀ : EuclideanSpace ℝ q}
    {S : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hS : S.PosSemidef) :
    let θ₀ := EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)
    let μ := multivariateGaussian θ₀ S
    (∀ a b : p ⊕ q, Integrable
      (fun y ↦ Sum.elim (scorePsiVec (quadLogLik A) ψStar lam₀ y)
        (scoreLamVec (quadLogLik A) ψStar lam₀ y) a *
        Sum.elim (scorePsiVec (quadLogLik A) ψStar lam₀ y)
        (scoreLamVec (quadLogLik A) ψStar lam₀ y) b) μ) ∧
      trueOuterScoreMatrix μ (quadLogLik A) ψStar lam₀ = A * S * A := by
  intro θ₀ μ; let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hsp (y : EuclideanSpace ℝ (p ⊕ q)) (j : p) :
      scorePsiVec (quadLogLik A) ψStar lam₀ y j = T (y - θ₀) (Sum.inl j) := by
    rw [scorePsiVec_apply, quadLogLik_fderiv_psi hA]; simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearEquiv.coe_coe, sumEquivProd_symm_single_inl,
      innerSL_apply_apply, real_inner_comm]
    change ⟪EuclideanSpace.single (Sum.inl j) (1 : ℝ), T (y - θ₀)⟫_ℝ = T (y - θ₀) (Sum.inl j)
    simp [PiLp.inner_apply, EuclideanSpace.single]
  have hsl (y : EuclideanSpace ℝ (p ⊕ q)) (k : q) :
      scoreLamVec (quadLogLik A) ψStar lam₀ y k = T (y - θ₀) (Sum.inr k) := by
    rw [scoreLamVec_apply, quadLogLik_fderiv_lam hA]; simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe, sumEquivProd_symm_single_inr,
      innerSL_apply_apply, real_inner_comm]
    change ⟪EuclideanSpace.single (Sum.inr k) (1 : ℝ), T (y - θ₀)⟫_ℝ = T (y - θ₀) (Sum.inr k)
    simp [PiLp.inner_apply, EuclideanSpace.single]
  have hscore_entry (y : EuclideanSpace ℝ (p ⊕ q)) (a : p ⊕ q) :
      Sum.elim (scorePsiVec (quadLogLik A) ψStar lam₀ y)
        (scoreLamVec (quadLogLik A) ψStar lam₀ y) a = T (y - θ₀) a := by
          rcases a with j | k <;> simp [hsp, hsl]
  have hmem (u : p ⊕ q) : MemLp (fun y : EuclideanSpace ℝ (p ⊕ q) ↦ y u - θ₀ u) 2 μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) u).comp_memLp' IsGaussian.memLp_two_id).sub (memLp_const _)
  have hcov (u v : p ⊕ q) : Integrable (fun y ↦ (y u - θ₀ u) * (y v - θ₀ v)) μ ∧
      ∫ y, (y u - θ₀ u) * (y v - θ₀ v) ∂μ = S u v := by
    refine ⟨(hmem u).integrable_mul (hmem v), ?_⟩
    have hi (w : p ⊕ q) : Integrable (fun y : EuclideanSpace ℝ (p ⊕ q) ↦ y w) μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) w).integrable_comp IsGaussian.integrable_id
    have hm (w : p ⊕ q) : ∫ y, (y w - θ₀ w) ∂μ = 0 := by
      rw [integral_sub (hi w) (integrable_const _), integral_const,
        TauCeti.Probability.integral_eval_multivariateGaussian θ₀ S w]; simp
    have hsub := covariance_eq_sub (hmem u) (hmem v)
    dsimp only at hsub; rw [hm u, hm v, mul_zero, sub_zero] at hsub
    exact hsub.symm.trans (by
      rw [covariance_sub_const_left (hi u) (θ₀ u), covariance_sub_const_right (hi v) (θ₀ v)]
      exact covariance_eval_multivariateGaussian hS u v)
  have hT (a b : p ⊕ q) : (fun y ↦ T (y - θ₀) a * T (y - θ₀) b) = fun y ↦
      ∑ u : p ⊕ q, ∑ v : p ⊕ q, (A a u * A b v) * ((y u - θ₀ u) * (y v - θ₀ v)) := by
    ext y; simp only [T, Matrix.toEuclideanCLM_apply_apply, PiLp.sub_apply]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  refine ⟨fun a b ↦ by simp_rw [hscore_entry, hT]; exact integrable_finsetSum Finset.univ fun u _ ↦
    integrable_finsetSum Finset.univ fun v _ ↦ ((hcov u v).1).const_mul _, ?_⟩
  ext a b
  have hM : trueOuterScoreMatrix μ (quadLogLik A) ψStar lam₀ a b =
    ∫ y, T (y - θ₀) a * T (y - θ₀) b ∂μ := by
    rw [trueOuterScoreMatrix_def, outerScoreMatrix_def]
    rcases a with j | k <;> rcases b with j' | k' <;> simp [hsp, hsl]
  rw [hM, hT, integral_finsetSum Finset.univ fun u _ ↦ integrable_finsetSum Finset.univ fun v _ ↦
    ((hcov u v).1).const_mul _]
  have hsum : (∑ u : p ⊕ q, ∫ y, ∑ v : p ⊕ q, (A a u * A b v) * ((y u - θ₀ u) * (y v - θ₀ v)) ∂μ) =
      ∑ u : p ⊕ q, ∑ v : p ⊕ q, (A a u * A b v) * S u v := Finset.sum_congr rfl fun u _ ↦ by
    rw [integral_finsetSum Finset.univ fun v _ ↦ ((hcov u v).1).const_mul _]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [integral_const_mul, (hcov u v).2]
  rw [hsum, Matrix.mul_apply]; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by rw [hA.apply b v]; ring

private lemma integrable_quadForm_gaussian {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix (p ⊕ q) (p ⊕ q) ℝ)
    (μ_y θ : EuclideanSpace ℝ (p ⊕ q)) (S : Matrix (p ⊕ q) (p ⊕ q) ℝ) :
    Integrable (fun y ↦ ⟪y - θ, Matrix.toEuclideanCLM (𝕜 := ℝ) A (y - θ)⟫_ℝ)
      (multivariateGaussian μ_y S) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hsq : Integrable (fun y : EuclideanSpace ℝ (p ⊕ q) ↦ ‖T‖ * ‖y - θ‖ ^ 2)
      (multivariateGaussian μ_y S) :=
    (((IsGaussian.memLp_two_id.sub (memLp_const θ)).integrable_norm_rpow (by norm_num)
      (by norm_num)).congr (Eventually.of_forall fun y ↦ by norm_cast)).const_mul ‖T‖
  refine hsq.mono' ((continuous_id.sub continuous_const).inner
    (T.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (T.le_opNorm _)
    (norm_nonneg _)).trans_eq (by ring))

private lemma quadLogLik_expected_eq {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hA : A.IsSymm)
    {μ_y : EuclideanSpace ℝ (p ⊕ q)} (μ : Measure (EuclideanSpace ℝ (p ⊕ q)))
    (hprob : IsProbabilityMeasure μ) (hy_int : Integrable (fun y : EuclideanSpace ℝ (p ⊕ q) ↦ y) μ)
    (hy_mean : ∫ y, y ∂μ = μ_y)
    (hquad_int : ∀ θ : EuclideanSpace ℝ (p ⊕ q),
      Integrable (fun y ↦ ⟪y - θ, Matrix.toEuclideanCLM (𝕜 := ℝ) A (y - θ)⟫_ℝ) μ)
    (x : EuclideanSpace ℝ p × EuclideanSpace ℝ q) :
    (∫ y, quadLogLik A x.1 x.2 y ∂μ) =
      -(1 / 2 : ℝ) * ⟪μ_y - EuclideanSpace.sumEquivProd.symm x,
        Matrix.toEuclideanCLM (𝕜 := ℝ) A (μ_y - EuclideanSpace.sumEquivProd.symm x)⟫_ℝ +
      -(1 / 2 : ℝ) * ∫ y, ⟪y - μ_y, Matrix.toEuclideanCLM (𝕜 := ℝ) A (y - μ_y)⟫_ℝ ∂μ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A; let θ := EuclideanSpace.sumEquivProd.symm x
  have hsplit (y : EuclideanSpace ℝ (p ⊕ q)) : ⟪y - θ, T (y - θ)⟫_ℝ = ⟪y - μ_y, T (y - μ_y)⟫_ℝ +
      2 * ⟪y - μ_y, T (μ_y - θ)⟫_ℝ + ⟪μ_y - θ, T (μ_y - θ)⟫_ℝ := by
    rw [show y - θ = (y - μ_y) + (μ_y - θ) by abel, map_add, inner_add_left, inner_add_right,
      inner_add_right, inner_toEuclideanCLM_symm hA (μ_y - θ) (y - μ_y),
      real_inner_comm (T (μ_y - θ)) (y - μ_y)]; ring
  change (∫ y, -(1 / 2 : ℝ) * ⟪y - θ, T (y - θ)⟫_ℝ ∂μ) = _
  rw [show (fun y ↦ -(1 / 2 : ℝ) * ⟪y - θ, T (y - θ)⟫_ℝ) = fun y ↦ -(1 / 2 : ℝ) *
      (⟪y - μ_y, T (y - μ_y)⟫_ℝ + 2 * ⟪y - μ_y, T (μ_y - θ)⟫_ℝ + ⟪μ_y - θ, T (μ_y - θ)⟫_ℝ) from
    funext fun y ↦ congrArg (-(1 / 2 : ℝ) * ·) (hsplit y), integral_const_mul]
  have hsub : Integrable (fun y ↦ y - μ_y) μ := hy_int.sub (integrable_const μ_y)
  have hi2 : Integrable (fun y ↦ 2 * ⟪y - μ_y, T (μ_y - θ)⟫_ℝ) μ :=
    (((innerSL ℝ (T (μ_y - θ))).integrable_comp hsub).congr (Eventually.of_forall fun y ↦ by
      simp only [innerSL_apply_apply]; exact real_inner_comm _ _)).const_mul 2
  have h2zero : ∫ y, 2 * ⟪y - μ_y, T (μ_y - θ)⟫_ℝ ∂μ = 0 := by
    rw [integral_const_mul, show (fun y ↦ ⟪y - μ_y, T (μ_y - θ)⟫_ℝ) =
        fun y ↦ innerSL ℝ (T (μ_y - θ)) (y - μ_y) from funext fun y ↦ by
          simp only [innerSL_apply_apply]; exact real_inner_comm _ _,
      (innerSL ℝ (T (μ_y - θ))).integral_comp_comm hsub,
      show ∫ y, (y - μ_y) ∂μ = 0 from by
        rw [integral_sub hy_int (integrable_const μ_y), hy_mean, integral_const]; simp]; simp
  erw [integral_add ((hquad_int μ_y).add hi2) (integrable_const _),
    integral_add (hquad_int μ_y) hi2, h2zero, integral_const]; simp [T, θ]; ring

private lemma quad_convex_gap {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) {a b : ℝ} (hab : a + b = 1) (u₁ u₂ : EuclideanSpace ℝ n) :
    -(1 / 2 : ℝ) * ⟪a • u₁ + b • u₂, Matrix.toEuclideanCLM (𝕜 := ℝ) A (a • u₁ + b • u₂)⟫_ℝ -
        (a * (-(1 / 2 : ℝ) * ⟪u₁, Matrix.toEuclideanCLM (𝕜 := ℝ) A u₁⟫_ℝ) +
          b * (-(1 / 2 : ℝ) * ⟪u₂, Matrix.toEuclideanCLM (𝕜 := ℝ) A u₂⟫_ℝ)) =
      (1 / 2 : ℝ) * a * b * ⟪u₁ - u₂, Matrix.toEuclideanCLM (𝕜 := ℝ) A (u₁ - u₂)⟫_ℝ := by
  simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_toEuclideanCLM_symm hA]
  have ha' : a = 1 - b := eq_sub_of_add_eq hab; subst ha'; ring

private lemma quadLogLik_strictConcaveOn {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hA : A.IsSymm) (hA_pos : A.PosDef)
    {μ_y : EuclideanSpace ℝ (p ⊕ q)} (μ : Measure (EuclideanSpace ℝ (p ⊕ q)))
    (hprob : IsProbabilityMeasure μ) (hy_int : Integrable (fun y : EuclideanSpace ℝ (p ⊕ q) ↦ y) μ)
    (hy_mean : ∫ y, y ∂μ = μ_y)
    (hquad_int : ∀ θ : EuclideanSpace ℝ (p ⊕ q),
      Integrable (fun y ↦ ⟪y - θ, Matrix.toEuclideanCLM (𝕜 := ℝ) A (y - θ)⟫_ℝ) μ) :
    StrictConcaveOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦ ∫ y, quadLogLik A x.1 x.2 y ∂μ) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A; let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι :=
    p) (κ := q)
  refine ⟨convex_univ, fun x₁ _ x₂ _ hx a b ha hb hab ↦ ?_⟩
  simp_rw [quadLogLik_expected_eq hA μ hprob hy_int hy_mean hquad_int, smul_eq_mul]
  let u₁ := μ_y - e.symm x₁; let u₂ := μ_y - e.symm x₂
  have huc : μ_y - e.symm (a • x₁ + b • x₂) = a • u₁ + b • u₂ := by
    rw [map_add, map_smul, map_smul, show μ_y - (a • e.symm x₁ + b • e.symm x₂) =
      (a + b) • μ_y - (a • e.symm x₁ + b • e.symm x₂) from by rw [hab, one_smul]]; module
  have hdiff : u₁ - u₂ ≠ 0 := fun h0 ↦ hx (e.symm.injective (sub_right_inj.mp (sub_eq_zero.mp h0)))
  have hpos_qf : 0 < ⟪u₁ - u₂, T (u₁ - u₂)⟫_ℝ := by
    rw [Matrix.inner_toEuclideanCLM]; simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hA_pos).2
      (x := u₁.ofLp -
        u₂.ofLp) fun h0 ↦ hdiff (WithLp.equiv 2 _ |>.injective (funext fun i ↦ congrFun h0 i))
  have hid := quad_convex_gap hA hab u₁ u₂
  have hpos : 0 < (1 / 2 : ℝ) * a * b * ⟪u₁ - u₂, T (u₁ - u₂)⟫_ℝ := by positivity
  set C0 := -(1 / 2 : ℝ) * ∫ y, ⟪y - μ_y, T (y - μ_y)⟫_ℝ ∂μ
  have hC : a * C0 + b * C0 = C0 := by rw [← add_mul, hab, one_mul]
  rw [huc]; change a * (-(1 / 2 : ℝ) * ⟪u₁, T u₁⟫_ℝ + C0) + b * (-(1 / 2 : ℝ) * ⟪u₂, T u₂⟫_ℝ + C0) <
    -(1 / 2 : ℝ) * ⟪a • u₁ + b • u₂, T (a • u₁ + b • u₂)⟫_ℝ + C0; linarith

private lemma quadLogLik_expected_hasFDerivAt {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hA : A.IsSymm)
    {μ_y : EuclideanSpace ℝ (p ⊕ q)} (μ : Measure (EuclideanSpace ℝ (p ⊕ q)))
    (hprob : IsProbabilityMeasure μ) (hy_int : Integrable (fun y : EuclideanSpace ℝ (p ⊕ q) ↦ y) μ)
    (hy_mean : ∫ y, y ∂μ = μ_y)
    (hquad_int : ∀ θ : EuclideanSpace ℝ (p ⊕ q),
      Integrable (fun y ↦ ⟪y - θ, Matrix.toEuclideanCLM (𝕜 := ℝ) A (y - θ)⟫_ℝ) μ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    HasFDerivAt (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦ ∫ y, quadLogLik A x.1 x.2 y ∂μ)
      ((expectedScorePsi μ (quadLogLik A) ψ lam).coprod
        (expectedScoreLambda μ (quadLogLik A) ψ lam)) (ψ, lam) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A; let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι :=
    p) (κ := q)
  let C := -(1 / 2 : ℝ) * ∫ y, ⟪y - μ_y, T (y - μ_y)⟫_ℝ ∂μ
  have hfn : (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦ ∫ y, quadLogLik A x.1 x.2 y ∂μ) =
      (fun θ' ↦ -(1 / 2 : ℝ) * ⟪μ_y - θ', T (μ_y - θ')⟫_ℝ + C) ∘ ⇑e.symm.toContinuousLinearMap :=
    funext fun x ↦ quadLogLik_expected_eq hA μ hprob hy_int hy_mean hquad_int x
  have hu : HasFDerivAt (fun θ' ↦ μ_y - θ') (-ContinuousLinearMap.id ℝ _) (e.symm (ψ, lam)) :=
    ((hasFDerivAt_const μ_y _).fun_sub (hasFDerivAt_id (𝕜 := ℝ) _)).congr_fderiv (by ext v; simp)
  have hTu : HasFDerivAt (fun θ' ↦ T (μ_y - θ')) (-T) (e.symm (ψ, lam)) :=
    ((T.hasFDerivAt (x := μ_y - e.symm (ψ, lam))).comp _ hu).congr_fderiv (by ext v; simp)
  rw [hfn]; refine (((hu.inner ℝ hTu).const_mul (-(1 / 2 : ℝ))).add_const C |>.comp (ψ, lam)
    (e.symm.toContinuousLinearMap.hasFDerivAt (x := (ψ, lam)))).congr_fderiv ?_
  obtain ⟨_, hscore_psi, hscore_lam, _⟩ := quadLogLik_scores_and_info hA μ hprob hy_int hy_mean
  rw [hscore_psi, hscore_lam]; apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, neg_apply,
    ContinuousLinearMap.id_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.coprod_apply, innerSL_apply_apply, ContinuousLinearEquiv.coe_coe,
    inner_neg_right, inner_neg_left]
  have hsp : e.symm (u, v) = e.symm (u, 0) + e.symm (0, v) := by rw [← map_add]; simp
  dsimp only [T]; rw [hsp, map_add, inner_add_right, inner_add_left,
    inner_toEuclideanCLM_symm hA (μ_y - e.symm (ψ, lam)) (e.symm (u, 0)),
    inner_toEuclideanCLM_symm hA (μ_y - e.symm (ψ, lam)) (e.symm (0, v))]
  simp only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, e]
  rw [real_inner_comm (EuclideanSpace.sumEquivProd.symm (u, 0)) _,
    real_inner_comm (EuclideanSpace.sumEquivProd.symm (0, v)) _]; ring

end QuadModel

/-! ### 3. `hasFDerivAt_expectedScoreVec` and orthogonal sandwich recovery witness -/

private noncomputable def sandwichIpp : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 3]]
private noncomputable def sandwichIll : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
private noncomputable def sandwichIMat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  blockInfo sandwichIpp 0 0 sandwichIll
private noncomputable def sandwichIppInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 / 5, -(1 / 5)], ![-(1 / 5), 2 / 5]]
private noncomputable def sandwichSigma : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  blockInfo sandwichIppInv (Matrix.of ![![1 / 4, 0], ![0, 0]])
    (Matrix.of ![![1 / 4, 0], ![0, 0]]) (Matrix.of ![![4, 0], ![0, 1]])

private lemma sandwichIpp_mul_inv : sandwichIpp * sandwichIppInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [sandwichIpp, sandwichIppInv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sandwichIpp_isUnit : IsUnit sandwichIpp :=
  ⟨⟨sandwichIpp, sandwichIppInv, sandwichIpp_mul_inv, by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sandwichIpp, sandwichIppInv, Matrix.mul_apply, Fin.sum_univ_two]⟩, rfl⟩

private lemma sandwichIll_isUnit : IsUnit sandwichIll :=
  let invIll : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2 / 3, -(1 / 3)], ![-(1 / 3), 2 / 3]]
  ⟨⟨sandwichIll, invIll,
    by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sandwichIll, invIll, Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sandwichIll, invIll, Matrix.mul_apply, Fin.sum_univ_two]⟩, rfl⟩

private lemma sandwichIMat_isSymm : sandwichIMat.IsSymm := by
  ext a b; rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [sandwichIMat, blockInfo_def, sandwichIpp, sandwichIll]

private lemma sandwichSigma_posSemidef : sandwichSigma.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext a b; rcases a with i | i <;> rcases b with j | j <;>
    fin_cases i <;> fin_cases j <;> simp [sandwichSigma, blockInfo_def, sandwichIppInv],
    fun x ↦ ?_⟩
  have hq : star x ⬝ᵥ sandwichSigma.mulVec x =
      (2 / 5 : ℝ) * (x (Sum.inl 1) - x (Sum.inl 0) / 2) ^ 2 +
      (1 / 2 : ℝ) * (x (Sum.inl 0) + x (Sum.inr 0) / 2) ^ 2 +
      (31 / 8 : ℝ) * x (Sum.inr 0) ^ 2 + x (Sum.inr 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, sandwichSigma,
      blockInfo_def, sandwichIppInv]; ring
  rw [hq]; positivity

/-- Concrete `Fin 2 × Fin 2` non-degenerate joint witness instantiating
`hasFDerivAt_expectedScoreVec`, `sandwich_asymptotic_normality_of_orthogonal`, and
`sandwich_asymptotic_normality_of_orthogonal_recovery`: the true covariance is misspecified
(`q ≠ i` and `q_{ψλ} ≠ 0`), yet `ψStar ⊥_m lam₀` and `q_{ψψ} i^{ψψ} = 1` recover
the orthogonal inverse-information asymptotic variance `i_mat⁻¹.toBlocks₁₁`. -/
theorem hasFDerivAt_expectedScoreVec_and_sandwich_witness :
    let ψStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let lam₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let θ₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)
    let S_true : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := blockInfo
      (Matrix.of ![![3 / 5, -(1 / 5)], ![-(1 / 5), 2 / 5]])
      (Matrix.of ![![1 / 4, 0], ![0, 0]])
      (Matrix.of ![![1 / 4, 0], ![0, 0]])
      (Matrix.of ![![4, 0], ![0, 1]])
    let I_mod : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := blockInfo
      (Matrix.of ![![2, 1], ![1, 3]]) 0 0 (Matrix.of ![![2, 1], ![1, 2]])
    let μ : Measure (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) := multivariateGaussian θ₀ S_true
    let ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → ℝ := fun ψ lam y ↦
      let θ := EuclideanSpace.sumEquivProd.symm (ψ, lam);
      -(1 / 2 : ℝ) * ⟪y - θ, Matrix.toEuclideanCLM (𝕜 := ℝ) I_mod (y - θ)⟫_ℝ
    let q_mat := trueOuterScoreMatrix μ ℓ ψStar lam₀
    let i_mat := fisherInfoMatrix μ ℓ ψStar lam₀
    let P_est : ℕ → Measure (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :=
      fun _ ↦ multivariateGaussian 0 q_mat
    let r : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let θ_hat : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
      fun n ω ↦ θ₀ + (r n)⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) i_mat⁻¹ ω
    let ψ_hat : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun n ω ↦ WithLp.toLp 2 fun j ↦ θ_hat n ω (Sum.inl j)
    HasFDerivAt (expectedScoreVec μ ℓ) (Matrix.toEuclideanCLM (𝕜 := ℝ) (-i_mat)) θ₀ ∧
      IsMOrthogonalAt μ ℓ ψStar lam₀ ∧ q_mat ≠ i_mat ∧ q_mat.toBlocks₁₂ ≠ 0 ∧
      q_mat.toBlocks₁₁ * i_mat⁻¹.toBlocks₁₁ = 1 ∧
      (i_mat⁻¹ * q_mat * i_mat⁻¹).toBlocks₁₁ = i_mat⁻¹.toBlocks₁₁ ∧
      TendstoInDistribution (fun n ω ↦ r n • (ψ_hat n ω - ψStar)) atTop
        (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) P_est
        (multivariateGaussian 0 i_mat⁻¹.toBlocks₁₁) := by
  intro ψStar lam₀ θ₀ S_true I_mod μ ℓ q_mat i_mat P_est r θ_hat ψ_hat
  let Ψ_est : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →
      EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := fun n ω θ ↦ expectedScoreVec μ ℓ θ + (r n)⁻¹ • ω
  have hℓ_eq : ℓ = quadLogLik sandwichIMat := rfl
  have _ : IsProbabilityMeasure μ := inferInstance
  have hy_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ y) μ :=
    IsGaussian.integrable_id
  obtain ⟨hscore_vec, hscore_psi, hscore_lam, hinfo⟩ :=
    quadLogLik_scores_and_info sandwichIMat_isSymm μ inferInstance hy_int
      integral_id_multivariateGaussian
  have hscore_psi0 : expectedScorePsi μ ℓ ψStar lam₀ = 0 := by
    rw [hℓ_eq, hscore_psi]; ext u; simp [θ₀]
  have hscore_lam0 : expectedScoreLambda μ ℓ ψStar lam₀ = 0 := by
    rw [hℓ_eq, hscore_lam]; ext v; simp [θ₀]
  have hlim : IsScoreLimit μ ℓ Set.univ Set.univ ψStar lam₀ :=
    (isScoreLimit_iff _ _ _ _ _ _).mpr ⟨Set.mem_univ _, Set.mem_univ _, hscore_psi0, hscore_lam0⟩
  have hC2_ball : ∀ᵐ y ∂μ, ∀ θ ∈ Metric.ball θ₀ 1, ContDiffAt ℝ 2 (fun θ' ↦
      ℓ (EuclideanSpace.sumEquivProd θ').1 (EuclideanSpace.sumEquivProd θ').2 y) θ :=
    Eventually.of_forall fun y θ _ ↦ quadLogLik_contDiffAt sandwichIMat y θ
  have hC2₀ := hC2_ball.mono fun _ hy ↦ hy θ₀ (Metric.mem_ball_self zero_lt_one)
  have hy_pl := integrable_crossDeriv_of_contDiffAt hC2₀ fun _ _ ↦ by
    rw [hℓ_eq]; simp_rw [quadLogLik_sndFDeriv sandwichIMat_isSymm]; exact integrable_const _
  let B := ‖-((innerSL ℝ).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) sandwichIMat))‖
  have hΨ_deriv : HasFDerivAt (expectedScoreVec μ ℓ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-i_mat)) θ₀ :=
    hasFDerivAt_expectedScoreVec (b := fun _ ↦ B) zero_lt_one hC2_ball
      (fun θ _ ↦ by
        rw [hℓ_eq]; simp_rw [fun y ↦ (quadLogLik_hasFDerivAt sandwichIMat_isSymm y θ).fderiv]
        exact ((innerSL ℝ).continuous.comp ((Matrix.toEuclideanCLM (𝕜 := ℝ)
          sandwichIMat).continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
      (by
        rw [hℓ_eq]
        simp_rw [fun y ↦ (quadLogLik_hasFDerivAt sandwichIMat_isSymm y
          (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀))).fderiv]
        exact ((innerSL ℝ).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) sandwichIMat)).integrable_comp
          (hy_int.sub (integrable_const _)))
      (by
        rw [hℓ_eq]; simp_rw [quadLogLik_sndFDeriv sandwichIMat_isSymm]
        exact aestronglyMeasurable_const)
      (integrable_const B) (Eventually.of_forall fun y θ _ ↦ by
        rw [hℓ_eq, quadLogLik_sndFDeriv sandwichIMat_isSymm])
  have hi_eq : i_mat = sandwichIMat := hinfo ψStar lam₀
  have hpp_eq : fisherInfoPsiPsi μ ℓ ψStar lam₀ = sandwichIpp := by
    simpa [i_mat, fisherInfoMatrix_def, sandwichIMat] using congrArg Matrix.toBlocks₁₁ hi_eq
  have hll_eq : fisherInfoLamLam μ ℓ ψStar lam₀ = sandwichIll := by
    simpa [i_mat, fisherInfoMatrix_def, sandwichIMat] using congrArg Matrix.toBlocks₂₂ hi_eq
  have horth : IsMOrthogonalAt μ ℓ ψStar lam₀ := fisherInfoPsiLam_eq_zero_iff_isMOrthogonalAt.mp
    (by simpa [i_mat, fisherInfoMatrix_def, sandwichIMat] using congrArg Matrix.toBlocks₁₂ hi_eq)
  have hpp_unit : IsUnit (fisherInfoPsiPsi μ ℓ ψStar lam₀) := hpp_eq ▸ sandwichIpp_isUnit
  have hll_unit : IsUnit (fisherInfoLamLam μ ℓ ψStar lam₀) := hll_eq ▸ sandwichIll_isUnit
  obtain ⟨hs_int, hq_mat_eq⟩ :=
    quadLogLik_trueOuterScoreMatrix sandwichIMat_isSymm sandwichSigma_posSemidef
  have hq11 : q_mat.toBlocks₁₁ = sandwichIpp := by
    change (trueOuterScoreMatrix (multivariateGaussian θ₀ sandwichSigma)
      (quadLogLik sandwichIMat) ψStar lam₀).toBlocks₁₁ = sandwichIpp
    rw [hq_mat_eq, sandwichIMat, sandwichSigma, blockInfo_def, blockInfo_def,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sandwichIpp, sandwichIppInv, Matrix.mul_apply, Fin.sum_univ_two]
  have hi11_inv : i_mat⁻¹.toBlocks₁₁ = sandwichIppInv := by
    rw [hi_eq, sandwichIMat,
      inv_blockInfo_diag_toBlocks₁₁ _ _ sandwichIpp_isUnit sandwichIll_isUnit,
      Matrix.inv_eq_right_inv sandwichIpp_mul_inv]
  have hq_orth : q_mat.toBlocks₁₁ * i_mat⁻¹.toBlocks₁₁ = 1 := by
    rw [hq11, hi11_inv, sandwichIpp_mul_inv]
  have hq_ne_i : q_mat ≠ i_mat := fun h0 ↦ by
    have h22 := congrFun (congrFun h0 (Sum.inr 0)) (Sum.inr 0)
    change (trueOuterScoreMatrix (multivariateGaussian θ₀ sandwichSigma)
      (quadLogLik sandwichIMat) ψStar lam₀) (Sum.inr 0) (Sum.inr 0) = i_mat _ _ at h22
    rw [hq_mat_eq, hi_eq] at h22
    norm_num [sandwichIMat, sandwichSigma, blockInfo_def, sandwichIpp, sandwichIll,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h22
  have hq12_ne : q_mat.toBlocks₁₂ ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    change (trueOuterScoreMatrix (multivariateGaussian θ₀ sandwichSigma)
      (quadLogLik sandwichIMat) ψStar lam₀).toBlocks₁₂ 0 0 = 0 at h00
    rw [hq_mat_eq] at h00
    simp only [sandwichIMat, sandwichSigma, blockInfo_def, Matrix.fromBlocks_multiply,
      Matrix.toBlocks_fromBlocks₁₂] at h00
    norm_num [sandwichIpp, sandwichIppInv, sandwichIll, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have _ : ∀ n, IsProbabilityMeasure (P_est n) := fun _ ↦ inferInstance
  have _ : IsProbabilityMeasure (multivariateGaussian 0 q_mat) := inferInstance
  have _ : IsProbabilityMeasure (multivariateGaussian 0 i_mat⁻¹.toBlocks₁₁) := inferInstance
  let lam_hat : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun n ω ↦ WithLp.toLp 2 fun k ↦ θ_hat n ω (Sum.inr k)
  have hr_pos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr_top : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hθ_hat_eq (n : ℕ) (ω : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :
      EuclideanSpace.sumEquivProd.symm (ψ_hat n ω, lam_hat n ω) = θ_hat n ω := by
    ext a; rcases a with j | k <;> rfl
  have hi_unit : IsUnit i_mat := by
    rw [hi_eq, sandwichIMat, blockInfo_def]
    exact Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨sandwichIpp_isUnit, sandwichIll_isUnit⟩
  have hCLT_hat : TendstoInDistribution (fun n ω ↦ r n • (θ_hat n ω - θ₀)) atTop
      (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) i_mat⁻¹ ω) P_est (multivariateGaussian 0 q_mat) := by
    rw [show (fun n ω ↦ r n • (θ_hat n ω - θ₀)) =
        fun _ ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) i_mat⁻¹ ω from
      funext fun n ↦ funext fun ω ↦ by ext a; simp [θ_hat, smul_smul, (hr_pos n).ne']]
    exact tendstoInDistribution_const
      (Matrix.toEuclideanCLM (𝕜 := ℝ) i_mat⁻¹).continuous.measurable.aemeasurable
  have hθ_cons (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ (P_est n).real
      {ω | ε ≤ ‖EuclideanSpace.sumEquivProd.symm (ψ_hat n ω, lam_hat n ω) - θ₀‖})
      atTop (𝓝 0) := by
    simp_rw [hθ_hat_eq]
    exact tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr_top hCLT_hat hε
  have hΨ_exact (n : ℕ) (ω : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) : Ψ_est n ω (θ_hat n ω) = 0 := by
    dsimp [Ψ_est, θ_hat]
    have hexp : ∀ θ, expectedScoreVec μ ℓ θ =
        Matrix.toEuclideanCLM (𝕜 := ℝ) sandwichIMat (θ₀ - θ) := fun θ ↦ by
      have hp := hscore_vec (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2
      rw [ContinuousLinearEquiv.symm_apply_apply] at hp; exact hp
    rw [hexp, show θ₀ - (θ₀ + (r n)⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) i_mat⁻¹ ω) =
        -((r n)⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) i_mat⁻¹ ω) by abel, map_neg, map_smul, ← hi_eq,
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
        ((Matrix.isUnit_iff_isUnit_det i_mat).mp hi_unit).ne_zero ω, neg_add_cancel]
  have h_emp {S : ℕ → Set (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))} (hS : ∀ n ω, ω ∉ S n) :
      Tendsto (fun n ↦ (P_est n).real (S n)) atTop (𝓝 0) := by
    simp_rw [fun n ↦ Set.eq_empty_of_forall_notMem (hS n), measureReal_empty]
    exact tendsto_const_nhds
  have hZ_approx (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ (P_est n).real
      {ω | ε ≤ ‖r n • Ψ_est n ω (EuclideanSpace.sumEquivProd.symm
        (ψ_hat n ω, lam_hat n ω))‖}) atTop (𝓝 0) :=
    h_emp fun n ω (hge : ε ≤ _) ↦ by
      rw [hθ_hat_eq, hΨ_exact, smul_zero, norm_zero] at hge; exact not_lt_of_ge hge hε
  have hequicont (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ (P_est n).real
      {ω | ε * ((r n)⁻¹ + ‖EuclideanSpace.sumEquivProd.symm (ψ_hat n ω, lam_hat n ω) - θ₀‖) ≤
        ‖(Ψ_est n ω (EuclideanSpace.sumEquivProd.symm (ψ_hat n ω, lam_hat n ω)) -
            expectedScoreVec μ ℓ (EuclideanSpace.sumEquivProd.symm (ψ_hat n ω, lam_hat n ω))) -
          (Ψ_est n ω θ₀ - expectedScoreVec μ ℓ θ₀)‖}) atTop (𝓝 0) :=
    h_emp fun n ω (hge : ε * _ ≤ _) ↦ by
      have h0 : ∀ θ₁ θ₂, (Ψ_est n ω θ₁ - expectedScoreVec μ ℓ θ₁) -
          (Ψ_est n ω θ₂ - expectedScoreVec μ ℓ θ₂) = 0 := fun _ _ ↦ by dsimp [Ψ_est]; abel
      rw [h0, norm_zero] at hge
      exact not_lt_of_ge hge (mul_pos hε (add_pos_of_pos_of_nonneg (inv_pos.mpr (hr_pos n))
        (norm_nonneg _)))
  have hCLT : TendstoInDistribution (fun n ω ↦ r n • Ψ_est n ω θ₀) atTop
      (id : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) P_est
      (multivariateGaussian 0 q_mat) := by
    have h0 : expectedScoreVec μ ℓ θ₀ = 0 :=
      (expectedScoreVec_eq_zero_iff μ ℓ ψStar lam₀).mpr ⟨hscore_psi0, hscore_lam0⟩
    rw [show (fun n ω ↦ r n • Ψ_est n ω θ₀) = fun _ ω ↦ ω from
      funext fun n ↦ funext fun ω ↦ by ext a; simp [Ψ_est, h0, smul_smul, (hr_pos n).ne']]
    exact tendstoInDistribution_const aemeasurable_id
  have hrec := sandwich_asymptotic_normality_of_orthogonal_recovery hlim horth hC2₀ hy_pl hpp_unit
    hll_unit hs_int hq_orth hr_top hΨ_deriv (fun _ ↦ by dsimp [ψ_hat, θ_hat]; fun_prop)
    (fun _ ↦ by dsimp [lam_hat, θ_hat]; fun_prop) hθ_cons hZ_approx hequicont hCLT HasLaw.id
    HasLaw.id
  have hW_orth : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 ((fisherInfoPsiPsi μ ℓ ψStar lam₀)⁻¹ * q_mat.toBlocks₁₁ *
        (fisherInfoPsiPsi μ ℓ ψStar lam₀)⁻¹)) (multivariateGaussian 0 i_mat⁻¹.toBlocks₁₁) := by
    have h1 : (fisherInfoPsiPsi μ ℓ ψStar lam₀)⁻¹ = i_mat⁻¹.toBlocks₁₁ := by
      rw [hpp_eq, hi11_inv, Matrix.inv_eq_right_inv sandwichIpp_mul_inv]
    rw [h1, Matrix.mul_assoc, hq_orth, Matrix.mul_one]; exact HasLaw.id
  have _ := sandwich_asymptotic_normality_of_orthogonal hlim horth hC2₀ hy_pl hpp_unit hll_unit
    hs_int hr_top hΨ_deriv (fun _ ↦ by dsimp [ψ_hat, θ_hat]; fun_prop)
    (fun _ ↦ by dsimp [lam_hat, θ_hat]; fun_prop) hθ_cons hZ_approx hequicont hCLT HasLaw.id hW_orth
  exact ⟨hΨ_deriv, horth, hq_ne_i, hq12_ne, hq_orth, hrec.1, hrec.2⟩

/-! ### 4. `propCoxWong_univ` quadratic witness (`p = Fin 2, q = Fin 2`) -/

private noncomputable def cwIpp : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![1, 4]]
private noncomputable def cwIpl : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
private noncomputable def cwIMat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  blockInfo cwIpp cwIpl cwIplᵀ cwIpp

private lemma cwIMat_isSymm : cwIMat.IsSymm := by
  ext a b; rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [cwIMat, blockInfo_def, cwIpp, cwIpl]

private lemma cwIMat_posDef : cwIMat.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨cwIMat_isSymm, fun x hx ↦ ?_⟩
  have hq : star x ⬝ᵥ cwIMat.mulVec x =
      (x (Sum.inl 0) + x (Sum.inl 1)) ^ 2 + (x (Sum.inl 0) + x (Sum.inr 0)) ^ 2 +
      (x (Sum.inl 0) + x (Sum.inr 1)) ^ 2 + (x (Sum.inr 0) + x (Sum.inr 1)) ^ 2 +
      (x (Sum.inl 1) + x (Sum.inr 1)) ^ 2 + x (Sum.inl 0) ^ 2 + 2 * x (Sum.inl 1) ^ 2 +
      2 * x (Sum.inr 0) ^ 2 + x (Sum.inr 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, cwIMat,
      blockInfo_def, cwIpp, cwIpl]; ring
  rw [hq]
  have hpos : 0 < x (Sum.inl 0) ^ 2 + 2 * x (Sum.inl 1) ^ 2 + 2 * x (Sum.inr 0) ^ 2 +
      x (Sum.inr 1) ^ 2 := by
    by_contra hle; push Not at hle
    have h0 := sq_eq_zero_iff.mp (show x (Sum.inl 0) ^ 2 = 0 by
      nlinarith [sq_nonneg (x (Sum.inl 1)), sq_nonneg (x (Sum.inr 0)), sq_nonneg (x (Sum.inr 1))])
    have h1 := sq_eq_zero_iff.mp (show x (Sum.inl 1) ^ 2 = 0 by
      nlinarith [sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inr 0)), sq_nonneg (x (Sum.inr 1))])
    have h2 := sq_eq_zero_iff.mp (show x (Sum.inr 0) ^ 2 = 0 by
      nlinarith [sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inl 1)), sq_nonneg (x (Sum.inr 1))])
    have h3 := sq_eq_zero_iff.mp (show x (Sum.inr 1) ^ 2 = 0 by
      nlinarith [sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inl 1)), sq_nonneg (x (Sum.inr 0))])
    exact hx (funext fun a ↦ by rcases a with i | i <;> fin_cases i <;> assumption)
  linarith [sq_nonneg (x (Sum.inl 0) + x (Sum.inl 1)), sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0)),
    sq_nonneg (x (Sum.inl 0) + x (Sum.inr 1)), sq_nonneg (x (Sum.inr 0) + x (Sum.inr 1)),
    sq_nonneg (x (Sum.inl 1) + x (Sum.inr 1))]

/-- Concrete `p = Fin 2, q = Fin 2` quadratic model with `i_pl ≠ 0`, `g_ψ ≠ 0`, `g_λ ≠ 0`, and
`i^{ψψ} g_ψ + i^{ψλ} g_λ = 0` for all `lam`, instantiating `propCoxWong_univ` to establish
consistency `ψ₀ = ψStar` for every score limit. -/
theorem propCoxWong_univ_witness :
    let ψStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let lam₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let θ₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)
    let I_mat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := blockInfo
      (Matrix.of ![![4, 1], ![1, 4]]) (Matrix.of ![![1, 1], ![0, 1]])
      (Matrix.of ![![1, 1], ![0, 1]])ᵀ (Matrix.of ![![4, 1], ![1, 4]])
    let μ : Measure (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) := multivariateGaussian θ₀ 1
    let ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → ℝ := fun ψ lam y ↦
      let θ := EuclideanSpace.sumEquivProd.symm (ψ, lam);
      -(1 / 2 : ℝ) * ⟪y - θ, Matrix.toEuclideanCLM (𝕜 := ℝ) I_mat (y - θ)⟫_ℝ
    IsScoreLimit μ ℓ Set.univ Set.univ ψStar lam₀ ∧
      fisherInfoPsiLam μ ℓ ψStar lam₀ ≠ 0 ∧
      (∃ lam : EuclideanSpace ℝ (Fin 2),
        expectedScorePsi μ ℓ ψStar lam ≠ 0 ∧ expectedScoreLambda μ ℓ ψStar lam ≠ 0) ∧
      (∀ lam : EuclideanSpace ℝ (Fin 2),
        (fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₁ *ᵥ
          (fun j ↦ expectedScorePsi μ ℓ ψStar lam (EuclideanSpace.single j 1)) +
        (fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₂ *ᵥ
          (fun k ↦ expectedScoreLambda μ ℓ ψStar lam (EuclideanSpace.single k 1)) = 0) ∧
      (∀ (ψ₀ : EuclideanSpace ℝ (Fin 2)) (lam' : EuclideanSpace ℝ (Fin 2)),
        IsScoreLimit μ ℓ Set.univ Set.univ ψ₀ lam' → ψ₀ = ψStar) := by
  intro ψStar lam₀ θ₀ I_mat μ ℓ
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin 2) (κ := Fin 2)
  have hℓ_eq : ℓ = quadLogLik cwIMat := rfl
  have _ : IsProbabilityMeasure μ := inferInstance
  have hy_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ y) μ :=
    IsGaussian.integrable_id
  have hy_mean : ∫ y, y ∂μ = θ₀ := integral_id_multivariateGaussian
  obtain ⟨hscore_vec, hscore_psi, hscore_lam, hinfo⟩ :=
    quadLogLik_scores_and_info cwIMat_isSymm μ inferInstance hy_int hy_mean
  have hstrict : StrictConcaveOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ∫ y, ℓ x.1 x.2 y ∂μ) :=
    quadLogLik_strictConcaveOn cwIMat_isSymm cwIMat_posDef μ inferInstance hy_int hy_mean
      (fun θ ↦ integrable_quadForm_gaussian cwIMat θ₀ θ 1)
  have hlim_star : IsScoreLimit μ ℓ Set.univ Set.univ ψStar lam₀ :=
    (isScoreLimit_iff _ _ _ _ _ _).mpr ⟨Set.mem_univ _, Set.mem_univ _,
      by rw [hℓ_eq, hscore_psi]; ext u; simp [θ₀],
      by rw [hℓ_eq, hscore_lam]; ext v; simp [θ₀]⟩
  have hpl_ne : fisherInfoPsiLam μ ℓ ψStar lam₀ ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    have hi : fisherInfoPsiLam μ ℓ ψStar lam₀ = cwIpl := by
      rw [hℓ_eq]; simpa [fisherInfoMatrix_def, cwIMat] using congrArg Matrix.toBlocks₁₂
        (hinfo ψStar lam₀)
    rw [hi] at h00; norm_num [cwIpl] at h00
  have hnonzero_scores : ∃ lam : EuclideanSpace ℝ (Fin 2),
      expectedScorePsi μ ℓ ψStar lam ≠ 0 ∧ expectedScoreLambda μ ℓ ψStar lam ≠ 0 := by
    refine ⟨0, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hv := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single 0 1)) h0
      rw [hℓ_eq, hscore_psi] at hv
      have hin : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) cwIMat (θ₀ - e.symm (ψStar, 0)),
          e.symm (EuclideanSpace.single 0 1, 0)⟫_ℝ = 0 := hv
      rw [sumEquivProd_symm_single_inl, real_inner_comm] at hin
      simp only [PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, Sum.inl.injEq, ↓reduceIte,
        reduceCtorEq, one_ne_zero, RCLike.inner_apply, conj_trivial,
        Matrix.toEuclideanCLM_apply_apply, PiLp.sub_apply, θ₀, ψStar, lam₀, cwIMat, cwIpp, cwIpl,
        blockInfo_def, e] at hin
      norm_num at hin
    · have hv := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single 0 1)) h0
      rw [hℓ_eq, hscore_lam] at hv
      have hin : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) cwIMat (θ₀ - e.symm (ψStar, 0)),
          e.symm (0, EuclideanSpace.single 0 1)⟫_ℝ = 0 := hv
      rw [sumEquivProd_symm_single_inr, real_inner_comm] at hin
      simp only [PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, Sum.inr.injEq, ↓reduceIte,
        reduceCtorEq, one_ne_zero, RCLike.inner_apply, conj_trivial,
        Matrix.toEuclideanCLM_apply_apply, PiLp.sub_apply, θ₀, ψStar, lam₀, cwIMat, cwIpp, cwIpl,
        blockInfo_def, e] at hin
      norm_num at hin
  have hinv₁₁ (lam : EuclideanSpace ℝ (Fin 2)) :
      IsUnit ((fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₁) := by
    rw [hℓ_eq, hinfo]; exact (cwIMat_posDef.inv.submatrix Sum.inl_injective).isUnit
  have hcox (lam : EuclideanSpace ℝ (Fin 2)) :
      (fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₁ *ᵥ
        (fun j ↦ expectedScorePsi μ ℓ ψStar lam (EuclideanSpace.single j 1)) +
      (fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₂ *ᵥ
        (fun k ↦ expectedScoreLambda μ ℓ ψStar lam (EuclideanSpace.single k 1)) = 0 := by
    rw [hℓ_eq, hinfo,
      show (fun j ↦ expectedScorePsi μ (quadLogLik cwIMat) ψStar lam (EuclideanSpace.single j 1)) =
        fun j ↦ expectedScoreVec μ (quadLogLik cwIMat) (e.symm (ψStar, lam)) (Sum.inl j) from
        funext fun j ↦ by rw [expectedScoreVec_apply_inl, e.apply_symm_apply],
      show (fun k ↦ expectedScoreLambda μ (quadLogLik cwIMat) ψStar lam
          (EuclideanSpace.single k 1)) =
        fun k ↦ expectedScoreVec μ (quadLogLik cwIMat) (e.symm (ψStar, lam)) (Sum.inr k) from
        funext fun k ↦ by rw [expectedScoreVec_apply_inr, e.apply_symm_apply], hscore_vec]
    let v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := θ₀ - e.symm (ψStar, lam)
    have hmul_eq : cwIMat⁻¹ *ᵥ ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) cwIMat v) = v := by
      change cwIMat⁻¹ *ᵥ (cwIMat *ᵥ v.ofLp) = v.ofLp; rw [Matrix.mulVec_mulVec]
      cases cwIMat_posDef.isUnit.nonempty_invertible
      rw [← Matrix.invOf_eq_nonsing_inv, invOf_mul_self, Matrix.one_mulVec]
    have hsplit : (Matrix.toEuclideanCLM (𝕜 := ℝ) cwIMat v).ofLp = Sum.elim
        (fun j ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) cwIMat v) (Sum.inl j))
        (fun k ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) cwIMat v) (Sum.inr k)) :=
      funext fun a ↦ by rcases a with j | k <;> rfl
    ext j; have hj := congrFun hmul_eq (Sum.inl j)
    rw [show v (Sum.inl j) = 0 by simp [v, θ₀, e]] at hj
    change _ = (0 : ℝ); rw [← hj]
    conv_rhs => rw [← Matrix.fromBlocks_toBlocks cwIMat⁻¹, hsplit, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl]; rfl
  refine ⟨hlim_star, hpl_ne, hnonzero_scores, hcox, fun ψ₀ lam' hlim₀ ↦ ?_⟩
  exact propCoxWong_univ hstrict hlim₀
    (quadLogLik_expected_hasFDerivAt cwIMat_isSymm μ inferInstance hy_int hy_mean
      (fun θ ↦ integrable_quadForm_gaussian cwIMat θ₀ θ 1) ψ₀ lam')
    (fun lam ↦ quadLogLik_expected_hasFDerivAt cwIMat_isSymm μ inferInstance hy_int hy_mean
      (fun θ ↦ integrable_quadForm_gaussian cwIMat θ₀ θ 1) ψStar lam) hinv₁₁ hcox

/-! ### 5. Second-nuisance consistency witness (`propConsistency_second_nuisance`) -/

private noncomputable def secNuis1D (u v w : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * u ^ 2 - (1 / 2 : ℝ) * v ^ 2 - (1 / 2 : ℝ) * w ^ 2 + u ^ 2 * (v + w) / 4

private noncomputable def secNuis3 (ψStar lam₀ nu₀ ψ lam nu y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 2 : ℝ) * ‖y - ψ‖ ^ 2 - (1 / 2 : ℝ) * ‖lam - lam₀‖ ^ 2 -
    (1 / 2 : ℝ) * ‖nu - nu₀‖ ^ 2 +
    (ψ 0 - ψStar 0) ^ 2 * ((lam 0 - lam₀ 0) + (nu 0 - nu₀ 0)) / 4

private lemma secNuis1D_gap {u₁ u₂ v₁ v₂ w₁ w₂ a b : ℝ}
    (hu₁ : |u₁| < 1 / 2) (hu₂ : |u₂| < 1 / 2) (hv₁ : |v₁| < 1 / 2) (hv₂ : |v₂| < 1 / 2)
    (hw₁ : |w₁| < 1 / 2) (hw₂ : |w₂| < 1 / 2) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    0 ≤ secNuis1D (a * u₁ + b * u₂) (a * v₁ + b * v₂) (a * w₁ + b * w₂) -
        (a * secNuis1D u₁ v₁ w₁ + b * secNuis1D u₂ v₂ w₂) ∧
      ((u₁ ≠ u₂ ∨ v₁ ≠ v₂ ∨ w₁ ≠ w₂) →
        a * secNuis1D u₁ v₁ w₁ + b * secNuis1D u₂ v₂ w₂ <
          secNuis1D (a * u₁ + b * u₂) (a * v₁ + b * v₂) (a * w₁ + b * w₂)) := by
  set um := a * u₁ + b * u₂; set du := u₁ - u₂; set dv := v₁ - v₂; set dw := w₁ - w₂
  have hid : 4 * (secNuis1D um (a * v₁ + b * v₂) (a * w₁ + b * w₂) -
      (a * secNuis1D u₁ v₁ w₁ + b * secNuis1D u₂ v₂ w₂)) =
      a * b * (2 * (dv - um * du / 2) ^ 2 + 2 * (dw - um * du / 2) ^ 2 +
        (2 - um ^ 2 - (b * v₁ + a * v₂ + b * w₁ + a * w₂)) * du ^ 2) := by
    have ha' : a = 1 - b := eq_sub_of_add_eq hab; subst ha'; simp only [secNuis1D, um, du, dv, dw]
    ring
  have hum : um ^ 2 < 1 / 4 := by
    have h1 : |um| < 1 / 2 := (abs_add_le _ _).trans_lt (by
      rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]; nlinarith [abs_nonneg u₁, abs_nonneg u₂])
    nlinarith [abs_lt.mp h1]
  have hlin : b * v₁ + a * v₂ + b * w₁ + a * w₂ < 1 := by
    nlinarith [(abs_lt.mp hv₁).2, (abs_lt.mp hv₂).2, (abs_lt.mp hw₁).2, (abs_lt.mp hw₂).2]
  have hcoef : 0 < 2 - um ^ 2 - (b * v₁ + a * v₂ + b * w₁ + a * w₂) := by linarith
  have hnn : 0 ≤ a * b * (2 * (dv - um * du / 2) ^ 2 + 2 * (dw - um * du / 2) ^ 2 +
      (2 - um ^ 2 - (b * v₁ + a * v₂ + b * w₁ + a * w₂)) * du ^ 2) := by positivity
  refine ⟨by linarith, fun hne ↦ ?_⟩
  have hpos : 0 < 2 * (dv - um * du / 2) ^ 2 + 2 * (dw - um * du / 2) ^ 2 +
      (2 - um ^ 2 - (b * v₁ + a * v₂ + b * w₁ + a * w₂)) * du ^ 2 := by
    by_cases hdu : du = 0
    · have hdwv : dv ≠ 0 ∨ dw ≠ 0 := by
        rcases hne with hu | hv | hw
        · exact False.elim (hu (sub_eq_zero.mp hdu))
        · exact Or.inl (sub_ne_zero.mpr hv)
        · exact Or.inr (sub_ne_zero.mpr hw)
      rw [hdu]; norm_num; rcases hdwv with h | h <;> positivity
    · have h3 : 0 < (2 - um ^ 2 - (b * v₁ + a * v₂ + b * w₁ + a * w₂)) * du ^ 2 :=
        mul_pos hcoef (sq_pos_of_ne_zero hdu)
      linarith [sq_nonneg (dv - um * du / 2), sq_nonneg (dw - um * du / 2)]
  have hprod : 0 < a * b * (2 * (dv - um * du / 2) ^ 2 + 2 * (dw - um * du / 2) ^ 2 +
      (2 - um ^ 2 - (b * v₁ + a * v₂ + b * w₁ + a * w₂)) * du ^ 2) := mul_pos (mul_pos ha hb) hpos
  linarith

private lemma secNuis3_integral (ψStar lam₀ nu₀ ψ lam nu : EuclideanSpace ℝ (Fin 2)) :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian ψStar 1
    let C : ℝ := -(1 / 2 : ℝ) * ∫ y, ‖y - ψStar‖ ^ 2 ∂μ
    (∫ y, secNuis3 ψStar lam₀ nu₀ ψ lam nu y ∂μ) =
      -(1 / 2 : ℝ) * ‖ψ - ψStar‖ ^ 2 - (1 / 2 : ℝ) * ‖lam - lam₀‖ ^ 2 -
        (1 / 2 : ℝ) * ‖nu - nu₀‖ ^ 2 +
        (ψ 0 - ψStar 0) ^ 2 * ((lam 0 - lam₀ 0) + (nu 0 - nu₀ 0)) / 4 + C := by
  intro μ C
  have _ : IsProbabilityMeasure μ := inferInstance
  have hy_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ y) μ := IsGaussian.integrable_id
  have hy_sq : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - ψStar‖ ^ 2) μ := by
    simpa using (IsGaussian.memLp_two_id.sub (memLp_const ψStar)).integrable_norm_rpow
      (by norm_num) (by norm_num)
  have hmean : ∫ y, y ∂μ = ψStar := integral_id_multivariateGaussian
  have hsub : Integrable (fun y ↦ y - ψStar) μ := hy_int.sub (integrable_const ψStar)
  have hi2 : Integrable (fun y ↦ 2 * ⟪y - ψStar, ψStar - ψ⟫_ℝ) μ :=
    (((innerSL ℝ (ψStar - ψ)).integrable_comp hsub).congr (Eventually.of_forall fun y ↦ by
      simp only [innerSL_apply_apply]; exact real_inner_comm _ _)).const_mul 2
  have h2z : ∫ y, 2 * ⟪y - ψStar, ψStar - ψ⟫_ℝ ∂μ = 0 := by
    rw [integral_const_mul, show (fun y ↦ ⟪y - ψStar, ψStar - ψ⟫_ℝ) =
        fun y ↦ innerSL ℝ (ψStar - ψ) (y - ψStar) from funext fun y ↦ by
          simp only [innerSL_apply_apply]; exact real_inner_comm _ _,
      (innerSL ℝ (ψStar - ψ)).integral_comp_comm hsub,
      show ∫ y, (y - ψStar) ∂μ = 0 from by
        rw [integral_sub hy_int (integrable_const ψStar), hmean, integral_const]; simp]; simp
  have hE1 : (∫ y, -(1 / 2 : ℝ) * ‖y - ψ‖ ^ 2 ∂μ) = -(1 / 2 : ℝ) * ‖ψStar - ψ‖ ^ 2 + C := by
    have heq : (fun y ↦ -(1 / 2 : ℝ) * ‖y - ψ‖ ^ 2) = fun y ↦ -(1 / 2 : ℝ) *
        (‖y - ψStar‖ ^ 2 + 2 * ⟪y - ψStar, ψStar - ψ⟫_ℝ + ‖ψStar - ψ‖ ^ 2) := funext fun y ↦ by
      rw [show y - ψ = (y - ψStar) + (ψStar - ψ) by abel, norm_add_sq_real]
    rw [heq, integral_const_mul]
    erw [integral_add (hy_sq.add hi2) (integrable_const _), integral_add hy_sq hi2, h2z,
      integral_const]; dsimp only [C]; simp [mul_add]; ring
  have hint1 : Integrable (fun y ↦ -(1 / 2 : ℝ) * ‖y - ψ‖ ^ 2) μ := by
    simpa using ((IsGaussian.memLp_two_id.sub (memLp_const ψ)).integrable_norm_rpow
      (by norm_num) (by norm_num)).const_mul (-(1 / 2 : ℝ))
  change (∫ y, (-(1 / 2 : ℝ) * ‖y - ψ‖ ^ 2 - (1 / 2 : ℝ) * ‖lam - lam₀‖ ^ 2 -
      (1 / 2 : ℝ) * ‖nu - nu₀‖ ^ 2) +
    (ψ 0 - ψStar 0) ^ 2 * ((lam 0 - lam₀ 0) + (nu 0 - nu₀ 0)) / 4 ∂μ) = _
  erw [integral_add ((hint1.sub (integrable_const _)).sub (integrable_const _))
    (integrable_const _), integral_sub (hint1.sub (integrable_const _)) (integrable_const _),
    integral_sub hint1 (integrable_const _), integral_const, integral_const, integral_const, hE1,
    norm_sub_rev ψStar ψ]; simp; ring

private lemma secNuis3_hasFDerivAt_psi (ψStar lam₀ nu₀ ψ lam nu y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun ψ' ↦ secNuis3 ψStar lam₀ nu₀ ψ' lam nu y)
      (innerSL ℝ (y - ψ) +
        (2 * (ψ 0 - ψStar 0) * ((lam 0 - lam₀ 0) + (nu 0 - nu₀ 0)) / 4) • coordCLM 0) ψ := by
  have hsub : HasFDerivAt (fun ψ' : EuclideanSpace ℝ (Fin 2) ↦ y - ψ')
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ψ :=
    ((hasFDerivAt_const y ψ).fun_sub (hasFDerivAt_id (𝕜 := ℝ) ψ)).congr_fderiv (by ext v; simp)
  have hn : HasFDerivAt (fun ψ' : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * ‖y - ψ'‖ ^ 2)
      (innerSL ℝ (y - ψ)) ψ := (hsub.norm_sq.const_mul (-(1 / 2 : ℝ))).congr_fderiv (by
    ext v; simp [innerSL_apply_apply])
  have hc : HasFDerivAt (fun ψ' : EuclideanSpace ℝ (Fin 2) ↦
        (ψ' 0 - ψStar 0) ^ 2 * ((lam 0 - lam₀ 0) + (nu 0 - nu₀ 0)) / 4)
      ((2 * (ψ 0 - ψStar 0) * ((lam 0 - lam₀ 0) + (nu 0 - nu₀ 0)) / 4) • coordCLM 0) ψ :=
    (((((coordCLM (0 : Fin 2)).hasFDerivAt (x := ψ).sub_const _).pow 2).mul_const _).mul_const
      (4⁻¹ : ℝ)).congr_fderiv (by ext v; simp [coordCLM_apply]; ring)
  exact ((hn.sub_const _).sub_const _).add hc

private lemma secNuis3_strictConcaveOn (ψStar lam₀ nu₀ : EuclideanSpace ℝ (Fin 2)) :
    StrictConcaveOn ℝ
      (Metric.ball ψStar (1 / 2) ×ˢ (Metric.ball lam₀ (1 / 2) ×ˢ Metric.ball nu₀ (1 / 2)))
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ∫ y, secNuis3 ψStar lam₀ nu₀ p.1 p.2.1 p.2.2 y ∂(multivariateGaussian ψStar 1)) := by
  refine ⟨(convex_ball _ _).prod ((convex_ball _ _).prod (convex_ball _ _)),
    fun p₁ hp₁ p₂ hp₂ hp a b ha hb hab ↦ ?_⟩
  simp_rw [secNuis3_integral, smul_eq_mul]
  let C : ℝ := -(1 / 2 : ℝ) * ∫ y, ‖y - ψStar‖ ^ 2 ∂(multivariateGaussian ψStar 1)
  have hbd {x c : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball c (1 / 2)) (i : Fin 2) :
      |x i - c i| < 1 / 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x - c) i) : |x i - c i| ≤ ‖x - c‖).trans_lt
      (mem_ball_iff_norm.mp hx)
  have hnorm_sum (ψ lam nu : EuclideanSpace ℝ (Fin 2)) :
      -(1 / 2 : ℝ) * ‖ψ - ψStar‖ ^ 2 - (1 / 2 : ℝ) * ‖lam - lam₀‖ ^ 2 -
        (1 / 2 : ℝ) * ‖nu - nu₀‖ ^ 2 +
        (ψ 0 - ψStar 0) ^ 2 * ((lam 0 - lam₀ 0) + (nu 0 - nu₀ 0)) / 4 =
      secNuis1D (ψ 0 - ψStar 0) (lam 0 - lam₀ 0) (nu 0 - nu₀ 0) +
        (-(1 / 2 : ℝ) * (ψ 1 - ψStar 1) ^ 2 - (1 / 2 : ℝ) * (lam 1 - lam₀ 1) ^ 2 -
          (1 / 2 : ℝ) * (nu 1 - nu₀ 1) ^ 2) := by
    have hs (v c : EuclideanSpace ℝ (Fin 2)) : ‖v - c‖ ^ 2 = (v 0 - c 0) ^ 2 + (v 1 - c 1) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq (v - c)
    rw [hs ψ ψStar, hs lam lam₀, hs nu nu₀]; simp only [secNuis1D]; ring
  have hc_lin {x₁ x₂ c : EuclideanSpace ℝ (Fin 2)} (i : Fin 2) :
      (a * x₁ i + b * x₂ i) - c i = a * (x₁ i - c i) + b * (x₂ i - c i) := by
    have ha' : a = 1 - b := eq_sub_of_add_eq hab; subst ha'; ring
  have hcoord1 (v₁ v₂ c : EuclideanSpace ℝ (Fin 2)) :
      -(1 / 2 : ℝ) * (a * (v₁ 1 - c 1) + b * (v₂ 1 - c 1)) ^ 2 -
        (a * (-(1 / 2 : ℝ) * (v₁ 1 - c 1) ^ 2) + b * (-(1 / 2 : ℝ) * (v₂ 1 - c 1) ^ 2)) =
        (1 / 2 : ℝ) * a * b * (v₁ 1 - v₂ 1) ^ 2 := by
    have ha' : a = 1 - b := eq_sub_of_add_eq hab; subst ha'; ring
  obtain ⟨h0_nn, h0_pos⟩ := secNuis1D_gap (hbd hp₁.1 0) (hbd hp₂.1 0) (hbd hp₁.2.1 0)
    (hbd hp₂.2.1 0) (hbd hp₁.2.2 0) (hbd hp₂.2.2 0) ha hb hab
  have hh1 := hcoord1 p₁.1 p₂.1 ψStar; have hh2 := hcoord1 p₁.2.1 p₂.2.1 lam₀
  have hh3 := hcoord1 p₁.2.2 p₂.2.2 nu₀
  have h1_nn : 0 ≤ (1 / 2 : ℝ) * a * b * ((p₁.1 1 - p₂.1 1) ^ 2 + (p₁.2.1 1 - p₂.2.1 1) ^ 2 +
      (p₁.2.2 1 - p₂.2.2 1) ^ 2) := by positivity
  have hC : a * C + b * C = C := by rw [← add_mul, hab, one_mul]
  have hstrict_sum : 0 < (secNuis1D (a * (p₁.1 0 - ψStar 0) + b * (p₂.1 0 - ψStar 0))
        (a * (p₁.2.1 0 - lam₀ 0) + b * (p₂.2.1 0 - lam₀ 0))
        (a * (p₁.2.2 0 - nu₀ 0) + b * (p₂.2.2 0 - nu₀ 0)) -
      (a * secNuis1D (p₁.1 0 - ψStar 0) (p₁.2.1 0 - lam₀ 0) (p₁.2.2 0 - nu₀ 0) +
        b * secNuis1D (p₂.1 0 - ψStar 0) (p₂.2.1 0 - lam₀ 0) (p₂.2.2 0 - nu₀ 0))) +
      (1 / 2 : ℝ) * a * b * ((p₁.1 1 - p₂.1 1) ^ 2 + (p₁.2.1 1 - p₂.2.1 1) ^ 2 +
        (p₁.2.2 1 - p₂.2.2 1) ^ 2) := by
    by_cases h0 : (p₁.1 0 - ψStar 0 ≠ p₂.1 0 - ψStar 0 ∨
        p₁.2.1 0 - lam₀ 0 ≠ p₂.2.1 0 - lam₀ 0 ∨ p₁.2.2 0 - nu₀ 0 ≠ p₂.2.2 0 - nu₀ 0)
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (h0_pos h0)) h1_nn
    · push Not at h0
      have h1_ne : p₁.1 1 ≠ p₂.1 1 ∨ p₁.2.1 1 ≠ p₂.2.1 1 ∨ p₁.2.2 1 ≠ p₂.2.2 1 := by
        by_contra hall; push Not at hall; apply hp; ext i
        · fin_cases i <;> [exact sub_left_inj.mp h0.1; exact hall.1]
        · fin_cases i <;> [exact sub_left_inj.mp h0.2.1; exact hall.2.1]
        · fin_cases i <;> [exact sub_left_inj.mp h0.2.2; exact hall.2.2]
      have h1_pos : 0 < (1 / 2 : ℝ) * a * b * ((p₁.1 1 - p₂.1 1) ^ 2 +
          (p₁.2.1 1 - p₂.2.1 1) ^ 2 + (p₁.2.2 1 - p₂.2.2 1) ^ 2) := by
        rcases h1_ne with h | h | h <;> positivity
      exact add_pos_of_nonneg_of_pos h0_nn h1_pos
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  rw [hnorm_sum, hnorm_sum, hnorm_sum]
  change _ < secNuis1D ((a • p₁.1 + b • p₂.1) 0 - ψStar 0) _ _ + _ + C
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc_lin]
  dsimp only [C] at hC ⊢; linarith

/-- Concrete `Fin 2 × Fin 2 × Fin 2` joint witness instantiating `propConsistency_second_nuisance`
without a parameter cut (`¬ HasParameterCut`): `ψStar ⊥_m Λ` and `ψStar ⊥_m 𝒩` hold locally at
`ψStar`, yielding consistency `ψ₀ = ψStar` iff `expectedScorePsi` vanishes uniformly on `Λ ×ˢ 𝒩`. -/
theorem propConsistency_second_nuisance_witness :
    let ψStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let lam₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let nu₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 3]
    let Ψ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball ψStar (1 / 2)
    let Λ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball lam₀ (1 / 2)
    let 𝒩 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball nu₀ (1 / 2)
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian ψStar 1
    let ℓ₃ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun ψ lam nu y ↦
      -(1 / 2 : ℝ) * ‖y - ψ‖ ^ 2 - (1 / 2 : ℝ) * ‖lam - lam₀‖ ^ 2 -
        (1 / 2 : ℝ) * ‖nu - nu₀‖ ^ 2 +
        (ψ 0 - ψStar 0) ^ 2 * ((lam 0 - lam₀ 0) + (nu 0 - nu₀ 0)) / 4
    ¬ HasParameterCut (fun ψ (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) y ↦
        ℓ₃ ψ p.1 p.2 y) Ψ (Λ ×ˢ 𝒩) ∧
      IsScoreLimit μ (fun ψ p y ↦ ℓ₃ ψ p.1 p.2 y) Ψ (Λ ×ˢ 𝒩) ψStar (lam₀, nu₀) ∧
      IsLocalMOrthogonalPsi μ (fun ψ lam y ↦ ℓ₃ ψ lam nu₀ y) ψStar Λ ∧
      (∀ lam ∈ Λ, IsLocalMOrthogonalPsi μ (fun ψ nu y ↦ ℓ₃ ψ lam nu y) ψStar 𝒩) ∧
      (∀ ψ₀ : EuclideanSpace ℝ (Fin 2),
        IsScoreLimit μ (fun ψ p y ↦ ℓ₃ ψ p.1 p.2 y) Ψ (Λ ×ˢ 𝒩) ψ₀ (lam₀, nu₀) →
        (ψ₀ = ψStar ↔ ∀ lam ∈ Λ, ∀ nu ∈ 𝒩,
          expectedScorePsi μ (fun ψ p y ↦ ℓ₃ ψ p.1 p.2 y) ψStar (lam, nu) = 0)) := by
  intro ψStar lam₀ nu₀ Ψ Λ 𝒩 μ ℓ₃
  have _ : IsProbabilityMeasure μ := inferInstance
  have hy_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ y) μ := IsGaussian.integrable_id
  have hmean : ∫ y, y ∂μ = ψStar := integral_id_multivariateGaussian
  have hfd (ψ lam nu y : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (fun ψ' ↦ ℓ₃ ψ' lam nu y)
        (innerSL ℝ (y - ψ) +
          (2 * (ψ 0 - ψStar 0) * ((lam 0 - lam₀ 0) + (nu 0 - nu₀ 0)) / 4) • coordCLM 0) ψ :=
    secNuis3_hasFDerivAt_psi ψStar lam₀ nu₀ ψ lam nu y
  have hscore_psi (ψ lam nu : EuclideanSpace ℝ (Fin 2)) :
      ∫ y, fderiv ℝ (fun ψ' ↦ ℓ₃ ψ' lam nu y) ψ ∂μ =
        innerSL ℝ (ψStar - ψ) +
          (2 * (ψ 0 - ψStar 0) * ((lam 0 - lam₀ 0) + (nu 0 - nu₀ 0)) / 4) • coordCLM 0 := by
    simp_rw [fun y ↦ (hfd ψ lam nu y).fderiv]
    have hsub : Integrable (fun y ↦ y - ψ) μ := hy_int.sub (integrable_const ψ)
    have hint1 : Integrable (fun y ↦ innerSL ℝ (y - ψ)) μ :=
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))).integrable_comp hsub
    have hI : ∫ y, innerSL ℝ (y - ψ) ∂μ = innerSL ℝ (ψStar - ψ) := by
      rw [(innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))).integral_comp_comm hsub,
        show ∫ y, (y - ψ) ∂μ = ψStar - ψ from by
          rw [integral_sub hy_int (integrable_const ψ), hmean, integral_const]; simp]
    erw [integral_add hint1 (integrable_const _), hI, integral_const]; simp
  have hscore_psi_star (lam nu : EuclideanSpace ℝ (Fin 2)) :
      ∫ y, fderiv ℝ (fun ψ' ↦ ℓ₃ ψ' lam nu y) ψStar ∂μ = 0 := by rw [hscore_psi]; simp
  have hscore_lam_star : expectedScoreLambda μ (fun ψ p y ↦ ℓ₃ ψ p.1 p.2 y) ψStar
      (lam₀, nu₀) = 0 := by
    rw [expectedScoreLambda_def]
    have hf0 (y : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) ↦ ℓ₃ ψStar p.1 p.2 y) (lam₀, nu₀) = 0 := by
      have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
        (F := EuclideanSpace ℝ (Fin 2)) (p := (lam₀, nu₀))).sub_const lam₀).norm_sq
      have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
        (F := EuclideanSpace ℝ (Fin 2)) (p := (lam₀, nu₀))).sub_const nu₀).norm_sq
      have htot := (((hasFDerivAt_const (-(1 / 2 : ℝ) * ‖y - ψStar‖ ^ 2) (lam₀, nu₀)).sub
        (h1.const_mul (1 / 2 : ℝ))).sub (h2.const_mul (1 / 2 : ℝ))).add_const (0 : ℝ)
      exact (htot.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
        simp [ℓ₃])).fderiv.trans (by apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp)
    simp_rw [hf0, integral_zero]
  have hlim_star : IsScoreLimit μ (fun ψ p y ↦ ℓ₃ ψ p.1 p.2 y) Ψ (Λ ×ˢ 𝒩) ψStar (lam₀, nu₀) :=
    (isScoreLimit_iff _ _ _ _ _ _).mpr ⟨Metric.mem_ball_self (by norm_num),
      ⟨Metric.mem_ball_self (by norm_num), Metric.mem_ball_self (by norm_num)⟩,
      by rw [expectedScorePsi_def]; exact hscore_psi_star lam₀ nu₀, hscore_lam_star⟩
  have horth_lam : IsLocalMOrthogonalPsi μ (fun ψ lam y ↦ ℓ₃ ψ lam nu₀ y) ψStar Λ := by
    rw [isLocalMOrthogonalPsi_iff]; intro lam _; rw [isMOrthogonalAt_iff, expectedCrossDeriv_def]
    simp_rw [fun y ↦ show (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ₃ ψ' lam' nu₀ y) ψStar) =
        fun _ ↦ innerSL ℝ (y - ψStar) from funext fun lam' ↦ by
      rw [(hfd ψStar lam' nu₀ y).fderiv]; simp, fderiv_const_apply, integral_zero]
  have horth_nu : ∀ lam ∈ Λ, IsLocalMOrthogonalPsi μ (fun ψ nu y ↦ ℓ₃ ψ lam nu y) ψStar 𝒩 := by
    intro lam _; rw [isLocalMOrthogonalPsi_iff]; intro nu _
    rw [isMOrthogonalAt_iff, expectedCrossDeriv_def]
    simp_rw [fun y ↦ show (fun nu' ↦ fderiv ℝ (fun ψ' ↦ ℓ₃ ψ' lam nu' y) ψStar) =
        fun _ ↦ innerSL ℝ (y - ψStar) from funext fun nu' ↦ by
      rw [(hfd ψStar lam nu' y).fderiv]; simp, fderiv_const_apply, integral_zero]
  have hnot_cut : ¬ HasParameterCut (fun ψ (p : EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2)) y ↦ ℓ₃ ψ p.1 p.2 y) Ψ (Λ ×ˢ 𝒩) := by
    rw [hasParameterCut_iff]; intro hcut
    let ψ₁ : EuclideanSpace ℝ (Fin 2) := ψStar + (1 / 4 : ℝ) • EuclideanSpace.single 0 1
    have hψ₁ : ψ₁ ∈ Ψ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖ψ₁ - ψStar‖ ^ 2 = (1 / 16 : ℝ) := by
        have h := EuclideanSpace.norm_sq_eq (ψ₁ - ψStar)
        simp only [ψ₁, add_sub_cancel_left, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
          PiLp.single_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one,
          mul_zero, Real.norm_eq_abs, sq_abs] at h
        norm_num at h; simpa [ψ₁] using h
      nlinarith [norm_nonneg (ψ₁ - ψStar)]
    have h0 := hcut ψ₁ hψ₁ (lam₀, nu₀)
      ⟨Metric.mem_ball_self (by norm_num), Metric.mem_ball_self (by norm_num)⟩ 0
    have hderiv_p : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ (fun ψ' ↦ ℓ₃ ψ' p.1 p.2 0) ψ₁)
        (((1 / 8 : ℝ) • ((coordCLM (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _) +
          (coordCLM (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ _ _))).smulRight
          (coordCLM (0 : Fin 2))) (lam₀, nu₀) := by
      have hψ₁_0 : 2 * (ψ₁ 0 - ψStar 0) / 4 = 1 / 8 := by simp [ψ₁, EuclideanSpace.single]; norm_num
      have h1 := ((coordCLM (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt (x := (lam₀, nu₀)) |>.sub_const (lam₀ 0)
      have h2 := ((coordCLM (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt (x := (lam₀, nu₀)) |>.sub_const (nu₀ 0)
      have htot := ((hasFDerivAt_const (innerSL ℝ (0 - ψ₁)) (lam₀, nu₀)).add
        (((h1.add h2).const_mul (1 / 8 : ℝ)).smul_const (coordCLM (0 : Fin 2)))).congr_fderiv
        (zero_add _)
      simp_rw [fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (hfd ψ₁ p.1 p.2 0).fderiv]
      refine htot.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
      ext w
      simp only [Pi.add_apply, add_apply, FunLike.coe_smul]
      rw [show 2 * (ψ₁ 0 - ψStar 0) * (p.1 0 - lam₀ 0 + (p.2 0 - nu₀ 0)) / 4 =
          (2 * (ψ₁ 0 - ψStar 0) / 4) * (p.1 0 - lam₀ 0 + (p.2 0 - nu₀ 0)) by ring, hψ₁_0]
      simp [coordCLM_apply]
    rw [hderiv_p.fderiv] at h0
    have hev := congrArg (fun L : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ↦
      L (EuclideanSpace.single 0 1, 0) (EuclideanSpace.single 0 1)) h0
    simp [coordCLM_apply, EuclideanSpace.single] at hev
  have hderiv_at (ψ : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (fun ψ' ↦ ∫ y, ℓ₃ ψ' lam₀ nu₀ y ∂μ)
        (expectedScorePsi μ (fun ψ'' p y ↦ ℓ₃ ψ'' p.1 p.2 y) ψ (lam₀, nu₀)) ψ := by
    let C : ℝ := -(1 / 2 : ℝ) * ∫ y, ‖y - ψStar‖ ^ 2 ∂(multivariateGaussian ψStar 1)
    rw [show (fun ψ' ↦ ∫ y, ℓ₃ ψ' lam₀ nu₀ y ∂μ) =
        fun ψ' ↦ -(1 / 2 : ℝ) * ‖ψ' - ψStar‖ ^ 2 + C from funext fun ψ' ↦ by
      change ∫ y, secNuis3 ψStar lam₀ nu₀ ψ' lam₀ nu₀ y ∂(multivariateGaussian ψStar 1) = _
      rw [secNuis3_integral]; simp [C]]
    rw [expectedScorePsi_def]
    change HasFDerivAt (fun ψ' ↦ -(1 / 2 : ℝ) * ‖ψ' - ψStar‖ ^ 2 + C)
      (∫ y, fderiv ℝ (fun ψ' ↦ ℓ₃ ψ' lam₀ nu₀ y) ψ ∂μ) ψ
    rw [hscore_psi]; simp only [sub_self, add_zero, mul_zero, zero_div, zero_smul]
    refine ((((hasFDerivAt_id (𝕜 := ℝ) ψ).sub_const ψStar).norm_sq.const_mul
      (-(1 / 2 : ℝ))).add_const C).congr_fderiv ?_; ext v
    simp [innerSL_apply_apply, real_inner_comm]
  refine ⟨hnot_cut, hlim_star, horth_lam, horth_nu, fun ψ₀ hlim₀ ↦ ?_⟩
  exact propConsistency_second_nuisance (secNuis3_strictConcaveOn ψStar lam₀ nu₀) hlim₀
    (Metric.mem_ball_self (by norm_num)) Metric.isOpen_ball (convex_ball _ _)
    (Metric.mem_ball_self (by norm_num)) Metric.isOpen_ball (convex_ball _ _)
    (Metric.mem_ball_self (by norm_num)) (hderiv_at ψ₀) (hderiv_at ψStar)
    (fun lam hlam ↦ by
      rw [show (fun lam' ↦ expectedScorePsi μ (fun ψ lam'' y ↦ ℓ₃ ψ lam'' nu₀ y) ψStar lam') =
          fun _ ↦ 0 from funext fun lam' ↦ by
            rw [expectedScorePsi_def]; exact hscore_psi_star lam' nu₀,
        (isMOrthogonalAt_iff _ _ _ _).mp
          ((isLocalMOrthogonalPsi_iff _ _ _ _).mp horth_lam lam hlam)]
      exact hasFDerivAt_const 0 lam)
    (fun lam hlam nu hnu ↦ by
      rw [show (fun nu' ↦ expectedScorePsi μ (fun ψ nu'' y ↦ ℓ₃ ψ lam nu'' y) ψStar nu') =
          fun _ ↦ 0 from funext fun nu' ↦ by
            rw [expectedScorePsi_def]; exact hscore_psi_star lam nu',
        (isMOrthogonalAt_iff _ _ _ _).mp
          ((isLocalMOrthogonalPsi_iff _ _ _ _).mp (horth_nu lam hlam) nu hnu)]
      exact hasFDerivAt_const 0 nu)
    horth_lam horth_nu

end

end Papers.arxiv_2402_05708
