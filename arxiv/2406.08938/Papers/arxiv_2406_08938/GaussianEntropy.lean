module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Théo Uscidda, Adam David,
   Pierre-Cyril Aubin-Frankowski, Anna Korba, "Mirror and Preconditioned Gradient Descent in
   Wasserstein Space", arXiv:2406.08938v2, https://arxiv.org/abs/2406.08938v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Exponential
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Moments.Covariance

/-!
# Gaussian Differential Entropy and Mirror Descent Schemes (NEM and KLM)

Gaussian differential entropy and quadratic potential energy, closed-form updates for the Negative
Entropy Mirror (NEM) and KL Mirror (KLM) schemes on $\mathcal{N}(m, \Sigma)$, and continuous-time
entropy decay for the pure-entropy flow.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.08938».integral_half_inner_toEuclideanLin_multivariateGaussian_zero`,
  `Papers.«arxiv-2406.08938».integral_half_inner_toEuclideanLin_sub_multivariateGaussian`,
  `Papers.«arxiv-2406.08938».boltzmannEntropy_multivariateGaussian`,
  `Papers.«arxiv-2406.08938».klDiv_multivariateGaussian_eq_potential_add_boltzmannEntropy`.
* `Papers.«arxiv-2406.08938».nemOperator`, `Papers.«arxiv-2406.08938».nemStepMatrix`,
  `Papers.«arxiv-2406.08938».nemNextCov`, `Papers.«arxiv-2406.08938».nem_cov_pushforward_iff`,
  `Papers.«arxiv-2406.08938».nem_map_multivariateGaussian_zero`,
  `Papers.«arxiv-2406.08938».nemPureEntropyCov`,
  `Papers.«arxiv-2406.08938».boltzmannEntropy_nem_continuous`.
* `Papers.«arxiv-2406.08938».klMirrorNextMean`, `Papers.«arxiv-2406.08938».klMirrorQuadCoeff`,
  `Papers.«arxiv-2406.08938».klMirrorNextCovComm`,
  `Papers.«arxiv-2406.08938».klMirror_cov_iff_quadratic`,
  `Papers.«arxiv-2406.08938».klMirrorNextCovComm_posDef_and_solves`.

## Source correspondence

Read against `arXiv:2406.08938`:
* `appendix/mirror_descent.tex` (L174–228, `eq:md_nem_bw`, `eq:nem`; L235–284).

## Formalization notes

* **`appendix/mirror_descent.tex` (L258)**: Omitted `+` before `(1 - \tau)\Sigma_k^{-1}m_k` at
  the line wrap (restored on L259–261).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2406_08938

private lemma det_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA

private lemma transpose_eq_of_isHermitian {ι : Type*} {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : Aᵀ = A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]

private lemma isUnit_of_commute_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : IsUnit A) (hAB : Commute A B) : Commute A⁻¹ B := by
  have hd := det_isUnit hA
  calc A⁻¹ * B = A⁻¹ * (B * (A * A⁻¹)) := by rw [Matrix.mul_nonsing_inv A hd, mul_one]
    _ = A⁻¹ * (A * B * A⁻¹) := by rw [← Matrix.mul_assoc B A A⁻¹, hAB.symm.eq]
    _ = B * A⁻¹ := by
      rw [← Matrix.mul_assoc A⁻¹ (A * B) A⁻¹, ← Matrix.mul_assoc A⁻¹ A B,
        Matrix.nonsing_inv_mul A hd, Matrix.one_mul]

private lemma posSemidef_trace_mul_nonneg {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  have hconj : ((CFC.sqrt B)ᵀ * A * CFC.sqrt B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.conjTranspose_mul_mul_same (CFC.sqrt B)
  have htr : (A * B).trace = ((CFC.sqrt B)ᵀ * A * CFC.sqrt B).trace := by
    conv_lhs => rw [← hB.sqrt_mul_transpose_sqrt]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  exact htr ▸ hconj.trace_nonneg

private lemma real_inner_toEuclideanLin_left_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin x, B.toEuclideanLin x⟫_ℝ = ⟪x, (Aᵀ * B).toEuclideanLin x⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
  change (B *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) = ((Aᵀ * B) *ᵥ x.ofLp) ⬝ᵥ x.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]

/-! ### 1. Gaussian Differential Entropy and Quadratic Potential Energy -/

section GaussianEntropyAndPotential

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Shifted quadratic forms `x ↦ ⟪x - m, A (x - m)⟫` are integrable under every multivariate
Gaussian distribution. -/
theorem integrable_inner_toEuclideanLin_sub_multivariateGaussian
    (m₀ m : EuclideanSpace ℝ ι) (A S : Matrix ι ι ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪x - m, A.toEuclideanLin (x - m)⟫_ℝ)
      (multivariateGaussian m₀ S) := by
  have hsub := (IsGaussian.memLp_two_id (μ := multivariateGaussian m₀ S)).sub (memLp_const m)
  have hA := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp_memLp' hsub
  refine (hsub.norm.integrable_mul hA.norm).mono'
    (hsub.aestronglyMeasurable.inner hA.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  simpa using abs_real_inner_le_norm (x - m) (A.toEuclideanLin (x - m))

/-- Expectation of `⟪x - m, A (x - m)⟫` under `multivariateGaussian m S`. -/
theorem integral_inner_toEuclideanLin_sub_multivariateGaussian_same_mean
    (m : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∫ x : EuclideanSpace ℝ ι, ⟪x - m, A.toEuclideanLin (x - m)⟫_ℝ ∂(multivariateGaussian m S) =
      (A * S).trace := by
  have h := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
    (multivariateGaussian m S) IsGaussian.memLp_two_id A
  rw [integral_id_multivariateGaussian, covMatrix_multivariateGaussian m hS] at h
  simpa only [real_inner_comm] using h

private lemma integral_inner_toEuclideanLin_left_right_zero
    (A B : Matrix ι ι ℝ) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) :
    ∫ x : EuclideanSpace ℝ ι, ⟪A.toEuclideanLin x, B.toEuclideanLin x⟫_ℝ
        ∂(multivariateGaussian 0 S₀) = (Aᵀ * B * S₀).trace := by
  simp_rw [real_inner_toEuclideanLin_left_right]
  simpa only [sub_zero] using
    integral_inner_toEuclideanLin_sub_multivariateGaussian_same_mean 0 (Aᵀ * B) hS₀

/-- General shifted quadratic-form expectation under `multivariateGaussian m₀ S₀` for Hermitian
`A` and positive-semidefinite `S₀`. -/
theorem integral_inner_toEuclideanLin_sub_multivariateGaussian
    (m₀ m : EuclideanSpace ℝ ι) {A S₀ : Matrix ι ι ℝ} (hA : A.IsHermitian) (hS₀ : S₀.PosSemidef) :
    ∫ x : EuclideanSpace ℝ ι, ⟪x - m, A.toEuclideanLin (x - m)⟫_ℝ
        ∂(multivariateGaussian m₀ S₀) =
      (A * S₀).trace + ⟪m₀ - m, A.toEuclideanLin (m₀ - m)⟫_ℝ := by
  set μ := multivariateGaussian m₀ S₀
  have hq := integrable_inner_toEuclideanLin_sub_multivariateGaussian m₀ m₀ A S₀
  have hsub : Integrable (fun x : EuclideanSpace ℝ ι ↦ x - m₀) μ :=
    (IsGaussian.memLp_two_id.sub (memLp_const m₀)).integrable one_le_two
  have hl : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (2 : ℝ) * ⟪x - m₀, A.toEuclideanLin (m₀ - m)⟫_ℝ) μ :=
    (hsub.inner_const (A.toEuclideanLin (m₀ - m))).const_mul (2 : ℝ)
  have hm0 : ∫ x : EuclideanSpace ℝ ι, ⟪x - m₀, A.toEuclideanLin (m₀ - m)⟫_ℝ ∂μ = 0 := by
    have h0 : ∫ x : EuclideanSpace ℝ ι, (x - m₀) ∂μ = 0 := by
      rw [integral_sub (f := fun x ↦ x) (g := fun _ ↦ m₀)
          (IsGaussian.memLp_two_id.integrable one_le_two) (integrable_const m₀),
        integral_id_multivariateGaussian, integral_const, probReal_univ, one_smul, sub_self]
    rw [integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _), integral_inner hsub, h0,
      inner_zero_right]
  have hpt : ∀ x : EuclideanSpace ℝ ι, ⟪x - m, A.toEuclideanLin (x - m)⟫_ℝ =
      (⟪x - m₀, A.toEuclideanLin (x - m₀)⟫_ℝ +
        (2 : ℝ) * ⟪x - m₀, A.toEuclideanLin (m₀ - m)⟫_ℝ) +
        ⟪m₀ - m, A.toEuclideanLin (m₀ - m)⟫_ℝ := fun x ↦ by
    have hc : ⟪m₀ - m, A.toEuclideanLin (x - m₀)⟫_ℝ = ⟪x - m₀, A.toEuclideanLin (m₀ - m)⟫_ℝ :=
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA (m₀ - m) (x - m₀)).symm.trans
        (real_inner_comm _ _)
    rw [show x - m = (x - m₀) + (m₀ - m) from by abel, map_add, inner_add_left, inner_add_right,
      inner_add_right, hc]; ring
  rw [integral_congr_ae (.of_forall hpt),
    integral_add
      (f := fun x ↦ ⟪x - m₀, A.toEuclideanLin (x - m₀)⟫_ℝ +
        (2 : ℝ) * ⟪x - m₀, A.toEuclideanLin (m₀ - m)⟫_ℝ)
      (g := fun _ ↦ ⟪m₀ - m, A.toEuclideanLin (m₀ - m)⟫_ℝ) (hq.add hl) (integrable_const _),
    integral_add hq hl, integral_const_mul, hm0, mul_zero, add_zero,
    integral_inner_toEuclideanLin_sub_multivariateGaussian_same_mean m₀ A hS₀,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Closed-form centered quadratic potential energy
`∫ x, (1 / 2) * ⟪x, S⁻¹ x⟫ ∂N(0, S₀) = (1 / 2) * Tr(S⁻¹ S₀)`. -/
theorem integral_half_inner_toEuclideanLin_multivariateGaussian_zero
    (S : Matrix ι ι ℝ) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) :
    ∫ x : EuclideanSpace ℝ ι, (1 / 2 : ℝ) * ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ
        ∂(multivariateGaussian 0 S₀) = (1 / 2 : ℝ) * (S⁻¹ * S₀).trace := by
  rw [integral_const_mul]
  simpa only [sub_zero] using congrArg ((1 / 2 : ℝ) * ·)
    (integral_inner_toEuclideanLin_sub_multivariateGaussian_same_mean 0 S⁻¹ hS₀)

/-- Closed-form general quadratic potential energy
`∫ x, (1 / 2) * ⟪x - m, S⁻¹ (x - m)⟫ ∂N(m₀, S₀)`. -/
theorem integral_half_inner_toEuclideanLin_sub_multivariateGaussian
    (m₀ m : EuclideanSpace ℝ ι) {S S₀ : Matrix ι ι ℝ} (hS : S.PosDef) (hS₀ : S₀.PosSemidef) :
    ∫ x : EuclideanSpace ℝ ι, (1 / 2 : ℝ) * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ
        ∂(multivariateGaussian m₀ S₀) =
      (1 / 2 : ℝ) * ((S⁻¹ * S₀).trace + ⟪m₀ - m, S⁻¹.toEuclideanLin (m₀ - m)⟫_ℝ) := by
  rw [integral_const_mul,
    integral_inner_toEuclideanLin_sub_multivariateGaussian m₀ m hS.inv.isHermitian hS₀]

/-- Closed-form negative Boltzmann entropy of a nondegenerate multivariate Gaussian `N(m, S)`
(`S.PosDef`): `Ent_volume(N(m, S)) = -(d / 2) log(2 π e) - (1 / 2) log det(S)`. -/
theorem boltzmannEntropy_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    TauCeti.boltzmannEntropy volume (multivariateGaussian m S) =
      ((-(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) -
        (1 / 2) * Real.log S.det : ℝ) : EReal) := by
  let ρ : EuclideanSpace ℝ ι → ℝ≥0 := fun x ↦
    ⟨multivariateGaussianPDFReal m S x, multivariateGaussianPDFReal_nonneg m S x⟩
  have hρ : Measurable ρ := (measurable_multivariateGaussianPDFReal m S).subtype_mk
  have hμ : multivariateGaussian m S = volume.withDensity fun x ↦ (ρ x : ℝ≥0∞) := by
    rw [multivariateGaussian_eq_withDensity hS m]; congr 1; ext x
    rw [multivariateGaussianPDF_def]; exact ENNReal.ofReal_eq_coe_nnreal _
  have hlog (x : EuclideanSpace ℝ ι) : Real.log (ρ x : ℝ) =
      -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) - (1 / 2) * Real.log S.det -
        (1 / 2) * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ := by
    change Real.log (multivariateGaussianPDFReal m S x) = _
    rw [multivariateGaussianPDFReal_def]; dsimp only
    rw [Real.log_mul (mul_pos (by positivity) (Real.rpow_pos_of_pos hS.det_pos _)).ne'
        (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hS.det_pos _).ne',
      Real.log_rpow (by positivity), Real.log_rpow hS.det_pos, Real.log_exp]; ring
  have hq := (integrable_inner_toEuclideanLin_sub_multivariateGaussian m m S⁻¹ S).const_mul (1 / 2)
  have hint : Integrable (fun x ↦ (ρ x : ℝ) * Real.log (ρ x : ℝ)) volume := by
    refine (MeasureTheory.integrable_withDensity_iff_integrable_smul hρ).1 ?_
    rw [← hμ]; simp_rw [hlog]; exact (integrable_const _).sub hq
  rw [hμ, TauCeti.boltzmannEntropy_withDensity hρ.aemeasurable,
    TauCeti.potentialEnergy_of_integrable hint]
  congr 1
  rw [show ∫ x, (ρ x : ℝ) * Real.log (ρ x : ℝ) ∂volume =
      ∫ x, Real.log (ρ x : ℝ) ∂(multivariateGaussian m S) by
    rw [hμ, integral_withDensity_eq_integral_smul hρ]; simp only [NNReal.smul_def, smul_eq_mul]]
  simp_rw [hlog]
  rw [integral_sub (integrable_const _) hq, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul,
    integral_inner_toEuclideanLin_sub_multivariateGaussian_same_mean m S⁻¹ hS.posSemidef,
    Matrix.nonsing_inv_mul S (det_isUnit hS.isUnit), Matrix.trace_one,
    show Real.log (2 * Real.pi * Real.exp 1) = Real.log (2 * Real.pi) + 1 by
      rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]]
  ring

/-- `boltzmannEntropy` of a nondegenerate multivariate Gaussian is finite. -/
theorem boltzmannEntropy_multivariateGaussian_finite (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    TauCeti.boltzmannEntropy volume (multivariateGaussian m S) ≠ ⊤ ∧
      TauCeti.boltzmannEntropy volume (multivariateGaussian m S) ≠ ⊥ := by
  rw [boltzmannEntropy_multivariateGaussian m hS]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- Real-valued closed form for the negative Boltzmann entropy of `N(m, S)`. -/
theorem toReal_boltzmannEntropy_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    (TauCeti.boltzmannEntropy volume (multivariateGaussian m S)).toReal =
      -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) -
        (1 / 2) * Real.log S.det := by
  rw [boltzmannEntropy_multivariateGaussian m hS, EReal.toReal_coe]

/-- Exact relation between `InformationTheory.klDiv (N(m₀, S₀)) (N(m, S))`, quadratic potential
energy, and negative Boltzmann entropy. -/
theorem klDiv_multivariateGaussian_eq_potential_add_boltzmannEntropy
    (m₀ m : EuclideanSpace ℝ ι) {S₀ S : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS : S.PosDef) :
    (InformationTheory.klDiv (multivariateGaussian m₀ S₀) (multivariateGaussian m S) : EReal) =
      ((∫ x : EuclideanSpace ℝ ι, (1 / 2 : ℝ) * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ
          ∂(multivariateGaussian m₀ S₀) : ℝ) : EReal) +
        TauCeti.boltzmannEntropy volume (multivariateGaussian m₀ S₀) +
        (((Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) +
          (1 / 2) * Real.log S.det : ℝ) : EReal) := by
  set μ := multivariateGaussian m₀ S₀; set ν := multivariateGaussian m S
  have hμv : μ ≪ volume := by
    rw [show μ = volume.withDensity (multivariateGaussianPDF m₀ S₀) from
      multivariateGaussian_eq_withDensity hS₀ m₀]
    exact withDensity_absolutelyContinuous _ _
  have hνv : ν ≪ volume := by
    rw [show ν = volume.withDensity (multivariateGaussianPDF m S) from
      multivariateGaussian_eq_withDensity hS m]
    exact withDensity_absolutelyContinuous _ _
  have hvν : (volume : Measure (EuclideanSpace ℝ ι)) ≪ ν := by
    rw [show ν = volume.withDensity (multivariateGaussianPDF m S) from
        multivariateGaussian_eq_withDensity hS m, multivariateGaussianPDF_def]
    exact absolutelyContinuous_withDensity_ofReal
      (measurable_multivariateGaussianPDFReal m S).aemeasurable
      (.of_forall (multivariateGaussianPDFReal_pos hS.det_pos m))
  have hμν : μ ≪ ν := hμv.trans hvν
  have h2pi : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hllr_ae : llr μ ν =ᵐ[μ] fun x ↦ (1 / 2 : ℝ) * (Real.log (S.det / S₀.det) -
      ⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫_ℝ + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ) := by
    refine hμv.ae_le ?_
    filter_upwards [hvν.ae_le (Measure.rnDeriv_eq_div hμv hνv),
      rnDeriv_multivariateGaussian hS₀ m₀, rnDeriv_multivariateGaussian hS m] with x hx h₁ h₂
    rw [llr, hx, h₁, h₂, ENNReal.toReal_div, toReal_multivariateGaussianPDF,
      toReal_multivariateGaussianPDF, Real.log_div (multivariateGaussianPDFReal_pos hS₀.det_pos
        m₀ x).ne' (multivariateGaussianPDFReal_pos hS.det_pos m x).ne',
      multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
    dsimp only
    rw [Real.log_mul (mul_pos (rpow_pos_of_pos h2pi _) (rpow_pos_of_pos hS₀.det_pos _)).ne'
        (Real.exp_pos _).ne',
      Real.log_mul (mul_pos (rpow_pos_of_pos h2pi _) (rpow_pos_of_pos hS.det_pos _)).ne'
        (Real.exp_pos _).ne',
      Real.log_mul (rpow_pos_of_pos h2pi _).ne' (rpow_pos_of_pos hS₀.det_pos _).ne',
      Real.log_mul (rpow_pos_of_pos h2pi _).ne' (rpow_pos_of_pos hS.det_pos _).ne',
      Real.log_rpow h2pi, Real.log_rpow hS₀.det_pos, Real.log_rpow hS.det_pos,
      Real.log_exp, Real.log_exp, Real.log_div hS.det_pos.ne' hS₀.det_pos.ne']; ring
  have h1 := integrable_inner_toEuclideanLin_sub_multivariateGaussian m₀ m₀ S₀⁻¹ S₀
  have h2 := integrable_inner_toEuclideanLin_sub_multivariateGaussian m₀ m S⁻¹ S₀
  have hint_sub : Integrable (fun x ↦ Real.log (S.det / S₀.det) -
      ⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫_ℝ) μ := (integrable_const _).sub h1
  have hint : Integrable (llr μ ν) μ :=
    (integrable_congr hllr_ae).mpr ((hint_sub.add h2).const_mul _)
  have hkl : (InformationTheory.klDiv μ ν : EReal) = ((∫ x, llr μ ν x ∂μ : ℝ) : EReal) := by
    have hnn : 0 ≤ ∫ x, llr μ ν x ∂μ + ν.real univ - μ.real univ :=
      InformationTheory.integral_llr_add_sub_measure_univ_nonneg hμν hint
    rw [InformationTheory.klDiv_of_ac_of_integrable hμν hint, EReal.coe_ennreal_ofReal,
      max_eq_left hnn, probReal_univ, probReal_univ, add_sub_cancel_right]
  rw [hkl, integral_congr_ae hllr_ae, integral_const_mul,
    integral_add hint_sub h2, integral_sub (integrable_const _) h1,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_inner_toEuclideanLin_sub_multivariateGaussian_same_mean m₀ S₀⁻¹ hS₀.posSemidef,
    integral_inner_toEuclideanLin_sub_multivariateGaussian m₀ m hS.inv.isHermitian hS₀.posSemidef,
    Matrix.nonsing_inv_mul S₀ (det_isUnit hS₀.isUnit), Matrix.trace_one,
    integral_half_inner_toEuclideanLin_sub_multivariateGaussian m₀ m hS hS₀.posSemidef,
    boltzmannEntropy_multivariateGaussian m₀ hS₀, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_eq_coe_iff, Real.log_div hS.det_pos.ne' hS₀.det_pos.ne',
    show Real.log (2 * Real.pi * Real.exp 1) = Real.log (2 * Real.pi) + 1 by
      rw [Real.log_mul h2pi.ne' (Real.exp_pos 1).ne', Real.log_exp]]
  ring

end GaussianEntropyAndPotential

/-! ### 2. Negative Entropy Mirror Scheme (NEM) on Gaussians -/

section NegativeEntropyMirror

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mirror precision operator `A₀ = (1 - τ) • Sk⁻¹ + τ • S⁻¹` (`eq:md_nem_bw`, `eq:nem`). -/
def nemOperator (τ : ℝ) (S Sk : Matrix ι ι ℝ) : Matrix ι ι ℝ := (1 - τ) • Sk⁻¹ + τ • S⁻¹

/-- Definitional formula for `nemOperator`. -/
theorem nemOperator_def (τ : ℝ) (S Sk : Matrix ι ι ℝ) :
    nemOperator τ S Sk = (1 - τ) • Sk⁻¹ + τ • S⁻¹ := rfl

/-- Applied simplification rule for `nemOperator`. -/
@[simp, grind =]
theorem nemOperator_apply (τ : ℝ) (S Sk : Matrix ι ι ℝ) (i j : ι) :
    nemOperator τ S Sk i j = (1 - τ) * Sk⁻¹ i j + τ * S⁻¹ i j := rfl

/-- Symmetry of `nemOperator` when `S, Sk` are positive definite. -/
theorem nemOperator_transpose {τ : ℝ} {S Sk : Matrix ι ι ℝ} (hS : S.PosDef) (hSk : Sk.PosDef) :
    (nemOperator τ S Sk)ᵀ = nemOperator τ S Sk := by
  rw [nemOperator_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    transpose_eq_of_isHermitian hS.inv.isHermitian,
    transpose_eq_of_isHermitian hSk.inv.isHermitian]

/-- For `τ ∈ [0, 1]`, `nemOperator τ S Sk` is positive definite. -/
theorem nemOperator_posDef {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {S Sk : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSk : Sk.PosDef) : (nemOperator τ S Sk).PosDef :=
  Matrix.PosDef.one_sub_smul_add_smul hSk.inv hS.inv hτ

/-- Linear transport matrix `M = Sk1 * A₀` for the Gaussian NEM update. -/
def nemStepMatrix (τ : ℝ) (S Sk Sk1 : Matrix ι ι ℝ) : Matrix ι ι ℝ := Sk1 * nemOperator τ S Sk

/-- Definitional formula for `nemStepMatrix`. -/
theorem nemStepMatrix_def (τ : ℝ) (S Sk Sk1 : Matrix ι ι ℝ) :
    nemStepMatrix τ S Sk Sk1 = Sk1 * nemOperator τ S Sk := rfl

/-- Expanded form `M = (1 - τ) • (Sk1 * Sk⁻¹) + τ • (Sk1 * S⁻¹)` (`applications.tex:148`). -/
theorem nemStepMatrix_eq (τ : ℝ) (S Sk Sk1 : Matrix ι ι ℝ) :
    nemStepMatrix τ S Sk Sk1 = (1 - τ) • (Sk1 * Sk⁻¹) + τ • (Sk1 * S⁻¹) := by
  simp only [nemStepMatrix_def, nemOperator_def, Matrix.mul_add, Matrix.mul_smul]

/-- Explicit next-step covariance matrix `Sk1 = (A₀ᵀ * Sk * A₀)⁻¹` for `eq:nem`. -/
def nemNextCov (τ : ℝ) (S Sk : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ((nemOperator τ S Sk)ᵀ * Sk * nemOperator τ S Sk)⁻¹

/-- Definitional formula for `nemNextCov`. -/
theorem nemNextCov_def (τ : ℝ) (S Sk : Matrix ι ι ℝ) :
    nemNextCov τ S Sk = ((nemOperator τ S Sk)ᵀ * Sk * nemOperator τ S Sk)⁻¹ := rfl

/-- Algebraic first-order identity in `eq:md_nem_bw` (`mirror_descent.tex:188–190`). -/
theorem nem_first_order_identity (τ : ℝ) (S Sk : Matrix ι ι ℝ) (m_k x : ι → ℝ) :
    -(Sk⁻¹ *ᵥ (x - m_k)) - τ • (-(Sk⁻¹ *ᵥ (x - m_k)) + S⁻¹ *ᵥ x) =
      -(nemOperator τ S Sk *ᵥ x) + (1 - τ) • (Sk⁻¹ *ᵥ m_k) := by
  simp only [nemOperator_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub]
  ext i; simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Zero-mean first-order mirror relation `-Sk1⁻¹ *ᵥ (M *ᵥ x) = -(A₀ *ᵥ x)`. -/
theorem nem_zero_mean_first_order (τ : ℝ) (S Sk : Matrix ι ι ℝ) {Sk1 : Matrix ι ι ℝ}
    (hSk1 : Sk1.PosDef) (x : ι → ℝ) :
    -(Sk1⁻¹ *ᵥ (nemStepMatrix τ S Sk Sk1 *ᵥ x)) = -(nemOperator τ S Sk *ᵥ x) := by
  rw [nemStepMatrix_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul Sk1 (det_isUnit hSk1.isUnit), Matrix.one_mul]

/-- Consistency condition for `T(x) = M (x - m_k) + m_{k+1}` to solve `eq:md_nem_bw`
(`mirror_descent.tex:188–193`): it holds iff `τ • (S⁻¹ *ᵥ m_k) = 0`. -/
theorem nem_general_mean_first_order_iff (τ : ℝ) (S Sk : Matrix ι ι ℝ) {Sk1 : Matrix ι ι ℝ}
    (hSk1 : Sk1.PosDef) (m_k m_k1 : EuclideanSpace ℝ ι) :
    (∀ x : EuclideanSpace ℝ ι,
      -(Sk1⁻¹ *ᵥ ((nemStepMatrix τ S Sk Sk1).toEuclideanLin (x - m_k) + m_k1 - m_k1).ofLp) =
        -(Sk⁻¹ *ᵥ (x - m_k).ofLp) - τ • (-(Sk⁻¹ *ᵥ (x - m_k).ofLp) + S⁻¹ *ᵥ x.ofLp)) ↔
      τ • (S⁻¹ *ᵥ m_k.ofLp) = 0 := by
  have hL (x : EuclideanSpace ℝ ι) :
      -(Sk1⁻¹ *ᵥ ((nemStepMatrix τ S Sk Sk1).toEuclideanLin (x - m_k) + m_k1 - m_k1).ofLp) =
        -(nemOperator τ S Sk *ᵥ (x - m_k).ofLp) := by
    rw [add_sub_cancel_right, Matrix.ofLp_toLpLin]
    exact nem_zero_mean_first_order τ S Sk hSk1 (x - m_k).ofLp
  have hdiff : -(nemOperator τ S Sk *ᵥ m_k.ofLp) + (1 - τ) • (Sk⁻¹ *ᵥ m_k.ofLp) =
      -(τ • (S⁻¹ *ᵥ m_k.ofLp)) := by
    simp only [nemOperator_def, Matrix.add_mulVec, Matrix.smul_mulVec]
    ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hsub_of (x : EuclideanSpace ℝ ι) : (x - m_k).ofLp = x.ofLp - m_k.ofLp := rfl
  simp_rw [hL, hsub_of, nem_first_order_identity]
  refine ⟨fun h ↦ ?_, fun hm x ↦ ?_⟩
  · have h0 := h m_k
    simp only [sub_self, Matrix.mulVec_zero, neg_zero] at h0
    rw [hdiff] at h0; exact neg_eq_zero.1 h0.symm
  · have hmk : nemOperator τ S Sk *ᵥ m_k.ofLp = (1 - τ) • (Sk⁻¹ *ᵥ m_k.ofLp) := by
      have h0 : -(nemOperator τ S Sk *ᵥ m_k.ofLp) + (1 - τ) • (Sk⁻¹ *ᵥ m_k.ofLp) = 0 := by
        rw [hdiff, hm, neg_zero]
      rw [add_comm, ← sub_eq_add_neg, sub_eq_zero] at h0
      exact h0.symm
    rw [Matrix.mulVec_sub, neg_sub, sub_eq_add_neg, add_comm, hmk]

/-- Covariance congruence equivalence (`eq:nem`, `mirror_descent.tex:195`):
`M * Sk * Mᵀ = Sk1 ↔ Sk1⁻¹ = A₀ᵀ * Sk * A₀` for `M = Sk1 * A₀`. -/
theorem nem_cov_pushforward_iff (τ : ℝ) {S Sk Sk1 : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSk : Sk.PosDef) (hSk1 : Sk1.PosDef) :
    nemStepMatrix τ S Sk Sk1 * Sk * (nemStepMatrix τ S Sk Sk1)ᵀ = Sk1 ↔
      Sk1⁻¹ = (nemOperator τ S Sk)ᵀ * Sk * nemOperator τ S Sk := by
  set A₀ := nemOperator τ S Sk
  have hM : nemStepMatrix τ S Sk Sk1 * Sk * (nemStepMatrix τ S Sk Sk1)ᵀ =
      Sk1 * (A₀ᵀ * Sk * A₀) * Sk1 := by
    rw [nemStepMatrix_def, Matrix.transpose_mul, transpose_eq_of_isHermitian hSk1.isHermitian,
      show (nemOperator τ S Sk)ᵀ = A₀ᵀ from rfl, nemOperator_transpose hS hSk,
      show A₀ = nemOperator τ S Sk from rfl]
    simp only [Matrix.mul_assoc]
  have hL := Matrix.nonsing_inv_mul Sk1 (det_isUnit hSk1.isUnit)
  have hR := Matrix.mul_nonsing_inv Sk1 (det_isUnit hSk1.isUnit)
  rw [hM]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← h, hR, Matrix.one_mul]⟩
  calc Sk1⁻¹ = Sk1⁻¹ * (Sk1 * Sk1⁻¹) := by rw [hR, Matrix.mul_one]
    _ = Sk1⁻¹ * (Sk1 * (A₀ᵀ * Sk * A₀) * Sk1) * Sk1⁻¹ := by
      rw [h]; simp only [Matrix.mul_assoc]
    _ = A₀ᵀ * Sk * A₀ := by
      rw [Matrix.mul_assoc Sk1 (A₀ᵀ * Sk * A₀) Sk1, ← Matrix.mul_assoc Sk1⁻¹ Sk1, hL,
        Matrix.one_mul, Matrix.mul_assoc _ Sk1 Sk1⁻¹, hR, Matrix.mul_one]

/-- Centered general-mean affine pushforward for the NEM transport map
(`mirror_descent.tex:188–195`). -/
theorem nem_map_multivariateGaussian (τ : ℝ) {S Sk Sk1 : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSk : Sk.PosDef) (hSk1 : Sk1.PosDef) (m_k m_k1 : EuclideanSpace ℝ ι)
    (heq : Sk1⁻¹ = (nemOperator τ S Sk)ᵀ * Sk * nemOperator τ S Sk) :
    (multivariateGaussian m_k Sk).map
        (fun x ↦ (nemStepMatrix τ S Sk Sk1).toEuclideanLin (x - m_k) + m_k1) =
      multivariateGaussian m_k1 Sk1 := by
  set M := nemStepMatrix τ S Sk Sk1
  have hfn : (fun x : EuclideanSpace ℝ ι ↦ M.toEuclideanLin (x - m_k) + m_k1) =
      fun x ↦ M.toEuclideanLin x + (m_k1 - M.toEuclideanLin m_k) := by
    ext x i; simp only [map_sub, PiLp.add_apply, PiLp.sub_apply]; ring
  rw [hfn, map_affine_multivariateGaussian m_k hSk.posSemidef M (m_k1 - M.toEuclideanLin m_k),
    add_sub_cancel, (nem_cov_pushforward_iff τ hS hSk hSk1).2 heq]

/-- Affine pushforward for the zero-mean NEM scheme (`eq:nem`). -/
theorem nem_map_multivariateGaussian_zero (τ : ℝ) {S Sk Sk1 : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSk : Sk.PosDef) (hSk1 : Sk1.PosDef)
    (heq : Sk1⁻¹ = (nemOperator τ S Sk)ᵀ * Sk * nemOperator τ S Sk) :
    (multivariateGaussian 0 Sk).map (nemStepMatrix τ S Sk Sk1).toEuclideanLin =
      multivariateGaussian 0 Sk1 := by
  simpa only [sub_zero, add_zero] using
    nem_map_multivariateGaussian τ hS hSk hSk1 0 0 heq

/-- `nemNextCov τ S Sk` is positive definite and solves `eq:nem` whenever `A₀` is invertible. -/
theorem nemNextCov_posDef_and_inv {τ : ℝ} {S Sk : Matrix ι ι ℝ}
    (hSk : Sk.PosDef) (hA₀ : IsUnit (nemOperator τ S Sk)) :
    (nemNextCov τ S Sk).PosDef ∧
      (nemNextCov τ S Sk)⁻¹ = (nemOperator τ S Sk)ᵀ * Sk * nemOperator τ S Sk := by
  have hcong : ((nemOperator τ S Sk)ᵀ * Sk * nemOperator τ S Sk).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSk.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hA₀)
  let := hcong.isUnit.invertible
  exact ⟨hcong.inv, Matrix.inv_inv_of_invertible _⟩

section PureEntropyNEM

/-- Discrete covariance sequence `S_k = (1 - τ)^(-2k) • S₀` for the pure-entropy NEM scheme
(`mirror_descent.tex:199–207`). -/
def nemPureEntropyCov {κ : Type*} (τ : ℝ) (S₀ : Matrix κ κ ℝ) (k : ℕ) : Matrix κ κ ℝ :=
  (1 - τ) ^ (-2 * (k : ℤ)) • S₀

/-- Definitional formula for `nemPureEntropyCov`. -/
theorem nemPureEntropyCov_def {κ : Type*} (τ : ℝ) (S₀ : Matrix κ κ ℝ) :
    nemPureEntropyCov τ S₀ = fun k : ℕ ↦ (1 - τ) ^ (-2 * (k : ℤ)) • S₀ := rfl

/-- Applied simplification rule for `nemPureEntropyCov`. -/
@[simp, grind =]
theorem nemPureEntropyCov_apply {κ : Type*} (τ : ℝ) (S₀ : Matrix κ κ ℝ) (k : ℕ) :
    nemPureEntropyCov τ S₀ k = (1 - τ) ^ (-2 * (k : ℤ)) • S₀ := rfl

/-- Initial value `nemPureEntropyCov τ S₀ 0 = S₀`. -/
theorem nemPureEntropyCov_zero {κ : Type*} (τ : ℝ) (S₀ : Matrix κ κ ℝ) :
    nemPureEntropyCov τ S₀ 0 = S₀ := by
  simp only [nemPureEntropyCov_apply, Nat.cast_zero, mul_zero, zpow_zero, one_smul]

/-- One-step recurrence `S_{k+1} = (1 - τ)⁻² • S_k` for `τ ≠ 1`. -/
theorem nemPureEntropyCov_succ {κ : Type*} {τ : ℝ} (hτ : τ ≠ 1) (S₀ : Matrix κ κ ℝ) (k : ℕ) :
    nemPureEntropyCov τ S₀ (k + 1) = (1 - τ) ^ (-2 : ℤ) • nemPureEntropyCov τ S₀ k := by
  simp only [nemPureEntropyCov_apply, smul_smul, Nat.cast_add, Nat.cast_one]
  congr 1; rw [← zpow_add₀ (sub_ne_zero.2 hτ.symm)]; congr 1; ring

omit [Fintype ι] [DecidableEq ι] in
/-- Every iterate `nemPureEntropyCov τ S₀ k` is positive definite for `τ < 1`. -/
theorem nemPureEntropyCov_posDef {τ : ℝ} (hτ : τ < 1) {S₀ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (k : ℕ) : (nemPureEntropyCov τ S₀ k).PosDef :=
  hS₀.smul (zpow_pos (sub_pos.2 hτ) _)

/-- Pure-entropy NEM step `M = (1 - τ)⁻¹ • 1`: pushforward, first-order relation, and covariance
update (`mirror_descent.tex:201–206`). -/
theorem nemPureEntropy_step {τ : ℝ} (hτ : τ < 1) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (k : ℕ) (x : ι → ℝ) :
    (multivariateGaussian 0 (nemPureEntropyCov τ S₀ k)).map
        (((1 - τ)⁻¹ • (1 : Matrix ι ι ℝ)).toEuclideanLin) =
      multivariateGaussian 0 (nemPureEntropyCov τ S₀ (k + 1)) ∧
    -(nemPureEntropyCov τ S₀ (k + 1))⁻¹ *ᵥ (((1 - τ)⁻¹ • (1 : Matrix ι ι ℝ)) *ᵥ x) =
      -(1 - τ) • ((nemPureEntropyCov τ S₀ k)⁻¹ *ᵥ x) ∧
    (nemPureEntropyCov τ S₀ (k + 1))⁻¹ =
      ((1 - τ) • (nemPureEntropyCov τ S₀ k)⁻¹)ᵀ * nemPureEntropyCov τ S₀ k *
        ((1 - τ) • (nemPureEntropyCov τ S₀ k)⁻¹) := by
  have h1τ : 1 - τ ≠ 0 := (sub_pos.2 hτ).ne'
  have hSk : (nemPureEntropyCov τ S₀ k).PosDef := nemPureEntropyCov_posDef hτ hS₀ k
  have hinv_succ : (nemPureEntropyCov τ S₀ (k + 1))⁻¹ =
      (1 - τ) ^ 2 • (nemPureEntropyCov τ S₀ k)⁻¹ := by
    rw [nemPureEntropyCov_succ hτ.ne S₀ k]
    have hinv : ((1 - τ) ^ (-2 : ℤ) • nemPureEntropyCov τ S₀ k)⁻¹ =
        ((1 - τ) ^ (-2 : ℤ))⁻¹ • (nemPureEntropyCov τ S₀ k)⁻¹ := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ h1τ),
        one_smul, Matrix.nonsing_inv_mul _ (det_isUnit hSk.isUnit)]
    rw [hinv, zpow_neg, inv_inv, zpow_two, sq]
  refine ⟨?_, ?_, ?_⟩
  · have hcov : ((1 - τ)⁻¹ • (1 : Matrix ι ι ℝ)) * nemPureEntropyCov τ S₀ k *
        ((1 - τ)⁻¹ • (1 : Matrix ι ι ℝ))ᵀ = nemPureEntropyCov τ S₀ (k + 1) := by
      rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, smul_smul, nemPureEntropyCov_succ hτ.ne S₀ k,
        zpow_neg, zpow_two, ← mul_inv, ← sq]
    simpa only [map_zero, add_zero, hcov] using map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) hSk.posSemidef ((1 - τ)⁻¹ • (1 : Matrix ι ι ℝ)) 0
  · rw [hinv_succ, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, smul_smul, sq, mul_assoc, mul_inv_cancel₀ h1τ, mul_one, neg_smul]
  · rw [hinv_succ, Matrix.transpose_smul, transpose_eq_of_isHermitian hSk.inv.isHermitian]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.nonsing_inv_mul _ (det_isUnit hSk.isUnit), Matrix.one_mul, ← sq]

/-- Continuous-time negative entropy decay along the pure-entropy NEM flow `S_t = e^(2t) S₀`
(`mirror_descent.tex:208–215`). -/
theorem boltzmannEntropy_nem_continuous {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (t : ℝ) :
    TauCeti.boltzmannEntropy volume (multivariateGaussian 0 (Real.exp (2 * t) • S₀)) =
      ((-(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) -
        (Fintype.card ι : ℝ) * t -
        (1 / 2) * ∑ j : ι, Real.log (hS₀.isHermitian.eigenvalues j) : ℝ) : EReal) := by
  have hexp := Real.exp_pos (2 * t)
  rw [boltzmannEntropy_multivariateGaussian 0 (hS₀.smul hexp), Matrix.det_smul,
    Real.log_mul (pow_pos hexp _).ne' hS₀.det_pos.ne', Real.log_pow, Real.log_exp,
    hS₀.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod fun j _ ↦ (hS₀.eigenvalues_pos j).ne', EReal.coe_eq_coe_iff]; ring

end PureEntropyNEM

end NegativeEntropyMirror

/-! ### 3. KL Mirror Scheme on Gaussians -/

section KLMirror

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mean update `m_{k+1} = (1 - τ • Λ * S⁻¹) m_k + (τ • Λ * S⁻¹) m` for the KL mirror scheme
(`mirror_descent.tex:261`). -/
def klMirrorNextMean (τ : ℝ) (Λ S : Matrix ι ι ℝ) (m_k m : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (1 - τ • (Λ * S⁻¹)).toEuclideanLin m_k + (τ • (Λ * S⁻¹)).toEuclideanLin m

/-- Definitional formula for `klMirrorNextMean`. -/
theorem klMirrorNextMean_def (τ : ℝ) (Λ S : Matrix ι ι ℝ) (m_k m : EuclideanSpace ℝ ι) :
    klMirrorNextMean τ Λ S m_k m =
      (1 - τ • (Λ * S⁻¹)).toEuclideanLin m_k + (τ • (Λ * S⁻¹)).toEuclideanLin m := rfl

/-- Applied simplification rule for `klMirrorNextMean`. -/
@[simp, grind =]
theorem klMirrorNextMean_apply (τ : ℝ) (Λ S : Matrix ι ι ℝ) (m_k m : EuclideanSpace ℝ ι)
    (i : ι) :
    klMirrorNextMean τ Λ S m_k m i =
      ((1 - τ • (Λ * S⁻¹)).toEuclideanLin m_k + (τ • (Λ * S⁻¹)).toEuclideanLin m) i := rfl

/-- Algebraic rearrangement of the first-order KL mirror map equation
(`mirror_descent.tex:252–254`). -/
theorem klMirror_first_order_identity (τ : ℝ) (Λ S Sk Sk1 : Matrix ι ι ℝ)
    (m_k m m_k1 x x' : ι → ℝ) :
    Λ⁻¹ *ᵥ x' - Sk1⁻¹ *ᵥ (x' - m_k1) =
      Λ⁻¹ *ᵥ x - Sk⁻¹ *ᵥ (x - m_k) - τ • (S⁻¹ *ᵥ (x - m) - Sk⁻¹ *ᵥ (x - m_k)) ↔
    (Λ⁻¹ - Sk1⁻¹) *ᵥ x' + Sk1⁻¹ *ᵥ m_k1 =
      (Λ⁻¹ - (1 - τ) • Sk⁻¹ - τ • S⁻¹) *ᵥ x + (1 - τ) • (Sk⁻¹ *ᵥ m_k) + τ • (S⁻¹ *ᵥ m) := by
  have hL : Λ⁻¹ *ᵥ x' - Sk1⁻¹ *ᵥ (x' - m_k1) = (Λ⁻¹ - Sk1⁻¹) *ᵥ x' + Sk1⁻¹ *ᵥ m_k1 := by
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub]; ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hR : Λ⁻¹ *ᵥ x - Sk⁻¹ *ᵥ (x - m_k) - τ • (S⁻¹ *ᵥ (x - m) - Sk⁻¹ *ᵥ (x - m_k)) =
      (Λ⁻¹ - (1 - τ) • Sk⁻¹ - τ • S⁻¹) *ᵥ x + (1 - τ) • (Sk⁻¹ *ᵥ m_k) + τ • (S⁻¹ *ᵥ m) := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hL, hR]

/-- Equivalence of the KL mirror mean equation (`mirror_descent.tex:258–261`) with
`klMirrorNextMean`. -/
theorem klMirror_mean_update_iff (τ : ℝ) {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    (S Sk Sk1 : Matrix ι ι ℝ) (m_k m m_k1 : EuclideanSpace ℝ ι) :
    (Λ⁻¹ - Sk1⁻¹) *ᵥ m_k1.ofLp + Sk1⁻¹ *ᵥ m_k1.ofLp =
      (Λ⁻¹ - (1 - τ) • Sk⁻¹ - τ • S⁻¹) *ᵥ m_k.ofLp +
        (1 - τ) • (Sk⁻¹ *ᵥ m_k.ofLp) + τ • (S⁻¹ *ᵥ m.ofLp) ↔
      m_k1 = klMirrorNextMean τ Λ S m_k m := by
  have hL : (Λ⁻¹ - Sk1⁻¹) *ᵥ m_k1.ofLp + Sk1⁻¹ *ᵥ m_k1.ofLp = Λ⁻¹ *ᵥ m_k1.ofLp := by
    rw [Matrix.sub_mulVec]; ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hR : (Λ⁻¹ - (1 - τ) • Sk⁻¹ - τ • S⁻¹) *ᵥ m_k.ofLp +
        (1 - τ) • (Sk⁻¹ *ᵥ m_k.ofLp) + τ • (S⁻¹ *ᵥ m.ofLp) =
      (Λ⁻¹ - τ • S⁻¹) *ᵥ m_k.ofLp + τ • (S⁻¹ *ᵥ m.ofLp) := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hΛR := Matrix.mul_nonsing_inv Λ (det_isUnit hΛ.isUnit)
  have hΛL := Matrix.nonsing_inv_mul Λ (det_isUnit hΛ.isUnit)
  rw [hL, hR]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg (Λ *ᵥ ·) h
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec_mulVec, hΛR, Matrix.one_mulVec] at hmul
    ext i; rw [klMirrorNextMean_apply, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply]
    simpa only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hmul i
  · rw [h, klMirrorNextMean_def]
    change Λ⁻¹ *ᵥ ((1 - τ • (Λ * S⁻¹)) *ᵥ m_k.ofLp + (τ • (Λ * S⁻¹)) *ᵥ m.ofLp) = _
    simp only [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hΛL,
      Matrix.one_mul]

/-- The affine KL mirror map solves the first-order equation (`mirror_descent.tex:254`)
pointwise. -/
theorem klMirror_map_solves_first_order (τ : ℝ) {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    (S Sk Sk1 : Matrix ι ι ℝ) (hA₁ : IsUnit (Λ⁻¹ - Sk1⁻¹))
    (m_k m : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    let A₁ := Λ⁻¹ - Sk1⁻¹
    let A₀ := Λ⁻¹ - τ • S⁻¹ - (1 - τ) • Sk⁻¹
    let m_k1 := klMirrorNextMean τ Λ S m_k m
    let x' := ((A₁⁻¹ * A₀).toEuclideanLin (x - m_k) + m_k1).ofLp
    Λ⁻¹ *ᵥ x' - Sk1⁻¹ *ᵥ (x' - m_k1.ofLp) =
      Λ⁻¹ *ᵥ x.ofLp - Sk⁻¹ *ᵥ (x - m_k).ofLp -
        τ • (S⁻¹ *ᵥ (x - m).ofLp - Sk⁻¹ *ᵥ (x - m_k).ofLp) := by
  intro A₁ A₀ m_k1 x'
  have hx0 : (x - m_k).ofLp = x.ofLp - m_k.ofLp := rfl
  have hxm : (x - m).ofLp = x.ofLp - m.ofLp := rfl
  rw [hx0, hxm, klMirror_first_order_identity]
  have hm := (klMirror_mean_update_iff τ hΛ S Sk Sk1 m_k m m_k1).2 rfl
  have hx' : A₁ *ᵥ x' = A₀ *ᵥ (x.ofLp - m_k.ofLp) + A₁ *ᵥ m_k1.ofLp := by
    change A₁ *ᵥ ((A₁⁻¹ * A₀) *ᵥ (x.ofLp - m_k.ofLp) + m_k1.ofLp) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A₁ (det_isUnit hA₁), Matrix.one_mul]
  change A₁ *ᵥ x' + Sk1⁻¹ *ᵥ m_k1.ofLp = _
  rw [hx', add_assoc, hm]
  simp only [A₀, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Affine pushforward of `N(m_k, Sk)` under the KL mirror map (`mirror_descent.tex:267`). -/
theorem klMirror_map_multivariateGaussian (τ : ℝ) {Λ S Sk Sk1 : Matrix ι ι ℝ}
    (hΛ : Λ.PosDef) (hS : S.PosDef) (hSk : Sk.PosDef) (hSk1 : Sk1.PosDef)
    (hA₁ : IsUnit (Λ⁻¹ - Sk1⁻¹)) (m_k m : EuclideanSpace ℝ ι)
    (heq : (Λ⁻¹ - Sk1⁻¹)ᵀ * Sk1 * (Λ⁻¹ - Sk1⁻¹) =
      (Λ⁻¹ - τ • S⁻¹ - (1 - τ) • Sk⁻¹)ᵀ * Sk * (Λ⁻¹ - τ • S⁻¹ - (1 - τ) • Sk⁻¹)) :
    let A₁ := Λ⁻¹ - Sk1⁻¹
    let A₀ := Λ⁻¹ - τ • S⁻¹ - (1 - τ) • Sk⁻¹
    let m_k1 := klMirrorNextMean τ Λ S m_k m
    (multivariateGaussian m_k Sk).map
        (fun x ↦ (A₁⁻¹ * A₀).toEuclideanLin (x - m_k) + m_k1) =
      multivariateGaussian m_k1 Sk1 := by
  intro A₁ A₀ m_k1
  have hA₁T : A₁ᵀ = A₁ := by
    rw [Matrix.transpose_sub, transpose_eq_of_isHermitian hΛ.inv.isHermitian,
      transpose_eq_of_isHermitian hSk1.inv.isHermitian]
  have hA₀T : A₀ᵀ = A₀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      transpose_eq_of_isHermitian hΛ.inv.isHermitian,
      transpose_eq_of_isHermitian hS.inv.isHermitian,
      transpose_eq_of_isHermitian hSk.inv.isHermitian]
  have hd := det_isUnit hA₁
  have hcov : (A₁⁻¹ * A₀) * Sk * (A₁⁻¹ * A₀)ᵀ = Sk1 := by
    have heq' : A₁ * Sk1 * A₁ = A₀ * Sk * A₀ := by
      simpa only [A₁, A₀, hA₁T, hA₀T] using heq
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hA₁T]
    calc A₁⁻¹ * A₀ * Sk * (A₀ᵀ * A₁⁻¹) = A₁⁻¹ * (A₀ * Sk * A₀) * A₁⁻¹ := by
          rw [hA₀T]; simp only [Matrix.mul_assoc]
      _ = (A₁⁻¹ * A₁) * Sk1 * (A₁ * A₁⁻¹) := by rw [← heq']; simp only [Matrix.mul_assoc]
      _ = Sk1 := by rw [Matrix.nonsing_inv_mul A₁ hd, Matrix.mul_nonsing_inv A₁ hd,
          Matrix.one_mul, Matrix.mul_one]
  have hfn : (fun x : EuclideanSpace ℝ ι ↦ (A₁⁻¹ * A₀).toEuclideanLin (x - m_k) + m_k1) =
      fun x ↦ (A₁⁻¹ * A₀).toEuclideanLin x + (m_k1 - (A₁⁻¹ * A₀).toEuclideanLin m_k) := by
    ext x i; simp only [map_sub, PiLp.add_apply, PiLp.sub_apply]; ring
  rw [hfn, map_affine_multivariateGaussian m_k hSk.posSemidef (A₁⁻¹ * A₀)
      (m_k1 - (A₁⁻¹ * A₀).toEuclideanLin m_k), add_sub_cancel, hcov]

/-- Coefficient matrix `C` in `Sk1^2 - C * Sk1 + Λ^2 = 0` (`mirror_descent.tex:277`). -/
def klMirrorQuadCoeff (τ : ℝ) (Λ S Sk : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 - τ • (Λ * S⁻¹)) ^ 2 * Sk + (2 * τ) • Λ +
    (2 * τ * (1 - τ)) • (Λ ^ 2 * S⁻¹) + (1 - τ) ^ 2 • (Λ ^ 2 * Sk⁻¹)

/-- Definitional formula for `klMirrorQuadCoeff`. -/
theorem klMirrorQuadCoeff_def (τ : ℝ) (Λ S Sk : Matrix ι ι ℝ) :
    klMirrorQuadCoeff τ Λ S Sk =
      (1 - τ • (Λ * S⁻¹)) ^ 2 * Sk + (2 * τ) • Λ +
        (2 * τ * (1 - τ)) • (Λ ^ 2 * S⁻¹) + (1 - τ) ^ 2 • (Λ ^ 2 * Sk⁻¹) := rfl

/-- Positive branch of the commuting KL mirror solution `1/2 • (C + sqrt(C^2 - 4 Λ^2))`
(`mirror_descent.tex:283`). -/
def klMirrorNextCovComm (τ : ℝ) (Λ S Sk : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (klMirrorQuadCoeff τ Λ S Sk +
    CFC.sqrt (klMirrorQuadCoeff τ Λ S Sk ^ 2 - 4 • Λ ^ 2))

/-- Definitional formula for `klMirrorNextCovComm`. -/
theorem klMirrorNextCovComm_def (τ : ℝ) (Λ S Sk : Matrix ι ι ℝ) :
    klMirrorNextCovComm τ Λ S Sk =
      (1 / 2 : ℝ) • (klMirrorQuadCoeff τ Λ S Sk +
        CFC.sqrt (klMirrorQuadCoeff τ Λ S Sk ^ 2 - 4 • Λ ^ 2)) := rfl

/-- Under commutation, the KL mirror covariance congruence (`mirror_descent.tex:267`) is
equivalent to `Sk1^2 - klMirrorQuadCoeff * Sk1 + Λ^2 = 0` (`mirror_descent.tex:271–281`). -/
theorem klMirror_cov_iff_quadratic (τ : ℝ) {Λ S Sk Sk1 : Matrix ι ι ℝ}
    (hΛ : Λ.PosDef) (hS : S.PosDef) (hSk : Sk.PosDef) (hSk1 : Sk1.PosDef)
    (hΛS : Commute Λ S) (hΛSk : Commute Λ Sk) (hSSk : Commute S Sk) (hΛSk1 : Commute Λ Sk1) :
    (Λ⁻¹ - Sk1⁻¹)ᵀ * Sk1 * (Λ⁻¹ - Sk1⁻¹) =
        (Λ⁻¹ - τ • S⁻¹ - (1 - τ) • Sk⁻¹)ᵀ * Sk * (Λ⁻¹ - τ • S⁻¹ - (1 - τ) • Sk⁻¹) ↔
      Sk1 ^ 2 - klMirrorQuadCoeff τ Λ S Sk * Sk1 + Λ ^ 2 = 0 := by
  have hcΛiSk1 := isUnit_of_commute_inv hΛ.isUnit hΛSk1
  have hcA : Commute (Λ⁻¹ - τ • S⁻¹) Sk := (isUnit_of_commute_inv hΛ.isUnit hΛSk).sub_left
    ((isUnit_of_commute_inv hS.isUnit hSSk).smul_left τ)
  have hΛm := Matrix.mul_nonsing_inv Λ (det_isUnit hΛ.isUnit)
  have hΛim := Matrix.nonsing_inv_mul Λ (det_isUnit hΛ.isUnit)
  have hSkm := Matrix.nonsing_inv_mul Sk (det_isUnit hSk.isUnit)
  have hSkm' := Matrix.mul_nonsing_inv Sk (det_isUnit hSk.isUnit)
  have hSk1m := Matrix.nonsing_inv_mul Sk1 (det_isUnit hSk1.isUnit)
  have hSk1m' := Matrix.mul_nonsing_inv Sk1 (det_isUnit hSk1.isUnit)
  have hLHS : (Λ⁻¹ - Sk1⁻¹)ᵀ * Sk1 * (Λ⁻¹ - Sk1⁻¹) = Λ⁻¹ ^ 2 * Sk1 - (2 : ℝ) • Λ⁻¹ + Sk1⁻¹ := by
    rw [Matrix.transpose_sub, transpose_eq_of_isHermitian hΛ.inv.isHermitian,
      transpose_eq_of_isHermitian hSk1.inv.isHermitian]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    rw [hSk1m, Matrix.one_mul, Matrix.mul_assoc Λ⁻¹ Sk1 Sk1⁻¹, hSk1m', Matrix.mul_one,
      show Λ⁻¹ * Sk1 * Λ⁻¹ = Λ⁻¹ ^ 2 * Sk1 by
        rw [Matrix.mul_assoc Λ⁻¹ Sk1 Λ⁻¹, hcΛiSk1.symm.eq, ← Matrix.mul_assoc Λ⁻¹ Λ⁻¹ Sk1, ← sq]]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_mul, smul_eq_mul]
    ring
  have hRHS : (Λ⁻¹ - τ • S⁻¹ - (1 - τ) • Sk⁻¹)ᵀ * Sk * (Λ⁻¹ - τ • S⁻¹ - (1 - τ) • Sk⁻¹) =
      (Λ⁻¹ - τ • S⁻¹) ^ 2 * Sk - (2 * (1 - τ)) • Λ⁻¹ + (2 * τ * (1 - τ)) • S⁻¹ +
        (1 - τ) ^ 2 • Sk⁻¹ := by
    have hT : (Λ⁻¹ - τ • S⁻¹ - (1 - τ) • Sk⁻¹)ᵀ = Λ⁻¹ - τ • S⁻¹ - (1 - τ) • Sk⁻¹ := by
      rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
        transpose_eq_of_isHermitian hΛ.inv.isHermitian,
        transpose_eq_of_isHermitian hS.inv.isHermitian,
        transpose_eq_of_isHermitian hSk.inv.isHermitian]
    set A := Λ⁻¹ - τ • S⁻¹
    have hASA : A * Sk * A = A ^ 2 * Sk := by
      rw [Matrix.mul_assoc A Sk A, hcA.symm.eq, ← Matrix.mul_assoc A A Sk, ← sq]
    rw [hT, Matrix.sub_mul _ _ Sk, Matrix.mul_sub, Matrix.sub_mul _ _ A, hASA,
      Matrix.smul_mul, hSkm, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_assoc A Sk Sk⁻¹, hSkm',
      Matrix.smul_mul]
    simp only [A, Matrix.sub_mul, smul_sub, Matrix.smul_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_one,
      Matrix.one_mul, smul_eq_mul]
    ring
  have hΛsq_C : Λ ^ 2 * ((Λ⁻¹ - τ • S⁻¹) ^ 2 * Sk + (2 * τ) • Λ⁻¹ +
      (2 * τ * (1 - τ)) • S⁻¹ + (1 - τ) ^ 2 • Sk⁻¹) = klMirrorQuadCoeff τ Λ S Sk := by
    have hc : Commute Λ (Λ⁻¹ - τ • S⁻¹) := Commute.sub_right
      (by rw [Commute, SemiconjBy, hΛm, hΛim])
      ((isUnit_of_commute_inv hS.isUnit hΛS.symm).symm.smul_right τ)
    have hΛst : Λ * (Λ⁻¹ - τ • S⁻¹) = 1 - τ • (Λ * S⁻¹) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, hΛm]
    have hsq : Λ ^ 2 * (Λ⁻¹ - τ • S⁻¹) ^ 2 = (1 - τ • (Λ * S⁻¹)) ^ 2 := by
      rw [sq, sq, Matrix.mul_assoc, ← Matrix.mul_assoc Λ (Λ⁻¹ - τ • S⁻¹), hc.eq,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hΛst, Matrix.mul_assoc, hΛst, ← sq]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, hsq, Matrix.mul_smul,
      show Λ ^ 2 * Λ⁻¹ = Λ by rw [sq, Matrix.mul_assoc, hΛm, Matrix.mul_one],
      Matrix.mul_smul, Matrix.mul_smul, klMirrorQuadCoeff_def]
  have hΛsq_mul : Λ ^ 2 * Λ⁻¹ ^ 2 = 1 := by
    rw [sq, sq, Matrix.mul_assoc, ← Matrix.mul_assoc Λ Λ⁻¹ Λ⁻¹, hΛm, Matrix.one_mul, hΛm]
  have hΛisq_mul : Λ⁻¹ ^ 2 * Λ ^ 2 = 1 := by
    rw [sq, sq, Matrix.mul_assoc, ← Matrix.mul_assoc Λ⁻¹ Λ Λ, hΛim, Matrix.one_mul, hΛim]
  have hstep1 : Λ⁻¹ ^ 2 * Sk1 - (2 : ℝ) • Λ⁻¹ + Sk1⁻¹ =
        (Λ⁻¹ - τ • S⁻¹) ^ 2 * Sk - (2 * (1 - τ)) • Λ⁻¹ + (2 * τ * (1 - τ)) • S⁻¹ +
          (1 - τ) ^ 2 • Sk⁻¹ ↔
      Λ⁻¹ ^ 2 * Sk1 + Sk1⁻¹ = (Λ⁻¹ - τ • S⁻¹) ^ 2 * Sk + (2 * τ) • Λ⁻¹ +
        (2 * τ * (1 - τ)) • S⁻¹ + (1 - τ) ^ 2 • Sk⁻¹ := by
    have h2 : (2 : ℝ) • Λ⁻¹ - (2 * (1 - τ)) • Λ⁻¹ = (2 * τ) • Λ⁻¹ := by
      rw [← sub_smul]; congr 1; ring
    rw [← sub_eq_zero, ← sub_eq_zero (a := Λ⁻¹ ^ 2 * Sk1 + Sk1⁻¹)]
    rw [show Λ⁻¹ ^ 2 * Sk1 - (2 : ℝ) • Λ⁻¹ + Sk1⁻¹ -
          ((Λ⁻¹ - τ • S⁻¹) ^ 2 * Sk - (2 * (1 - τ)) • Λ⁻¹ + (2 * τ * (1 - τ)) • S⁻¹ +
            (1 - τ) ^ 2 • Sk⁻¹) =
        Λ⁻¹ ^ 2 * Sk1 + Sk1⁻¹ - ((Λ⁻¹ - τ • S⁻¹) ^ 2 * Sk + (2 * τ) • Λ⁻¹ +
          (2 * τ * (1 - τ)) • S⁻¹ + (1 - τ) ^ 2 • Sk⁻¹) by rw [← h2]; abel]
  rw [hLHS, hRHS, hstep1]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : Sk1 + Λ ^ 2 * Sk1⁻¹ = klMirrorQuadCoeff τ Λ S Sk := by
      have h' := congrArg (Λ ^ 2 * ·) h
      rwa [Matrix.mul_add, ← Matrix.mul_assoc, hΛsq_mul, Matrix.one_mul, hΛsq_C] at h'
    have h3 := congrArg (· * Sk1) h2
    rw [Matrix.add_mul, Matrix.mul_assoc, hSk1m, Matrix.mul_one, ← sq] at h3
    rw [← h3]; abel
  · have h1 : Sk1 ^ 2 + Λ ^ 2 = klMirrorQuadCoeff τ Λ S Sk * Sk1 :=
      sub_eq_zero.1 (by simpa only [sub_add_eq_add_sub] using h)
    have h2 : Sk1 + Λ ^ 2 * Sk1⁻¹ = klMirrorQuadCoeff τ Λ S Sk := by
      have h' := congrArg (· * Sk1⁻¹) h1.symm
      rw [Matrix.mul_assoc, hSk1m', Matrix.mul_one, Matrix.add_mul, sq, Matrix.mul_assoc,
        hSk1m', Matrix.mul_one] at h'; exact h'.symm
    have h' := congrArg (Λ⁻¹ ^ 2 * ·) h2
    rwa [Matrix.mul_add, ← Matrix.mul_assoc, hΛisq_mul, Matrix.one_mul, ← hΛsq_C,
      ← Matrix.mul_assoc, hΛisq_mul, Matrix.one_mul] at h'

private lemma commuting_quadratic_matrix_sol {C Λ : Matrix ι ι ℝ}
    (hΛ : Λ.PosDef) (hC_ge : (2 : ℝ) • Λ ≤ C) (hcCΛ : Commute C Λ) :
    (C ^ 2 - 4 • Λ ^ 2).PosSemidef ∧
    ((1 / 2 : ℝ) • (C + CFC.sqrt (C ^ 2 - 4 • Λ ^ 2))).PosDef ∧
    Commute Λ ((1 / 2 : ℝ) • (C + CFC.sqrt (C ^ 2 - 4 • Λ ^ 2))) ∧
    ((1 / 2 : ℝ) • (C + CFC.sqrt (C ^ 2 - 4 • Λ ^ 2))) ^ 2 -
      C * ((1 / 2 : ℝ) • (C + CFC.sqrt (C ^ 2 - 4 • Λ ^ 2))) + Λ ^ 2 = 0 := by
  have hsub : (C - (2 : ℝ) • Λ).PosSemidef := Matrix.le_iff.1 hC_ge
  have hC_pd : C.PosDef := (show C = (C - (2 : ℝ) • Λ) + (2 : ℝ) • Λ by abel) ▸
    (hΛ.smul (by norm_num : (0 : ℝ) < 2)).posSemidef_add hsub
  have hCp_pd : (C + (2 : ℝ) • Λ).PosDef := by
    have h4 : C + (2 : ℝ) • Λ = (C - (2 : ℝ) • Λ) + (4 : ℝ) • Λ := by
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    exact h4 ▸ (hΛ.smul (by norm_num : (0 : ℝ) < 4)).posSemidef_add hsub
  have hc1 : Commute C (C + (2 : ℝ) • Λ) := (Commute.refl C).add_right (hcCΛ.smul_right 2)
  have hc2 : Commute ((2 : ℝ) • Λ) (C + (2 : ℝ) • Λ) :=
    (hcCΛ.symm.smul_left 2).add_right (Commute.refl _)
  have hcR : Commute (CFC.sqrt (C + (2 : ℝ) • Λ)) (C - (2 : ℝ) • Λ) := by
    rw [CFC.sqrt_eq_cfc]; exact (hc1.symm.sub_right hc2.symm).cfc_nnreal NNReal.sqrt
  have hfact : C ^ 2 - 4 • Λ ^ 2 = (C - (2 : ℝ) • Λ) * (C + (2 : ℝ) • Λ) := by
    rw [sq, sq, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, hcCΛ.eq, smul_smul]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hdisc : (C ^ 2 - 4 • Λ ^ 2).PosSemidef := by
    let R := CFC.sqrt (C + (2 : ℝ) • Λ)
    have hR_H : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).isHermitian.eq
    have hR_sq : R * R = C + (2 : ℝ) • Λ := CFC.sqrt_mul_sqrt_self _ hCp_pd.posSemidef.nonneg
    have heq : C ^ 2 - 4 • Λ ^ 2 = Rᴴ * (C - (2 : ℝ) • Λ) * R := by
      rw [hR_H, hfact, ← hR_sq, ← Matrix.mul_assoc, hcR.symm.eq, Matrix.mul_assoc]
    exact heq ▸ hsub.conjTranspose_mul_mul_same R
  set D := CFC.sqrt (C ^ 2 - 4 • Λ ^ 2)
  have hD_psd : D.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)
  have hcDΛ : Commute D Λ := by
    dsimp only [D]; rw [CFC.sqrt_eq_cfc]
    exact ((hcCΛ.pow_left 2).sub_left ((Commute.refl Λ).pow_left 2 |>.smul_left 4)).cfc_nnreal
      NNReal.sqrt
  have hcCD : Commute C D := by
    have h : Commute D C := by
      dsimp only [D]; rw [CFC.sqrt_eq_cfc]
      exact (((Commute.refl C).pow_left 2).sub_left
        ((hcCΛ.pow_right 2).symm.smul_left 4)).cfc_nnreal NNReal.sqrt
    exact h.symm
  have hDsq : D * D = C ^ 2 - 4 • Λ ^ 2 := CFC.sqrt_mul_sqrt_self _ hdisc.nonneg
  have hquad : ((1 / 2 : ℝ) • (C + D)) ^ 2 - C * ((1 / 2 : ℝ) • (C + D)) + Λ ^ 2 = 0 := by
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← sq C, hcCD.symm.eq, hDsq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  exact ⟨hdisc, (hC_pd.add_posSemidef hD_psd).smul (by norm_num : (0 : ℝ) < 1 / 2),
    (hcCΛ.symm.add_right hcDΛ.symm).smul_right (1 / 2 : ℝ), hquad⟩

/-- For commuting SPD matrices `Λ, S, Sk`, `2 • Λ ≤ klMirrorQuadCoeff`, `C^2 - 4 • Λ^2` is PSD,
and `klMirrorNextCovComm` is SPD, commutes with `Λ`, and solves `Sk1^2 - C * Sk1 + Λ^2 = 0`. -/
theorem klMirrorNextCovComm_posDef_and_solves (τ : ℝ) {Λ S Sk : Matrix ι ι ℝ}
    (hΛ : Λ.PosDef) (hS : S.PosDef) (hSk : Sk.PosDef)
    (hΛS : Commute Λ S) (hΛSk : Commute Λ Sk) (hSSk : Commute S Sk) :
    (2 : ℝ) • Λ ≤ klMirrorQuadCoeff τ Λ S Sk ∧
      (klMirrorQuadCoeff τ Λ S Sk ^ 2 - 4 • Λ ^ 2).PosSemidef ∧
      (klMirrorNextCovComm τ Λ S Sk).PosDef ∧
      Commute Λ (klMirrorNextCovComm τ Λ S Sk) ∧
      klMirrorNextCovComm τ Λ S Sk ^ 2 -
        klMirrorQuadCoeff τ Λ S Sk * klMirrorNextCovComm τ Λ S Sk + Λ ^ 2 = 0 := by
  have hcΛSi := (isUnit_of_commute_inv hS.isUnit hΛS.symm).symm
  have hcSiΛ := isUnit_of_commute_inv hS.isUnit hΛS.symm
  have hcSkiΛ := isUnit_of_commute_inv hSk.isUnit hΛSk.symm
  have hcSΛ : Commute (CFC.sqrt Sk) Λ := by
    rw [CFC.sqrt_eq_cfc]; exact hΛSk.symm.cfc_nnreal NNReal.sqrt
  have hcSSi : Commute (CFC.sqrt Sk) S⁻¹ := by
    rw [CFC.sqrt_eq_cfc]; exact (isUnit_of_commute_inv hS.isUnit hSSk).symm.cfc_nnreal NNReal.sqrt
  have hSsq : CFC.sqrt Sk * CFC.sqrt Sk = Sk := CFC.sqrt_mul_sqrt_self Sk hSk.posSemidef.nonneg
  have hS_unit : IsUnit (CFC.sqrt Sk) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0; have hp := hSk.det_pos; rw [← hSsq, Matrix.det_mul, h0, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hS_hd := det_isUnit hS_unit
  have hcSi_sqrt := isUnit_of_commute_inv hS_unit hcSΛ
  have hc1S : Commute (1 - τ • (Λ * S⁻¹)) (CFC.sqrt Sk) :=
    Commute.sub_left (Commute.one_left _) ((hcSΛ.symm.mul_left hcSSi.symm).smul_left τ)
  have hcΛ1 : Commute Λ (1 - τ • (Λ * S⁻¹)) :=
    Commute.sub_right (Commute.one_right _) ((Commute.refl Λ).mul_right hcΛSi |>.smul_right τ)
  let A := (1 - τ • (Λ * S⁻¹)) * CFC.sqrt Sk
  let B := (1 - τ) • (Λ * (CFC.sqrt Sk)⁻¹)
  have hST := transpose_eq_of_isHermitian
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Sk)).isHermitian
  have hAT : Aᵀ = A := by
    have h1 : (Λ * S⁻¹)ᵀ = Λ * S⁻¹ := by
      rw [Matrix.transpose_mul, transpose_eq_of_isHermitian hΛ.isHermitian,
        transpose_eq_of_isHermitian hS.inv.isHermitian, hcΛSi.eq]
    rw [show A = (1 - τ • (Λ * S⁻¹)) * CFC.sqrt Sk from rfl, Matrix.transpose_mul, hST,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, h1, hc1S.eq]
  have hBT : Bᵀ = B := by
    rw [show B = (1 - τ) • (Λ * (CFC.sqrt Sk)⁻¹) from rfl, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hST,
      transpose_eq_of_isHermitian hΛ.isHermitian, hcSi_sqrt.eq]
  have hSinv : (CFC.sqrt Sk)⁻¹ * (CFC.sqrt Sk)⁻¹ = Sk⁻¹ := by
    apply Eq.symm; apply Matrix.inv_eq_left_inv
    conv_lhs => rhs; rw [← hSsq]
    rw [← Matrix.mul_assoc ((CFC.sqrt Sk)⁻¹ * (CFC.sqrt Sk)⁻¹) (CFC.sqrt Sk) (CFC.sqrt Sk),
      Matrix.mul_assoc (CFC.sqrt Sk)⁻¹ (CFC.sqrt Sk)⁻¹ (CFC.sqrt Sk),
      Matrix.nonsing_inv_mul _ hS_hd, Matrix.mul_one, Matrix.nonsing_inv_mul _ hS_hd]
  have hAA : A * A = (1 - τ • (Λ * S⁻¹)) ^ 2 * Sk := by
    rw [show A = (1 - τ • (Λ * S⁻¹)) * CFC.sqrt Sk from rfl, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt Sk), hc1S.symm.eq, sq]; simp only [Matrix.mul_assoc, hSsq]
  have hBB : B * B = (1 - τ) ^ 2 • (Λ ^ 2 * Sk⁻¹) := by
    dsimp only [B]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]; congr 1
    calc Λ * (CFC.sqrt Sk)⁻¹ * (Λ * (CFC.sqrt Sk)⁻¹)
        = Λ * ((CFC.sqrt Sk)⁻¹ * Λ) * (CFC.sqrt Sk)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Λ * (Λ * (CFC.sqrt Sk)⁻¹) * (CFC.sqrt Sk)⁻¹ := by rw [hcSi_sqrt.eq]
      _ = (Λ * Λ) * ((CFC.sqrt Sk)⁻¹ * (CFC.sqrt Sk)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Λ ^ 2 * Sk⁻¹ := by rw [← sq, hSinv]
  have hAB : A * B = (1 - τ) • (Λ - τ • (Λ ^ 2 * S⁻¹)) := by
    rw [show B = (1 - τ) • (Λ * (CFC.sqrt Sk)⁻¹) from rfl, Matrix.mul_smul]; congr 1
    calc (1 - τ • (Λ * S⁻¹)) * CFC.sqrt Sk * (Λ * (CFC.sqrt Sk)⁻¹)
        = (1 - τ • (Λ * S⁻¹)) * (CFC.sqrt Sk * Λ * (CFC.sqrt Sk)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = (1 - τ • (Λ * S⁻¹)) * (Λ * (CFC.sqrt Sk * (CFC.sqrt Sk)⁻¹)) := by
          rw [hcSΛ.eq, Matrix.mul_assoc]
      _ = (1 - τ • (Λ * S⁻¹)) * Λ := by rw [Matrix.mul_nonsing_inv _ hS_hd, Matrix.mul_one]
      _ = Λ - τ • (Λ ^ 2 * S⁻¹) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sq, Matrix.mul_assoc, hcΛSi.symm.eq,
            ← Matrix.mul_assoc]
  have hBA : B * A = (1 - τ) • (Λ - τ • (Λ ^ 2 * S⁻¹)) := by
    rw [show B = (1 - τ) • (Λ * (CFC.sqrt Sk)⁻¹) from rfl, Matrix.smul_mul]; congr 1
    calc Λ * (CFC.sqrt Sk)⁻¹ * ((1 - τ • (Λ * S⁻¹)) * CFC.sqrt Sk)
        = Λ * ((CFC.sqrt Sk)⁻¹ * CFC.sqrt Sk * (1 - τ • (Λ * S⁻¹))) := by
          rw [hc1S.eq]; simp only [Matrix.mul_assoc]
      _ = Λ * (1 - τ • (Λ * S⁻¹)) := by rw [Matrix.nonsing_inv_mul _ hS_hd, Matrix.one_mul]
      _ = Λ - τ • (Λ ^ 2 * S⁻¹) := by
          rw [hcΛ1.eq, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sq, Matrix.mul_assoc,
            hcΛSi.symm.eq, ← Matrix.mul_assoc]
  have hCsub : klMirrorQuadCoeff τ Λ S Sk - (2 : ℝ) • Λ = (A - B) * (A - B)ᵀ := by
    rw [Matrix.transpose_sub, hAT, hBT, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hAA, hBB,
      hAB, hBA, klMirrorQuadCoeff_def]; simp only [smul_sub, smul_smul]
    rw [show (2 : ℝ) • Λ = (1 - τ) • Λ + (1 - τ) • Λ + (2 * τ) • Λ by
        rw [← add_smul, ← add_smul]; congr 1; ring,
      show (2 * τ * (1 - τ)) • (Λ ^ 2 * S⁻¹) =
        ((1 - τ) * τ) • (Λ ^ 2 * S⁻¹) + ((1 - τ) * τ) • (Λ ^ 2 * S⁻¹) by
        rw [← add_smul]; ring_nf]; abel
  have hle : (2 : ℝ) • Λ ≤ klMirrorQuadCoeff τ Λ S Sk := by
    rw [Matrix.le_iff, hCsub]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (A - B)
  have hcCΛ : Commute (klMirrorQuadCoeff τ Λ S Sk) Λ :=
    (((hcΛ1.symm.pow_left 2).mul_left hΛSk.symm).add_left ((Commute.refl Λ).smul_left _)).add_left
      ((((Commute.refl Λ).pow_left 2).mul_left hcSiΛ).smul_left _) |>.add_left
      ((((Commute.refl Λ).pow_left 2).mul_left hcSkiΛ).smul_left _)
  obtain ⟨h1, h2, h3, h4⟩ := commuting_quadratic_matrix_sol hΛ hle hcCΛ
  exact ⟨hle, h1, h2, h3, h4⟩

end KLMirror

end Papers.arxiv_2406_08938
