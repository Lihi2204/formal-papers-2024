module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charita Dellaporta, Patrick O'Hara,
   Theodoros Damoulas, "Decision Making under the Exponential Family: Distributionally Robust
   Optimisation with Bayesian Ambiguity Sets", arXiv:2411.16829 (v2),
   https://arxiv.org/abs/2411.16829. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2411_16829.ExponentialFamily
public import Papers.arxiv_2411_16829.MatrixLogDet
public import Papers.arxiv_2411_16829.NormalGamma

import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Multivariate Normal Exponential Family and Normal-Inverse-Wishart Calculus

This module formalizes the multivariate normal natural exponential-family parameterization and
Normal-Inverse-Wishart (NIW) conjugate calculus from Appendix A.3 (Corollary A.4) of
`arXiv:2411.16829v2` under standard Lean axioms:

1. **NIW Log-Normalizer Calculus**: `mvnLogPartition`, `mvnNIWExpectedEta1`,
   `mvnNIWExpectedEta2`, `mvnNIWNegLogZ`, partial derivatives wrt $\tau_1$, $\tau_2$, and $\nu$
   (`hasGradientAt_mvnNIWNegLogZ_tau1`, `hasFDerivAt_mvnNIWNegLogZ_tau2`,
   `hasGradientAt_mvnNIWNegLogZ_tau2`, `hasDerivAt_mvnNIWNegLogZ_nu`), the excess log-partition
   gap `mvnNIWGap`, positivity `mvnNIWGap_pos`, the 1D reduction
   `mvnNIWGap_one_eq_gaussUnknownVarGap`, the counterexample
   `mvn_displayed_gap_eq_logPartition_and_can_be_neg` to the statement display printing
   $A(\hat{\eta})$, and the well-specified tolerance formula `mvnNIW_tolerance_eq`.
2. **Symmetric Exponential-Family Representation**: `MvnNatSpace`, `mvnNatDomain`,
   `isOpen_mvnNatDomain`, `mvnBase`, `mvnSuffStat`, `mvnSymmLogPartition`, `mvnNatParam`,
   `mvn_expFamily_integrable`, `mvn_expFamily_norm`, and `multivariateGaussian_eq_expFamilyMeasure`.

## Main declarations

- `Papers.arxiv_2411_16829.mvnLogPartition`, `Papers.arxiv_2411_16829.mvnNIWNegLogZ`,
  `Papers.arxiv_2411_16829.hasGradientAt_mvnNIWNegLogZ_tau1`,
  `Papers.arxiv_2411_16829.hasFDerivAt_mvnNIWNegLogZ_tau2`,
  `Papers.arxiv_2411_16829.hasGradientAt_mvnNIWNegLogZ_tau2`,
  `Papers.arxiv_2411_16829.hasDerivAt_mvnNIWNegLogZ_nu`,
  `Papers.arxiv_2411_16829.mvnNIWGap`, `Papers.arxiv_2411_16829.mvnNIW_gap_eq`,
  `Papers.arxiv_2411_16829.mvnNIWGap_pos`,
  `Papers.arxiv_2411_16829.mvnNIWGap_one_eq_gaussUnknownVarGap`,
  `Papers.arxiv_2411_16829.mvn_displayed_gap_eq_logPartition_and_can_be_neg`,
  `Papers.arxiv_2411_16829.mvnNIW_tolerance_eq`.
- `Papers.arxiv_2411_16829.MvnNatSpace`, `Papers.arxiv_2411_16829.mvnNatDomain`,
  `Papers.arxiv_2411_16829.isOpen_mvnNatDomain`, `Papers.arxiv_2411_16829.mvnBase`,
  `Papers.arxiv_2411_16829.mvnSuffStat`, `Papers.arxiv_2411_16829.mvnSymmLogPartition`,
  `Papers.arxiv_2411_16829.mvnNatParam`,
  `Papers.arxiv_2411_16829.multivariateGaussian_eq_expFamilyMeasure`.

## Source correspondence

- Appendix A.3, Corollary A.4 (`\label{cor:mvn}`, `dro_bas.tex` lines 1193–1393).

## Formalization Notes

1. **Appendix A.3, Corollary A.4 statement display (`dro_bas.tex`, line 1225) vs. proof
   (`line 1369`)**: the statement display prints $A(\hat{\eta})$ from proof `line 1361` instead of
   $G(\tau, \nu) = \frac{D}{2}\ln\frac{\kappa - D - 2}{2} -
   \frac{1}{2}\psi_D\bigl(\frac{\kappa - D - 2}{2}\bigr) + \frac{D}{2\kappa}$ derived at
   `line 1369` and used at `line 1390`. Both the repaired formula (`mvnNIW_gap_eq`,
   `mvnNIWGap_pos`) and a counterexample showing $A(\hat{\eta})$ can be strictly negative
   (`mvn_displayed_gap_eq_logPartition_and_can_be_neg`) are proved under standard Lean axioms.
-/

public section

open Filter Function InnerProductSpace InformationTheory MeasureTheory Matrix ProbabilityTheory
open Real Set TauCeti TauCeti.Probability
open scoped ENNReal Gradient Matrix.Norms.Frobenius MatrixOrder NNReal RealInnerProductSpace
open scoped Topology

namespace Papers.arxiv_2411_16829

section MultivariateNormalNIW
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Log-partition function $A(\eta_1, \eta_2) = -\frac{1}{2}\ln \det(-2\eta_2) -
\frac{1}{4}\langle \eta_1, \eta_2^{-1}\eta_1\rangle$ of the multivariate normal family. -/
noncomputable def mvnLogPartition (η₁ : EuclideanSpace ℝ ι) (η₂ : Matrix ι ι ℝ) : ℝ :=
  -2⁻¹ * Real.log ((-2 : ℝ) • η₂).det - 4⁻¹ * ⟪η₁, η₂⁻¹.toEuclideanLin η₁⟫
theorem mvnLogPartition_def (η₁ : EuclideanSpace ℝ ι) (η₂ : Matrix ι ι ℝ) :
    mvnLogPartition η₁ η₂ =
      -2⁻¹ * Real.log ((-2 : ℝ) • η₂).det - 4⁻¹ * ⟪η₁, η₂⁻¹.toEuclideanLin η₁⟫ := by rfl
@[simp, grind =] theorem mvnLogPartition_apply (η₁ : EuclideanSpace ℝ ι) (η₂ : Matrix ι ι ℝ) :
    mvnLogPartition η₁ η₂ =
      -2⁻¹ * Real.log ((-2 : ℝ) • η₂).det - 4⁻¹ * ⟪η₁, η₂⁻¹.toEuclideanLin η₁⟫ := by rfl

/-- Expected first natural parameter $\hat{\eta}_1 = (\kappa - D - 2)\Psi^{-1}\mu$. -/
noncomputable def mvnNIWExpectedEta1 (κ : ℝ) (μ : EuclideanSpace ℝ ι) (Ψ : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι := (κ - (Fintype.card ι : ℝ) - 2) • Ψ⁻¹.toEuclideanLin μ
theorem mvnNIWExpectedEta1_def (κ : ℝ) (μ : EuclideanSpace ℝ ι) (Ψ : Matrix ι ι ℝ) :
    mvnNIWExpectedEta1 κ μ Ψ = (κ - (Fintype.card ι : ℝ) - 2) • Ψ⁻¹.toEuclideanLin μ := by rfl
@[simp, grind =] theorem mvnNIWExpectedEta1_apply (κ : ℝ) (μ : EuclideanSpace ℝ ι)
    (Ψ : Matrix ι ι ℝ) :
    mvnNIWExpectedEta1 κ μ Ψ = (κ - (Fintype.card ι : ℝ) - 2) • Ψ⁻¹.toEuclideanLin μ := by rfl

/-- Expected second natural parameter
$\hat{\eta}_2 = -\frac{1}{2}(\kappa - D - 2)(\Psi^{-1})^\top$. -/
noncomputable def mvnNIWExpectedEta2 (κ : ℝ) (Ψ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (-2⁻¹ * (κ - (Fintype.card ι : ℝ) - 2)) • (Ψ⁻¹)ᵀ
theorem mvnNIWExpectedEta2_def (κ : ℝ) (Ψ : Matrix ι ι ℝ) :
    mvnNIWExpectedEta2 κ Ψ = (-2⁻¹ * (κ - (Fintype.card ι : ℝ) - 2)) • (Ψ⁻¹)ᵀ := by rfl
@[simp, grind =] theorem mvnNIWExpectedEta2_apply (κ : ℝ) (Ψ : Matrix ι ι ℝ) :
    mvnNIWExpectedEta2 κ Ψ = (-2⁻¹ * (κ - (Fintype.card ι : ℝ) - 2)) • (Ψ⁻¹)ᵀ := by rfl

/-- For symmetric $\Psi$, `mvnNIWExpectedEta2 κ Ψ` simplifies without transpose. -/
theorem mvnNIWExpectedEta2_of_isSymm (κ : ℝ) {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.IsSymm) :
    mvnNIWExpectedEta2 κ Ψ = (-2⁻¹ * (κ - (Fintype.card ι : ℝ) - 2)) • Ψ⁻¹ := by
  rw [mvnNIWExpectedEta2_def, hΨ.inv]

/-- Negative log-normalizer $-\ln Z(\tau_1, \tau_2, \nu)$ of the NIW conjugate family. -/
noncomputable def mvnNIWNegLogZ (D : ℕ) (τ₁ : EuclideanSpace ℝ ι) (τ₂ : Matrix ι ι ℝ) (ν : ℝ) :
    ℝ :=
  -((D : ℝ) / 2) * (ν - (D : ℝ) - 2) * Real.log 2 -
    Real.log (TauCeti.multivariateGamma D ((ν - (D : ℝ) - 2) / 2)) -
    ((D : ℝ) / 2) * Real.log (2 * π) + ((D : ℝ) / 2) * Real.log ν +
    2⁻¹ * (ν - (D : ℝ) - 2) * Real.log (τ₂ - ν⁻¹ • outerVec τ₁).det
theorem mvnNIWNegLogZ_def (D : ℕ) (τ₁ : EuclideanSpace ℝ ι) (τ₂ : Matrix ι ι ℝ) (ν : ℝ) :
    mvnNIWNegLogZ D τ₁ τ₂ ν =
      -((D : ℝ) / 2) * (ν - (D : ℝ) - 2) * Real.log 2 -
        Real.log (TauCeti.multivariateGamma D ((ν - (D : ℝ) - 2) / 2)) -
        ((D : ℝ) / 2) * Real.log (2 * π) + ((D : ℝ) / 2) * Real.log ν +
        2⁻¹ * (ν - (D : ℝ) - 2) * Real.log (τ₂ - ν⁻¹ • outerVec τ₁).det := by rfl
@[simp, grind =] theorem mvnNIWNegLogZ_apply (D : ℕ) (τ₁ : EuclideanSpace ℝ ι)
    (τ₂ : Matrix ι ι ℝ) (ν : ℝ) :
    mvnNIWNegLogZ D τ₁ τ₂ ν =
      -((D : ℝ) / 2) * (ν - (D : ℝ) - 2) * Real.log 2 -
        Real.log (TauCeti.multivariateGamma D ((ν - (D : ℝ) - 2) / 2)) -
        ((D : ℝ) / 2) * Real.log (2 * π) + ((D : ℝ) / 2) * Real.log ν +
        2⁻¹ * (ν - (D : ℝ) - 2) * Real.log (τ₂ - ν⁻¹ • outerVec τ₁).det := by rfl

/-- Gradient of $-\ln Z(\tau_1, \tau_2, \nu)$ wrt $\tau_1$ equals $-\hat{\eta}_1$. -/
theorem hasGradientAt_mvnNIWNegLogZ_tau1 {κ : ℝ} (hκ : 0 < κ) (μ : EuclideanSpace ℝ ι)
    {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    HasGradientAt (fun t₁ : EuclideanSpace ℝ ι ↦
        mvnNIWNegLogZ (Fintype.card ι) t₁ (κ • outerVec μ + Ψ) κ)
      (-mvnNIWExpectedEta1 κ μ Ψ) (κ • μ) := by
  set D := Fintype.card ι; set τ₂ := κ • outerVec μ + Ψ
  have hτ₂_sym : τ₂.IsSymm := (isSymm_outerVec μ).smul κ |>.add hΨ.isHermitian
  have hschur : τ₂ - κ⁻¹ • outerVec (κ • μ) = Ψ := mvnNIW_schur_eq_psi hκ.ne' μ Ψ
  have houter_pd : (outerVec μ).PosSemidef := by
    rw [outerVec_def]; exact Matrix.posSemidef_vecMulVec_self_star μ.ofLp
  have hτ₂_pd : τ₂.PosDef := Matrix.PosDef.posSemidef_add (houter_pd.smul hκ.le) hΨ
  have hτ₂_unit : IsUnit τ₂.det := isUnit_iff_ne_zero.mpr hτ₂_pd.det_pos.ne'
  let s : ℝ := √(κ⁻¹); have hs_sq : s ^ 2 = κ⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hκ.le)
  have houter_s : ∀ t₁ : EuclideanSpace ℝ ι, κ⁻¹ • outerVec t₁ = outerVec (s • t₁) := fun t₁ ↦ by
    rw [outerVec_smul, hs_sq]
  have h1_sub : 1 - ⟪s • (κ • μ), τ₂⁻¹.toEuclideanLin (s • (κ • μ))⟫ ≠ 0 := by
    have hdet_eq := det_sub_outerVec hτ₂_unit (s • (κ • μ)); rw [← houter_s, hschur] at hdet_eq
    intro hzero; rw [hzero, mul_zero] at hdet_eq; exact hΨ.det_pos.ne' hdet_eq
  have hgrad := hasGradientAt_log_det_sub_outerVec_of_isSymm hτ₂_sym hτ₂_unit h1_sub
  rw [hasGradientAt_iff_hasFDerivAt] at hgrad ⊢
  have hmain : HasFDerivAt (fun t₁ : EuclideanSpace ℝ ι ↦ mvnNIWNegLogZ D t₁ τ₂ κ) _ (κ • μ) :=
    (((hgrad.comp (κ • μ) ((hasFDerivAt_id (κ • μ)).const_smul s)).const_mul
      (2⁻¹ * (κ - (D : ℝ) - 2))).const_add (-((D : ℝ) / 2) * (κ - (D : ℝ) - 2) * Real.log 2 -
        Real.log (TauCeti.multivariateGamma D ((κ - (D : ℝ) - 2) / 2)) -
        ((D : ℝ) / 2) * Real.log (2 * π) + ((D : ℝ) / 2) * Real.log κ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t₁ ↦ by
        simp only [Function.comp_def, ← houter_s, mvnNIWNegLogZ_def])
  refine hmain.congr_fderiv ?_
  ext v; simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, toDual_apply_apply]
  rw [← houter_s, hschur, mvnNIWExpectedEta1_def, LinearMap.map_smul, LinearMap.map_smul,
    inner_neg_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
    RCLike.conj_to_real]
  have hs2 : s * (s * κ) = 1 := by
    calc s * (s * κ) = s ^ 2 * κ := by ring
      _ = 1 := by rw [hs_sq, inv_mul_cancel₀ hκ.ne']
  calc 2⁻¹ * (κ - (D : ℝ) - 2) * (-2 * (s * (κ * (s * ⟪Ψ⁻¹.toEuclideanLin μ, v⟫))))
      = -((κ - (D : ℝ) - 2) * ((s * (s * κ)) * ⟪Ψ⁻¹.toEuclideanLin μ, v⟫)) := by ring
    _ = -((κ - (D : ℝ) - 2) * ⟪Ψ⁻¹.toEuclideanLin μ, v⟫) := by rw [hs2, one_mul]

/-- Matrix Fréchet derivative of $-\ln Z(\tau_1, \tau_2, \nu)$ wrt $\tau_2$. -/
theorem hasFDerivAt_mvnNIWNegLogZ_tau2 {κ : ℝ} (hκ : 0 < κ) (μ : EuclideanSpace ℝ ι)
    {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    let D := Fintype.card ι
    HasFDerivAt (fun T₂ : Matrix ι ι ℝ ↦ mvnNIWNegLogZ D (κ • μ) T₂ κ)
      ((2⁻¹ * (κ - (D : ℝ) - 2)) • matrixMulTraceCLM Ψ⁻¹) (κ • outerVec μ + Ψ) := by
  intro D; set τ₂ : Matrix ι ι ℝ := κ • outerVec μ + Ψ
  let A : Matrix ι ι ℝ := κ⁻¹ • outerVec (κ • μ)
  have hlog : HasFDerivAt (fun X : Matrix ι ι ℝ ↦ Real.log X.det)
      (matrixMulTraceCLM Ψ⁻¹) (τ₂ - A) := by
    rw [mvnNIW_schur_eq_psi hκ.ne' μ Ψ]
    exact hasFDerivAt_log_det (isUnit_iff_ne_zero.mpr hΨ.det_pos.ne')
  have htot := ((hlog.comp τ₂ ((hasFDerivAt_id τ₂).sub_const A)).const_mul
    (2⁻¹ * (κ - (D : ℝ) - 2))).const_add (-((D : ℝ) / 2) * (κ - (D : ℝ) - 2) * Real.log 2 -
      Real.log (TauCeti.multivariateGamma D ((κ - (D : ℝ) - 2) / 2)) -
      ((D : ℝ) / 2) * Real.log (2 * π) + ((D : ℝ) / 2) * Real.log κ)
  exact (htot.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
    (by ext H; rfl)

/-- Frobenius gradient of $-\ln Z(\tau_1, \tau_2, \nu)$ wrt vectorized $\tau_2$. -/
theorem hasGradientAt_mvnNIWNegLogZ_tau2 {κ : ℝ} (hκ : 0 < κ) (μ : EuclideanSpace ℝ ι)
    {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    HasGradientAt (fun v₂ : EuclideanSpace ℝ (ι × ι) ↦
        mvnNIWNegLogZ (Fintype.card ι) (κ • μ) (vecToMat v₂) κ)
      (matToVec (-mvnNIWExpectedEta2 κ Ψ)) (matToVec (κ • outerVec μ + Ψ)) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf := hasFDerivAt_mvnNIWNegLogZ_tau2 hκ μ hΨ
  rw [← vecToMat_matToVec (κ • outerVec μ + Ψ), ← vecToMatCLM_apply] at hf
  have hcomp := hf.comp (matToVec (κ • outerVec μ + Ψ)) vecToMatCLM.hasFDerivAt
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp only [Function.comp_def, vecToMatCLM_apply])).congr_fderiv ?_
  ext w; change ((2⁻¹ * (κ - (Fintype.card ι : ℝ) - 2)) • matrixMulTraceCLM Ψ⁻¹)
      (vecToMatCLM w) =
    (toDual ℝ (EuclideanSpace ℝ (ι × ι)) (matToVec (-mvnNIWExpectedEta2 κ Ψ))) w
  simp [vecToMatCLM_apply, inner_matToVec_eq_trace_mul]

/-- Partial derivative of $-\ln Z(\tau_1, \tau_2, \nu)$ wrt $\nu$. -/
theorem hasDerivAt_mvnNIWNegLogZ_nu {κ : ℝ} (hκ : 0 < κ)
    (ha : (((Fintype.card ι : ℝ) - 1) / 2) < (κ - (Fintype.card ι : ℝ) - 2) / 2)
    (μ : EuclideanSpace ℝ ι) {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    let D := Fintype.card ι
    HasDerivAt (fun ν : ℝ ↦ mvnNIWNegLogZ D (κ • μ) (κ • outerVec μ + Ψ) ν)
      (-((D : ℝ) / 2) * Real.log 2 - 2⁻¹ * multivariateDigamma D ((κ - (D : ℝ) - 2) / 2) +
        (D : ℝ) / (2 * κ) + 2⁻¹ * Real.log Ψ.det +
        ((κ - (D : ℝ) - 2) / 2) * ⟪μ, Ψ⁻¹.toEuclideanLin μ⟫) κ := by
  intro D; have hΨ_unit : IsUnit Ψ.det := isUnit_iff_ne_zero.mpr hΨ.det_pos.ne'
  set q : ℝ := ⟪μ, Ψ⁻¹.toEuclideanLin μ⟫
  have hdet_eq : ∀ ν : ℝ, ((κ • outerVec μ + Ψ) - ν⁻¹ • outerVec (κ • μ)).det =
      Ψ.det * (1 - (κ ^ 2 * ν⁻¹ - κ) * q) := fun ν ↦ by
    rw [show (κ • outerVec μ + Ψ) - ν⁻¹ • outerVec (κ • μ) =
        Ψ - (κ ^ 2 * ν⁻¹ - κ) • outerVec μ by
          rw [outerVec_smul, smul_smul, mul_comm ν⁻¹, sub_smul]; abel,
      det_sub_smul_outerVec hΨ_unit]
  have hlin : HasDerivAt (fun ν : ℝ ↦ ν - (D : ℝ) - 2) 1 κ :=
    ((hasDerivAt_id' κ).sub_const (D : ℝ)).sub_const 2
  have hdet_at_κ : ((κ • outerVec μ + Ψ) - κ⁻¹ • outerVec (κ • μ)).det = Ψ.det := by
    rw [mvnNIW_schur_eq_psi hκ.ne' μ Ψ]
  have hdet_deriv := (((((hasDerivAt_inv hκ.ne').const_mul (κ ^ 2)).sub_const κ).mul_const
    q).const_sub 1).const_mul Ψ.det |>.congr_of_eventuallyEq (Eventually.of_forall hdet_eq)
  have htot := ((((((hlin.const_mul (-((D : ℝ) / 2))).mul_const (Real.log 2)).sub
    (HasDerivAt.comp κ (hasDerivAt_log_multivariateGamma ha) (hlin.div_const 2))).sub_const
      (((D : ℝ) / 2) * Real.log (2 * π))).add
    ((Real.hasDerivAt_log hκ.ne').const_mul ((D : ℝ) / 2))).add
    ((hlin.const_mul (2⁻¹ : ℝ)).mul (hdet_deriv.log
      (by rw [hdet_at_κ]; exact hΨ.det_pos.ne')))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  refine htot.congr_deriv ?_; rw [hdet_at_κ]; field_simp [hκ.ne', hΨ.det_pos.ne']; ring

/-- Closed form of $A(\hat{\eta})$ at the NIW posterior expected natural parameters. -/
noncomputable def mvnLogPartitionAtExpected (D : ℕ) (κ : ℝ) (μ : EuclideanSpace ℝ ι)
    (Ψ : Matrix ι ι ℝ) : ℝ :=
  -((D : ℝ) / 2) * Real.log (κ - (D : ℝ) - 2) - 2⁻¹ * Real.log (Ψ⁻¹).det +
    2⁻¹ * (κ - (D : ℝ) - 2) * ⟪μ, Ψ⁻¹.toEuclideanLin μ⟫
theorem mvnLogPartitionAtExpected_def (D : ℕ) (κ : ℝ) (μ : EuclideanSpace ℝ ι)
    (Ψ : Matrix ι ι ℝ) :
    mvnLogPartitionAtExpected D κ μ Ψ =
      -((D : ℝ) / 2) * Real.log (κ - (D : ℝ) - 2) - 2⁻¹ * Real.log (Ψ⁻¹).det +
        2⁻¹ * (κ - (D : ℝ) - 2) * ⟪μ, Ψ⁻¹.toEuclideanLin μ⟫ := by rfl
@[simp, grind =] theorem mvnLogPartitionAtExpected_apply (D : ℕ) (κ : ℝ)
    (μ : EuclideanSpace ℝ ι) (Ψ : Matrix ι ι ℝ) :
    mvnLogPartitionAtExpected D κ μ Ψ =
      -((D : ℝ) / 2) * Real.log (κ - (D : ℝ) - 2) - 2⁻¹ * Real.log (Ψ⁻¹).det +
        2⁻¹ * (κ - (D : ℝ) - 2) * ⟪μ, Ψ⁻¹.toEuclideanLin μ⟫ := by rfl

/-- Closed form of `mvnLogPartition` at $(c\,\Psi^{-1}\mu, -\frac{c}{2}\Psi^{-1})$ for $c > 0$
and $\Psi \succ 0$. -/
theorem mvnLogPartition_negHalf_smul_inv {D : ℕ} (hD : Fintype.card ι = D) {c : ℝ}
    (hc : 0 < c) (μ : EuclideanSpace ℝ ι) {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    mvnLogPartition (c • Ψ⁻¹.toEuclideanLin μ) ((-2⁻¹ * c) • Ψ⁻¹) =
      -((D : ℝ) / 2) * Real.log c - 2⁻¹ * Real.log (Ψ⁻¹).det +
        2⁻¹ * c * ⟪μ, Ψ⁻¹.toEuclideanLin μ⟫ := by
  subst hD
  have hΨ_unit : IsUnit Ψ.det := isUnit_iff_ne_zero.mpr hΨ.det_pos.ne'
  have hΨinv_unit : IsUnit (Ψ⁻¹).det := by rw [Matrix.det_nonsing_inv]; exact hΨ_unit.ringInverse
  rw [mvnLogPartition_def, show (-2 : ℝ) • ((-2⁻¹ * c) • Ψ⁻¹) = c • Ψ⁻¹ by
    rw [smul_smul]; congr 1; ring]
  have hlog_det : Real.log (c • Ψ⁻¹).det =
      (Fintype.card ι : ℝ) * Real.log c + Real.log (Ψ⁻¹).det := by
    rw [Matrix.det_smul, Real.log_mul (pow_pos hc _).ne' (isUnit_iff_ne_zero.mp hΨinv_unit),
      Real.log_pow]
  have hinv_eta2 : ((-2⁻¹ * c) • Ψ⁻¹)⁻¹ = (-2 * c⁻¹) • Ψ := by
    have h1 : ((-2⁻¹ * c) • Ψ⁻¹)⁻¹ = (-2⁻¹ * c)⁻¹ • (Ψ⁻¹)⁻¹ := by
      simpa [Units.smul_def] using Matrix.inv_smul' Ψ⁻¹ (Units.mk0 (-2⁻¹ * c) (by linarith))
        hΨinv_unit
    rw [h1, Matrix.nonsing_inv_nonsing_inv Ψ hΨ_unit]; congr 1; field_simp [hc.ne']
  have hquad : ⟪c • Ψ⁻¹.toEuclideanLin μ,
      (((-2⁻¹ * c) • Ψ⁻¹)⁻¹).toEuclideanLin (c • Ψ⁻¹.toEuclideanLin μ)⟫ =
      (-2 * c) * ⟪μ, Ψ⁻¹.toEuclideanLin μ⟫ := by
    rw [hinv_eta2, LinearMap.map_smul, map_smul, LinearMap.smul_apply, toEuclideanLin_mul_apply,
      Matrix.mul_nonsing_inv Ψ hΨ_unit, toEuclideanLin_one_apply, inner_smul_left,
      inner_smul_right, inner_smul_right, RCLike.conj_to_real,
      real_inner_comm (Ψ⁻¹.toEuclideanLin μ) μ]
    field_simp [hc.ne']
  rw [hlog_det, hquad]; ring

/-- Closed form of $A(\hat{\eta})$ at `(mvnNIWExpectedEta1 κ μ Ψ, mvnNIWExpectedEta2 κ Ψ)`. -/
theorem mvnLogPartition_expectedEta {κ : ℝ} (hκ : (Fintype.card ι : ℝ) + 2 < κ)
    (μ : EuclideanSpace ℝ ι) {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    mvnLogPartition (mvnNIWExpectedEta1 κ μ Ψ) (mvnNIWExpectedEta2 κ Ψ) =
      mvnLogPartitionAtExpected (Fintype.card ι) κ μ Ψ := by
  rw [mvnNIWExpectedEta1_def, mvnNIWExpectedEta2_of_isSymm κ hΨ.isHermitian.isSymm,
    mvnLogPartitionAtExpected_def]
  exact mvnLogPartition_negHalf_smul_inv rfl (by linarith) μ hΨ

/-- Excess log-partition gap $G(\tau, \nu) = \frac{D}{2}\ln\frac{\kappa - D - 2}{2} -
\frac{1}{2}\psi_D\bigl(\frac{\kappa - D - 2}{2}\bigr) + \frac{D}{2\kappa}$. -/
noncomputable def mvnNIWGap (D : ℕ) (κ : ℝ) : ℝ :=
  ((D : ℝ) / 2) * Real.log ((κ - (D : ℝ) - 2) / 2) -
    2⁻¹ * multivariateDigamma D ((κ - (D : ℝ) - 2) / 2) + (D : ℝ) / (2 * κ)
theorem mvnNIWGap_def (D : ℕ) (κ : ℝ) :
    mvnNIWGap D κ = ((D : ℝ) / 2) * Real.log ((κ - (D : ℝ) - 2) / 2) -
      2⁻¹ * multivariateDigamma D ((κ - (D : ℝ) - 2) / 2) + (D : ℝ) / (2 * κ) := by rfl
@[simp, grind =] theorem mvnNIWGap_apply (D : ℕ) (κ : ℝ) :
    mvnNIWGap D κ = ((D : ℝ) / 2) * Real.log ((κ - (D : ℝ) - 2) / 2) -
      2⁻¹ * multivariateDigamma D ((κ - (D : ℝ) - 2) / 2) + (D : ℝ) / (2 * κ) := by rfl

/-- Expanded form of `mvnNIWGap` matching Corollary A.4 proof `line 1369`. -/
theorem mvnNIWGap_eq_expanded (D : ℕ) {κ : ℝ} (hκ : (D : ℝ) + 2 < κ) :
    mvnNIWGap D κ = -((D : ℝ) / 2) * Real.log 2 -
      2⁻¹ * multivariateDigamma D ((κ - (D : ℝ) - 2) / 2) +
      (D : ℝ) / (2 * κ) + ((D : ℝ) / 2) * Real.log (κ - (D : ℝ) - 2) := by
  rw [mvnNIWGap_def, Real.log_div (by linarith) two_ne_zero]; ring

/-- Excess log-partition gap identity $\partial_\nu(-\ln Z) - A(\hat{\eta}) = G(\tau, \nu)$. -/
theorem mvnNIW_gap_eq {κ : ℝ} (hκ : (Fintype.card ι : ℝ) + 2 < κ)
    (μ : EuclideanSpace ℝ ι) {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    let D := Fintype.card ι
    (-((D : ℝ) / 2) * Real.log 2 -
        2⁻¹ * multivariateDigamma D ((κ - (D : ℝ) - 2) / 2) +
        (D : ℝ) / (2 * κ) + 2⁻¹ * Real.log Ψ.det +
        ((κ - (D : ℝ) - 2) / 2) * ⟪μ, Ψ⁻¹.toEuclideanLin μ⟫) -
      mvnLogPartition (mvnNIWExpectedEta1 κ μ Ψ) (mvnNIWExpectedEta2 κ Ψ) = mvnNIWGap D κ := by
  intro D; rw [mvnLogPartition_expectedEta hκ μ hΨ, mvnLogPartitionAtExpected_def,
    mvnNIWGap_eq_expanded D hκ, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]; ring

/-- Strict positivity of `mvnNIWGap D κ` for $D \ge 1$ and $\frac{D - 1}{2} <
\frac{\kappa - D - 2}{2}$. -/
theorem mvnNIWGap_pos {D : ℕ} (hD : 1 ≤ D) {κ : ℝ}
    (ha : ((D : ℝ) - 1) / 2 < (κ - (D : ℝ) - 2) / 2) : 0 < mvnNIWGap D κ := by
  have hD_pos : 0 < (D : ℝ) := by exact_mod_cast hD
  have hκ_pos : 0 < κ := by linarith
  have hdig := sub_multivariateDigamma_nonneg ha
  rw [mvnNIWGap_def, show ((D : ℝ) / 2) * Real.log ((κ - (D : ℝ) - 2) / 2) -
      2⁻¹ * multivariateDigamma D ((κ - (D : ℝ) - 2) / 2) + (D : ℝ) / (2 * κ) =
      2⁻¹ * ((D : ℝ) * Real.log ((κ - (D : ℝ) - 2) / 2) -
        multivariateDigamma D ((κ - (D : ℝ) - 2) / 2)) + (D : ℝ) / (2 * κ) by ring]
  positivity

/-- One-dimensional specialization of `mvnNIWGap`. -/
theorem mvnNIWGap_one_eq (κ : ℝ) :
    mvnNIWGap 1 κ =
      2⁻¹ * (Real.log ((κ - 3) / 2) - Real.digamma ((κ - 3) / 2) + κ⁻¹) := by
  rw [mvnNIWGap_def, multivariateDigamma_one, Nat.cast_one]; ring_nf

/-- In dimension $D = 1$, `mvnNIWGap 1 κ` has the exact univariate functional form
$\frac{1}{2}\bigl(\ln a - \psi(a) + \frac{1}{\kappa}\bigr) = \mathrm{gaussUnknownVarGap}\ a\ \kappa$
at the degree-of-freedom parameter $a = \frac{\kappa - 3}{2}$. -/
theorem mvnNIWGap_one_eq_gaussUnknownVarGap (κ : ℝ) :
    mvnNIWGap 1 κ = gaussUnknownVarGap ((κ - 3) / 2) κ := by
  rw [mvnNIWGap_def, gaussUnknownVarGap_def, multivariateDigamma_one, Nat.cast_one]
  ring_nf

/-- Counterexample showing $A(\hat{\eta})$ can be negative while `mvnNIWGap 1 5 > 0`. -/
theorem mvn_displayed_gap_eq_logPartition_and_can_be_neg :
    mvnLogPartitionAtExpected 1 5 (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      -2⁻¹ * Real.log 2 ∧
    mvnLogPartitionAtExpected 1 5 (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ) <
      0 ∧ 0 < mvnNIWGap 1 5 := by
  have hval : mvnLogPartitionAtExpected 1 5 (0 : EuclideanSpace ℝ (Fin 1))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) = -2⁻¹ * Real.log 2 := by
    rw [mvnLogPartitionAtExpected_def, inv_one, Matrix.det_one, Real.log_one]
    simp only [Nat.cast_one, mul_zero, sub_zero, LinearMap.map_zero, inner_zero_right, add_zero]
    norm_num
  refine ⟨hval, by rw [hval]; linarith [Real.log_pos one_lt_two],
    mvnNIWGap_pos le_rfl (by norm_num)⟩

/-- Closed-form tolerance expression for the Multivariate Normal NIW model. -/
theorem mvnNIW_tolerance_eq (μ_star μ : EuclideanSpace ℝ ι)
    {S_star Ψ S_hat : Matrix ι ι ℝ} (hS_star : S_star.PosDef) (hΨ : Ψ.PosDef)
    {κ : ℝ} (hκ : (Fintype.card ι : ℝ) + 2 < κ)
    (hS_hat : S_hat = (κ - (Fintype.card ι : ℝ) - 2)⁻¹ • Ψ) :
    let D := Fintype.card ι
    (klDiv (multivariateGaussian μ_star S_star) (multivariateGaussian μ S_hat)).toReal +
        mvnNIWGap D κ =
      2⁻¹ * (Real.log (S_hat.det / S_star.det) - (D : ℝ) +
        ⟪μ_star - μ, S_hat⁻¹.toEuclideanLin (μ_star - μ)⟫ +
        (S_hat⁻¹ * S_star).trace) - ((D : ℝ) / 2) * Real.log 2 -
      2⁻¹ * multivariateDigamma D ((κ - (D : ℝ) - 2) / 2) +
      (D : ℝ) / (2 * κ) + ((D : ℝ) / 2) * Real.log (κ - (D : ℝ) - 2) := by
  intro D
  have hS_hat_pd : S_hat.PosDef := hS_hat ▸ hΨ.smul (inv_pos.mpr (by linarith))
  have hquad_sym : ⟪μ - μ_star, S_hat⁻¹.toEuclideanLin (μ - μ_star)⟫ =
      ⟪μ_star - μ, S_hat⁻¹.toEuclideanLin (μ_star - μ)⟫ := by
    rw [show μ - μ_star = -(μ_star - μ) by abel, LinearMap.map_neg, inner_neg_left,
      inner_neg_right, neg_neg]
  rw [toReal_klDiv_multivariateGaussian μ_star μ hS_star hS_hat_pd, hquad_sym,
    mvnNIWGap_eq_expanded D hκ]; ring

end MultivariateNormalNIW

section MultivariateNormalExpFamily
variable {ι : Type*}

/-- Euclidean $L^2$ product space for the vectorized natural parameters of a multivariate
normal. -/
abbrev MvnNatSpace (ι : Type*) : Type _ :=
  WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ (ι × ι))

/-- Open natural-parameter domain $\Omega$ where $-2\,\mathrm{symmPart}(\eta_2)$ is positive
definite. -/
def mvnNatDomain (ι : Type*) : Set (MvnNatSpace ι) :=
  {η | ((-2 : ℝ) • symmPart (vecToMat η.ofLp.2)).PosDef}
theorem mvnNatDomain_def (ι : Type*) :
    mvnNatDomain ι = {η : MvnNatSpace ι | ((-2 : ℝ) • symmPart (vecToMat η.ofLp.2)).PosDef} := by
  rfl
@[simp, grind =] theorem mem_mvnNatDomain_iff {η : MvnNatSpace ι} :
    η ∈ mvnNatDomain ι ↔ ((-2 : ℝ) • symmPart (vecToMat η.ofLp.2)).PosDef := by rfl

/-- `mvnNatDomain ι` is open in `MvnNatSpace ι`. -/
theorem isOpen_mvnNatDomain [Finite ι] : IsOpen (mvnNatDomain ι) := by
  classical
  have := Fintype.ofFinite ι
  have hc : Continuous fun η : MvnNatSpace ι ↦ (-2 : ℝ) • symmPart (vecToMat η.ofLp.2) := by
    simp_rw [symmPart_def, vecToMat_def]
    exact (((continuous_id.add continuous_id.matrix_transpose).const_smul (2⁻¹ : ℝ)).const_smul
      (-2 : ℝ)).comp ((continuous_matrix fun i j ↦ PiLp.continuous_apply 2 (fun _ ↦ ℝ)
        (i, j)).comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)))
  have hs : ∀ η : MvnNatSpace ι,
      (-2 : ℝ) • symmPart (vecToMat η.ofLp.2) ∈ selfAdjoint (Matrix ι ι ℝ) := fun η ↦
    Matrix.isHermitian_iff_isSelfAdjoint.mp
      (Matrix.isHermitian_iff_isSymm.mpr ((isSymm_symmPart _).smul (-2 : ℝ)))
  exact Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage (Continuous.subtype_mk hc hs)

/-- Base scaling density $h(\xi) = (2\pi)^{-D/2}$ of the multivariate normal family. -/
noncomputable def mvnBase (ι : Type*) [Fintype ι] (_ : EuclideanSpace ℝ ι) : ℝ :=
  (2 * π) ^ (-(Fintype.card ι : ℝ) / 2)
theorem mvnBase_def (ι : Type*) [Fintype ι] :
    mvnBase ι = fun _ : EuclideanSpace ℝ ι ↦ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) := by rfl
@[simp, grind =] theorem mvnBase_apply [Fintype ι] (ξ : EuclideanSpace ℝ ι) :
    mvnBase ι ξ = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) := by rfl

/-- Sufficient statistic vector $s(\xi) = (\xi, \mathrm{vec}(\xi \xi^\top))$. -/
def mvnSuffStat (ξ : EuclideanSpace ℝ ι) : MvnNatSpace ι :=
  WithLp.toLp 2 (ξ, matToVec (outerVec ξ))
theorem mvnSuffStat_def (ξ : EuclideanSpace ℝ ι) :
    mvnSuffStat ξ = WithLp.toLp 2 (ξ, matToVec (outerVec ξ)) := by rfl
@[simp, grind =] theorem mvnSuffStat_ofLp (ξ : EuclideanSpace ℝ ι) :
    (mvnSuffStat ξ).ofLp = (ξ, matToVec (outerVec ξ)) := by rfl

private lemma two_smul_neg_half_smul_symmPart (M : Matrix ι ι ℝ) :
    (-2 : ℝ) • symmPart (vecToMat (matToVec ((-2⁻¹ : ℝ) • M))) = symmPart M := by
  rw [vecToMat_matToVec, symmPart_def, symmPart_def, Matrix.transpose_smul, ← smul_add, smul_smul,
    smul_smul]; norm_num

variable [Fintype ι] [DecidableEq ι]

/-- Symmetrized multivariate normal log-partition function on `MvnNatSpace ι`. -/
noncomputable def mvnSymmLogPartition (η : MvnNatSpace ι) : ℝ :=
  mvnLogPartition η.ofLp.1 (symmPart (vecToMat η.ofLp.2))
theorem mvnSymmLogPartition_def (η : MvnNatSpace ι) :
    mvnSymmLogPartition η = mvnLogPartition η.ofLp.1 (symmPart (vecToMat η.ofLp.2)) := by rfl
@[simp, grind =] theorem mvnSymmLogPartition_apply (η : MvnNatSpace ι) :
    mvnSymmLogPartition η = mvnLogPartition η.ofLp.1 (symmPart (vecToMat η.ofLp.2)) := by rfl

/-- Natural parameter vector $\eta(\mu, S) = (S^{-1}\mu, -\frac{1}{2}S^{-1})$. -/
noncomputable def mvnNatParam (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) : MvnNatSpace ι :=
  WithLp.toLp 2 (S⁻¹.toEuclideanLin μ, matToVec ((-2⁻¹ : ℝ) • S⁻¹))
theorem mvnNatParam_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    mvnNatParam μ S = WithLp.toLp 2 (S⁻¹.toEuclideanLin μ, matToVec ((-2⁻¹ : ℝ) • S⁻¹)) := by rfl
@[simp, grind =] theorem mvnNatParam_ofLp (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    (mvnNatParam μ S).ofLp = (S⁻¹.toEuclideanLin μ, matToVec ((-2⁻¹ : ℝ) • S⁻¹)) := by rfl

/-- When $S \succ 0$, `mvnNatParam μ S ∈ mvnNatDomain ι`. -/
theorem mvnNatParam_mem_mvnNatDomain (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : mvnNatParam μ S ∈ mvnNatDomain ι := by
  rw [mem_mvnNatDomain_iff, mvnNatParam_ofLp, two_smul_neg_half_smul_symmPart S⁻¹,
    symmPart_of_isSymm hS.inv.isHermitian.isSymm]; exact hS.inv

/-- `mvnSymmLogPartition` evaluated at `mvnNatParam μ S` equals `mvnLogPartition` at
$(S^{-1}\mu, -\frac{1}{2}S^{-1})$. -/
theorem mvnSymmLogPartition_mvnNatParam (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    mvnSymmLogPartition (mvnNatParam μ S) =
      mvnLogPartition (S⁻¹.toEuclideanLin μ) ((-2⁻¹ : ℝ) • S⁻¹) := by
  rw [mvnSymmLogPartition_apply, mvnNatParam_ofLp, vecToMat_matToVec,
    symmPart_of_isSymm (hS.inv.isHermitian.isSymm.smul (-2⁻¹ : ℝ))]

private lemma inner_symmPart_outerVec (A : Matrix ι ι ℝ) (ξ : EuclideanSpace ℝ ι) :
    ⟪matToVec A, matToVec (outerVec ξ)⟫ = ⟪ξ, (symmPart A).toEuclideanLin ξ⟫ := by
  rw [inner_matToVec_eq_trace_mul, vecToMat_matToVec, Matrix.trace, PiLp.inner_apply]
  have h1 : ∀ i, ((symmPart A).toEuclideanLin ξ).ofLp i =
      2⁻¹ * ∑ j : ι, (A i j + A j i) * ξ.ofLp j := fun i ↦ by
    rw [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [symmPart_apply, mul_assoc]
  have hr : ∑ i : ι, ⟪ξ.ofLp i, ((symmPart A).toEuclideanLin ξ).ofLp i⟫ =
      ∑ i : ι, (2⁻¹ * ∑ j : ι, (A i j + A j i) * ξ.ofLp j) * ξ.ofLp i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, h1 i]
  rw [hr]; simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, outerVec_apply]
  calc ∑ i : ι, ∑ k : ι, A k i * (ξ.ofLp k * ξ.ofLp i)
      = 2⁻¹ * (∑ i : ι, ∑ k : ι, A k i * (ξ.ofLp k * ξ.ofLp i) +
          ∑ i : ι, ∑ k : ι, A i k * (ξ.ofLp k * ξ.ofLp i)) := by
        rw [show ∑ i : ι, ∑ k : ι, A i k * (ξ.ofLp k * ξ.ofLp i) =
            ∑ i : ι, ∑ k : ι, A k i * (ξ.ofLp k * ξ.ofLp i) by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring]; ring
    _ = ∑ i : ι, (2⁻¹ * ∑ j : ι, (A i j + A j i) * ξ.ofLp j) * ξ.ofLp i := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib, mul_assoc (2⁻¹ : ℝ), Finset.mul_sum, Finset.sum_mul,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma inner_mvnNatSpace_suffStat (η : MvnNatSpace ι) (ξ : EuclideanSpace ℝ ι) :
    ⟪η, mvnSuffStat ξ⟫ =
      ⟪η.ofLp.1, ξ⟫ + ⟪ξ, (symmPart (vecToMat η.ofLp.2)).toEuclideanLin ξ⟫ := by
  rw [WithLp.prod_inner_apply, mvnSuffStat_ofLp, ← matToVec_vecToMat η.ofLp.2,
    inner_symmPart_outerVec, matToVec_vecToMat]

private lemma expFamilyPDFReal_mvn_eq_multivariateGaussianPDFReal {η : MvnNatSpace ι}
    (hη : η ∈ mvnNatDomain ι) (ξ : EuclideanSpace ℝ ι) :
    let P := (-2 : ℝ) • symmPart (vecToMat η.ofLp.2)
    expFamilyPDFReal (mvnBase ι) mvnSuffStat mvnSymmLogPartition η ξ =
      multivariateGaussianPDFReal (P⁻¹.toEuclideanLin η.ofLp.1) P⁻¹ ξ := by
  intro P; have hP : P.PosDef := hη
  have hS : symmPart (vecToMat η.ofLp.2) = (-2⁻¹ : ℝ) • P := by
    dsimp [P]; rw [smul_smul]; norm_num
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  have hS_inv : (symmPart (vecToMat η.ofLp.2))⁻¹ = (-2 : ℝ) • P⁻¹ := by
    rw [hS]; simpa [Units.smul_def, show (-2⁻¹ : ℝ)⁻¹ = -2 by norm_num] using
      Matrix.inv_smul' P (Units.mk0 (-2⁻¹ : ℝ) (by norm_num)) hP_unit
  have hpref : Real.exp (2⁻¹ * Real.log P.det) = (P⁻¹).det ^ (-(1 : ℝ) / 2) := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', show (-(1 : ℝ) / 2) = -(2⁻¹ : ℝ) by ring,
      Real.inv_rpow hP.det_pos.le, Real.rpow_neg hP.det_pos.le, inv_inv, mul_comm,
      ← Real.rpow_def_of_pos hP.det_pos]
  set μ := P⁻¹.toEuclideanLin η.ofLp.1
  have hquad_P : ⟪ξ - μ, P.toEuclideanLin (ξ - μ)⟫ =
      ⟪ξ, P.toEuclideanLin ξ⟫ - 2 * ⟪η.ofLp.1, ξ⟫ + ⟪η.ofLp.1, P⁻¹.toEuclideanLin η.ofLp.1⟫ := by
    have hPμ : P.toEuclideanLin μ = η.ofLp.1 := by
      dsimp [μ]; rw [toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv P hP_unit,
        toEuclideanLin_one_apply]
    have hsym_P : ⟪μ, P.toEuclideanLin ξ⟫ = ⟪ξ, η.ofLp.1⟫ := by
      rw [← hPμ, inner_toEuclideanLin_left_eq_transpose, hP.isHermitian.isSymm.eq,
        real_inner_comm]
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hPμ, hsym_P,
      real_inner_comm ξ η.ofLp.1, real_inner_comm μ η.ofLp.1]; ring
  rw [expFamilyPDFReal_apply, mvnBase_apply, mvnSymmLogPartition_apply, mvnLogPartition_apply,
    multivariateGaussianPDFReal_def, show (-2 : ℝ) • symmPart (vecToMat η.ofLp.2) = P from rfl,
    hS_inv, Matrix.nonsing_inv_nonsing_inv P hP_unit, inner_mvnNatSpace_suffStat,
    show symmPart (vecToMat η.ofLp.2) = (-2⁻¹ : ℝ) • P from hS, map_smul, LinearMap.smul_apply,
    inner_smul_right, show ((-2 : ℝ) • P⁻¹).toEuclideanLin η.ofLp.1 =
      (-2 : ℝ) • P⁻¹.toEuclideanLin η.ofLp.1 by rw [map_smul]; rfl, inner_smul_right]
  rw [show (⟪η.ofLp.1, ξ⟫ + (-2⁻¹ : ℝ) * ⟪ξ, P.toEuclideanLin ξ⟫) -
      (-2⁻¹ * Real.log P.det - 4⁻¹ * ((-2 : ℝ) * ⟪η.ofLp.1, P⁻¹.toEuclideanLin η.ofLp.1⟫)) =
      2⁻¹ * Real.log P.det + (-⟪ξ - μ, P.toEuclideanLin (ξ - μ)⟫ / 2) by rw [hquad_P]; ring,
    Real.exp_add, ← mul_assoc, hpref]

omit [DecidableEq ι] in
/-- Integrability of the unnormalized exponential-family density on `mvnNatDomain ι`. -/
theorem mvn_expFamily_integrable {η : MvnNatSpace ι} (hη : η ∈ mvnNatDomain ι) :
    Integrable (fun ξ ↦ mvnBase ι ξ * Real.exp ⟪η, mvnSuffStat ξ⟫) volume := by
  classical
  let P : Matrix ι ι ℝ := (-2 : ℝ) • symmPart (vecToMat η.ofLp.2)
  have hP : P.PosDef := hη
  rw [show (fun ξ ↦ mvnBase ι ξ * Real.exp ⟪η, mvnSuffStat ξ⟫) =
      fun ξ ↦ multivariateGaussianPDFReal (P⁻¹.toEuclideanLin η.ofLp.1) P⁻¹ ξ *
        Real.exp (mvnSymmLogPartition η) from funext fun ξ ↦ by
    rw [← expFamilyPDFReal_mvn_eq_multivariateGaussianPDFReal hη ξ, expFamilyPDFReal_apply,
      mul_assoc, ← Real.exp_add, sub_add_cancel]]
  exact (TauCeti.Probability.integrable_of_eq_withDensity (by
      simpa [multivariateGaussianPDF_def] using multivariateGaussian_eq_withDensity hP.inv _)
    (measurable_multivariateGaussianPDFReal _ _).aemeasurable
    (ae_of_all _ (multivariateGaussianPDFReal_nonneg _ _))).mul_const _

/-- Normalization of the unnormalized exponential-family density on `mvnNatDomain ι`. -/
theorem mvn_expFamily_norm {η : MvnNatSpace ι} (hη : η ∈ mvnNatDomain ι) :
    ∫ ξ, mvnBase ι ξ * Real.exp ⟪η, mvnSuffStat ξ⟫ = Real.exp (mvnSymmLogPartition η) := by
  let P : Matrix ι ι ℝ := (-2 : ℝ) • symmPart (vecToMat η.ofLp.2)
  have hP : P.PosDef := hη; let m : EuclideanSpace ℝ ι := P⁻¹.toEuclideanLin η.ofLp.1
  have hrew : (fun ξ ↦ mvnBase ι ξ * Real.exp ⟪η, mvnSuffStat ξ⟫) =
      fun ξ ↦ multivariateGaussianPDFReal m P⁻¹ ξ * Real.exp (mvnSymmLogPartition η) :=
    funext fun ξ ↦ by rw [← expFamilyPDFReal_mvn_eq_multivariateGaussianPDFReal hη ξ,
      expFamilyPDFReal_apply, mul_assoc, ← Real.exp_add, sub_add_cancel]
  have heq : multivariateGaussian m P⁻¹ =
      volume.withDensity fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal m P⁻¹ x) := by
    simpa [multivariateGaussianPDF_def] using multivariateGaussian_eq_withDensity hP.inv m
  have h1 : ∫⁻ ξ, ENNReal.ofReal (multivariateGaussianPDFReal m P⁻¹ ξ) = 1 := by
    have hu := congrArg (fun M : Measure (EuclideanSpace ℝ ι) ↦ M Set.univ) heq
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    exact hu.symm
  have hint := TauCeti.Probability.integrable_of_eq_withDensity heq
    (measurable_multivariateGaussianPDFReal m P⁻¹).aemeasurable
    (ae_of_all _ (multivariateGaussianPDFReal_nonneg m P⁻¹))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (multivariateGaussianPDFReal_nonneg m P⁻¹)), ENNReal.ofReal_eq_one] at h1
  rw [hrew, integral_mul_const, h1, one_mul]

/-- **Natural exponential-family representation of `multivariateGaussian`**. -/
theorem multivariateGaussian_eq_expFamilyMeasure (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    multivariateGaussian μ S =
      expFamilyMeasure volume (mvnBase ι) mvnSuffStat mvnSymmLogPartition (mvnNatParam μ S) := by
  have hη := mvnNatParam_mem_mvnNatDomain μ hS
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hPinv : ((-2 : ℝ) • symmPart (vecToMat (mvnNatParam μ S).ofLp.2))⁻¹ = S := by
    rw [mvnNatParam_ofLp, two_smul_neg_half_smul_symmPart S⁻¹,
      symmPart_of_isSymm hS.inv.isHermitian.isSymm, Matrix.nonsing_inv_nonsing_inv S hS_unit]
  have hm : (((-2 : ℝ) • symmPart (vecToMat (mvnNatParam μ S).ofLp.2))⁻¹).toEuclideanLin
      (mvnNatParam μ S).ofLp.1 = μ := by
    rw [hPinv, mvnNatParam_ofLp, toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv S hS_unit,
      toEuclideanLin_one_apply]
  rw [multivariateGaussian_eq_withDensity hS, expFamilyMeasure_def, multivariateGaussianPDF_def]
  congr 1; ext ξ; have hpdf := expFamilyPDFReal_mvn_eq_multivariateGaussianPDFReal hη ξ
  dsimp only at hpdf; rw [hm, hPinv] at hpdf; exact congrArg ENNReal.ofReal hpdf.symm

end MultivariateNormalExpFamily

end Papers.arxiv_2411_16829
