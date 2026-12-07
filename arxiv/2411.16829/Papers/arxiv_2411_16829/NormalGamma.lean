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

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.Statistics.Bayesian.NormalInverseGamma
public import Papers.arxiv_2411_16829.ExponentialFamily
public import Papers.arxiv_2411_16829.GammaDigamma
public import Papers.arxiv_2411_16829.KLDuality
public import TauCeti.Probability.Distributions.Affine
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Probability.Kernel.Composition.MapComap
import Papers.arxiv_2411_16829.ExactReformulation
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.StudentT.ChiSquared

/-!
# Univariate Gaussian Exponential Family with Normal-Gamma Prior and Posterior

This module formalizes Appendix A.1 (Corollary A.2) of `arXiv:2411.16829v2` under standard Lean
axioms, covering the univariate Gaussian natural exponential-family parameterization with unknown
mean and variance, Normal-Gamma canonical parameters and log-normalizer derivatives, excess
log-partition gap `gaussUnknownVarGap`, well-specified tolerance, Normal-Gamma joint measure
`normalGammaMeasure`, hierarchical disintegration, density-level and measure-level Student-$t$
posterior predictive marginalization (`posteriorPredictive_normalGamma_eq_map_studentT`), exact
KL-ball reduction, strong-duality risk reformulations, and a continuous Normal-Gamma
$\mathrm{BAS}_{\mathrm{PE}}$ non-vacuity witness (`normalGamma_basPE_nonvacuity_witness`).

## Main declarations

- `Papers.arxiv_2411_16829.gaussUnknownVarEta`,
  `Papers.arxiv_2411_16829.gaussUnknownVarFromEta`,
  `Papers.arxiv_2411_16829.gaussUnknownVarLogPartition`,
  `Papers.arxiv_2411_16829.normalGammaToCanonical`,
  `Papers.arxiv_2411_16829.gaussUnknownVarNegLogZ`,
  `Papers.arxiv_2411_16829.gaussUnknownVarExpectedEta`,
  `Papers.arxiv_2411_16829.gaussUnknownVarGap`.
- `Papers.arxiv_2411_16829.hasDerivAt_gaussUnknownVarNegLogZ_tau1`,
  `Papers.arxiv_2411_16829.hasDerivAt_gaussUnknownVarNegLogZ_tau2`,
  `Papers.arxiv_2411_16829.hasDerivAt_gaussUnknownVarNegLogZ_nu`,
  `Papers.arxiv_2411_16829.gaussUnknownVar_gap_eq`,
  `Papers.arxiv_2411_16829.gaussUnknownVarGap_pos`,
  `Papers.arxiv_2411_16829.gaussUnknownVar_tolerance_eq`,
  `Papers.arxiv_2411_16829.gaussUnknownVar_posteriorPredictive_studentT`.
- `Papers.arxiv_2411_16829.gaussianReal_eq_expFamilyMeasure`,
  `Papers.arxiv_2411_16829.hasFiniteMGF_quadratic_gaussianReal`,
  `Papers.arxiv_2411_16829.normalGammaMeasure`,
  `Papers.arxiv_2411_16829.integral_normalGammaMeasure`,
  `Papers.arxiv_2411_16829.gaussPrecisionKernel`,
  `Papers.arxiv_2411_16829.posteriorPredictive_normalGamma_eq_map_studentT`,
  `Papers.arxiv_2411_16829.posteriorPredictive_normalGamma_eq_map_studentT_of_kappa`,
  `Papers.arxiv_2411_16829.posteriorPredictive_normalGamma_eq_withDensity_studentTPDF`,
  `Papers.arxiv_2411_16829.basPE_normalGamma_eq_klBall`,
  `Papers.arxiv_2411_16829.basPERisk_normalGamma_eq_sInf_klDualObj`,
  `Papers.arxiv_2411_16829.basPERisk_normalGamma_eq_sInf_klDualObj_of_ae_le`,
  `Papers.arxiv_2411_16829.epsStarPE_normalGamma_eq`,
  `Papers.arxiv_2411_16829.normalGamma_basPE_nonvacuity_witness`.

## Source correspondence

- Appendix A.1, Corollary A.2 (`\label{cor:gauss-unknown-var}`, `dro_bas.tex` lines 944–1094).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_16829

/-- Natural parameter pair $\eta(\mu_0, \lambda) = (\mu_0 \lambda, -\lambda / 2)$ of a univariate
Gaussian distribution with mean $\mu_0$ and precision $\lambda > 0$. -/
noncomputable def gaussUnknownVarEta (μ₀ lam : ℝ) : ℝ × ℝ := (μ₀ * lam, -lam / 2)
theorem gaussUnknownVarEta_def (μ₀ lam : ℝ) :
    gaussUnknownVarEta μ₀ lam = (μ₀ * lam, -lam / 2) := by rfl
@[simp, grind =] theorem gaussUnknownVarEta_fst (μ₀ lam : ℝ) :
    (gaussUnknownVarEta μ₀ lam).1 = μ₀ * lam := by rfl
@[simp, grind =] theorem gaussUnknownVarEta_snd (μ₀ lam : ℝ) :
    (gaussUnknownVarEta μ₀ lam).2 = -lam / 2 := by rfl

/-- Inverse parameter map recovering $(\mu_0, \lambda) = (-\frac{\eta_1}{2\eta_2}, -2\eta_2)$ from
$(\eta_1, \eta_2)$. -/
noncomputable def gaussUnknownVarFromEta (η : ℝ × ℝ) : ℝ × ℝ := (-η.1 / (2 * η.2), -2 * η.2)
theorem gaussUnknownVarFromEta_def (η : ℝ × ℝ) :
    gaussUnknownVarFromEta η = (-η.1 / (2 * η.2), -2 * η.2) := by rfl
@[simp, grind =] theorem gaussUnknownVarFromEta_fst (η : ℝ × ℝ) :
    (gaussUnknownVarFromEta η).1 = -η.1 / (2 * η.2) := by rfl
@[simp, grind =] theorem gaussUnknownVarFromEta_snd (η : ℝ × ℝ) :
    (gaussUnknownVarFromEta η).2 = -2 * η.2 := by rfl

/-- Left inverse identity `gaussUnknownVarFromEta (gaussUnknownVarEta μ₀ lam) = (μ₀, lam)` for
$\lambda \ne 0$. -/
@[simp, grind =] theorem gaussUnknownVarFromEta_eta (μ₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    gaussUnknownVarFromEta (gaussUnknownVarEta μ₀ lam) = (μ₀, lam) := by
  ext <;> dsimp [gaussUnknownVarFromEta, gaussUnknownVarEta] <;> field_simp [hlam]

/-- Log-partition function $A(\eta_1, \eta_2) = -\frac{\eta_1^2}{4\eta_2} -
\frac{1}{2}\ln(-2\eta_2)$ of the univariate Gaussian natural exponential family. -/
noncomputable def gaussUnknownVarLogPartition (η₁ η₂ : ℝ) : ℝ :=
  -η₁ ^ 2 / (4 * η₂) - 2⁻¹ * Real.log (-2 * η₂)
theorem gaussUnknownVarLogPartition_def (η₁ η₂ : ℝ) :
    gaussUnknownVarLogPartition η₁ η₂ = -η₁ ^ 2 / (4 * η₂) - 2⁻¹ * Real.log (-2 * η₂) := by rfl
@[simp, grind =] theorem gaussUnknownVarLogPartition_apply (η₁ η₂ : ℝ) :
    gaussUnknownVarLogPartition η₁ η₂ = -η₁ ^ 2 / (4 * η₂) - 2⁻¹ * Real.log (-2 * η₂) := by rfl

/-- Evaluation of `gaussUnknownVarLogPartition` in standard mean-precision coordinates $(\mu_0,
\lambda)$ ($\lambda > 0$). -/
theorem gaussUnknownVarLogPartition_eta (μ₀ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    gaussUnknownVarLogPartition (gaussUnknownVarEta μ₀ lam).1 (gaussUnknownVarEta μ₀ lam).2 =
      2⁻¹ * (μ₀ ^ 2 * lam) - 2⁻¹ * Real.log lam := by
  have hne : lam ≠ 0 := hlam.ne'
  rw [gaussUnknownVarLogPartition_def, gaussUnknownVarEta_fst, gaussUnknownVarEta_snd,
    show -2 * (-lam / 2) = lam by ring]
  field_simp [hne]; ring

/-- Canonical natural-exponential-family hyperparameters $(\tau_1, \tau_2, \nu) = (\kappa \mu,
\kappa \mu^2 + 2\beta, \kappa)$ associated with Normal-Gamma parameters $(\mu, \kappa, \beta)$. -/
def normalGammaToCanonical (μ κ β : ℝ) : ℝ × ℝ × ℝ := (κ * μ, κ * μ ^ 2 + 2 * β, κ)
theorem normalGammaToCanonical_def (μ κ β : ℝ) :
    normalGammaToCanonical μ κ β = (κ * μ, κ * μ ^ 2 + 2 * β, κ) := by rfl
@[simp, grind =] theorem normalGammaToCanonical_fst (μ κ β : ℝ) :
    (normalGammaToCanonical μ κ β).1 = κ * μ := by rfl
@[simp, grind =] theorem normalGammaToCanonical_snd (μ κ β : ℝ) :
    (normalGammaToCanonical μ κ β).2 = (κ * μ ^ 2 + 2 * β, κ) := by rfl

private lemma normalGamma_quad_eq_beta (μ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (β : ℝ) :
    (κ * μ ^ 2 + 2 * β) / 2 - (κ * μ) ^ 2 / (2 * κ) = β := by
  rw [show (κ * μ) ^ 2 / (2 * κ) = κ * μ ^ 2 / 2 by field_simp [hκ]]; ring

/-- Negative log-normalizer $-\ln Z(\tau_1, \tau_2, \nu)$ of the Normal-Gamma conjugate
distribution. -/
noncomputable def gaussUnknownVarNegLogZ (τ₁ τ₂ ν : ℝ) : ℝ :=
  ((ν + 1) / 2) * Real.log (τ₂ / 2 - τ₁ ^ 2 / (2 * ν)) +
    2⁻¹ * Real.log ν - Real.log (Real.Gamma ((ν + 1) / 2)) - 2⁻¹ * Real.log (2 * π)
theorem gaussUnknownVarNegLogZ_def (τ₁ τ₂ ν : ℝ) :
    gaussUnknownVarNegLogZ τ₁ τ₂ ν =
      ((ν + 1) / 2) * Real.log (τ₂ / 2 - τ₁ ^ 2 / (2 * ν)) +
        2⁻¹ * Real.log ν - Real.log (Real.Gamma ((ν + 1) / 2)) - 2⁻¹ * Real.log (2 * π) := by rfl
@[simp, grind =] theorem gaussUnknownVarNegLogZ_apply (τ₁ τ₂ ν : ℝ) :
    gaussUnknownVarNegLogZ τ₁ τ₂ ν =
      ((ν + 1) / 2) * Real.log (τ₂ / 2 - τ₁ ^ 2 / (2 * ν)) +
        2⁻¹ * Real.log ν - Real.log (Real.Gamma ((ν + 1) / 2)) - 2⁻¹ * Real.log (2 * π) := by rfl

/-- Posterior expected natural parameter pair $\hat{\eta}(\mu, \kappa, \beta) =
\bigl(\frac{\mu(\kappa + 1)}{2\beta}, -\frac{\kappa + 1}{4\beta}\bigr)$ at $\alpha = (\kappa +
1)/2$. -/
noncomputable def gaussUnknownVarExpectedEta (μ κ β : ℝ) : ℝ × ℝ :=
  (μ * (κ + 1) / (2 * β), -(κ + 1) / (4 * β))
theorem gaussUnknownVarExpectedEta_def (μ κ β : ℝ) :
    gaussUnknownVarExpectedEta μ κ β = (μ * (κ + 1) / (2 * β), -(κ + 1) / (4 * β)) := by rfl
@[simp, grind =] theorem gaussUnknownVarExpectedEta_fst (μ κ β : ℝ) :
    (gaussUnknownVarExpectedEta μ κ β).1 = μ * (κ + 1) / (2 * β) := by rfl
@[simp, grind =] theorem gaussUnknownVarExpectedEta_snd (μ κ β : ℝ) :
    (gaussUnknownVarExpectedEta μ κ β).2 = -(κ + 1) / (4 * β) := by rfl

/-- Equality between $-\frac{\kappa + 1}{4\beta}$ and $-\frac{\kappa(\kappa + 1)}{4\beta\kappa}$
for $\kappa \ne 0$. -/
theorem gaussUnknownVarExpectedEta_snd_eq_uncancelled (μ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (β : ℝ) :
    (gaussUnknownVarExpectedEta μ κ β).2 = -(κ * (κ + 1)) / (4 * β * κ) := by
  rw [gaussUnknownVarExpectedEta_snd]; field_simp [hκ]

/-- Representation $\hat{\eta} = (\mu \alpha / \beta, -\alpha / (2\beta))$ at $\alpha = (\kappa +
1)/2$. -/
theorem gaussUnknownVarExpectedEta_eq_of_alpha (μ κ α β : ℝ) (hα : α = (κ + 1) / 2) :
    gaussUnknownVarExpectedEta μ κ β = (μ * α / β, -α / (2 * β)) := by
  subst hα; ext <;> dsimp [gaussUnknownVarExpectedEta] <;> ring

/-- Reparameterizing $\hat{\eta}$ back to standard coordinates gives $(\mu, \frac{\kappa +
1}{2\beta})$. -/
theorem gaussUnknownVarFromEta_expectedEta (μ : ℝ) {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) :
    gaussUnknownVarFromEta (gaussUnknownVarExpectedEta μ κ β) = (μ, (κ + 1) / (2 * β)) := by
  have hκ1 : κ + 1 ≠ 0 := by linarith
  have hβ' : β ≠ 0 := hβ.ne'
  ext <;> dsimp [gaussUnknownVarFromEta, gaussUnknownVarExpectedEta] <;>
    field_simp [hκ1, hβ'] <;> ring

/-- Partial derivative of $-\ln Z(\tau_1, \tau_2, \nu)$ with respect to $\tau_1$. -/
theorem hasDerivAt_gaussUnknownVarNegLogZ_tau1 (μ : ℝ) {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) :
    HasDerivAt (fun t₁ ↦ gaussUnknownVarNegLogZ t₁ (κ * μ ^ 2 + 2 * β) κ)
      (-(gaussUnknownVarExpectedEta μ κ β).1) (κ * μ) := by
  have hquad := normalGamma_quad_eq_beta μ hκ.ne' β
  have hinner := ((hasDerivAt_pow 2 (κ * μ)).div_const (2 * κ)).const_sub
    ((κ * μ ^ 2 + 2 * β) / 2)
  have hlog := hinner.log (by rw [hquad]; exact hβ.ne')
  have hmain : HasDerivAt (fun t₁ ↦ gaussUnknownVarNegLogZ t₁ (κ * μ ^ 2 + 2 * β) κ) _ (κ * μ) :=
    ((hlog.const_mul ((κ + 1) / 2)).add_const
      (2⁻¹ * Real.log κ - Real.log (Real.Gamma ((κ + 1) / 2)) -
        2⁻¹ * Real.log (2 * π))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp; ring)
  refine hmain.congr_deriv ?_
  have hκ_ne : κ ≠ 0 := hκ.ne'; have hβ_ne : β ≠ 0 := hβ.ne'
  rw [hquad, gaussUnknownVarExpectedEta_fst]; field_simp [hκ_ne, hβ_ne]; ring

/-- Partial derivative of $-\ln Z(\tau_1, \tau_2, \nu)$ with respect to $\tau_2$. -/
theorem hasDerivAt_gaussUnknownVarNegLogZ_tau2 (μ : ℝ) {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) :
    HasDerivAt (fun t₂ ↦ gaussUnknownVarNegLogZ (κ * μ) t₂ κ)
      (-(gaussUnknownVarExpectedEta μ κ β).2) (κ * μ ^ 2 + 2 * β) := by
  have hquad := normalGamma_quad_eq_beta μ hκ.ne' β
  have hinner := ((hasDerivAt_id' (κ * μ ^ 2 + 2 * β)).div_const 2).sub_const
    ((κ * μ) ^ 2 / (2 * κ))
  have hlog := hinner.log (by rw [hquad]; exact hβ.ne')
  have hmain : HasDerivAt (fun t₂ ↦ gaussUnknownVarNegLogZ (κ * μ) t₂ κ) _
      (κ * μ ^ 2 + 2 * β) :=
    ((hlog.const_mul ((κ + 1) / 2)).add_const
      (2⁻¹ * Real.log κ - Real.log (Real.Gamma ((κ + 1) / 2)) -
        2⁻¹ * Real.log (2 * π))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp; ring)
  refine hmain.congr_deriv ?_
  have hβ_ne : β ≠ 0 := hβ.ne'
  rw [hquad, gaussUnknownVarExpectedEta_snd]; field_simp [hβ_ne]; ring

/-- Partial derivative of $-\ln Z(\tau_1, \tau_2, \nu)$ with respect to $\nu$. -/
theorem hasDerivAt_gaussUnknownVarNegLogZ_nu (μ : ℝ) {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) :
    HasDerivAt (fun ν ↦ gaussUnknownVarNegLogZ (κ * μ) (κ * μ ^ 2 + 2 * β) ν)
      (2⁻¹ * Real.log β + (κ + 1) * μ ^ 2 / (4 * β) + (2 * κ)⁻¹ -
        2⁻¹ * Real.digamma ((κ + 1) / 2)) κ := by
  have hquad := normalGamma_quad_eq_beta μ hκ.ne' β
  have h1 := ((hasDerivAt_id' κ).add_const (1 : ℝ)).div_const 2
  have h2 : HasDerivAt (fun ν : ℝ ↦ (κ * μ ^ 2 + 2 * β) / 2 - (κ * μ) ^ 2 / (2 * ν))
      (-(((κ * μ) ^ 2 / 2) * (-(κ ^ 2)⁻¹))) κ :=
    (((hasDerivAt_inv hκ.ne').const_mul ((κ * μ) ^ 2 / 2)).const_sub
      ((κ * μ ^ 2 + 2 * β) / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; ring)
  have hgamma := HasDerivAt.comp κ
    (hasDerivAt_log_gamma_of_pos (by positivity : 0 < (κ + 1) / 2)) h1
  have htot : HasDerivAt (fun ν ↦ gaussUnknownVarNegLogZ (κ * μ) (κ * μ ^ 2 + 2 * β) ν) _ κ :=
    ((((h1.mul (h2.log (by rw [hquad]; exact hβ.ne'))).add
      ((Real.hasDerivAt_log hκ.ne').const_mul (2⁻¹ : ℝ))).sub hgamma).sub_const
      (2⁻¹ * Real.log (2 * π))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine htot.congr_deriv ?_
  have hκ_ne : κ ≠ 0 := hκ.ne'; have hβ_ne : β ≠ 0 := hβ.ne'
  rw [hquad]; field_simp [hκ_ne, hβ_ne]; ring

/-- Evaluation of $A(\hat{\eta})$ at the Normal-Gamma posterior expected natural parameter. -/
theorem gaussUnknownVarLogPartition_expectedEta (μ : ℝ) {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) :
    gaussUnknownVarLogPartition (gaussUnknownVarExpectedEta μ κ β).1
        (gaussUnknownVarExpectedEta μ κ β).2 =
      μ ^ 2 * (κ + 1) / (4 * β) - 2⁻¹ * Real.log ((κ + 1) / (2 * β)) := by
  have hκ1 : κ + 1 ≠ 0 := by linarith
  have hβ_ne : β ≠ 0 := hβ.ne'
  rw [gaussUnknownVarLogPartition_def, gaussUnknownVarExpectedEta_fst,
    gaussUnknownVarExpectedEta_snd, show -2 * (-(κ + 1) / (4 * β)) = (κ + 1) / (2 * β) by ring]
  field_simp [hκ1, hβ_ne]; ring

/-- Excess log-partition gap $G(\tau, \nu) = \frac{1}{2}\bigl(\ln \alpha - \psi(\alpha) +
\frac{1}{\kappa}\bigr)$ for the univariate Normal-Gamma model. -/
noncomputable def gaussUnknownVarGap (α κ : ℝ) : ℝ :=
  2⁻¹ * (Real.log α - Real.digamma α + κ⁻¹)
theorem gaussUnknownVarGap_def (α κ : ℝ) :
    gaussUnknownVarGap α κ = 2⁻¹ * (Real.log α - Real.digamma α + κ⁻¹) := by rfl
@[simp, grind =] theorem gaussUnknownVarGap_apply (α κ : ℝ) :
    gaussUnknownVarGap α κ = 2⁻¹ * (Real.log α - Real.digamma α + κ⁻¹) := by rfl

/-- **Univariate Normal-Gamma excess log-partition gap identity** at $\alpha = (\kappa + 1)/2$. -/
theorem gaussUnknownVar_gap_eq (μ : ℝ) {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) :
    (2⁻¹ * Real.log β + (κ + 1) * μ ^ 2 / (4 * β) + (2 * κ)⁻¹ -
        2⁻¹ * Real.digamma ((κ + 1) / 2)) -
      gaussUnknownVarLogPartition (gaussUnknownVarExpectedEta μ κ β).1
        (gaussUnknownVarExpectedEta μ κ β).2 =
      gaussUnknownVarGap ((κ + 1) / 2) κ := by
  have hκ1 : 0 < (κ + 1) / 2 := by positivity
  have hκ_ne : κ ≠ 0 := hκ.ne'
  rw [gaussUnknownVarLogPartition_expectedEta μ hκ hβ, gaussUnknownVarGap_def,
    show (κ + 1) / (2 * β) = ((κ + 1) / 2) / β by ring, Real.log_div hκ1.ne' hβ.ne']
  field_simp [hκ_ne]; ring

/-- Strict positivity of `gaussUnknownVarGap α κ` for $\alpha > 0$ and $\kappa > 0$. -/
theorem gaussUnknownVarGap_pos {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    0 < gaussUnknownVarGap α κ := by
  rw [gaussUnknownVarGap_def]
  have h1 : 0 ≤ Real.log α - Real.digamma α := sub_digamma_nonneg_of_pos hα
  have h2 : 0 < κ⁻¹ := inv_pos.mpr hκ
  positivity

/-- **Well-specified tolerance identity for the univariate Gaussian Normal-Gamma model**. -/
theorem gaussUnknownVar_tolerance_eq (μ_star μ : ℝ) {v_star v_hat : ℝ≥0}
    (hv_star : v_star ≠ 0) (hv_hat : v_hat ≠ 0)
    {κ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hvh : (v_hat : ℝ) = β / α) :
    (klDiv (gaussianReal μ_star v_star) (gaussianReal μ v_hat)).toReal +
        gaussUnknownVarGap α κ =
      2⁻¹ * (Real.log ((v_star : ℝ)⁻¹ * β) +
        ((v_star : ℝ) + (μ_star - μ) ^ 2) / (β / α) - 1 +
        κ⁻¹ - Real.digamma α) := by
  have hvs_pos : 0 < (v_star : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv_star)
  have hvh_pos : 0 < β / α := div_pos hβ hα
  rw [toReal_klDiv_gaussianReal μ_star μ hv_star hv_hat, hvh, gaussUnknownVarGap_def,
    Real.log_div hvh_pos.ne' hvs_pos.ne', Real.log_div hβ.ne' hα.ne',
    Real.log_mul (inv_pos.mpr hvs_pos).ne' hβ.ne', Real.log_inv]
  ring

/-- **Student-$t$ posterior predictive scale-mixture marginalization** for the Normal-Gamma
model. -/
theorem gaussUnknownVar_posteriorPredictive_studentT
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {α β κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hκ : 0 < κ) (ξ : EuclideanSpace ℝ ι) :
    ∫ σ2 : ℝ, inverseGammaPDFReal α (β * (κ + 1) / κ) σ2 *
        multivariateGaussianPDFReal μ (σ2 • R) ξ =
      multivariateTPDFReal μ (((β * (κ + 1)) / (α * κ)) • R) (2 * α) ξ := by
  have hβ' : 0 < β * (κ + 1) / κ := div_pos (mul_pos hβ (by linarith)) hκ
  rw [integral_inverseGammaPDFReal_mul_multivariateGaussianPDFReal μ hR hα hβ' ξ,
    div_div, mul_comm κ α]

/-- Open natural-parameter domain $\Omega = \{\eta \in \mathbb{R}^2 : \eta_2 < 0\}$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def gaussNatDomain : Set (EuclideanSpace ℝ (Fin 2)) := {η | η 1 < 0}
theorem gaussNatDomain_def :
    gaussNatDomain = {η : EuclideanSpace ℝ (Fin 2) | η 1 < 0} := by rfl
@[simp, grind =] theorem mem_gaussNatDomain_iff {η : EuclideanSpace ℝ (Fin 2)} :
    η ∈ gaussNatDomain ↔ η 1 < 0 := by rfl

/-- `gaussNatDomain` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_gaussNatDomain : IsOpen gaussNatDomain :=
  isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const

/-- Base scaling function $h(\xi) = (2\pi)^{-1/2}$ of the univariate Gaussian natural exponential
family. -/
noncomputable def gaussBase (_ : ℝ) : ℝ := (2 * π) ^ (-(2⁻¹ : ℝ))
theorem gaussBase_def : gaussBase = fun _ : ℝ ↦ (2 * π) ^ (-(2⁻¹ : ℝ)) := by rfl
@[simp, grind =] theorem gaussBase_apply (ξ : ℝ) : gaussBase ξ = (2 * π) ^ (-(2⁻¹ : ℝ)) := by rfl

/-- Sufficient statistic vector $s(\xi) = (\xi, \xi^2)^\top$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gaussSuffStat (ξ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ξ, ξ ^ 2]
theorem gaussSuffStat_def (ξ : ℝ) : gaussSuffStat ξ = WithLp.toLp 2 ![ξ, ξ ^ 2] := by rfl
@[simp, grind =] theorem gaussSuffStat_zero (ξ : ℝ) : gaussSuffStat ξ 0 = ξ := by rfl
@[simp, grind =] theorem gaussSuffStat_one (ξ : ℝ) : gaussSuffStat ξ 1 = ξ ^ 2 := by rfl

/-- Log-partition function of the univariate Gaussian exponential family on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gaussLogPartitionLp (η : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  gaussUnknownVarLogPartition (η 0) (η 1)
theorem gaussLogPartitionLp_def (η : EuclideanSpace ℝ (Fin 2)) :
    gaussLogPartitionLp η = gaussUnknownVarLogPartition (η 0) (η 1) := by rfl
@[simp, grind =] theorem gaussLogPartitionLp_apply (η : EuclideanSpace ℝ (Fin 2)) :
    gaussLogPartitionLp η = gaussUnknownVarLogPartition (η 0) (η 1) := by rfl

private lemma expFamilyPDFReal_gauss_eq_gaussianPDFReal {η : EuclideanSpace ℝ (Fin 2)}
    (hη : η ∈ gaussNatDomain) (ξ : ℝ) :
    expFamilyPDFReal gaussBase gaussSuffStat gaussLogPartitionLp η ξ =
      gaussianPDFReal (-η 0 / (2 * η 1)) ((-2 * η 1)⁻¹).toNNReal ξ := by
  have hη1 : η 1 < 0 := hη
  have hη1_ne : η 1 ≠ 0 := hη1.ne
  have hlam : 0 < -2 * η 1 := by linarith
  have hv_coe : ((((-2 * η 1)⁻¹).toNNReal : ℝ≥0) : ℝ) = (-2 * η 1)⁻¹ :=
    Real.coe_toNNReal _ (inv_pos.mpr hlam).le
  rw [expFamilyPDFReal_apply, gaussBase_apply, gaussLogPartitionLp_apply,
    gaussUnknownVarLogPartition_apply, gaussianPDFReal_def, hv_coe,
    PiLp.inner_apply, Fin.sum_univ_two, gaussSuffStat_zero, gaussSuffStat_one]
  simp only [RCLike.inner_apply, conj_trivial]
  have hexp_split : ξ * η 0 + ξ ^ 2 * η 1 - (-(η 0) ^ 2 / (4 * η 1) - 2⁻¹ * Real.log (-2 * η 1)) =
      2⁻¹ * Real.log (-2 * η 1) + (-(ξ - (-η 0 / (2 * η 1))) ^ 2 / (2 * (-2 * η 1)⁻¹)) := by
    have hinv : 2 * (-2 * η 1)⁻¹ = -(η 1)⁻¹ := by field_simp [hη1_ne]
    rw [hinv, div_neg, div_inv_eq_mul]; field_simp [hη1_ne]; ring
  rw [hexp_split, Real.exp_add]
  have hpref : (2 * π) ^ (-(2⁻¹ : ℝ)) * Real.exp (2⁻¹ * Real.log (-2 * η 1)) =
      (√(2 * π * (-2 * η 1)⁻¹))⁻¹ := by
    have hp1 : (2 * π) ^ (-(2⁻¹ : ℝ)) = (√(2 * π))⁻¹ := by
      rw [Real.rpow_neg (by positivity), show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hp2 : Real.exp (2⁻¹ * Real.log (-2 * η 1)) = √(-2 * η 1) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hlam, show (2⁻¹ : ℝ) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    rw [hp1, hp2, ← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, inv_pow, inv_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hlam.le, Real.sq_sqrt (by positivity)]
    simp only [mul_inv_rev, inv_inv]; ring
  rw [← mul_assoc, hpref]

private lemma gauss_expFamily_integrable {η : EuclideanSpace ℝ (Fin 2)}
    (hη : η ∈ gaussNatDomain) :
    Integrable (fun ξ ↦ gaussBase ξ * Real.exp ⟪η, gaussSuffStat ξ⟫) volume := by
  have hrew : (fun ξ ↦ gaussBase ξ * Real.exp ⟪η, gaussSuffStat ξ⟫) =
      fun ξ ↦ gaussianPDFReal (-η 0 / (2 * η 1)) ((-2 * η 1)⁻¹).toNNReal ξ *
        Real.exp (gaussLogPartitionLp η) := by
    ext ξ; rw [← expFamilyPDFReal_gauss_eq_gaussianPDFReal hη ξ, expFamilyPDFReal_apply,
      mul_assoc, ← Real.exp_add, sub_add_cancel]
  rw [hrew]; exact (integrable_gaussianPDFReal _ _).mul_const _

private lemma gauss_expFamily_norm {η : EuclideanSpace ℝ (Fin 2)} (hη : η ∈ gaussNatDomain) :
    ∫ ξ, gaussBase ξ * Real.exp ⟪η, gaussSuffStat ξ⟫ = Real.exp (gaussLogPartitionLp η) := by
  have hη1 : η 1 < 0 := hη
  have hv_ne : ((-2 * η 1)⁻¹).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact inv_pos.mpr (by linarith)
  have hrew : (fun ξ ↦ gaussBase ξ * Real.exp ⟪η, gaussSuffStat ξ⟫) =
      fun ξ ↦ gaussianPDFReal (-η 0 / (2 * η 1)) ((-2 * η 1)⁻¹).toNNReal ξ *
        Real.exp (gaussLogPartitionLp η) := by
    ext ξ; rw [← expFamilyPDFReal_gauss_eq_gaussianPDFReal hη ξ, expFamilyPDFReal_apply,
      mul_assoc, ← Real.exp_add, sub_add_cancel]
  rw [hrew, integral_mul_const, integral_gaussianPDFReal_eq_one _ hv_ne, one_mul]

private lemma expFamilyMeasure_gauss_eq_gaussianReal {η : EuclideanSpace ℝ (Fin 2)}
    (hη : η ∈ gaussNatDomain) :
    expFamilyMeasure volume gaussBase gaussSuffStat gaussLogPartitionLp η =
      gaussianReal (-η 0 / (2 * η 1)) ((-2 * η 1)⁻¹).toNNReal := by
  have hη1 : η 1 < 0 := hη
  have hv_ne : ((-2 * η 1)⁻¹).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact inv_pos.mpr (by linarith)
  rw [expFamilyMeasure_def, gaussianReal_of_var_ne_zero _ hv_ne, gaussianPDF_def]
  congr 1; ext ξ; rw [expFamilyPDFReal_gauss_eq_gaussianPDFReal hη ξ]

/-- **Natural exponential-family representation of `gaussianReal`**: for $m \in \mathbb{R}$ and
$\lambda > 0$, `gaussianReal m (lam⁻¹).toNNReal` coincides with `expFamilyMeasure` at
$\eta = (m \lambda, -\lambda / 2)^\top$. -/
theorem gaussianReal_eq_expFamilyMeasure (m : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    gaussianReal m (lam⁻¹).toNNReal =
      expFamilyMeasure volume gaussBase gaussSuffStat gaussLogPartitionLp
        (WithLp.toLp 2 ![m * lam, -lam / 2]) := by
  have hη : WithLp.toLp 2 ![m * lam, -lam / 2] ∈ gaussNatDomain := by
    simp [mem_gaussNatDomain_iff]; linarith
  have hne : lam ≠ 0 := hlam.ne'
  rw [expFamilyMeasure_gauss_eq_gaussianReal hη]; congr 1
  · change m = -(m * lam) / (2 * (-lam / 2)); field_simp [hne]
  · congr 1; change lam⁻¹ = (-2 * (-lam / 2))⁻¹; ring

/-- Quadratic and linear sufficient-statistic losses satisfy `HasFiniteMGF` under any
nondegenerate univariate Gaussian measure `gaussianReal m v` ($v \ne 0$). -/
theorem hasFiniteMGF_quadratic_gaussianReal {X : Type*} (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (c : X → EuclideanSpace ℝ (Fin 2)) :
    HasFiniteMGF (gaussianReal m v) (fun x ξ ↦ c x 0 * ξ + c x 1 * ξ ^ 2) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hlam : 0 < (v : ℝ)⁻¹ := inv_pos.mpr hv_pos
  have hv_eq : (((v : ℝ)⁻¹)⁻¹).toNNReal = v := by simp
  rw [← hv_eq, gaussianReal_eq_expFamilyMeasure m hlam]
  have hη : WithLp.toLp 2 ![m * (v : ℝ)⁻¹, -(v : ℝ)⁻¹ / 2] ∈ gaussNatDomain := by
    simp [mem_gaussNatDomain_iff]; linarith
  have hbase_nn : ∀ᵐ ξ : ℝ ∂volume, 0 ≤ gaussBase ξ :=
    ae_of_all _ fun _ ↦ by rw [gaussBase_apply]; positivity
  have h := hasFiniteMGF_inner_expFamilyMeasure isOpen_gaussNatDomain hη hbase_nn
    (fun _ h' ↦ gauss_expFamily_integrable h') (fun _ h' ↦ gauss_expFamily_norm h') c
  refine (hasFiniteMGF_def _ _).mpr fun x ↦ ?_
  obtain ⟨t, ht, hint⟩ := (hasFiniteMGF_def _ _).mp h x
  refine ⟨t, ht, hint.congr (ae_of_all _ fun ξ ↦ ?_)⟩
  dsimp only; rw [PiLp.inner_apply, Fin.sum_univ_two, gaussSuffStat_zero, gaussSuffStat_one]
  simp only [RCLike.inner_apply, conj_trivial]; ring_nf

/-- Coordinate map $(\lambda, z) \mapsto (\mu + (\sqrt{\kappa \lambda})^{-1} z, \lambda)$
generating the Normal-Gamma joint law on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def normalGammaTransform (μ κ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (μ + (√(κ * q.1))⁻¹ * q.2, q.1)
theorem normalGammaTransform_def (μ κ : ℝ) (q : ℝ × ℝ) :
    normalGammaTransform μ κ q = (μ + (√(κ * q.1))⁻¹ * q.2, q.1) := by rfl
@[simp, grind =] theorem normalGammaTransform_fst (μ κ : ℝ) (q : ℝ × ℝ) :
    (normalGammaTransform μ κ q).1 = μ + (√(κ * q.1))⁻¹ * q.2 := by rfl
@[simp, grind =] theorem normalGammaTransform_snd (μ κ : ℝ) (q : ℝ × ℝ) :
    (normalGammaTransform μ κ q).2 = q.1 := by rfl
private lemma measurable_normalGammaTransform (μ κ : ℝ) :
    Measurable (normalGammaTransform μ κ) := by unfold normalGammaTransform; fun_prop

/-- **Normal-Gamma joint probability measure** $\mathrm{NG}(\mu, \kappa, \alpha, \beta)$ on
$(\mu_0, \lambda) \in \mathbb{R} \times \mathbb{R}$. -/
noncomputable def normalGammaMeasure (μ κ α β : ℝ) : Measure (ℝ × ℝ) :=
  ((gammaMeasure α β).prod (gaussianReal 0 1)).map (normalGammaTransform μ κ)
theorem normalGammaMeasure_def (μ κ α β : ℝ) :
    normalGammaMeasure μ κ α β =
      ((gammaMeasure α β).prod (gaussianReal 0 1)).map (normalGammaTransform μ κ) := by rfl

/-- Precision marginal of `normalGammaMeasure μ κ α β` equals `gammaMeasure α β`. -/
@[simp, grind =] theorem normalGammaMeasure_map_snd (μ κ α β : ℝ) :
    (normalGammaMeasure μ κ α β).map Prod.snd = gammaMeasure α β := by
  rw [normalGammaMeasure_def,
    Measure.map_map measurable_snd (measurable_normalGammaTransform μ κ)]
  have hcomp : Prod.snd ∘ normalGammaTransform μ κ = Prod.fst := by ext q; rfl
  rw [hcomp, ← Measure.fst, Measure.fst_prod]

/-- For $\alpha > 0$ and $\beta > 0$, `normalGammaMeasure μ κ α β` is a probability measure. -/
theorem isProbabilityMeasure_normalGammaMeasure (μ κ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (normalGammaMeasure μ κ α β) := by
  have := isProbabilityMeasure_gammaMeasure hα hβ
  exact ⟨by
    rw [normalGammaMeasure_def,
      Measure.map_apply (measurable_normalGammaTransform μ κ) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Under `normalGammaMeasure μ κ α β`, the precision coordinate $p_2$ is a.e. positive. -/
theorem ae_snd_pos_normalGammaMeasure (μ κ α β : ℝ) :
    ∀ᵐ p ∂(normalGammaMeasure μ κ α β), 0 < p.2 := by
  rw [normalGammaMeasure_def, ae_map_iff (measurable_normalGammaTransform μ κ).aemeasurable
    (measurableSet_lt measurable_const measurable_snd)]
  exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_pos_gammaMeasure α β)

private lemma map_gaussianReal_normalGamma_slice (μ : ℝ) {κ lam : ℝ} (hκ : 0 < κ)
    (hlam : 0 < lam) :
    (gaussianReal 0 1).map (fun z ↦ μ + (√(κ * lam))⁻¹ * z) =
      gaussianReal μ ((κ * lam)⁻¹).toNNReal := by
  have hcomp : (fun z : ℝ ↦ μ + (√(κ * lam))⁻¹ * z) =
      (fun y : ℝ ↦ μ + y) ∘ (fun z : ℝ ↦ (√(κ * lam))⁻¹ * z) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    mul_zero, gaussianReal_map_const_add, zero_add]
  congr 1; ext
  simp only [NNReal.coe_mk, mul_one, Real.coe_toNNReal _ (inv_nonneg.mpr (mul_pos hκ hlam).le),
    inv_pow, Real.sq_sqrt (mul_pos hκ hlam).le]

/-- **Hierarchical disintegration of `normalGammaMeasure`**: integrating $g$ against
`normalGammaMeasure μ κ α β` ($\kappa > 0, \alpha > 0, \beta > 0$) agrees with iterating
$\mathcal{N}(\mu, (\kappa \lambda)^{-1})$ inside $\mathrm{Gamma}(\alpha, \beta)$. -/
theorem integral_normalGammaMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : ℝ) {κ α β : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hβ : 0 < β)
    {g : ℝ × ℝ → F} (hg : Integrable g (normalGammaMeasure μ κ α β)) :
    ∫ p, g p ∂(normalGammaMeasure μ κ α β) =
      ∫ lam, (∫ m, g (m, lam) ∂(gaussianReal μ ((κ * lam)⁻¹).toNNReal)) ∂(gammaMeasure α β) := by
  have : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  have hT := measurable_normalGammaTransform μ κ
  let g' : ℝ × ℝ → F := hg.aestronglyMeasurable.mk g
  have hg'_sm : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_ae : g =ᵐ[normalGammaMeasure μ κ α β] g' := hg.aestronglyMeasurable.ae_eq_mk
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hg_ae
  have hg'_int : Integrable g' (normalGammaMeasure μ κ α β) := hg.congr hg_ae
  have hprod_int : Integrable (fun q ↦ g' (normalGammaTransform μ κ q))
      ((gammaMeasure α β).prod (gaussianReal 0 1)) := by
    rw [normalGammaMeasure_def] at hg'_int
    exact (integrable_map_measure hg'_sm.aestronglyMeasurable hT.aemeasurable).mp hg'_int
  rw [integral_congr_ae hg_ae, normalGammaMeasure_def,
    integral_map hT.aemeasurable hg'_sm.aestronglyMeasurable, integral_prod _ hprod_int]
  have hpre_null : ((gammaMeasure α β).prod (gaussianReal 0 1))
      (normalGammaTransform μ κ ⁻¹' N) = 0 := by
    rwa [normalGammaMeasure_def, Measure.map_apply hT hN_meas] at hN_null
  have hpre_ae : ∀ᵐ q ∂((gammaMeasure α β).prod (gaussianReal 0 1)),
      normalGammaTransform μ κ q ∉ N := by
    rw [ae_iff]; convert hpre_null using 2; ext q; simp
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_gammaMeasure α β, Measure.ae_ae_of_ae_prod hpre_ae] with lam hlam hslice
  let φ : ℝ → ℝ := fun z ↦ μ + (√(κ * lam))⁻¹ * z
  have hφ : Measurable φ := by fun_prop
  have hsec : Measurable (fun m : ℝ ↦ (m, lam)) := measurable_id.prodMk measurable_const
  have hmap_eq : (gaussianReal 0 1).map φ = gaussianReal μ ((κ * lam)⁻¹).toNNReal :=
    map_gaussianReal_normalGamma_slice μ hκ hlam
  have hslice_map : ∀ᵐ m ∂(gaussianReal μ ((κ * lam)⁻¹).toNNReal), (m, lam) ∉ N := by
    rw [← hmap_eq]; exact (ae_map_iff hφ.aemeasurable (hN_meas.preimage hsec).compl).mpr hslice
  have hae_m : (fun m ↦ g (m, lam)) =ᵐ[gaussianReal μ ((κ * lam)⁻¹).toNNReal]
      fun m ↦ g' (m, lam) :=
    hslice_map.mono fun m hm ↦ by by_contra hne; exact hm (hN_sub hne)
  rw [integral_congr_ae hae_m, ← hmap_eq]
  exact (integral_map hφ.aemeasurable (hg'_sm.comp_measurable hsec).aestronglyMeasurable).symm

private noncomputable def gaussEtaMap (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1 * p.2, -p.2 / 2]

private lemma measurable_withLp_fin2 {X : Type*} [MeasurableSpace X] {f₀ f₁ : X → ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) :
    Measurable (fun x ↦ WithLp.toLp 2 ![f₀ x, f₁ x]) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  exact e.continuous.measurable.comp (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> simpa)

private lemma withLp_fin2_eq_smul_basis (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) =
      a • WithLp.toLp 2 ![1, 0] + b • WithLp.toLp 2 ![0, 1] := by ext i; fin_cases i <;> simp

private lemma integrable_and_integral_withLp_fin2 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f₀ f₁ : Ω → ℝ} (hf₀ : Integrable f₀ ν) (hf₁ : Integrable f₁ ν) :
    Integrable (fun ω ↦ (WithLp.toLp 2 ![f₀ ω, f₁ ω] : EuclideanSpace ℝ (Fin 2))) ν ∧
      ∫ ω, (WithLp.toLp 2 ![f₀ ω, f₁ ω] : EuclideanSpace ℝ (Fin 2)) ∂ν =
        WithLp.toLp 2 ![∫ ω, f₀ ω ∂ν, ∫ ω, f₁ ω ∂ν] := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hrew : (fun ω ↦ (WithLp.toLp 2 ![f₀ ω, f₁ ω] : EuclideanSpace ℝ (Fin 2))) =
      fun ω ↦ f₀ ω • e₀ + f₁ ω • e₁ := funext fun ω ↦ withLp_fin2_eq_smul_basis (f₀ ω) (f₁ ω)
  rw [hrew]; refine ⟨(hf₀.smul_const e₀).add (hf₁.smul_const e₁), ?_⟩
  rw [integral_add (hf₀.smul_const e₀) (hf₁.smul_const e₁), integral_smul_const,
    integral_smul_const, ← withLp_fin2_eq_smul_basis]

/-- Natural-parameter clamp map sending $(m, \lambda)$ with $\lambda > 0$ to
$(m \lambda, -\lambda / 2)^\top \in \Omega$ and nonpositive $\lambda$ to $(0, -1/2)^\top \in
\Omega$. -/
noncomputable def gaussEtaClamp (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if 0 < p.2 then WithLp.toLp 2 ![p.1 * p.2, -p.2 / 2] else WithLp.toLp 2 ![0, -2⁻¹]
theorem gaussEtaClamp_def (p : ℝ × ℝ) :
    gaussEtaClamp p =
      if 0 < p.2 then WithLp.toLp 2 ![p.1 * p.2, -p.2 / 2] else WithLp.toLp 2 ![0, -2⁻¹] := by rfl
@[simp, grind =] theorem gaussEtaClamp_of_pos (m : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    gaussEtaClamp (m, lam) = WithLp.toLp 2 ![m * lam, -lam / 2] := by
  rw [gaussEtaClamp_def, ite_eq_left hlam]

/-- Measurability of `gaussEtaClamp`. -/
theorem measurable_gaussEtaClamp : Measurable gaussEtaClamp :=
  Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (measurable_withLp_fin2 (measurable_fst.mul measurable_snd) (measurable_snd.neg.div_const 2))
    measurable_const

/-- Markov likelihood kernel on $\mathbb{R} \times \mathbb{R}$ mapping $(m, \lambda)$ ($\lambda >
0$) to `gaussianReal m (lam⁻¹).toNNReal` via `expFamilyKernel`. -/
noncomputable def gaussPrecisionKernel : Kernel (ℝ × ℝ) ℝ :=
  Kernel.comap (expFamilyKernel volume gaussBase gaussSuffStat gaussLogPartitionLp)
    gaussEtaClamp measurable_gaussEtaClamp
theorem gaussPrecisionKernel_def :
    gaussPrecisionKernel =
      Kernel.comap (expFamilyKernel volume gaussBase gaussSuffStat gaussLogPartitionLp)
        gaussEtaClamp measurable_gaussEtaClamp := by rfl

/-- Pointwise evaluation of `gaussPrecisionKernel` on $\mathbb{R} \times \mathbb{R}$. -/
theorem gaussPrecisionKernel_apply (p : ℝ × ℝ) :
    gaussPrecisionKernel p =
      if 0 < p.2 then gaussianReal p.1 (p.2⁻¹).toNNReal else gaussianReal 0 1 := by
  have hmeas_pdf : Measurable (Function.uncurry fun (η : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) ↦
      ENNReal.ofReal (expFamilyPDFReal gaussBase gaussSuffStat gaussLogPartitionLp η ξ)) := by
    have hs : Measurable gaussSuffStat :=
      measurable_withLp_fin2 measurable_id (measurable_id.pow_const 2)
    have h0 : Measurable (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
    have h1 : Measurable (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
    have hA : Measurable gaussLogPartitionLp := by
      change Measurable (fun η : EuclideanSpace ℝ (Fin 2) ↦
        -(η 0) ^ 2 / (4 * η 1) - 2⁻¹ * Real.log (-2 * η 1)); fun_prop
    exact measurable_uncurry_ofReal_expFamilyPDFReal (by unfold gaussBase; fun_prop) hs hA
  rw [gaussPrecisionKernel_def, Kernel.comap_apply, expFamilyKernel_apply _ hmeas_pdf,
    gaussEtaClamp_def]
  split_ifs with hp
  · exact (gaussianReal_eq_expFamilyMeasure p.1 hp).symm
  · have h01 : (WithLp.toLp 2 ![0, -2⁻¹] : EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 ![0 * 1, -(1 : ℝ) / 2] := by ext i; fin_cases i <;> norm_num
    have hv1 : ((1 : ℝ)⁻¹).toNNReal = 1 := by simp
    rw [h01, ← gaussianReal_eq_expFamilyMeasure 0 one_pos, hv1]

@[simp, grind =] theorem gaussPrecisionKernel_of_pos (m : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    gaussPrecisionKernel (m, lam) = gaussianReal m (lam⁻¹).toNNReal := by
  rw [gaussPrecisionKernel_apply, ite_eq_left hlam]

instance isMarkovKernel_gaussPrecisionKernel : IsMarkovKernel gaussPrecisionKernel :=
  ⟨fun p ↦ by rw [gaussPrecisionKernel_apply]; split_ifs <;> infer_instance⟩

private lemma posteriorPredictive_normalGamma_eq_map_prod
    (μ : ℝ) {κ α β : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hβ : 0 < β) :
    posteriorPredictive gaussPrecisionKernel (normalGammaMeasure μ κ α β) =
      ((gammaMeasure α β).prod (gaussianReal 0 1)).map
        (fun q : ℝ × ℝ ↦ μ + √((κ + 1) / (κ * q.1)) * q.2) := by
  have : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  have hT := measurable_normalGammaTransform μ κ
  have hK : Measurable (gaussPrecisionKernel : ℝ × ℝ → Measure ℝ) := Kernel.measurable _
  rw [posteriorPredictive_def, normalGammaMeasure_def,
    Measure.bind_map hT.aemeasurable hK.aemeasurable]
  let a : ℝ := (√(κ + 1))⁻¹
  let b : ℝ := √(κ / (κ + 1))
  have hκ1 : 0 < κ + 1 := by linarith
  have hab : a ^ 2 + b ^ 2 = 1 := by
    simp only [a, b, inv_pow, Real.sq_sqrt hκ1.le, Real.sq_sqrt (div_pos hκ hκ1).le]
    field_simp [hκ1.ne']; ring
  ext1 S hS
  have hcomp : Measurable (fun q : ℝ × ℝ ↦ gaussPrecisionKernel (normalGammaTransform μ κ q)) :=
    hK.comp hT
  have hmeas_lhs :
      Measurable (fun q : ℝ × ℝ ↦ gaussPrecisionKernel (normalGammaTransform μ κ q) S) :=
    (Measure.measurable_coe hS).comp hcomp
  let F : ℝ × ℝ → ℝ := fun q ↦ μ + √((κ + 1) / (κ * q.1)) * q.2
  have hmeas_rhs : Measurable F := by dsimp only [F]; unfold Real.sqrt; fun_prop
  have hind : ∀ ν : Measure ℝ, ν S = ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂ν := fun ν ↦ by
    rw [lintegral_indicator hS, setLIntegral_one]
  rw [Measure.bind_apply hS hcomp.aemeasurable, lintegral_prod _ hmeas_lhs.aemeasurable,
    hind (((gammaMeasure α β).prod (gaussianReal 0 1)).map F)]
  have hind_meas : Measurable (S.indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator hS
  rw [lintegral_map hind_meas hmeas_rhs,
    lintegral_prod (fun z ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (F z))
      (hind_meas.comp hmeas_rhs).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos_gammaMeasure α β] with lam hlam
  have hκlam : 0 < κ * lam := mul_pos hκ hlam
  have ha_coeff : √((κ + 1) / (κ * lam)) * a = (√(κ * lam))⁻¹ := by
    dsimp only [a]
    rw [Real.sqrt_div hκ1.le, div_mul_eq_mul_div, mul_inv_cancel₀
      (Real.sqrt_pos.mpr hκ1).ne', one_div]
  have hb_coeff : √((κ + 1) / (κ * lam)) * b = (√lam)⁻¹ := by
    dsimp only [b]
    rw [← Real.sqrt_mul (div_pos hκ1 hκlam).le]
    have hsimp : (κ + 1) / (κ * lam) * (κ / (κ + 1)) = lam⁻¹ := by
      field_simp [hκ1.ne', hκ.ne', hlam.ne']
    rw [hsimp, Real.sqrt_inv]
  have hinner : ∀ z₁ : ℝ, gaussPrecisionKernel (normalGammaTransform μ κ (lam, z₁)) S =
      ∫⁻ z₂, S.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (μ + (√(κ * lam))⁻¹ * z₁ + (√lam)⁻¹ * z₂) ∂(gaussianReal 0 1) := fun z₁ ↦ by
    rw [normalGammaTransform_def]
    dsimp only
    rw [gaussPrecisionKernel_of_pos _ hlam]
    have hmap_slice : gaussianReal (μ + (√(κ * lam))⁻¹ * z₁) (lam⁻¹).toNNReal =
        (gaussianReal 0 1).map (fun z₂ ↦ μ + (√(κ * lam))⁻¹ * z₁ + (√lam)⁻¹ * z₂) := by
      rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
      congr 1; ext
      rw [NNReal.coe_mk, Real.coe_toNNReal _ (inv_nonneg.mpr hlam.le), inv_pow,
        Real.sq_sqrt hlam.le]
    rw [hmap_slice, hind, lintegral_map hind_meas (by fun_prop)]
  simp_rw [hinner]
  have hprod_meas : Measurable (fun p : ℝ × ℝ ↦
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (μ + (√(κ * lam))⁻¹ * p.1 + (√lam)⁻¹ * p.2)) :=
    hind_meas.comp (by fun_prop)
  rw [← lintegral_prod _ hprod_meas.aemeasurable]
  have hrewrite : (fun p : ℝ × ℝ ↦
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (μ + (√(κ * lam))⁻¹ * p.1 + (√lam)⁻¹ * p.2)) =
      fun p : ℝ × ℝ ↦
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (μ + √((κ + 1) / (κ * lam)) * (a * p.1 + b * p.2)) := by
    ext p; congr 1
    rw [mul_add, ← mul_assoc, ← mul_assoc, ha_coeff, hb_coeff]; ring
  rw [hrewrite]
  conv_rhs => rw [← gaussianReal_map_linear_combination a b hab]
  have hF_meas :
      Measurable (fun y : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (F (lam, y))) :=
    hind_meas.comp (by dsimp only [F]; fun_prop)
  rw [lintegral_map hF_meas (by fun_prop)]

/-- **Measure-level Student-$t$ posterior predictive law for the Normal-Gamma model**:
for $\mu \in \mathbb{R}$ and $\kappa, \alpha, \beta > 0$,
$\mathrm{posteriorPredictive}\,\mathrm{gaussPrecisionKernel}\,
  (\mathrm{normalGammaMeasure}\,\mu\,\kappa\,\alpha\,\beta)$
coincides with the location-scale pushforward of `studentTMeasure (2 * α)` under
$z \mapsto \mu + \sqrt{\frac{\beta(\kappa + 1)}{\alpha \kappa}}\,z$. -/
theorem posteriorPredictive_normalGamma_eq_map_studentT
    (μ : ℝ) {κ α β : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hβ : 0 < β) :
    posteriorPredictive gaussPrecisionKernel (normalGammaMeasure μ κ α β) =
      (studentTMeasure (2 * α)).map (fun z ↦ μ + √(β * (κ + 1) / (α * κ)) * z) := by
  have : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  have : IsProbabilityMeasure (gammaMeasure α (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure hα (by norm_num)
  have hmul : Measurable (fun x : ℝ ↦ 2 * β * x) := by fun_prop
  have hprod_eq : (gaussianReal 0 1).prod ((gammaMeasure α β).map (fun x ↦ 2 * β * x)) =
      (((gammaMeasure α β).prod (gaussianReal 0 1)).map Prod.swap).map
        (Prod.map id (fun x ↦ 2 * β * x)) := by
    rw [Measure.prod_swap,
      ← Measure.map_prod_map (gaussianReal 0 1) (gammaMeasure α β) measurable_id hmul,
      Measure.map_id]
  rw [posteriorPredictive_normalGamma_eq_map_prod μ hκ hα hβ,
    ← map_div_sqrt_chiSquaredMeasure (by linarith : 0 < 2 * α),
    chiSquaredMeasure_eq_gammaMeasure (by linarith : 0 < 2 * α),
    show (2 * α) / 2 = α by ring,
    show (1 / 2 : ℝ) = β / (2 * β) by field_simp [hβ.ne'],
    ← gammaMeasure_map_const_mul (a := α) (r := β) (c := 2 * β) (by positivity),
    hprod_eq,
    Measure.map_map (by unfold Real.sqrt; fun_prop) (by fun_prop),
    Measure.map_map (by unfold Real.sqrt; fun_prop) (measurable_id.prodMap hmul),
    Measure.map_map (by unfold Real.sqrt; fun_prop) measurable_swap]
  refine Measure.map_congr ?_
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
    (ae_pos_gammaMeasure α β)] with q hq
  dsimp only [Function.comp_def, Prod.map_apply, id_eq, Prod.swap]
  have hnum : 0 ≤ β * (κ + 1) / (α * κ) := by positivity
  rw [show √(β * (κ + 1) / (α * κ)) * (q.2 / √(2 * β * q.1 / (2 * α))) =
      (√(β * (κ + 1) / (α * κ)) / √(2 * β * q.1 / (2 * α))) * q.2 by ring,
    ← Real.sqrt_div hnum]
  congr 2
  field_simp [hβ.ne', hα.ne', hκ.ne', hq.ne']

/-- **Canonical Normal-Gamma Student-$t$ posterior predictive law** at $\alpha = (\kappa + 1)/2$:
$\mathrm{posteriorPredictive}\,\mathrm{gaussPrecisionKernel}\,
  (\mathrm{normalGammaMeasure}\,\mu\,\kappa\,((\kappa + 1)/2)\,\beta)$
equals the location-scale pushforward of `studentTMeasure (κ + 1)` under
$z \mapsto \mu + \sqrt{2 \beta / \kappa}\,z$. -/
theorem posteriorPredictive_normalGamma_eq_map_studentT_of_kappa
    (μ : ℝ) {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) :
    posteriorPredictive gaussPrecisionKernel (normalGammaMeasure μ κ ((κ + 1) / 2) β) =
      (studentTMeasure (κ + 1)).map (fun z ↦ μ + √(2 * β / κ) * z) := by
  have h := posteriorPredictive_normalGamma_eq_map_studentT μ hκ (by positivity : 0 < (κ + 1) / 2)
    hβ
  have hκ1 : κ + 1 ≠ 0 := by linarith
  have h2a : 2 * ((κ + 1) / 2) = κ + 1 := by ring
  have hscale : β * (κ + 1) / ((κ + 1) / 2 * κ) = 2 * β / κ := by
    field_simp [hκ1, hκ.ne']
  rwa [h2a, hscale] at h

/-- **Density presentation of the Normal-Gamma Student-$t$ posterior predictive law** in terms of
`TauCeti.Probability.affineDensity` and `studentTPDF`. -/
theorem posteriorPredictive_normalGamma_eq_withDensity_studentTPDF
    (μ : ℝ) {κ α β : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hβ : 0 < β) :
    posteriorPredictive gaussPrecisionKernel (normalGammaMeasure μ κ α β) =
      volume.withDensity
        (affineDensity μ (√(β * (κ + 1) / (α * κ))) (studentTPDF (2 * α))) := by
  have hs_ne : √(β * (κ + 1) / (α * κ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [posteriorPredictive_normalGamma_eq_map_studentT μ hκ hα hβ, studentTMeasure_def,
    map_affine_withDensity_volume _ hs_ne]

/-- **Explicit location-scale Student-$t$ density formula** for `affineDensity μ (√σ2)
(studentTPDF ν)` when $\nu > 0$ and $\sigma^2 > 0$. -/
theorem affineDensity_sqrt_studentTPDF_eq
    (μ : ℝ) {ν σ2 : ℝ} (hν : 0 < ν) (hσ2 : 0 < σ2) (ξ : ℝ) :
    affineDensity μ (√σ2) (studentTPDF ν) ξ = ENNReal.ofReal
      (Real.Gamma ((ν + 1) / 2) / (√(ν * π * σ2) * Real.Gamma (ν / 2)) *
        (1 + (ξ - μ) ^ 2 / (ν * σ2)) ^ (-((ν + 1) / 2))) := by
  have hs : 0 < √σ2 := Real.sqrt_pos.mpr hσ2
  rw [affineDensity_apply, abs_of_pos hs, studentTPDF_of_pos hν,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
  congr 1
  have hsqrt : √(ν * π) * √σ2 = √(ν * π * σ2) := (Real.sqrt_mul (by positivity) σ2).symm
  have hsq : ((ξ - μ) / √σ2) ^ 2 / ν = (ξ - μ) ^ 2 / (ν * σ2) := by
    rw [div_pow, Real.sq_sqrt hσ2.le, div_div, mul_comm σ2 ν]
  rw [hsq, inv_mul_eq_div, div_mul_eq_mul_div, div_div, mul_right_comm _ (Real.Gamma (ν / 2)),
    hsqrt, mul_comm _ (Real.Gamma (ν / 2)), ← div_mul_eq_mul_div]

private lemma sqrt_mul_inv_eq {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) :
    lam * (√(κ * lam))⁻¹ = (√κ)⁻¹ * lam ^ (2⁻¹ : ℝ) := by
  rw [Real.sqrt_mul hκ.le, mul_inv_rev, show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hsq : √lam * √lam = lam := Real.mul_self_sqrt hlam.le
  calc lam * ((√lam)⁻¹ * (√κ)⁻¹) = (√κ)⁻¹ * ((√lam * √lam) * (√lam)⁻¹) := by rw [hsq]; ring
    _ = (√κ)⁻¹ * √lam := by rw [mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hlam).ne']

private lemma normalGamma_eta_integrable_and_mean (μ : ℝ) {κ α β : ℝ}
    (hκ : 0 < κ) (hα : 0 < α) (hβ : 0 < β) :
    Integrable gaussEtaMap (normalGammaMeasure μ κ α β) ∧
      expectedNatParamMap (normalGammaMeasure μ κ α β) gaussEtaMap =
        WithLp.toLp 2 ![μ * α / β, -α / (2 * β)] := by
  have : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  have hT := measurable_normalGammaTransform μ κ
  have hmeas_eta : Measurable gaussEtaMap :=
    measurable_withLp_fin2 (measurable_fst.mul measurable_snd) (measurable_snd.neg.div_const 2)
  have hlam_int : Integrable (fun lam : ℝ ↦ lam) (gammaMeasure α β) := by
    simpa using integrable_pow_gammaMeasure hα hβ 1
  have hrpow_int : Integrable (fun lam : ℝ ↦ (√κ)⁻¹ * lam ^ (2⁻¹ : ℝ)) (gammaMeasure α β) :=
    ((integrable_rpow_gammaMeasure_iff hα hβ (2⁻¹ : ℝ)).mpr (by linarith)).const_mul (√κ)⁻¹
  have hz_int : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hp₁ : Integrable (fun q : ℝ × ℝ ↦ (μ * q.1) * (1 : ℝ))
      ((gammaMeasure α β).prod (gaussianReal 0 1)) :=
    (hlam_int.const_mul μ).smul_prod (integrable_const (1 : ℝ))
  have hp₂ : Integrable (fun q : ℝ × ℝ ↦ ((√κ)⁻¹ * q.1 ^ (2⁻¹ : ℝ)) * q.2)
      ((gammaMeasure α β).prod (gaussianReal 0 1)) := hrpow_int.smul_prod hz_int
  have hf₀_ae : (fun q : ℝ × ℝ ↦ (normalGammaTransform μ κ q).1 * (normalGammaTransform μ κ q).2)
      =ᵐ[(gammaMeasure α β).prod (gaussianReal 0 1)]
        fun q ↦ (μ * q.1) * (1 : ℝ) + ((√κ)⁻¹ * q.1 ^ (2⁻¹ : ℝ)) * q.2 := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_pos_gammaMeasure α β)] with q hq
    simp only [normalGammaTransform_fst, normalGammaTransform_snd]
    calc (μ + (√(κ * q.1))⁻¹ * q.2) * q.1 = μ * q.1 + (q.1 * (√(κ * q.1))⁻¹) * q.2 := by ring
      _ = (μ * q.1) * 1 + ((√κ)⁻¹ * q.1 ^ (2⁻¹ : ℝ)) * q.2 := by rw [sqrt_mul_inv_eq hκ hq]; ring
  have hf₀_int := (hp₁.fun_add hp₂).congr hf₀_ae.symm
  have hf₁_int : Integrable (fun q : ℝ × ℝ ↦ -(normalGammaTransform μ κ q).2 / 2)
      ((gammaMeasure α β).prod (gaussianReal 0 1)) := by
    simpa using (hlam_int.neg.div_const 2).smul_prod (integrable_const (1 : ℝ))
  obtain ⟨hvec_int, hvec_eq⟩ := integrable_and_integral_withLp_fin2 hf₀_int hf₁_int
  refine ⟨by
    rw [normalGammaMeasure_def]
    exact (integrable_map_measure hmeas_eta.aestronglyMeasurable
      hT.aemeasurable).mpr hvec_int, ?_⟩
  rw [expectedNatParamMap_def, normalGammaMeasure_def,
    integral_map hT.aemeasurable hmeas_eta.aestronglyMeasurable]
  change ∫ q, WithLp.toLp 2 ![(normalGammaTransform μ κ q).1 * (normalGammaTransform μ κ q).2,
    -(normalGammaTransform μ κ q).2 / 2] ∂((gammaMeasure α β).prod (gaussianReal 0 1)) = _
  rw [hvec_eq]
  have hint₀ : ∫ q, (normalGammaTransform μ κ q).1 * (normalGammaTransform μ κ q).2
      ∂((gammaMeasure α β).prod (gaussianReal 0 1)) = μ * α / β := by
    rw [integral_congr_ae hf₀_ae, integral_add hp₁ hp₂,
      integral_prod_mul (fun lam ↦ μ * lam) (fun _ ↦ (1 : ℝ)),
      integral_prod_mul (fun lam ↦ (√κ)⁻¹ * lam ^ (2⁻¹ : ℝ)) (fun z ↦ z),
      integral_id_gaussianReal, mul_zero, add_zero, integral_const, probReal_univ, smul_eq_mul,
      one_mul, mul_one, integral_const_mul, integral_id_gammaMeasure hα hβ, mul_div_assoc]
  have hint₁ : ∫ q, -(normalGammaTransform μ κ q).2 / 2
      ∂((gammaMeasure α β).prod (gaussianReal 0 1)) = -α / (2 * β) := by
    change ∫ q, (fun lam ↦ -lam / 2) q.1 ∂((gammaMeasure α β).prod (gaussianReal 0 1)) = _
    rw [integral_fun_fst (fun lam ↦ -lam / 2), probReal_univ, smul_eq_mul, one_mul, integral_div,
      integral_neg, integral_id_gammaMeasure hα hβ]; ring
  rw [hint₀, hint₁]

private lemma normalGamma_logPartition_integrable_and_gap (μ : ℝ) {κ α β : ℝ}
    (hκ : 0 < κ) (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun p ↦ gaussLogPartitionLp (gaussEtaMap p)) (normalGammaMeasure μ κ α β) ∧
      expectedLogPartitionGapMap (normalGammaMeasure μ κ α β) gaussEtaMap gaussLogPartitionLp =
        gaussUnknownVarGap α κ := by
  have : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  have hT := measurable_normalGammaTransform μ κ
  have hmeas_A : Measurable (fun p : ℝ × ℝ ↦ gaussLogPartitionLp (gaussEtaMap p)) := by
    change Measurable (fun p : ℝ × ℝ ↦
      -(p.1 * p.2) ^ 2 / (4 * (-p.2 / 2)) - 2⁻¹ * Real.log (-2 * (-p.2 / 2))); fun_prop
  have hlam_int : Integrable (fun lam : ℝ ↦ lam) (gammaMeasure α β) := by
    simpa using integrable_pow_gammaMeasure hα hβ 1
  have hrpow_int : Integrable (fun lam : ℝ ↦ (μ * (√κ)⁻¹) * lam ^ (2⁻¹ : ℝ)) (gammaMeasure α β) :=
    ((integrable_rpow_gammaMeasure_iff hα hβ (2⁻¹ : ℝ)).mpr (by linarith)).const_mul (μ * (√κ)⁻¹)
  have hz_int : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hz2_int : Integrable (fun z : ℝ ↦ (2 * κ)⁻¹ * z ^ 2) (gaussianReal 0 1) := by
    have hsq : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
      simpa using integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) 0
    exact hsq.const_mul (2 * κ)⁻¹
  have hlog_int : Integrable (fun lam : ℝ ↦ -(2⁻¹ * Real.log lam)) (gammaMeasure α β) :=
    ((integrable_log_gammaMeasure hα hβ).const_mul 2⁻¹).neg
  let g₁ : ℝ × ℝ → ℝ := fun q ↦ (2⁻¹ * μ ^ 2 * q.1) * (1 : ℝ)
  let g₂ : ℝ × ℝ → ℝ := fun q ↦ ((μ * (√κ)⁻¹) * q.1 ^ (2⁻¹ : ℝ)) * q.2
  let g₃ : ℝ × ℝ → ℝ := fun q ↦ (1 : ℝ) * ((2 * κ)⁻¹ * q.2 ^ 2)
  let g₄ : ℝ × ℝ → ℝ := fun q ↦ (-(2⁻¹ * Real.log q.1)) * (1 : ℝ)
  have hg₁ : Integrable g₁ ((gammaMeasure α β).prod (gaussianReal 0 1)) :=
    (hlam_int.const_mul (2⁻¹ * μ ^ 2)).smul_prod (integrable_const (1 : ℝ))
  have hg₂ : Integrable g₂ ((gammaMeasure α β).prod (gaussianReal 0 1)) :=
    hrpow_int.smul_prod hz_int
  have hg₃ : Integrable g₃ ((gammaMeasure α β).prod (gaussianReal 0 1)) :=
    (integrable_const (1 : ℝ)).smul_prod hz2_int
  have hg₄ : Integrable g₄ ((gammaMeasure α β).prod (gaussianReal 0 1)) :=
    hlog_int.smul_prod (integrable_const (1 : ℝ))
  have hae_A : (fun q : ℝ × ℝ ↦ gaussLogPartitionLp (gaussEtaMap (normalGammaTransform μ κ q)))
      =ᵐ[(gammaMeasure α β).prod (gaussianReal 0 1)]
        fun q ↦ ((g₁ q + g₂ q) + g₃ q) + g₄ q := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_pos_gammaMeasure α β)] with q hq
    have hq_pos : 0 < q.1 := hq
    have h1 := gaussUnknownVarLogPartition_eta (normalGammaTransform μ κ q).1
      (show 0 < (normalGammaTransform μ κ q).2 from hq_pos)
    change gaussUnknownVarLogPartition
        (gaussUnknownVarEta (normalGammaTransform μ κ q).1 (normalGammaTransform μ κ q).2).1
        (gaussUnknownVarEta (normalGammaTransform μ κ q).1 (normalGammaTransform μ κ q).2).2 = _
    rw [h1]; simp only [normalGammaTransform_fst, normalGammaTransform_snd, g₁, g₂, g₃, g₄]
    have hκ_ne : κ ≠ 0 := hκ.ne'; have hq_ne : q.1 ≠ 0 := hq_pos.ne'
    have hsq_inv : ((√(κ * q.1))⁻¹) ^ 2 * q.1 = κ⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (mul_pos hκ hq_pos).le]; field_simp [hκ_ne, hq_ne]
    calc 2⁻¹ * ((μ + (√(κ * q.1))⁻¹ * q.2) ^ 2 * q.1) - 2⁻¹ * Real.log q.1
        = 2⁻¹ * μ ^ 2 * q.1 + μ * (q.1 * (√(κ * q.1))⁻¹) * q.2 +
            2⁻¹ * (((√(κ * q.1))⁻¹) ^ 2 * q.1) * q.2 ^ 2 - 2⁻¹ * Real.log q.1 := by ring
      _ = ((2⁻¹ * μ ^ 2 * q.1 * 1 + μ * (√κ)⁻¹ * q.1 ^ (2⁻¹ : ℝ) * q.2) +
            1 * ((2 * κ)⁻¹ * q.2 ^ 2)) + -(2⁻¹ * Real.log q.1) * 1 := by
          rw [sqrt_mul_inv_eq hκ hq_pos, hsq_inv]; ring
  have hA_prod_int := (((hg₁.fun_add hg₂).fun_add hg₃).fun_add hg₄).congr hae_A.symm
  refine ⟨by
    rw [normalGammaMeasure_def]
    exact (integrable_map_measure hmeas_A.aestronglyMeasurable
      hT.aemeasurable).mpr hA_prod_int, ?_⟩
  rw [expectedLogPartitionGapMap_def, (normalGamma_eta_integrable_and_mean μ hκ hα hβ).2,
    normalGammaMeasure_def, integral_map hT.aemeasurable hmeas_A.aestronglyMeasurable,
    integral_congr_ae hae_A, integral_add ((hg₁.fun_add hg₂).fun_add hg₃) hg₄,
    integral_add (hg₁.fun_add hg₂) hg₃, integral_add hg₁ hg₂]
  have hi₁ : ∫ q, g₁ q ∂((gammaMeasure α β).prod (gaussianReal 0 1)) = 2⁻¹ * μ ^ 2 * (α / β) := by
    change ∫ q, (fun lam ↦ 2⁻¹ * μ ^ 2 * lam) q.1 * (fun _ ↦ (1 : ℝ)) q.2
      ∂((gammaMeasure α β).prod (gaussianReal 0 1)) = _
    rw [integral_prod_mul (fun lam ↦ 2⁻¹ * μ ^ 2 * lam) (fun _ ↦ (1 : ℝ)), integral_const,
      probReal_univ, smul_eq_mul, one_mul, mul_one, integral_const_mul,
      integral_id_gammaMeasure hα hβ]
  have hi₂ : ∫ q, g₂ q ∂((gammaMeasure α β).prod (gaussianReal 0 1)) = 0 := by
    change ∫ q, (fun lam ↦ (μ * (√κ)⁻¹) * lam ^ (2⁻¹ : ℝ)) q.1 * (fun z ↦ z) q.2
      ∂((gammaMeasure α β).prod (gaussianReal 0 1)) = 0
    rw [integral_prod_mul (fun lam ↦ (μ * (√κ)⁻¹) * lam ^ (2⁻¹ : ℝ)) (fun z ↦ z),
      integral_id_gaussianReal, mul_zero]
  have hi₃ : ∫ q, g₃ q ∂((gammaMeasure α β).prod (gaussianReal 0 1)) = (2 * κ)⁻¹ := by
    change ∫ q, (fun _ ↦ (1 : ℝ)) q.1 * (fun z ↦ (2 * κ)⁻¹ * z ^ 2) q.2
      ∂((gammaMeasure α β).prod (gaussianReal 0 1)) = (2 * κ)⁻¹
    rw [integral_prod_mul (fun _ ↦ (1 : ℝ)) (fun z ↦ (2 * κ)⁻¹ * z ^ 2), integral_const,
      probReal_univ, smul_eq_mul, one_mul, one_mul, integral_const_mul,
      TauCeti.Probability.integral_sq_gaussianReal]; simp
  have hi₄ : ∫ q, g₄ q ∂((gammaMeasure α β).prod (gaussianReal 0 1)) =
      -(2⁻¹ * (Real.digamma α - Real.log β)) := by
    change ∫ q, (fun lam ↦ -(2⁻¹ * Real.log lam)) q.1 * (fun _ ↦ (1 : ℝ)) q.2
      ∂((gammaMeasure α β).prod (gaussianReal 0 1)) = _
    rw [integral_prod_mul (fun lam ↦ -(2⁻¹ * Real.log lam)) (fun _ ↦ (1 : ℝ)), integral_const,
      probReal_univ, smul_eq_mul, one_mul, mul_one, integral_neg, integral_const_mul,
      integral_log_gammaMeasure hα hβ]
  have hA_hat : gaussLogPartitionLp (WithLp.toLp 2 ![μ * α / β, -α / (2 * β)]) =
      2⁻¹ * (μ ^ 2 * (α / β)) - 2⁻¹ * (Real.log α - Real.log β) := by
    have heq := gaussUnknownVarLogPartition_eta μ (div_pos hα hβ)
    rw [gaussUnknownVarEta_fst, gaussUnknownVarEta_snd,
      show μ * (α / β) = μ * α / β by ring, show -(α / β) / 2 = -α / (2 * β) by ring,
      Real.log_div hα.ne' hβ.ne'] at heq
    exact heq
  have hκ_ne : κ ≠ 0 := hκ.ne'
  rw [hi₁, hi₂, hi₃, hi₄, hA_hat, gaussUnknownVarGap_def]; field_simp [hκ_ne]; ring

private lemma normalGamma_basPE_and_epsStarPE_aux (μ : ℝ) {κ α β : ℝ}
    (hκ : 0 < κ) (hα : 0 < α) (hβ : 0 < β) :
    (∀ ε : ℝ, basPE gaussPrecisionKernel (normalGammaMeasure μ κ α β) ε =
      klBall (gaussianReal μ (β / α).toNNReal) (ε - gaussUnknownVarGap α κ)) ∧
    (∀ (μ_star : ℝ) {v_star : ℝ≥0}, v_star ≠ 0 →
      epsStarPE gaussPrecisionKernel (normalGammaMeasure μ κ α β) (gaussianReal μ_star v_star) =
        2⁻¹ * (Real.log ((v_star : ℝ)⁻¹ * β) +
          ((v_star : ℝ) + (μ_star - μ) ^ 2) / (β / α) - 1 +
          κ⁻¹ - Real.digamma α)) := by
  have : IsProbabilityMeasure (normalGammaMeasure μ κ α β) :=
    isProbabilityMeasure_normalGammaMeasure μ κ hα hβ
  have hbase_pos : ∀ᵐ ξ : ℝ ∂volume, 0 < gaussBase ξ :=
    ae_of_all _ fun _ ↦ by rw [gaussBase_apply]; positivity
  have hP : ∀ᵐ p ∂(normalGammaMeasure μ κ α β), gaussPrecisionKernel p =
      expFamilyMeasure volume gaussBase gaussSuffStat gaussLogPartitionLp (gaussEtaMap p) :=
    (ae_snd_pos_normalGammaMeasure μ κ α β).mono fun ⟨m, lam⟩ hp ↦
      (gaussPrecisionKernel_of_pos m hp).trans (gaussianReal_eq_expFamilyMeasure m hp)
  have hΩ_ae : ∀ᵐ p ∂(normalGammaMeasure μ κ α β), gaussEtaMap p ∈ gaussNatDomain :=
    (ae_snd_pos_normalGammaMeasure μ κ α β).mono fun _ hp ↦ by
      simp [gaussEtaMap, mem_gaussNatDomain_iff]; linarith
  obtain ⟨hη, hη_eq⟩ := normalGamma_eta_integrable_and_mean μ hκ hα hβ
  obtain ⟨hA, hgap_eq⟩ := normalGamma_logPartition_integrable_and_gap μ hκ hα hβ
  have hηhat : expectedNatParamMap (normalGammaMeasure μ κ α β) gaussEtaMap ∈ gaussNatDomain := by
    rw [hη_eq, mem_gaussNatDomain_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hα) (by positivity)
  have hnom : expFamilyMeasure volume gaussBase gaussSuffStat gaussLogPartitionLp
      (expectedNatParamMap (normalGammaMeasure μ κ α β) gaussEtaMap) =
        gaussianReal μ (β / α).toNNReal := by
    rw [hη_eq, show (β / α : ℝ) = ((α / β)⁻¹ : ℝ) by rw [inv_div],
      gaussianReal_eq_expFamilyMeasure μ (div_pos hα hβ)]
    congr 1; ext i; fin_cases i <;> simp <;> ring
  refine ⟨fun ε ↦ ?_, fun μ_star {v_star} hv_star ↦ ?_⟩
  · rw [basPE_eq_klBall_of_expFamily isOpen_gaussNatDomain hbase_pos
      (fun _ h ↦ gauss_expFamily_integrable h) (fun _ h ↦ gauss_expFamily_norm h) hP hΩ_ae hη hA
      hηhat ε, hnom, hgap_eq]
  · have hvs_pos : 0 < (v_star : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv_star)
    have hlam_star : 0 < (v_star : ℝ)⁻¹ := inv_pos.mpr hvs_pos
    have hv_star_eq : (((v_star : ℝ)⁻¹)⁻¹).toNNReal = v_star := by simp
    let η_star : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![μ_star * (v_star : ℝ)⁻¹, -(v_star : ℝ)⁻¹ / 2]
    have hη_star : η_star ∈ gaussNatDomain := by
      simp [η_star, mem_gaussNatDomain_iff]; linarith
    have hstar_eq : gaussianReal μ_star v_star =
        expFamilyMeasure volume gaussBase gaussSuffStat gaussLogPartitionLp η_star := by
      rw [← hv_star_eq, gaussianReal_eq_expFamilyMeasure μ_star hlam_star]
    have heps := (epsStarPE_eq_of_expFamily isOpen_gaussNatDomain hbase_pos
      (fun _ h ↦ gauss_expFamily_integrable h) (fun _ h ↦ gauss_expFamily_norm h) hP hΩ_ae hη hA
      hηhat hη_star).2.1
    have hv_hat_ne : (β / α).toNNReal ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact div_pos hβ hα
    rw [hstar_eq, heps, ← hstar_eq, hnom, hgap_eq,
      gaussUnknownVar_tolerance_eq μ_star μ hv_star hv_hat_ne hα hβ
        (Real.coe_toNNReal _ (div_pos hβ hα).le)]

/-- **General Normal-Gamma KL-ball reduction of $\mathrm{BAS}_{\mathrm{PE}}$**. -/
theorem basPE_normalGamma_gen_eq_klBall (μ : ℝ) {κ α β : ℝ}
    (hκ : 0 < κ) (hα : 0 < α) (hβ : 0 < β) (ε : ℝ) :
    basPE gaussPrecisionKernel (normalGammaMeasure μ κ α β) ε =
      klBall (gaussianReal μ (β / α).toNNReal) (ε - gaussUnknownVarGap α κ) :=
  (normalGamma_basPE_and_epsStarPE_aux μ hκ hα hβ).1 ε

/-- **Canonical Normal-Gamma KL-ball reduction of $\mathrm{BAS}_{\mathrm{PE}}$** at
$\alpha = (\kappa + 1)/2$. -/
theorem basPE_normalGamma_eq_klBall (μ : ℝ) {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (ε : ℝ) :
    basPE gaussPrecisionKernel (normalGammaMeasure μ κ ((κ + 1) / 2) β) ε =
      klBall (gaussianReal μ (β / ((κ + 1) / 2)).toNNReal)
        (ε - gaussUnknownVarGap ((κ + 1) / 2) κ) :=
  basPE_normalGamma_gen_eq_klBall μ hκ (by positivity) hβ ε

/-- **Exact $\mathrm{BAS}_{\mathrm{PE}}$ strong-duality risk reformulation for the Normal-Gamma
model**. -/
theorem basPERisk_normalGamma_eq_sInf_klDualObj {X : Type*} (μ : ℝ) {κ β ε : ℝ}
    (hκ : 0 < κ) (hβ : 0 < β) (hε : gaussUnknownVarGap ((κ + 1) / 2) κ ≤ ε)
    {f : X → ℝ → ℝ} (x : X)
    (hmgf : HasFiniteMGF (gaussianReal μ (β / ((κ + 1) / 2)).toNNReal) f)
    (hL : ∀ Q ∈ basPE gaussPrecisionKernel (normalGammaMeasure μ κ ((κ + 1) / 2) β) ε,
      Integrable (f x) Q) :
    basPERisk gaussPrecisionKernel (normalGammaMeasure μ κ ((κ + 1) / 2) β) ε (f x) =
      sInf (klDualObj (gaussianReal μ (β / ((κ + 1) / 2)).toNNReal)
        (ε - gaussUnknownVarGap ((κ + 1) / 2) κ) (f x) ''
        klDualDomain (gaussianReal μ (β / ((κ + 1) / 2)).toNNReal) (f x)) := by
  rw [basPERisk_def, basPE_normalGamma_eq_klBall μ hκ hβ ε]
  rw [basPE_normalGamma_eq_klBall μ hκ hβ ε] at hL; rw [hasFiniteMGF_def] at hmgf
  exact worstCaseRisk_klBall_eq_sInf_klDualObj (sub_nonneg.mpr hε) hL (hmgf x)

/-- **Unconditional $\mathrm{BAS}_{\mathrm{PE}}$ strong duality for lower-bounded losses in the
Normal-Gamma model**. -/
theorem basPERisk_normalGamma_eq_sInf_klDualObj_of_ae_le {X : Type*} (μ : ℝ) {κ β ε : ℝ}
    (hκ : 0 < κ) (hβ : 0 < β) (hε : gaussUnknownVarGap ((κ + 1) / 2) κ ≤ ε)
    {f : X → ℝ → ℝ} (x : X)
    (hc : ∃ c : ℝ, ∀ᵐ ξ ∂(gaussianReal μ (β / ((κ + 1) / 2)).toNNReal), c ≤ f x ξ)
    (hmgf : HasFiniteMGF (gaussianReal μ (β / ((κ + 1) / 2)).toNNReal) f) :
    basPERisk gaussPrecisionKernel (normalGammaMeasure μ κ ((κ + 1) / 2) β) ε (f x) =
      sInf (klDualObj (gaussianReal μ (β / ((κ + 1) / 2)).toNNReal)
        (ε - gaussUnknownVarGap ((κ + 1) / 2) κ) (f x) ''
        klDualDomain (gaussianReal μ (β / ((κ + 1) / 2)).toNNReal) (f x)) := by
  rw [basPERisk_def, basPE_normalGamma_eq_klBall μ hκ hβ ε]; rw [hasFiniteMGF_def] at hmgf
  exact worstCaseRisk_klBall_eq_sInf_klDualObj_of_ae_le (sub_nonneg.mpr hε) hc (hmgf x)

/-- **General Normal-Gamma well-specified optimal tolerance `epsStarPE`**. -/
theorem epsStarPE_normalGamma_gen_eq (μ_star μ : ℝ) {v_star : ℝ≥0} (hv_star : v_star ≠ 0)
    {κ α β : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hβ : 0 < β) :
    epsStarPE gaussPrecisionKernel (normalGammaMeasure μ κ α β) (gaussianReal μ_star v_star) =
      2⁻¹ * (Real.log ((v_star : ℝ)⁻¹ * β) +
        ((v_star : ℝ) + (μ_star - μ) ^ 2) / (β / α) - 1 +
        κ⁻¹ - Real.digamma α) :=
  (normalGamma_basPE_and_epsStarPE_aux μ hκ hα hβ).2 μ_star hv_star

/-- **Canonical Normal-Gamma well-specified optimal tolerance `epsStarPE`** at
$\alpha = (\kappa + 1)/2$. -/
theorem epsStarPE_normalGamma_eq (μ_star μ : ℝ) {v_star : ℝ≥0} (hv_star : v_star ≠ 0)
    {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) :
    epsStarPE gaussPrecisionKernel (normalGammaMeasure μ κ ((κ + 1) / 2) β)
        (gaussianReal μ_star v_star) =
      2⁻¹ * (Real.log ((v_star : ℝ)⁻¹ * β) +
        ((v_star : ℝ) + (μ_star - μ) ^ 2) / (β / ((κ + 1) / 2)) - 1 +
        κ⁻¹ - Real.digamma ((κ + 1) / 2)) :=
  epsStarPE_normalGamma_gen_eq μ_star μ hv_star hκ (by positivity) hβ

/-- **Concrete continuous Normal-Gamma $\mathrm{BAS}_{\mathrm{PE}}$ non-vacuity and strong-duality
witness**: for $\mu = 0$, $\kappa = 1$, $\alpha = (\kappa + 1)/2 = 1$, $\beta = 1$, radius
$\epsilon = 2^{-1} + G(1, 1)$ (`gaussUnknownVarGap 1 1`), and linear loss $L(\xi) = 3\xi$:
1. the excess log-partition gap $G = \mathrm{gaussUnknownVarGap}\,1\,1$ is strictly positive;
2. the ambiguity set $\mathcal{A}_\epsilon(\mathrm{NG}(0, 1, 1, 1))$ equals
   $\mathcal{B}_{1/2}(\mathcal{N}(0, 1))$, contains two distinct Gaussian measures
   $\mathcal{N}(0, 1) \ne \mathcal{N}(1, 1)$, and satisfies
   $\mathcal{A}_\epsilon(\mathrm{NG}(0, 1, 1, 1)) \subseteq \mathcal{B}_\epsilon(\mathbb{P}_n)$;
3. the well-specified optimal tolerance at $\mathcal{N}(1, 1)$ equals $\epsilon$;
4. `basPERisk`, the KL dual infimum over `klDualDomain`, `klDualObj` at $\gamma^\star = 3$, and the
   expectation under `worstCaseTilted (gaussianReal 0 1) L 3 = gaussianReal 1 1` all equal $3$. -/
theorem normalGamma_basPE_nonvacuity_witness :
    let P := gaussPrecisionKernel
    let ρ := normalGammaMeasure 0 1 ((1 + 1) / 2) 1
    let G := gaussUnknownVarGap ((1 + 1) / 2) 1
    let ε := 2⁻¹ + G
    let L : ℝ → ℝ := fun ξ ↦ ξ * 3
    0 < G ∧
    gaussianReal 0 1 ∈ basPE P ρ ε ∧
    gaussianReal 1 1 ∈ basPE P ρ ε ∧
    gaussianReal 0 1 ≠ gaussianReal 1 1 ∧
    basPE P ρ ε ⊆ basPP P ρ ε ∧
    epsStarPE P ρ (gaussianReal 1 1) = ε ∧
    worstCaseTilted (gaussianReal 0 1) L 3 = gaussianReal 1 1 ∧
    basPERisk P ρ ε L = 3 ∧
    sInf (klDualObj (gaussianReal 0 1) (ε - G) L '' klDualDomain (gaussianReal 0 1) L) = 3 ∧
    klDualObj (gaussianReal 0 1) (ε - G) L 3 = 3 ∧
    ∫ ξ, L ξ ∂(worstCaseTilted (gaussianReal 0 1) L 3) = 3 := by
  intro P ρ G ε L
  have : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_normalGammaMeasure 0 1 (by positivity) one_pos
  have hG_pos : 0 < G := gaussUnknownVarGap_pos (by positivity) one_pos
  have hvar : (1 / ((1 + 1 : ℝ) / 2)).toNNReal = 1 := by norm_num
  have hbas : basPE P ρ ε = klBall (gaussianReal 0 1) (2⁻¹) := by
    simpa [P, ρ, G, ε, hvar] using basPE_normalGamma_eq_klBall 0 one_pos one_pos ε
  have hmem0 : gaussianReal 0 1 ∈ basPE P ρ ε := by
    rw [hbas]; exact self_mem_klBall _ (by norm_num)
  have hkl10 : (klDiv (gaussianReal 1 1) (gaussianReal 0 1)).toReal = 2⁻¹ := by
    rw [toReal_klDiv_gaussianReal_same_var 1 0 one_ne_zero]; norm_num
  have hmem1 : gaussianReal 1 1 ∈ basPE P ρ ε := by
    rw [hbas, mem_klBall_iff]
    exact ⟨inferInstance, klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero, by rw [hkl10]⟩
  have hne : gaussianReal 0 1 ≠ gaussianReal 1 1 := fun h ↦ by
    have := gaussianReal_ext_iff.mp h; norm_num at this
  have heps_star : epsStarPE P ρ (gaussianReal 1 1) = ε := by
    have htol := gaussUnknownVar_tolerance_eq (μ_star := 1) (μ := 0) (v_star := 1) (v_hat := 1)
      one_ne_zero one_ne_zero (κ := 1) (α := (1 + 1) / 2) (β := 1) (by positivity) one_pos
      (by norm_num)
    rw [epsStarPE_normalGamma_eq 1 0 one_ne_zero one_pos one_pos, ← htol, hkl10]
  have htilt : worstCaseTilted (gaussianReal 0 1) L 3 = gaussianReal 1 1 := by
    have hexp_rew : (fun ξ : ℝ ↦ Real.exp (L ξ / 3)) = fun ξ ↦ Real.exp ((1 : ℝ) * ξ) :=
      funext fun ξ ↦ by simp [L]
    have hint_exp : ∫ ξ, Real.exp (L ξ / 3) ∂(gaussianReal 0 1) = Real.exp (2⁻¹) := by
      rw [hexp_rew]
      change mgf (fun ξ : ℝ ↦ ξ) (gaussianReal 0 1) 1 = Real.exp (2⁻¹)
      rw [mgf_fun_id_gaussianReal]; norm_num
    rw [worstCaseTilted_def, Measure.tilted, hint_exp, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      gaussianReal_of_var_ne_zero 1 one_ne_zero,
      ← withDensity_mul₀ (measurable_gaussianPDF 0 1).aemeasurable (by fun_prop)]
    refine withDensity_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [Pi.mul_apply, gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 ξ)]
    congr 1
    rw [gaussianPDFReal_def, gaussianPDFReal_def, show L ξ / 3 = ξ by simp [L]]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [← Real.exp_sub, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hrisk : basPERisk P ρ ε L = 3 := by
    rw [basPERisk_def, hbas, worstCaseRisk_klBall_gaussianReal_linear 0 3 1 (by norm_num)]
    rw [show (2 : ℝ) * 2⁻¹ = 1 by norm_num, Real.sqrt_one, NNReal.coe_one, one_mul, one_mul,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hdual_inf :
      sInf (klDualObj (gaussianReal 0 1) (ε - G) L '' klDualDomain (gaussianReal 0 1) L) = 3 := by
    have hmgf : HasFiniteMGF (gaussianReal 0 (1 / ((1 + 1 : ℝ) / 2)).toNNReal)
        (fun _ : Unit ↦ L) := by
      rw [hvar, hasFiniteMGF_def]; intro _
      refine ⟨1, zero_lt_one, ?_⟩
      simpa [L, mul_comm] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 3
    have hL_int : ∀ Q ∈ basPE P ρ ε, Integrable L Q := fun Q hQ ↦ by
      rw [hbas, mem_klBall_iff] at hQ
      have : IsProbabilityMeasure Q := hQ.1
      exact integrable_of_klDiv_ne_top_of_integrable_exp_pos_neg hQ.2.1 zero_lt_one
        (by simpa [L, mul_comm] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 3)
        (by simpa [L, mul_comm, neg_mul] using
          integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-3))
    have hG_le : G ≤ ε := le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    have heq := basPERisk_normalGamma_eq_sInf_klDualObj (X := Unit) (f := fun _ : Unit ↦ L)
      0 one_pos one_pos hG_le () hmgf hL_int
    have hrisk1 : basPERisk gaussPrecisionKernel (normalGammaMeasure 0 1 1 1) ε L = 3 := by
      simpa [P, ρ, show (1 + 1 : ℝ) / 2 = 1 by norm_num] using hrisk
    simpa [G, hvar, hrisk1] using heq.symm
  have hdual3 : klDualObj (gaussianReal 0 1) (ε - G) L 3 = 3 := by
    have hεG : ε - G = 2⁻¹ := by dsimp [ε]; ring
    rw [hεG, klDualObj_gaussianReal_linear_eq 0 3 1 (2⁻¹) (by norm_num),
      gaussianLinearDualObj_apply]
    norm_num
  have hint_tilt : ∫ ξ, L ξ ∂(worstCaseTilted (gaussianReal 0 1) L 3) = 3 := by
    rw [htilt]
    change ∫ ξ, ξ * 3 ∂(gaussianReal 1 1) = 3
    rw [integral_mul_const, integral_id_gaussianReal]
    norm_num
  exact ⟨hG_pos, hmem0, hmem1, hne, basPE_subset_basPP P ρ ε, heps_star, htilt, hrisk,
    hdual_inf, hdual3, hint_tilt⟩

end Papers.arxiv_2411_16829
