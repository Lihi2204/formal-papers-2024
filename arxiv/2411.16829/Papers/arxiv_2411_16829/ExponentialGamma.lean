module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charita Dellaporta, Patrick O'Hara,
   Theodoros Damoulas, "Decision Making under the Exponential Family: Distributionally Robust
   Optimisation with Bayesian Ambiguity Sets", arXiv:2411.16829 (v1),
   https://arxiv.org/abs/2411.16829. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2411_16829.ExponentialFamily
public import Papers.arxiv_2411_16829.GammaDigamma
public import Papers.arxiv_2411_16829.KLDuality
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Probability.Kernel.Composition.MapComap
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Exponential Likelihood with Conjugate Gamma Prior and Posterior

This module formalizes Appendix A.2 (Corollary A.3) of `arXiv:2411.16829v1` under standard Lean
axioms, covering the natural exponential-family parameterization of `expMeasure`, conjugate Gamma
normalizer derivatives, excess log-partition gap, KL divergence between exponential laws,
tolerance-sign counterexample, exact KL-ball reduction `basPE_expGamma_eq_klBall`, strong-duality
risk reformulations, Lomax (Pareto Type II) posterior predictive distribution, and a continuous
Exponential-Gamma $\mathrm{BAS}_{\mathrm{PE}}$ non-vacuity witness
(`expGamma_basPE_nonvacuity_witness`).

## Main declarations

- `Papers.arxiv_2411_16829.expLogPartition`, `Papers.arxiv_2411_16829.expGammaNegLogZ`,
  `Papers.arxiv_2411_16829.expGammaExpectedEta`, `Papers.arxiv_2411_16829.expGammaGap`.
- `Papers.arxiv_2411_16829.hasDerivAt_expGammaNegLogZ_tau`,
  `Papers.arxiv_2411_16829.hasDerivAt_expGammaNegLogZ_nu`,
  `Papers.arxiv_2411_16829.expGamma_gap_eq`, `Papers.arxiv_2411_16829.toReal_klDiv_expMeasure`,
  `Papers.arxiv_2411_16829.expGamma_tolerance_eq`,
  `Papers.arxiv_2411_16829.exp_tolerance_display_sign_counterexample`.
- `Papers.arxiv_2411_16829.expMeasure_eq_expFamilyMeasure`,
  `Papers.arxiv_2411_16829.conjugateNormalizer_expGamma`,
  `Papers.arxiv_2411_16829.expLikelihoodKernel`,
  `Papers.arxiv_2411_16829.basPE_expGamma_eq_klBall`,
  `Papers.arxiv_2411_16829.basPERisk_expGamma_eq_sInf_klDualObj`,
  `Papers.arxiv_2411_16829.basPERisk_expGamma_eq_sInf_klDualObj_of_ae_le`,
  `Papers.arxiv_2411_16829.epsStarPE_expGamma_eq`.
- `Papers.arxiv_2411_16829.lomaxPDFReal`,
  `Papers.arxiv_2411_16829.integral_gammaMeasure_exponentialPDFReal_eq_lomax`,
  `Papers.arxiv_2411_16829.integral_gammaPDFReal_mul_exponentialPDFReal_eq_lomax`,
  `Papers.arxiv_2411_16829.posteriorPredictive_expGamma_eq_lomax`,
  `Papers.arxiv_2411_16829.expGamma_basPE_nonvacuity_witness`.

## Source correspondence

- Appendix A.2, Corollary A.3 (`\label{cor:exp}`, `dro_bas.tex` lines 1097–1191).

## Formalization Notes

1. **Appendix A.2, unnumbered tolerance display (`dro_bas.tex` lines 1180–1181)**: Corollary A.3
   (`line 1117`) and its proof (`line 1165`) derive $G(\tau, \nu) = \ln \alpha - \psi(\alpha) \ge
   0$, whereas the subsequent tolerance display (`lines 1180–1181`) prints $+\psi(\alpha) - \ln
   \alpha$ in place of $+\ln \alpha - \psi(\alpha)$. Both the repaired tolerance formula
   (`expGamma_tolerance_eq`, `epsStarPE_expGamma_eq`) and a counterexample at $\theta^\star = 2$,
   $\alpha = 2 > 1$, $\beta = 1$ (`exp_tolerance_display_sign_counterexample`) are proved under
   standard Lean axioms.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_16829

/-- Log-partition function $A(\eta) = -\ln(-\eta)$ of the Exponential exponential family. -/
noncomputable def expLogPartition (η : ℝ) : ℝ := -Real.log (-η)
theorem expLogPartition_def (η : ℝ) : expLogPartition η = -Real.log (-η) := by rfl
@[simp, grind =] theorem expLogPartition_apply (η : ℝ) :
    expLogPartition η = -Real.log (-η) := by rfl

/-- Negative log-normalizer $-\ln Z(\tau, \nu) = (\nu + 1)\ln \tau - \ln \Gamma(\nu + 1)$ of the
Gamma conjugate distribution in canonical parameters $\tau = \beta$ and $\nu = \alpha - 1$. -/
noncomputable def expGammaNegLogZ (τ ν : ℝ) : ℝ :=
  (ν + 1) * Real.log τ - Real.log (Real.Gamma (ν + 1))
theorem expGammaNegLogZ_def (τ ν : ℝ) :
    expGammaNegLogZ τ ν = (ν + 1) * Real.log τ - Real.log (Real.Gamma (ν + 1)) := by rfl
@[simp, grind =] theorem expGammaNegLogZ_apply (τ ν : ℝ) :
    expGammaNegLogZ τ ν = (ν + 1) * Real.log τ - Real.log (Real.Gamma (ν + 1)) := by rfl

/-- Posterior expected natural parameter $\hat{\eta}(\alpha, \beta) = -\alpha / \beta$ for the
Exponential-Gamma model. -/
noncomputable def expGammaExpectedEta (α β : ℝ) : ℝ := -(α / β)
theorem expGammaExpectedEta_def (α β : ℝ) : expGammaExpectedEta α β = -(α / β) := by rfl
@[simp, grind =] theorem expGammaExpectedEta_apply (α β : ℝ) :
    expGammaExpectedEta α β = -(α / β) := by rfl

/-- Excess log-partition gap $G(\tau, \nu) = \ln \alpha - \psi(\alpha)$ for the Exponential-Gamma
model. -/
noncomputable def expGammaGap (α : ℝ) : ℝ := Real.log α - Real.digamma α
theorem expGammaGap_def (α : ℝ) : expGammaGap α = Real.log α - Real.digamma α := by rfl
@[simp, grind =] theorem expGammaGap_apply (α : ℝ) :
    expGammaGap α = Real.log α - Real.digamma α := by rfl

/-- Nonnegativity of `expGammaGap α` for $\alpha > 0$. -/
theorem expGammaGap_nonneg {α : ℝ} (hα : 0 < α) : 0 ≤ expGammaGap α :=
  sub_digamma_nonneg_of_pos hα

/-- Partial derivative of $-\ln Z(\tau, \nu)$ with respect to $\tau = \beta > 0$ at
$\nu = \alpha - 1$. -/
theorem hasDerivAt_expGammaNegLogZ_tau {α β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun τ ↦ expGammaNegLogZ τ (α - 1)) (-expGammaExpectedEta α β) β := by
  have hlog := (Real.hasDerivAt_log hβ.ne').const_mul (α - 1 + 1)
  refine (hlog.sub_const (Real.log (Real.Gamma (α - 1 + 1)))).congr_deriv ?_
  rw [expGammaExpectedEta_def]; ring

/-- Partial derivative of $-\ln Z(\tau, \nu)$ with respect to $\nu$ at $\tau = \beta$ and
$\nu = \alpha - 1$ ($\alpha > 0$). -/
theorem hasDerivAt_expGammaNegLogZ_nu {α β : ℝ} (hα : 0 < α) :
    HasDerivAt (fun ν ↦ expGammaNegLogZ β ν) (Real.log β - Real.digamma α) (α - 1) := by
  have hshift : HasDerivAt (fun ν : ℝ ↦ ν + 1) 1 (α - 1) := (hasDerivAt_id' (α - 1)).add_const 1
  have hα_eq : α - 1 + 1 = α := by ring
  have h2 := (hasDerivAt_log_gamma_of_pos (hα_eq.symm ▸ hα)).comp (α - 1) hshift
  refine ((hshift.mul_const (Real.log β)).sub h2).congr_deriv (by rw [hα_eq]; ring)

/-- Evaluation $A(\hat{\eta}) = -\ln(\alpha / \beta)$ at $\hat{\eta} = -\alpha / \beta$. -/
theorem expLogPartition_expectedEta (α β : ℝ) :
    expLogPartition (expGammaExpectedEta α β) = -Real.log (α / β) := by
  rw [expLogPartition_def, expGammaExpectedEta_def, neg_neg]

/-- **Exponential-Gamma excess log-partition gap identity**: for $\alpha > 0$ and $\beta > 0$,
$\frac{\partial}{\partial \nu}(-\ln Z(\tau, \nu)) - A(\hat{\eta}) = \ln \alpha - \psi(\alpha)$. -/
theorem expGamma_gap_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (Real.log β - Real.digamma α) -
      expLogPartition (expGammaExpectedEta α β) = expGammaGap α := by
  rw [expLogPartition_expectedEta, expGammaGap_def, Real.log_div hα.ne' hβ.ne']; ring

private lemma expMeasure_eq_withDensity_expMeasure {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    expMeasure r₁ = (expMeasure r₂).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (Real.log (r₁ / r₂) - (r₁ - r₂) * x))) := by
  have hmeas : Measurable (exponentialPDF r₂) := measurable_gammaPDF 1 r₂
  rw [expMeasure_eq_withDensity r₁, expMeasure_eq_withDensity r₂,
    ← withDensity_mul volume hmeas (by fun_prop)]
  congr 1; ext x; simp only [Pi.mul_apply, exponentialPDF_eq]
  split_ifs with hx
  · rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (div_pos hr₁ hr₂)]
    have hexp : Real.exp (-(r₂ * x)) * Real.exp (-((r₁ - r₂) * x)) = Real.exp (-(r₁ * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    exact (calc r₂ * Real.exp (-(r₂ * x)) * (r₁ / r₂ * Real.exp (-((r₁ - r₂) * x)))
        = (r₂ * (r₁ / r₂)) * (Real.exp (-(r₂ * x)) * Real.exp (-((r₁ - r₂) * x))) := by ring
      _ = r₁ * Real.exp (-(r₁ * x)) := by rw [hexp, mul_div_cancel₀ _ hr₂.ne']).symm
  · simp

private lemma expMeasure_absolutelyContinuous_expMeasure {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    expMeasure r₁ ≪ expMeasure r₂ := by
  rw [expMeasure_eq_withDensity_expMeasure hr₁ hr₂]; exact withDensity_absolutelyContinuous _ _

/-- Almost-everywhere log-likelihood ratio formula between `expMeasure r₁` and `expMeasure r₂`. -/
theorem llr_expMeasure_ae {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    llr (expMeasure r₁) (expMeasure r₂) =ᵐ[expMeasure r₁]
      fun x ↦ Real.log (r₁ / r₂) - (r₁ - r₂) * x := by
  have hac := expMeasure_absolutelyContinuous_expMeasure hr₁ hr₂
  have : SigmaFinite (expMeasure r₂) := by rw [expMeasure]; infer_instance
  have hllr₂ : llr (expMeasure r₁) (expMeasure r₂) =ᵐ[expMeasure r₂]
      fun x ↦ Real.log (r₁ / r₂) - (r₁ - r₂) * x := by
    conv_lhs => rw [expMeasure_eq_withDensity_expMeasure hr₁ hr₂]
    exact TauCeti.llr_withDensity_exp (by fun_prop)
  exact hac.ae_le hllr₂

/-- Closed-form real Kullback–Leibler divergence between positive-rate exponential measures. -/
theorem toReal_klDiv_expMeasure {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (klDiv (expMeasure r₁) (expMeasure r₂)).toReal = Real.log r₁ - Real.log r₂ + r₂ / r₁ - 1 := by
  have : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  have : IsProbabilityMeasure (expMeasure r₂) := isProbabilityMeasure_expMeasure hr₂
  have hac := expMeasure_absolutelyContinuous_expMeasure hr₁ hr₂
  have hint_id : Integrable (fun x : ℝ ↦ x) (expMeasure r₁) := by
    simpa using integrable_pow_expMeasure hr₁ 1
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    integral_congr_ae (llr_expMeasure_ae hr₁ hr₂),
    integral_sub (integrable_const _) (hint_id.const_mul (r₁ - r₂)),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_id_expMeasure hr₁, Real.log_div hr₁.ne' hr₂.ne']
  field_simp [hr₁.ne']; ring

/-- **Well-specified tolerance identity for the Exponential-Gamma model**. -/
theorem expGamma_tolerance_eq {θ_star α β : ℝ} (hθ : 0 < θ_star) (hα : 0 < α) (hβ : 0 < β) :
    (klDiv (expMeasure θ_star) (expMeasure (α / β))).toReal + expGammaGap α =
      Real.log θ_star - Real.log (α / β) + α / (β * θ_star) - 1 +
        Real.log α - Real.digamma α := by
  rw [toReal_klDiv_expMeasure hθ (div_pos hα hβ), expGammaGap_def, div_div]; ring

/-- **Sign-reversal counterexample for the Exponential-Gamma tolerance expression**: at
$\theta^\star = 2$, $\alpha = 2 > 1$, and $\beta = 1 > 0$ ($\theta^\star = \alpha / \beta$), the
true tolerance is strictly positive whereas replacing $+\ln \alpha - \psi(\alpha)$ by
$+\psi(\alpha) - \ln \alpha$ yields a strictly negative value. -/
theorem exp_tolerance_display_sign_counterexample :
    ∃ (θ_star α β : ℝ), 0 < θ_star ∧ 1 < α ∧ 0 < β ∧ θ_star = α / β ∧
      0 < (klDiv (expMeasure θ_star) (expMeasure (α / β))).toReal + expGammaGap α ∧
      Real.log θ_star - Real.log (α / β) + α / (β * θ_star) - 1 +
        Real.digamma α - Real.log α < 0 := by
  have hdig2 : Real.digamma 2 = 1 - Real.eulerMascheroniConstant := by
    have h1 := Real.digamma_apply_add_one (x := 1) (fun m ↦ by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.digamma_one, div_one] at h1; linarith
  have hdig2_lt : Real.digamma 2 < 1 / 2 := by linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hlog2_gt : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨2, 2, 1, by norm_num, by norm_num, one_pos, by norm_num, ?_, ?_⟩
  · rw [expGamma_tolerance_eq (by norm_num) (by norm_num) one_pos]; linarith
  · norm_num; linarith

private lemma expFamily_exp_integrable {η : ℝ} (hη : η ∈ Iio (0 : ℝ)) :
    Integrable (fun ξ : ℝ ↦ (1 : ℝ) * Real.exp ⟪η, id ξ⟫) (volume.restrict (Ioi (0 : ℝ))) := by
  refine IntegrableOn.congr_fun (integrableOn_rpow_mul_exp_neg_Ioi zero_lt_one (neg_pos.mpr hη))
    (fun ξ _ ↦ ?_) measurableSet_Ioi
  simp only [id, RCLike.inner_apply, conj_trivial, sub_self, Real.rpow_zero, one_mul]
  congr 1; ring

private lemma expFamily_exp_norm {η : ℝ} (hη : η ∈ Iio (0 : ℝ)) :
    ∫ ξ : ℝ, (1 : ℝ) * Real.exp ⟪η, id ξ⟫ ∂(volume.restrict (Ioi (0 : ℝ))) =
      Real.exp (expLogPartition η) := by
  have hpos : 0 < -η := neg_pos.mpr hη
  have hcongr : EqOn (fun ξ : ℝ ↦ (1 : ℝ) * Real.exp ⟪η, id ξ⟫)
      (fun ξ : ℝ ↦ ξ ^ ((1 : ℝ) - 1) * Real.exp (-((-η) * ξ))) (Ioi 0) := fun ξ _ ↦ by
    simp only [id, RCLike.inner_apply, conj_trivial, sub_self, Real.rpow_zero, one_mul]
    congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_gammaConj_normalizer zero_lt_one hpos, Real.Gamma_one, mul_one,
    Real.rpow_neg hpos.le, Real.rpow_one, expLogPartition_apply, Real.exp_neg, Real.exp_log hpos]

/-- **Natural exponential-family representation of `expMeasure`**: for $\lambda > 0$,
`expMeasure lam` coincides with `expFamilyMeasure` on $(0, \infty)$ at $\eta = -\lambda$. -/
theorem expMeasure_eq_expFamilyMeasure {lam : ℝ} (hlam : 0 < lam) :
    expMeasure lam =
      expFamilyMeasure (volume.restrict (Ioi (0 : ℝ))) (fun _ ↦ 1) id expLogPartition (-lam) := by
  rw [expMeasure_eq_withDensity_restrict_Ioi lam, expFamilyMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  rw [exponentialPDF_of_nonneg (mem_Ioi.mp hξ).le]; congr 1
  simp only [expFamilyPDFReal_apply, expLogPartition_apply, id, RCLike.inner_apply, conj_trivial,
    neg_neg, one_mul, sub_neg_eq_add, Real.exp_add, Real.exp_log hlam]; ring_nf

/-- **Conjugate normalizer identity for the Exponential-Gamma family**: for $\alpha > 0$ and
$\beta > 0$, `conjugateNormalizer` over $(-\infty, 0)$ equals
$\exp(-\mathrm{expGammaNegLogZ}\,\beta\,(\alpha - 1))$. -/
theorem conjugateNormalizer_expGamma {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    conjugateNormalizer (volume.restrict (Iio (0 : ℝ))) expLogPartition β (α - 1) =
      Real.exp (-expGammaNegLogZ β (α - 1)) := by
  rw [conjugateNormalizer_def]
  let f : ℝ → ℝ := fun η ↦ Real.exp (⟪β, η⟫ - (α - 1) * expLogPartition η)
  have hflip : ∫ η in Iio (0 : ℝ), f η = ∫ lam in Ioi (0 : ℝ), f (-lam) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_neg_eq_self,
      ← integral_indicator measurableSet_Ioi]; congr 1; ext lam
    by_cases h : 0 < lam
    · rw [Set.indicator_of_mem (mem_Iio.mpr (neg_lt_zero.mpr h)),
        Set.indicator_of_mem (mem_Ioi.mpr h)]
    · rw [Set.indicator_of_notMem (fun h' ↦ h (neg_lt_zero.mp (mem_Iio.mp h'))),
        Set.indicator_of_notMem (fun h' ↦ h (mem_Ioi.mp h'))]
  have hcongr : EqOn (fun lam : ℝ ↦ f (-lam))
      (fun lam : ℝ ↦ lam ^ (α - 1) * Real.exp (-(β * lam))) (Ioi 0) := fun lam hlam ↦ by
    simp only [f, expLogPartition_apply, RCLike.inner_apply, conj_trivial, neg_neg]
    rw [show -lam * β - (α - 1) * -Real.log lam = Real.log lam * (α - 1) + -(β * lam) by ring,
      Real.exp_add, ← Real.rpow_def_of_pos (mem_Ioi.mp hlam)]
  rw [hflip, setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_gammaConj_normalizer hα hβ, expGammaNegLogZ_apply, show α - 1 + 1 = α by ring,
    neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (Real.Gamma_pos_of_pos hα), mul_comm,
    show -(α * Real.log β) = Real.log β * (-α) by ring, ← Real.rpow_def_of_pos hβ]

/-- Markov likelihood kernel on $\mathbb{R}$ mapping $\lambda > 0$ to `expMeasure lam` via
`expFamilyKernel` (clamped to rate $1$ for $\lambda \le 0$). -/
noncomputable def expLikelihoodKernel : Kernel ℝ ℝ :=
  Kernel.comap (expFamilyKernel (volume.restrict (Ioi (0 : ℝ))) (fun _ ↦ 1) id expLogPartition)
    (fun lam ↦ if 0 < lam then -lam else -1)
    (Measurable.ite measurableSet_Ioi measurable_neg measurable_const)
theorem expLikelihoodKernel_def :
    expLikelihoodKernel =
      Kernel.comap (expFamilyKernel (volume.restrict (Ioi 0)) (fun _ ↦ 1) id expLogPartition)
        (fun lam ↦ if 0 < lam then -lam else -1)
        (Measurable.ite measurableSet_Ioi measurable_neg measurable_const) := by rfl

/-- Pointwise evaluation of `expLikelihoodKernel` at any real parameter. -/
theorem expLikelihoodKernel_apply (lam : ℝ) :
    expLikelihoodKernel lam = expMeasure (if 0 < lam then lam else 1) := by
  have hmeas_pdf : Measurable (Function.uncurry fun η ξ : ℝ ↦
      ENNReal.ofReal (expFamilyPDFReal (fun _ ↦ 1) id expLogPartition η ξ)) :=
    measurable_uncurry_ofReal_expFamilyPDFReal measurable_const measurable_id
      (by unfold expLogPartition; fun_prop)
  rw [expLikelihoodKernel_def, Kernel.comap_apply, expFamilyKernel_apply _ hmeas_pdf]
  split_ifs with hlam
  · exact (expMeasure_eq_expFamilyMeasure hlam).symm
  · exact (expMeasure_eq_expFamilyMeasure one_pos).symm

@[simp, grind =] theorem expLikelihoodKernel_of_pos {lam : ℝ} (hlam : 0 < lam) :
    expLikelihoodKernel lam = expMeasure lam := by
  rw [expLikelihoodKernel_apply, ite_eq_left hlam]

instance isMarkovKernel_expLikelihoodKernel : IsMarkovKernel expLikelihoodKernel :=
  ⟨fun lam ↦ by
    rw [expLikelihoodKernel_apply]
    exact isProbabilityMeasure_expMeasure (by split_ifs <;> linarith)⟩

/-- Expected natural parameter of $\lambda \mapsto -\lambda$ under `gammaMeasure α β`. -/
theorem expectedNatParamMap_expGamma {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    expectedNatParamMap (gammaMeasure α β) (fun lam ↦ -lam) = expGammaExpectedEta α β := by
  rw [expectedNatParamMap_def, integral_neg, integral_id_gammaMeasure hα hβ,
    expGammaExpectedEta_def]

private lemma integrable_expLogPartition_neg_gammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun lam ↦ expLogPartition (-lam)) (gammaMeasure α β) :=
  (integrable_log_gammaMeasure hα hβ).neg.congr <|
    (ae_pos_gammaMeasure α β).mono fun _ _ ↦ by simp [expLogPartition_apply]

/-- Posterior excess log-partition gap of $\lambda \mapsto -\lambda$ under `gammaMeasure α β`. -/
theorem expectedLogPartitionGapMap_expGamma {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    expectedLogPartitionGapMap (gammaMeasure α β) (fun lam ↦ -lam) expLogPartition =
      expGammaGap α := by
  have hcongr : (fun lam ↦ expLogPartition (-lam)) =ᵐ[gammaMeasure α β] fun lam ↦ -Real.log lam :=
    (ae_pos_gammaMeasure α β).mono fun _ _ ↦ by simp [expLogPartition_apply]
  rw [expectedLogPartitionGapMap_def, expectedNatParamMap_expGamma hα hβ,
    expLogPartition_expectedEta, integral_congr_ae hcongr, integral_neg,
    integral_log_gammaMeasure hα hβ, Real.log_div hα.ne' hβ.ne', expGammaGap_def]; ring

/-- Linear loss functions $f_x(\xi) = c(x)\,\xi$ satisfy `HasFiniteMGF` under `expMeasure r`
($r > 0$). -/
theorem hasFiniteMGF_linear_expMeasure {X : Type*} {r : ℝ} (hr : 0 < r) (c : X → ℝ) :
    HasFiniteMGF (expMeasure r) (fun x ξ ↦ c x * ξ) := by
  rw [expMeasure_eq_expFamilyMeasure hr]
  have h := hasFiniteMGF_inner_expFamilyMeasure (Ω := Iio (0 : ℝ)) (η₀ := -r) isOpen_Iio
    (neg_lt_zero.mpr hr) (ae_of_all _ fun _ ↦ zero_le_one)
    (fun _ hη ↦ expFamily_exp_integrable hη) (fun _ hη ↦ expFamily_exp_norm hη) c
  simpa [RCLike.inner_apply, mul_comm] using h

private lemma expGamma_basPE_and_epsStarPE_aux {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∀ ε : ℝ, basPE expLikelihoodKernel (gammaMeasure α β) ε =
      klBall (expMeasure (α / β)) (ε - expGammaGap α)) ∧
    (∀ {θ_star : ℝ}, 0 < θ_star →
      epsStarPE expLikelihoodKernel (gammaMeasure α β) (expMeasure θ_star) =
        Real.log θ_star - Real.log (α / β) + α / (β * θ_star) - 1 +
          Real.log α - Real.digamma α) := by
  have : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  have hP : ∀ᵐ lam ∂(gammaMeasure α β), expLikelihoodKernel lam =
      expFamilyMeasure (volume.restrict (Ioi (0 : ℝ))) (fun _ ↦ 1) id expLogPartition (-lam) :=
    (ae_pos_gammaMeasure α β).mono fun lam hlam ↦ by
      rw [expLikelihoodKernel_of_pos hlam, expMeasure_eq_expFamilyMeasure hlam]
  have hΩ_ae : ∀ᵐ lam ∂(gammaMeasure α β), -lam ∈ Iio (0 : ℝ) :=
    (ae_pos_gammaMeasure α β).mono fun _ hlam ↦ neg_lt_zero.mpr hlam
  have hlam_int : Integrable (fun lam : ℝ ↦ lam) (gammaMeasure α β) := by
    simpa using integrable_pow_gammaMeasure hα hβ 1
  have hη : Integrable (fun lam : ℝ ↦ -lam) (gammaMeasure α β) := hlam_int.neg
  have hηhat : expectedNatParamMap (gammaMeasure α β) (fun lam ↦ -lam) ∈ Iio (0 : ℝ) := by
    rw [expectedNatParamMap_expGamma hα hβ, expGammaExpectedEta_apply]
    exact neg_lt_zero.mpr (div_pos hα hβ)
  refine ⟨fun ε ↦ ?_, fun {θ_star} hθ ↦ ?_⟩
  · rw [basPE_eq_klBall_of_expFamily isOpen_Iio (ae_of_all _ fun _ ↦ zero_lt_one)
      (fun _ h ↦ expFamily_exp_integrable h) (fun _ h ↦ expFamily_exp_norm h) hP hΩ_ae hη
      (integrable_expLogPartition_neg_gammaMeasure hα hβ) hηhat ε,
      expectedNatParamMap_expGamma hα hβ, expGammaExpectedEta_apply,
      ← expMeasure_eq_expFamilyMeasure (div_pos hα hβ), expectedLogPartitionGapMap_expGamma hα hβ]
  · have heps := (epsStarPE_eq_of_expFamily isOpen_Iio (ae_of_all _ fun _ ↦ zero_lt_one)
      (fun _ h ↦ expFamily_exp_integrable h) (fun _ h ↦ expFamily_exp_norm h) hP hΩ_ae hη
      (integrable_expLogPartition_neg_gammaMeasure hα hβ) hηhat
      (show -θ_star ∈ Iio (0 : ℝ) from neg_lt_zero.mpr hθ)).2.1
    rw [expMeasure_eq_expFamilyMeasure hθ, heps, ← expMeasure_eq_expFamilyMeasure hθ,
      expectedNatParamMap_expGamma hα hβ, expGammaExpectedEta_apply,
      ← expMeasure_eq_expFamilyMeasure (div_pos hα hβ), expectedLogPartitionGapMap_expGamma hα hβ,
      expGamma_tolerance_eq hθ hα hβ]

/-- **Exact KL-ball reduction of $\mathrm{BAS}_{\mathrm{PE}}$ for the Exponential-Gamma model**:
$\mathcal{A}_\epsilon(\mathrm{Gamma}(\alpha, \beta)) =
\mathcal{B}_{\epsilon - (\ln \alpha - \psi(\alpha))}(\mathrm{Exp}(\alpha / \beta))$. -/
theorem basPE_expGamma_eq_klBall {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ε : ℝ) :
    basPE expLikelihoodKernel (gammaMeasure α β) ε =
      klBall (expMeasure (α / β)) (ε - expGammaGap α) :=
  (expGamma_basPE_and_epsStarPE_aux hα hβ).1 ε

/-- **Exact $\mathrm{BAS}_{\mathrm{PE}}$ strong-duality risk reformulation for the
Exponential-Gamma model**. -/
theorem basPERisk_expGamma_eq_sInf_klDualObj {X : Type*} {α β ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hε : expGammaGap α ≤ ε) {f : X → ℝ → ℝ} (x : X)
    (hmgf : HasFiniteMGF (expMeasure (α / β)) f)
    (hL : ∀ Q ∈ basPE expLikelihoodKernel (gammaMeasure α β) ε, Integrable (f x) Q) :
    basPERisk expLikelihoodKernel (gammaMeasure α β) ε (f x) =
      sInf (klDualObj (expMeasure (α / β)) (ε - expGammaGap α) (f x) ''
        klDualDomain (expMeasure (α / β)) (f x)) := by
  have := isProbabilityMeasure_expMeasure (div_pos hα hβ)
  rw [basPERisk_def, basPE_expGamma_eq_klBall hα hβ ε]
  rw [basPE_expGamma_eq_klBall hα hβ ε] at hL; rw [hasFiniteMGF_def] at hmgf
  exact worstCaseRisk_klBall_eq_sInf_klDualObj (sub_nonneg.mpr hε) hL (hmgf x)

/-- **Unconditional $\mathrm{BAS}_{\mathrm{PE}}$ strong duality for lower-bounded losses in the
Exponential-Gamma model**. -/
theorem basPERisk_expGamma_eq_sInf_klDualObj_of_ae_le {X : Type*} {α β ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hε : expGammaGap α ≤ ε) {f : X → ℝ → ℝ} (x : X)
    (hc : ∃ c : ℝ, ∀ᵐ ξ ∂(expMeasure (α / β)), c ≤ f x ξ)
    (hmgf : HasFiniteMGF (expMeasure (α / β)) f) :
    basPERisk expLikelihoodKernel (gammaMeasure α β) ε (f x) =
      sInf (klDualObj (expMeasure (α / β)) (ε - expGammaGap α) (f x) ''
        klDualDomain (expMeasure (α / β)) (f x)) := by
  have := isProbabilityMeasure_expMeasure (div_pos hα hβ)
  rw [basPERisk_def, basPE_expGamma_eq_klBall hα hβ ε]; rw [hasFiniteMGF_def] at hmgf
  exact worstCaseRisk_klBall_eq_sInf_klDualObj_of_ae_le (sub_nonneg.mpr hε) hc (hmgf x)

/-- **Well-specified optimal tolerance `epsStarPE` for the Exponential-Gamma model**. -/
theorem epsStarPE_expGamma_eq {θ_star α β : ℝ} (hθ : 0 < θ_star) (hα : 0 < α) (hβ : 0 < β) :
    epsStarPE expLikelihoodKernel (gammaMeasure α β) (expMeasure θ_star) =
      Real.log θ_star - Real.log (α / β) + α / (β * θ_star) - 1 +
        Real.log α - Real.digamma α :=
  (expGamma_basPE_and_epsStarPE_aux hα hβ).2 hθ

/-- **Lomax (Pareto Type II) posterior predictive density**
$p_n(\xi) = \frac{\alpha}{\beta}\bigl(1 + \frac{\xi}{\beta}\bigr)^{-(\alpha + 1)}$ on $[0,
\infty)$. -/
noncomputable def lomaxPDFReal (α β ξ : ℝ) : ℝ :=
  if 0 ≤ ξ then (α / β) * (1 + ξ / β) ^ (-(α + 1)) else 0
theorem lomaxPDFReal_def (α β ξ : ℝ) :
    lomaxPDFReal α β ξ = if 0 ≤ ξ then (α / β) * (1 + ξ / β) ^ (-(α + 1)) else 0 := by rfl
@[simp, grind =] theorem lomaxPDFReal_of_nonneg (α β : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    lomaxPDFReal α β ξ = (α / β) * (1 + ξ / β) ^ (-(α + 1)) := by
  rw [lomaxPDFReal_def, ite_eq_left hξ]
@[simp, grind =] theorem lomaxPDFReal_of_neg (α β : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    lomaxPDFReal α β ξ = 0 := by rw [lomaxPDFReal_def, ite_eq_right (not_le.mpr hξ)]

private lemma lomax_integrand_eq {α β ξ lam : ℝ} (hξ : 0 ≤ ξ) (hlam : 0 < lam) :
    (β ^ α / Real.Gamma α * lam ^ (α - 1) * Real.exp (-(β * lam))) * exponentialPDFReal lam ξ =
      (β ^ α / Real.Gamma α) * (lam ^ (α + 1 - 1) * Real.exp (-((β + ξ) * lam))) := by
  have hexp_pdf : exponentialPDFReal lam ξ = lam * Real.exp (-(lam * ξ)) := by
    rw [exponentialPDFReal, gammaPDFReal_of_nonneg hξ]; simp
  have hpow : lam ^ (α - 1) * lam = lam ^ (α + 1 - 1) := by
    nth_rw 2 [← Real.rpow_one lam]; rw [← Real.rpow_add hlam]; congr 1; ring
  have hexp : Real.exp (-(β * lam)) * Real.exp (-(lam * ξ)) = Real.exp (-((β + ξ) * lam)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_pdf]
  calc (β ^ α / Real.Gamma α * lam ^ (α - 1) * Real.exp (-(β * lam))) *
          (lam * Real.exp (-(lam * ξ)))
      = (β ^ α / Real.Gamma α) * ((lam ^ (α - 1) * lam) *
          (Real.exp (-(β * lam)) * Real.exp (-(lam * ξ)))) := by ring
    _ = (β ^ α / Real.Gamma α) *
          (lam ^ (α + 1 - 1) * Real.exp (-((β + ξ) * lam))) := by rw [hpow, hexp]

/-- **Exact Lomax posterior predictive marginalization** under `gammaMeasure α β`. -/
theorem integral_gammaMeasure_exponentialPDFReal_eq_lomax
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ξ : ℝ) :
    ∫ lam : ℝ, exponentialPDFReal lam ξ ∂gammaMeasure α β = lomaxPDFReal α β ξ := by
  by_cases hξ : 0 ≤ ξ
  · rw [integral_gammaMeasure_eq_integral_Ioi hα hβ, lomaxPDFReal_of_nonneg α β hξ]
    have hβξ : 0 < β + ξ := by linarith
    have hcongr : EqOn
        (fun lam : ℝ ↦ (β ^ α / Real.Gamma α * lam ^ (α - 1) * Real.exp (-(β * lam))) •
          exponentialPDFReal lam ξ)
        (fun lam : ℝ ↦ (β ^ α / Real.Gamma α) *
          (lam ^ (α + 1 - 1) * Real.exp (-((β + ξ) * lam)))) (Ioi 0) :=
      fun lam hlam ↦ by dsimp only; rw [smul_eq_mul, lomax_integrand_eq hξ (mem_Ioi.mp hlam)]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hβξ, Real.Gamma_add_one hα.ne',
      one_div, Real.inv_rpow hβξ.le]
    have hratio : (1 + ξ / β) ^ (-(α + 1)) = β ^ (α + 1) * ((β + ξ) ^ (α + 1))⁻¹ := by
      rw [show 1 + ξ / β = (β + ξ) / β by field_simp [hβ.ne'],
        Real.rpow_neg (by positivity), Real.div_rpow hβξ.le hβ.le, inv_div, div_eq_inv_mul,
        mul_comm]
    rw [hratio, Real.rpow_add hβ, Real.rpow_one]
    field_simp [(Real.Gamma_pos_of_pos hα).ne', hβ.ne']
  · rw [lomaxPDFReal_of_neg α β (not_le.mp hξ)]
    have hzero : (fun lam : ℝ ↦ exponentialPDFReal lam ξ) = fun _ ↦ 0 := by
      ext lam; rw [exponentialPDFReal, gammaPDFReal, ite_eq_right hξ]
    simp [hzero]

/-- Density-integral form of the Lomax posterior predictive marginalization over $\mathbb{R}$. -/
theorem integral_gammaPDFReal_mul_exponentialPDFReal_eq_lomax
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ξ : ℝ) :
    ∫ lam : ℝ, gammaPDFReal α β lam * exponentialPDFReal lam ξ = lomaxPDFReal α β ξ := by
  rw [← integral_gammaMeasure_exponentialPDFReal_eq_lomax hα hβ ξ, integral_gammaMeasure_eq hα hβ]
  rfl

/-- **Measure-level Lomax posterior predictive identity**: for $\alpha > 0$ and $\beta > 0$,
`posteriorPredictive expLikelihoodKernel (gammaMeasure α β)` has density `lomaxPDFReal α β`. -/
theorem posteriorPredictive_expGamma_eq_lomax {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    posteriorPredictive expLikelihoodKernel (gammaMeasure α β) =
      volume.withDensity (fun ξ ↦ ENNReal.ofReal (lomaxPDFReal α β ξ)) := by
  ext S hS
  rw [posteriorPredictive_def, Measure.bind_apply hS (Kernel.aemeasurable _),
    withDensity_apply _ hS]
  have hae : (fun lam ↦ expLikelihoodKernel lam S) =ᵐ[gammaMeasure α β]
      fun lam ↦ ∫⁻ ξ in S, exponentialPDF lam ξ :=
    (ae_pos_gammaMeasure α β).mono fun lam hlam ↦ by
      simp only [expLikelihoodKernel_of_pos hlam, expMeasure_eq_withDensity lam,
        withDensity_apply _ hS]
  have hmeas_uncurry : Measurable (fun p : ℝ × ℝ ↦ exponentialPDF p.1 p.2) := by
    have hpdf : (fun p : ℝ × ℝ ↦ exponentialPDF p.1 p.2) =
        fun p ↦ ENNReal.ofReal (if 0 ≤ p.2 then p.1 * Real.exp (-(p.1 * p.2)) else 0) := by
      ext ⟨lam, ξ⟩; exact exponentialPDF_eq lam ξ
    rw [hpdf]
    exact (Measurable.ite (measurableSet_le measurable_const measurable_snd)
      (measurable_fst.mul (measurable_fst.mul measurable_snd).neg.exp)
      measurable_const).ennreal_ofReal
  rw [lintegral_congr_ae hae, lintegral_lintegral_swap hmeas_uncurry.aemeasurable]
  refine setLIntegral_congr_fun hS fun ξ _ ↦ ?_
  rw [← integral_gammaMeasure_exponentialPDFReal_eq_lomax hα hβ ξ]
  by_cases hξ : 0 ≤ ξ
  · have hint : Integrable (fun lam ↦ exponentialPDFReal lam ξ) (gammaMeasure α β) := by
      rw [integrable_gammaMeasure_iff_integrableOn_Ioi hα hβ]
      refine IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_Ioi (a := α + 1) (by linarith)
        (by linarith : 0 < β + ξ)).const_mul (β ^ α / Real.Gamma α))
        (fun lam hlam ↦ ?_) measurableSet_Ioi
      rw [smul_eq_mul, (lomax_integrand_eq hξ (mem_Ioi.mp hlam)).symm]
    exact (ofReal_integral_eq_lintegral_ofReal hint
      ((ae_pos_gammaMeasure α β).mono fun _ hlam ↦ exponentialPDFReal_nonneg hlam ξ)).symm
  · have hzero : (fun lam : ℝ ↦ exponentialPDF lam ξ) = fun _ ↦ 0 := by
      ext lam; exact exponentialPDF_of_neg (not_le.mp hξ)
    have hzero' : (fun lam : ℝ ↦ exponentialPDFReal lam ξ) = fun _ ↦ 0 := by
      ext lam; rw [exponentialPDFReal, gammaPDFReal, ite_eq_right hξ]
    simp [hzero, hzero']

/-- **Concrete continuous Exponential-Gamma $\mathrm{BAS}_{\mathrm{PE}}$ non-vacuity and
strong-duality witness**: for $\alpha = 2$, $\beta = 1$, radius $\epsilon = (1 - \ln 2) + G(2)$
(`expGammaGap 2`), and linear loss $L(\xi) = \xi$:
1. the excess log-partition gap $G = \mathrm{expGammaGap}\,2$ is strictly positive;
2. the ambiguity set $\mathcal{A}_\epsilon(\mathrm{Gamma}(2, 1))$ equals
   $\mathcal{B}_{1 - \ln 2}(\mathrm{Exp}(2))$, contains two distinct exponential probability
   measures $\mathrm{Exp}(1) \ne \mathrm{Exp}(2)$, and is contained in
   $\mathcal{B}_\epsilon(\mathbb{P}_n)$;
3. the well-specified optimal tolerance at $\mathrm{Exp}(1)$ equals $\epsilon$;
4. `basPERisk`, the KL dual infimum over `klDualDomain`, `klDualObj` at $\gamma^\star = 1$, and
   the expectation under `worstCaseTilted (expMeasure 2) id 1 = expMeasure 1` all equal $1$. -/
theorem expGamma_basPE_nonvacuity_witness :
    let P := expLikelihoodKernel
    let ρ := gammaMeasure 2 1
    let G := expGammaGap 2
    let ε := (1 - Real.log 2) + G
    let L : ℝ → ℝ := id
    0 < G ∧
    expMeasure 2 ∈ basPE P ρ ε ∧
    expMeasure 1 ∈ basPE P ρ ε ∧
    expMeasure 1 ≠ expMeasure 2 ∧
    basPE P ρ ε ⊆ basPP P ρ ε ∧
    epsStarPE P ρ (expMeasure 1) = ε ∧
    worstCaseTilted (expMeasure 2) L 1 = expMeasure 1 ∧
    basPERisk P ρ ε L = 1 ∧
    sInf (klDualObj (expMeasure 2) (ε - G) L '' klDualDomain (expMeasure 2) L) = 1 ∧
    klDualObj (expMeasure 2) (ε - G) L 1 = 1 ∧
    ∫ ξ, L ξ ∂(worstCaseTilted (expMeasure 2) L 1) = 1 := by
  intro P ρ G ε L
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_gammaMeasure (by norm_num) one_pos
  have hdig2 : Real.digamma 2 = 1 - Real.eulerMascheroniConstant := by
    have h1 := Real.digamma_apply_add_one (x := 1) (fun m ↦ by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.digamma_one, div_one] at h1; linarith
  have hG_pos : 0 < G := by
    have hdig2_lt : Real.digamma 2 < 1 / 2 := by linarith [Real.one_half_lt_eulerMascheroniConstant]
    have hlog2_gt : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [show G = Real.log 2 - Real.digamma 2 from expGammaGap_apply 2]
    linarith
  have hr_pos : 0 < 1 - Real.log 2 := by linarith [Real.log_two_lt_d9]
  have hbas : basPE P ρ ε = klBall (expMeasure 2) (1 - Real.log 2) := by
    simpa [P, ρ, G, ε] using basPE_expGamma_eq_klBall (by norm_num : (0 : ℝ) < 2) one_pos ε
  have : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure (by norm_num)
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmem2 : expMeasure 2 ∈ basPE P ρ ε := by
    rw [hbas]; exact self_mem_klBall _ hr_pos.le
  have hkl12_ne : klDiv (expMeasure 1) (expMeasure 2) ≠ ∞ := by
    refine klDiv_ne_top (expMeasure_absolutelyContinuous_expMeasure one_pos (by norm_num)) ?_
    refine (integrable_congr (llr_expMeasure_ae one_pos (by norm_num))).mpr ?_
    have hp1 : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
      simpa using integrable_pow_expMeasure one_pos 1
    exact (integrable_const _).sub (hp1.const_mul _)
  have hkl12 : (klDiv (expMeasure 1) (expMeasure 2)).toReal = 1 - Real.log 2 := by
    rw [toReal_klDiv_expMeasure one_pos (by norm_num : (0 : ℝ) < 2), Real.log_one]; ring
  have hmem1 : expMeasure 1 ∈ basPE P ρ ε := by
    rw [hbas, mem_klBall_iff]
    exact ⟨inferInstance, hkl12_ne, by rw [hkl12]⟩
  have hne : expMeasure 1 ≠ expMeasure 2 := fun h ↦ by
    have hi : ∫ x, x ∂(expMeasure 1) = ∫ x, x ∂(expMeasure 2) := by rw [h]
    rw [integral_id_expMeasure one_pos, integral_id_expMeasure (by norm_num)] at hi
    norm_num at hi
  have heps_star : epsStarPE P ρ (expMeasure 1) = ε := by
    rw [epsStarPE_expGamma_eq one_pos (by norm_num) one_pos, Real.log_one]
    simp only [G, ε, expGammaGap_apply]; ring
  have hint_exp1 : Integrable (fun ξ : ℝ ↦ Real.exp (L ξ / 1)) (expMeasure 2) := by
    simpa [L, div_one, one_mul] using
      (integrable_exp_mul_expMeasure_iff (r := 2) (t := 1) (by norm_num)).mpr (by norm_num)
  have hint_val : ∫ ξ, Real.exp (L ξ / 1) ∂(expMeasure 2) = 2 := by
    have hmgf := mgf_id_expMeasure (r := 2) (t := 1) (by norm_num) (by norm_num)
    simpa [mgf, L, div_one, one_mul] using hmgf.trans (by norm_num)
  have htilt : worstCaseTilted (expMeasure 2) L 1 = expMeasure 1 := by
    have hmeas_e2 : Measurable (exponentialPDF 2) := measurable_gammaPDF 1 2
    have hmeas_til : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (L x / 1) / 2)) :=
      ((measurable_id.div_const 1).exp.div_const 2).ennreal_ofReal
    rw [worstCaseTilted_def, Measure.tilted, hint_val, expMeasure_eq_withDensity 2,
      expMeasure_eq_withDensity 1, ← withDensity_mul₀ hmeas_e2.aemeasurable hmeas_til.aemeasurable]
    refine withDensity_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [Pi.mul_apply, exponentialPDF_eq]
    by_cases hξ : 0 ≤ ξ
    · rw [ite_eq_left hξ, ite_eq_left hξ, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show L ξ / 1 = ξ by simp [L], one_mul]
      calc (2 : ℝ) * Real.exp (-(2 * ξ)) * (Real.exp ξ / 2)
          = Real.exp (-(2 * ξ)) * Real.exp ξ := by ring
        _ = Real.exp (-(1 * ξ)) := by rw [← Real.exp_add]; congr 1; ring
    · simp [hξ]
  have hdual1 : klDualObj (expMeasure 2) (ε - G) L 1 = 1 := by
    have hεG : ε - G = 1 - Real.log 2 := by dsimp [ε]; ring
    rw [hεG, klDualObj_apply, hint_val]; ring
  have hL_int : ∀ Q ∈ basPE P ρ ε, Integrable L Q := fun Q hQ ↦ by
    rw [hbas, mem_klBall_iff] at hQ
    have : IsProbabilityMeasure Q := hQ.1
    have hnn : ∀ᵐ ξ ∂(expMeasure 2), (0 : ℝ) ≤ L ξ :=
      (ae_pos_expMeasure 2).mono fun _ hξ ↦ hξ.le
    exact integrable_of_klDiv_ne_top_of_ae_le_of_integrable_exp hQ.2.1 hnn zero_lt_one
      (by simpa [L, one_mul] using hint_exp1)
  have hrisk : basPERisk P ρ ε L = 1 := by
    have hεG : ε - G = 1 - Real.log 2 := by dsimp [ε]; ring
    have hle : basPERisk P ρ ε L ≤ 1 := by
      rw [basPERisk_def, hbas]
      exact (worstCaseRisk_klBall_le_klDualObj hr_pos.le zero_lt_one (hbas ▸ hL_int)
        hint_exp1).trans (by simpa [hεG] using hdual1.le)
    have hbdd : BddAbove ((fun Q : Measure ℝ ↦ ∫ ξ, L ξ ∂Q) '' basPE P ρ ε) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      rw [hbas] at hQ
      have : IsProbabilityMeasure Q := (mem_klBall_iff.mp hQ).1
      exact (integral_le_klDualObj_of_mem_klBall hQ zero_lt_one (hL_int Q (hbas ▸ hQ))
        hint_exp1).trans (by simpa [hεG] using hdual1.le)
    have hge : 1 ≤ basPERisk P ρ ε L := by
      have hint1 : ∫ ξ, L ξ ∂(expMeasure 1) = 1 := by
        simp [L, integral_id_expMeasure one_pos]
      rw [basPERisk_def, worstCaseRisk_def]
      exact hint1 ▸ le_csSup hbdd (mem_image_of_mem _ hmem1)
    exact le_antisymm hle hge
  have hdual_inf :
      sInf (klDualObj (expMeasure 2) (ε - G) L '' klDualDomain (expMeasure 2) L) = 1 := by
    have hmgf : HasFiniteMGF (expMeasure (2 / 1)) (fun _ : Unit ↦ L) := by
      rw [div_one, hasFiniteMGF_def]; intro _
      exact ⟨1, zero_lt_one, by simpa [L, one_mul] using hint_exp1⟩
    have hG_le : G ≤ ε := le_add_of_nonneg_left hr_pos.le
    have heq := basPERisk_expGamma_eq_sInf_klDualObj (X := Unit) (f := fun _ : Unit ↦ L)
      (by norm_num : (0 : ℝ) < 2) one_pos hG_le () hmgf hL_int
    simpa [P, ρ, G, hrisk] using heq.symm
  have hint_tilt : ∫ ξ, L ξ ∂(worstCaseTilted (expMeasure 2) L 1) = 1 := by
    rw [htilt]; simp [L, integral_id_expMeasure one_pos]
  exact ⟨hG_pos, hmem2, hmem1, hne, basPE_subset_basPP P ρ ε, heps_star, htilt, hrisk,
    hdual_inf, hdual1, hint_tilt⟩

end Papers.arxiv_2411_16829
