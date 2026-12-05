module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Venugopal V. Veeravalli,
   "High Probability Latency Sequential Change Detection over an Unknown Finite Horizon",
   arXiv:2408.05817 (v1), https://arxiv.org/abs/2408.05817v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2408_05817.LowerBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Continuous Gaussian Mean-Shift Benchmark for Finite-Horizon QCD

This module formalizes Section V (`\label{sec:sim}`, `5_Simulation.tex`) of Yu-Han Huang and
Venugopal V. Veeravalli, *High Probability Latency Quickest Change Detection over a Finite
Horizon* (`arXiv:2408.05817v1`), under standard Lean axioms, instantiating the finite-horizon
quickest change detection (QCD) framework and main theorems on the continuous Gaussian mean-shift
model $\mathcal{N}(0, 1)$ versus $\mathcal{N}(1, 1)$ with respect to Lebesgue measure on
$\mathbb{R}$:

1. **Gaussian densities and standing hypotheses** (`gaussianPreDensity`, `gaussianPostDensity`,
   `preStepMeasure_gaussianPreDensity_eq`, `postStepMeasure_gaussianPostDensity_eq`,
   `not_ae_eq_gaussianPreDensity_gaussianPostDensity`): measurability, strict positivity, unit
   Lebesgue integrals, identification of step distributions with `gaussianReal 0 1` and
   `gaussianReal 1 1`, and almost-everywhere distinctness.
2. **Closed-form likelihood ratio, CGF $\Lambda(\theta)$, upper constant $C$, and KL divergence**
   (`lr_gaussian_eq`, `llr_gaussian_eq`, `integrable_lr_gaussianPostStep`, `nullLLRCgf_gaussian`,
   `chi2UpperConst_gaussian`, `klDiv_gaussian`): exact evaluation $f_1(x)/f_0(x) = e^{x - 1/2}$,
   $\log(f_1(x)/f_0(x)) = x - 1/2$, $\Lambda(\theta) = -\theta(1 - \theta)/2$, $C = 1$, and
   $\mathrm{kl}(\mathcal{N}(1, 1) \;\|\; \mathcal{N}(0, 1)) = 1/2 < C$.
3. **Instantiation of false-alarm, latency, non-vacuity, and asymptotic optimality results**
   (`gaussian_tvtCusum_false_alarm_le`, `gaussian_tvtCusumBoundReal_half`,
   `gaussian_tvtCusumLatency_le_ceil_r2`, `gaussian_tvtCusumLatency_le_ceil_r2_symm`,
   `gaussian_isObliviousQCDFeasible_tvtCusumLatency`, `gaussian_benchmark_nonvacuous`,
   `gaussian_optLatency_asymptotic_lower_bound`,
   `gaussian_optLatency_log_asymptotic_lower_bound`, `gaussian_tvtCusumLatency_order_optimal`):
   specialization to $r = 2$, $\theta = 1/2$, and symmetric tolerances
   $\delta_{\mathrm{F}} = \delta_{\mathrm{D}} = \delta$, joint non-vacuity of the QCD feasibility
   predicates on the continuous benchmark ($T = 10000$, $r = 2$, $\delta = 0.01$), and
   matching $O(\log T)$ upper and $(1 + o(1))\log T$ lower scaling with $1/C = 1$.

## Main declarations

- Gaussian densities and step measures:
  `Papers.arxiv_2408_05817.gaussianPreDensity`,
  `Papers.arxiv_2408_05817.gaussianPreDensity_def`,
  `Papers.arxiv_2408_05817.gaussianPreDensity_apply`,
  `Papers.arxiv_2408_05817.gaussianPostDensity`,
  `Papers.arxiv_2408_05817.gaussianPostDensity_def`,
  `Papers.arxiv_2408_05817.gaussianPostDensity_apply`,
  `Papers.arxiv_2408_05817.measurable_gaussianPreDensity`,
  `Papers.arxiv_2408_05817.measurable_gaussianPostDensity`,
  `Papers.arxiv_2408_05817.gaussianPreDensity_nonneg`,
  `Papers.arxiv_2408_05817.gaussianPostDensity_nonneg`,
  `Papers.arxiv_2408_05817.gaussianPreDensity_pos`,
  `Papers.arxiv_2408_05817.gaussianPostDensity_pos`,
  `Papers.arxiv_2408_05817.ae_pos_gaussianPreDensity`,
  `Papers.arxiv_2408_05817.ae_pos_gaussianPostDensity`,
  `Papers.arxiv_2408_05817.lintegral_gaussianPreDensity_eq_one`,
  `Papers.arxiv_2408_05817.lintegral_gaussianPostDensity_eq_one`,
  `Papers.arxiv_2408_05817.preStepMeasure_gaussianPreDensity_eq`,
  `Papers.arxiv_2408_05817.postStepMeasure_gaussianPostDensity_eq`, and
  `Papers.arxiv_2408_05817.not_ae_eq_gaussianPreDensity_gaussianPostDensity`.
- Closed-form Gaussian likelihood ratio, CGF, upper constant, and KL divergence:
  `Papers.arxiv_2408_05817.lr_gaussian_eq`,
  `Papers.arxiv_2408_05817.llr_gaussian_eq`,
  `Papers.arxiv_2408_05817.integrable_lr_gaussianPostStep`,
  `Papers.arxiv_2408_05817.nullLLRCgf_gaussian`,
  `Papers.arxiv_2408_05817.chi2UpperConst_gaussian`,
  `Papers.arxiv_2408_05817.klDiv_gaussian`,
  `Papers.arxiv_2408_05817.gaussian_tvtCusumStat_succ`, and
  `Papers.arxiv_2408_05817.zetaReal_two`.
- Main theorems instantiated on the Section V Gaussian benchmark:
  `Papers.arxiv_2408_05817.gaussian_tvtCusum_anytime_false_alarm_le`,
  `Papers.arxiv_2408_05817.gaussian_tvtCusum_false_alarm_le`,
  `Papers.arxiv_2408_05817.gaussian_tvtCusumBoundReal_eq`,
  `Papers.arxiv_2408_05817.gaussian_tvtCusumBoundReal_half`,
  `Papers.arxiv_2408_05817.gaussian_tvtCusumBoundReal_r2_half`,
  `Papers.arxiv_2408_05817.gaussian_tvtCusumLatency_le_ceil_half`,
  `Papers.arxiv_2408_05817.gaussian_tvtCusumLatency_le_ceil_r2`,
  `Papers.arxiv_2408_05817.gaussian_tvtCusumLatency_le_ceil_r2_symm`,
  `Papers.arxiv_2408_05817.gaussian_isObliviousQCDFeasible_tvtCusumLatency`,
  `Papers.arxiv_2408_05817.gaussian_isQCDFeasible_tvtCusumLatency`,
  `Papers.arxiv_2408_05817.gaussian_benchmark_nonvacuous`,
  `Papers.arxiv_2408_05817.gaussian_optLatency_asymptotic_lower_bound`,
  `Papers.arxiv_2408_05817.gaussian_optLatency_log_asymptotic_lower_bound`,
  `Papers.arxiv_2408_05817.gaussian_obliviousOptLatency_asymptotic_lower_bound`,
  `Papers.arxiv_2408_05817.gaussian_obliviousOptLatency_log_asymptotic_lower_bound`, and
  `Papers.arxiv_2408_05817.gaussian_tvtCusumLatency_order_optimal`.

## Source correspondence

- `\label{sec:sim}` (`arXiv:2408.05817v1`, Section V, `5_Simulation.tex`): continuous Gaussian
  mean-shift benchmark with pre-change distribution $\mathcal{N}(0, 1)$, post-change distribution
  $\mathcal{N}(1, 1)$, TVT-CuSum parameter $r = 2$, and symmetric error tolerances
  $\delta_{\mathrm{F}} = \delta_{\mathrm{D}} = \delta$.
- `\label{prop:FA}` (`arXiv:2408.05817v1`, Section III, Theorem 1) on $\mathcal{N}(0, 1)$ vs
  $\mathcal{N}(1, 1)$: formalized via `gaussian_tvtCusum_false_alarm_le`.
- `\label{prop:HPDD_CuSum}` (`arXiv:2408.05817v1`, Section III, Theorem 2) on $\mathcal{N}(0, 1)$
  vs $\mathcal{N}(1, 1)$ at $r = 2$, $\theta = 1/2$, and $\delta_{\mathrm{F}} = \delta_{\mathrm{D}}
  = \delta$: formalized via `gaussian_tvtCusumBoundReal_half`,
  `gaussian_tvtCusumLatency_le_ceil_r2`, and `gaussian_tvtCusumLatency_le_ceil_r2_symm`.
- `\label{thm:low_bound_HPDD}` and Corollary 1 (`arXiv:2408.05817v1`, Section IV) on
  $\mathcal{N}(0, 1)$ vs $\mathcal{N}(1, 1)$ with $C = 1$: formalized via
  `gaussian_optLatency_asymptotic_lower_bound`,
  `gaussian_optLatency_log_asymptotic_lower_bound`, and `gaussian_tvtCusumLatency_order_optimal`.
- `\label{fig:HPDD-T}` and `\label{fig:HPDD-delta}` (`arXiv:2408.05817v1`, Section V): benchmark
  parameter regime $T = 10000$, $r = 2$, $\delta_{\mathrm{F}} = \delta_{\mathrm{D}} = 0.01$,
  formalized via `gaussian_benchmark_nonvacuous`.

## Formalization Notes

None. (Section V evaluates the upper bound of Theorem 2 and the lower bound of Theorem 3 on the
$\mathcal{N}(0, 1)$ vs $\mathcal{N}(1, 1)$ model; the integer-ceiling remark on
`\label{eq:HPDD_upp}` is documented in `TVTCusum.lean` and `Counterexamples.lean`.)
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_05817

section GaussianModel

/-- Pre-change standard normal density `f₀(x) = (2π)⁻¹ᐟ² exp(-x² / 2)` of `𝒩(0, 1)` with respect
to Lebesgue measure on `ℝ`. -/
noncomputable def gaussianPreDensity : ℝ → ℝ :=
  gaussianPDFReal 0 1

/-- Definitional equation for `gaussianPreDensity`. -/
theorem gaussianPreDensity_def :
    gaussianPreDensity = gaussianPDFReal 0 1 :=
  rfl

/-- Pointwise evaluation of `gaussianPreDensity`. -/
@[simp, grind =]
theorem gaussianPreDensity_apply (x : ℝ) :
    gaussianPreDensity x = gaussianPDFReal 0 1 x :=
  rfl

/-- Post-change shifted normal density `f₁(x) = (2π)⁻¹ᐟ² exp(-(x - 1)² / 2)` of `𝒩(1, 1)` with
respect to Lebesgue measure on `ℝ`. -/
noncomputable def gaussianPostDensity : ℝ → ℝ :=
  gaussianPDFReal 1 1

/-- Definitional equation for `gaussianPostDensity`. -/
theorem gaussianPostDensity_def :
    gaussianPostDensity = gaussianPDFReal 1 1 :=
  rfl

/-- Pointwise evaluation of `gaussianPostDensity`. -/
@[simp, grind =]
theorem gaussianPostDensity_apply (x : ℝ) :
    gaussianPostDensity x = gaussianPDFReal 1 1 x :=
  rfl

/-- Borel measurability of `gaussianPreDensity`. -/
@[fun_prop]
theorem measurable_gaussianPreDensity : Measurable gaussianPreDensity :=
  measurable_gaussianPDFReal 0 1

/-- Borel measurability of `gaussianPostDensity`. -/
@[fun_prop]
theorem measurable_gaussianPostDensity : Measurable gaussianPostDensity :=
  measurable_gaussianPDFReal 1 1

/-- Pointwise nonnegativity of `gaussianPreDensity`. -/
theorem gaussianPreDensity_nonneg (x : ℝ) : 0 ≤ gaussianPreDensity x :=
  gaussianPDFReal_nonneg 0 1 x

/-- Pointwise nonnegativity of `gaussianPostDensity`. -/
theorem gaussianPostDensity_nonneg (x : ℝ) : 0 ≤ gaussianPostDensity x :=
  gaussianPDFReal_nonneg 1 1 x

/-- Strict pointwise positivity of `gaussianPreDensity`. -/
theorem gaussianPreDensity_pos (x : ℝ) : 0 < gaussianPreDensity x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

/-- Strict pointwise positivity of `gaussianPostDensity`. -/
theorem gaussianPostDensity_pos (x : ℝ) : 0 < gaussianPostDensity x :=
  gaussianPDFReal_pos 1 1 x one_ne_zero

/-- Lebesgue almost-everywhere strict positivity of `gaussianPreDensity`. -/
theorem ae_pos_gaussianPreDensity : ∀ᵐ x ∂volume, 0 < gaussianPreDensity x :=
  Eventually.of_forall gaussianPreDensity_pos

/-- Lebesgue almost-everywhere strict positivity of `gaussianPostDensity`. -/
theorem ae_pos_gaussianPostDensity : ∀ᵐ x ∂volume, 0 < gaussianPostDensity x :=
  Eventually.of_forall gaussianPostDensity_pos

/-- The pre-change Gaussian density `gaussianPreDensity` has Lebesgue integral `1`. -/
theorem lintegral_gaussianPreDensity_eq_one :
    ∫⁻ x, ENNReal.ofReal (gaussianPreDensity x) = 1 :=
  lintegral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- The post-change Gaussian density `gaussianPostDensity` has Lebesgue integral `1`. -/
theorem lintegral_gaussianPostDensity_eq_one :
    ∫⁻ x, ENNReal.ofReal (gaussianPostDensity x) = 1 :=
  lintegral_gaussianPDFReal_eq_one 1 one_ne_zero

/-- The pre-change step measure `preStepMeasure volume gaussianPreDensity` equals `𝒩(0, 1)`. -/
theorem preStepMeasure_gaussianPreDensity_eq :
    preStepMeasure volume gaussianPreDensity = gaussianReal 0 1 := by
  rw [preStepMeasure_def, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
    gaussianPreDensity_def]

/-- The post-change step measure `postStepMeasure volume gaussianPostDensity` equals `𝒩(1, 1)`. -/
theorem postStepMeasure_gaussianPostDensity_eq :
    postStepMeasure volume gaussianPostDensity = gaussianReal 1 1 := by
  rw [postStepMeasure_def, gaussianReal_of_var_ne_zero 1 one_ne_zero, gaussianPDF_def,
    gaussianPostDensity_def]

/-- The pre-change density `gaussianPreDensity` and post-change density `gaussianPostDensity`
are not Lebesgue almost-everywhere equal. -/
theorem not_ae_eq_gaussianPreDensity_gaussianPostDensity :
    ¬ (gaussianPreDensity =ᵐ[volume] gaussianPostDensity) := by
  intro hae
  have hmeas :
      preStepMeasure volume gaussianPreDensity = postStepMeasure volume gaussianPostDensity := by
    rw [preStepMeasure_def, postStepMeasure_def]
    exact withDensity_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [preStepMeasure_gaussianPreDensity_eq, postStepMeasure_gaussianPostDensity_eq,
    gaussianReal_ext_iff] at hmeas
  norm_num at hmeas

end GaussianModel

section GaussianLikelihoodAndMoments

/-- Closed-form likelihood ratio `f₁(x) / f₀(x) = exp(x - 1 / 2)` between `𝒩(1, 1)` and
`𝒩(0, 1)`. -/
theorem lr_gaussian_eq (x : ℝ) :
    lr gaussianPreDensity gaussianPostDensity x = Real.exp (x - 1 / 2) := by
  rw [lr_apply, gaussianPostDensity_apply, gaussianPreDensity_apply,
    gaussianPDFReal_def, gaussianPDFReal_def]
  have hnorm : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≠ 0 := by
    positivity
  rw [mul_div_mul_left _ _ hnorm, ← Real.exp_sub]
  congr 1
  push_cast
  ring

/-- Closed-form log-likelihood ratio `log(f₁(x) / f₀(x)) = x - 1 / 2` between `𝒩(1, 1)` and
`𝒩(0, 1)`. -/
theorem llr_gaussian_eq (x : ℝ) :
    llr gaussianPreDensity gaussianPostDensity x = x - 1 / 2 := by
  rw [llr_apply, ← lr_apply, lr_gaussian_eq, Real.log_exp]

/-- Recursive update `W_{n+1}(ω) = max(W_n(ω), 0) + (ω (n + 1) - 1 / 2)` of the TVT-CuSum
statistic on the Gaussian mean-shift model. -/
theorem gaussian_tvtCusumStat_succ (n : ℕ) (ω : ℕ → ℝ) :
    tvtCusumStat gaussianPreDensity gaussianPostDensity (n + 1) ω =
      max (tvtCusumStat gaussianPreDensity gaussianPostDensity n ω) 0 + (ω (n + 1) - 1 / 2) := by
  rw [tvtCusumStat_succ, llr_gaussian_eq]

/-- Integrability of the likelihood ratio `lr gaussianPreDensity gaussianPostDensity` under the
post-change step distribution `postStepMeasure volume gaussianPostDensity`. -/
theorem integrable_lr_gaussianPostStep :
    Integrable (lr gaussianPreDensity gaussianPostDensity)
      (postStepMeasure volume gaussianPostDensity) := by
  rw [postStepMeasure_gaussianPostDensity_eq]
  have hfun : lr gaussianPreDensity gaussianPostDensity =
      fun x ↦ Real.exp (-(1 / 2)) * Real.exp (1 * x) := by
    ext x
    rw [lr_gaussian_eq, ← Real.exp_add]
    ring_nf
  rw [hfun]
  exact (integrable_exp_mul_gaussianReal (μ := 1) (v := 1) 1).const_mul (Real.exp (-(1 / 2)))

/-- Closed-form cumulant generating function `Λ(θ) = -θ(1 - θ) / 2` of `log(f₀(X) / f₁(X))` under
`X ~ 𝒩(1, 1)`. -/
theorem nullLLRCgf_gaussian (θ : ℝ) :
    nullLLRCgf volume gaussianPreDensity gaussianPostDensity θ = -θ * (1 - θ) / 2 := by
  rw [nullLLRCgf_def, postStepMeasure_gaussianPostDensity_eq]
  have hfun : (fun x ↦ Real.log (gaussianPreDensity x / gaussianPostDensity x)) =
      fun x ↦ 1 / 2 - x := by
    ext x
    rw [← inv_div, Real.log_inv, ← llr_apply, llr_gaussian_eq]
    ring
  rw [hfun, cgf_gaussianReal (gaussianReal_const_sub (μ := 1) (v := 1) (by simp) (1 / 2)) θ]
  push_cast
  ring

/-- Exact evaluation `C = log 𝔼_{f₁}[f₁(X) / f₀(X)] = 1` of the asymptotic lower-bound constant on
the Gaussian mean-shift model `𝒩(0, 1)` vs `𝒩(1, 1)`. -/
theorem chi2UpperConst_gaussian :
    chi2UpperConst volume gaussianPreDensity gaussianPostDensity = 1 := by
  rw [chi2UpperConst_def, postStepMeasure_gaussianPostDensity_eq]
  have hfun : lr gaussianPreDensity gaussianPostDensity =
      fun x ↦ Real.exp (-(1 / 2)) * Real.exp x := by
    ext x
    rw [lr_gaussian_eq, ← Real.exp_add]
    ring_nf
  have hmgf : ∫ x, Real.exp x ∂gaussianReal 1 1 = Real.exp (3 / 2) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 1) (v := 1)) 1
    dsimp only [mgf] at h
    push_cast at h
    norm_num at h
    exact h
  rw [hfun, integral_const_mul, hmgf, ← Real.exp_add]
  norm_num

/-- Exact evaluation `kl(𝒩(1, 1) ‖ 𝒩(0, 1)) = 1 / 2` of the Kullback-Leibler divergence between
the post-change and pre-change Gaussian step distributions. -/
theorem klDiv_gaussian :
    (InformationTheory.klDiv (postStepMeasure volume gaussianPostDensity)
      (preStepMeasure volume gaussianPreDensity)).toReal = 1 / 2 := by
  have := isProbabilityMeasure_preStepMeasure lintegral_gaussianPreDensity_eq_one
  have := isProbabilityMeasure_postStepMeasure lintegral_gaussianPostDensity_eq_one
  have h_wd : postStepMeasure volume gaussianPostDensity =
      (preStepMeasure volume gaussianPreDensity).withDensity
        (fun x ↦ ENNReal.ofReal (lr gaussianPreDensity gaussianPostDensity x)) := by
    rw [postStepMeasure_def, preStepMeasure_def,
      ← withDensity_mul volume measurable_gaussianPreDensity.ennreal_ofReal
        (measurable_lr measurable_gaussianPreDensity measurable_gaussianPostDensity).ennreal_ofReal]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_pos_gaussianPreDensity] with x hx0
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (gaussianPreDensity_nonneg x), lr_apply,
      mul_div_cancel₀ _ hx0.ne']
  have h_ac : postStepMeasure volume gaussianPostDensity ≪
      preStepMeasure volume gaussianPreDensity := by
    rw [h_wd]
    exact withDensity_absolutelyContinuous _ _
  have h_rn : (postStepMeasure volume gaussianPostDensity).rnDeriv
      (preStepMeasure volume gaussianPreDensity) =ᵐ[preStepMeasure volume gaussianPreDensity]
      fun x ↦ ENNReal.ofReal (lr gaussianPreDensity gaussianPostDensity x) := by
    refine (Measure.eq_rnDeriv
      (measurable_lr measurable_gaussianPreDensity measurable_gaussianPostDensity).ennreal_ofReal
      Measure.MutuallySingular.zero_left ?_).symm
    rw [zero_add, ← h_wd]
  have h_llr_ae : MeasureTheory.llr (postStepMeasure volume gaussianPostDensity)
      (preStepMeasure volume gaussianPreDensity) =ᵐ[postStepMeasure volume gaussianPostDensity]
      llr gaussianPreDensity gaussianPostDensity := by
    filter_upwards [h_ac.ae_eq h_rn] with x hx
    rw [MeasureTheory.llr, hx,
      ENNReal.toReal_ofReal (lr_nonneg gaussianPreDensity_nonneg gaussianPostDensity_nonneg x),
      lr_apply, llr_apply]
  rw [InformationTheory.toReal_klDiv_of_measure_eq h_ac (by simp), integral_congr_ae h_llr_ae,
    postStepMeasure_gaussianPostDensity_eq]
  have hfun : llr gaussianPreDensity gaussianPostDensity = fun x ↦ x - 1 / 2 :=
    funext llr_gaussian_eq
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal 1 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [hfun]
  dsimp only
  rw [integral_sub hint_id (integrable_const (1 / 2)), integral_id_gaussianReal]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul]
  norm_num

/-- Exact evaluation `ζ(2) = π² / 6` for `zetaReal 2`. -/
theorem zetaReal_two : zetaReal 2 = Real.pi ^ 2 / 6 := by
  rw [zetaReal_def]
  have hshift : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    rw [hasSum_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1]
    simpa using hasSum_zeta_two
  have hfun : (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ)) =
      fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    funext n
    rw [Real.rpow_two]
  rw [hfun]
  exact hshift.tsum_eq

end GaussianLikelihoodAndMoments

section GaussianBenchmark

/-- Anytime pre-change false-alarm bound `ℙ_∞(τ_r < ∞) ≤ δ_F` for the TVT-CuSum test on the
Gaussian mean-shift model `𝒩(0, 1)` vs `𝒩(1, 1)` whenever `r > 1` and `δ_F ∈ (0, 1)`. -/
theorem gaussian_tvtCusum_anytime_false_alarm_le {r δ_F : ℝ}
    (hr : 1 < r) (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) :
    (preChangeMeasure volume gaussianPreDensity).real
      {ω | tvtCusumStoppingTime gaussianPreDensity gaussianPostDensity δ_F r ω ≠ ⊤} ≤ δ_F :=
  tvtCusum_anytime_false_alarm_le measurable_gaussianPreDensity measurable_gaussianPostDensity
    gaussianPreDensity_nonneg gaussianPostDensity_nonneg
    ae_pos_gaussianPreDensity ae_pos_gaussianPostDensity
    lintegral_gaussianPreDensity_eq_one lintegral_gaussianPostDensity_eq_one
    hr hδF0 hδF1

/-- Finite-horizon pre-change false-alarm bound `ℙ_∞(τ_r ≤ T) ≤ δ_F` for the TVT-CuSum test on
the Gaussian mean-shift model `𝒩(0, 1)` vs `𝒩(1, 1)` for every horizon `T : ℕ`, `r > 1`, and
`δ_F ∈ (0, 1)`. -/
theorem gaussian_tvtCusum_false_alarm_le (T : ℕ) {r δ_F : ℝ}
    (hr : 1 < r) (hδF0 : 0 < δ_F) (hδF1 : δ_F < 1) :
    (preChangeMeasure volume gaussianPreDensity).real
      {ω | tvtCusumStoppingTime gaussianPreDensity gaussianPostDensity δ_F r ω ≤
        (T : WithTop ℕ)} ≤ δ_F :=
  tvtCusum_false_alarm_le measurable_gaussianPreDensity measurable_gaussianPostDensity
    gaussianPreDensity_nonneg gaussianPostDensity_nonneg
    ae_pos_gaussianPreDensity ae_pos_gaussianPostDensity
    lintegral_gaussianPreDensity_eq_one lintegral_gaussianPostDensity_eq_one
    T hr hδF0 hδF1

/-- Closed-form evaluation of `tvtCusumBoundReal` at any tilt `θ ∈ (0, 1)` on the Gaussian
mean-shift model `𝒩(0, 1)` vs `𝒩(1, 1)`, where `|Λ(θ)| = θ(1 - θ) / 2`. -/
theorem gaussian_tvtCusumBoundReal_eq (r : ℝ) (T : ℕ) (δ_F δ_D : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) :
    tvtCusumBoundReal volume gaussianPreDensity gaussianPostDensity r T δ_F δ_D θ =
      (2 / (θ * (1 - θ))) *
        (Real.log (1 / δ_D) + θ * Real.log (1 / δ_F) + r * θ * Real.log (T : ℝ) +
          θ * Real.log (zetaReal r)) := by
  rw [tvtCusumBoundReal_def, nullLLRCgf_gaussian]
  have h0 : 0 < θ := hθ.1
  have h1 : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hpos : 0 < θ * (1 - θ) / 2 := by positivity
  have habs : |-θ * (1 - θ) / 2| = θ * (1 - θ) / 2 := by
    have heq : -θ * (1 - θ) / 2 = -(θ * (1 - θ) / 2) := by ring
    rw [heq, abs_neg, abs_of_pos hpos]
  rw [habs]
  have hne : θ * (1 - θ) ≠ 0 := mul_ne_zero hθ.1.ne' (sub_pos.mpr hθ.2).ne'
  have hdiv : 1 / (θ * (1 - θ) / 2) = 2 / (θ * (1 - θ)) := by
    field_simp [hne]
  rw [hdiv]

/-- Closed-form evaluation of `tvtCusumBoundReal` at tilt `θ = 1 / 2` on the Gaussian mean-shift
model `𝒩(0, 1)` vs `𝒩(1, 1)`, where `|Λ(1 / 2)| = 1 / 8`. -/
theorem gaussian_tvtCusumBoundReal_half (r : ℝ) (T : ℕ) (δ_F δ_D : ℝ) :
    tvtCusumBoundReal volume gaussianPreDensity gaussianPostDensity r T δ_F δ_D (1 / 2) =
      8 * Real.log (1 / δ_D) + 4 * Real.log (1 / δ_F) + 4 * r * Real.log (T : ℝ) +
        4 * Real.log (zetaReal r) := by
  rw [gaussian_tvtCusumBoundReal_eq r T δ_F δ_D ⟨by norm_num, by norm_num⟩]
  ring

/-- Closed-form evaluation of `tvtCusumBoundReal` at `r = 2` and `θ = 1 / 2` on the Gaussian
mean-shift model `𝒩(0, 1)` vs `𝒩(1, 1)`, using `ζ(2) = π² / 6`. -/
theorem gaussian_tvtCusumBoundReal_r2_half (T : ℕ) (δ_F δ_D : ℝ) :
    tvtCusumBoundReal volume gaussianPreDensity gaussianPostDensity 2 T δ_F δ_D (1 / 2) =
      8 * Real.log (1 / δ_D) + 4 * Real.log (1 / δ_F) + 8 * Real.log (T : ℝ) +
        4 * Real.log (Real.pi ^ 2 / 6) := by
  rw [gaussian_tvtCusumBoundReal_half, zetaReal_two]
  ring

/-- Ceiling latency upper bound on `tvtCusumLatency` at tilt `θ = 1 / 2` for any `r > 1` on the
Gaussian mean-shift model `𝒩(0, 1)` vs `𝒩(1, 1)`. -/
theorem gaussian_tvtCusumLatency_le_ceil_half {r δ_F δ_D : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hr : 1 < r) (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) :
    tvtCusumLatency volume gaussianPreDensity gaussianPostDensity r T δ_F δ_D ≤
      Nat.ceil (8 * Real.log (1 / δ_D) + 4 * Real.log (1 / δ_F) +
        4 * r * Real.log (T : ℝ) + 4 * Real.log (zetaReal r)) := by
  rw [← gaussian_tvtCusumBoundReal_half]
  exact tvtCusumLatency_le_natCeil_bound measurable_gaussianPreDensity
    measurable_gaussianPostDensity gaussianPreDensity_nonneg gaussianPostDensity_nonneg
    ae_pos_gaussianPreDensity ae_pos_gaussianPostDensity
    lintegral_gaussianPreDensity_eq_one lintegral_gaussianPostDensity_eq_one
    not_ae_eq_gaussianPreDensity_gaussianPostDensity hT hr hδF hδD ⟨by norm_num, by norm_num⟩

/-- Ceiling latency upper bound on `tvtCusumLatency` at `r = 2` and tilt `θ = 1 / 2` on the
Gaussian mean-shift model `𝒩(0, 1)` vs `𝒩(1, 1)`:
`d_2(T, δ_F, δ_D) ≤ ⌈8 log(1 / δ_D) + 4 log(1 / δ_F) + 8 log T + 4 log(π² / 6)⌉`. -/
theorem gaussian_tvtCusumLatency_le_ceil_r2 {T : ℕ} {δ_F δ_D : ℝ}
    (hT : 1 ≤ T) (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) :
    tvtCusumLatency volume gaussianPreDensity gaussianPostDensity 2 T δ_F δ_D ≤
      Nat.ceil (8 * Real.log (1 / δ_D) + 4 * Real.log (1 / δ_F) + 8 * Real.log (T : ℝ) +
        4 * Real.log (Real.pi ^ 2 / 6)) := by
  rw [← gaussian_tvtCusumBoundReal_r2_half]
  exact tvtCusumLatency_le_natCeil_bound measurable_gaussianPreDensity
    measurable_gaussianPostDensity gaussianPreDensity_nonneg gaussianPostDensity_nonneg
    ae_pos_gaussianPreDensity ae_pos_gaussianPostDensity
    lintegral_gaussianPreDensity_eq_one lintegral_gaussianPostDensity_eq_one
    not_ae_eq_gaussianPreDensity_gaussianPostDensity hT (by norm_num : (1 : ℝ) < 2) hδF hδD
    ⟨by norm_num, by norm_num⟩

/-- Symmetric-tolerance specialization (`δ_F = δ_D = δ`) of `gaussian_tvtCusumLatency_le_ceil_r2`
at `r = 2` and tilt `θ = 1 / 2`:
`d_2(T, δ, δ) ≤ ⌈12 log(1 / δ) + 8 log T + 4 log(π² / 6)⌉`. -/
theorem gaussian_tvtCusumLatency_le_ceil_r2_symm {T : ℕ} {δ : ℝ}
    (hT : 1 ≤ T) (hδ : δ ∈ Set.Ioo 0 1) :
    tvtCusumLatency volume gaussianPreDensity gaussianPostDensity 2 T δ δ ≤
      Nat.ceil (12 * Real.log (1 / δ) + 8 * Real.log (T : ℝ) +
        4 * Real.log (Real.pi ^ 2 / 6)) := by
  have heq : 8 * Real.log (1 / δ) + 4 * Real.log (1 / δ) + 8 * Real.log (T : ℝ) +
      4 * Real.log (Real.pi ^ 2 / 6) =
      12 * Real.log (1 / δ) + 8 * Real.log (T : ℝ) + 4 * Real.log (Real.pi ^ 2 / 6) := by
    ring
  rw [← heq]
  exact gaussian_tvtCusumLatency_le_ceil_r2 hT hδ hδ

/-- Joint intended-domain non-vacuity witness for `IsObliviousQCDFeasible`: on the Gaussian
mean-shift model `𝒩(0, 1)` vs `𝒩(1, 1)`, the TVT-CuSum stopping rule achieves its latency
`tvtCusumLatency` as a horizon-oblivious QCD detector for all `T ≥ 1`, `r > 1`, and
`δ_F, δ_D ∈ (0, 1)`. -/
theorem gaussian_isObliviousQCDFeasible_tvtCusumLatency {r δ_F δ_D : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hr : 1 < r) (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) :
    IsObliviousQCDFeasible volume gaussianPreDensity gaussianPostDensity T δ_F δ_D
      (tvtCusumLatency volume gaussianPreDensity gaussianPostDensity r T δ_F δ_D) :=
  isObliviousQCDFeasible_tvtCusumLatency measurable_gaussianPreDensity
    measurable_gaussianPostDensity gaussianPreDensity_nonneg gaussianPostDensity_nonneg
    ae_pos_gaussianPreDensity ae_pos_gaussianPostDensity
    lintegral_gaussianPreDensity_eq_one lintegral_gaussianPostDensity_eq_one
    not_ae_eq_gaussianPreDensity_gaussianPostDensity hT hr hδF hδD

/-- Joint intended-domain non-vacuity witness for `IsQCDFeasible` on the Gaussian mean-shift
model `𝒩(0, 1)` vs `𝒩(1, 1)`. -/
theorem gaussian_isQCDFeasible_tvtCusumLatency {r δ_F δ_D : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hr : 1 < r) (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) :
    IsQCDFeasible volume gaussianPreDensity gaussianPostDensity T δ_F δ_D
      (tvtCusumLatency volume gaussianPreDensity gaussianPostDensity r T δ_F δ_D) :=
  (gaussian_isObliviousQCDFeasible_tvtCusumLatency hT hr hδF hδD).isQCDFeasible

/-- Concrete non-vacuity witness at `T = 10000`, `r = 2`, and `δ_F = δ_D = 1 / 100`: the TVT-CuSum
detector is both oblivious-QCD feasible and QCD feasible with nontrivial latency `1 ≤ d ≤ 144`,
leaving a nonempty change-point range `1 ≤ ν ≤ T - d` (at least `9856` change-points). -/
theorem gaussian_benchmark_nonvacuous :
    let d := tvtCusumLatency volume gaussianPreDensity gaussianPostDensity 2 10000
      (1 / 100) (1 / 100)
    IsObliviousQCDFeasible volume gaussianPreDensity gaussianPostDensity 10000
      (1 / 100) (1 / 100) d ∧
    IsQCDFeasible volume gaussianPreDensity gaussianPostDensity 10000
      (1 / 100) (1 / 100) d ∧
    1 ≤ d ∧ d ≤ 144 := by
  have hT : 1 ≤ 10000 := by norm_num
  have hr : (1 : ℝ) < 2 := by norm_num
  have hδ : (1 / 100 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hob := gaussian_isObliviousQCDFeasible_tvtCusumLatency hT hr hδ hδ
  have hd_le_ceil := gaussian_tvtCusumLatency_le_ceil_r2_symm hT hδ
  have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog_pi : Real.log (Real.pi ^ 2 / 6) < 1 := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hsq : Real.pi ^ 2 < 16 := by nlinarith
    have hlt_exp : Real.pi ^ 2 / 6 < Real.exp 1 := by linarith
    calc Real.log (Real.pi ^ 2 / 6)
      _ < Real.log (Real.exp 1) := Real.log_lt_log (by positivity) hlt_exp
      _ = 1 := Real.log_exp 1
  have hlog_100 : Real.log 100 < 5 := by
    have hpow : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hexp5 : (Real.exp 1) ^ 5 = Real.exp 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hlt : (100 : ℝ) < Real.exp 5 := by
      rw [← hexp5]
      linarith [show (100 : ℝ) < (2.7 : ℝ) ^ 5 by norm_num]
    calc Real.log 100
      _ < Real.log (Real.exp 5) := Real.log_lt_log (by norm_num) hlt
      _ = 5 := Real.log_exp 5
  have hlog_10000 : Real.log 10000 < 10 := by
    have hpow : (2.7 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hexp10 : (Real.exp 1) ^ 10 = Real.exp 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hlt : (10000 : ℝ) < Real.exp 10 := by
      rw [← hexp10]
      linarith [show (10000 : ℝ) < (2.7 : ℝ) ^ 10 by norm_num]
    calc Real.log 10000
      _ < Real.log (Real.exp 10) := Real.log_lt_log (by norm_num) hlt
      _ = 10 := Real.log_exp 10
  have hbound_le : 12 * Real.log (1 / (1 / 100 : ℝ)) + 8 * Real.log (10000 : ℕ) +
      4 * Real.log (Real.pi ^ 2 / 6) ≤ 144 := by
    norm_num
    linarith
  exact ⟨hob, hob.isQCDFeasible, hob.1, hd_le_ceil.trans (Nat.ceil_le.mpr hbound_le)⟩

/-- Asymptotic information-theoretic latency lower bound on `d*(T, δ_F, δ_D)` for the Gaussian
mean-shift model `𝒩(0, 1)` vs `𝒩(1, 1)`, where `1 / C = 1`. -/
theorem gaussian_optLatency_asymptotic_lower_bound {δ_F δ_D : ℝ}
    (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) (hsum : δ_F + δ_D < 1) :
    ∃ α β : ℕ → ℝ, Tendsto α atTop (𝓝 0) ∧ Tendsto β atTop (𝓝 0) ∧
      ∀ T : ℕ, 1 ≤ T →
        (1 + α T) *
          (Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log (1 - δ_F - δ_D) + β T) ≤
        (optLatency volume gaussianPreDensity gaussianPostDensity T δ_F δ_D : ℝ) := by
  have h := optLatency_asymptotic_lower_bound measurable_gaussianPreDensity
    measurable_gaussianPostDensity gaussianPreDensity_nonneg gaussianPostDensity_nonneg
    ae_pos_gaussianPreDensity ae_pos_gaussianPostDensity
    lintegral_gaussianPreDensity_eq_one lintegral_gaussianPostDensity_eq_one
    integrable_lr_gaussianPostStep not_ae_eq_gaussianPreDensity_gaussianPostDensity
    hδF hδD hsum
  rwa [chi2UpperConst_gaussian, div_one] at h

/-- Leading-order logarithmic latency lower bound `d*(T, δ_F, δ_D) ≥ log T * (1 + o(1))` as
`T → ∞` on the Gaussian mean-shift model `𝒩(0, 1)` vs `𝒩(1, 1)` (where `1 / C = 1`). -/
theorem gaussian_optLatency_log_asymptotic_lower_bound {δ_F δ_D : ℝ}
    (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) (hsum : δ_F + δ_D < 1) :
    ∃ γ : ℕ → ℝ, Tendsto γ atTop (𝓝 0) ∧
      ∀ T : ℕ, 1 ≤ T →
        Real.log (T : ℝ) * (1 + γ T) ≤
          (optLatency volume gaussianPreDensity gaussianPostDensity T δ_F δ_D : ℝ) := by
  have h := optLatency_log_asymptotic_lower_bound measurable_gaussianPreDensity
    measurable_gaussianPostDensity gaussianPreDensity_nonneg gaussianPostDensity_nonneg
    ae_pos_gaussianPreDensity ae_pos_gaussianPostDensity
    lintegral_gaussianPreDensity_eq_one lintegral_gaussianPostDensity_eq_one
    integrable_lr_gaussianPostStep not_ae_eq_gaussianPreDensity_gaussianPostDensity
    hδF hδD hsum
  simpa [chi2UpperConst_gaussian] using h

/-- Asymptotic information-theoretic lower bound on the optimal horizon-oblivious latency for the
Gaussian mean-shift model `𝒩(0, 1)` vs `𝒩(1, 1)` (where `1 / C = 1`). -/
theorem gaussian_obliviousOptLatency_asymptotic_lower_bound {δ_F δ_D : ℝ}
    (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) (hsum : δ_F + δ_D < 1) :
    ∃ α β : ℕ → ℝ, Tendsto α atTop (𝓝 0) ∧ Tendsto β atTop (𝓝 0) ∧
      ∀ T : ℕ, 1 ≤ T →
        (1 + α T) *
          (Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log (1 - δ_F - δ_D) + β T) ≤
        (obliviousOptLatency volume gaussianPreDensity gaussianPostDensity T δ_F δ_D : ℝ) := by
  obtain ⟨α, β, hα, hβ, hbound⟩ := gaussian_optLatency_asymptotic_lower_bound hδF hδD hsum
  exact ⟨α, β, hα, hβ, fun T hT1 ↦
    (hbound T hT1).trans (Nat.cast_le.mpr optLatency_le_obliviousOptLatency)⟩

/-- Leading-order logarithmic lower bound on the optimal horizon-oblivious latency as `T → ∞` on
the Gaussian mean-shift model `𝒩(0, 1)` vs `𝒩(1, 1)` (where `1 / C = 1`). -/
theorem gaussian_obliviousOptLatency_log_asymptotic_lower_bound {δ_F δ_D : ℝ}
    (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) (hsum : δ_F + δ_D < 1) :
    ∃ γ : ℕ → ℝ, Tendsto γ atTop (𝓝 0) ∧
      ∀ T : ℕ, 1 ≤ T →
        Real.log (T : ℝ) * (1 + γ T) ≤
          (obliviousOptLatency volume gaussianPreDensity gaussianPostDensity T δ_F δ_D : ℝ) := by
  obtain ⟨γ, hγ, hbound⟩ := gaussian_optLatency_log_asymptotic_lower_bound hδF hδD hsum
  exact ⟨γ, hγ, fun T hT1 ↦
    (hbound T hT1).trans (Nat.cast_le.mpr optLatency_le_obliviousOptLatency)⟩

/-- Order-optimality of the TVT-CuSum detector on the Gaussian mean-shift model `𝒩(0, 1)` vs
`𝒩(1, 1)`: for any `r > 1` and `δ_F, δ_D ∈ (0, 1)` with `δ_F + δ_D < 1`, the TVT-CuSum latency
`d_r(T, δ_F, δ_D)` satisfies both an `O(log T)` upper bound and a matching `log T (1 + o(1))`
lower bound. -/
theorem gaussian_tvtCusumLatency_order_optimal {r δ_F δ_D : ℝ}
    (hr : 1 < r) (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1)
    (hsum : δ_F + δ_D < 1) :
    (∃ B > 0, ∀ T ≥ 2,
      (tvtCusumLatency volume gaussianPreDensity gaussianPostDensity r T δ_F δ_D : ℝ) ≤
        B * Real.log (T : ℝ)) ∧
    (∃ γ : ℕ → ℝ, Tendsto γ atTop (𝓝 0) ∧
      ∀ T : ℕ, 1 ≤ T →
        Real.log (T : ℝ) * (1 + γ T) ≤
          (tvtCusumLatency volume gaussianPreDensity gaussianPostDensity r T δ_F δ_D : ℝ)) := by
  have h := tvtCusumLatency_order_optimal measurable_gaussianPreDensity
    measurable_gaussianPostDensity gaussianPreDensity_nonneg gaussianPostDensity_nonneg
    ae_pos_gaussianPreDensity ae_pos_gaussianPostDensity
    lintegral_gaussianPreDensity_eq_one lintegral_gaussianPostDensity_eq_one
    integrable_lr_gaussianPostStep not_ae_eq_gaussianPreDensity_gaussianPostDensity
    hr hδF hδD hsum
  simpa [chi2UpperConst_gaussian] using h

end GaussianBenchmark

end Papers.arxiv_2408_05817
