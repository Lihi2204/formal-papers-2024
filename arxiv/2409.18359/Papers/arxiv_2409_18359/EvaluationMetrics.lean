module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Molinaro, Samuel Lanthaler, Bogdan
   Raonić, Tobias Rohner, Victor Armegioiu, Stephan Simonis, Dana Grund, Yannick Ramic, Zhong Yi
   Wan, Fei Sha, Siddhartha Mishra, Leonardo Zepeda-Núñez, "Generative AI for fast and accurate
   statistical computation of fluids", arXiv:2409.18359 (v1), https://arxiv.org/abs/2409.18359.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2409_18359.OptimalDenoiser

/-!
# EDM Preconditioning, Variance-Capturing Losses, and Evaluation Metrics

Formalization of the EDM denoiser preconditioning scalings, unit-variance identities, weighted
denoising loss equivalence, variance-capturing loss bounds, and ensemble evaluation metrics
($e_\mu$, $e_\sigma$, $L^1$ CRPS energy score, and quadratic CRPS) from *Generative AI for fast
and accurate statistical computation of fluids* (`arXiv:2409.18359v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_18359.edmCIn`, `Papers.arxiv_2409_18359.edmCOut`,
  `Papers.arxiv_2409_18359.edmCSkip`, `Papers.arxiv_2409_18359.edmCNoise`,
  `Papers.arxiv_2409_18359.edmLambda`, `Papers.arxiv_2409_18359.edmPreconditionedDenoiser`,
  `Papers.arxiv_2409_18359.edmEffectiveTarget`: EDM preconditioning coefficients and
  preconditioned denoiser definitions.
* `Papers.arxiv_2409_18359.edmCIn_sq_mul_add_sq`,
  `Papers.arxiv_2409_18359.edmCSkip_sq_mul_add_edmCOut_sq`,
  `Papers.arxiv_2409_18359.one_sub_edmCSkip_sq_add_edmCSkip_sq`,
  `Papers.arxiv_2409_18359.edmLambda_eq_inv_edmCOut_sq`,
  `Papers.arxiv_2409_18359.edmLit_erratum_counterexample`: algebraic unit-variance and weight
  identities and counterexample for the unnormalized literal formulas in SI §1.3.2.
* `Papers.arxiv_2409_18359.edmLambda_mul_norm_preconditioned_sub_sq`,
  `Papers.arxiv_2409_18359.edmCIn_input_variance_eq_one`,
  `Papers.arxiv_2409_18359.edmEffectiveTarget_variance_eq_one`: weighted loss equivalence and
  unit-variance results for preconditioned inputs and effective targets.
* `Papers.arxiv_2409_18359.variance_add_perturbation_sub_variance`,
  `Papers.arxiv_2409_18359.norm_sub_sq_le_four_variance_add_two_mean_sub_sq`,
  `Papers.arxiv_2409_18359.norm_sub_sq_le_two_variance_add_two_mean_sub_sq`: variance expansion
  and variance-capturing squared-error decomposition bounds.
* `Papers.arxiv_2409_18359.meanError`, `Papers.arxiv_2409_18359.relMeanError`,
  `Papers.arxiv_2409_18359.stdDevError`, `Papers.arxiv_2409_18359.relStdDevError`,
  `Papers.arxiv_2409_18359.crpsEnergyScore`, `Papers.arxiv_2409_18359.ensembleCRPS`,
  `Papers.arxiv_2409_18359.ensembleCRPSQuad`,
  `Papers.arxiv_2409_18359.ensembleCRPSQuad_eq_norm_mean_sub_sq`,
  `Papers.arxiv_2409_18359.ensembleCRPSQuad_spread_insensitivity_counterexample`: statistical
  evaluation metrics, non-negativity, mean-error collapse of quadratic CRPS, and
  spread-insensitivity counterexample.

## Source correspondence

Corresponds to `Arxiv2/06SL.tex` (`arXiv:2409.18359v1`):
* SI Section 1.3.2 (`eq:loss1`, `eq:square-loss`, lines 277–330): EDM preconditioning scalings,
  unit-variance identities, weighted target loss equivalence, and variance-capturing loss bounds.
* SI Section 1.5 (`eq:merr`, `eq:sderr`, `eq:crps`, lines 916–955): mean error, standard
  deviation error, and CRPS energy score metrics.

## Formalization Notes

* In `arXiv:2409.18359v1`, `06SL.tex` lines 295–300 print
  $c_{\mathrm{out}}(\sigma) = \sigma \sqrt{\sigma^2 + \sigma_{\mathrm{data}}^2}$ and
  $c_{\mathrm{skip}}(\sigma) = \sigma_{\mathrm{data}} / (\sigma^2 + \sigma_{\mathrm{data}}^2)$
  rather than $\sigma \sigma_{\mathrm{data}} / \sqrt{\sigma^2 + \sigma_{\mathrm{data}}^2}$ and
  $\sigma_{\mathrm{data}}^2 / (\sigma^2 + \sigma_{\mathrm{data}}^2)$;
  `edmLit_erratum_counterexample` exhibits the failure of the unit-variance and weight identities
  at $(\sigma, \sigma_{\mathrm{data}}) = (1, 1/2)$.
* In `arXiv:2409.18359v1`, `06SL.tex` `\eqref{eq:crps}` (lines 940–944) prints squared norms
  $\|\cdot\|_2^2$ inside the CRPS formula; `ensembleCRPSQuad_eq_norm_mean_sub_sq` and
  `ensembleCRPSQuad_spread_insensitivity_counterexample` show that this reduces to
  $\|\bar{u} - y\|^2$ and is insensitive to ensemble spread.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2409_18359

/-! ### 1. EDM Preconditioning & Variance-Capturing Loss -/

section EDMPreconditioning

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- EDM input scaling $c_{\mathrm{in}}(\sigma) = 1 / \sqrt{\sigma^2 + \sigma_{\mathrm{data}}^2}$. -/
def edmCIn (σ σ_data : ℝ) : ℝ :=
  1 / √(σ ^ 2 + σ_data ^ 2)

theorem edmCIn_def (σ σ_data : ℝ) :
    edmCIn σ σ_data = 1 / √(σ ^ 2 + σ_data ^ 2) :=
  rfl

/-- EDM output scaling
$c_{\mathrm{out}}(\sigma) = \sigma \sigma_{\mathrm{data}} /
\sqrt{\sigma^2 + \sigma_{\mathrm{data}}^2}$. -/
def edmCOut (σ σ_data : ℝ) : ℝ :=
  (σ * σ_data) / √(σ ^ 2 + σ_data ^ 2)

theorem edmCOut_def (σ σ_data : ℝ) :
    edmCOut σ σ_data = (σ * σ_data) / √(σ ^ 2 + σ_data ^ 2) :=
  rfl

/-- EDM skip-connection scaling
$c_{\mathrm{skip}}(\sigma) = \sigma_{\mathrm{data}}^2 / (\sigma^2 + \sigma_{\mathrm{data}}^2)$. -/
def edmCSkip (σ σ_data : ℝ) : ℝ :=
  σ_data ^ 2 / (σ ^ 2 + σ_data ^ 2)

theorem edmCSkip_def (σ σ_data : ℝ) :
    edmCSkip σ σ_data = σ_data ^ 2 / (σ ^ 2 + σ_data ^ 2) :=
  rfl

/-- EDM noise-conditioning embedding $c_{\mathrm{noise}}(\sigma) = \frac{1}{4}\log\sigma$. -/
def edmCNoise (σ : ℝ) : ℝ :=
  (1 / 4) * Real.log σ

theorem edmCNoise_def (σ : ℝ) :
    edmCNoise σ = (1 / 4) * Real.log σ :=
  rfl

/-- EDM loss weight
$\lambda(\sigma) = (\sigma^2 + \sigma_{\mathrm{data}}^2) / (\sigma \sigma_{\mathrm{data}})^2$. -/
def edmLambda (σ σ_data : ℝ) : ℝ :=
  (σ ^ 2 + σ_data ^ 2) / (σ * σ_data) ^ 2

theorem edmLambda_def (σ σ_data : ℝ) :
    edmLambda σ σ_data = (σ ^ 2 + σ_data ^ 2) / (σ * σ_data) ^ 2 :=
  rfl

/-- EDM preconditioned denoiser output
$D_\theta(u + \eta; \sigma) =
c_{\mathrm{skip}}(\sigma)(u + \eta) + c_{\mathrm{out}}(\sigma) F_\theta$. -/
def edmPreconditionedDenoiser (σ σ_data : ℝ) (u_noisy F_theta : E) : E :=
  edmCSkip σ σ_data • u_noisy + edmCOut σ σ_data • F_theta

theorem edmPreconditionedDenoiser_def (σ σ_data : ℝ) (u_noisy F_theta : E) :
    edmPreconditionedDenoiser σ σ_data u_noisy F_theta =
      edmCSkip σ σ_data • u_noisy + edmCOut σ σ_data • F_theta :=
  rfl

/-- EDM effective training target
$F_{\mathrm{target}}(u, \eta; \sigma) =
\frac{1}{c_{\mathrm{out}}(\sigma)}(u - c_{\mathrm{skip}}(\sigma)(u + \eta))$. -/
def edmEffectiveTarget (σ σ_data : ℝ) (u η : E) : E :=
  (edmCOut σ σ_data)⁻¹ • (u - edmCSkip σ σ_data • (u + η))

theorem edmEffectiveTarget_def (σ σ_data : ℝ) (u η : E) :
    edmEffectiveTarget σ σ_data u η =
      (edmCOut σ σ_data)⁻¹ • (u - edmCSkip σ σ_data • (u + η)) :=
  rfl

/-- Algebraic unit-variance identity for $c_{\mathrm{in}}(\sigma)$:
$c_{\mathrm{in}}(\sigma)^2 (\sigma^2 + \sigma_{\mathrm{data}}^2) = 1$. -/
theorem edmCIn_sq_mul_add_sq {σ σ_data : ℝ} (h : 0 < σ ^ 2 + σ_data ^ 2) :
    edmCIn σ σ_data ^ 2 * (σ ^ 2 + σ_data ^ 2) = 1 := by
  rw [edmCIn_def, div_pow, one_pow, Real.sq_sqrt h.le, one_div_mul_cancel h.ne']

/-- Algebraic variance decomposition identity for $c_{\mathrm{skip}}(\sigma)$ and
$c_{\mathrm{out}}(\sigma)$:
$c_{\mathrm{skip}}(\sigma)^2 (\sigma^2 + \sigma_{\mathrm{data}}^2) + c_{\mathrm{out}}(\sigma)^2 =
\sigma_{\mathrm{data}}^2$. -/
theorem edmCSkip_sq_mul_add_edmCOut_sq {σ σ_data : ℝ} (h : 0 < σ ^ 2 + σ_data ^ 2) :
    edmCSkip σ σ_data ^ 2 * (σ ^ 2 + σ_data ^ 2) + edmCOut σ σ_data ^ 2 = σ_data ^ 2 := by
  rw [edmCSkip_def, edmCOut_def, div_pow, div_pow, Real.sq_sqrt h.le]
  have hne : σ ^ 2 + σ_data ^ 2 ≠ 0 := h.ne'
  field_simp [hne]
  ring

/-- Target numerator variance identity:
$(1 - c_{\mathrm{skip}}(\sigma))^2 \sigma_{\mathrm{data}}^2 + c_{\mathrm{skip}}(\sigma)^2 \sigma^2 =
c_{\mathrm{out}}(\sigma)^2$. -/
theorem one_sub_edmCSkip_sq_add_edmCSkip_sq {σ σ_data : ℝ} (h : 0 < σ ^ 2 + σ_data ^ 2) :
    (1 - edmCSkip σ σ_data) ^ 2 * σ_data ^ 2 + edmCSkip σ σ_data ^ 2 * σ ^ 2 =
      edmCOut σ σ_data ^ 2 := by
  rw [edmCSkip_def, edmCOut_def, div_pow, div_pow, Real.sq_sqrt h.le]
  have hne : σ ^ 2 + σ_data ^ 2 ≠ 0 := h.ne'
  field_simp [hne]
  ring

/-- Weight normalization identity $\lambda(\sigma) = 1 / c_{\mathrm{out}}(\sigma)^2$. -/
theorem edmLambda_eq_inv_edmCOut_sq {σ σ_data : ℝ} (h : 0 ≤ σ ^ 2 + σ_data ^ 2) :
    edmLambda σ σ_data = 1 / edmCOut σ σ_data ^ 2 := by
  rw [edmLambda_def, edmCOut_def, div_pow, Real.sq_sqrt h, one_div_div]

theorem edmCOut_ne_zero {σ σ_data : ℝ} (hσ : σ ≠ 0) (hdata : σ_data ≠ 0) :
    edmCOut σ σ_data ≠ 0 := by
  have hpos : 0 < σ ^ 2 + σ_data ^ 2 := add_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hdata)
  rw [edmCOut_def]
  exact div_ne_zero (mul_ne_zero hσ hdata) (Real.sqrt_pos.mpr hpos).ne'

/-- Literal SI §1.3.2 (`06SL.tex` line 297) formula $c_{\mathrm{out}}^{\mathrm{lit}}(\sigma) =
\sigma \sqrt{\sigma^2 + \sigma_{\mathrm{data}}^2}$. -/
def edmCOutLit (σ σ_data : ℝ) : ℝ :=
  σ * √(σ ^ 2 + σ_data ^ 2)

/-- Literal SI §1.3.2 (`06SL.tex` line 299) formula $c_{\mathrm{skip}}^{\mathrm{lit}}(\sigma) =
\sigma_{\mathrm{data}} / (\sigma^2 + \sigma_{\mathrm{data}}^2)$. -/
def edmCSkipLit (σ σ_data : ℝ) : ℝ :=
  σ_data / (σ ^ 2 + σ_data ^ 2)

/-- **Erratum counterexample for the literal SI §1.3.2 EDM coefficients** (`06SL.tex` lines
295–300): at $(\sigma, \sigma_{\mathrm{data}}) = (1, 1/2)$, both the unit target-variance identity
and the EDM weight relation $\lambda(\sigma) = 1 / c_{\mathrm{out}}(\sigma)^2$ fail for
`edmCOutLit` and `edmCSkipLit`. -/
theorem edmLit_erratum_counterexample :
    (1 - edmCSkipLit 1 (1 / 2)) ^ 2 * (1 / 2) ^ 2 + edmCSkipLit 1 (1 / 2) ^ 2 * 1 ^ 2 ≠
      edmCOutLit 1 (1 / 2) ^ 2 ∧
      edmLambda 1 (1 / 2) ≠ 1 / edmCOutLit 1 (1 / 2) ^ 2 := by
  unfold edmCSkipLit edmCOutLit edmLambda
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  constructor <;> norm_num

/-- **EDM weighted loss identity**: for $\sigma \ne 0$ and $\sigma_{\mathrm{data}} \ne 0$,
$$\lambda(\sigma)
  \|c_{\mathrm{skip}}(\sigma)(u + \eta) + c_{\mathrm{out}}(\sigma) F_\theta - u\|^2 =
  \|F_\theta - F_{\mathrm{target}}(u, \eta; \sigma)\|^2.$$ -/
theorem edmLambda_mul_norm_preconditioned_sub_sq {σ σ_data : ℝ} (hσ : σ ≠ 0) (hdata : σ_data ≠ 0)
    (u η F_theta : E) :
    edmLambda σ σ_data * ‖edmPreconditionedDenoiser σ σ_data (u + η) F_theta - u‖ ^ 2 =
      ‖F_theta - edmEffectiveTarget σ σ_data u η‖ ^ 2 := by
  have hpos : 0 < σ ^ 2 + σ_data ^ 2 := add_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hdata)
  have hcout : edmCOut σ σ_data ≠ 0 := edmCOut_ne_zero hσ hdata
  rw [edmLambda_eq_inv_edmCOut_sq hpos.le, edmPreconditionedDenoiser_def, edmEffectiveTarget_def]
  have hvec : F_theta - (edmCOut σ σ_data)⁻¹ • (u - edmCSkip σ σ_data • (u + η)) =
      (edmCOut σ σ_data)⁻¹ •
        (edmCSkip σ σ_data • (u + η) + edmCOut σ σ_data • F_theta - u) := by
    rw [smul_sub, smul_sub, smul_add (edmCOut σ σ_data)⁻¹, smul_smul, smul_smul,
      inv_mul_cancel₀ hcout, one_smul]
    abel
  rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, one_div]

/-- **Unit variance of EDM preconditioned input**: if $\mathrm{Var}(u) = \sigma_{\mathrm{data}}^2$,
$\mathrm{Var}(\eta) = \sigma^2$, and $u, \eta$ are uncorrelated ($\mathbb{E}[\eta] = 0$,
$\mathbb{E}[\langle u - \mathbb{E}[u], \eta \rangle] = 0$), then the preconditioned input
$c_{\mathrm{in}}(\sigma)(u + \eta)$ has unit variance:
$$\mathbb{E}[\|c_{\mathrm{in}}(\sigma)(u + \eta) -
  c_{\mathrm{in}}(\sigma)\mathbb{E}[u]\|^2] = 1.$$ -/
theorem edmCIn_input_variance_eq_one {μ : Measure Ω} {u η : Ω → E} {σ σ_data : ℝ}
    (hpos : 0 < σ ^ 2 + σ_data ^ 2)
    (hu2 : Integrable (fun ω ↦ ‖u ω - ∫ ω', u ω' ∂μ‖ ^ 2) μ)
    (hη2 : Integrable (fun ω ↦ ‖η ω‖ ^ 2) μ)
    (hcross : Integrable (fun ω ↦ ⟪u ω - ∫ ω', u ω' ∂μ, η ω⟫) μ)
    (hvar_u : (∫ ω, ‖u ω - ∫ ω', u ω' ∂μ‖ ^ 2 ∂μ) = σ_data ^ 2)
    (hvar_η : (∫ ω, ‖η ω‖ ^ 2 ∂μ) = σ ^ 2)
    (huncorr : (∫ ω, ⟪u ω - ∫ ω', u ω' ∂μ, η ω⟫ ∂μ) = 0) :
    (∫ ω, ‖edmCIn σ σ_data • (u ω + η ω) - edmCIn σ σ_data • ∫ ω', u ω' ∂μ‖ ^ 2 ∂μ) = 1 := by
  let m : E := ∫ ω', u ω' ∂μ
  have hpt : ∀ ω, ‖edmCIn σ σ_data • (u ω + η ω) - edmCIn σ σ_data • m‖ ^ 2 =
      edmCIn σ σ_data ^ 2 *
        (‖u ω - m‖ ^ 2 + 2 * ⟪u ω - m, η ω⟫ + ‖η ω‖ ^ 2) := fun ω ↦ by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have : u ω + η ω - m = (u ω - m) + η ω := by abel
    rw [this, norm_add_sq_real]
  change (∫ ω, ‖edmCIn σ σ_data • (u ω + η ω) - edmCIn σ σ_data • m‖ ^ 2 ∂μ) = 1
  simp_rw [hpt]
  have hint1 : Integrable (fun ω ↦ ‖u ω - m‖ ^ 2 + 2 * ⟪u ω - m, η ω⟫) μ :=
    hu2.add (hcross.const_mul 2)
  rw [integral_const_mul, integral_add hint1 hη2,
    integral_add hu2 (hcross.const_mul 2), integral_const_mul, hvar_u, hvar_η, huncorr,
    mul_zero, add_zero, add_comm (σ_data ^ 2), edmCIn_sq_mul_add_sq hpos]

/-- **Unit variance of EDM effective target**: if $\mathrm{Var}(u) = \sigma_{\mathrm{data}}^2$,
$\mathrm{Var}(\eta) = \sigma^2$, and $u, \eta$ are uncorrelated ($\mathbb{E}[\eta] = 0$,
$\mathbb{E}[\langle u - \mathbb{E}[u], \eta \rangle] = 0$), then the centered effective target
$F_{\mathrm{target}}(u, \eta; \sigma)$ has unit variance for
$\sigma \ne 0, \sigma_{\mathrm{data}} \ne 0$:
$$\mathbb{E}[\|F_{\mathrm{target}}(u, \eta; \sigma) -
  F_{\mathrm{target}}(\mathbb{E}[u], 0; \sigma)\|^2] = 1.$$ -/
theorem edmEffectiveTarget_variance_eq_one {μ : Measure Ω} {u η : Ω → E} {σ σ_data : ℝ}
    (hσ : σ ≠ 0) (hdata : σ_data ≠ 0)
    (hu2 : Integrable (fun ω ↦ ‖u ω - ∫ ω', u ω' ∂μ‖ ^ 2) μ)
    (hη2 : Integrable (fun ω ↦ ‖η ω‖ ^ 2) μ)
    (hcross : Integrable (fun ω ↦ ⟪u ω - ∫ ω', u ω' ∂μ, η ω⟫) μ)
    (hvar_u : (∫ ω, ‖u ω - ∫ ω', u ω' ∂μ‖ ^ 2 ∂μ) = σ_data ^ 2)
    (hvar_η : (∫ ω, ‖η ω‖ ^ 2 ∂μ) = σ ^ 2)
    (huncorr : (∫ ω, ⟪u ω - ∫ ω', u ω' ∂μ, η ω⟫ ∂μ) = 0) :
    (∫ ω, ‖edmEffectiveTarget σ σ_data (u ω) (η ω) -
      edmEffectiveTarget σ σ_data (∫ ω', u ω' ∂μ) 0‖ ^ 2 ∂μ) = 1 := by
  let m : E := ∫ ω', u ω' ∂μ
  let cs : ℝ := edmCSkip σ σ_data
  let co : ℝ := edmCOut σ σ_data
  have hpos : 0 < σ ^ 2 + σ_data ^ 2 := add_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hdata)
  have hco : co ≠ 0 := edmCOut_ne_zero hσ hdata
  have hpt : ∀ ω, ‖edmEffectiveTarget σ σ_data (u ω) (η ω) -
      edmEffectiveTarget σ σ_data m 0‖ ^ 2 =
      (co ^ 2)⁻¹ * ((1 - cs) ^ 2 * ‖u ω - m‖ ^ 2 -
        2 * (1 - cs) * cs * ⟪u ω - m, η ω⟫ + cs ^ 2 * ‖η ω‖ ^ 2) := fun ω ↦ by
    have hdiff : edmEffectiveTarget σ σ_data (u ω) (η ω) - edmEffectiveTarget σ σ_data m 0 =
        co⁻¹ • ((1 - cs) • (u ω - m) - cs • η ω) := by
      dsimp only [edmEffectiveTarget, cs, co]
      rw [← smul_sub]
      congr 1
      rw [add_zero, sub_smul, one_smul, smul_sub, smul_add]
      abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, norm_sub_sq_real,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    ring
  change (∫ ω, ‖edmEffectiveTarget σ σ_data (u ω) (η ω) -
    edmEffectiveTarget σ σ_data m 0‖ ^ 2 ∂μ) = 1
  simp_rw [hpt]
  have hint1 : Integrable (fun ω ↦ (1 - cs) ^ 2 * ‖u ω - m‖ ^ 2 -
      2 * (1 - cs) * cs * ⟪u ω - m, η ω⟫) μ :=
    (hu2.const_mul _).sub (hcross.const_mul _)
  rw [integral_const_mul, integral_add hint1 (hη2.const_mul _),
    integral_sub (hu2.const_mul _) (hcross.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hvar_u, hvar_η, huncorr, mul_zero, sub_zero]
  dsimp only [cs, co]
  rw [one_sub_edmCSkip_sq_add_edmCSkip_sq hpos, inv_mul_cancel₀ (pow_ne_zero 2 hco)]

/-- **Variance expansion under additive perturbation** (`eq:square-loss` motivation): for a
random variable $u : \Omega \to E$ and a zero-mean perturbation $\psi : \Omega \to E$
($\mathbb{E}[\psi] = 0$),
$$\mathrm{Var}(u + \psi) = \mathbb{E}[\|u\|^2] + \mathbb{E}[\|\psi\|^2] +
  2\mathbb{E}[\langle u, \psi \rangle] - \|\mathbb{E}[u]\|^2,$$
and therefore $\mathrm{Var}(u + \psi) - \mathrm{Var}(u) =
\mathbb{E}[\|\psi\|^2] + 2\mathbb{E}[\langle u, \psi \rangle]$. -/
theorem variance_add_perturbation_sub_variance [CompleteSpace E] {μ : Measure Ω}
    {u ψ : Ω → E}
    (hu : Integrable u μ) (hψ : Integrable ψ μ)
    (hu2 : Integrable (fun ω ↦ ‖u ω - ∫ ω', u ω' ∂μ‖ ^ 2) μ)
    (hψ2 : Integrable (fun ω ↦ ‖ψ ω‖ ^ 2) μ)
    (hcross : Integrable (fun ω ↦ ⟪u ω, ψ ω⟫) μ)
    (hmean_ψ : ∫ ω, ψ ω ∂μ = 0) :
    ensembleVariance μ (fun ω ↦ u ω + ψ ω) - ensembleVariance μ u =
      (∫ ω, ‖ψ ω‖ ^ 2 ∂μ) + 2 * ∫ ω, ⟪u ω, ψ ω⟫ ∂μ := by
  let m : E := ∫ ω', u ω' ∂μ
  have hmean_add : (∫ ω', (u ω' + ψ ω') ∂μ) = m := by
    rw [integral_add hu hψ, hmean_ψ, add_zero]
  have hm_ψ : Integrable (fun ω ↦ ⟪m, ψ ω⟫) μ := (innerSL ℝ m).integrable_comp hψ
  have hm_ψ_zero : (∫ ω, ⟪m, ψ ω⟫ ∂μ) = 0 := by
    have hcomm := (innerSL ℝ m).integral_comp_comm hψ
    change (∫ ω, (innerSL ℝ m) (ψ ω) ∂μ) = 0
    rw [hcomm, hmean_ψ, map_zero]
  have hpt : ∀ ω, ‖(u ω + ψ ω) - m‖ ^ 2 =
      ‖u ω - m‖ ^ 2 + (‖ψ ω‖ ^ 2 + 2 * ⟪u ω, ψ ω⟫ - 2 * ⟪m, ψ ω⟫) := fun ω ↦ by
    have : (u ω + ψ ω) - m = (u ω - m) + ψ ω := by abel
    rw [this, norm_add_sq_real, inner_sub_left]
    ring
  rw [ensembleVariance_def, ensembleVariance_def, hmean_add]
  simp_rw [hpt]
  have hint_rhsa : Integrable (fun ω ↦ ‖ψ ω‖ ^ 2 + 2 * ⟪u ω, ψ ω⟫) μ :=
    hψ2.add (hcross.const_mul 2)
  have hint_rhs : Integrable (fun ω ↦ ‖ψ ω‖ ^ 2 + 2 * ⟪u ω, ψ ω⟫ - 2 * ⟪m, ψ ω⟫) μ :=
    hint_rhsa.sub (hm_ψ.const_mul 2)
  rw [integral_add hu2 hint_rhs, add_sub_cancel_left,
    integral_sub hint_rhsa (hm_ψ.const_mul 2),
    integral_add hψ2 (hcross.const_mul 2), integral_const_mul, integral_const_mul,
    hm_ψ_zero, mul_zero, sub_zero]

/-- **Variance-capturing squared-error decomposition bound**: for any vectors $u, D_\theta,
\mu_u, \mu_D \in E$,
$$\|u - D_\theta\|^2 \le 4 (\|u - \mu_u\|^2 + \|D_\theta - \mu_D\|^2) + 2 \|\mu_u - \mu_D\|^2.$$ -/
theorem norm_sub_sq_le_four_variance_add_two_mean_sub_sq (u D_theta mu_u mu_D : E) :
    ‖u - D_theta‖ ^ 2 ≤
      4 * (‖u - mu_u‖ ^ 2 + ‖D_theta - mu_D‖ ^ 2) + 2 * ‖mu_u - mu_D‖ ^ 2 := by
  have h1 : u - D_theta = ((u - mu_u) - (D_theta - mu_D)) + (mu_u - mu_D) := by abel
  have h2 : ∀ a b : E, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b ↦ by
    have hpar := norm_add_sq_real a b
    have hsub := norm_sub_sq_real a b
    have hnonneg : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
    linarith
  have h3 : ∀ a b : E, ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b ↦ by
    simpa [sub_eq_add_neg] using h2 a (-b)
  have step1 := h2 ((u - mu_u) - (D_theta - mu_D)) (mu_u - mu_D)
  have step2 := h3 (u - mu_u) (D_theta - mu_D)
  rw [h1]
  linarith

/-- **Variance-capturing squared-error bound under non-negative covariance**: whenever
$\langle u - \mu_u, D_\theta - \mu_D \rangle \ge 0$,
$$\|u - D_\theta\|^2 \le 2 (\|u - \mu_u\|^2 + \|D_\theta - \mu_D\|^2) + 2 \|\mu_u - \mu_D\|^2.$$ -/
theorem norm_sub_sq_le_two_variance_add_two_mean_sub_sq {u D_theta mu_u mu_D : E}
    (hcov : 0 ≤ ⟪u - mu_u, D_theta - mu_D⟫) :
    ‖u - D_theta‖ ^ 2 ≤
      2 * (‖u - mu_u‖ ^ 2 + ‖D_theta - mu_D‖ ^ 2) + 2 * ‖mu_u - mu_D‖ ^ 2 := by
  have h1 : u - D_theta = ((u - mu_u) - (D_theta - mu_D)) + (mu_u - mu_D) := by abel
  have h2 : ∀ a b : E, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b ↦ by
    have hpar := norm_add_sq_real a b
    have hsub := norm_sub_sq_real a b
    linarith [sq_nonneg ‖a - b‖]
  have step1 := h2 ((u - mu_u) - (D_theta - mu_D)) (mu_u - mu_D)
  have step2 := norm_sub_sq_real (u - mu_u) (D_theta - mu_D)
  rw [h1]
  linarith

end EDMPreconditioning

/-! ### 2. Evaluation Metrics (Mean, Standard Deviation, and CRPS Energy Score) -/

section EvaluationMetrics

variable {ι E : Type*} [NormedAddCommGroup E]

/-- $L^2$-norm error $e_\mu = \|\mu_{\mathrm{exact}} - \mu\|$ between the ground-truth mean and
the approximated mean. -/
def meanError (mu_exact mu : E) : ℝ :=
  ‖mu_exact - mu‖

theorem meanError_def (mu_exact mu : E) :
    meanError mu_exact mu = ‖mu_exact - mu‖ :=
  rfl

/-- Relative error $\|\mu_{\mathrm{exact}} - \mu\| / \|\mu_{\mathrm{exact}}\|$ of the mean. -/
def relMeanError (mu_exact mu : E) : ℝ :=
  ‖mu_exact - mu‖ / ‖mu_exact‖

theorem relMeanError_def (mu_exact mu : E) :
    relMeanError mu_exact mu = ‖mu_exact - mu‖ / ‖mu_exact‖ :=
  rfl

/-- Error $e_\sigma = \|\sigma_{\mathrm{exact}} - \sigma\|$ between the ground-truth standard
deviation and the approximated standard deviation. -/
def stdDevError (sigma_exact sigma : E) : ℝ :=
  ‖sigma_exact - sigma‖

theorem stdDevError_def (sigma_exact sigma : E) :
    stdDevError sigma_exact sigma = ‖sigma_exact - sigma‖ :=
  rfl

/-- Normalized relative error $\|\sigma_{\mathrm{exact}} - \sigma\| / \|\sigma_{\mathrm{exact}}\|$
of the standard deviation. -/
def relStdDevError (sigma_exact sigma : E) : ℝ :=
  ‖sigma_exact - sigma‖ / ‖sigma_exact‖

theorem relStdDevError_def (sigma_exact sigma : E) :
    relStdDevError sigma_exact sigma = ‖sigma_exact - sigma‖ / ‖sigma_exact‖ :=
  rfl

theorem meanError_nonneg (mu_exact mu : E) : 0 ≤ meanError mu_exact mu :=
  norm_nonneg _

theorem stdDevError_nonneg (sigma_exact sigma : E) : 0 ≤ stdDevError sigma_exact sigma :=
  norm_nonneg _

@[simp, grind =]
theorem meanError_self (mu : E) : meanError mu mu = 0 := by
  simp [meanError_def]

@[simp, grind =]
theorem stdDevError_self (sigma : E) : stdDevError sigma sigma = 0 := by
  simp [stdDevError_def]

/-- Continuous ranked probability score (CRPS energy score) of a forecast measure $P$ at an
observation $y \in E$:
$$\mathrm{CRPS}(P, y) = \mathbb{E}_{X \sim P}[\|X - y\|] -
  \frac{1}{2}\mathbb{E}_{X, X' \sim P}[\|X - X'\|].$$ -/
def crpsEnergyScore [MeasurableSpace E] (P : Measure E) (y : E) : ℝ :=
  (∫ x, ‖x - y‖ ∂P) - (1 / 2) * ∫ x, ∫ x', ‖x - x'‖ ∂P ∂P

theorem crpsEnergyScore_def [MeasurableSpace E] (P : Measure E) (y : E) :
    crpsEnergyScore P y = (∫ x, ‖x - y‖ ∂P) - (1 / 2) * ∫ x, ∫ x', ‖x - x'‖ ∂P ∂P :=
  rfl

/-- For a deterministic Dirac forecast $P = \delta_z$, the CRPS energy score reduces to the norm
error $\|z - y\|$. -/
@[simp, grind =]
theorem crpsEnergyScore_dirac [MeasurableSpace E] [OpensMeasurableSpace E] (z y : E) :
    crpsEnergyScore (Measure.dirac z) y = ‖z - y‖ := by
  have h1 : Continuous (fun x : E ↦ ‖x - y‖) := by fun_prop
  have h2 : ∀ x : E, Continuous (fun x' : E ↦ ‖x - x'‖) := fun x ↦ by fun_prop
  rw [crpsEnergyScore_def, integral_dirac' _ z h1.stronglyMeasurable]
  have hinner : (fun x : E ↦ ∫ x', ‖x - x'‖ ∂Measure.dirac z) = fun x : E ↦ ‖x - z‖ := by
    ext x
    exact integral_dirac' _ z (h2 x).stronglyMeasurable
  rw [hinner, integral_dirac' _ z (by fun_prop : Continuous fun x : E ↦ ‖x - z‖).stronglyMeasurable]
  simp

theorem crpsEnergyScore_dirac_nonneg [MeasurableSpace E] [OpensMeasurableSpace E] (z y : E) :
    0 ≤ crpsEnergyScore (Measure.dirac z) y := by
  rw [crpsEnergyScore_dirac]
  exact norm_nonneg _

/-- Finite-ensemble $L^1$ CRPS energy score:
$$\mathrm{CRPS}(U, y) = \frac{1}{|U|} \sum_{m \in U} \|u_m - y\| -
  \frac{1}{2|U|^2} \sum_{m \in U} \sum_{j \in U} \|u_m - u_j\|.$$ -/
def ensembleCRPS (s : Finset ι) (u : ι → E) (y : E) : ℝ :=
  (s.card : ℝ)⁻¹ * (∑ m ∈ s, ‖u m - y‖) -
    (2 * (s.card : ℝ) ^ 2)⁻¹ * ∑ m ∈ s, ∑ j ∈ s, ‖u m - u j‖

theorem ensembleCRPS_def (s : Finset ι) (u : ι → E) (y : E) :
    ensembleCRPS s u y =
      (s.card : ℝ)⁻¹ * (∑ m ∈ s, ‖u m - y‖) -
        (2 * (s.card : ℝ) ^ 2)⁻¹ * ∑ m ∈ s, ∑ j ∈ s, ‖u m - u j‖ :=
  rfl

/-- Finite-ensemble quadratic CRPS score (`eq:crps` in SI Section 1.5):
$$\mathrm{CRPS}_{\mathrm{quad}}(U, y) = \frac{1}{|U|} \sum_{m \in U} \|u_m - y\|^2 -
  \frac{1}{2|U|^2} \sum_{m \in U} \sum_{j \in U} \|u_m - u_j\|^2.$$ -/
def ensembleCRPSQuad (s : Finset ι) (u : ι → E) (y : E) : ℝ :=
  (s.card : ℝ)⁻¹ * (∑ m ∈ s, ‖u m - y‖ ^ 2) -
    (2 * (s.card : ℝ) ^ 2)⁻¹ * ∑ m ∈ s, ∑ j ∈ s, ‖u m - u j‖ ^ 2

theorem ensembleCRPSQuad_def (s : Finset ι) (u : ι → E) (y : E) :
    ensembleCRPSQuad s u y =
      (s.card : ℝ)⁻¹ * (∑ m ∈ s, ‖u m - y‖ ^ 2) -
        (2 * (s.card : ℝ) ^ 2)⁻¹ * ∑ m ∈ s, ∑ j ∈ s, ‖u m - u j‖ ^ 2 :=
  rfl

/-- For a two-member ensemble $\{u_1, u_2\}$, the $L^1$ CRPS score equals
$\frac{1}{2}(\|u_1 - y\| + \|u_2 - y\| - \|u_1 - u_2\|) \ge 0$ by the triangle inequality. -/
theorem ensembleCRPS_fin_two_nonneg (u : Fin 2 → E) (y : E) :
    0 ≤ ensembleCRPS Finset.univ u y := by
  rw [ensembleCRPS_def, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  simp only [Fin.sum_univ_two, sub_self, norm_zero, add_zero, zero_add]
  have htri : ‖u 0 - u 1‖ ≤ ‖u 0 - y‖ + ‖u 1 - y‖ := by
    have : u 0 - u 1 = (u 0 - y) - (u 1 - y) := by abel
    rw [this]
    exact norm_sub_le _ _
  have hsymm : ‖u 1 - u 0‖ = ‖u 0 - u 1‖ := norm_sub_rev (u 1) (u 0)
  norm_num at *
  linarith [norm_nonneg (u 0 - u 1)]

/-- In any real inner product space, the quadratic ensemble CRPS score (`eq:crps`) equals the
squared norm error $\|\bar{u} - y\|^2$ of the ensemble mean
$\bar{u} = \frac{1}{|s|}\sum_{m \in s} u_m$, and is therefore non-negative. -/
theorem ensembleCRPSQuad_eq_norm_mean_sub_sq [InnerProductSpace ℝ E] {s : Finset ι}
    (hs : s.Nonempty) (u : ι → E) (y : E) :
    ensembleCRPSQuad s u y = ‖(s.card : ℝ)⁻¹ • (∑ m ∈ s, u m) - y‖ ^ 2 := by
  let N : ℝ := (s.card : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr hs.card_pos
  have hN : N ≠ 0 := hN_pos.ne'
  let ubar : E := N⁻¹ • ∑ m ∈ s, u m
  have hsum_dev : ∑ m ∈ s, (u m - ubar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      show (s.card : ℝ) • ubar = ∑ m ∈ s, u m from smul_inv_smul₀ hN _, sub_self]
  have hinner_y : ∑ m ∈ s, ⟪u m - ubar, ubar - y⟫ = 0 := by
    rw [← sum_inner, hsum_dev, inner_zero_left]
  have hinner_pair : ∑ m ∈ s, ∑ j ∈ s, ⟪u m - ubar, u j - ubar⟫ = 0 := by
    have h1 : ∀ m ∈ s, ∑ j ∈ s, ⟪u m - ubar, u j - ubar⟫ = 0 := fun m _ ↦ by
      rw [← inner_sum, hsum_dev, inner_zero_right]
    rw [Finset.sum_congr rfl h1, Finset.sum_const_zero]
  have hsum1 : ∑ m ∈ s, ‖u m - y‖ ^ 2 =
      (∑ m ∈ s, ‖u m - ubar‖ ^ 2) + N * ‖ubar - y‖ ^ 2 := by
    have hpt : ∀ m ∈ s, ‖u m - y‖ ^ 2 =
        ‖u m - ubar‖ ^ 2 + 2 * ⟪u m - ubar, ubar - y⟫ + ‖ubar - y‖ ^ 2 := fun m _ ↦ by
      have : u m - y = (u m - ubar) + (ubar - y) := by abel
      rw [this, norm_add_sq_real]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hinner_y, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ m ∈ s, ∑ j ∈ s, ‖u m - u j‖ ^ 2 =
      2 * N * ∑ m ∈ s, ‖u m - ubar‖ ^ 2 := by
    have hpt : ∀ m ∈ s, ∀ j ∈ s, ‖u m - u j‖ ^ 2 =
        ‖u m - ubar‖ ^ 2 - 2 * ⟪u m - ubar, u j - ubar⟫ + ‖u j - ubar‖ ^ 2 :=
      fun m _ j _ ↦ by
        have : u m - u j = (u m - ubar) - (u j - ubar) := by abel
        rw [this, norm_sub_sq_real]
    have hrow : ∀ m ∈ s, ∑ j ∈ s, ‖u m - u j‖ ^ 2 =
        N * ‖u m - ubar‖ ^ 2 - 2 * (∑ j ∈ s, ⟪u m - ubar, u j - ubar⟫) +
          ∑ j ∈ s, ‖u j - ubar‖ ^ 2 := fun m hm ↦ by
      rw [Finset.sum_congr rfl (hpt m hm), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hinner_pair, mul_zero, sub_zero,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [ensembleCRPSQuad_def]
  change N⁻¹ * (∑ m ∈ s, ‖u m - y‖ ^ 2) -
      (2 * N ^ 2)⁻¹ * (∑ m ∈ s, ∑ j ∈ s, ‖u m - u j‖ ^ 2) = ‖ubar - y‖ ^ 2
  rw [hsum1, hsum2]
  field_simp [hN]
  ring

theorem ensembleCRPSQuad_nonneg [InnerProductSpace ℝ E] {s : Finset ι} (hs : s.Nonempty)
    (u : ι → E) (y : E) :
    0 ≤ ensembleCRPSQuad s u y := by
  rw [ensembleCRPSQuad_eq_norm_mean_sub_sq hs]
  exact sq_nonneg _

/-- **Spread-insensitivity of the literal quadratic CRPS (`eq:crps`)**: the bimodal two-member
ensemble $\{-1, 1\}$ and the collapsed zero-variance ensemble $\{0, 0\}$ yield identical values
of `ensembleCRPSQuad` at every observation $y \in \mathbb{R}$, whereas the standard $L^1$ CRPS
energy score (`ensembleCRPS`) strictly prefers $\{-1, 1\}$ over $\{0, 0\}$ in expectation under
$Y \sim \frac{1}{2}(\delta_{-1} + \delta_1)$. -/
theorem ensembleCRPSQuad_spread_insensitivity_counterexample :
    let uSpread : Fin 2 → ℝ := ![(-1 : ℝ), 1]
    let uZero : Fin 2 → ℝ := ![0, 0]
    (∀ y : ℝ, ensembleCRPSQuad Finset.univ uSpread y = ensembleCRPSQuad Finset.univ uZero y) ∧
      ((1 / 2 : ℝ) * ensembleCRPS Finset.univ uSpread (-1) +
          (1 / 2 : ℝ) * ensembleCRPS Finset.univ uSpread 1 <
        (1 / 2 : ℝ) * ensembleCRPS Finset.univ uZero (-1) +
          (1 / 2 : ℝ) * ensembleCRPS Finset.univ uZero 1) := by
  intro uSpread uZero
  refine ⟨fun y ↦ ?_, ?_⟩
  · rw [ensembleCRPSQuad_eq_norm_mean_sub_sq Finset.univ_nonempty,
      ensembleCRPSQuad_eq_norm_mean_sub_sq Finset.univ_nonempty]
    simp [uSpread, uZero, Fin.sum_univ_two]
  · simp [ensembleCRPS_def, uSpread, uZero, Fin.sum_univ_two]
    norm_num

end EvaluationMetrics

end Papers.arxiv_2409_18359

end
