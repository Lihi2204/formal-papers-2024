module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajakta Bedekar, Rayanne A. Luke, Anthony
   J. Kearsley, "Prevalence estimation methods for time-dependent antibody kinetics of infected
   and vaccinated individuals: a graph-theoretic approach", arXiv:2404.09059 (v1),
   https://arxiv.org/abs/2404.09059. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2404_09059.Defs
public import Papers.arxiv_2404_09059.ProbabilityModel
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# SARS-CoV-2 Gamma Antibody Kinetics Model, Incidence Benchmark, and Overlap Metric

Formalization of Section 5 (`sec:example`, Eqs. (49)--(57), including `eq:vax_model`) and
Section 6.1 (`sec:disc_prev_est`, Eq. (58) and Footnote 2) of `arXiv:2404.09059v1`:

- Time-varying Gamma personal-timeline antibody response densities $N(r)$, $R(r, t)$, $W(r, t)$
  with shape parameter $\alpha_c(t) = \frac{\theta_{1,c} t}{1 + \theta_{2,c} t^2} + \alpha_n$
  and scale parameter $\beta_n$, proving `IsValidKineticsModel` for both the primary synthetic
  SARS-CoV-2 parameter set ($\alpha_n = 15.1$) and the separated parameter set ($\alpha_n = 17.6$).
- The discrete-time sinusoidal infection incidence $f_I(t)$ and constant vaccination incidence
  $f_V(t)$ benchmark (`IsValidIncidence`), proving joint non-vacuity of the model assumptions.
- Counterexample to the misprinted naive prevalence formula in Eq. (57) (where $0.08$ appears
  in place of $0.98 = 1 - 0.01 - 0.01$, giving $0.08 \ne 0.98$ at $t = 0$ and a negative value at
  $t = 10$).
- The Weitzman overlap coefficient $\mathrm{OVL}(P_1, P_2) = \int \min\{P_1(x), P_2(x)\}\,d\mu(x)$
  and its relation $\mathrm{OVL}(P_1, P_2) = 1 - \frac{1}{2}\int |P_1 - P_2|\,d\mu$ for
  normalized densities.

## Main declarations

- `Papers.«arxiv-2404.09059».gammaShapeTime`,
  `Papers.«arxiv-2404.09059».gammaNaivePDF`,
  `Papers.«arxiv-2404.09059».gammaResponsePDF`: Gamma personal-timeline shape and densities.
- `Papers.«arxiv-2404.09059».isValidKineticsModel_gamma`: verification that the Gamma
  personal-timeline model satisfies `IsValidKineticsModel`.
- `Papers.«arxiv-2404.09059».sarsCov2InfectedIncidence`,
  `Papers.«arxiv-2404.09059».sarsCov2VaccinatedIncidence`,
  `Papers.«arxiv-2404.09059».isValidIncidence_sarsCov2`: synthetic SARS-CoV-2 incidence benchmark.
- `Papers.«arxiv-2404.09059».errata_eq57_printed_naive_prevalence_ne`,
  `Papers.«arxiv-2404.09059».errata_eq57_printed_naive_prevalence_neg_at_ten`: counterexample to
  the misprinted constant $0.08$ in Eq. (57).
- `Papers.«arxiv-2404.09059».weitzmanOverlap`,
  `Papers.«arxiv-2404.09059».weitzmanOverlap_eq_one_sub_half_l1`: Weitzman overlap coefficient.

## Source correspondence

- `main.tex`, Section 5 (`sec:example`, lines 608--697, Eqs. (49)--(57)) and
  Section 6.1 (`sec:disc_prev_est`, lines 704--748, Eq. (58)).
- Note on Section 5.1, Eq. (57) (line 682): $q_N(t) = 1 - q_V(t) - q_I(t)$
  is printed with leading constant $0.08$ instead of $0.98$. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_09059

open MeasureTheory Finset Filter Topology
open scoped ENNReal

/-! ### Gamma personal-timeline antibody kinetics model -/

/-- Time-dependent Gamma shape parameter
$\alpha_c(t) = \frac{\theta_{1,c} t}{1 + \theta_{2,c} t^2} + \alpha_n$
(Eq. (51) of `arXiv:2404.09059v1`). -/
noncomputable def gammaShapeTime (αₙ θ₁ θ₂ : ℝ) (t : ℕ) : ℝ :=
  θ₁ * (t : ℝ) / (1 + θ₂ * (t : ℝ) ^ 2) + αₙ

/-- Unfolding identity for `gammaShapeTime`. -/
theorem gammaShapeTime_def (αₙ θ₁ θ₂ : ℝ) (t : ℕ) :
    gammaShapeTime αₙ θ₁ θ₂ t = θ₁ * (t : ℝ) / (1 + θ₂ * (t : ℝ) ^ 2) + αₙ := by
  unfold gammaShapeTime; rfl

/-- At $t = 0$, the time-dependent Gamma shape equals $\alpha_n$. -/
@[simp]
theorem gammaShapeTime_zero (αₙ θ₁ θ₂ : ℝ) :
    gammaShapeTime αₙ θ₁ θ₂ 0 = αₙ := by
  simp [gammaShapeTime_def]

/-- Positivity of `gammaShapeTime` when $\alpha_n > 0$ and $\theta_1, \theta_2 \ge 0$. -/
theorem gammaShapeTime_pos {αₙ θ₁ θ₂ : ℝ} (hα : 0 < αₙ) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (t : ℕ) :
    0 < gammaShapeTime αₙ θ₁ θ₂ t := by
  rw [gammaShapeTime_def]
  have hfrac : 0 ≤ θ₁ * (t : ℝ) / (1 + θ₂ * (t : ℝ) ^ 2) := by positivity
  linarith

/-- Strict lower bound `1 < gammaShapeTime` when $\alpha_n > 1$ and $\theta_1, \theta_2 \ge 0$. -/
theorem one_lt_gammaShapeTime {αₙ θ₁ θ₂ : ℝ} (hα : 1 < αₙ) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (t : ℕ) :
    1 < gammaShapeTime αₙ θ₁ θ₂ t := by
  rw [gammaShapeTime_def]
  have hfrac : 0 ≤ θ₁ * (t : ℝ) / (1 + θ₂ * (t : ℝ) ^ 2) := by positivity
  linarith

/-- Asymptotic convergence $\alpha_c(t) \to \alpha_n$ as $t \to \infty$ when $\theta_2 > 0$. -/
theorem tendsto_gammaShapeTime (αₙ θ₁ : ℝ) {θ₂ : ℝ} (hθ₂ : 0 < θ₂) :
    Tendsto (gammaShapeTime αₙ θ₁ θ₂) atTop (nhds αₙ) := by
  have hbound : Tendsto (fun t : ℕ ↦ (|θ₁| / θ₂) * (t : ℝ)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (|θ₁| / θ₂)
  have hbound_neg : Tendsto (fun t : ℕ ↦ -((|θ₁| / θ₂) * (t : ℝ)⁻¹)) atTop (nhds 0) := by
    simpa using hbound.neg
  have hfrac : Tendsto (fun t : ℕ ↦ θ₁ * (t : ℝ) / (1 + θ₂ * (t : ℝ) ^ 2)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbound_neg hbound ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_pos : 0 < 1 + θ₂ * (t : ℝ) ^ 2 := by positivity
      rw [← div_eq_mul_inv, ← neg_div, div_le_div_iff₀ ht_pos hden_pos]
      have h1 : -(|θ₁| / θ₂) * (1 + θ₂ * (t : ℝ) ^ 2) = -(|θ₁| / θ₂) - |θ₁| * (t : ℝ) ^ 2 := by
        field_simp
        ring
      have h2 : -|θ₁| ≤ θ₁ := neg_abs_le θ₁
      have h3 : 0 ≤ |θ₁| / θ₂ := by positivity
      nlinarith [sq_nonneg (t : ℝ)]
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_pos : 0 < 1 + θ₂ * (t : ℝ) ^ 2 := by positivity
      rw [← div_eq_mul_inv, div_le_div_iff₀ hden_pos ht_pos]
      have h1 : (|θ₁| / θ₂) * (1 + θ₂ * (t : ℝ) ^ 2) = |θ₁| / θ₂ + |θ₁| * (t : ℝ) ^ 2 := by
        field_simp
      have h2 : θ₁ ≤ |θ₁| := le_abs_self θ₁
      have h3 : 0 ≤ |θ₁| / θ₂ := by positivity
      nlinarith [sq_nonneg (t : ℝ)]
  have heq : gammaShapeTime αₙ θ₁ θ₂ =
      fun t : ℕ ↦ θ₁ * (t : ℝ) / (1 + θ₂ * (t : ℝ) ^ 2) + αₙ :=
    funext (gammaShapeTime_def αₙ θ₁ θ₂)
  rw [heq]
  simpa using hfrac.add_const αₙ

/-- Naive population Gamma density $N(r) = \frac{1}{\Gamma(\alpha_n) \beta_n^{\alpha_n}}
r^{\alpha_n - 1} e^{-r / \beta_n}$ with shape $\alpha_n$ and scale $\beta_n$
(Eq. (50) of `arXiv:2404.09059v1`). -/
noncomputable def gammaNaivePDF (αₙ βₙ r : ℝ) : ℝ :=
  ProbabilityTheory.gammaPDFReal αₙ (1 / βₙ) r

/-- Unfolding identity for `gammaNaivePDF`. -/
theorem gammaNaivePDF_def (αₙ βₙ r : ℝ) :
    gammaNaivePDF αₙ βₙ r = ProbabilityTheory.gammaPDFReal αₙ (1 / βₙ) r := by
  unfold gammaNaivePDF; rfl

/-- Personal-timeline Gamma density $R(r, t)$ or $W(r, t)$ with time-varying shape
$\alpha_c(t)$ and scale $\beta_n$ (Eq. `eq:vax_model` of `arXiv:2404.09059v1`). -/
noncomputable def gammaResponsePDF (αₙ βₙ θ₁ θ₂ r : ℝ) (t : ℕ) : ℝ :=
  ProbabilityTheory.gammaPDFReal (gammaShapeTime αₙ θ₁ θ₂ t) (1 / βₙ) r

/-- Unfolding identity for `gammaResponsePDF`. -/
theorem gammaResponsePDF_def (αₙ βₙ θ₁ θ₂ r : ℝ) (t : ℕ) :
    gammaResponsePDF αₙ βₙ θ₁ θ₂ r t =
      ProbabilityTheory.gammaPDFReal (gammaShapeTime αₙ θ₁ θ₂ t) (1 / βₙ) r := by
  unfold gammaResponsePDF; rfl

/-- At $t = 0$, the personal-timeline Gamma density equals the naive Gamma density $N(r)$. -/
@[simp]
theorem gammaResponsePDF_zero (αₙ βₙ θ₁ θ₂ r : ℝ) :
    gammaResponsePDF αₙ βₙ θ₁ θ₂ r 0 = gammaNaivePDF αₙ βₙ r := by
  simp [gammaResponsePDF_def, gammaNaivePDF_def]

/-- Pointwise asymptotic convergence $R(r, t) \to N(r)$ as $t \to \infty$ for $\alpha_n > 1$,
$\beta_n > 0$, $\theta_1 \ge 0$, $\theta_2 > 0$. -/
theorem tendsto_gammaResponsePDF {αₙ βₙ θ₁ θ₂ : ℝ} (hα : 1 < αₙ) (hβ : 0 < βₙ)
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 < θ₂) (r : ℝ) :
    Tendsto (fun t ↦ gammaResponsePDF αₙ βₙ θ₁ θ₂ r t) atTop (nhds (gammaNaivePDF αₙ βₙ r)) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hnot : ¬ (0 ≤ r) := not_le.mpr hr
    simp [gammaResponsePDF_def, gammaNaivePDF_def, ProbabilityTheory.gammaPDFReal, hnot]
  · have hnaive : gammaNaivePDF αₙ βₙ 0 = 0 := by
      have hne : αₙ - 1 ≠ 0 := by linarith
      simp [gammaNaivePDF_def, ProbabilityTheory.gammaPDFReal, Real.zero_rpow hne]
    have hresp : ∀ t : ℕ, gammaResponsePDF αₙ βₙ θ₁ θ₂ 0 t = 0 := fun t ↦ by
      have h1 : 1 < gammaShapeTime αₙ θ₁ θ₂ t := one_lt_gammaShapeTime hα hθ₁ hθ₂.le t
      have hne : gammaShapeTime αₙ θ₁ θ₂ t - 1 ≠ 0 := by linarith
      simp [gammaResponsePDF_def, ProbabilityTheory.gammaPDFReal, Real.zero_rpow hne]
    simp [hnaive, hresp]
  · have hrate_ne : (1 / βₙ) ≠ 0 := by positivity
    have hα_pos : 0 < αₙ := by linarith
    have hGamma_cont : ContinuousAt Real.Gamma αₙ :=
      (Real.differentiableAt_Gamma fun m ↦ by
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith).continuousAt
    have hpow_rate : ContinuousAt (fun a : ℝ ↦ (1 / βₙ) ^ a) αₙ :=
      Real.continuousAt_const_rpow hrate_ne
    have hpow_r : ContinuousAt (fun a : ℝ ↦ r ^ (a - 1)) αₙ :=
      (Real.continuousAt_const_rpow hr.ne').comp (continuous_id.sub continuous_const).continuousAt
    have hcont : ContinuousAt
        (fun a : ℝ ↦ (1 / βₙ) ^ a / Real.Gamma a * r ^ (a - 1) * Real.exp (-((1 / βₙ) * r))) αₙ :=
      ((hpow_rate.div hGamma_cont (Real.Gamma_pos_of_pos hα_pos).ne').mul hpow_r).mul
        continuousAt_const
    have hlim := hcont.tendsto.comp (tendsto_gammaShapeTime αₙ θ₁ hθ₂)
    simpa [gammaResponsePDF_def, gammaNaivePDF_def, ProbabilityTheory.gammaPDFReal, hr.le,
      Function.comp_def] using hlim

/-- Bochner integrability of `ProbabilityTheory.gammaPDFReal a rate` on `ℝ` for `a > 0`,
`rate > 0`. -/
theorem integrable_gammaPDFReal {a rate : ℝ} (ha : 0 < a) (hr : 0 < rate) :
    Integrable (ProbabilityTheory.gammaPDFReal a rate) volume := by
  refine ⟨(ProbabilityTheory.measurable_gammaPDFReal a rate).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : (fun x ↦ ‖ProbabilityTheory.gammaPDFReal a rate x‖ₑ) =
      ProbabilityTheory.gammaPDF a rate := by
    ext x
    rw [Real.eNorm_eq_ofReal (ProbabilityTheory.gammaPDFReal_nonneg ha hr x)]
    rfl
  rw [hcongr, ProbabilityTheory.lintegral_gammaPDF_eq_one ha hr]
  exact ENNReal.one_lt_top

/-- Unit integral $\int_{-\infty}^{\infty} \mathrm{gammaPDFReal}(a, \mathrm{rate}, r)\,dr = 1$
for $a > 0$ and $\mathrm{rate} > 0$. -/
theorem integral_gammaPDFReal_eq_one {a rate : ℝ} (ha : 0 < a) (hr : 0 < rate) :
    ∫ r, ProbabilityTheory.gammaPDFReal a rate r = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (ProbabilityTheory.gammaPDFReal_nonneg ha hr))
    (ProbabilityTheory.measurable_gammaPDFReal a rate).aestronglyMeasurable]
  have hpdf : (fun x ↦ ENNReal.ofReal (ProbabilityTheory.gammaPDFReal a rate x)) =
      ProbabilityTheory.gammaPDF a rate := rfl
  rw [hpdf, ProbabilityTheory.lintegral_gammaPDF_eq_one ha hr, ENNReal.toReal_one]

/-- Integrability of `gammaNaivePDF αₙ βₙ` for $\alpha_n > 0$ and $\beta_n > 0$. -/
theorem integrable_gammaNaivePDF {αₙ βₙ : ℝ} (hα : 0 < αₙ) (hβ : 0 < βₙ) :
    Integrable (gammaNaivePDF αₙ βₙ) volume :=
  integrable_gammaPDFReal hα (by positivity)

/-- Integrability of `fun r ↦ gammaResponsePDF αₙ βₙ θ₁ θ₂ r t` for $\alpha_n > 0$, $\beta_n > 0$,
and $\theta_1, \theta_2 \ge 0$. -/
theorem integrable_gammaResponsePDF {αₙ βₙ θ₁ θ₂ : ℝ} (hα : 0 < αₙ) (hβ : 0 < βₙ)
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (t : ℕ) :
    Integrable (fun r ↦ gammaResponsePDF αₙ βₙ θ₁ θ₂ r t) volume :=
  integrable_gammaPDFReal (gammaShapeTime_pos hα hθ₁ hθ₂ t) (by positivity)

/-- Verification that the Gamma personal-timeline antibody kinetics model satisfies all hypotheses
of `IsValidKineticsModel` with respect to Lebesgue measure on `ℝ` whenever $\alpha_n > 1$,
$\beta_n > 0$, $\theta_{1,i}, \theta_{1,v} \ge 0$, and $\theta_{2,i}, \theta_{2,v} > 0$. -/
theorem isValidKineticsModel_gamma {αₙ βₙ θ₁ᵢ θ₂ᵢ θ₁ᵥ θ₂ᵥ : ℝ}
    (hα : 1 < αₙ) (hβ : 0 < βₙ)
    (hθ₁ᵢ : 0 ≤ θ₁ᵢ) (hθ₂ᵢ : 0 < θ₂ᵢ)
    (hθ₁ᵥ : 0 ≤ θ₁ᵥ) (hθ₂ᵥ : 0 < θ₂ᵥ) :
    IsValidKineticsModel volume
      (gammaNaivePDF αₙ βₙ)
      (gammaResponsePDF αₙ βₙ θ₁ᵢ θ₂ᵢ)
      (gammaResponsePDF αₙ βₙ θ₁ᵥ θ₂ᵥ) where
  N_measurable := ProbabilityTheory.measurable_gammaPDFReal αₙ (1 / βₙ)
  N_nonneg := ProbabilityTheory.gammaPDFReal_nonneg (by linarith) (by positivity)
  N_integral := integral_gammaPDFReal_eq_one (by linarith) (by positivity)
  R_measurable t := ProbabilityTheory.measurable_gammaPDFReal (gammaShapeTime αₙ θ₁ᵢ θ₂ᵢ t) (1 / βₙ)
  R_nonneg r t := ProbabilityTheory.gammaPDFReal_nonneg
    (gammaShapeTime_pos (by linarith) hθ₁ᵢ hθ₂ᵢ.le t) (by positivity) r
  R_integral t := integral_gammaPDFReal_eq_one
    (gammaShapeTime_pos (by linarith) hθ₁ᵢ hθ₂ᵢ.le t) (by positivity)
  W_measurable t := ProbabilityTheory.measurable_gammaPDFReal (gammaShapeTime αₙ θ₁ᵥ θ₂ᵥ t) (1 / βₙ)
  W_nonneg r t := ProbabilityTheory.gammaPDFReal_nonneg
    (gammaShapeTime_pos (by linarith) hθ₁ᵥ hθ₂ᵥ.le t) (by positivity) r
  W_integral t := integral_gammaPDFReal_eq_one
    (gammaShapeTime_pos (by linarith) hθ₁ᵥ hθ₂ᵥ.le t) (by positivity)
  R_zero r := gammaResponsePDF_zero αₙ βₙ θ₁ᵢ θ₂ᵢ r
  W_zero r := gammaResponsePDF_zero αₙ βₙ θ₁ᵥ θ₂ᵥ r
  R_tendsto := tendsto_gammaResponsePDF hα hβ hθ₁ᵢ hθ₂ᵢ
  W_tendsto := tendsto_gammaResponsePDF hα hβ hθ₁ᵥ hθ₂ᵥ

/-- Validity of the primary synthetic SARS-CoV-2 Gamma kinetics parameters
($\alpha_n = 15.1, \beta_n = 0.184, \theta_{1,i} = 1.56, \theta_{2,i} = 5.1 \times 10^{-4},
\theta_{1,v} = 1.74, \theta_{2,v} = 2.8 \times 10^{-4}$) in Section 5 of `arXiv:2404.09059v1`. -/
theorem isValidKineticsModel_sarsCov2_overlapping :
    IsValidKineticsModel volume
      (gammaNaivePDF 15.1 0.184)
      (gammaResponsePDF 15.1 0.184 1.56 (5.1e-4))
      (gammaResponsePDF 15.1 0.184 1.74 (2.8e-4)) :=
  isValidKineticsModel_gamma (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Validity of the artificially separated SARS-CoV-2 Gamma kinetics parameters
($\alpha_n = 17.6, \beta_n = 0.123, \theta_{1,i} = 2.23, \theta_{2,i} = 5.3 \times 10^{-4},
\theta_{1,v} = 4.23, \theta_{2,v} = 5.3 \times 10^{-4}$) in Section 6.1 Footnote 2 of
`arXiv:2404.09059v1`. -/
theorem isValidKineticsModel_sarsCov2_separated :
    IsValidKineticsModel volume
      (gammaNaivePDF 17.6 0.123)
      (gammaResponsePDF 17.6 0.123 2.23 (5.3e-4))
      (gammaResponsePDF 17.6 0.123 4.23 (5.3e-4)) :=
  isValidKineticsModel_gamma (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-! ### Synthetic SARS-CoV-2 incidence benchmark and Eq. (57) note -/

/-- Synthetic SARS-CoV-2 infected incidence $f_I(0) = 0.01$ and
$f_I(t) = 0.01 \sin(\pi t / 10)$ for $t \in \{1, \dots, 10\}$
(Eq. (53) of `arXiv:2404.09059v1`). -/
noncomputable def sarsCov2InfectedIncidence (t : ℕ) : ℝ :=
  if t = 0 then 0.01
  else if t ≤ 10 then 0.01 * Real.sin (Real.pi * (t : ℝ) / 10)
  else 0

/-- Synthetic SARS-CoV-2 constant vaccination incidence $f_V(t) = 0.01$ for $t \in \{0, \dots, 10\}$
(Eq. (55) of `arXiv:2404.09059v1`). -/
def sarsCov2VaccinatedIncidence (t : ℕ) : ℝ :=
  if t ≤ 10 then 0.01 else 0

/-- Unfolding identity for `sarsCov2InfectedIncidence`. -/
theorem sarsCov2InfectedIncidence_def (t : ℕ) :
    sarsCov2InfectedIncidence t =
      if t = 0 then 0.01
      else if t ≤ 10 then 0.01 * Real.sin (Real.pi * (t : ℝ) / 10)
      else 0 := by
  unfold sarsCov2InfectedIncidence; rfl

/-- Unfolding identity for `sarsCov2VaccinatedIncidence`. -/
theorem sarsCov2VaccinatedIncidence_def (t : ℕ) :
    sarsCov2VaccinatedIncidence t = if t ≤ 10 then 0.01 else 0 := by
  unfold sarsCov2VaccinatedIncidence; rfl

/-- Nonnegativity of `sarsCov2InfectedIncidence` at every time step $t \in \mathbb{N}$. -/
theorem sarsCov2InfectedIncidence_nonneg (t : ℕ) : 0 ≤ sarsCov2InfectedIncidence t := by
  rw [sarsCov2InfectedIncidence_def]
  split_ifs with ht0 ht10
  · norm_num
  · refine mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
    · positivity
    · have ht_le : (t : ℝ) ≤ 10 := Nat.cast_le.mpr ht10
      nlinarith [Real.pi_pos]
  · norm_num

/-- Upper bound `sarsCov2InfectedIncidence t ≤ 0.01` at every time step $t \in \mathbb{N}$. -/
theorem sarsCov2InfectedIncidence_le (t : ℕ) : sarsCov2InfectedIncidence t ≤ 0.01 := by
  rw [sarsCov2InfectedIncidence_def]
  split_ifs with ht0 ht10
  · norm_num
  · nlinarith [Real.sin_le_one (Real.pi * (t : ℝ) / 10)]
  · norm_num

/-- Nonnegativity of `sarsCov2VaccinatedIncidence` at every time step $t \in \mathbb{N}$. -/
theorem sarsCov2VaccinatedIncidence_nonneg (t : ℕ) : 0 ≤ sarsCov2VaccinatedIncidence t := by
  rw [sarsCov2VaccinatedIncidence_def]
  split_ifs <;> norm_num

/-- Upper bound `sarsCov2VaccinatedIncidence t ≤ 0.01` at every time step $t \in \mathbb{N}$. -/
theorem sarsCov2VaccinatedIncidence_le (t : ℕ) : sarsCov2VaccinatedIncidence t ≤ 0.01 := by
  rw [sarsCov2VaccinatedIncidence_def]
  split_ifs <;> norm_num

/-- Cumulative infected prevalence bound `qI sarsCov2InfectedIncidence T ≤ 0.11` for all $T$. -/
theorem qI_sarsCov2_le (T : ℕ) : qI sarsCov2InfectedIncidence T ≤ 0.11 := by
  rw [qI_def]
  have hsub : ∑ t ∈ range (T + 1), sarsCov2InfectedIncidence t ≤
      ∑ t ∈ range 11, sarsCov2InfectedIncidence t := by
    rcases le_or_gt (T + 1) 11 with hle | hgt
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hle)
        fun t _ _ ↦ sarsCov2InfectedIncidence_nonneg t
    · have heq : ∑ t ∈ range (T + 1), sarsCov2InfectedIncidence t =
          ∑ t ∈ range 11, sarsCov2InfectedIncidence t := by
        symm
        refine sum_subset (range_mono (Nat.le_of_lt hgt)) fun t _ ht11 ↦ ?_
        have ht10 : ¬ (t ≤ 10) := by
          rw [mem_range] at ht11
          omega
        simp [sarsCov2InfectedIncidence_def, ht10, show t ≠ 0 by omega]
      exact heq.le
  have h11 : ∑ t ∈ range 11, sarsCov2InfectedIncidence t ≤ ∑ _ ∈ range 11, (0.01 : ℝ) :=
    sum_le_sum fun t _ ↦ sarsCov2InfectedIncidence_le t
  norm_num at h11
  linarith

/-- Cumulative vaccinated prevalence bound `qV sarsCov2VaccinatedIncidence T ≤ 0.11` for all $T$. -/
theorem qV_sarsCov2_le (T : ℕ) : qV sarsCov2VaccinatedIncidence T ≤ 0.11 := by
  rw [qV_def]
  have hsub : ∑ t ∈ range (T + 1), sarsCov2VaccinatedIncidence t ≤
      ∑ t ∈ range 11, sarsCov2VaccinatedIncidence t := by
    rcases le_or_gt (T + 1) 11 with hle | hgt
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hle)
        fun t _ _ ↦ sarsCov2VaccinatedIncidence_nonneg t
    · have heq : ∑ t ∈ range (T + 1), sarsCov2VaccinatedIncidence t =
          ∑ t ∈ range 11, sarsCov2VaccinatedIncidence t := by
        symm
        refine sum_subset (range_mono (Nat.le_of_lt hgt)) fun t _ ht11 ↦ ?_
        have ht10 : ¬ (t ≤ 10) := by
          rw [mem_range] at ht11
          omega
        simp [sarsCov2VaccinatedIncidence_def, ht10]
      exact heq.le
  have h11 : ∑ t ∈ range 11, sarsCov2VaccinatedIncidence t ≤ ∑ _ ∈ range 11, (0.01 : ℝ) :=
    sum_le_sum fun t _ ↦ sarsCov2VaccinatedIncidence_le t
  norm_num at h11
  linarith

/-- Joint non-vacuity witness: the synthetic SARS-CoV-2 infection and vaccination incidences
satisfy `IsValidIncidence`. -/
theorem isValidIncidence_sarsCov2 :
    IsValidIncidence sarsCov2InfectedIncidence sarsCov2VaccinatedIncidence where
  fI_nonneg := sarsCov2InfectedIncidence_nonneg
  fV_nonneg := sarsCov2VaccinatedIncidence_nonneg
  sum_le_one T := by
    have hI := qI_sarsCov2_le T
    have hV := qV_sarsCov2_le T
    linarith

/-- Exact closed form for the cumulative infected prevalence $q_I(t)$ on $t \in \{0, \dots, 10\}$
(Eq. (54) of `arXiv:2404.09059v1`). -/
theorem qI_sarsCov2_eq (t : ℕ) (ht : t ≤ 10) :
    qI sarsCov2InfectedIncidence t =
      0.01 * (1 + ∑ τ ∈ range (t + 1), Real.sin (Real.pi * (τ : ℝ) / 10)) := by
  rw [qI_def, sum_range_succ', sarsCov2InfectedIncidence_def]
  simp only [↓reduceIte]
  rw [sum_range_succ' (fun τ ↦ Real.sin (Real.pi * (τ : ℝ) / 10)) t]
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, add_zero]
  have hcongr : ∑ x ∈ range t, sarsCov2InfectedIncidence (x + 1) =
      ∑ x ∈ range t, 0.01 * Real.sin (Real.pi * ((x + 1 : ℕ) : ℝ) / 10) := by
    refine sum_congr rfl fun x hx ↦ ?_
    have hx10 : x + 1 ≤ 10 := by
      rw [mem_range] at hx
      omega
    simp [sarsCov2InfectedIncidence_def, hx10]
  rw [hcongr, ← mul_sum]
  ring

/-- Exact closed form for the cumulative vaccinated prevalence $q_V(t)$ on $t \in \{0, \dots, 10\}$
(Eq. (56) of `arXiv:2404.09059v1`). -/
theorem qV_sarsCov2_eq (t : ℕ) (ht : t ≤ 10) :
    qV sarsCov2VaccinatedIncidence t = 0.01 * (t : ℝ) + 0.01 := by
  rw [qV_def]
  have hcongr : ∑ τ ∈ range (t + 1), sarsCov2VaccinatedIncidence τ =
      ∑ _ ∈ range (t + 1), (0.01 : ℝ) := by
    refine sum_congr rfl fun τ hτ ↦ ?_
    have hτ10 : τ ≤ 10 := by
      rw [mem_range] at hτ
      omega
    simp [sarsCov2VaccinatedIncidence_def, hτ10]
  rw [hcongr, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- Exact naive prevalence $q_N(t) = 1 - q_V(t) - q_I(t)$ on $t \in \{0, \dots, 10\}$, showing the
true leading constant is $0.98$ rather than $0.08$. -/
theorem qN_sarsCov2_eq (t : ℕ) (ht : t ≤ 10) :
    qN sarsCov2InfectedIncidence sarsCov2VaccinatedIncidence t =
      0.98 - 0.01 * (t : ℝ) - 0.01 * ∑ τ ∈ range (t + 1), Real.sin (Real.pi * (τ : ℝ) / 10) := by
  rw [qN_def, qI_sarsCov2_eq t ht, qV_sarsCov2_eq t ht]
  ring

/-- The formula printed in Eq. (57) of `arXiv:2404.09059v1` for $q_N(t)$, which
misprints $0.08$ instead of $0.98$. -/
noncomputable def printedSarsCov2NaivePrevalence (t : ℕ) : ℝ :=
  0.08 - 0.01 * (t : ℝ) - 0.01 * ∑ τ ∈ range (t + 1), Real.sin (Real.pi * (τ : ℝ) / 10)

/-- Counterexample at $t = 0$: the printed formula in Eq. (57) evaluates to $0.08$, whereas the
true naive prevalence is $q_N(0) = 0.98$. -/
theorem errata_eq57_printed_naive_prevalence_ne :
    printedSarsCov2NaivePrevalence 0 ≠
      qN sarsCov2InfectedIncidence sarsCov2VaccinatedIncidence 0 := by
  have htrue : qN sarsCov2InfectedIncidence sarsCov2VaccinatedIncidence 0 = 0.98 := by
    rw [qN_sarsCov2_eq 0 (by omega)]
    simp [range_one]
  have hprint : printedSarsCov2NaivePrevalence 0 = 0.08 := by
    simp [printedSarsCov2NaivePrevalence, range_one]
  rw [hprint, htrue]
  norm_num

/-- Counterexample at $t = 10$: the printed formula in Eq. (57) is strictly negative
($\le -0.02 < 0$), violating nonnegativity of population prevalence. -/
theorem errata_eq57_printed_naive_prevalence_neg_at_ten :
    printedSarsCov2NaivePrevalence 10 < 0 := by
  have hsum : 0 ≤ ∑ τ ∈ range 11, Real.sin (Real.pi * (τ : ℝ) / 10) := by
    refine sum_nonneg fun τ hτ ↦ Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    have hτ10 : τ ≤ 10 := by
      rw [mem_range] at hτ
      omega
    have hτ10' : (τ : ℝ) ≤ 10 := Nat.cast_le.mpr hτ10
    nlinarith [Real.pi_pos]
  unfold printedSarsCov2NaivePrevalence
  norm_num at hsum ⊢
  linarith

/-! ### Weitzman overlap coefficient -/

/-- Weitzman overlap coefficient $\mathrm{OVL}(P_1, P_2) = \int \min\{P_1(x), P_2(x)\}\,d\mu(x)$
(Eq. (58) of `arXiv:2404.09059v1`). -/
noncomputable def weitzmanOverlap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P₁ P₂ : Ω → ℝ) : ℝ :=
  ∫ x, min (P₁ x) (P₂ x) ∂μ

/-- Unfolding identity for `weitzmanOverlap`. -/
theorem weitzmanOverlap_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P₁ P₂ : Ω → ℝ) :
    weitzmanOverlap μ P₁ P₂ = ∫ x, min (P₁ x) (P₂ x) ∂μ := by
  unfold weitzmanOverlap; rfl

/-- Nonnegativity of `weitzmanOverlap` for nonnegative densities. -/
theorem weitzmanOverlap_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P₁ P₂ : Ω → ℝ} (h₁ : ∀ x, 0 ≤ P₁ x) (h₂ : ∀ x, 0 ≤ P₂ x) :
    0 ≤ weitzmanOverlap μ P₁ P₂ := by
  rw [weitzmanOverlap_def]
  exact integral_nonneg fun x ↦ le_min (h₁ x) (h₂ x)

/-- Symmetry of `weitzmanOverlap`. -/
theorem weitzmanOverlap_comm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P₁ P₂ : Ω → ℝ) :
    weitzmanOverlap μ P₁ P₂ = weitzmanOverlap μ P₂ P₁ := by
  simp only [weitzmanOverlap_def, min_comm]

/-- Self-overlap equals total integral: $\mathrm{OVL}(P, P) = \int P\,d\mu$. -/
theorem weitzmanOverlap_self {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Ω → ℝ) :
    weitzmanOverlap μ P P = ∫ x, P x ∂μ := by
  simp only [weitzmanOverlap_def, min_self]

private lemma min_eq_half_sub_abs (a b : ℝ) :
    min a b = (1 / 2) * (a + b - |a - b|) := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [min_eq_right hab, abs_of_nonneg (sub_nonneg.mpr hab)]
    ring

/-- Upper bound $\mathrm{OVL}(P_1, P_2) \le 1$ when $P_1, P_2$ are integrable and
$\int P_1\,d\mu = 1$. -/
theorem weitzmanOverlap_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P₁ P₂ : Ω → ℝ} (h₁ : Integrable P₁ μ) (h₂ : Integrable P₂ μ)
    (h₁_int : ∫ x, P₁ x ∂μ = 1) :
    weitzmanOverlap μ P₁ P₂ ≤ 1 := by
  have hmin : Integrable (fun x ↦ min (P₁ x) (P₂ x)) μ := by
    have heq : (fun x ↦ min (P₁ x) (P₂ x)) =
        fun x ↦ (1 / 2) * (P₁ x + P₂ x - |P₁ x - P₂ x|) :=
      funext fun x ↦ min_eq_half_sub_abs (P₁ x) (P₂ x)
    rw [heq]
    exact ((h₁.add h₂).sub (h₁.sub h₂).abs).const_mul _
  rw [weitzmanOverlap_def, ← h₁_int]
  exact integral_mono hmin h₁ fun x ↦ min_le_left (P₁ x) (P₂ x)

/-- $L^1$-distance identity $\mathrm{OVL}(P_1, P_2) = 1 - \frac{1}{2}\int |P_1 - P_2|\,d\mu$
for integrable probability densities $P_1, P_2$ with $\int P_1\,d\mu = \int P_2\,d\mu = 1$. -/
theorem weitzmanOverlap_eq_one_sub_half_l1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P₁ P₂ : Ω → ℝ} (h₁ : Integrable P₁ μ) (h₂ : Integrable P₂ μ)
    (h₁_int : ∫ x, P₁ x ∂μ = 1) (h₂_int : ∫ x, P₂ x ∂μ = 1) :
    weitzmanOverlap μ P₁ P₂ = 1 - (1 / 2) * ∫ x, |P₁ x - P₂ x| ∂μ := by
  have heq : (fun x ↦ min (P₁ x) (P₂ x)) =
      fun x ↦ (1 / 2) * (P₁ x + P₂ x - |P₁ x - P₂ x|) :=
    funext fun x ↦ min_eq_half_sub_abs (P₁ x) (P₂ x)
  rw [weitzmanOverlap_def, heq, integral_const_mul,
    integral_sub (f := fun x ↦ P₁ x + P₂ x) (g := fun x ↦ |P₁ x - P₂ x|)
      (h₁.add h₂) (h₁.sub h₂).abs,
    integral_add (f := P₁) (g := P₂) h₁ h₂, h₁_int, h₂_int]
  ring

end Papers.arxiv_2404_09059
