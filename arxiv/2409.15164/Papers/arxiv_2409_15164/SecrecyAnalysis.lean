module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José David Vega-Sánchez, Henry Ramiro
   Carvajal Mora, Nathaly Verónica Orozco Garzón, F. J. López-Martínez, "Reliable and Secure
   Communications Through Compact Ultra-Massive Antenna Arrays", arXiv:2409.15164 (v1),
   https://arxiv.org/abs/2409.15164. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.15164/README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2409_15164.PerformanceAnalysis

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# CUMA-Aided Physical Layer Security: Secrecy Outage Probability and Interference Cancellation

This module formalizes Section III-B (Proposition 5), Section IV-B physical-layer security analysis
with partial interference cancellation, the Appendix proof of Proposition 5, product-measure
formulations on `ProbabilityTheory.expMeasure`, and joint intended-domain non-vacuity on both the
Table I ($6$ GHz) CUMA configurations and correlated compact 2D FAS arrays from
`arXiv:2409.15164v1`.

## Main declarations

* `channelRate`, `secrecyRate`, `secrecyRateThresholdFactor`, `secrecyRate_lt_iff_sir_lt`,
  `sir_lt_mul_imp_secrecyRate_lt`, `exactSecrecyOutageProb`, `exactSecrecyOutageProbLower`,
  `exactSecrecyOutageProbLower_le_exactSecrecyOutageProb`:
  main and eavesdropper channel rates, secrecy rate
  $C_{\mathrm{S}} = \max[0, C_{u_{\mathrm{B}}} - C_{u_{\mathrm{E}}}]$, exact secrecy outage
  probability ($\mathrm{SOP}$, Equation (22)), lower bound ($\mathrm{SOP}_{\mathrm{L}}$,
  Equation (23)), and proof that $\mathrm{SOP}_{\mathrm{L}} \le \mathrm{SOP}$ for
  $R_{\mathrm{S}} \ge 0$.
* `approxSecrecyOutageProbLower`, `appendixIntegralI3`, `appendixIntegralI3_eq`,
  `appendixIntegralI4`, `appendixIntegralI4_eq`,
  `proposition_5_approxSecrecyOutageProbLower_eq_integral`,
  `approxSecrecyOutageProbLower_le_approxSecrecyOutageProb`:
  Proposition 5 closed-form $\widetilde{\mathrm{SOP}}_{\mathrm{L}} = 1 - \frac{
  \beta_{I_{\mathrm{B}}}}{\tau \beta_{I_{\mathrm{E}}} + \beta_{I_{\mathrm{B}}}}$ (Equation (24)),
  Appendix integrals $I_3$ and $I_4$ (Equations (32)–(33)), and concrete lower-bound inequality
  against the full approximate SOP integral.
* `expMeasure_prod_sopLower_eq`, `expMeasure_prod_sop_eq`, `expMeasure_prod_sopLower_le_sop`:
  product-measure probability identities and lower-bound inequality on
  `ProbabilityTheory.expMeasure` for Equations (22)–(23) and Proposition 5 (Equation (24)).
* `approxSecrecyOutageProbLower_self`, `strictMonoOn_approxSecrecyOutageProbLower_threshold`,
  `strictMonoOn_approxSecrecyOutageProbLower_delta`,
  `strictAntiOn_approxSecrecyOutageProbLower_betaB`,
  `tendsto_approxSecrecyOutageProbLower_nhdsGT_zero_delta`:
  equal-compactness baseline limit, strict monotonicity in target secrecy rate $R_{\mathrm{S}}$
  (Figure 4), strict monotonicity in partial interference cancellation factor
  $\delta_{\mathrm{B}} \in (0, 1]$ (Figure 6), strict antitonicity in legitimate scale parameter
  $\beta_{I_{\mathrm{B}}}$ (Figure 7), and vanishing-interference limit as
  $\delta_{\mathrm{B}} \to 0^+$.
* `cuma_table1_6ghz_intended_domain_nonvacuity`,
  `cuma_correlated_2d_fas_intended_domain_nonvacuity`:
  joint intended-domain non-vacuity on the Table I ($6$ GHz) CUMA configurations and on a
  correlated $3 \times 2$ compact 2D FAS grid ($W_1 = 1/3$, $W_2 = 1/6$, $\overline{N} = 6$) with
  $|\rho_{1,2}| > 1/\sqrt{2}$ exercising `Real.ordinaryHypergeometricPfaff` and Price's theorem
  `portCovariance_eq_elementary`.

## Source correspondence

* `mainFile.tex`:
  - Eq. (22) (`\label{cumaeq13}`, line 397): `channelRate`, `secrecyRate`,
    `secrecyRateThresholdFactor`, `secrecyRate_lt_iff_sir_lt`, `exactSecrecyOutageProb`,
    `expMeasure_prod_sop_eq`.
  - Eq. (23) (`\label{lower}`, line 403): `exactSecrecyOutageProbLower`,
    `sir_lt_mul_imp_secrecyRate_lt`, `exactSecrecyOutageProbLower_le_exactSecrecyOutageProb`,
    `approxSecrecyOutageProbLower_le_approxSecrecyOutageProb`, `expMeasure_prod_sopLower_eq`,
    `expMeasure_prod_sopLower_le_sop`.
  - Proposition 5 (`\label{Propos5}`, line 415), Eq. (24) (`\label{cumaeq17}`, line 417),
    Appendix Eqs. (32)–(33) (`\label{eq9AP}`, line 639; `\label{eq10AP}`, line 648):
    `approxSecrecyOutageProbLower`, `appendixIntegralI3`, `appendixIntegralI3_eq`,
    `appendixIntegralI4`, `appendixIntegralI4_eq`,
    `proposition_5_approxSecrecyOutageProbLower_eq_integral`.
  - Section IV-B (`\label{sect:numericals}`, line 509), Table I (`\label{table1}`, line 476),
    Fig. 4 (`\label{fig1SOP}`, line 503), Fig. 6 (`\label{fig3SOP}`, line 536),
    Fig. 7 (`\label{fig4SOP}`, line 551):
    `approxSecrecyOutageProbLower_self`, `strictMonoOn_approxSecrecyOutageProbLower_threshold`,
    `strictMonoOn_approxSecrecyOutageProbLower_delta`,
    `strictAntiOn_approxSecrecyOutageProbLower_betaB`,
    `tendsto_approxSecrecyOutageProbLower_nhdsGT_zero_delta`,
    `cuma_table1_6ghz_intended_domain_nonvacuity`,
    `cuma_correlated_2d_fas_intended_domain_nonvacuity`.

## Source notes

None in Section III-B, Section IV-B, and Proposition 5.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_15164

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology Interval

/-! ### Section III-B: Secrecy Rate, Exact SOP, Lower Bound, and Proposition 5 -/

/-- Instantaneous channel rate $C_{u_i}(z_i) = \log_2(1 + z_i)$ for user $u_i$
($i \in \{\mathrm{B}, \mathrm{E}\}$). -/
def channelRate (z : ℝ) : ℝ :=
  Real.log (1 + z) / Real.log 2

theorem channelRate_def (z : ℝ) :
    channelRate z = Real.log (1 + z) / Real.log 2 := by
  rfl

/-- Instantaneous secrecy rate
$C_{\mathrm{S}} = \max[0, C_{u_{\mathrm{B}}} - C_{u_{\mathrm{E}}}]$. -/
def secrecyRate (z_B z_E : ℝ) : ℝ :=
  max 0 (channelRate z_B - channelRate z_E)

theorem secrecyRate_def (z_B z_E : ℝ) :
    secrecyRate z_B z_E = max 0 (channelRate z_B - channelRate z_E) := by
  rfl

/-- Target secrecy rate threshold factor $\tau \triangleq 2^{R_{\mathrm{S}}}$. -/
def secrecyRateThresholdFactor (R_S : ℝ) : ℝ :=
  (2 : ℝ) ^ R_S

theorem secrecyRateThresholdFactor_def (R_S : ℝ) :
    secrecyRateThresholdFactor R_S = (2 : ℝ) ^ R_S := by
  rfl

/-- For $R_{\mathrm{S}} \ge 0$, the threshold factor $\tau = 2^{R_{\mathrm{S}}}$ satisfies
$\tau \ge 1$. -/
theorem one_le_secrecyRateThresholdFactor {R_S : ℝ} (hR : 0 ≤ R_S) :
    1 ≤ secrecyRateThresholdFactor R_S :=
  one_le_rpow one_le_two hR

/-- Characterization of the secrecy outage event $C_{\mathrm{S}}(z_{\mathrm{B}}, z_{\mathrm{E}})
< R_{\mathrm{S}}$ for $R_{\mathrm{S}} > 0$ and $z_{\mathrm{B}}, z_{\mathrm{E}} \ge 0$:
$$C_{\mathrm{S}}(z_{\mathrm{B}}, z_{\mathrm{E}}) < R_{\mathrm{S}} \iff
z_{\mathrm{B}} < \tau(1 + z_{\mathrm{E}}) - 1, \qquad \tau = 2^{R_{\mathrm{S}}}.$$ -/
theorem secrecyRate_lt_iff_sir_lt {z_B z_E R_S : ℝ}
    (hzB : 0 ≤ z_B) (hzE : 0 ≤ z_E) (hR : 0 < R_S) :
    secrecyRate z_B z_E < R_S ↔
      z_B < secrecyRateThresholdFactor R_S * (1 + z_E) - 1 := by
  rw [secrecyRate_def, max_lt_iff, and_iff_right hR, channelRate_def, channelRate_def,
    secrecyRateThresholdFactor_def, ← sub_div, div_lt_iff₀ (Real.log_pos one_lt_two)]
  have h1B : 0 < 1 + z_B := by linarith
  have h1E : 0 < 1 + z_E := by linarith
  rw [← Real.log_div h1B.ne' h1E.ne', ← Real.log_rpow zero_lt_two,
    Real.log_lt_log_iff (div_pos h1B h1E) (rpow_pos_of_pos zero_lt_two R_S),
    div_lt_iff₀ h1E]
  constructor <;> intro h <;> linarith

-- Equation (23) (`\label{lower}`)
/-- Event-level inclusion for the secrecy outage probability lower bound: for
$z_{\mathrm{B}}, z_{\mathrm{E}} \ge 0$ and $R_{\mathrm{S}} > 0$,
$z_{\mathrm{B}} < \tau z_{\mathrm{E}}$ (with $\tau = 2^{R_{\mathrm{S}}}$) implies
$C_{\mathrm{S}}(z_{\mathrm{B}}, z_{\mathrm{E}}) < R_{\mathrm{S}}$. -/
theorem sir_lt_mul_imp_secrecyRate_lt {z_B z_E R_S : ℝ}
    (hzB : 0 ≤ z_B) (hzE : 0 ≤ z_E) (hR : 0 < R_S)
    (h : z_B < secrecyRateThresholdFactor R_S * z_E) :
    secrecyRate z_B z_E < R_S := by
  rw [secrecyRate_lt_iff_sir_lt hzB hzE hR]
  have hτ : 1 ≤ secrecyRateThresholdFactor R_S := one_le_secrecyRateThresholdFactor hR.le
  linarith

-- Equation (22) (`\label{cumaeq13}`)
/-- Exact secrecy outage probability ($\mathrm{SOP}$):
$$\mathrm{SOP} = \int_0^\infty F_{Z_{\mathrm{B}}}\!\left(\tau(1 + z_{\mathrm{E}}) - 1\right)
f_{Z_{\mathrm{E}}}(z_{\mathrm{E}})\,dz_{\mathrm{E}}.$$ -/
def exactSecrecyOutageProb (F_Z_B f_Z_E : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ z_E in Ioi (0 : ℝ), F_Z_B (τ * (1 + z_E) - 1) * f_Z_E z_E

theorem exactSecrecyOutageProb_def (F_Z_B f_Z_E : ℝ → ℝ) (τ : ℝ) :
    exactSecrecyOutageProb F_Z_B f_Z_E τ =
      ∫ z_E in Ioi (0 : ℝ), F_Z_B (τ * (1 + z_E) - 1) * f_Z_E z_E := by
  rfl

-- Equation (23) (`\label{lower}`)
/-- Integral formulation of the secrecy outage probability lower bound
$\mathrm{SOP}_{\mathrm{L}} = \Pr\{Z_{\mathrm{B}} < \tau Z_{\mathrm{E}}\}$:
$$\mathrm{SOP}_{\mathrm{L}} = \int_0^\infty F_{Z_{\mathrm{B}}}(\tau z_{\mathrm{E}})
f_{Z_{\mathrm{E}}}(z_{\mathrm{E}})\,dz_{\mathrm{E}}.$$ -/
def exactSecrecyOutageProbLower (F_Z_B f_Z_E : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ z_E in Ioi (0 : ℝ), F_Z_B (τ * z_E) * f_Z_E z_E

theorem exactSecrecyOutageProbLower_def (F_Z_B f_Z_E : ℝ → ℝ) (τ : ℝ) :
    exactSecrecyOutageProbLower F_Z_B f_Z_E τ =
      ∫ z_E in Ioi (0 : ℝ), F_Z_B (τ * z_E) * f_Z_E z_E := by
  rfl

-- Equation (23) (`\label{lower}`)
/-- **Secrecy Outage Probability Lower-Bound Inequality**: for any monotone nondecreasing CDF
$F_{Z_{\mathrm{B}}}$, any nonnegative density $f_{Z_{\mathrm{E}}}$ on $(0, \infty)$, and any
threshold factor $\tau \ge 1$ such that both integrands are integrable on $(0, \infty)$,
$\mathrm{SOP}_{\mathrm{L}} \le \mathrm{SOP}$. -/
theorem exactSecrecyOutageProbLower_le_exactSecrecyOutageProb
    {F_Z_B f_Z_E : ℝ → ℝ} {τ : ℝ} (hF : Monotone F_Z_B)
    (hf : ∀ z_E ∈ Ioi (0 : ℝ), 0 ≤ f_Z_E z_E) (hτ : 1 ≤ τ)
    (hintL : IntegrableOn (fun z_E : ℝ ↦ F_Z_B (τ * z_E) * f_Z_E z_E) (Ioi 0))
    (hintU : IntegrableOn (fun z_E : ℝ ↦ F_Z_B (τ * (1 + z_E) - 1) * f_Z_E z_E) (Ioi 0)) :
    exactSecrecyOutageProbLower F_Z_B f_Z_E τ ≤ exactSecrecyOutageProb F_Z_B f_Z_E τ := by
  rw [exactSecrecyOutageProbLower_def, exactSecrecyOutageProb_def]
  refine setIntegral_mono_on hintL hintU measurableSet_Ioi fun z_E hzE ↦ ?_
  exact mul_le_mul_of_nonneg_right (hF (by linarith)) (hf z_E hzE)

-- Proposition 5 (`\label{Propos5}`), Equation (24) (`\label{cumaeq17}`)
/-- Closed-form approximate secrecy outage probability lower bound
$\widetilde{\mathrm{SOP}}_{\mathrm{L}}$:
$$\mathrm{SOP}_{\mathrm{L}} \approx 1 - \frac{\beta_{I_{\mathrm{B}}}}{
\tau \beta_{I_{\mathrm{E}}} + \beta_{I_{\mathrm{B}}}}.$$ -/
def approxSecrecyOutageProbLower (τ β_I_B β_I_E : ℝ) : ℝ :=
  1 - β_I_B / (τ * β_I_E + β_I_B)

theorem approxSecrecyOutageProbLower_def (τ β_I_B β_I_E : ℝ) :
    approxSecrecyOutageProbLower τ β_I_B β_I_E =
      1 - β_I_B / (τ * β_I_E + β_I_B) := by
  rfl

/-- Equivalent ratio expression $\widetilde{\mathrm{SOP}}_{\mathrm{L}}
= \frac{\tau \beta_{I_{\mathrm{E}}}}{\tau \beta_{I_{\mathrm{E}}} + \beta_{I_{\mathrm{B}}}}$
when $\tau \beta_{I_{\mathrm{E}}} + \beta_{I_{\mathrm{B}}} \ne 0$. -/
theorem approxSecrecyOutageProbLower_eq_div {τ β_I_B β_I_E : ℝ}
    (hden : τ * β_I_E + β_I_B ≠ 0) :
    approxSecrecyOutageProbLower τ β_I_B β_I_E =
      (τ * β_I_E) / (τ * β_I_E + β_I_B) := by
  rw [approxSecrecyOutageProbLower_def]
  field_simp [hden]
  ring

-- Appendix Equation (32) (`\label{eq9AP}`)
/-- Exponential normalization integral $I_3$:
$$I_3 = \int_0^\infty \frac{1}{\beta_{I_{\mathrm{E}}}}
\exp\!\left(-\frac{z_{\mathrm{E}}}{\beta_{I_{\mathrm{E}}}}\right) dz_{\mathrm{E}}.$$ -/
def appendixIntegralI3 (β_I_E : ℝ) : ℝ :=
  ∫ z_E in Ioi (0 : ℝ), (1 / β_I_E) * Real.exp (-(z_E / β_I_E))

theorem appendixIntegralI3_def (β_I_E : ℝ) :
    appendixIntegralI3 β_I_E =
      ∫ z_E in Ioi (0 : ℝ), (1 / β_I_E) * Real.exp (-(z_E / β_I_E)) := by
  rfl

/-- For $\beta_{I_{\mathrm{E}}} > 0$, the exponential density integral $I_3$ over $(0, \infty)$
equals $1$. -/
theorem appendixIntegralI3_eq {β_I_E : ℝ} (hβE : 0 < β_I_E) :
    appendixIntegralI3 β_I_E = 1 := by
  rw [appendixIntegralI3_def, integral_const_mul]
  have hcongr : ∫ z_E in Ioi (0 : ℝ), Real.exp (-(z_E / β_I_E)) =
      ∫ z_E in Ioi (0 : ℝ), z_E ^ ((1 : ℝ) - 1) * Real.exp (-(β_I_E⁻¹ * z_E)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    rw [sub_self, rpow_zero, one_mul, div_eq_inv_mul]
  rw [hcongr, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul zero_lt_one (inv_pos.mpr hβE),
    Real.Gamma_one, mul_one, rpow_neg_one, inv_inv, one_div_mul_cancel hβE.ne']

-- Appendix Equation (32) (`\label{eq9AP}`)
/-- Upper incomplete gamma integral $I_4$:
$$I_4 = \int_0^\infty \exp\!\left(-\frac{z_{\mathrm{E}}}{\beta_{I_{\mathrm{E}}}}\right)
\Gamma\!\left(1, \frac{\tau z_{\mathrm{E}}}{\beta_{I_{\mathrm{B}}}}\right) dz_{\mathrm{E}}.$$ -/
def appendixIntegralI4 (τ β_I_B β_I_E : ℝ) : ℝ :=
  ∫ z_E in Ioi (0 : ℝ),
    Real.exp (-(z_E / β_I_E)) * Real.upperIncompleteGamma 1 ((τ * z_E) / β_I_B)

theorem appendixIntegralI4_def (τ β_I_B β_I_E : ℝ) :
    appendixIntegralI4 τ β_I_B β_I_E =
      ∫ z_E in Ioi (0 : ℝ),
        Real.exp (-(z_E / β_I_E)) * Real.upperIncompleteGamma 1 ((τ * z_E) / β_I_B) := by
  rfl

-- Appendix Equation (33) (`\label{eq10AP}`)
/-- Exact closed-form evaluation of $I_4$: for $\tau \ge 0$, $\beta_{I_{\mathrm{B}}} > 0$,
and $\beta_{I_{\mathrm{E}}} > 0$,
$$I_4 = \frac{\beta_{I_{\mathrm{B}}} \beta_{I_{\mathrm{E}}}}{
\beta_{I_{\mathrm{B}}} + \tau \beta_{I_{\mathrm{E}}}}.$$ -/
theorem appendixIntegralI4_eq {τ β_I_B β_I_E : ℝ}
    (hτ : 0 ≤ τ) (hβB : 0 < β_I_B) (hβE : 0 < β_I_E) :
    appendixIntegralI4 τ β_I_B β_I_E =
      (β_I_B * β_I_E) / (β_I_B + τ * β_I_E) := by
  rw [appendixIntegralI4_def]
  let c : ℝ := β_I_E⁻¹ + τ / β_I_B
  have hc : 0 < c := add_pos_of_pos_of_nonneg (inv_pos.mpr hβE) (div_nonneg hτ hβB.le)
  have hcongr : ∫ z_E in Ioi (0 : ℝ),
      Real.exp (-(z_E / β_I_E)) * Real.upperIncompleteGamma 1 ((τ * z_E) / β_I_B) =
      ∫ z_E in Ioi (0 : ℝ), z_E ^ ((1 : ℝ) - 1) * Real.exp (-(c * z_E)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z_E (hzE : 0 < z_E) ↦ ?_
    have harg : 0 ≤ (τ * z_E) / β_I_B := div_nonneg (mul_nonneg hτ hzE.le) hβB.le
    rw [Real.upperIncompleteGamma_one_left harg, ← Real.exp_add, sub_self, rpow_zero, one_mul]
    congr 2
    dsimp [c]; ring
  rw [hcongr, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul zero_lt_one hc, Real.Gamma_one, mul_one,
    rpow_neg_one]
  dsimp [c]
  have hden : β_I_B + τ * β_I_E ≠ 0 := by positivity
  field_simp [hβB.ne', hβE.ne', hden]

-- Proposition 5 (`\label{Propos5}`), Equations (18)–(19) and (23)–(24)
/-- **Closed-Form Approximate SOP Lower Bound**: for $\tau \ge 0$,
$\beta_{I_{\mathrm{B}}} > 0$, and $\beta_{I_{\mathrm{E}}} > 0$, substituting the approximate total
SIR CDF `approxTotalSirCdf β_I_B` and PDF `approxTotalSirPdf β_I_E` into
`exactSecrecyOutageProbLower` yields `approxSecrecyOutageProbLower τ β_I_B β_I_E`
($1 - \frac{\beta_{I_{\mathrm{B}}}}{\tau \beta_{I_{\mathrm{E}}} + \beta_{I_{\mathrm{B}}}}$). -/
theorem proposition_5_approxSecrecyOutageProbLower_eq_integral
    {τ β_I_B β_I_E : ℝ} (hτ : 0 ≤ τ) (hβB : 0 < β_I_B) (hβE : 0 < β_I_E) :
    exactSecrecyOutageProbLower (approxTotalSirCdf β_I_B) (approxTotalSirPdf β_I_E) τ =
      approxSecrecyOutageProbLower τ β_I_B β_I_E := by
  rw [exactSecrecyOutageProbLower_def, approxSecrecyOutageProbLower_def]
  have hint1 : IntegrableOn (fun z_E : ℝ ↦ (1 / β_I_E) * Real.exp (-(z_E / β_I_E))) (Ioi 0) := by
    have h : IntegrableOn
        (fun z_E : ℝ ↦ (1 / β_I_E) * (z_E ^ ((1 : ℝ) - 1) * Real.exp (-(β_I_E⁻¹ * z_E))))
        (Ioi 0) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos zero_lt_one (inv_pos.mpr hβE)
        le_rfl).const_mul (1 / β_I_E)
    refine h.congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [sub_self, rpow_zero, one_mul, ← div_eq_inv_mul]
  let c : ℝ := β_I_E⁻¹ + τ / β_I_B
  have hc : 0 < c := add_pos_of_pos_of_nonneg (inv_pos.mpr hβE) (div_nonneg hτ hβB.le)
  have hint2 : IntegrableOn
      (fun z_E : ℝ ↦
        (1 / β_I_E) *
          (Real.exp (-(z_E / β_I_E)) * Real.upperIncompleteGamma 1 ((τ * z_E) / β_I_B)))
      (Ioi 0) := by
    have h : IntegrableOn
        (fun z_E : ℝ ↦ (1 / β_I_E) * (z_E ^ ((1 : ℝ) - 1) * Real.exp (-(c * z_E)))) (Ioi 0) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos zero_lt_one hc le_rfl).const_mul
        (1 / β_I_E)
    refine h.congr_fun (fun z_E (hzE : 0 < z_E) ↦ ?_) measurableSet_Ioi
    dsimp only
    have harg : 0 ≤ (τ * z_E) / β_I_B := div_nonneg (mul_nonneg hτ hzE.le) hβB.le
    rw [Real.upperIncompleteGamma_one_left harg, ← Real.exp_add, sub_self, rpow_zero, one_mul]
    congr 3; dsimp [c]; ring
  have hcongr : ∫ z_E in Ioi (0 : ℝ),
      approxTotalSirCdf β_I_B (τ * z_E) * approxTotalSirPdf β_I_E z_E =
      ∫ z_E in Ioi (0 : ℝ),
        ((1 / β_I_E) * Real.exp (-(z_E / β_I_E)) -
          (1 / β_I_E) *
            (Real.exp (-(z_E / β_I_E)) * Real.upperIncompleteGamma 1 ((τ * z_E) / β_I_B))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z_E _ ↦ ?_
    rw [approxTotalSirCdf_def, approxTotalSirPdf_def]
    ring
  rw [hcongr, integral_sub hint1 hint2, ← appendixIntegralI3_def,
    integral_const_mul, ← appendixIntegralI4_def, appendixIntegralI3_eq hβE,
    appendixIntegralI4_eq hτ hβB hβE]
  have hden : β_I_B + τ * β_I_E ≠ 0 := by positivity
  field_simp [hβE.ne', hden]
  ring

private lemma integrableOn_approxTotalSirPdf_Ioi {β_I_E : ℝ} (hβE : 0 < β_I_E) :
    IntegrableOn (approxTotalSirPdf β_I_E) (Ioi 0) := by
  have h : IntegrableOn
      (fun z_E : ℝ ↦ (1 / β_I_E) * (z_E ^ ((1 : ℝ) - 1) * Real.exp (-(β_I_E⁻¹ * z_E))))
      (Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos zero_lt_one (inv_pos.mpr hβE)
      le_rfl).const_mul (1 / β_I_E)
  refine h.congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [approxTotalSirPdf_def, sub_self, rpow_zero, one_mul, ← div_eq_inv_mul]

/-- Concrete lower-bound theorem under the approximate total SIR distributions: for $\tau \ge 1$,
$\beta_{I_{\mathrm{B}}} > 0$, and $\beta_{I_{\mathrm{E}}} > 0$,
`approxSecrecyOutageProbLower τ β_I_B β_I_E ≤ exactSecrecyOutageProb (approxTotalSirCdf β_I_B)
(approxTotalSirPdf β_I_E) τ`. -/
theorem approxSecrecyOutageProbLower_le_approxSecrecyOutageProb
    {τ β_I_B β_I_E : ℝ} (hτ : 1 ≤ τ) (hβB : 0 < β_I_B) (hβE : 0 < β_I_E) :
    approxSecrecyOutageProbLower τ β_I_B β_I_E ≤
      exactSecrecyOutageProb (approxTotalSirCdf β_I_B) (approxTotalSirPdf β_I_E) τ := by
  rw [← proposition_5_approxSecrecyOutageProbLower_eq_integral (zero_le_one.trans hτ) hβB hβE]
  have hmono : Monotone (approxTotalSirCdf β_I_B) := by
    intro u v huv
    rw [approxTotalSirCdf_def, approxTotalSirCdf_def]
    have hanti := Real.antitone_upperIncompleteGamma zero_lt_one
      (div_le_div_of_nonneg_right huv hβB.le)
    linarith
  have hpdf_nonneg : ∀ z_E ∈ Ioi (0 : ℝ), 0 ≤ approxTotalSirPdf β_I_E z_E := fun z_E _ ↦
    (approxTotalSirPdf_pos hβE z_E).le
  have hint_exp : IntegrableOn (approxTotalSirPdf β_I_E) (Ioi 0) :=
    integrableOn_approxTotalSirPdf_Ioi hβE
  have hcdf_bounds : ∀ y : ℝ, 0 ≤ approxTotalSirCdf β_I_B y ∧ approxTotalSirCdf β_I_B y ≤ 1 := by
    intro y
    rw [approxTotalSirCdf_def]
    have h1 := Real.upperIncompleteGamma_nonneg 1 (y / β_I_B)
    have h2 := Real.upperIncompleteGamma_le_gamma zero_lt_one (y / β_I_B)
    rw [Real.Gamma_one] at h2
    exact ⟨by linarith, by linarith⟩
  have hc_pdf : Continuous (approxTotalSirPdf β_I_E) := by
    rw [funext (approxTotalSirPdf_def β_I_E)]
    fun_prop
  have hintL : IntegrableOn
      (fun z_E : ℝ ↦ approxTotalSirCdf β_I_B (τ * z_E) * approxTotalSirPdf β_I_E z_E) (Ioi 0) := by
    refine hint_exp.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have hc1 : Continuous (fun z_E : ℝ ↦ approxTotalSirCdf β_I_B (τ * z_E)) := by
        rw [funext (fun z_E ↦ approxTotalSirCdf_def β_I_B (τ * z_E))]
        exact continuous_const.sub
          ((Real.continuous_upperIncompleteGamma zero_lt_one).comp (by fun_prop))
      exact hc1.mul hc_pdf
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z_E _
      have hb := hcdf_bounds (τ * z_E)
      have hp := (approxTotalSirPdf_pos hβE z_E).le
      rw [Real.norm_of_nonneg (mul_nonneg hb.1 hp)]
      exact mul_le_of_le_one_left hp hb.2
  have hintU : IntegrableOn
      (fun z_E : ℝ ↦ approxTotalSirCdf β_I_B (τ * (1 + z_E) - 1) * approxTotalSirPdf β_I_E z_E)
      (Ioi 0) := by
    refine hint_exp.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have hc1 : Continuous (fun z_E : ℝ ↦ approxTotalSirCdf β_I_B (τ * (1 + z_E) - 1)) := by
        rw [funext (fun z_E ↦ approxTotalSirCdf_def β_I_B (τ * (1 + z_E) - 1))]
        exact continuous_const.sub
          ((Real.continuous_upperIncompleteGamma zero_lt_one).comp (by fun_prop))
      exact hc1.mul hc_pdf
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z_E _
      have hb := hcdf_bounds (τ * (1 + z_E) - 1)
      have hp := (approxTotalSirPdf_pos hβE z_E).le
      rw [Real.norm_of_nonneg (mul_nonneg hb.1 hp)]
      exact mul_le_of_le_one_left hp hb.2
  exact exactSecrecyOutageProbLower_le_exactSecrecyOutageProb hmono hpdf_nonneg hτ hintL hintU

/-! ### Product-Measure Formulations under Exponential SIR Laws -/

private lemma expMeasure_prod_lt_graph {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ z_E ∈ Ioi (0 : ℝ), 0 ≤ g z_E)
    {β_I_B β_I_E : ℝ} (hβB : 0 < β_I_B) (hβE : 0 < β_I_E) :
    ((ProbabilityTheory.expMeasure (β_I_B⁻¹)).prod
      (ProbabilityTheory.expMeasure (β_I_E⁻¹))).real {p : ℝ × ℝ | p.1 < g p.2} =
      ∫ z_E in Ioi (0 : ℝ), approxTotalSirCdf β_I_B (g z_E) * approxTotalSirPdf β_I_E z_E := by
  let μ := ProbabilityTheory.expMeasure (β_I_B⁻¹)
  let ν := ProbabilityTheory.expMeasure (β_I_E⁻¹)
  have hrB : 0 < β_I_B⁻¹ := inv_pos.mpr hβB
  have hrE : 0 < β_I_E⁻¹ := inv_pos.mpr hβE
  have _ : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasure_expMeasure hrB
  have _ : IsProbabilityMeasure ν := ProbabilityTheory.isProbabilityMeasure_expMeasure hrE
  have hS_meas : MeasurableSet {p : ℝ × ℝ | p.1 < g p.2} :=
    measurableSet_lt measurable_fst (hg_meas.comp measurable_snd)
  let φ : ℝ → ℝ := fun z_E ↦ if 0 ≤ g z_E then 1 - Real.exp (-(β_I_B⁻¹ * g z_E)) else 0
  have hφ_nonneg : ∀ z_E : ℝ, 0 ≤ φ z_E := by
    intro z_E
    dsimp [φ]
    split_ifs with h
    · have : Real.exp (-(β_I_B⁻¹ * g z_E)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hrB.le h))
      linarith
    · exact le_rfl
  have hμ_iio : ∀ x : ℝ, μ (Iio x) =
      ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-(β_I_B⁻¹ * x)) else 0) := by
    intro x
    have hiic : μ (Iio x) = μ (Iic x) :=
      measure_congr Iio_ae_eq_Iic
    rw [hiic, ← ENNReal.ofReal_toReal (measure_ne_top μ (Iic x)), ← measureReal_def,
      ← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_expMeasure_eq hrB x]
  have hprod : (μ.prod ν) {p : ℝ × ℝ | p.1 < g p.2} =
      ∫⁻ z_E, ENNReal.ofReal (φ z_E) ∂ν := by
    rw [Measure.prod_apply_symm hS_meas]
    refine lintegral_congr fun z_E ↦ ?_
    have hpre : (fun z_B : ℝ ↦ (z_B, z_E)) ⁻¹' {p : ℝ × ℝ | p.1 < g p.2} = Iio (g z_E) := rfl
    rw [hpre, hμ_iio (g z_E)]
  have hint_ioi : IntegrableOn
      (fun z_E : ℝ ↦ (β_I_E⁻¹ * Real.exp (-(β_I_E⁻¹ * z_E))) • φ z_E) (Ioi 0) := by
    have hint_exp : IntegrableOn (approxTotalSirPdf β_I_E) (Ioi 0) :=
      integrableOn_approxTotalSirPdf_Ioi hβE
    have hcdf_cont : Continuous (approxTotalSirCdf β_I_B) := by
      rw [funext (approxTotalSirCdf_def β_I_B)]
      exact continuous_const.sub
        ((Real.continuous_upperIncompleteGamma zero_lt_one).comp (continuous_id.div_const β_I_B))
    have hc_pdf : Continuous (approxTotalSirPdf β_I_E) := by
      rw [funext (approxTotalSirPdf_def β_I_E)]
      fun_prop
    have hint_dom : IntegrableOn
        (fun z_E : ℝ ↦ approxTotalSirCdf β_I_B (g z_E) * approxTotalSirPdf β_I_E z_E) (Ioi 0) := by
      refine hint_exp.mono' ?_ ?_
      · exact ((hcdf_cont.measurable.comp hg_meas).mul
          hc_pdf.measurable).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z_E _
        rw [approxTotalSirCdf_def]
        have h1 := Real.upperIncompleteGamma_nonneg 1 (g z_E / β_I_B)
        have h2 := Real.upperIncompleteGamma_le_gamma zero_lt_one (g z_E / β_I_B)
        rw [Real.Gamma_one] at h2
        have hp := (approxTotalSirPdf_pos hβE z_E).le
        rw [Real.norm_of_nonneg (mul_nonneg (by linarith) hp)]
        exact mul_le_of_le_one_left hp (by linarith)
    refine hint_dom.congr_fun (fun z_E hzE ↦ ?_) measurableSet_Ioi
    dsimp [φ]
    rw [ite_eq_left (hg_nonneg z_E hzE), approxTotalSirCdf_eq_one_sub_exp hβB (hg_nonneg z_E hzE),
      approxTotalSirPdf_def, one_div, div_eq_inv_mul, div_eq_inv_mul]
    ring
  have hφ_int : Integrable φ ν :=
    (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hrE φ).mpr hint_ioi
  have h_ofReal : ENNReal.ofReal (∫ z_E, φ z_E ∂ν) =
      (μ.prod ν) {p : ℝ × ℝ | p.1 < g p.2} := by
    rw [hprod]
    exact ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ hφ_nonneg)
  have h_real : (μ.prod ν).real {p : ℝ × ℝ | p.1 < g p.2} = ∫ z_E, φ z_E ∂ν := by
    rw [measureReal_def, ← h_ofReal, ENNReal.toReal_ofReal (integral_nonneg hφ_nonneg)]
  rw [h_real, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hrE φ]
  refine setIntegral_congr_fun measurableSet_Ioi fun z_E hzE ↦ ?_
  dsimp [φ]
  rw [ite_eq_left (hg_nonneg z_E hzE), approxTotalSirCdf_eq_one_sub_exp hβB (hg_nonneg z_E hzE),
    approxTotalSirPdf_def, one_div, div_eq_inv_mul, div_eq_inv_mul]
  ring

-- Equations (23)–(24), Proposition 5 (`\label{Propos5}`)
/-- **Product-Measure Formulation of the Approximate SOP Lower Bound**: for $\tau \ge 0$,
$\beta_{I_{\mathrm{B}}} > 0$, and $\beta_{I_{\mathrm{E}}} > 0$, under the independent product
exponential SIR law $\mathrm{Exp}(\beta_{I_{\mathrm{B}}}^{-1}) \otimes
\mathrm{Exp}(\beta_{I_{\mathrm{E}}}^{-1})$, the lower-bound outage event
$\{Z_{\mathrm{B}} < \tau Z_{\mathrm{E}}\}$ has exact probability
$\widetilde{\mathrm{SOP}}_{\mathrm{L}} = 1 - \frac{\beta_{I_{\mathrm{B}}}}{
\tau \beta_{I_{\mathrm{E}}} + \beta_{I_{\mathrm{B}}}}$. -/
theorem expMeasure_prod_sopLower_eq {τ β_I_B β_I_E : ℝ}
    (hτ : 0 ≤ τ) (hβB : 0 < β_I_B) (hβE : 0 < β_I_E) :
    ((ProbabilityTheory.expMeasure (β_I_B⁻¹)).prod
      (ProbabilityTheory.expMeasure (β_I_E⁻¹))).real
      {p : ℝ × ℝ | p.1 < τ * p.2} =
      approxSecrecyOutageProbLower τ β_I_B β_I_E := by
  rw [← proposition_5_approxSecrecyOutageProbLower_eq_integral hτ hβB hβE,
    exactSecrecyOutageProbLower_def]
  exact expMeasure_prod_lt_graph (g := fun z_E : ℝ ↦ τ * z_E)
    (measurable_const.mul measurable_id) (fun z_E hzE ↦ mul_nonneg hτ (le_of_lt hzE)) hβB hβE

-- Equation (22) (`\label{cumaeq13}`)
/-- **Product-Measure Formulation of Secrecy Outage Probability**: for
$R_{\mathrm{S}} > 0$, $\beta_{I_{\mathrm{B}}} > 0$, and $\beta_{I_{\mathrm{E}}} > 0$, under the
independent product exponential SIR law $\mathrm{Exp}(\beta_{I_{\mathrm{B}}}^{-1}) \otimes
\mathrm{Exp}(\beta_{I_{\mathrm{E}}}^{-1})$, the secrecy outage event
$\{C_{\mathrm{S}}(Z_{\mathrm{B}}, Z_{\mathrm{E}}) < R_{\mathrm{S}}\}$ has probability equal to
`exactSecrecyOutageProb (approxTotalSirCdf β_I_B) (approxTotalSirPdf β_I_E)
(secrecyRateThresholdFactor R_S)`. -/
theorem expMeasure_prod_sop_eq {R_S β_I_B β_I_E : ℝ}
    (hR : 0 < R_S) (hβB : 0 < β_I_B) (hβE : 0 < β_I_E) :
    ((ProbabilityTheory.expMeasure (β_I_B⁻¹)).prod
      (ProbabilityTheory.expMeasure (β_I_E⁻¹))).real
      {p : ℝ × ℝ | secrecyRate p.1 p.2 < R_S} =
      exactSecrecyOutageProb (approxTotalSirCdf β_I_B) (approxTotalSirPdf β_I_E)
        (secrecyRateThresholdFactor R_S) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (β_I_B⁻¹)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr hβB)
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (β_I_E⁻¹)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr hβE)
  have hae : ({p : ℝ × ℝ | secrecyRate p.1 p.2 < R_S} : Set (ℝ × ℝ)) =ᵐ[
      (ProbabilityTheory.expMeasure (β_I_B⁻¹)).prod (ProbabilityTheory.expMeasure (β_I_E⁻¹))]
      {p : ℝ × ℝ | p.1 < secrecyRateThresholdFactor R_S * (1 + p.2) - 1} := by
    filter_upwards [TauCeti.ae_of_ae_fst (TauCeti.Probability.ae_pos_expMeasure (β_I_B⁻¹)),
      TauCeti.ae_of_ae_snd (TauCeti.Probability.ae_pos_expMeasure (β_I_E⁻¹))] with p hp1 hp2
    exact secrecyRate_lt_iff_sir_lt hp1.le hp2.le hR
  rw [measureReal_congr hae, exactSecrecyOutageProb_def]
  refine expMeasure_prod_lt_graph
    (g := fun z_E : ℝ ↦ secrecyRateThresholdFactor R_S * (1 + z_E) - 1) ?_ ?_ hβB hβE
  · exact (measurable_const.mul (measurable_const.add measurable_id)).sub measurable_const
  · intro z_E (hzE : 0 < z_E)
    have hτ : 1 ≤ secrecyRateThresholdFactor R_S := one_le_secrecyRateThresholdFactor hR.le
    nlinarith

-- Equation (23) (`\label{lower}`)
/-- **Product-Measure Lower-Bound Inequality**: for $R_{\mathrm{S}} > 0$,
$\beta_{I_{\mathrm{B}}} > 0$, and $\beta_{I_{\mathrm{E}}} > 0$,
$$\Pr\{Z_{\mathrm{B}} < \tau Z_{\mathrm{E}}\} \le \Pr\{C_{\mathrm{S}}(Z_{\mathrm{B}},
Z_{\mathrm{E}}) < R_{\mathrm{S}}\}$$
under the product exponential SIR law $\mathrm{Exp}(\beta_{I_{\mathrm{B}}}^{-1}) \otimes
\mathrm{Exp}(\beta_{I_{\mathrm{E}}}^{-1})$. -/
theorem expMeasure_prod_sopLower_le_sop {R_S β_I_B β_I_E : ℝ}
    (hR : 0 < R_S) (hβB : 0 < β_I_B) (hβE : 0 < β_I_E) :
    ((ProbabilityTheory.expMeasure (β_I_B⁻¹)).prod
      (ProbabilityTheory.expMeasure (β_I_E⁻¹))).real
      {p : ℝ × ℝ | p.1 < secrecyRateThresholdFactor R_S * p.2} ≤
      ((ProbabilityTheory.expMeasure (β_I_B⁻¹)).prod
        (ProbabilityTheory.expMeasure (β_I_E⁻¹))).real
        {p : ℝ × ℝ | secrecyRate p.1 p.2 < R_S} := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (β_I_B⁻¹)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr hβB)
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (β_I_E⁻¹)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr hβE)
  refine ENNReal.toReal_mono
    (measure_ne_top ((ProbabilityTheory.expMeasure (β_I_B⁻¹)).prod
      (ProbabilityTheory.expMeasure (β_I_E⁻¹))) _)
    (MeasureTheory.measure_mono_ae ?_)
  filter_upwards [TauCeti.ae_of_ae_fst (TauCeti.Probability.ae_pos_expMeasure (β_I_B⁻¹)),
    TauCeti.ae_of_ae_snd (TauCeti.Probability.ae_pos_expMeasure (β_I_E⁻¹))] with p hp1 hp2 hp
  exact sir_lt_mul_imp_secrecyRate_lt hp1.le hp2.le hR hp

/-! ### Section IV-B: Qualitative Secrecy Properties and Intended-Domain Non-Vacuity -/

-- Section II (line 259) and Section IV-B (line 514)
/-- Equal-compactness baseline: when the legitimate user and eavesdropper have identical scale
parameters $\beta_{I_{\mathrm{B}}} = \beta_{I_{\mathrm{E}}} = \beta > 0$ (e.g. identical port
density and $\delta_{\mathrm{B}} = \delta_{\mathrm{E}} = 1$),
$\widetilde{\mathrm{SOP}}_{\mathrm{L}} = \frac{\tau}{\tau + 1}$, independent of $\beta$,
operating frequency, and port count. -/
theorem approxSecrecyOutageProbLower_self {τ β : ℝ} (hτ : 0 ≤ τ) (hβ : 0 < β) :
    approxSecrecyOutageProbLower τ β β = τ / (τ + 1) := by
  have hden : τ * β + β ≠ 0 := by positivity
  rw [approxSecrecyOutageProbLower_eq_div hden,
    show τ * β + β = (τ + 1) * β by ring, mul_div_mul_right τ (τ + 1) hβ.ne']

-- Section IV-B, Figure 4 (`\label{fig1SOP}`)
/-- Secrecy rate threshold monotonicity: for $\beta_{I_{\mathrm{B}}} > 0$ and
$\beta_{I_{\mathrm{E}}} > 0$, the approximate SOP lower bound
$R_{\mathrm{S}} \mapsto \widetilde{\mathrm{SOP}}_{\mathrm{L}}(2^{R_{\mathrm{S}}},
\beta_{I_{\mathrm{B}}}, \beta_{I_{\mathrm{E}}})$ is strictly increasing in $R_{\mathrm{S}}$ on
$[0, \infty)$. -/
theorem strictMonoOn_approxSecrecyOutageProbLower_threshold
    {β_I_B β_I_E : ℝ} (hβB : 0 < β_I_B) (hβE : 0 < β_I_E) :
    StrictMonoOn
      (fun R_S : ℝ ↦ approxSecrecyOutageProbLower (secrecyRateThresholdFactor R_S) β_I_B β_I_E)
      (Ici 0) := by
  intro R_1 _ R_2 _ hlt
  dsimp only
  rw [approxSecrecyOutageProbLower_def, approxSecrecyOutageProbLower_def]
  have hτ1 : 0 < secrecyRateThresholdFactor R_1 := by
    rw [secrecyRateThresholdFactor_def]; positivity
  have hτ2 : 0 < secrecyRateThresholdFactor R_2 := by
    rw [secrecyRateThresholdFactor_def]; positivity
  have hτ_lt : secrecyRateThresholdFactor R_1 < secrecyRateThresholdFactor R_2 := by
    rw [secrecyRateThresholdFactor_def, secrecyRateThresholdFactor_def]
    exact rpow_lt_rpow_of_exponent_lt one_lt_two hlt
  have hden1 : 0 < secrecyRateThresholdFactor R_1 * β_I_E + β_I_B := by positivity
  have hden2 : 0 < secrecyRateThresholdFactor R_2 * β_I_E + β_I_B := by positivity
  have hfrac : β_I_B / (secrecyRateThresholdFactor R_2 * β_I_E + β_I_B) <
      β_I_B / (secrecyRateThresholdFactor R_1 * β_I_E + β_I_B) :=
    div_lt_div_of_pos_left hβB hden1 (by nlinarith)
  linarith

-- Section IV-B, Figure 6 (`\label{fig3SOP}`)
/-- Partial interference cancellation monotonicity: for $\mathcal{I} > 0$,
$\sigma_{1,\mathrm{B}}, \sigma_{2,\mathrm{B}} \ne 0$, $\tau > 0$, and $\beta_{I_{\mathrm{E}}} > 0$,
the approximate SOP lower bound $\delta_{\mathrm{B}} \mapsto \widetilde{\mathrm{SOP}}_{\mathrm{L}}(
\tau, \beta_{I_{\mathrm{B}}}(\delta_{\mathrm{B}}), \beta_{I_{\mathrm{E}}})$ is strictly increasing
in $\delta_{\mathrm{B}}$ on $(0, \infty)$ (so reducing $\delta_{\mathrm{B}} \in (0, 1]$ strictly
reduces secrecy outage probability). -/
theorem strictMonoOn_approxSecrecyOutageProbLower_delta
    {I_users μ_B σ_1_B σ_2_B τ β_I_E : ℝ}
    (hI : 0 < I_users) (hσ1 : σ_1_B ≠ 0) (hσ2 : σ_2_B ≠ 0) (hτ : 0 < τ) (hβE : 0 < β_I_E) :
    StrictMonoOn
      (fun δ_B : ℝ ↦
        approxSecrecyOutageProbLower τ
          (inPhaseScaleBeta I_users δ_B μ_B σ_1_B σ_2_B) β_I_E)
      (Ioi 0) := by
  intro δ_1 (hδ1 : 0 < δ_1) δ_2 (hδ2 : 0 < δ_2) hlt
  dsimp only
  let β_1 := inPhaseScaleBeta I_users 1 μ_B σ_1_B σ_2_B
  have hβ1_pos : 0 < β_1 := inPhaseScaleBeta_pos hI zero_lt_one μ_B hσ1 hσ2
  rw [inPhaseScaleBeta_div_delta I_users hδ1 μ_B σ_1_B σ_2_B,
    inPhaseScaleBeta_div_delta I_users hδ2 μ_B σ_1_B σ_2_B,
    approxSecrecyOutageProbLower_def, approxSecrecyOutageProbLower_def]
  have h_beta_lt : β_1 / δ_2 < β_1 / δ_1 := div_lt_div_of_pos_left hβ1_pos hδ1 hlt
  have hden1 : 0 < τ * β_I_E + β_1 / δ_1 := by positivity
  have hden2 : 0 < τ * β_I_E + β_1 / δ_2 := by positivity
  have hfrac : (β_1 / δ_2) / (τ * β_I_E + β_1 / δ_2) <
      (β_1 / δ_1) / (τ * β_I_E + β_1 / δ_1) := by
    rw [div_lt_div_iff₀ hden2 hden1]
    have : (β_1 / δ_2) * (τ * β_I_E) < (β_1 / δ_1) * (τ * β_I_E) :=
      mul_lt_mul_of_pos_right h_beta_lt (mul_pos hτ hβE)
    linarith
  linarith

-- Section IV-B, Figure 7 (`\label{fig4SOP}`)
/-- Legitimate channel scale monotonicity: for $\tau > 0$ and $\beta_{I_{\mathrm{E}}} > 0$, the
approximate SOP lower bound $\beta_{I_{\mathrm{B}}} \mapsto \widetilde{\mathrm{SOP}}_{\mathrm{L}}(
\tau, \beta_{I_{\mathrm{B}}}, \beta_{I_{\mathrm{E}}})$ is strictly decreasing in
$\beta_{I_{\mathrm{B}}}$ on $(0, \infty)$ (so increasing port compactness at the legitimate
receiver reduces secrecy outage probability). -/
theorem strictAntiOn_approxSecrecyOutageProbLower_betaB
    {τ β_I_E : ℝ} (hτ : 0 < τ) (hβE : 0 < β_I_E) :
    StrictAntiOn (fun β_I_B : ℝ ↦ approxSecrecyOutageProbLower τ β_I_B β_I_E) (Ioi 0) := by
  intro β_1 (hβ1 : 0 < β_1) β_2 (hβ2 : 0 < β_2) hlt
  dsimp only
  rw [approxSecrecyOutageProbLower_def, approxSecrecyOutageProbLower_def]
  have hden1 : 0 < τ * β_I_E + β_1 := by positivity
  have hden2 : 0 < τ * β_I_E + β_2 := by positivity
  have hfrac : β_1 / (τ * β_I_E + β_1) < β_2 / (τ * β_I_E + β_2) := by
    rw [div_lt_div_iff₀ hden1 hden2]
    have : β_1 * (τ * β_I_E) < β_2 * (τ * β_I_E) :=
      mul_lt_mul_of_pos_right hlt (mul_pos hτ hβE)
    linarith
  linarith

/-- As the legitimate receiver's residual interference factor $\delta_{\mathrm{B}} \to 0^+$, the
approximate SOP lower bound converges to $0$. -/
theorem tendsto_approxSecrecyOutageProbLower_nhdsGT_zero_delta
    {I_users μ_B σ_1_B σ_2_B τ β_I_E : ℝ}
    (hI : 0 < I_users) (hσ1 : σ_1_B ≠ 0) (hσ2 : σ_2_B ≠ 0) (hτ : 0 ≤ τ) (hβE : 0 < β_I_E) :
    Tendsto
      (fun δ_B : ℝ ↦
        approxSecrecyOutageProbLower τ
          (inPhaseScaleBeta I_users δ_B μ_B σ_1_B σ_2_B) β_I_E)
      (𝓝[>] 0) (𝓝 0) := by
  let β_1 := inPhaseScaleBeta I_users 1 μ_B σ_1_B σ_2_B
  have hβ1_pos : 0 < β_1 := inPhaseScaleBeta_pos hI zero_lt_one μ_B hσ1 hσ2
  let g : ℝ → ℝ := fun δ_B ↦ (τ * β_I_E * δ_B) / (τ * β_I_E * δ_B + β_1)
  have hg_cont : ContinuousAt g 0 := by
    dsimp [g]
    have hden : τ * β_I_E * 0 + β_1 ≠ 0 := by linarith
    fun_prop (disch := exact hden)
  have hg0 : g 0 = 0 := by simp [g]
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h0 := (hg_cont.tendsto).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [hg0] at h0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ_B (hδ : 0 < δ_B)
  dsimp [g]
  rw [inPhaseScaleBeta_div_delta I_users hδ μ_B σ_1_B σ_2_B]
  have hden1 : τ * β_I_E + β_1 / δ_B ≠ 0 := by positivity
  have hden2 : τ * β_I_E * δ_B + β_1 ≠ 0 := by positivity
  rw [approxSecrecyOutageProbLower_eq_div hden1]
  change (τ * β_I_E * δ_B) / (τ * β_I_E * δ_B + β_1) =
    (τ * β_I_E) / (τ * β_I_E + β_1 / δ_B)
  field_simp [hδ.ne', hden1, hden2]

-- Table I (`\label{table1}`), 6 GHz Case III VC configuration
/-- Joint intended-domain non-vacuity check on a concrete $6$ GHz CUMA configuration
($U = 20$ users, $\mathcal{I} = 19$ interferers, $\Omega = 1$, $61 \times 4 = 244$ ports at
Bob with partial interference cancellation $\delta_{\mathrm{B}} = 1/10$ vs baseline
$\delta_{\mathrm{E}} = 1$, target rates $\gamma_{th} = 1$ and $R_{\mathrm{S}} = 1$): all scale
parameters, density normalizations, convolution identities, ergodic rate, outage probability,
and secrecy outage lower-bound improvements hold simultaneously. -/
theorem cuma_table1_6ghz_intended_domain_nonvacuity :
    let I_users : ℝ := 19
    let U : ℝ := 20
    let N_bar : ℕ := 244
    let Ω : ℝ := 1
    let μ_B : ℝ := signalMeanParam N_bar Ω
    let σ_1_B : ℝ := Real.sqrt (signalVarianceParam Ω N_bar (fun _ _ ↦ 0))
    let σ_2_B : ℝ := Real.sqrt (interferenceVarianceParam Ω N_bar (fun _ _ ↦ 0))
    let β_B_base : ℝ := inPhaseScaleBeta I_users 1 μ_B σ_1_B σ_2_B
    let β_B_ic : ℝ := inPhaseScaleBeta I_users (1 / 10) μ_B σ_1_B σ_2_B
    0 < μ_B ∧ 0 < σ_1_B ∧ 0 < σ_2_B ∧ 0 < β_B_base ∧ 0 < β_B_ic ∧
      ∫ z in Ioi (0 : ℝ), approxInPhaseSirPdf β_B_ic z = 1 ∧
      totalSirConvolutionPdf (approxInPhaseSirPdf β_B_ic) (approxInPhaseSirPdf β_B_ic) 1 =
        approxTotalSirPdf β_B_ic 1 ∧
      exactErgodicRate U (σ_2_B ^ 2) (approxTotalSirPdf β_B_ic) =
        approxErgodicRate U (σ_2_B ^ 2) β_B_ic ∧
      0 < approxErgodicRate U (σ_2_B ^ 2) β_B_ic ∧
      approxOutageProb 1 (σ_2_B ^ 2) β_B_ic ∈ Ico (0 : ℝ) 1 ∧
      approxSecrecyOutageProbLower (secrecyRateThresholdFactor 1) β_B_ic β_B_base <
        approxSecrecyOutageProbLower (secrecyRateThresholdFactor 1) β_B_base β_B_base ∧
      approxSecrecyOutageProbLower (secrecyRateThresholdFactor 1) β_B_base β_B_base = 2 / 3 := by
  dsimp only
  have hI : (0 : ℝ) < 19 := by norm_num
  have hU : (0 : ℝ) < 20 := by norm_num
  have hN : 0 < (244 : ℕ) := by norm_num
  have hΩ : (0 : ℝ) < 1 := zero_lt_one
  have hμ : 0 < signalMeanParam 244 1 := signalMeanParam_pos hN hΩ
  have hσ1_sq : 0 < signalVarianceParam 1 244 (fun _ _ ↦ 0) :=
    signalVarianceParam_uncorrelated_pos hΩ hN
  have hσ2_sq : 0 < interferenceVarianceParam 1 244 (fun _ _ ↦ 0) := by
    rw [interferenceVarianceParam_of_uncorrelated]
    positivity
  have hσ1 : 0 < Real.sqrt (signalVarianceParam 1 244 (fun _ _ ↦ 0)) :=
    Real.sqrt_pos.mpr hσ1_sq
  have hσ2 : 0 < Real.sqrt (interferenceVarianceParam 1 244 (fun _ _ ↦ 0)) :=
    Real.sqrt_pos.mpr hσ2_sq
  let μ_B := signalMeanParam 244 1
  let σ_1_B := Real.sqrt (signalVarianceParam 1 244 (fun _ _ ↦ 0))
  let σ_2_B := Real.sqrt (interferenceVarianceParam 1 244 (fun _ _ ↦ 0))
  have hβ_base : 0 < inPhaseScaleBeta 19 1 μ_B σ_1_B σ_2_B :=
    inPhaseScaleBeta_pos hI zero_lt_one μ_B hσ1.ne' hσ2.ne'
  have hβ_ic : 0 < inPhaseScaleBeta 19 (1 / 10) μ_B σ_1_B σ_2_B :=
    inPhaseScaleBeta_pos hI (by norm_num) μ_B hσ1.ne' hσ2.ne'
  have hτ_pos : 0 < secrecyRateThresholdFactor 1 := by
    rw [secrecyRateThresholdFactor_def]; positivity
  refine ⟨hμ, hσ1, hσ2, hβ_base, hβ_ic,
    integral_approxInPhaseSirPdf_Ioi hβ_ic,
    totalSirConvolutionPdf_approxInPhaseSirPdf hβ_ic zero_lt_one,
    proposition_3_approxErgodicRate_eq_integral 20 (sq_pos_of_pos hσ2) hβ_ic,
    approxErgodicRate_pos hU (sq_pos_of_pos hσ2) hβ_ic,
    approxOutageProb_mem_Ico zero_le_one (sq_nonneg σ_2_B) hβ_ic,
    ?_, ?_⟩
  · exact strictMonoOn_approxSecrecyOutageProbLower_delta hI hσ1.ne' hσ2.ne' hτ_pos hβ_base
      (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one (by norm_num)
  · rw [approxSecrecyOutageProbLower_self hτ_pos.le hβ_base, secrecyRateThresholdFactor_def]
    norm_num

private lemma correlated_grid_rho_1_2_gt_inv_sqrt_two :
    1 / Real.sqrt 2 < |portCorrelation 3 2 (1 / 3) (1 / 6) 1 2| := by
  have hc11 : portCoord1 3 1 = 1 := by
    rw [portCoord1_def]; norm_num
  have hc21 : portCoord2 3 1 = 1 := by
    rw [portCoord2_def, hc11]; norm_num
  have hc12 : portCoord1 3 2 = 2 := by
    rw [portCoord1_def]; norm_num
  have hc22 : portCoord2 3 2 = 1 := by
    rw [portCoord2_def, hc12]; norm_num
  have hdist : portNormalizedDistance 3 2 (1 / 3) (1 / 6) 1 2 = 1 / 6 := by
    rw [portNormalizedDistance_def, hc11, hc21, hc12, hc22]
    push_cast
    rw [show (((1 : ℝ) - 2) * (1 / 3) / (3 - 1)) ^ 2 +
        (((1 : ℝ) - 1) * (1 / 6) / (2 - 1)) ^ 2 = (1 / 6 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have harg : 2 * π * portNormalizedDistance 3 2 (1 / 3) (1 / 6) 1 2 = π / 3 := by
    rw [hdist]; ring
  have hne : π / 3 ≠ 0 := by positivity
  have hval : portCorrelation 3 2 (1 / 3) (1 / 6) 1 2 = 3 * Real.sqrt 3 / (2 * π) := by
    rw [portCorrelation_def, harg, Real.sinc_of_ne_zero hne, Real.sin_pi_div_three]
    field_simp [pi_ne_zero]
  rw [hval, abs_of_pos (by positivity)]
  rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by positivity)]
  have hsq : (1 * (2 * π)) ^ 2 < (3 * Real.sqrt 3 * Real.sqrt 2) ^ 2 := by
    have hrhs : (3 * Real.sqrt 3 * Real.sqrt 2) ^ 2 = 54 := by
      calc
        (3 * Real.sqrt 3 * Real.sqrt 2) ^ 2 =
            9 * (Real.sqrt 3) ^ 2 * (Real.sqrt 2) ^ 2 := by ring
        _ = 54 := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
            norm_num
    have hpi : π ^ 2 < 3.15 ^ 2 :=
      pow_lt_pow_left₀ Real.pi_lt_d2 pi_pos.le (by norm_num)
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private lemma correlated_grid_distinct_ports_pos_lt_one {k m : ℕ}
    (hk : k ∈ Set.Icc 1 6) (hm : m ∈ Set.Icc 1 6) (hkm : k ≠ m) :
    0 < portCorrelation 3 2 (1 / 3) (1 / 6) k m ∧
      portCorrelation 3 2 (1 / 3) (1 / 6) k m < 1 ∧
      0 < portCovariance 1 (portCorrelation 3 2 (1 / 3) (1 / 6) k m) := by
  have hN1 : 0 < (3 : ℕ) := by norm_num
  have hk1 : 1 ≤ k := hk.1
  have hk2 : k ≤ 6 := hk.2
  have hm1 : 1 ≤ m := hm.1
  have hm2 : m ≤ 6 := hm.2
  have hb1k := portCoord1_bounds hN1 k
  have hb2k := portCoord2_bounds hN1 hk1 (by omega : k ≤ 3 * 2)
  have hb1m := portCoord1_bounds hN1 m
  have hb2m := portCoord2_bounds hN1 hm1 (by omega : m ≤ 3 * 2)
  have hlin_k := portLinearIndex_portCoord hN1 hk1
  have hlin_m := portLinearIndex_portCoord hN1 hm1
  have hcoord_ne : portCoord1 3 k ≠ portCoord1 3 m ∨ portCoord2 3 k ≠ portCoord2 3 m := by
    by_contra h
    push Not at h
    exact hkm (by rw [← hlin_k, ← hlin_m, h.1, h.2])
  let s : ℝ :=
    (((portCoord1 3 k : ℝ) - (portCoord1 3 m : ℝ)) * (1 / 3) / ((3 : ℕ) - 1)) ^ 2 +
      (((portCoord2 3 k : ℝ) - (portCoord2 3 m : ℝ)) * (1 / 6) / ((2 : ℕ) - 1)) ^ 2
  have hs_pos : 0 < s := by
    dsimp [s]
    rcases hcoord_ne with h1 | h2
    · have hne : ((portCoord1 3 k : ℝ) - (portCoord1 3 m : ℝ)) * (1 / 3) / ((3 : ℕ) - 1) ≠ 0 := by
        have hsub : (portCoord1 3 k : ℝ) - (portCoord1 3 m : ℝ) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast h1)
        norm_num [hsub]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne) (sq_nonneg _)
    · have hne : ((portCoord2 3 k : ℝ) - (portCoord2 3 m : ℝ)) * (1 / 6) / ((2 : ℕ) - 1) ≠ 0 := by
        have hsub : (portCoord2 3 k : ℝ) - (portCoord2 3 m : ℝ) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast h2)
        norm_num [hsub]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hne)
  have hs_lt : s < (1 / 2 : ℝ) ^ 2 := by
    have hk1' : (1 : ℝ) ≤ portCoord1 3 k ∧ (portCoord1 3 k : ℝ) ≤ 3 :=
      ⟨by exact_mod_cast hb1k.1, by exact_mod_cast hb1k.2⟩
    have hm1' : (1 : ℝ) ≤ portCoord1 3 m ∧ (portCoord1 3 m : ℝ) ≤ 3 :=
      ⟨by exact_mod_cast hb1m.1, by exact_mod_cast hb1m.2⟩
    have hk2' : (1 : ℝ) ≤ portCoord2 3 k ∧ (portCoord2 3 k : ℝ) ≤ 2 :=
      ⟨by exact_mod_cast hb2k.1, by exact_mod_cast hb2k.2⟩
    have hm2' : (1 : ℝ) ≤ portCoord2 3 m ∧ (portCoord2 3 m : ℝ) ≤ 2 :=
      ⟨by exact_mod_cast hb2m.1, by exact_mod_cast hb2m.2⟩
    have hd1 : ((portCoord1 3 k : ℝ) - (portCoord1 3 m : ℝ)) ^ 2 ≤ 4 := by nlinarith
    have hd2 : ((portCoord2 3 k : ℝ) - (portCoord2 3 m : ℝ)) ^ 2 ≤ 1 := by nlinarith
    dsimp [s]
    norm_num
    nlinarith
  have hd_pos : 0 < portNormalizedDistance 3 2 (1 / 3) (1 / 6) k m := by
    rw [portNormalizedDistance_def]; exact Real.sqrt_pos.mpr hs_pos
  have hd_lt : portNormalizedDistance 3 2 (1 / 3) (1 / 6) k m < 1 / 2 := by
    rw [portNormalizedDistance_def]
    calc
      Real.sqrt s < Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt hs_pos.le hs_lt
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have hx_pos : 0 < 2 * π * portNormalizedDistance 3 2 (1 / 3) (1 / 6) k m := by positivity
  have hx_lt_pi : 2 * π * portNormalizedDistance 3 2 (1 / 3) (1 / 6) k m < π := by
    nlinarith [pi_pos]
  have hρ_pos : 0 < portCorrelation 3 2 (1 / 3) (1 / 6) k m := by
    rw [portCorrelation_def, Real.sinc_of_ne_zero hx_pos.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hx_pos hx_lt_pi) hx_pos
  have hρ_lt1 : portCorrelation 3 2 (1 / 3) (1 / 6) k m < 1 := by
    rw [portCorrelation_def, Real.sinc_of_ne_zero hx_pos.ne', div_lt_one hx_pos]
    exact Real.sin_lt hx_pos
  exact ⟨hρ_pos, hρ_lt1, portCovariance_pos zero_lt_one hρ_pos hρ_lt1⟩

-- Correlated 3 x 2 2D FAS configuration (W_1 = 1/3, W_2 = 1/6, N_bar = 6)
/-- Joint intended-domain non-vacuity check on a genuinely correlated compact $3 \times 2$ 2D FAS
array ($W_1 = 1/3$, $W_2 = 1/6$, $\overline{N} = 6$, $\Omega = 1$, $U = 20$, $\mathcal{I} = 19$):
adjacent ports $(1, 2)$ satisfy $|\rho_{1,2}| > 1/\sqrt{2}$ (placing $-a^2/(2b) =
-\rho_{1,2}^2/(1 - \rho_{1,2}^2) < -1$ strictly outside the unit convergence disk of
`ordinaryHypergeometric` and exercising `Real.ordinaryHypergeometricPfaff` and Price's theorem
`portCovariance_eq_elementary`), all distinct port pairs satisfy $0 < \rho_{k,m} < 1$ and
$0 < \mathrm{portCovariance}\ 1\ \rho_{k,m}$, both `signalVarianceParam` and
`interferenceVarianceParam` are strictly positive, and all main channel, performance,
product-measure, and secrecy theorems hold simultaneously. -/
theorem cuma_correlated_2d_fas_intended_domain_nonvacuity :
    let I_users : ℝ := 19
    let U : ℝ := 20
    let N_1 : ℕ := 3
    let N_2 : ℕ := 2
    let N_bar : ℕ := 6
    let W_1 : ℝ := 1 / 3
    let W_2 : ℝ := 1 / 6
    let Ω : ℝ := 1
    let ρ : ℕ → ℕ → ℝ := portCorrelation N_1 N_2 W_1 W_2
    let μ_B : ℝ := signalMeanParam N_bar Ω
    let σ_1_B : ℝ := Real.sqrt (signalVarianceParam Ω N_bar ρ)
    let σ_2_B : ℝ := Real.sqrt (interferenceVarianceParam Ω N_bar ρ)
    let β_B_base : ℝ := inPhaseScaleBeta I_users 1 μ_B σ_1_B σ_2_B
    let β_B_ic : ℝ := inPhaseScaleBeta I_users (1 / 10) μ_B σ_1_B σ_2_B
    1 / Real.sqrt 2 < |ρ 1 2| ∧
      1 < (ρ 1 2) ^ 2 / (1 - (ρ 1 2) ^ 2) ∧
      portCovariance Ω (ρ 1 2) =
        (Ω / (4 * π)) *
          (Real.sqrt (1 - (ρ 1 2) ^ 2) - 1 + ρ 1 2 * (π / 2 + Real.arcsin (ρ 1 2))) ∧
      (∀ k ∈ Icc 1 N_bar, ∀ m ∈ Icc 1 N_bar, k ≠ m →
        0 < ρ k m ∧ ρ k m < 1 ∧ 0 < portCovariance Ω (ρ k m)) ∧
      0 < signalVarianceParam Ω N_bar ρ ∧
      0 < interferenceVarianceParam Ω N_bar ρ ∧
      0 < μ_B ∧ 0 < σ_1_B ∧ 0 < σ_2_B ∧ 0 < β_B_base ∧ 0 < β_B_ic ∧
      ∫ z in Ioi (0 : ℝ), approxInPhaseSirPdf β_B_ic z = 1 ∧
      totalSirConvolutionPdf (approxInPhaseSirPdf β_B_ic) (approxInPhaseSirPdf β_B_ic) 1 =
        approxTotalSirPdf β_B_ic 1 ∧
      ∫ x in Ioo (0 : ℝ) 1, approxTotalSirPdf β_B_ic x = approxTotalSirCdf β_B_ic 1 ∧
      exactErgodicRate U (σ_2_B ^ 2) (approxTotalSirPdf β_B_ic) =
        approxErgodicRate U (σ_2_B ^ 2) β_B_ic ∧
      0 < approxErgodicRate U (σ_2_B ^ 2) β_B_ic ∧
      exactOutageProb (approxTotalSirCdf β_B_ic) 1 (σ_2_B ^ 2) =
        approxOutageProb 1 (σ_2_B ^ 2) β_B_ic ∧
      approxOutageProb 1 (σ_2_B ^ 2) β_B_ic ∈ Ico (0 : ℝ) 1 ∧
      exactSecrecyOutageProbLower (approxTotalSirCdf β_B_ic) (approxTotalSirPdf β_B_base)
        (secrecyRateThresholdFactor 1) =
        approxSecrecyOutageProbLower (secrecyRateThresholdFactor 1) β_B_ic β_B_base ∧
      approxSecrecyOutageProbLower (secrecyRateThresholdFactor 1) β_B_ic β_B_base ≤
        exactSecrecyOutageProb (approxTotalSirCdf β_B_ic) (approxTotalSirPdf β_B_base)
          (secrecyRateThresholdFactor 1) ∧
      ((ProbabilityTheory.expMeasure (β_B_ic⁻¹)).prod
        (ProbabilityTheory.expMeasure (β_B_base⁻¹))).real
        {p : ℝ × ℝ | p.1 < secrecyRateThresholdFactor 1 * p.2} =
        approxSecrecyOutageProbLower (secrecyRateThresholdFactor 1) β_B_ic β_B_base ∧
      ((ProbabilityTheory.expMeasure (β_B_ic⁻¹)).prod
        (ProbabilityTheory.expMeasure (β_B_base⁻¹))).real
        {p : ℝ × ℝ | secrecyRate p.1 p.2 < 1} =
        exactSecrecyOutageProb (approxTotalSirCdf β_B_ic) (approxTotalSirPdf β_B_base)
          (secrecyRateThresholdFactor 1) ∧
      approxSecrecyOutageProbLower (secrecyRateThresholdFactor 1) β_B_ic β_B_base <
        approxSecrecyOutageProbLower (secrecyRateThresholdFactor 1) β_B_base β_B_base ∧
      approxSecrecyOutageProbLower (secrecyRateThresholdFactor 1) β_B_base β_B_base = 2 / 3 := by
  dsimp only
  let ρ : ℕ → ℕ → ℝ := portCorrelation 3 2 (1 / 3) (1 / 6)
  have h12 := correlated_grid_distinct_ports_pos_lt_one
    (⟨by norm_num, by norm_num⟩ : (1 : ℕ) ∈ Set.Icc 1 6)
    (⟨by norm_num, by norm_num⟩ : (2 : ℕ) ∈ Set.Icc 1 6) (by norm_num)
  have h12_gt : 1 / Real.sqrt 2 < |ρ 1 2| := correlated_grid_rho_1_2_gt_inv_sqrt_two
  have h12_abs : |ρ 1 2| < 1 := abs_lt.mpr ⟨by linarith [h12.1], h12.2.1⟩
  have h12_pfaff : 1 < (ρ 1 2) ^ 2 / (1 - (ρ 1 2) ^ 2) := by
    have hpos : 0 < ρ 1 2 := h12.1
    have hgt : 1 / Real.sqrt 2 < ρ 1 2 := by rwa [abs_of_pos hpos] at h12_gt
    have hsq_gt : 1 / 2 < (ρ 1 2) ^ 2 := by
      calc
        (1 / 2 : ℝ) = (1 / Real.sqrt 2) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        _ < (ρ 1 2) ^ 2 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    have hsq_lt : (ρ 1 2) ^ 2 < 1 := by nlinarith [h12.2.1]
    exact (one_lt_div (by linarith)).mpr (by linarith)
  have hall : ∀ k ∈ Set.Icc 1 6, ∀ m ∈ Set.Icc 1 6, k ≠ m →
      0 < ρ k m ∧ ρ k m < 1 ∧ 0 < portCovariance 1 (ρ k m) :=
    fun k hk m hm hkm ↦ correlated_grid_distinct_ports_pos_lt_one hk hm hkm
  have hσ2_sq : 0 < interferenceVarianceParam 1 6 ρ := by
    rw [interferenceVarianceParam_def]
    have hsum : 0 ≤ ∑ m ∈ Finset.Icc 2 6, ∑ k ∈ Finset.Icc 1 (m - 1), ρ k m := by
      refine Finset.sum_nonneg fun m hm ↦ Finset.sum_nonneg fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hm hk
      exact (hall k (⟨hk.1, by omega⟩ : k ∈ Set.Icc 1 6)
        m (⟨by omega, hm.2⟩ : m ∈ Set.Icc 1 6) (by omega)).1.le
    positivity
  have hσ1_sq : 0 < signalVarianceParam 1 6 ρ := by
    rw [signalVarianceParam_def]
    have hpi : 0 < 1 - 1 / π := by
      rw [sub_pos, div_lt_iff₀ pi_pos, one_mul]
      linarith [two_le_pi]
    have hsum : 0 ≤ ∑ m ∈ Finset.Icc 2 6, ∑ k ∈ Finset.Icc 1 (m - 1), portCovariance 1 (ρ k m) := by
      refine Finset.sum_nonneg fun m hm ↦ Finset.sum_nonneg fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hm hk
      exact (hall k (⟨hk.1, by omega⟩ : k ∈ Set.Icc 1 6)
        m (⟨by omega, hm.2⟩ : m ∈ Set.Icc 1 6) (by omega)).2.2.le
    positivity
  have hI : (0 : ℝ) < 19 := by norm_num
  have hU : (0 : ℝ) < 20 := by norm_num
  have hN : 0 < (6 : ℕ) := by norm_num
  have hΩ : (0 : ℝ) < 1 := zero_lt_one
  have hμ : 0 < signalMeanParam 6 1 := signalMeanParam_pos hN hΩ
  have hσ1 : 0 < Real.sqrt (signalVarianceParam 1 6 ρ) := Real.sqrt_pos.mpr hσ1_sq
  have hσ2 : 0 < Real.sqrt (interferenceVarianceParam 1 6 ρ) := Real.sqrt_pos.mpr hσ2_sq
  let μ_B := signalMeanParam 6 1
  let σ_1_B := Real.sqrt (signalVarianceParam 1 6 ρ)
  let σ_2_B := Real.sqrt (interferenceVarianceParam 1 6 ρ)
  have hβ_base : 0 < inPhaseScaleBeta 19 1 μ_B σ_1_B σ_2_B :=
    inPhaseScaleBeta_pos hI zero_lt_one μ_B hσ1.ne' hσ2.ne'
  have hβ_ic : 0 < inPhaseScaleBeta 19 (1 / 10) μ_B σ_1_B σ_2_B :=
    inPhaseScaleBeta_pos hI (by norm_num) μ_B hσ1.ne' hσ2.ne'
  have hτ_pos : 0 < secrecyRateThresholdFactor 1 := by
    rw [secrecyRateThresholdFactor_def]; positivity
  refine ⟨h12_gt, h12_pfaff, portCovariance_eq_elementary hΩ h12_abs, hall,
    hσ1_sq, hσ2_sq, hμ, hσ1, hσ2, hβ_base, hβ_ic,
    integral_approxInPhaseSirPdf_Ioi hβ_ic,
    totalSirConvolutionPdf_approxInPhaseSirPdf hβ_ic zero_lt_one,
    approxTotalSirCdf_eq_integral hβ_ic zero_le_one,
    proposition_3_approxErgodicRate_eq_integral 20 (sq_pos_of_pos hσ2) hβ_ic,
    approxErgodicRate_pos hU (sq_pos_of_pos hσ2) hβ_ic,
    proposition_4_approxOutageProb 1 (σ_2_B ^ 2)
      (inPhaseScaleBeta 19 (1 / 10) μ_B σ_1_B σ_2_B),
    approxOutageProb_mem_Ico zero_le_one (sq_nonneg σ_2_B) hβ_ic,
    proposition_5_approxSecrecyOutageProbLower_eq_integral hτ_pos.le hβ_ic hβ_base,
    approxSecrecyOutageProbLower_le_approxSecrecyOutageProb
      (one_le_secrecyRateThresholdFactor zero_le_one) hβ_ic hβ_base,
    expMeasure_prod_sopLower_eq hτ_pos.le hβ_ic hβ_base,
    expMeasure_prod_sop_eq zero_lt_one hβ_ic hβ_base,
    ?_, ?_⟩
  · exact strictMonoOn_approxSecrecyOutageProbLower_delta hI hσ1.ne' hσ2.ne' hτ_pos hβ_base
      (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one (by norm_num)
  · rw [approxSecrecyOutageProbLower_self hτ_pos.le hβ_base, secrecyRateThresholdFactor_def]
    norm_num

end Papers.arxiv_2409_15164

end
