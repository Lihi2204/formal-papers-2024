# Reliable and Secure Communications Through Compact Ultra-Massive Antenna Arrays

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2409.15164v1` (*Reliable and Secure Communications Through Compact
Ultra-Massive Antenna Arrays* by José David Vega-Sánchez, Henry Ramiro Carvajal Mora, Nathaly
Verónica Orozco Garzón, and F. J. López-Martínez).

## Source & Attribution

- **Title**: *Reliable and Secure Communications Through Compact Ultra-Massive Antenna Arrays*
- **Author(s)**: José David Vega-Sánchez, Henry Ramiro Carvajal Mora, Nathaly Verónica Orozco Garzón, F. J. López-Martínez
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2409.15164 (`arXiv:2409.15164v1`); arXiv cs.IT (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

All definitions, propositions, intermediate integral evaluations, and analytical properties in
Sections II, III, IV, and the Appendix of `arXiv:2409.15164v1` are formalized inside
`namespace Papers.arxiv_2409_15164` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms, no megatheorems, and no open-conjecture
hypotheses. Monte Carlo simulation plots in Section IV are represented by analytical theorems
establishing the qualitative monotonicity, scaling, asymptotic-limit, and non-vacuity properties
illustrated by those figures on both the Table I ($6$ GHz) CUMA parameter settings and a correlated
$3 \times 2$ compact 2D FAS array.

Canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` are used throughout:

- `Real.sinc` (`PaperLib.Analysis.SpecialFunctions.Sinc`,
  `Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc`) for the 2D Jakes spatial correlation
  $j_0(x) = \sin(x)/x$ in Equation (10).
- `Real.ordinaryHypergeometricPfaff`
  (`PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension`) and
  `ordinaryHypergeometric` (`Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric`) for Gauss's
  hypergeometric function ${}_2F_1$ in the auxiliary function $\mathcal{W}(a, b, c)$ of Equations
  (8)–(9), ensuring convergent evaluation across compact and very-compact CUMA regimes where
  $|\rho_{k,m}| \ge 1/\sqrt{2}$ (i.e. $-a^2/(2b) \le -1$), alongside Price's-theorem elementary
  reduction `portCovariance_eq_elementary`.
- `Real.whittakerM` (`PaperLib.Analysis.SpecialFunctions.Whittaker`) and `Real.kummerM`
  (`PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics`) for Whittaker's $M$
  function $\mathcal{M}_{a,b}(t)$ and Kummer's confluent hypergeometric function ${}_1F_1$ in
  Equation (5) and the Appendix Proof of Proposition 1.
- `ProbabilityTheory.gammaPDFReal`, `ProbabilityTheory.gammaMeasure`
  (`Mathlib.Probability.Distributions.Gamma`, `TauCeti.Probability.Distributions.Gamma.Basic`,
  `TauCeti.Probability.Distributions.Gamma.PDF`), `ProbabilityTheory.exponentialPDFReal`,
  `ProbabilityTheory.expMeasure` (`Mathlib.Probability.Distributions.Exponential`,
  `TauCeti.Probability.Distributions.Exponential.Basic`), and `ProbabilityTheory.beta`
  (`TauCeti.Analysis.SpecialFunctions.Beta`) for the Gamma($1/2, \beta_{I_i}$) and
  Exponential / Gamma($1, \beta_{I_i}$) SIR approximations, measure convolutions, and exact
  Beta-integral convolutions.
- `Real.upperIncompleteGamma` (`PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma`) for
  the upper incomplete gamma function $\Gamma(s, x) = \int_x^\infty t^{s-1} e^{-t}\,dt$ in the
  approximate SIR CDF (Equation (19)), ergodic rate (Equation (20)), outage probability
  (Equation (21)), and Appendix integral $I_4$ (Equation (33)).

## Formalization Notes

Three minor algebraic discrepancies in the Appendix derivations of `arXiv:2409.15164v1`
(`mainFile.tex`) are documented below alongside their compiling
standard-Lean-axioms counterexamples and repaired statements in
`Papers/arxiv_2409_15164/ChannelStatistics.lean`:

1. **Leading small-$z$ asymptotic coefficient $a_0$ in Appendix Equation (25)** (`mainFile.tex:570`):
   Expanding $\mathcal{M}_{-(2\mathcal{I}+1)/4, -1/4}(t) = t^{1/4} e^{-t/2} {}_1F_1((\mathcal{I}+1)/2,
   1/2; t)$ in Equation (5) as $z \to 0^+$ (where the factor $2^{(2\mathcal{I}+1)/4}$ cancels
   against $2^{\mathcal{I}/2}$ in the prefactor and $2^{1/4}$ from $t^{1/4}$) gives exponent
   $b_0 = -1/2$ and exact leading coefficient
   $$a_0^{\mathrm{exact}} = \frac{\exp\!\left(-\frac{\mu_i^2}{2\sigma_{1,i}^2}\right)
   \Gamma\!\left(\frac{\mathcal{I}+1}{2}\right) \sigma_{2,i} \delta_i^{1/2}}{
   \left(\Gamma\!\left(\frac{\mathcal{I}}{2}\right)\right)^2 \sigma_{1,i}},$$
   whereas Appendix Equation (25) prints $\frac{\mathcal{I}}{2\Gamma(\mathcal{I}/2)}$ in place
   of $\frac{\Gamma((\mathcal{I}+1)/2)}{(\Gamma(\mathcal{I}/2))^2}$ (note
   $\Gamma((\mathcal{I}+1)/2)/\Gamma(\mathcal{I}/2) \sim \sqrt{\mathcal{I}/2}$ as
   $\mathcal{I} \to \infty$ by Stirling's formula, whereas Equation (25) writes $\mathcal{I}/2$).
   - Counterexample: `Papers.arxiv_2409_15164.inPhaseAsymptoticCoeffPaper_ne_exact_at_two` proves
     `inPhaseAsymptoticCoeffPaper 2 1 1 1 1 ≠ exactInPhaseAsymptoticCoeff 2 1 1 1 1`
     ($a_0 = e^{-1/2}$ whereas $a_0^{\mathrm{exact}} = \frac{\sqrt{\pi}}{2}e^{-1/2}$).
   - Repaired statements: `Papers.arxiv_2409_15164.tendsto_sqrt_mul_exactInPhaseSirPdf_nhdsGT_zero`
     proves $\lim_{z \to 0^+} z^{1/2} f_{Z_{I_i}}(z) = a_0^{\mathrm{exact}}$,
     `Papers.arxiv_2409_15164.inPhaseAsymptoticCoeffPaper_eq_ratio_mul_exact` relates $a_0$ and
     $a_0^{\mathrm{exact}}$, `Papers.arxiv_2409_15164.proposition_1_asymptotic_matching` verifies
     the paper's matching $\widetilde{a}_0(1/2, \beta_{I_i}) = a_0$ yielding Equation (17), and
     `Papers.arxiv_2409_15164.tendsto_sqrt_mul_repairedApproxInPhaseSirPdf_nhdsGT_zero` proves exact
     small-$z$ asymptotic matching with `repairedInPhaseScaleBeta`.

2. **Intermediate integral $I_1$ in Appendix Equation (28)** (`mainFile.tex:596`):
   Matching the Gamma parameters in Equations (26)–(27) with Equation (25) determines
   $\alpha_{I_i} = 1/2$ and $\beta_{I_i} = (a_0\sqrt{\pi})^{-2}$ (Equation (17)), directly
   producing Equation (16). Appendix Equation (28) then inserts a Mellin-convolution step with
   `[11, Eq. (34)]` and `[11, Eq. (70)]` even though $f_{Z_{I_i}}(z)$ in Equation (5) is
   already the marginal SIR density, yielding an algebraic power
   $z^{-1/2}\bigl(\frac{2\delta_i z + \sigma_{2,i}^2 \beta_{I_i}}{2\delta_i \beta_{I_i}}\bigr)^{-(\mathcal{I}-1)/2}$
   rather than $\exp(-z/\beta_{I_i})$.
   - Counterexample: `Papers.arxiv_2409_15164.appendixEq28Rhs_ne_approxInPhaseSirPdf` proves
     `appendixEq28Rhs 3 1 1 1 1 ≠ approxInPhaseSirPdf 1 1` (evaluating to $\frac{2}{3\sqrt{2}\pi}$
     versus $\frac{e^{-1}}{\sqrt{\pi}}$).
   - Repaired statements: `Papers.arxiv_2409_15164.appendixIntegralI1_eq` evaluates $I_1$ in closed
     form for all $\mathcal{I} > 1$, $\delta_i > 0$, $\sigma_{2,i} \ne 0$, $\beta_{I_i} > 0$, and
     $z \ge 0$, while `Papers.arxiv_2409_15164.proposition_1_asymptotic_matching` establishes the
     direct Gamma($1/2, \beta_{I_i}$) substitution yielding Equation (16).

3. **Convolution small-$z_i$ exponent $d_0$ in Appendix Equation (30)** (`mainFile.tex:618`):
   In the proof of Proposition 2, the small-$z_i$ power-law exponent of the convolution of two Gamma
   densities with shapes $\alpha_{I_i}^1, \alpha_{I_i}^2$ is printed as
   $d_0 = 1 + \sum_{j=1}^2 \alpha_{I_i}^j$, whereas scaling the Beta convolution integral
   $\int_0^{z_i} x^{\alpha_1 - 1}(z_i - x)^{\alpha_2 - 1}\,dx = B(\alpha_1, \alpha_2) z_i^{\alpha_1 + \alpha_2 - 1}$
   gives $d_0^{\mathrm{repaired}} = \sum_{j=1}^2 \alpha_{I_i}^j - 1$. At
   $\alpha_{I_i}^1 = \alpha_{I_i}^2 = 1/2$, the printed formula gives $d_0 = 2$ whereas the repaired
   formula gives $d_0^{\mathrm{repaired}} = 0$, matching $\widetilde{d}_0 = \alpha_i - 1 = 0$ in
   Equation (29) to yield $\alpha_i = 1$.
   - Counterexample: `Papers.arxiv_2409_15164.convAsymptoticExpPaper_ne_zero_at_half` proves
     `convAsymptoticExpPaper (1 / 2) (1 / 2) ≠ gammaAsymptoticExp 1`.
   - Repaired statements:
     `Papers.arxiv_2409_15164.tendsto_rpow_neg_mul_totalSirConvolutionPdf_gammaShapeScalePdf_nhdsGT_zero`
     proves the exact small-$z_i$ limit
     $\lim_{z_i \to 0^+} z_i^{-(\alpha_1 + \alpha_2 - 1)} (f_{\alpha_1, \beta_1} * f_{\alpha_2, \beta_2})(z_i) = c_0$
     for all $\alpha_1, \beta_1, \alpha_2, \beta_2 > 0$,
     `Papers.arxiv_2409_15164.proposition_2_asymptotic_matching` verifies the asymptotic matching
     to $\alpha_i = 1, \beta_i = \beta_I$, and
     `Papers.arxiv_2409_15164.totalSirConvolutionPdf_approxInPhaseSirPdf` proves that the
     convolution in Equation (13) of two Equation (16) densities equals Equation (18) identically
     for all $z_i > 0$.

Two source-text conventions in `mainFile.tex` are also preserved verbatim in the formalization:
- Equation (4) omits an outer square on the interference sum $\xi^{u_i}$ (`interferenceFactor` in
  `Papers/arxiv_2409_15164/SystemModel.lean` follows the printed sum literally).
- Section III-A scales the SIR inside $\log_2(1 + z_{\mathrm{B}} / \sigma_{2,\mathrm{B}}^2)$ and
  $z_{th} = (2^{\gamma_{th}} - 1)\sigma_{2,\mathrm{B}}^2$ by $\sigma_{2,\mathrm{B}}^2$ (Equations
  (14)–(15)), whereas Section III-B defines $C_{u_i} = \log_2(1 + z_i)$ without dividing by
  $\sigma_{2,i}^2$ (Equation (22)).

## Section-to-Module Mapping

| Paper Section / Result | Source Equations / Labels | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Section II: Multi-user CUMA MIMO signal model, I/Q port activation, SINR & interference-limited SIR | Eqs. (1)–(4) (`cumaeq1`–`cumaeq4`) | `Papers/arxiv_2409_15164/SystemModel.lean` | `effectiveChannel`, `receivedSignalVector`, `receivedSignalVector_eq_total_sum`, `inPhaseSignal`, `quadratureSignal`, `aggregatedSignal`, `inPhaseSinr`, `inPhaseSir`, `inPhaseSinr_zero_noise`, `tendsto_inPhaseSinr_nhds_zero_noise`, `desiredSignalFactor`, `interferenceFactor` |
| Section II: 2D FAS port bijection, Jakes correlation, Pfaff hypergeometric covariance & exact SIR densities | Eqs. (5)–(13) (`cumaeq5`, `cumaeq12`, `cumaeq6`–`cumaeq9`, `eq6cuma`, `cumaeq11`) | `Papers/arxiv_2409_15164/SystemModel.lean` | `portCoord1`, `portCoord2`, `portLinearIndex`, `portCoord2_bounds`, `portLinearIndex_portCoord`, `portCoord_portLinearIndex`, `portCorrelation`, `portCorrelation_pos`, `abs_portCorrelation_lt_one`, `hypergeomAuxW`, `portCovariance`, `portCovariance_eq_elementary`, `portCovariance_pos`, `interferenceVarianceParam`, `signalVarianceParam`, `signalMeanParam`, `real_whittakerM_eq_kummerM`, `exactInPhaseSirPdf`, `totalSirConvolutionPdf` |
| Section III-A.2 & Appendix: Proposition 1 (in-phase SIR Gamma($1/2, \beta_{I_i}$) approximation) | Proposition 1 (`Propos1`), Eqs. (16)–(17) (`eq11cuma`–`eq12cuma`), Appendix Eqs. (25)–(28) (`eq1AP`–`eq4AP`) | `Papers/arxiv_2409_15164/ChannelStatistics.lean` | `inPhaseScaleBeta`, `inPhaseScaleBeta_pos`, `inPhaseScaleBeta_div_delta`, `approxInPhaseSirPdf`, `approxInPhaseSirPdf_eq_gammaPDFReal`, `integral_approxInPhaseSirPdf_Ioi`, `tendsto_rpow_neg_mul_whittakerM_nhdsGT_zero`, `exactInPhaseAsymptoticCoeff`, `exactInPhaseAsymptoticCoeff_pos`, `tendsto_sqrt_mul_exactInPhaseSirPdf_nhdsGT_zero`, `inPhaseAsymptoticCoeffPaper`, `proposition_1_asymptotic_matching`, `repairedInPhaseScaleBeta`, `tendsto_sqrt_mul_repairedApproxInPhaseSirPdf_nhdsGT_zero`, `appendixIntegralI1_eq`, `appendixEq28Rhs_ne_approxInPhaseSirPdf` |
| Section III-A.2 & Appendix: Proposition 2 (combined I+Q SIR Exponential / Gamma($1, \beta_{I_i}$) PDF & CDF) | Proposition 2 (`Propos2`), Eqs. (18)–(19) (`eq13cuma`, `eq13cumaCDF`), Appendix Eqs. (29)–(30) (`eq5AP`–`eq6AP`) | `Papers/arxiv_2409_15164/ChannelStatistics.lean` | `approxTotalSirPdf`, `approxTotalSirPdf_eq_gammaPDFReal`, `approxTotalSirPdf_eq_exponentialPDFReal`, `approxTotalSirCdf`, `approxTotalSirCdf_eq_one_sub_exp`, `approxTotalSirCdf_eq_cdf_expMeasure`, `totalSirConvolutionPdf_approxInPhaseSirPdf`, `gammaMeasure_half_conv_self`, `approxTotalSirCdf_eq_integral`, `convAsymptoticCoeff`, `convAsymptoticExpPaper`, `convAsymptoticExpRepaired`, `tendsto_rpow_neg_mul_totalSirConvolutionPdf_gammaShapeScalePdf_nhdsGT_zero`, `proposition_2_asymptotic_matching` |
| Section III-A.1, III-A.2, IV-A & Appendix: Propositions 3 & 4 (ergodic rate & outage probability) | Propositions 3 & 4 (`Propos3`, `Propos4`), Eqs. (14)–(15) (`eq8cuma`, `eq10cuma`), Eqs. (20)–(21) (`eq14cuma`, `eq15cuma`), Appendix Eq. (31) (`eq8AP`) | `Papers/arxiv_2409_15164/PerformanceAnalysis.lean` | `exactErgodicRate`, `outageSirThreshold`, `rate_lt_iff_sir_lt`, `exactOutageProb`, `approxErgodicRate`, `appendixIntegralI2_eq`, `proposition_3_approxErgodicRate_eq_integral`, `approxErgodicRate_eq_integral_expMeasure`, `approxErgodicRate_pos`, `strictMono_approxErgodicRate_users`, `strictMonoOn_approxErgodicRate_beta`, `approxOutageProb`, `proposition_4_approxOutageProb`, `approxOutageProb_eq_one_sub_exp`, `approxOutageProb_eq_cdf_expMeasure`, `approxOutageProb_eq_expMeasure_Iic`, `approxOutageProb_eq_integral`, `approxOutageProb_mem_Ico`, `strictMonoOn_approxOutageProb_threshold`, `strictAntiOn_approxOutageProb_beta` |
| Section III-B, IV-B & Appendix: Proposition 5 (secrecy outage probability lower bound & partial interference cancellation) | Proposition 5 (`Propos5`), Eqs. (22)–(24) (`cumaeq13`, `lower`, `cumaeq17`), Appendix Eqs. (32)–(33) (`eq9AP`–`eq10AP`), Table I (`table1`) | `Papers/arxiv_2409_15164/SecrecyAnalysis.lean` | `channelRate`, `secrecyRate`, `secrecyRateThresholdFactor`, `secrecyRate_lt_iff_sir_lt`, `sir_lt_mul_imp_secrecyRate_lt`, `exactSecrecyOutageProb`, `exactSecrecyOutageProbLower`, `exactSecrecyOutageProbLower_le_exactSecrecyOutageProb`, `approxSecrecyOutageProbLower`, `appendixIntegralI3_eq`, `appendixIntegralI4_eq`, `proposition_5_approxSecrecyOutageProbLower_eq_integral`, `approxSecrecyOutageProbLower_le_approxSecrecyOutageProb`, `expMeasure_prod_sopLower_eq`, `expMeasure_prod_sop_eq`, `expMeasure_prod_sopLower_le_sop`, `approxSecrecyOutageProbLower_self`, `strictMonoOn_approxSecrecyOutageProbLower_threshold`, `strictMonoOn_approxSecrecyOutageProbLower_delta`, `strictAntiOn_approxSecrecyOutageProbLower_betaB`, `tendsto_approxSecrecyOutageProbLower_nhdsGT_zero_delta`, `cuma_table1_6ghz_intended_domain_nonvacuity`, `cuma_correlated_2d_fas_intended_domain_nonvacuity` |
