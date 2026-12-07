# Interaction Testing in Variation Analysis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Interaction Testing in Variation Analysis** by Drago Plecko (`arXiv:2411.08861v1`).

## Formalization Notes

The notes below record six minor statement and calculation discrepancies noted in the compiled LaTeX source of Drago Plecko, *Interaction Testing in Variation Analysis* (`arXiv:2411.08861v1`), together with their compiling counterexamples on genuine probability-space models and their amended statements in Lean 4.

---

### 1. Sign Orientation of the Third Term in Example 1 (Section 1, Eq. (4))

- **Compiled source location (`arXiv:2411.08861v1`)**: `sections/1Intro.tex`, Example 1, Eq. (4) (lines 70–73):
  $$\mathrm{ATE}_{x_0, x_1}(y) = \mathbb{E}[Y_{x_1, W_{x_0}} - Y_{x_0, W_{x_0}}] + \mathbb{E}[Y_{x_0, W_{x_1}} - Y_{x_0, W_{x_0}}] + \mathbb{E}[Y_{x_1, W_{x_0}} - Y_{x_0, W_{x_0}} - (Y_{x_1, W_{x_1}} - Y_{x_0, W_{x_1}})].$$
- **Mathematical note**: The third bracket is printed with the opposite sign orientation from the mediated interaction $(Y_{x_1, W_{x_1}} - Y_{x_0, W_{x_1}}) - (Y_{x_1, W_{x_0}} - Y_{x_0, W_{x_0}})$ in VanderWeele (2015) and Definition 10. Summing the three printed terms yields $\mathrm{ATE}_{x_0, x_1}(y) - 2\,\mathbb{E}[(Y_{x_1, W_{x_1}} - Y_{x_0, W_{x_1}}) - (Y_{x_1, W_{x_0}} - Y_{x_0, W_{x_0}})]$, which differs from $\mathrm{ATE}_{x_0, x_1}(y)$ whenever the marginal mediated interaction is nonzero.
- **Lean 4 counterexample**: `Papers.arxiv_2411_08861.vanderWeelePrintedDecomp_counterexample` on the Markovian Standard Fairness Model `(vanderWeeleCounterexampleSFM, vanderWeeleCounterexampleMeasure)` in `Papers/arxiv_2411_08861/InteractionAnalysis.lean` (`te = 1`, whereas `nde + pie - deieMarginal = -1`).
- **Lean 4 amended statement**: `Papers.arxiv_2411_08861.StandardFairnessModel.te_eq_nde_add_pie_add_deieMarginal` in `Papers/arxiv_2411_08861/InteractionAnalysis.lean`.

---

### 2. Reflection Symmetry of Zero-Mean $Z \sim \mathcal{N}(0, 1)$ in Example 5 (Section 4)

- **Compiled source location (`arXiv:2411.08861v1`)**: `sections/4Granular.tex`, Example 5 (lines 8–18):
  $$Z \gets \varepsilon_z, \quad X \gets \mathrm{Bern}\!\left(\frac{e^Z}{1 + e^Z}\right), \quad W \gets \varepsilon_w + Z, \quad Y \gets W + X W^2 \quad (\varepsilon_z, \varepsilon_w \sim \mathcal{N}(0, 1)),$$
  stating that $x\text{-DE-SE}_{x_0, x_1}(y) = \mathbb{E}[Y_{x_1, W_{x_0}} - Y_{x_0} \mid x_1] - \mathbb{E}[Y_{x_1, W_{x_0}} - Y_{x_0} \mid x_0] = 1$.
- **Mathematical note**: Because $\varepsilon_z, \varepsilon_w \sim \mathcal{N}(0, 1)$ are independent and symmetric about $0$ and the logistic propensity satisfies $1 - \mathrm{expit}(-z) = \mathrm{expit}(z)$, the involution $(Z, U_X, \varepsilon_w) \mapsto (-Z, 1 - U_X, -\varepsilon_w)$ preserves the product measure, maps $\{X = 1\}$ to $\{X = 0\}$ up to a null boundary, and leaves $W_0^2 = (\varepsilon_w + Z)^2$ invariant. Consequently, $\mathbb{E}[W_0^2 \mid X = 1] = \mathbb{E}[W_0^2 \mid X = 0]$ and $x\text{-DE-SE}_{0, 1}(y) = 0$. Taking scalar $Z \sim \frac{1}{2}\mathcal{N}(0, 1) + \frac{1}{2}\mathcal{N}(1, 1)$ with logistic propensity $X \sim \mathrm{Bern}(\mathrm{expit}(Z - 1/2))$ (so $Z \mid X = 1 \sim \mathcal{N}(1, 1)$ and $Z \mid X = 0 \sim \mathcal{N}(0, 1)$ by Bayes' rule while keeping $Z, W \in \mathbb{R}$ and $X \in \{0, 1\}$) yields $\mathbb{E}[W_0^2 \mid X = 1] - \mathbb{E}[W_0^2 \mid X = 0] = 3 - 2 = 1$.
- **Lean 4 counterexample**: `Papers.arxiv_2411_08861.ex5PrintedSFM_xDESE_eq_zero` (with `ex5PrintedSFM_isMarkovian` and `not_ex5PrintedSFM_strDESEZero`) in `Papers/arxiv_2411_08861/GranularExamples.lean`.
- **Lean 4 amended statement**: `Papers.arxiv_2411_08861.ex5RepairedSFM_xDESE_eq_one` (with `ex5RepairedSFM_isMarkovian` and `not_ex5RepairedSFM_strDESEZero` on scalar `ZVal = ℝ`) in `Papers/arxiv_2411_08861/GranularExamples.lean`.

---

### 3. Propensity Coefficient in the Appendix C TE-SE Witness Calculation (`sections/A5StructuralAdmissibility.tex`)

- **Compiled source location (`arXiv:2411.08861v1`)**: `sections/A5StructuralAdmissibility.tex`, Proof of Proposition 3, the SCM specification and display on lines 23–35:
  $$Z \gets \mathrm{Bernoulli}(0.5), \quad X \gets \mathrm{Bernoulli}(0.5 + 0.2 Z), \quad Y \gets X + Z + X Z,$$
  followed by $P(Z = 1 \mid X = 1) = \frac{6}{11}$, $P(Z = 1 \mid X = 0) = \frac{4}{9}$, and $x\text{-TE-SE}_{x_0, x_1}(y) = \frac{17}{11} - \frac{13}{9} = \frac{10}{99}$.
- **Mathematical note**: Under $X \sim \mathrm{Bernoulli}(0.5 + 0.2 Z)$, Bayes' rule gives $P(Z = 1 \mid X = 1) = \frac{0.35}{0.60} = \frac{7}{12}$ and $P(Z = 1 \mid X = 0) = \frac{0.15}{0.40} = \frac{3}{8}$, so $\mathbb{E}[Y_1 - Y_0 \mid X = 1] = \frac{19}{12}$, $\mathbb{E}[Y_1 - Y_0 \mid X = 0] = \frac{11}{8}$, and $x\text{-TE-SE}_{0, 1}(y) = \frac{5}{24} \neq 0$. The fractions $\frac{6}{11}$, $\frac{4}{9}$, $\frac{17}{11}$, $\frac{13}{9}$, and $\frac{10}{99}$ correspond to the propensity $X \sim \mathrm{Bernoulli}(0.5 + 0.1 Z)$ from Example 2. Both models satisfy $x\text{-TE-SE}_{0, 1}(y) \neq 0$, so the qualitative conclusion in Appendix C is unaffected.
- **Lean 4 counterexample & exact value for $0.5 + 0.2 Z$**: `Papers.arxiv_2411_08861.appCTESESCM_xTESE_eq` (`xTESE = 5 / 24`) in `Papers/arxiv_2411_08861/InteractionAnalysis.lean`.
- **Lean 4 matching calculation for $0.5 + 0.1 Z$**: `Papers.arxiv_2411_08861.ex2M2Perturbed_xTESE_eq` (`17 / 11`, `13 / 9`, and `xTESE = 10 / 99`) in `Papers/arxiv_2411_08861/InteractionAnalysis.lean`.

---

### 4. Conditioning Factor on the Centering Term in Appendix E.2 (`sections/A4InfluenceFunctions.tex`)

- **Compiled source location (`arXiv:2411.08861v1`)**: `sections/A4InfluenceFunctions.tex`, Subsection E.2, lines 86–94 (especially line 93) and lines 110–117 (line 116).
- **Mathematical note**: In line 87, the second term of $T_3(z, w)$ is $-\frac{\mathbf{1}(X = x_z)}{P(x_z)} \mathbb{E}[Y \mid x_y, w, z] P(w \mid x_w, z) P(z \mid x_z)$. Summing $T_1 + T_2 + T_3$ over $(z, w)$ yields the centering term $-\frac{\mathbf{1}(X = x_z)}{P(x_z)} \psi$ (and $-\frac{\mathbf{1}(X = x_z)}{P(x_z)} \psi_{\mathrm{lr}}$ on the log-risk scale), whereas lines 93 and 116 print $-\psi$ and $-\psi_{\mathrm{lr}}$. Because $\mathbb{E}\!\left[\frac{\mathbf{1}(X = x_z)}{P(x_z)} - 1\right] = 0$, the printed expressions still have mean zero under the true distribution, but differ from the point-mass Gateaux derivatives of $\psi$ and $\psi_{\mathrm{lr}}$ by $\left(\frac{\mathbf{1}(X = x_z)}{P(x_z)} - 1\right)\psi$ and $\left(\frac{\mathbf{1}(X = x_z)}{P(x_z)} - 1\right)\psi_{\mathrm{lr}}$. In particular, when $Y \equiv 1$ so $\psi \equiv 1$ (or on a binary-outcome model $Y \in \{0, 1\}$ with constant risk $\mu(x, z, w) = \frac{1}{3} \in (0, 1)$ so $\psi_{\mathrm{lr}} = \log(\frac{1}{3}) \neq 0$), the Gateaux derivative at an observation with $X \neq x_z$ vanishes whereas the printed formula evaluates to $-\psi \neq 0$ (respectively $-\psi_{\mathrm{lr}} \neq 0$).
- **Lean 4 counterexamples**: `Papers.arxiv_2411_08861.ifPsiPrinted_ne_gateaux_counterexample` on `(constOneSFM, witnessMeasure)` and `Papers.arxiv_2411_08861.ifLogRiskPrinted_ne_gateaux_counterexample` on the binary-outcome Markovian model `(binaryLogRiskSFM, witnessMeasure)` in `Papers/arxiv_2411_08861/InfluenceFunctions.lean`.
- **Lean 4 amended statements**: `Papers.arxiv_2411_08861.StandardFairnessModel.sum_ifTerms_eq_ifPsiExact`, `hasDerivWithinAt_psiFunctional_closedForm`, and `hasDerivWithinAt_psiLogRiskFunctional_closedForm` (together with `ifPsiPrinted_sub_ifPsiExact`, `ifLogRiskPrinted_sub_ifLogRiskExact`, `integral_ifPsiPrinted_eq_zero`, and `integral_ifLogRiskPrinted_eq_zero`) in `Papers/arxiv_2411_08861/InfluenceFunctions.lean`.

---

### 5. Mediator Independence and Denominator Transcription in Example 7 (Appendix F)

- **Compiled source location (`arXiv:2411.08861v1`)**: `sections/A6RRORScale.tex`, Example 7 (lines 77–100):
  $$Z \gets \mathrm{Bernoulli}(0.5), \quad X \gets \mathrm{Bernoulli}(0.5), \quad W \gets \mathrm{Bernoulli}(0.5 + 0.1 X), \quad Y \gets \mathrm{Bernoulli}(\exp(X + X Z + W - 3)),$$
  followed by line 99 evaluating $\mathrm{DRR\text{-}IRR}_{x_0, x_1}(y) = \frac{1 + 2e^{-1} + e^{-2}}{2e^{-3} + 3e^{-2}} \times \frac{4e^{-3} + 6e^{-2}}{3 + 5e^{-1} + 2e^{-2}} \neq 1$.
- **Mathematical note**: In the printed SCM, $W_{x'} \sim \mathrm{Bernoulli}(0.5 + 0.1 x')$ does not depend on $Z$, so $Z$ and $W_{x'}$ are independent and $\mathbb{E}[Y_{x, W_{x'}}] = e^{x - 3}\,\mathbb{E}[e^{x Z}]\,\mathbb{E}[e^{W_{x'}}]$ factors as a product of a function of $x$ and a function of $x'$. Using the four individual expectations derived in lines 91–94 (where line 92 gives $\mathbb{E}[Y_{0, W_0}] = \frac{1}{4}(2e^{-3} + 2e^{-2})$, transcribed as $2e^{-3} + 3e^{-2}$ in the first denominator of line 99) yields $\mathrm{DRR\text{-}IRR}_{0, 1}(y) = 1$. Including the confounder-to-mediator edge $Z \to W$ of the Standard Fairness Model while keeping $p_y(X, Z, W) = \exp(X + X Z + W - 3)$ preserves $\text{Str-DLR-ILR} = 0$ and $x\text{-DLR-ILR}_{0, 1}(\log p \mid x_0) = 0$ while giving $\mathrm{DRR\text{-}IRR}_{0, 1}(y) \neq 1$.
- **Lean 4 counterexample**: `Papers.arxiv_2411_08861.ex7PrintedSFM_drrIRR_eq_one` (with `ex7Models_isMarkovian_and_binary` and `ex7PrintedSFM_poExpMarginal_*`) in `Papers/arxiv_2411_08861/LogRiskLogOdds.lean`.
- **Lean 4 amended statement**: `Papers.arxiv_2411_08861.ex7ConfoundedWSFM_drrIRR_ne_one` and `ex7ConfoundedWSFM_strDLRILRZero` in `Papers/arxiv_2411_08861/LogRiskLogOdds.lean`.

---

### 6. Duplicate Subscript in the Inline Definition of $\mathrm{TVLR}$ in Theorem 7 (Appendix F)

- **Compiled source location (`arXiv:2411.08861v1`)**: `sections/A6RRORScale.tex`, Theorem 7, line 128:
  *"Let the total variation log-risk measure be denoted by $\mathrm{TVLR}_{x_0, x_1}(\log p)$ and defined as $\mathbb{E}[\log P \mid x_1] - \mathbb{E}[\log P \mid x_1]$."*
- **Mathematical note**: The second conditional expectation carries a duplicate subscript $x_1$ in place of $x_0$. As printed, $\mathbb{E}[\log P \mid x_1] - \mathbb{E}[\log P \mid x_1] = 0$ identically, whereas the decompositions in Theorem 7 hold for $\mathrm{TVLR}_{x_0, x_1}(\log p) = \mathbb{E}[\log P \mid x_1] - \mathbb{E}[\log P \mid x_0]$.
- **Lean 4 counterexample**: `Papers.arxiv_2411_08861.tvlrPrinted_eq_zero_counterexample` on `(ex7PrintedSFM, ex7Measure)` in `Papers/arxiv_2411_08861/LogRiskLogOdds.lean` (`tvlrPrinted = 0`, whereas `xTLR + xSLR + xTLRSLR = tvlr = 8 / 5`).
- **Lean 4 amended statements**: `Papers.arxiv_2411_08861.StandardFairnessModel.tvlr_eq_xTLR_add_xSLR_add_xTLRSLR` and `Papers.arxiv_2411_08861.StandardFairnessModel.tvlr_eq_xDLR_add_xILR_add_xDLRILR_add_xSLR_add_xTLRSLR` in `Papers/arxiv_2411_08861/LogRiskLogOdds.lean`.

## Source & Attribution

- **Title**: *Interaction Testing in Variation Analysis*
- **Author(s)**: Drago Plecko (Department of Computer Science, Columbia University)
- **Copyright**: Copyright © 2024 Drago Plecko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08861 (formalized version: `arXiv:2411.08861v1`, submitted 13 November 2024; arXiv `stat.ME`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of `CC BY 4.0`; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules under `Papers/arxiv_2411_08861/` (and `Papers/arxiv_2411_08861.lean`) together with `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2411.08861v1` by translating the mathematical definitions, examples, propositions, theorems, algorithms, and proofs into machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, theorems, algorithms, examples, decision trees, synthetic ground-truth models, identification formulas, and Gateaux influence-function derivations in Sections 1–4 and Appendices A–F of the compiled LaTeX source of `arXiv:2411.08861v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses.

- **Commented source file**: `sections/5DifferentScales.tex` is commented out in `main.tex` (`%\input{sections/5DifferentScales}`) in favor of Appendix F (`sections/A6RRORScale.tex`).
- **Empirical evaluations**: In Section 6 (`sections/6Experiments.tex`) and Appendix D (`sections/A3Experiments.tex`), the five 3-dimensional synthetic structural causal models $\mathcal{M}_1$–$\mathcal{M}_5$ and all 25 structural interaction entries of Table 2 are formalized in `GranularExamples.lean`; Monte Carlo $p$-value / Type-I–II error plots (Figs. 3 and 7) and real-world benchmark dataset experiments (Section 6.2, Table 3) are empirical evaluations rather than mathematical propositions.
- **Explicitly omitted property in source**: In Appendix E.2 (`sections/A4InfluenceFunctions.tex`, line 62), the source paper explicitly omits formal proofs of Neyman orthogonality; the formalization proves the right-hand point-mass Gateaux derivatives, propensity-ratio closed forms, mean-zero properties, and exact von Mises one-step estimator error decompositions.

## Section-to-Module Mapping

| Compiled Source Section (`arXiv:2411.08861v1`) | Lean 4 Module | Formalized Content |
|:--- |:--- |:--- |
| Section 2 (`sections/2Prelims.tex`) & Section 3.2 Def. 9 (`sections/3InteractionAnalysis.tex`) | `Papers/arxiv_2411_08861/Prelims.lean` | Event conditional expectation (`condExpEvent`), conditional probability (`condProb`), unit posterior (`unitPosterior`), partition and Fubini tower identities (`condExpEvent_eq_sum_mul_condProb`, `condExpEvent_eq_integral_of_indep`, `condExpEvent_comp_eq_condExpEvent_integral_of_indep`), `logit`/`expit` link functions, Definitions 1–6 (`StructuralCausalModel`, `obsDist`, `submodel`, `potentialResponse`, `ctfDist`, `causalDigraph`, `bidirectedGraph`), Definition 7 (`FirstOrderContrast`), Proposition 1 (`eval_eq_sum_of_isCounterfactual`, `eval_eq_sum_of_isFactual`), Definition 9 (`SecondOrderCausalContrast`, `SecondOrderSpuriousContrast`, `ThirdOrderCausalSpuriousContrast`), and `Digraph.IsBackDoorSet` verification for Figs. 1(b) and 2(b) (`confoundedDigraph`, `sfmDigraph`). |
| Section 3 (`sections/3InteractionAnalysis.tex`, Figs. 1(b) & 2(b), Defs. 8 & 10) | `Papers/arxiv_2411_08861/Defs.lean` | `ConfoundedSCM`, `StandardFairnessModel`, canonical embeddings into `StructuralCausalModel` (`toStructuralCausalModel`, `submodelDoX`, `submodelDoXW`), exogenous Markovianity (`IsMarkovian`), counterfactual risk primitives (`outcomeRisk`, `poRisk`, `poRiskNested`, `poRiskNestedZ`), bridges to canonical potential-outcome carriers (`obsY_eq_realizedOutcome`, `te_eq_avgTreatmentEffect`), Definition 8 (`StrTESEZero`, `StrDEIEZero`), and Definition 10 (`tv`, `te`, `ett`, `xSEReverse`, `nde`, `nie`, `pie`, `deieMarginal`, `xTE`, `xDE`, `xIE`, `xSE`, `xDEIE`, `xTESE`). |
| Section 1 (`sections/1Intro.tex`), Section 3 (`sections/3InteractionAnalysis.tex`), Appendix A Thm. 4 (`sections/A1TheoremProofs.tex`), Appendix C Prop. 3 (`sections/A5StructuralAdmissibility.tex`) | `Papers/arxiv_2411_08861/InteractionAnalysis.lean` | Example 1 (`te_eq_nde_sub_nie`, `te_eq_nde_add_pie_add_deieMarginal`, `tv_eq_ett_sub_xSEReverse`, `tv_eq_ett_add_xSE_add_xTESE`, plus counterexample `vanderWeelePrintedDecomp_counterexample`), Example 2 (`ex2M1`–`ex2M4Perturbed`), Remark 1 (`outcomeProb`, `StrTESEZeroProb`, `StrDEIEZeroProb`, `xTESE_eq_zero_of_strTESEZeroProb`, `xDEIE_eq_zero_of_strDEIEZeroProb`, `rem1BinarySFM_witness`), Definition 10 structural basis expansions and symmetries (Table 1), Proposition 3 (`xTESE_eq_zero_of_strTESEZero`, `xDEIE_eq_zero_of_strDEIEZero`, plus concrete Bernoulli witnesses), Theorem 4 (`tv_eq_xTE_add_xSE_add_xTESE`, `tv_eq_xDE_add_xIE_add_xDEIE_add_xSE_add_xTESE`), Definition 11 (`IsAdmissibleContrast`, `InteractionTest`), Example 4 (`xTESEInteractionTest`, `xDEIEInteractionTest`), and Algorithm 1 (`parsimoniousTVDecomp`, `parsimoniousTVDecomp_sum_eq_tv`, `parsimoniousTVDecomp_sum_eq_tv_of_nullHyp`). |
| Section 4 (`sections/4Granular.tex`), Appendix A Thm. 5, Appendix B (`sections/A2StrDecisionTrees.tex`), Appendix C Prop. 6 (`sections/A5StructuralAdmissibility.tex`) | `Papers/arxiv_2411_08861/Granular.lean` | Definition 12 (`StrDESEZero`, `StrIESEZero`, `StrDEIESEZero`), Appendix B Figs. 4–6 decision trees (`evalDESETree_eq_false_iff_strDESEZero`, `evalIESETree_eq_false_iff_strIESEZero`, `evalDEIESETree_eq_false_iff_strDEIESEZero`), Definition 13 (`xDESE`, `xIESE`, `xDEIESE` and SBEs), Theorem 5 (`xDESE_add_xIESE_add_xDEIESE_eq_xTESE`, `tv_eq_seven_term_granular`), Proposition 6 (`xDESE_eq_zero_of_strDESEZero`, `xIESE_eq_zero_of_strIESEZero`, `xDEIESE_eq_zero_of_strDEIESEZero`), controlled direct effects (`cde`, `cdeZW`, `zDE`), and stratum interaction contrasts (`unitDEIE`, `zxDEIE`, `zDEIE`, `xzwDEIE`, `xDEIE_eq_sum_zxDEIE_mul_condProb`). |
| Section 4 Ex. 5 & Sec. 4.1 (`sections/4Granular.tex`), Appendix C witnesses (`sections/A5StructuralAdmissibility.tex`), Section 6.1 & Appendix D (`sections/A3Experiments.tex`) | `Papers/arxiv_2411_08861/GranularExamples.lean` | Example 5 scalar-$\mathbb{R}$ Gaussian models (`ex5PrintedSFM_xDESE_eq_zero`, `ex5RepairedSFM_xDESE_eq_one`), Section 4.1 population granularity mixtures (`zxDEIE_eq_zDEIE`, `xDEIE_eq_sum_zDEIE_mul_condProb`, `xDEIE_eq_sum_zDEIE_mul_prob`, `xzwyDEIE`) and Example 6 (`ex6SFM_results`), all six Appendix C granular witness SCMs (`appCIESESCM_A`–`C`, `appCDEIESESCM_A`–`C`), and the five 3D synthetic SCMs $\mathcal{M}_1$–$\mathcal{M}_5$ with all 25 entries of Table 2 (`table2_synthetic_interactionProfiles`). |
| Appendix E.1 (`sections/A4InfluenceFunctions.tex`) | `Papers/arxiv_2411_08861/Identification.lean` | Observational conditional probabilities and nested means (`obsMeanYXZW`, `obsNestedMean`, `obsNestedLogMean`), step-by-step derivation of Eqs. (52)–(57) (`poExp_eq_psiFunctional`), log-risk identification Eq. (102) (`logRiskExp_eq_psiLogRiskFunctional`), general Fubini tower identities (`poRiskNested_condExpEvent_eq_poExp`), contrast identification corollaries, and joint non-vacuity on `(witnessSFM, witnessMeasure)`. |
| Appendix E.2 (`sections/A4InfluenceFunctions.tex`) & Section 6 (`sections/6Experiments.tex`, line 4) | `Papers/arxiv_2411_08861/InfluenceFunctions.lean` | Point-mass contamination curve (`perturbedMeasure`), component Gateaux derivatives (Eqs. 71–73, 106), product-rule expansion (`ifTerm1`, `ifTerm2`, `ifTerm3`), propensity-ratio closed forms (`ifPsiExact`, `ifLogRiskExact`, `ifPsiPrinted`, `ifLogRiskPrinted`), mean-zero theorems, one-step estimator error decompositions (`psiOneStepEstimator_sub_eq`, `psiPrintedOneStepEstimator_sub_eq`), contrast linearity, and centering discrepancy witnesses (`ifPsiPrinted_ne_gateaux_counterexample`, `ifLogRiskPrinted_ne_gateaux_counterexample`). |
| Appendix F (`sections/A6RRORScale.tex`) | `Papers/arxiv_2411_08861/LogRiskLogOdds.lean` | Risk-difference tower theorem (`riskDiff_eq_poDiff`), Definition 14 (`StrTLRSLRZero`, `StrTLOSLOZero`, `StrDLRILRZero`, `StrDLOILOZero`), risk-ratio contrasts (`xDRR`, `drrIRR`) and Example 7 (`ex7PrintedSFM_drrIRR_eq_one`, `ex7ConfoundedWSFM_drrIRR_ne_one`), Definition 15 (`xTLR`, `xDLR`, `xILR`, `xSLR`, `xDLRILR`, `xTLRSLR`), Theorem 7 (`tvlr_eq_xTLR_add_xSLR_add_xTLRSLR`, `tvlr_eq_xDLR_add_xILR_add_xDLRILR_add_xSLR_add_xTLRSLR`, plus `tvlrPrinted_eq_zero_counterexample`), Proposition 8 (`xTLRSLR_eq_zero_of_strTLRSLRZero`, `xDLRILR_eq_zero_of_strDLRILRZero`), Algorithm 2 (`parsimoniousTVLRDecomp_sum_eq_tvlr`), and log-odds scale counterparts (`tvlo_eq_five_term`, `xTLOSLO_eq_zero_of_strTLOSLOZero`, `xDLOILO_eq_zero_of_strDLOILOZero`, `logOddsWitnessSFM_verified`). |
