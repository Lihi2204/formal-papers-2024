# Fundamental Properties of Causal Entropy and Information Gain (`arXiv:2402.01341v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Fundamental Properties of Causal Entropy and Information Gain* by Francisco N. F. Q. Simoes, Mehdi Dastani, and Thijs van Ommen (`arXiv:2402.01341v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external `megatheorem` axioms and zero conditional hypotheses.

## Formalization Notes

The notes below record two statement and calculation discrepancies identified while formalizing `arXiv:2402.01341v2` (*Fundamental Properties of Causal Entropy and Information Gain*, Francisco N. F. Q. Simoes, Mehdi Dastani, Thijs van Ommen) under standard Lean axioms.

### 1. Equality Condition in the Independence Bound on Causal Entropy (Proposition 12, `prop:ind-bound`)

- **Source location**: `clear24_article.tex`, lines 446–454 (Proposition 12), and proof at lines 1091–1102 (`arXiv:2402.01341v2`).
- **Note**: Proposition 12 states that for a random vector $\mathbf{Y} = (Y_1, \dots, Y_{n_Y})$,
  $$H_c(\mathbf{Y} \mid \mathit{do}(X \sim X')) \le \sum_{i=1}^{n_Y} H_c(Y_i \mid \mathit{do}(X \sim X')),$$
  and asserts that *"equality holds if and only if the $Y_i$ are independent."*
  However, the appendix proof reduces the inequality via Proposition 8 (`prop:Hc-as-E-cov-eff`) to the conditional entropy bound
  $$H(\mathbf{Y} \mid X, \mathit{do}(X = X')) \le \sum_{i=1}^{n_Y} H(Y_i \mid X, \mathit{do}(X = X')),$$
  where equality holds if and only if $Y_1, \dots, Y_{n_Y}$ are **conditionally independent given $X$ under $\mathit{do}(X = X')$** — equivalently, mutually independent with respect to the post-atomic-intervention distribution $p^{\mathit{do}(X = x)}$ for every $x \in \mathrm{supp}(p_{X'})$. Unconditional marginal independence of $Y_1, \dots, Y_{n_Y}$ (under either the observational distribution $p$ or $p^{\mathit{do}(X = X')}$) is not necessary for equality.
- **Lean counterexample**: `Papers.arxiv_2402_01341.indBoundErratumSCM` and `Papers.arxiv_2402_01341.indBoundErratum_equality_and_not_indep` in [`Counterexamples.lean`](Papers/arxiv_2402_01341/Counterexamples.lean) construct a three-variable binary structural causal model with fork graph $X \to Y_1$, $X \to Y_2$, assignments $X = N_X \sim \mathrm{Bern}(1/2)$, $Y_1 = X$, $Y_2 = X$, and intervention protocol $X' \sim \mathrm{Bern}(1/2)$. Every atomic intervention $\mathit{do}(X = x)$ renders $(Y_1, Y_2) = (x, x)$ deterministic, so
  $$H_c(Y_1, Y_2 \mid \mathit{do}(X \sim X')) = 0 = H_c(Y_1 \mid \mathit{do}(X \sim X')) + H_c(Y_2 \mid \mathit{do}(X \sim X')),$$
  while $p(Y_1 = 0, Y_2 = 1) = 0 \ne \tfrac{1}{4} = p(Y_1 = 0)\,p(Y_2 = 1)$ under both the observational distribution and $p^{\mathit{do}(X = X')}$.
- **Formalized statement**: `Papers.arxiv_2402_01341.causalEntropy_pi_le_sum` proves the unconditional inequality, and `Papers.arxiv_2402_01341.causalEntropy_pi_eq_sum_iff` in [`CausalEntropy.lean`](Papers/arxiv_2402_01341/CausalEntropy.lean) proves the exact characterization: equality holds if and only if for every $x \in R_X$ with $p_{X'}(x) \ne 0$, the joint post-atomic-intervention law $p_{\mathbf{Y}}^{\mathit{do}(X = x)}$ factors as $\prod_{i=1}^{n_Y} p_{Y_i}^{\mathit{do}(X = x)}$.

### 2. Numerical Entropy Evaluation in the Proof of Proposition 10 (`prop:Hc-lessthan-H`)

- **Source location**: `clear24_article.tex`, Appendix C, lines 1037–1083 (proof of Proposition 10, specifically line 1079; see also a minor notation slip $\delta(x_0)$ for $\delta(y_0)$ at line 1058) (`arXiv:2402.01341v2`).
- **Note**: To establish Proposition 10 ($H_c(Y \mid \mathit{do}(X \sim X')) > H(Y)$ for some SCM and intervention protocol $X'$), the proof constructs a binary SCM with $X = N_X \sim \mathrm{Bern}(1/10)$, $Y = y_0$ if $X = x_0$ else $N_Y \sim \mathrm{Bern}(1/2)$, and $X' \sim \mathrm{Bern}(1/2)$, correctly obtaining $H_c(Y \mid \mathit{do}(X \sim X')) = 1/2$. Line 1079 then evaluates the binary entropy $H(Y)$ as $\approx 2.04$ (which exceeds the $1$-bit maximum of any binary random variable and would contradict $H_c(Y \mid \mathit{do}(X \sim X')) > H(Y)$). In fact, $p_Y(y_0) = \tfrac{9}{10} + \tfrac{1}{10}\cdot \tfrac{1}{2} = \tfrac{19}{20}$ and $p_Y(y_1) = \tfrac{1}{20}$, so
  $$H(Y) = h_2\!\left(\tfrac{1}{20}\right) = -\tfrac{19}{20}\log_2\!\left(\tfrac{19}{20}\right) - \tfrac{1}{20}\log_2\!\left(\tfrac{1}{20}\right) \approx 0.2864 < \tfrac{1}{2} = H_c(Y \mid \mathit{do}(X \sim X')).$$
  Thus Proposition 10 itself (and Corollary 18, `cor:Ic-can-be-negative`) holds for the exact SCM and protocol given in the paper once $H(Y)$ is evaluated accurately.
- **Lean formalization**: `Papers.arxiv_2402_01341.negGainSCM`, `Papers.arxiv_2402_01341.negGain_causalEntropy_eq_half`, `Papers.arxiv_2402_01341.negGain_obsEntropy_lt_half`, `Papers.arxiv_2402_01341.exists_causalEntropy_gt_entropy`, and `Papers.arxiv_2402_01341.exists_causalInfoGain_neg` in [`Examples.lean`](Papers/arxiv_2402_01341/Examples.lean) formalize the exact SCM from Appendix C and prove $H(Y) < 1/2 = H_c(Y \mid \mathit{do}(X \sim X'))$ via $20^{20} < 2^{10} \cdot 19^{19}$.

## Source & Attribution

- **Title**: *Fundamental Properties of Causal Entropy and Information Gain*
- **Author(s)**: Francisco N. F. Q. Simoes, Mehdi Dastani, Thijs van Ommen
- **Copyright**: Copyright © 2024 Francisco N. F. Q. Simoes, Mehdi Dastani, Thijs van Ommen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.01341 (`arXiv:2402.01341v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, lemmas, propositions, corollaries, worked examples, and inline causal-graph examples from `clear24_article.tex` (`arXiv:2402.01341v2`) are formalized inside `namespace Papers.arxiv_2402_01341` under standard Lean axioms, built on shared directed acyclic graph (`Digraph`, `Digraph.IsAcyclic`, `Digraph.deleteInEdges`), probability mass function (`PMF`, `PMF.pi`, `PMF.fiberCond`), and discrete Shannon information (`InformationTheory.pmfEntropyBase`, `InformationTheory.shannonEntropyRVReal`, `InformationTheory.condEntropyRVReal`, `InformationTheory.condMutualInfoRVReal`, `InformationTheory.mutualInfoRV`) carriers.

Two discrepancies in `arXiv:2402.01341v2` are documented in `## Formalization Notes`:
1. In the independence bound on causal entropy (Proposition 12, `prop:ind-bound`), equality holds if and only if the components $Y_i$ are mutually independent under every atomic intervention $\mathit{do}(X = x)$ with $x \in \mathrm{supp}(p_{X'})$ (`causalEntropy_pi_eq_sum_iff`), rather than unconditionally independent (`indBoundErratum_equality_and_not_indep`).
2. In the proof of Proposition 10 (`prop:Hc-lessthan-H`, Appendix C, line 1079), the intermediate numerical value $H(Y) \approx 2.04$ is replaced by the exact binary entropy $H(Y) = h_2(1/20) < 1/2 = H_c(Y \mid \mathit{do}(X \sim X'))$ (`negGain_obsEntropy_lt_half`), which confirms the proposition statement itself.

## Section-to-Module Mapping

| Paper Section / Appendix (`arXiv:2402.01341v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 (`def:entr`, `def:mutual-information`) | [`BitEntropy.lean`](Papers/arxiv_2402_01341/BitEntropy.lean) | `bitPMFEntropy`, `bitRVEntropy`, `pmfCond`, `bitCondEntropy`, `bitMutualInfo`, `bitCondMutualInfo`, `bitCondEntropy_eq_sum`, `bitMutualInfo_eq_sum`, `bitRVEntropy_pi_fin` |
| Appendix A (`def:scm`, entailed distributions, general/atomic/stochastic interventions, total causal effect) | [`DiscreteSCM.lean`](Papers/arxiv_2402_01341/DiscreteSCM.lean) | `DiscreteSCM`, `DiscreteSCM.eval`, `DiscreteSCM.eq_eval_of_forall_eq`, `DiscreteSCM.entailedJointPMF`, `DiscreteSCM.intervene`, `DiscreteSCM.stochasticIntervene`, `DiscreteSCM.atomicIntervene`, `DiscreteSCM.HasTotalCausalEffect`, `DiscreteSCM.not_hasTotalCausalEffect_of_not_reachable` |
| Section 2.2, Section 3 & Appendices B–C (`lemma:atomic-vs-stochastic`, `prop:cH-single-E`, `prop:Hc-as-E-cov-eff`, `prop:hc-nonnegative`, `cor:Hc-lessthan-stochH`, `prop:ind-bound`, `def:cond-hc`, `prop:cond-hc-as-cond-entr`, `prop:cond-reduces-hc`, `prop:hc-2-var-chain-rule`, `prop:chain-rule-hc`) | [`CausalEntropy.lean`](Papers/arxiv_2402_01341/CausalEntropy.lean) | `DiscreteSCM.atomicIntervene_eq_fiberCond_stochasticIntervene`, `causalEntropy`, `atomicCondCausalEntropy`, `condCausalEntropy`, `causalEntropy_eq_single_expectation`, `causalEntropy_eq_bitCondEntropy`, `causalEntropy_nonneg`, `causalEntropy_le_stochasticIntervene`, `causalEntropy_pi_le_sum`, `causalEntropy_pi_eq_sum_iff`, `condCausalEntropy_eq_bitCondEntropy`, `condCausalEntropy_le_causalEntropy`, `causalEntropy_prod_eq`, `causalEntropy_pi_fin_eq` |
| Section 2.2, Section 4 & Appendix D (`def:Ic`, no-effect property, `def:cond-info-gain`, `prop:chain-rule-Ic`, `def:post-int-mutual-info`, `prop:mic-is-average-mi`) | [`CausalInfoGain.lean`](Papers/arxiv_2402_01341/CausalInfoGain.lean) | `causalInfoGain`, `condCausalInfoGain`, `postIntMutualInfo`, `causalInfoGain_eq_zero_of_not_hasTotalCausalEffect`, `causalInfoGain_eq_zero_of_not_reachable`, `causalInfoGain_pi_fin_eq`, `postIntMutualInfo_eq_expectation`, `postIntMutualInfo_nonneg` |
| Section 3.1, Section 3.3, Section 4.1 & Appendix C (`ex:h_differs_from_hc`, `comp:h-from-table`, `prop:Hc-lessthan-H`, `cor:Ic-can-be-negative`, causal chain DPI counterexample) | [`Examples.lean`](Papers/arxiv_2402_01341/Examples.lean) | `boolPMF`, `diffStochSCM`, `diffStoch_causalEntropy_eq_one`, `diffStoch_stochasticEntropy_eq`, `diffStoch_causalEntropy_lt_stochastic`, `negGainSCM`, `negGain_causalEntropy_eq_half`, `negGain_obsEntropy_lt_half`, `exists_causalEntropy_gt_entropy`, `exists_causalInfoGain_neg`, `dpiCounterSCM`, `dpiCounter_chain_ineq` |
| Section 4.3 (`ex:contrast-agent`, `fig:causal-graphs-examples`) & `prop:ind-bound` counterexample | [`Counterexamples.lean`](Papers/arxiv_2402_01341/Counterexamples.lean) | `contrastAgentSCM`, `contrastAgent_postIntMutualInfo_eq_one`, `contrastAgent_condCausalInfoGain_eq_one`, `bloodPressureSCM`, `bloodPressure_no_effect_on_age`, `bloodPressure_causalInfoGain_age_eq_zero`, `bloodPressure_postIntMutualInfo_eq_one`, `indBoundErratumSCM`, `indBoundErratum_equality_and_not_indep` |
| Umbrella re-export | [`../arxiv_2402_01341.lean`](Papers/arxiv_2402_01341/) | Re-exports all six modules |
