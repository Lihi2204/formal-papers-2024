# Stochastic Comparisons of Random Extremes from Non-Identical Random Variables (`arXiv:2402.09174`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amarjit Kundu, Shovan Chowdhury, and Bidhan Modok, *"Stochastic Comparisons
of Random Extremes from Non-Identical Random Variables"*, `arXiv:2402.09174`
(https://arxiv.org/abs/2402.09174).

## Scope

Every compiled definition, proposition, theorem, remark, example, and counterexample of
`arXiv:2402.09174` is formalized inside `namespace Papers.arxiv_2402_09174` and exported via
`Papers/arxiv_2402_09174.lean` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2402_09174/Defs.lean` | Standing domains $\mathcal{N}^+$ (`posNatSet`) and $\mathcal{R}_+$ (`posRealSet`); Definition 2.1 (`\label{de1}`, likelihood ratio, hazard rate, reversed hazard rate, and usual stochastic orders connected to canonical `PaperLib` carriers); $TP_2$ and $RR_2$ kernels; sign-change predicates and the Nanda–Das (2012, Lemma 3.2) ratio criterion; Theorem 2.3 (`\label{theo13}`, Karlin's variation diminishing theorem); canonical carriers for order statistics (`orderStatMeasure`, `minOrderStatMeasure`, `maxOrderStatMeasure`) and random-sample-size mixtures (`randomMixtureFun`). |
| `Papers/arxiv_2402_09174/VariationDiminishing.lean` | Section 3.1 ("Some Propositions"): Propositions 3.1–3.4 (`\label{le1}`–`\label{le4}`, `proposition3_1`–`proposition3_4`) and Counterexample 3.1 Cases I–IV (`\label{fig1.1}`, `tsum_counterexample1`–`tsum_counterexample4`, `not_changesSignNegToPosOn_counterexampleW1`, `not_changesSignPosToNegOn_counterexampleW1`, `not_changesSignNegToPosOn_counterexampleW2`, `not_changesSignPosToNegOn_counterexampleW2`). |
| `Papers/arxiv_2402_09174/OrderStatPrelim.lean` | Exact product formulas for sample minima (`survivalFun_minOrderStatMeasure`) and sample maxima (`cdf_maxOrderStatMeasure`); Poisson-binomial exact-count (`poissonBinomPMF`) and tail (`poissonBinomTail`) polynomials; cylinder decompositions (`cdf_orderStatMeasure`, `survivalFun_orderStatMeasure`), log-concavity (`poissonBinomTail_logConcave`), and ratio monotonicity (`poissonBinomTail_mul_le_of_le`, `poissonBinomTail_succ_mul_le`); Theorem 2.1 (`\label{theo11}`, `theorem2_1_orderStat_hazardRateLe`, `isRR2KernelOn_survivalFun_minOrderStatMeasure`) and Theorem 2.2 (`\label{theo12}`, `theorem2_2_orderStat_revHazardRateLe`, `isTP2KernelOn_cdf_maxOrderStatMeasure`). |
| `Papers/arxiv_2402_09174/HazardOrder.lean` | Section 3.2 (Part 1): Equations (3.2)–(3.3) (`\label{eq2}`, `randomMaxCdf`, `randomMinSurvival`); Theorem 3.1 (`\label{th1}`, `theorem3_1_randomMin_hazardRateLe`, `theorem3_1_randomMin_hazardRateLe_measure`); Example 1 (`\label{eq4}`, `example1_randomMin_hazardRateLe`); Example 5 (`\label{figure1}`, `example5_randomMin_hazardRateLe`); Remark 3.1 (`remark3_1_randomMin_stochOrderLe`, `remark3_1_randomMax_stochOrderLe`); Theorem 3.2 (`\label{th2}`, `theorem3_2_randomMin_hazardRateGe`, `theorem3_2_randomMin_hazardRateGe_measure`); Theorem 3.3 (`\label{th3}`, `theorem3_3_randomMax_revHazardRateLe`, `theorem3_3_randomMax_revHazardRateLe_measure`); Theorem 3.4 (`\label{th4}`, `theorem3_4_randomMax_revHazardRateGe`, `theorem3_4_randomMax_revHazardRateGe_measure`); Remark 3.2 (`remark3_2_min_hazardRate_and_max_revHazardRate`). |
| `Papers/arxiv_2402_09174/LikelihoodRatioOrder.lean` | Section 3.2 (Part 2): Weighted variation-diminishing series propositions (`proposition3_1_weighted_on`–`proposition3_4_weighted_on`); Theorem 3.5 (`\label{th5}`, `theorem3_5_randomMin_likelihoodRatioGe`); Theorem 3.6 (`\label{th6}`, `theorem3_6_randomMin_likelihoodRatioLe`); Theorem 3.7 (`\label{th7}`, `theorem3_7_randomMax_likelihoodRatioLe`); Theorem 3.8 (`\label{th8}`, `theorem3_8_randomMax_likelihoodRatioGe`, amended statement) and genuine-carrier counterexample to the literal printed typos (`counterexample_theorem3_8_literal`; see `## Formalization Notes`). |
| `Papers/arxiv_2402_09174/LikelihoodRatioExample.lean` | Section 3.2 (Example 6, `\label{figure2.1}`–`\label{figure2.3}`): Complete analytical verification of the shifted Weibull likelihood-ratio comparison of random minima (`example6_ratio_monotone_in_n`, `example6_self_likelihoodRatioGe`, `example6_component_likelihoodRatioGe`, `example6_randomMin_likelihoodRatioGe`). |

## Formalization Notes

### Source Pa: `arXiv:2402.09174`

- **Title**: *Stochastic Comparisons of Random Extremes from Non-Identical Random Variables*
- **Authors**: Amarjit Kundu, Shovan Chowdhury, Bidhan Modok
- **Source**: `arXiv:2402.09174v2` (`manuscript_revised__1_.tex`)

---

### 1. Theorem 3.8 (`\label{th8}`, Section 3.2, lines 475–480)

### Compiled Source Statement

In `manuscript_revised__1_.tex` (lines 475–480), Theorem 3.8 and its
proof read:

> **Theorem 3.8.** Suppose $X_{n:n}$ and $Y_{n:n}$ be two maximum order statistic having density
> functions $f_{n:n}(x)$ and $g_{n:n}(x)$ respectively. Also let $N$ be a discrete random variable
> having p.m.f $p(n)$. Now, for all $x \ge 0$, if $\frac{g_{n:n}(x)}{f_{n:n}(x)}$ is decreasing in
> $n$ and $n_1 \le n_2$ implies $X_{n_1:n_1} \le_{lr} Y_{n_2:n_2}$. Then
> $X_{n:n} \ge_{lr} X_{n:n}$ implies $X_{N:N} \ge_{lr} Y_{N:N}$.
>
> **Proof:** The theorem can be proved using Proposition 3.3 and following the proof of
> Theorem 3.7.

### Note

Line 477 contains two typographical symbol substitutions relative to the proof skeleton of
Theorem 3.7 (lines 470–474) and Proposition 3.3 (`\label{le3}`, lines 174–182):

1. The hypothesis "$X_{n:n} \ge_{lr} X_{n:n}$" is a reflexive tautology that imposes no comparison
   between $X_{n:n}$ and $Y_{n:n}$ (i.e., it does not ensure that $x \mapsto g_{n:n}(x)/f_{n:n}(x)$
   is decreasing in $x$, which is condition (ii) of Proposition 3.3). The intended hypothesis,
   dual to Theorem 3.7's $X_{n:n} \le_{lr} Y_{n:n}$, is $X_{n:n} \ge_{lr} Y_{n:n}$.
2. The hypothesis "$n_1 \le n_2$ implies $X_{n_1:n_1} \le_{lr} Y_{n_2:n_2}$" compares $X_{n_1:n_1}$
   against $Y_{n_2:n_2}$ rather than establishing that the kernel $f_{n:n}(x)$ is $TP_2$ in
   $(n, x)$ (as required by Proposition 3.3 and stated in the proof of Theorem 3.7, line 474:
   "$n_1 \le n_2$ implies $X_{n_1:n_1} \le_{lr} X_{n_2:n_2}$, which can equivalently conclude that
   $f_{n_1:n_1}/f_{n_2:n_2}$ is decreasing in $x$, i.e. $f_{n:n}$ is $TP_2$ in $n$ and $x$").

### Formalized Counterexample and Amended Theorem

In `Papers/arxiv_2402_09174/LikelihoodRatioOrder.lean`:

- **`counterexample_theorem3_8_literal`**: Constructs genuine maximum order statistic densities on
  $(0, \infty)$ for independent nonnegative random variables:
  - $X_i \stackrel{\text{i.i.d.}}{\sim} \mathrm{Exp}(1)$ with $F_{X_i}(x) = 1 - e^{-x}$, so
    $X_{n:n}$ has cumulative distribution function $F_{n:n}(x) = (1 - e^{-x})^n$ and density
    $f_{n:n}(x) = n (1 - e^{-x})^{n-1} e^{-x}$ (`errataMaxDensityF`, verified via
    `hasDerivAt_errataMaxCdfF`);
  - $Y_1$ with cumulative distribution function $G_{Y_1}(x) = (1 - e^{-x})^2$ and $Y_i \sim
    \mathrm{Exp}(1)$ for $i \ge 2$, so $Y_{n:n}$ has cumulative distribution function
    $G_{n:n}(x) = (1 - e^{-x})^{n+1}$ and density
    $g_{n:n}(x) = (n + 1)(1 - e^{-x})^n e^{-x}$ (`errataMaxDensityG`, verified via
    `hasDerivAt_errataMaxCdfG`);
  - $N$ with point-mass probability mass function $p(1) = 1$, $p(n) = 0$ for $n \ge 2$
    (`errataPMF`).

  Then for all $x > 0$ and $n_1 \le n_2$ in $\mathcal{N}^+$:
  - $\frac{g_{n:n}(x)}{f_{n:n}(x)} = \frac{n+1}{n}(1 - e^{-x})$ is strictly decreasing in
    $n \in \mathcal{N}^+$;
  - both $X_{n_1:n_1} \le_{lr} Y_{n_2:n_2}$ and $X_{n_1:n_1} \le_{lr} X_{n_2:n_2}$ hold on
    $(0, \infty)$;
  - $X_{n:n} \ge_{lr} X_{n:n}$ holds for all $n \in \mathcal{N}^+$;
  - yet $\frac{g_{N:N}(x)}{f_{N:N}(x)} = \frac{g_{1:1}(x)}{f_{1:1}(x)} = 2(1 - e^{-x})$ is
    strictly increasing in $x \in (0, \infty)$, so $X_{N:N} \ge_{lr} Y_{N:N}$ fails.

- **`theorem3_8_randomMax_likelihoodRatioGe_on`** and **`theorem3_8_randomMax_likelihoodRatioGe`**:
  Prove the amended statement of Theorem 3.8 (with $n_1 \le n_2 \implies X_{n_1:n_1} \le_{lr}
  X_{n_2:n_2}$ and $X_{n:n} \ge_{lr} Y_{n:n}$) using Proposition 3.3 (`proposition3_3_weighted_on`)
  and following the proof of Theorem 3.7, as indicated by the authors' proof on line 479.

## Source & Attribution

- **Title**: *Stochastic Comparisons of Random Extremes from non-identical Random Variables*
- **Author(s)**: Amarjit Kundu, Shovan Chowdhury, Bidhan Modok
- **Copyright**: Copyright © 2024 Amarjit Kundu, Shovan Chowdhury, Bidhan Modok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.09174 (`arXiv:2402.09174`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
