# Entropies of the Poisson Distribution as Functions of Intensity (`arXiv:2411.16913v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dmitri Finkelshtein, Anatoliy Malyarenko, Yuliya Mishura, and Kostiantyn Ralchenko**, *"Entropies of the Poisson distribution as functions of intensity: "normal" and "anomalous" behavior"* (`arXiv:2411.16913v1`).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing `arXiv:2411.16913v1` (`entropies.tex`), together with the corresponding counterexamples and adjusted theorems in `namespace Papers.arxiv_2411_16913`.

---

### 1. Remark 2.2 (unnumbered display after Eq. (2.8)): Specialization of $H_{GR}(\alpha, \beta, \mathtt{p})$ at $\beta = 1$

- **Compiled statement**: Following Eq. (2.8), the unnumbered display in Remark 2.2 states that for a non-degenerate discrete probability distribution $\mathtt{p}$,
  $$H_{GR}(\alpha, 1, \mathtt{p}) = H_{GR}(\alpha, \mathtt{p}).$$
- **Mathematical note**: Substituting $\beta = 1$ and $\sum_{i=0}^\infty p_i = 1$ into Eq. (2.5) yields the Rényi entropy $H_R(\alpha, \mathtt{p}) = \frac{1}{1-\alpha}\log \sum_{i=0}^\infty p_i^\alpha$ rather than the one-parameter generalized Rényi entropy $H_{GR}(\alpha, \mathtt{p}) = -\frac{\sum_{i=0}^\infty p_i^\alpha \log p_i}{\sum_{i=0}^\infty p_i^\alpha}$. On the geometric distribution $p_i = 2^{-(i+1)}$ (`geomHalf`) at $\alpha = 2$, $H_{GR}(2, 1, \mathtt{p}) = \log 3$, whereas $H_{GR}(2, \mathtt{p}) = \frac{4}{3}\log 2 < \log 3$.
- **Lean declarations (`Papers.arxiv_2411_16913.GeneralEntropies`)**:
  - Counterexample: `geomHalf`, `isNonDegenDiscrete_geomHalf`, `genRenyiEntropyTwo_two_one_geomHalf`, `genRenyiEntropyOne_two_geomHalf`, `genRenyiEntropyOne_two_geomHalf_lt_genRenyiEntropyTwo_two_one`, `disprove_genRenyiTwo_one_eq`.
  - Repaired specialization identity: `genRenyiEntropyTwo_one_right` ($H_{GR}(\alpha, 1, \mathtt{p}) = H_R(\alpha, \mathtt{p})$).

---

### 2. Theorem 4.1(1) (Eq. (4.2)): Positivity Domain of $h(\lambda)$

- **Compiled statement**: Eq. (4.2) defines
  $$h(\lambda) := \frac{1}{2}\log\left(1 + \frac{1}{(\lambda - 1) \vee 1}\right) - \frac{1}{12\lambda + 1} > 0, \qquad \lambda > 0.$$
- **Mathematical note**: For $\lambda \in (0, 2]$, $(\lambda - 1) \vee 1 = 1$, so $h(\lambda) = \frac{1}{2}\log 2 - \frac{1}{12\lambda + 1}$, which changes sign at $\lambda = \frac{2 / \log 2 - 1}{12} \approx 0.1571$. In particular, at $\lambda = \frac{1}{10} > 0$, $h(1/10) = \frac{1}{2}\log 2 - \frac{5}{11} < 0$. On $(0, \infty)$, $h(\lambda) > 0$ holds if and only if $\lambda > \frac{2 / \log 2 - 1}{12}$ (and hence for all $\lambda \ge \frac{1}{5}$ and throughout the domain $\lambda > 1$ where Theorem 4.1 applies).
- **Lean declarations (`Papers.arxiv_2411_16913.PoissonBounds`)**:
  - Counterexample: `boundsH_one_tenth_neg`, `disprove_boundsH_pos_on_Ioi_zero`.
  - Sharp domain characterization and positivity for $\lambda > 1$: `boundsH_pos_iff`, `boundsH_pos_of_one_fifth_le`, `boundsH_pos_of_one_lt`.

---

### 3. Theorem 4.1(4)–(5) (Eqs. (3.14)–(3.17)): Exponent of $e^{-h(\lambda)}$ for $\alpha > 1$ and $\beta > 1$

- **Compiled statement**: Items 4 and 5 of Theorem 4.1 state that for $\lambda > 1$, the lower bounds Eqs. (3.14)–(3.15) for Tsallis entropy and Eqs. (3.16)–(3.17) for Sharma–Mittal entropy hold with $(2\pi\lfloor\lambda\rfloor)^{\frac{1-\alpha}{2}}$ replaced by $(2\pi\lambda)^{\frac{1-\alpha}{2}} e^{-h(\lambda)}$ (and similarly with $\beta$ in place of $\alpha$).
- **Mathematical note**: Raising the enhanced mode estimate $\mu(\lambda) < (2\pi\lambda)^{-1/2} e^{h(\lambda)}$ (Eq. (4.6)) to the power $\alpha - 1$ (resp. $\beta - 1$) yields $(2\pi\lambda)^{\frac{1-\alpha}{2}} e^{-(1-\alpha)h(\lambda)}$ (resp. $(2\pi\lambda)^{\frac{1-\beta}{2}} e^{-(1-\beta)h(\lambda)}$). When $\alpha \in (0, 1)$ (resp. $\beta \in (0, 1)$) and $\lambda > 1$, $h(\lambda) > 0$ implies $e^{-(1-\alpha)h(\lambda)} > e^{-h(\lambda)}$, so both the stronger bound and the literal $e^{-h(\lambda)}$ bound hold. When $\alpha > 1$ (resp. $\beta > 1$), however, the literal expression $\frac{1}{\alpha - 1}\bigl(1 - (2\pi\lambda)^{\frac{1-\alpha}{2}} e^{-h(\lambda)}\bigr)$ diverges to $+\infty$ as $\alpha \downarrow 1^+$ (resp. $\beta \downarrow 1^+$) for fixed $\lambda > 1$, exceeding the entropy; for instance, at $\lambda = 2, \alpha = \frac{21}{20}$ (and $\lambda = 2, \alpha = 2, \beta = \frac{21}{20}$), the literal expression exceeds $4$ while $H_T(21/20, 2) \le H_{SH}(2) < 4$ and $H_{SM}(2, 21/20, 2) \le H_{SH}(2) < 4$.
- **Lean declarations (`Papers.arxiv_2411_16913.PoissonBounds`)**:
  - Counterexamples for $\alpha > 1$ and $\beta > 1$: `disprove_poissonTsallisEntropy_literal_lower_bound`, `disprove_poissonSharmaMittalEntropy_literal_lower_bound`.
  - Literal and strengthened bounds for $0 < \alpha < 1$ and $0 < \beta < 1$: `poissonTsallisEntropy_gt_literal_of_lt_one`, `poissonTsallisEntropy_gt_repaired_of_lt_one`, `poissonSharmaMittalEntropy_gt_literal_of_lt_one`, `poissonSharmaMittalEntropy_gt_repaired_of_lt_one`.
  - Amended bounds for $\alpha > 1$ and $\beta > 1$: `poissonTsallisEntropy_gt_repaired_of_one_lt`, `poissonSharmaMittalEntropy_gt_repaired_of_one_lt`.

## Source & Attribution

- **Title**: *Entropies of the Poisson distribution as functions of intensity: "normal" and "anomalous" behavior*
- **Author(s)**: Dmitri Finkelshtein, Anatoliy Malyarenko, Yuliya Mishura, Kostiantyn Ralchenko
- **Copyright**: Copyright © 2024 Dmitri Finkelshtein, Anatoliy Malyarenko, Yuliya Mishura, Kostiantyn Ralchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.16913 (`arXiv:2411.16913`, version `arXiv:2411.16913v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Covers all definitions, lemmas, propositions, theorems, and corollaries in Sections 2–5 and the Appendix of `arXiv:2411.16913v1`, stated with bridges to `PMF ℕ`, `ProbabilityTheory.poissonMeasure`, `InformationTheory.pmfShannonEntropy`, `InformationTheory.pmfRenyiEntropy`, and `Real.mittagLefflerOne`. Graphical plots in Figures 1–12 are illustrative; the analytical claims accompanying them (including parameter antitonicity of Tsallis and Sharma–Mittal entropies and non-monotonicity of $H_{GR}(\alpha, \lambda)$ around $\alpha = 50$ on $[1, 1.15]$) are formally proved.
- **Statement notes**: Three statement discrepancies in `arXiv:2411.16913v1` (the second specialization display in Section 2, the positivity domain of $h(\lambda)$ in Section 4, and the exponent on $e^{-h(\lambda)}$ in the Tsallis and Sharma–Mittal lower bounds for $\alpha > 1$ / $\beta > 1$) are accompanied by counterexamples and sharp amended formulations; see `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2411_16913.GeneralEntropies` | Section 2: non-degenerate discrete distributions, `PMF ℕ` bridges, mode $\mu(\mathtt{p})$, Shannon, Rényi, generalized Rényi, Tsallis, and Sharma–Mittal entropies, positivity and mode lower bounds (Proposition 2.3), parameter upper bounds (Remark 2.4), and specialization identities / counterexample (Remark 2.2). |
| `Papers.arxiv_2411_16913.PoissonGammaRatio` | Appendix A.2 (Lemma A.6 prefactors): continuous Stirling–Robbins Gamma-ratio estimates, critical constant $\gamma_*$, and uniform inequalities $C_1(\alpha, \gamma) \ge 1$ and $C_2(\alpha, \gamma) \le 1$ on $[\gamma_*, 1)$. |
| `Papers.arxiv_2411_16913.PoissonSeriesLimits` | Appendix A.1 & A.2 helpers: divergence of the logarithmic Poisson series (Lemma A.1), small-$\alpha$ factorial-power ratio limit (Lemma A.3), Taylor bounds for $t - (1 + t)\log(1 + t)$, and unimodal Gaussian Riemann-sum comparison. |
| `Papers.arxiv_2411_16913.PoissonBasic` | Section 3 & Appendix A.1: Poisson distribution and `ProbabilityTheory.poissonMeasure` bridges, explicit series formulas for the six Poisson entropies (Proposition 3.1), algebraic $\psi$-representations (Corollary 3.2), and Poisson mode formula and Stirling–Robbins upper bounds (Lemma A.2). |
| `Papers.arxiv_2411_16913.PoissonAsymptotics` | Section 3 & Appendix A.2: saddle-point asymptotic $\psi(\alpha, \lambda) \sim \alpha^{-1/2}(2\pi\lambda)^{(1-\alpha)/2}$ (Lemma A.7 / Proposition 3.3(iii)) and large-$\lambda$ divergence, asymptotic equivalences, and finite limits for all six Poisson entropies (Theorem 3.4). |
| `Papers.arxiv_2411_16913.PoissonBounds` | Section 4 & Appendix A.2: Mittag-Leffler comparison bounds for $\psi(\alpha, \lambda)$ (Lemma A.6), logarithmic lower bounds, Shannon upper bound, Mittag-Leffler upper bounds for Rényi entropy, and Tsallis / Sharma–Mittal lower bounds and counterexamples (Theorem 4.1). |
| `Papers.arxiv_2411_16913.PoissonPsiDeriv` | Section 3 & Appendix A.2: partial derivatives, mixed partial symmetry, and joint $C^2$ regularity of $\psi(\alpha, \lambda)$ (Lemma A.4, Remark A.5), logarithmic derivative identities for $H_{GR}(\alpha, \lambda)$ and $H_{SH}(\lambda)$ (Corollary 3.2), and strict monotonicity of $\lambda \mapsto \psi(\alpha, \lambda)$ (Proposition 3.3(i)–(ii)). |
| `Papers.arxiv_2411_16913.PoissonMonotonicity` | Section 5: strict increasing behavior and Shannon concavity (Proposition 5.1), parameter antitonicity (Remarks 5.2–5.3), small-$\alpha$ anomalous decrease of $H_{GR}(\alpha, \lambda)$ near $\lambda = 1$ (Proposition 5.4), large-$\alpha$ non-monotonicity around $\alpha = 50$ (Remark 5.7), and monotone and anomalous regimes of $H_{GR}(\alpha, \beta, \lambda)$ (Proposition 5.8). |
