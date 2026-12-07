# Sharp Bounds on Aggregate Expert Error (`arXiv:2407.16642v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Sharp bounds on aggregate expert error* by Aryeh Kontorovich and
Ariel Avital (`arXiv:2407.16642v4`, `alt2025.tex`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Missing Factor of $2$ and $\{0, 1\}$-Codomain Encoding in `eq:fopt` (`alt2025.tex`, Section 1, lines 324–340)**:
   - **Compiled source text**: Equation `eq:fopt` writes the optimal decision rule $f^{\mathrm{OPT}} : \{0, 1\}^n \to \{0, 1\}$ as
     $$f^{\mathrm{OPT}} : X \mapsto \mathrm{sign}\left(\log \frac{\theta}{1 - \theta} + \sum_{i=1}^n (2 X_i - 1)\log \alpha_i + \log \beta_i\right),$$
     where $\alpha_i = \frac{\psi_i \eta_i}{(1 - \psi_i)(1 - \eta_i)}$, $\beta_i = \frac{\psi_i (1 - \psi_i)}{\eta_i (1 - \eta_i)}$, and $\mathrm{sign}(t) := \mathbf{1}[t \ge 0] - \mathbf{1}[t < 0] \in \{-1, +1\}$ (line 443).
   - **Note**: Because $(2 X_i - 1)\log \alpha_i + \log \beta_i$ equals $2 \log(\psi_i / \bar{\eta}_i)$ for $X_i = 1$ and $2 \log(\bar{\psi}_i / \eta_i)$ for $X_i = 0$, the sum over $i \in [n]$ equals $2 \sum_{i=1}^n \bigl(X_i \log(\psi_i / \bar{\eta}_i) + \bar{X}_i \log(\bar{\psi}_i / \eta_i)\bigr)$. Comparing with the true log-posterior odds inequality `eq:NP-log` (lines 865–870),
     $$\log \frac{\theta}{\bar{\theta}} + \sum_{i=1}^n x_i \log \frac{\psi_i}{\bar{\eta}_i} + \sum_{i=1}^n \bar{x}_i \log \frac{\bar{\psi}_i}{\eta_i} \ge 0,$$
     the prior log-odds term in `eq:fopt` lacks a factor of $2$ (i.e., $2 \log(\theta / (1 - \theta))$ when compared against the unhalved sum) whenever $\theta \neq 1/2$, and the $\{0, 1\}$-valued classifier is $\mathbf{1}[\cdot \ge 0] = (1 + \mathrm{sign}(\cdot)) / 2$ rather than $\mathrm{sign}(\cdot) \in \{-1, +1\}$.
   - **Counterexample (`Papers.arxiv_2407_16642.erratum_fopt_counterexample` in `Tightness.lean`)**: For $n = 1$, $\theta = 1/5$, $\psi_1 = \eta_1 = 3/4$, and $x = (1)$, the literal argument inside `eq:fopt` evaluates to $\log(1/4) + \log(9) + \log(1) = \log(9/4) > 0$, whereas the true log-posterior odds `eq:NP-log` evaluates to $\log(1/4) + \log(3) = \log(3/4) < 0$. Consequently, the true Bayes-optimal rule `bayesOptimalRule` outputs $0$ (`false`) and achieves error probability $4/20$, strictly improving on the rule thresholding `eq:fopt` at $0$, which predicts $1$ (`true`) at $x = (1)$ and $0$ (`false`) at $x = (0)$ and incurs error probability $5/20$.
   - **Resolution in formalization**: `bayesOptimalRule` is defined using the exact log-likelihood ratio `logLikelihoodScore` (`eq:NP-log`), `two_mul_logLikelihoodScore_eq_alpha_beta` records the exact algebraic identity with the factor of $2$ restored, and `erratum_fopt_counterexample` verifies the counterexample above.

## Source & Attribution

- **Title**: *Sharp bounds on aggregate expert error*
- **Author(s)**: Aryeh Kontorovich, Ariel Avital
- **Copyright**: Copyright © 2024 Aryeh Kontorovich, Ariel Avital (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.16642 (`arXiv:2407.16642v4`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All definitions, intermediate lemmas, main theorems, tightness analyses, and counterexamples
from the compiled manuscript (`alt2025.tex`, Sections 1–4) are formalized on canonical `PMF`
and `MeasureTheory` carriers (`Bool`, `Fin n → Bool`, `ProbabilityTheory.prodPMF`,
`ProbabilityTheory.finTvDist`, and `MeasureTheory.tvDist`) inside `namespace Papers.arxiv_2407_16642`
under standard Lean axioms:

- **Section 1 & Section 4.1 (`Model.lean`, `OptimalError.lean`)**:
  - Conditionally independent binary expert model (`bernoulliPMF`, `prodBernoulliPMF`,
    `jointExpertPMF`), sensitivity (`cond_sensitivity_eq`, `eq:psi`) and specificity
    (`cond_specificity_eq`, `eq:eta`) identities, balanced accuracy (`balancedAccuracy`), and
    classifier error probability (`errorProb`).
  - Log-likelihood-ratio discriminant (`logLikelihoodScore`, `eq:NP-log`) and Bayes-optimal
    decision rule (`bayesOptimalRule`), together with Scheffé's identity
    (`l1MinOverlap_eq_one_sub_finTvDist`, `l1MinOverlap_eq_one_sub_half_tvDist`,
    `eq:lecam-scheffe`), Bayes optimality among all classifiers (`min_le_errorProb`, `eq:NP`),
    invariance across optimal tie-breaking rules (`errorProb_eq_l1MinOverlap_of_bayesOptimal`,
    `rem:ties`), and Theorem `thm:errp` (`errorProb_bayesOptimalRule`).
- **Section 3 & Section 4.2 (`UpperBound.lean`)**:
  - Hellinger affinity (`hellingerAffinity`), $\ell_1$ overlap domination
    (`l1MinOverlap_le_hellingerAffinity`, `eq:min<sqrt`), scalar base inequalities
    (`sqrt_half_one_sub_sq_le_add_sqrt` `eq:base'` and `add_sqrt_le_sqrt_one_sub_sq` `eq:base`),
    Lemma `lem:ub-lb-pq` (`hellingerAffinity_prodBernoulliPMF_bounds`), Theorem `thm:ub`
    (`errorProb_bayesOptimalRule_le`, `errorProb_bayesOptimalRule_le_balancedAccuracy`), and the
    uninformative (`upperBound_uninformative`) and perfect-expert (`upperBound_perfect_expert`)
    limiting cases.
- **Section 3 & Sections 4.3–4.5 (`LowerBound.lean`)**:
  - Auxiliary identity `eq:uvmin` (`min_eq_sqrt_mul_exp_half_abs_log`), inequality `eq:stumin`
    (`min_compProb_add_ge`), product total variation subadditivity (`prod_finTvDist_le`),
    Lemma `lem:min-tens` (`l1MinOverlap_prod_ge`), Theorem `thm:lb`
    (`errorProb_bayesOptimalRule_ge`), Theorem `thm:lb-symm`
    (`errorProb_bayesOptimalRule_symm_ge`), the $\ell_2 \le \ell_1$ comparison
    (`l2_norm_logOdds_le_l1_norm`), and exactness at $p_i = 1/2$
    (`errorProb_bayesOptimalRule_half_eq`, `symm_lowerBound_half_eq`).
- **Section 3 Tightness & Counterexamples (`Tightness.lean`)**:
  - Non-improvability of the $\sqrt{\theta \bar{\theta}}$ factor in Theorem `thm:ub` to
    $\min\{\theta, \bar{\theta}\}$ (`errorProb_one_expert_eq_min`,
    `putative_min_upperBound_strictly_lt`), small-error looseness of Theorem `thm:ub`
    (`errorProb_one_expert_half_prior`), explicit disproof of replacing $\|\gamma\|_1$ by
    $\|\gamma\|_2$ in Theorem `thm:lb` (`asymmetric_l2_counterexample_errorProb`,
    `asymmetric_l2_counterexample_putative_bound`, `asymmetric_l2_counterexample_violation`),
    and non-tightness of Theorem `thm:lb-symm` in the small-$p$ regime
    (`symm_nontight_errorProb`, `symm_nontight_lowerBound`).

## Module Map

- `Papers/arxiv_2407_16642.lean`: public umbrella module re-exporting all submodules.
- `Papers/arxiv_2407_16642/Model.lean`: Bernoulli product distributions, joint expert model,
  sensitivity/specificity identities, log-likelihood score, and Bayes-optimal rule.
- `Papers/arxiv_2407_16642/OptimalError.lean`: Scheffé's identity, Bayes optimality, tie-breaking
  invariance, and Theorem `thm:errp`.
- `Papers/arxiv_2407_16642/UpperBound.lean`: Lemma `lem:ub-lb-pq`, Theorem `thm:ub`, and limiting
  regimes.
- `Papers/arxiv_2407_16642/LowerBound.lean`: Lemma `lem:min-tens`, Theorem `thm:lb`, Theorem
  `thm:lb-symm`, and exactness at $p_i = 1/2$.
- `Papers/arxiv_2407_16642/Tightness.lean`: tightness evaluations, counterexamples, and
  formula-discrepancy verification.
- `## Formalization Notes`: source formalization notes and verified counterexample.
