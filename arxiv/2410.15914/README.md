# On Poisson Distribution (`arXiv:2410.15914v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Dharmendra Kumar Singh, *On Poisson Distribution* (`arXiv:2410.15914v1`).

## Formalization Notes

The notes below record minor mathematical and typographical discrepancies in the compiled LaTeX source (`Sintu_1980_13+==.tex`, `arXiv:2410.15914v1`) encountered during formalization.

1. **Entireness threshold in Equation (1.2) (`Sintu_1980_13+==.tex`, lines 67–69)**
   - **Source text**: States that ${}_p\Psi_q(z)$ is an entire function if $\sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i > 1$.
   - **Note**: By the classical convergence theorem for the generalized Wright hypergeometric function (Kilbas–Saigo–Trujillo 2002, Theorem 1; Wright 1935), ${}_p\Psi_q(z)$ converges on all of $\mathbb{C}$ to an entire function whenever $\sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i > -1$ (for $\alpha_i \ge 0$). For the paper's own normalizing series ${}_1\Psi_1[m \mid (1,1); (\beta,\alpha)]$ with $\alpha \in (0, 2]$, $\beta_1 - \alpha_1 = \alpha - 1 \in (-1, 1]$ does not satisfy $\alpha - 1 > 1$; for instance, at $\alpha = \beta = 1$ one has $\alpha - 1 = 0 \le 1$, yet ${}_1\Psi_1[m \mid (1,1); (1,1)] = e^m$ is entire (`Real.mittagLeffler_one_one`).
   - **Formalization**: `Complex.analyticOnNhd_genWright`, `Complex.differentiable_genWright`, and `Real.analyticOnNhd_genWright` in `PaperLib/Analysis/FoxWright/GeneralizedWright.lean` establish entireness and global absolute convergence under the sharp condition $\sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i > -1$.

2. **Double-reciprocal prefactor in Equation (2.4) (`Sintu_1980_13+==.tex`, lines 162–165)**
   - **Source text**: Equation (2.4) prints the prefactor before the bracket as $\frac{1}{\frac{1}{{}_1\Psi_1}[m \mid \dots]}$ rather than $\frac{1}{{}_1\Psi_1[m \mid \dots]}$.
   - **Note**: The three preceding display lines (`Sintu_1980_13+==.tex`, lines 159–161) and the Method II formulas (2.5)–(2.6) carry the prefactor $\frac{1}{{}_1\Psi_1[m \mid (1,1); (\beta,\alpha)]}$. Evaluating at $\alpha = \beta = 1$ and $m = 1$ gives $\mathbb{E}[X^2] = 1^2 + 1 = 2$ (`wrightPoisson_secondMoment_one_one`), whereas the literal double reciprocal would multiply by ${}_1\Psi_1[1 \mid (1,1); (1,1)]^2 = e^2$ to yield $2e^2 \ne 2$.
   - **Formalization**: `Papers.arxiv_2410_15914.wrightPoisson_secondMoment_method1` formalizes equation (2.4) with the prefactor $\frac{1}{{}_1\Psi_1[m \mid (1,1); (\beta,\alpha)]}$, using the reciprocal Gamma convention $\Gamma(w)^{-1} = 0$ at $w \in \{-1, 0\}$ for the $r \in \{0, 1\}$ summands of ${}_2\Psi_2[m \mid (1,1),(1,1); (-1,1),(\beta,\alpha)]$.

3. **Section 2 "Variance" heading computes the second raw moment $\mathbb{E}[X^2]$ (`Sintu_1980_13+==.tex`, lines 154–182)**
   - **Source text**: Under the heading **Variance:**, equations (2.4)–(2.6) evaluate $\sum_{r=0}^\infty r^2 P(\alpha, \beta, 1, m, r)$, and lines 166 and 182 remark that setting $\alpha = \beta = 1$ yields the variance of the Poisson distribution.
   - **Note**: The sum $\sum_{r=0}^\infty r^2 P(\alpha, \beta, 1, m, r)$ is the second raw moment $\mathbb{E}[X^2] = \mathrm{Var}(X) + \mathbb{E}[X]^2$. At $\alpha = \beta = 1$ and $m = 2$, $\mathbb{E}[X^2] = 2^2 + 2 = 6$, whereas the variance is $\mathrm{Var}(X) = \mathbb{E}[X^2] - \mathbb{E}[X]^2 = 6 - 4 = 2$.
   - **Formalization**: `Papers.arxiv_2410_15914.wrightPoisson_secondMoment_method1`, `wrightPoisson_secondMoment_method2_prabhakar`, `wrightPoisson_secondMoment_method2_wright`, and `wrightPoisson_secondMoment_one_one` formalize equations (2.4)–(2.6) as $\mathbb{E}[X^2]$, and `wrightPoisson_variance_one_one` additionally proves $\mathrm{Var}(X) = m$ when $\alpha = \beta = 1$.

## Source & Attribution

- **Title**: *On Poisson Distribution*
- **Author(s)**: Dharmendra Kumar Singh
- **Copyright**: Copyright © 2024 Dharmendra Kumar Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.15914 (`arXiv:2410.15914v1`, formalized version: `arXiv:2410.15914v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All declarations in `Papers/arxiv_2410_15914/` reside in `namespace Papers.arxiv_2410_15914` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Generalized Wright hypergeometric function (`PaperLib/Analysis/FoxWright/GeneralizedWright.lean`)**:
  - Defines `Complex.genWright` and `Real.genWright` for ${}_p\Psi_q$, establishes reductions to `Complex.wright` / `Real.wright` (${}_0\Psi_1$), `Complex.prabhakar` / `Real.prabhakar` (${}_1\Psi_1$ with slope $1$), and `Complex.mittagLeffler` / `Real.mittagLeffler`, and proves global absolute convergence and entireness (`Complex.analyticOnNhd_genWright`, `Complex.differentiable_genWright`, `Real.analyticOnNhd_genWright`, `Real.contDiff_genWright`) under $\sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i > -1$ with $\alpha_i \ge 0$.
- **Definitions, Normalization & Classical Reduction (`Papers/arxiv_2410_15914/Defs.lean`)**:
  - Formalizes the Pochhammer–Gamma ratio identity (1.6) (`pochhammer_eq_gamma_div`), the normalizing denominator `wrightDenom`, the Wright-type Poisson probability mass $P(\alpha, \beta, 1, m, r)$ in both generalized Wright form (1.9) (`wrightPoissonProb`) and Prabhakar form (1.10) (`wrightPoissonProb_eq_prabhakar`), nonnegativity/positivity (`wrightPoissonProb_nonneg`, `wrightPoissonProb_pos`), total probability normalization (`hasSum_wrightPoissonProb`), the canonical `PMF ℕ` carrier (`wrightPoissonPMF`), a non-classical fractional parameter witness (`wrightPoisson_nondegenerate_example`), and the $\alpha = \beta = 1$ reduction to `ProbabilityTheory.poissonMeasure` (`wrightPoissonProb_one_one`, `wrightPoissonPMF_one_one_toMeasure`).
- **Moments, Recurrence Relation & Moment Generating Function (`Papers/arxiv_2410_15914/Moments.lean`)**:
  - **Mean**: Method I equation (2.1) (`wrightPoisson_mean_method1`), Method II Prabhakar and generalized Wright forms (2.2)–(2.3) (`wrightPoisson_mean_method2_prabhakar`, `wrightPoisson_mean_method2_wright`), and the $\alpha = \beta = 1$ evaluation $\mathbb{E}[X] = m$ (`wrightPoisson_mean_one_one`).
  - **Second Moment & Variance**: Method I equation (2.4) (`wrightPoisson_secondMoment_method1`), Method II Prabhakar and generalized Wright forms (2.5)–(2.6) (`wrightPoisson_secondMoment_method2_prabhakar`, `wrightPoisson_secondMoment_method2_wright`), and the $\alpha = \beta = 1$ evaluations $\mathbb{E}[X^2] = m^2 + m$ (`wrightPoisson_secondMoment_one_one`) and $\mathrm{Var}(X) = m$ (`wrightPoisson_variance_one_one`).
  - **Recurrence Relation**: Equations (2.7)–(2.9) (`wrightPoissonProb_succ`) and the $\alpha = \beta = 1$ specialization (`wrightPoissonProb_succ_one_one`).
  - **Moment Generating Function**: Equations (2.10)–(2.11) on `ProbabilityTheory.mgf` in both Prabhakar and generalized Wright denominator forms (`wrightPoisson_mgf_mittagLeffler`, `wrightPoisson_mgf_wright`) and the $\alpha = \beta = 1$ evaluation $M_X(t) = \exp(m(e^t - 1))$ (`wrightPoisson_mgf_one_one`).

Minor typographical and terminological discrepancies in the source preprint are documented in `## Formalization Notes`.
