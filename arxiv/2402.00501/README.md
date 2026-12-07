# Equivalence of Empirical Risk Minimization to Regularization on the Family of $f$-Divergences

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Francisco Daunas, Iñaki Esnaola, Samir M. Perlaza, and H. Vincent Poor**,
*Equivalence of the Empirical Risk Minimization to Regularization on the Family of $f$-Divergences*,
`arXiv:2402.00501v2` (2024), under standard Lean axioms.

## Source & Attribution

- **Title**: *Equivalence of the Empirical Risk Minimization to Regularization on the Family of $f$-Divergences*
- **Author(s)**: Francisco Daunas, Iñaki Esnaola, Samir M. Perlaza, H. Vincent Poor
- **Copyright**: Copyright © 2024 Francisco Daunas, Iñaki Esnaola, Samir M. Perlaza, H. Vincent Poor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.00501 (`arXiv:2402.00501v2`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

This directory formalizes the mathematical definitions, theorems, corollaries, lemmas, and worked
examples of `arXiv:2402.00501v2` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with all paper-specific declarations placed in `namespace Papers.arxiv_2402_00501`:

- **Empirical Risk Minimization (Section II)**: Given a model space $\mathcal{M}$ (including the
  Euclidean subset specialization $\mathcal{M} \subseteq \mathbb{R}^d$), pattern space
  $\mathcal{X}$, label space $\mathcal{Y}$, hypothesis map
  $h : \mathcal{M} \times \mathcal{X} \to \mathcal{Y}$, nonnegative loss function
  $\ell : \mathcal{Y} \times \mathcal{Y} \to [0, \infty)$ satisfying $\ell(y, y) = 0$, and dataset
  $\boldsymbol{z} = ((x_1, y_1), \dots, (x_n, y_n))$, the empirical risk
  $\mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta}) = \frac{1}{n} \sum_{i=1}^n \ell(h(\boldsymbol{\theta}, x_i), y_i)$
  and its minimizer set $\mathcal{T}(\boldsymbol{z}) = \arg\min_{\boldsymbol{\theta} \in \mathcal{M}} \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})$
  are formalized along with existence of solutions on finite nonempty model sets and concrete
  Euclidean witnesses where $\mathcal{T}(\boldsymbol{z}) = \emptyset$.
- **ERM with $f$-Divergence Regularization (Sections III-A–III-C)**: For a reference probability
  measure $Q \in \triangle(\mathcal{M})$, regularization factor $\lambda > 0$, and strictly convex
  differentiable $f$-divergence generator $f$ with $f(1) = 0$, the expected empirical risk
  $\mathsf{R}_{\boldsymbol{z}}(P) = \int \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})\,\mathrm{d}P(\boldsymbol{\theta})$
  (Definition 1) and the Csiszár $f$-divergence
  $\mathsf{D}_f(P \| Q) = \int f\left(\frac{\mathrm{d}P}{\mathrm{d}Q}(\boldsymbol{\theta})\right)\,\mathrm{d}Q(\boldsymbol{\theta})$
  (Definition 2, together with its consistency bridge to `InformationTheory.fDiv`) define the
  ERM-$f$DR optimization problem over $\triangle_Q(\mathcal{M}) = \{P \in \triangle(\mathcal{M}) : P \ll Q\}$
  (both in real Bochner form `ermFDRObjective` and extended-real `EReal` form `ermFDRObjectiveFDiv`).
  Theorem 1 proves that when a multiplier $\beta \in \mathcal{B}$ satisfies the normalization condition
  $\int \dot{f}^{-1}\left(-\frac{\beta + \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})}{\lambda}\right)\,\mathrm{d}Q(\boldsymbol{\theta}) = 1$,
  the measure $P_{\boldsymbol{\Theta}|\boldsymbol{Z}=\boldsymbol{z}}^{(Q, \lambda)}$ with
  Radon–Nikodym derivative $\dot{f}^{-1}\left(-\frac{\beta + \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})}{\lambda}\right)$
  is the unique global minimizer of $\mathsf{R}_{\boldsymbol{z}}(P) + \lambda \mathsf{D}_f(P \| Q)$
  over $\triangle_Q(\mathcal{M})$ (including unconditionally over all $P \in \triangle_Q(\mathcal{M})$
  with `Integrable L P` in `ermFDROptimalMeasure_fDiv_isUniqueMinimizer` and
  `ermFDROptimalMeasure_fDiv_isUniqueMinimizer_of_fDivAtZero_eq_top`). Corollary 1 establishes that
  $P_{\boldsymbol{\Theta}|\boldsymbol{Z}=\boldsymbol{z}}^{(Q, \lambda)}$ and $Q$ are mutually
  absolutely continuous and share the same topological support.
- **Closed-Form Solutions for Six $f$-Divergences (Section III-D)**: Explicit generators, strict
  convexity proofs, derivatives $\dot{f}$, inverse derivatives $\dot{f}^{-1}$, optimal
  Radon–Nikodym densities, canonical `InformationTheory` bridges (`klDiv`, `jeffreysDiv`,
  `hellingerSq`, `fDiv`, `chiSqDiv`), unconditional `EReal` unique minimizer theorems, and
  continuous non-Dirac joint non-vacuity witnesses are formalized for Kullback–Leibler divergence
  ($f(x) = x \log x$), reverse relative entropy ($f(x) = -\log x$), Jeffrey's divergence
  ($f(x) = (x - 1)\log x$ via the principal branch $W_0$ of the Lambert $W$ function, `Real.lambertW`),
  Hellinger divergence ($f(x) = (1 - \sqrt{x})^2$), Jensen–Shannon divergence
  ($f(x) = x \log\frac{2x}{x+1} + \log\frac{2}{x+1}$), and Pearson $\chi^2$ divergence
  ($f(x) = (x - 1)^2$).
- **Analysis of the Regularization Factor and Worked Gamma Examples (Section IV)**: The set of
  permissible regularization factors $\mathcal{A}, \mathcal{A}_{\mathrm{a.e.}} \subseteq (0, \infty)$,
  the normalization functions $N_{Q, \boldsymbol{z}}$ and $N_{Q, \boldsymbol{z}}^{\mathrm{a.e.}}$,
  the threshold parameters $t^\star_{Q, \boldsymbol{z}} = \inf \mathcal{B}$ and
  $\lambda^\star = \inf \mathcal{A}$, Lemmas 2–4 (both repaired statements and counterexamples,
  including the $\mathrm{Gamma}(5, 2)$ Hellinger counterexample to the remark at line 790), and the
  worked continuous examples on canonical `ProbabilityTheory.gammaMeasure 3 2` with reverse relative
  entropy $f(x) = -\log x$ for $\boldsymbol{z} = ((1, 0))$ (Example 1: boundary integral equal to
  $2$, $\mathcal{A} = (1/2, \infty)$, $\mathcal{A}_{\mathrm{a.e.}} = [1/2, \infty)$, and unique
  optimal measure $\mathrm{Gamma}(1, 2)$ at $\lambda = 1/2$) and $\boldsymbol{z} = ((1, 1))$
  (Example 2: divergent boundary integral equal to $\infty$, $\mathcal{A} = (0, \infty)$).
- **Equivalence of $f$-Divergence Regularization via Risk Transformation (Section V)**: Theorem 2
  and Example 3 establish that for any two strictly convex differentiable $f$-divergence generators
  $f$ and $g$, transforming the empirical risk via
  $v(t) = -\lambda \dot{g}\left(\dot{f}^{-1}\left(-\frac{N_{Q, \boldsymbol{z}}(\lambda) + t}{\lambda}\right)\right) - N'_{Q, \boldsymbol{z}}(\lambda)$
  makes the unique optimal measure of the $g$-divergence problem identical to that of the original
  $f$-divergence problem (`IsSimultaneousFDivMinimizer`), with minimum objective values coinciding
  under additive calibration of $N'_{Q, \boldsymbol{z}}(\lambda)$.

## Formalization Notes

Several compiled formulas and lemmas in `arXiv:2402.00501v2` do not hold literally as printed on
all intended-domain instances satisfying the paper's standing assumptions; each has a compiling
standard-Lean-axioms counterexample theorem and a sharp repaired theorem in `Papers.arxiv_2402_00501`:

- **Section III-C, Theorem 1 (`\label{Theo_f_ERMRadNik}`, `ISIT_2024a__Arxiv_V2.tex:370-393`, `arXiv:2402.00501v2`)**:
  `Papers.arxiv_2402_00501.theo_f_ERMRadNik_Ioi_counterexample` (repaired in
  `Papers.arxiv_2402_00501.integrable_risk_and_gen_optimalMeasure_of_Ici`,
  `Papers.arxiv_2402_00501.theo_f_ERMRadNik_on_support`,
  `Papers.arxiv_2402_00501.theo_f_ERMRadNik_fDiv_on_support`,
  `Papers.arxiv_2402_00501.theo_f_ERMRadNik_fDiv_on_support_of_fDivAtZero_eq_top`,
  `Papers.arxiv_2402_00501.theo_f_ERMRadNik_fDiv_of_integrable_risk_of_fDivAtZero_eq_top`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_lintegral_isUniqueMinimizer`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_lintegral_isUniqueMinimizer_of_fDivAtZero_eq_top`,
  `Papers.arxiv_2402_00501.theo_f_ERMRadNik_lintegral_on_support`,
  `Papers.arxiv_2402_00501.theo_f_ERMRadNik_lintegral_on_support_of_fDivAtZero_eq_top`, and
  `Papers.arxiv_2402_00501.theo_f_ERMRadNik_lintegral_of_integrable_risk_of_fDivAtZero_eq_top`).
- **Section III-D3, Eq. (14b) (`\label{Eq_f_Jeff_dPdQ}`, `ISIT_2024a__Arxiv_V2.tex:531-534`, `arXiv:2402.00501v2`)**:
  `Papers.arxiv_2402_00501.jeffreysPrintedDensity_counterexample` (repaired in
  `Papers.arxiv_2402_00501.ermFDROptimalDensity_jeffreysGenDerivInv`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_jeffreys_isUniqueMinimizer`, and
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_jeffreys_fDiv_isUniqueMinimizer`).
- **Section IV, Lemma 2 (`\label{lemm_InfDevKfDR}`, `ISIT_2024a__Arxiv_V2.tex:710-713`, `arXiv:2402.00501v2`)**:
  `Papers.arxiv_2402_00501.lemm_InfDevKfDR_counterexample_kl` and
  `Papers.arxiv_2402_00501.kl_normalizationFun_strictAntiOn` (repaired in
  `Papers.arxiv_2402_00501.strictMonoOn_normalizationFun_of_pos`,
  `Papers.arxiv_2402_00501.strictMonoOn_aeNormalizationFun_of_pos_ae`,
  `Papers.arxiv_2402_00501.continuousOn_normalizationFun_of_lowerBdd`,
  `Papers.arxiv_2402_00501.continuousOn_normalizationFun_of_Iio_of_pos_ae`, and
  `Papers.arxiv_2402_00501.revKL_normalizationFun_strictMonoOn`).
- **Section IV, Eq. (22) (`ISIT_2024a__Arxiv_V2.tex:724`, `arXiv:2402.00501v2`)**:
  `Papers.arxiv_2402_00501.eq22_normalizationFun_tStar_counterexample` (repaired in
  `Papers.arxiv_2402_00501.eq22_repaired_least_eq_inf`).
- **Section IV, Lemma 3 and Eq. (24) (`ISIT_2024a__Arxiv_V2.tex:731-748`, `arXiv:2402.00501v2`)**:
  `Papers.arxiv_2402_00501.lemm_fDR_kset_counterexample_chiSq` and
  `Papers.arxiv_2402_00501.lemm_fDR_kset_jensenShannon_omittedDiv_counterexample` (repaired in
  `Papers.arxiv_2402_00501.lemm_fDR_kset_repaired`,
  `Papers.arxiv_2402_00501.lemm_fDR_kset_ae_repaired`, and
  `Papers.arxiv_2402_00501.lemm_fDR_kset_integrableBetaSet`).
- **Section IV, Lemma 4 and Line-790 Hellinger Remark (`ISIT_2024a__Arxiv_V2.tex:778-790`, `arXiv:2402.00501v2`)**:
  `Papers.arxiv_2402_00501.lemm_fDR_No_minRegF_nneg_counterexample` and
  `Papers.arxiv_2402_00501.hellinger_gamma5_2_no_solution_counterexample` (repaired in
  `Papers.arxiv_2402_00501.lemm_fDR_No_minRegF_nneg_repaired`).
- **Section V, Theorem 2 (`\label{Theo_ERMfDRType1To2}`, Eqs. (30)–(31), `ISIT_2024a__Arxiv_V2.tex:822-840`, `arXiv:2402.00501v2`) and Example 3 (`\label{Ex4_Type2}`, `Example4Type_II.tex:21`)**:
  `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_printedSign_counterexample` and
  `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_minValue_shift_counterexample` (repaired in
  `Papers.arxiv_2402_00501.transformedRiskFun_density_eq`,
  `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_optimalMeasure_eq`,
  `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_equivalence`,
  `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_fDiv_equivalence`,
  `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_fDiv_equivalence_of_fDivAtZero_eq_top`,
  `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_minValue_eq`,
  `Papers.arxiv_2402_00501.example4_reverseKL_density_eq_kl_gibbs`, and
  `Papers.arxiv_2402_00501.example4_equivalence_fDiv_isUniqueMinimizer`).

Below are the detailed mathematical analyses of these seven statement discrepancies in
`arXiv:2402.00501v2` together with their standard-Lean-axioms counterexamples and sharp repaired
theorems:

1. **Section III-C, Theorem 1 (`\label{Theo_f_ERMRadNik}`, `ISIT_2024a__Arxiv_V2.tex:370-393`) — Omitted Integrability Condition When $f$ Only Lives on $(0, \infty)$ with $f(0^+) = +\infty$**:
   - **Printed statement**: Under strict convexity and differentiability of $f$ together with existence of a normalizing multiplier $\beta \in \mathcal{B}$ (Eqs. (10a)–(10b)), claims that $P^\star$ with Radon–Nikodym density $\dot{f}^{-1}(-(\beta + \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta}))/\lambda)$ is the unique minimizer of $\min_{P \in \triangle_Q(\mathcal{M})} \mathsf{R}_{\boldsymbol{z}}(P) + \lambda D_f(P \,\|\, Q)$, without assuming $f$ extends continuously to $0$ or assuming integrability of the risk / divergence.
   - **Mathematical analysis**:
     1. When $f$ extends strictly convexly to $[0, \infty)$ (e.g., KL, Hellinger, Jensen–Shannon, Pearson $\chi^2$), the supporting-line bound at $0 \in [0, \infty)$ together with $r^\star \in L^1(Q)$ automatically forces $\mathsf{L}_{\boldsymbol{z}} \cdot r^\star \in L^1(Q)$ and $(f \circ r^\star) \in L^1(Q)$ without assuming $\mathsf{L}_{\boldsymbol{z}} \in L^1(Q)$, so Theorem 1 holds unconditionally (`integrable_risk_and_gen_optimalMeasure_of_Ici`).
     2. When $f$ is strictly convex only on $(0, \infty)$ with $f(0^+) = +\infty$ (`InformationTheory.fDivAtZero f = ⊤`, such as Reverse KL $f(x) = -\log x$), one can have $Q$ a probability measure, $\mathsf{L}_{\boldsymbol{z}} \ge 0$, $\beta \in \mathcal{B}$, and $\int r^\star\,\mathrm{d}Q = 1$, while both $\int \mathsf{L}_{\boldsymbol{z}}\,\mathrm{d}P^\star = \infty$ and $D_f(P^\star \,\|\, Q) = \infty$, so $P^\star \neq Q$ both attain extended-real objective $+\infty$ and $P^\star$ fails unique optimality unless an integrability assumption (such as $\mathsf{L}_{\boldsymbol{z}} \in L^1(Q)$, or $\mathsf{L}_{\boldsymbol{z}} \in L^1(P^\star)$ and $f \circ (\mathrm{d}P^\star/\mathrm{d}Q) \in L^1(Q)$) is imposed.
   - **Formalization**: `Papers.arxiv_2402_00501.theo_f_ERMRadNik_Ioi_counterexample` constructs $Q = \sum_{n=0}^{\infty} 2^{-(n+1)} \delta_n$ on $\mathbb{R}$, $f(x) = -\log x$, $\lambda = 1$, $\beta = 0$, $h(\theta, x) = x\sqrt{a \exp(2^\theta)}$ with $a = \sum_{n=0}^\infty 2^{-(n+1)}\exp(-2^n)$, $\ell(y_1, y_2) = (y_1 - y_2)^2$, and $\boldsymbol{z} = ((1, 0))$ (so $\mathsf{L}_{\boldsymbol{z}}(\theta) = a\exp(2^\theta)$ and $r^\star(\theta) = a^{-1}\exp(-2^\theta)$), proving $0 \in \mathcal{B}$, $\int r^\star\,\mathrm{d}Q = 1$, $P^\star \in \triangle_Q(\mathbb{R})$, $P^\star \neq Q$, and $\mathsf{R}_{\boldsymbol{z}}(P^\star) + D_f(P^\star \,\|\, Q) = +\infty = \mathsf{R}_{\boldsymbol{z}}(Q) + D_f(Q \,\|\, Q)$ in `EReal`. The sharp Case-1 repairs are proved in `Papers.arxiv_2402_00501.integrable_risk_and_gen_optimalMeasure_of_Ici`, `Papers.arxiv_2402_00501.theo_f_ERMRadNik_on_support`, `Papers.arxiv_2402_00501.theo_f_ERMRadNik_fDiv_on_support`, `Papers.arxiv_2402_00501.ermFDROptimalMeasure_lintegral_isUniqueMinimizer`, `Papers.arxiv_2402_00501.theo_f_ERMRadNik_lintegral_on_support`, and the explicit integrability-guarded `*_of_fDivAtZero_eq_top` variants (`Papers.arxiv_2402_00501.theo_f_ERMRadNik_fDiv_on_support_of_fDivAtZero_eq_top`, `Papers.arxiv_2402_00501.theo_f_ERMRadNik_fDiv_of_integrable_risk_of_fDivAtZero_eq_top`, `Papers.arxiv_2402_00501.ermFDROptimalMeasure_lintegral_isUniqueMinimizer_of_fDivAtZero_eq_top`, `Papers.arxiv_2402_00501.theo_f_ERMRadNik_lintegral_on_support_of_fDivAtZero_eq_top`, `Papers.arxiv_2402_00501.theo_f_ERMRadNik_lintegral_of_integrable_risk_of_fDivAtZero_eq_top`).

2. **Section III-D3, Equation (14b) (`\label{Eq_f_Jeff_dPdQ}`, `ISIT_2024a__Arxiv_V2.tex:531-534`) — Omitted Minus Sign in the Jeffrey's Divergence Radon–Nikodym Derivative**:
   - **Printed statement**: For $f(x) = x \log x - \log x$ with derivative $\dot{f}(x) = \log x + 1 - x^{-1}$ (Eq. (14a)), Equation (14b) writes
     $$\frac{\mathrm{d}P_{\boldsymbol{\Theta}|\boldsymbol{Z}=\boldsymbol{z}}^{(Q, \lambda)}}{\mathrm{d}Q}(\boldsymbol{\theta}) = \exp\left( W_0\left(\exp\left(\frac{\beta + \lambda + \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})}{\lambda}\right)\right) \frac{\beta + \lambda + \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})}{\lambda} \right),$$
     with a product inside the outer exponential.
   - **Mathematical analysis**: Solving $\dot{f}(x) = \log x + 1 - x^{-1} = u$ for $x > 0$ gives $x^{-1} - \log x = 1 - u$, so $x^{-1} \exp(x^{-1}) = \exp(1 - u)$ and hence $x^{-1} = W_0(\exp(1 - u))$, or equivalently
     $$x = \frac{1}{W_0(\exp(1 - u))} = \exp\big(W_0(\exp(1 - u)) + u - 1\big).$$
     Substituting $u = -\frac{\beta + \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})}{\lambda}$ (so $1 - u = \frac{\beta + \lambda + \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})}{\lambda}$) gives a difference inside the outer exponential rather than a product.
   - **Formalization**: `Papers.arxiv_2402_00501.jeffreysPrintedDensity_counterexample` proves that on $\mathcal{M} = \mathbb{R}$ with any reference probability measure $Q$ (such as $Q = \delta_0$), $h(\theta, x) = x\theta$, $\ell(y_1, y_2) = (y_1 - y_2)^2$, $\boldsymbol{z} = ((0, 0))$ ($\mathsf{L}_{\boldsymbol{z}} \equiv 0$), $\lambda = 1$, and normalizing multiplier $\beta = 0 \in \mathcal{B}$, the true optimal density evaluates to $1$ and integrates to $1$, whereas `jeffreysPrintedDensity` evaluates to $e \neq 1$, violates first-order stationarity, and integrates to $e \neq 1$. The repaired density and optimality theorems are proved in `Papers.arxiv_2402_00501.ermFDROptimalDensity_jeffreysGenDerivInv`, `Papers.arxiv_2402_00501.ermFDROptimalDensity_jeffreysGenDerivInv_eq_inv_lambertW`, `Papers.arxiv_2402_00501.ermFDROptimalMeasure_jeffreys_isUniqueMinimizer`, and `Papers.arxiv_2402_00501.ermFDROptimalMeasure_jeffreys_fDiv_isUniqueMinimizer`.

3. **Section IV, Lemma 2 (`\label{lemm_InfDevKfDR}`, `ISIT_2024a__Arxiv_V2.tex:710-713`) — Direction of Monotonicity of the Normalization Function $N_{Q, \boldsymbol{z}}$**:
   - **Printed statement**: "The function $N_{Q, \boldsymbol{z}}$ in (18) is strictly increasing and continuous."
   - **Mathematical analysis**: By Eqs. (18b)–(19), $t = N_{Q, \boldsymbol{z}}(\gamma)$ satisfies
     $$\int \dot{f}^{-1}\left(-\frac{t + \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})}{\gamma}\right)\,\mathrm{d}Q(\boldsymbol{\theta}) = 1.$$
     Since $\dot{f}^{-1}$ is strictly increasing, the monotonicity direction of $\gamma \mapsto N_{Q, \boldsymbol{z}}(\gamma)$ depends on the sign of $N_{Q, \boldsymbol{z}}(\gamma) + \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})$ (governed by $-\dot{f}(1)$):
     - When $N_{Q, \boldsymbol{z}}(\gamma) + \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta}) > 0$ (as for Reverse Relative Entropy $f(x) = -\log x$, where $\dot{f}(1) = -1 < 0$), $N_{Q, \boldsymbol{z}}$ is strictly increasing and continuous.
     - Conversely, for Kullback–Leibler divergence $f(x) = x \log x$ (Section III-D1), where $\dot{f}(1) = 1 > 0$ and $\dot{f}^{-1}(u) = \exp(u - 1)$, Eq. (19) solves explicitly to
       $$N_{Q, \boldsymbol{z}}(\gamma) = -\gamma + \gamma \log \int \exp\left(-\frac{\mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})}{\gamma}\right)\,\mathrm{d}Q(\boldsymbol{\theta}) \le -\gamma < 0,$$
       which is strictly *decreasing* on $(0, \infty)$ for every dataset $\boldsymbol{z}$ and reference probability measure $Q$.
   - **Formalization**: `Papers.arxiv_2402_00501.lemm_InfDevKfDR_counterexample_kl` proves $N_{Q, \boldsymbol{z}}(2) = -2 < -1 = N_{Q, \boldsymbol{z}}(1)$ for $1 < 2$ under KL divergence on $\mathcal{M} = \mathbb{R}$, and `Papers.arxiv_2402_00501.kl_normalizationFun_strictAntiOn` establishes strict antitonicity in full generality; the repaired monotonicity and continuity results are proved in `Papers.arxiv_2402_00501.strictMonoOn_normalizationFun_of_pos`, `Papers.arxiv_2402_00501.strictMonoOn_aeNormalizationFun_of_pos_ae`, `Papers.arxiv_2402_00501.continuousOn_normalizationFun_of_lowerBdd`, `Papers.arxiv_2402_00501.continuousOn_aeNormalizationFun_of_lowerBdd_ae`, `Papers.arxiv_2402_00501.continuousOn_normalizationFun_of_Iio_of_pos_ae`, `Papers.arxiv_2402_00501.continuousOn_aeNormalizationFun_of_Iio_of_pos_ae`, `Papers.arxiv_2402_00501.revKL_normalizationFun_strictMonoOn`, `Papers.arxiv_2402_00501.revKL_normalizationFun_continuousOn`, and `Papers.arxiv_2402_00501.revKL_aeNormalizationFun_continuousOn`.

4. **Section IV, Equation (22) (`ISIT_2024a__Arxiv_V2.tex:724`) — Swapped Function and Argument in $\lambda^\star = N_{Q, \boldsymbol{z}}(t^\star_{Q, \boldsymbol{z}})$**:
   - **Printed statement**: $\lambda^\star \triangleq \inf \mathcal{A} = N_{Q, \boldsymbol{z}}(t^\star_{Q, \boldsymbol{z}})$.
   - **Mathematical analysis**: By Eq. (18b), $N_{Q, \boldsymbol{z}} : \mathcal{A} \to \mathcal{B}$ maps regularization factors $\gamma \in \mathcal{A}$ to normalizing multipliers $\beta \in \mathcal{B}$, so $t^\star_{Q, \boldsymbol{z}} = \inf \mathcal{B}$ lies on the codomain side rather than generally in $\mathcal{A}$, and even when $t^\star_{Q, \boldsymbol{z}} \in \mathcal{A}$, $N_{Q, \boldsymbol{z}}(t^\star_{Q, \boldsymbol{z}})$ does not equal $\inf \mathcal{A}$. When $N_{Q, \boldsymbol{z}}$ is strictly increasing and $\mathcal{B}_{\mathrm{int}}$ attains its minimum $t^\star = N_{Q, \boldsymbol{z}}(\gamma_0)$, the relation is $\lambda^\star = \inf \mathcal{A} = \gamma_0 = N_{Q, \boldsymbol{z}}^{-1}(t^\star)$, i.e., $N_{Q, \boldsymbol{z}}(\lambda^\star) = t^\star$.
   - **Formalization**: `Papers.arxiv_2402_00501.eq22_normalizationFun_tStar_counterexample` constructs $f(x) = -\log x - x + 1$, $Q = \mathrm{vol}|_{[0,1]}$, and $L \equiv 0$, where $\mathcal{A} = (0, \infty)$ ($\lambda^\star = 0$) and $\mathcal{B}(1) = (1, \infty)$ ($t^\star = 1 \in \mathcal{A}$), giving $N_{Q, \boldsymbol{z}}(t^\star) = N_{Q, \boldsymbol{z}}(1) = 2 \neq 0 = \lambda^\star$; the repaired inverse relation is proved in `Papers.arxiv_2402_00501.eq22_repaired_least_eq_inf`.

5. **Section IV, Lemma 3 (`\label{lemm_fDR_kset}`, `ISIT_2024a__Arxiv_V2.tex:731-748`) and Equation (24) — Ray Direction and Omitted $1/\lambda$ Factor**:
   - **Printed statement**: Claims $(t^\star_{Q, \boldsymbol{z}}, \infty) \subseteq \mathcal{B} \subseteq [t^\star_{Q, \boldsymbol{z}}, \infty)$ whenever $\mathcal{B} \neq \emptyset$, and that $\mathcal{B} = [t^\star_{Q, \boldsymbol{z}}, \infty)$ iff $\int \dot{f}^{-1}(-t^\star_{Q, \boldsymbol{z}} - \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta}))\,\mathrm{d}Q(\boldsymbol{\theta}) < \infty$ (Eq. (24)).
   - **Mathematical analysis**:
     1. In Eq. (10a), $\mathcal{B} = \{t \in \mathbb{R} : \forall \boldsymbol{\theta} \in \mathrm{supp}\,Q,\; 0 < \dot{f}^{-1}(-(t + \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta}))/\lambda)\}$. When the positivity domain of $\dot{f}^{-1}$ is bounded below rather than above—such as Pearson $\chi^2$ divergence $f(x) = (x - 1)^2$, where $\dot{f}^{-1}(u) = 1 + u/2 > 0 \iff u > -2$—$\mathcal{B}$ is the *lower* ray $(-\infty, 2\lambda - \sup_{\mathrm{supp}\,Q} \mathsf{L}_{\boldsymbol{z}})$ rather than an upper ray.
     2. In Eq. (24), the argument of $\dot{f}^{-1}$ omits division by $\lambda$, writing $-t^\star_{Q, \boldsymbol{z}} - \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})$ instead of $-\frac{t^\star_{Q, \boldsymbol{z}} + \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})}{\lambda}$; for Jensen–Shannon divergence at $\lambda = 1/2$, the unscaled integrand is bounded and $Q$-integrable while the true boundary optimal density diverges and is not $Q$-integrable. Moreover, boundary integrability characterizes membership of $t^\star$ in the integrable multiplier set $\mathcal{B}_{\mathrm{int}}$ (`integrableBetaSet`).
   - **Formalization**: `Papers.arxiv_2402_00501.lemm_fDR_kset_counterexample_chiSq` ($\chi^2$ lower ray $\mathcal{B} = (-\infty, 2)$) and `Papers.arxiv_2402_00501.lemm_fDR_kset_jensenShannon_omittedDiv_counterexample` (Jensen–Shannon at $\lambda = 1/2$); repaired statements in `Papers.arxiv_2402_00501.lemm_fDR_kset_repaired`, `Papers.arxiv_2402_00501.lemm_fDR_kset_ae_repaired`, and `Papers.arxiv_2402_00501.lemm_fDR_kset_integrableBetaSet`.

6. **Section IV, Lemma 4 (`\label{lemm_fDR_No_minRegF_nneg}`, `ISIT_2024a__Arxiv_V2.tex:778-782`) and Line-790 Hellinger Remark (`ISIT_2024a__Arxiv_V2.tex:790`)**:
   - **Printed statement**: Claims that if $\dot{f}^{-1}$ is nonnegative and $\mathcal{B} \neq \emptyset$, then $\mathcal{B} = (t^\star_{Q, \boldsymbol{z}}, \infty)$ and $\mathcal{A} = (0, \infty)$, and remarks at line 790 that this applies to Hellinger divergence so that Hellinger ERM-$f$DR has a unique solution for all $\lambda \in (0, \infty)$.
   - **Mathematical analysis**:
     1. When $\dot{f}^{-1} : \mathbb{R} \to (0, \infty)$ is strictly positive on all of $\mathbb{R}$ (e.g., KL or Jeffrey's divergence), $\mathcal{B} = \mathbb{R}$ has no finite lower endpoint $t^\star_{Q, \boldsymbol{z}} \in \mathbb{R}$.
     2. Nonnegativity of $\dot{f}^{-1}$ alone does not yield $\mathcal{A} = (0, \infty)$ unless $\dot{f}^{-1}$ maps onto $(0, \infty)$ ($\lim_{u \to -\infty} \dot{f}^{-1}(u) = 0$ and $\lim_{u \to +\infty} \dot{f}^{-1}(u) = +\infty$). For Hellinger divergence, $\dot{f}^{-1}(u) = (1 - u)^{-2} \ge 0$ is the inverse derivative only on $u < 1$. On $Q = \mathrm{Gamma}(5, 2)$ with $\mathsf{L}_{\boldsymbol{z}}(\theta) = \theta^2$, every $\beta$ in the Hellinger domain satisfies $\int \dot{f}^{-1}(-(\beta + \theta^2)/\lambda)\,\mathrm{d}Q(\theta) \le \frac{2}{3}\lambda^2$, so no normalizing multiplier exists for any $0 < \lambda < \sqrt{3/2}$, including $\lambda = 1$ ($1 \notin \mathcal{A}$ and $\mathcal{A} \neq (0, \infty)$).
   - **Formalization**: `Papers.arxiv_2402_00501.lemm_fDR_No_minRegF_nneg_counterexample` and `Papers.arxiv_2402_00501.hellinger_gamma5_2_no_solution_counterexample`; repaired statement in `Papers.arxiv_2402_00501.lemm_fDR_No_minRegF_nneg_repaired`.

7. **Section V, Theorem 2 (`\label{Theo_ERMfDRType1To2}`, Eqs. (30)–(31), `ISIT_2024a__Arxiv_V2.tex:822-858`) and Example 3 (`\label{Ex4_Type2}`, `Example4Type_II.tex:21`)**:
   - **Printed statement**: Defines $v(t) = \lambda \dot{g}(\dot{f}^{-1}(-(N_{Q, \boldsymbol{z}}(\lambda) + t)/\lambda)) - N'_{Q, \boldsymbol{z}}(\lambda)$ in Eq. (31) and writes equality of minimum objective values in Eq. (30).
   - **Mathematical analysis**:
     1. In Eq. (31), substituting $v(\mathsf{L}_{\boldsymbol{z}}(\theta))$ into $\dot{g}^{-1}(-(N'_{Q, \boldsymbol{z}}(\lambda) + v(\mathsf{L}_{\boldsymbol{z}}(\theta)))/\lambda)$ requires a leading minus sign:
        $$v(t) = -\lambda \dot{g}\left(\dot{f}^{-1}\left(-\frac{N_{Q, \boldsymbol{z}}(\lambda) + t}{\lambda}\right)\right) - N'_{Q, \boldsymbol{z}}(\lambda).$$
        (In `Example4Type_II.tex` line 21, "$f(t) = -\log(t)$" is also a typographical slip for the KL generator $f(t) = t \log t$ of Section III-D1.)
     2. The optimal probability measures coincide for every constant $N'_{Q, \boldsymbol{z}}(\lambda)$, whereas the minimum objective *values* in Eq. (30) shift additively by $-N'_{Q, \boldsymbol{z}}(\lambda)$ and coincide when $N'_{Q, \boldsymbol{z}}(\lambda)$ is calibrated to match the two objective functionals at $P^\star$.
   - **Formalization**: `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_printedSign_counterexample` (showing that for every $\mathrm{normG} \in \mathbb{R}$, the printed $+\lambda$ sign produces an everywhere-negative density so $\mathrm{normG} \notin \mathcal{B}$ and the resulting measure is $0 \neq P^\star$) and `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_minValue_shift_counterexample`; repaired statements in `Papers.arxiv_2402_00501.transformedRiskFun_density_eq`, `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_optimalMeasure_eq`, `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_equivalence`, `Papers.arxiv_2402_00501.IsSimultaneousFDivMinimizer`, `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_fDiv_equivalence`, `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_fDiv_equivalence_of_fDivAtZero_eq_top`, `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_fDiv_equivalence_of_both_fDivAtZero_eq_top`, `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_minValue_eq`, `Papers.arxiv_2402_00501.example4TransformedRisk_eq_transformedRiskFun`, `Papers.arxiv_2402_00501.example4_reverseKL_density_eq_kl_gibbs`, and `Papers.arxiv_2402_00501.example4_equivalence_fDiv_isUniqueMinimizer`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2402.00501v2`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section II: Empirical Risk Minimization Problem (`\label{sec:ERMproblem}`, Eqs. (1)–(5)) | `Papers.arxiv_2402_00501.EmpiricalRisk` | `EuclideanModelSet`, `empiricalRisk`, `empiricalRisk_nonneg`, `empiricalRisk_eq_zero_iff`, `ermSolutionSet`, `ermSolutionSet_nonempty_of_finite`, `exists_ermSolutionSet_empty_Ioi`, `exists_ermSolutionSet_empty_euclidean`, `exists_ermSolutionSet_empty` |
| Section III-A & III-B: Expected Empirical Risk, $f$-Divergence, and ERM-$f$DR Problem (`\label{sec:ERMfDR}`, Definitions 1–2, Eqs. (6)–(9)) | `Papers.arxiv_2402_00501.EmpiricalRisk` | `expectedEmpiricalRisk`, `expectedEmpiricalRisk_rnDeriv`, `fDivergence`, `fDivergence_nonneg`, `ofReal_fDivergence_eq_fDiv`, `fDivergence_eq_toReal_fDiv`, `ofReal_fDivergence_eq_fDiv_of_tendsto_zero`, `integrable_comp_rnDeriv_of_fDiv_ne_top`, `ae_rnDeriv_pos_of_fDiv_ne_top`, `acProbSimplex`, `ermFDRObjective`, `ermFDRObjectiveFDiv` |
| Section III-C: Solution to the ERM-$f$DR Problem (Theorem 1 `\label{Theo_f_ERMRadNik}`, Eqs. (10a)–(11)) | `Papers.arxiv_2402_00501.OptimalMeasure` | `validBetaSet`, `validBetaSetUniv`, `ermFDROptimalDensity`, `ermFDROptimalMeasure`, `strictConvexOn_supporting_line_of_hasDerivAt`, `ermFDRObjective_le`, `ermFDROptimalMeasure_isUniqueMinimizer`, `ermFDROptimalMeasure_isUniqueMinimizer_Ioi`, `ermFDROptimalMeasure_fDiv_isUniqueMinimizer`, `ermFDROptimalMeasure_fDiv_isUniqueMinimizer_of_fDivAtZero_eq_top`, `unique_beta_of_integral_eq_one` |
| Section III-C: Theorem 1 Support/Lebesgue Formulations and Corollary 1 | `Papers.arxiv_2402_00501.Theorem1Corollaries` | `integrable_risk_and_gen_optimalMeasure_of_Ici`, `integrable_risk_and_gen_optimalMeasure_of_integrable_risk`, `theo_f_ERMRadNik_on_support`, `theo_f_ERMRadNik_fDiv_on_support`, `theo_f_ERMRadNik_fDiv_on_support_of_fDivAtZero_eq_top`, `ermFDROptimalMeasure_lintegral_isUniqueMinimizer`, `theo_f_ERMRadNik_lintegral_on_support`, `theo_f_ERMRadNik_Ioi_counterexample`, `coro_mutuallyAbsCont`, `coro_mutuallyAbsCont_on_support`, `support_ermFDROptimalMeasure_eq`, `ermFDROptimalMeasure_nonvacuity_continuous`, `theo_f_ERMRadNik_nonvacuity_continuous` |
| Section III-D1–III-D2: KL and Reverse KL Divergences (`\label{SubSubKL}`, Eqs. (12a)–(13b)) | `Papers.arxiv_2402_00501.EntropyDivergences` | `klGen`, `ermFDROptimalDensity_klGenDerivInv`, `ermFDROptimalDensity_klOptimalBeta`, `ofReal_fDivergence_klGen_eq_klDiv`, `ermFDROptimalMeasure_kl_fDiv_isUniqueMinimizer`, `revKlGen`, `fDivergence_revKlGen_eq_toReal_klDiv_symm`, `ermFDROptimalDensity_revKlGenDerivInv`, `ermFDROptimalMeasure_revKl_fDiv_isUniqueMinimizer` |
| Section III-D3: Jeffrey's Divergence (Eqs. (14a)–(14b)) | `Papers.arxiv_2402_00501.JeffreysDivergence` | `jeffreysGen`, `jeffreysGenDerivInv`, `fDivergence_jeffreysGen_eq_toReal_jeffreysDiv`, `ermFDROptimalDensity_jeffreysGenDerivInv`, `ermFDROptimalMeasure_jeffreys_fDiv_isUniqueMinimizer`, `jeffreysPrintedDensity_counterexample`, `ermFDROptimalMeasure_jeffreys_nonvacuity_continuous` |
| Section III-D4 & III-D6: Hellinger and $\chi^2$ Divergences (Eqs. (15a)–(15b), (17a)–(17b)) | `Papers.arxiv_2402_00501.HellingerChiSqDivergences` | `hellingerGen`, `fDivergence_hellingerGen_eq_hellingerSq`, `ermFDROptimalDensity_hellingerGenDerivInv`, `ermFDROptimalMeasure_hellinger_fDiv_isUniqueMinimizer`, `chiSqGen`, `fDivergence_chiSqGen_eq_toReal_chiSqDiv`, `ermFDROptimalDensity_chiSqGenDerivInv`, `ermFDROptimalMeasure_chiSq_fDiv_isUniqueMinimizer` |
| Section III-D5: Jensen–Shannon Divergence (Eqs. (16a)–(16b)) | `Papers.arxiv_2402_00501.DivergenceExamples` | `jensenShannonGen`, `strictConvexOn_jensenShannonGen_Ici`, `ofReal_fDivergence_jensenShannonGen_eq_two_mul_jensenShannonDiv`, `ermFDROptimalDensity_jensenShannonGenDerivInv`, `ermFDROptimalMeasure_jensenShannon_fDiv_isUniqueMinimizer_auto`, `ermFDROptimalMeasure_jensenShannon_lintegral_isUniqueMinimizer` |
| Section IV-A: Normalization Function and Permissible Regularization Sets (Eqs. (18a)–(21)) | `Papers.arxiv_2402_00501.NormalizationFunction` | `aeValidBetaSet`, `IsNormalizingBeta`, `IsNormalizingBetaAE`, `permissibleLambdaSet`, `aePermissibleLambdaSet`, `normalizationFun`, `aeNormalizationFun`, `tStar`, `aeTStar`, `lambdaStar`, `aeLambdaStar` |
| Section IV-B & IV-C: Monotonicity/Continuity of $N_{Q, \boldsymbol{z}}$, KL Closed Form, and Eq. (22) (Lemma 2 `\label{lemm_InfDevKfDR}`) | `Papers.arxiv_2402_00501.NormalizationProperties` | `strictMonoOn_normalizationFun_of_pos`, `strictMonoOn_aeNormalizationFun_of_pos_ae`, `continuousOn_normalizationFun_of_lowerBdd`, `continuousOn_aeNormalizationFun_of_lowerBdd_ae`, `continuousOn_normalizationFun_of_Iio_of_pos_ae`, `continuousOn_aeNormalizationFun_of_Iio_of_pos_ae`, `revKL_normalizationFun_strictMonoOn`, `revKL_normalizationFun_continuousOn`, `revKL_aeNormalizationFun_continuousOn`, `kl_normalizationFun_eq`, `kl_normalizationFun_strictAntiOn`, `lemm_InfDevKfDR_counterexample_kl`, `eq22_normalizationFun_tStar_counterexample`, `eq22_repaired_least_eq_inf` |
| Section IV-D & IV-E: Interval Structure of $\mathcal{B}$ and $\mathcal{A} = (0, \infty)$ (Lemmas 3–4 `\label{lemm_fDR_kset}`) | `Papers.arxiv_2402_00501.AdmissibleMultipliers` | `lemm_fDR_kset_repaired`, `lemm_fDR_kset_ae_repaired`, `integrableBetaSet`, `lemm_fDR_kset_integrableBetaSet`, `lemm_fDR_kset_counterexample_chiSq`, `lemm_fDR_kset_jensenShannon_omittedDiv_counterexample`, `lemm_fDR_No_minRegF_nneg_repaired`, `lemm_fDR_No_minRegF_nneg_counterexample` |
| Section IV-F: Worked Gamma Examples and Lemma 4 Remark Counterexample (Examples 1–2 `\label{Ex1_Type2}`) | `Papers.arxiv_2402_00501.GammaExamples` | `gammaPDFReal_three_two_eq`, `support_gammaMeasure_eq_Ici`, `example1_rnDeriv_volume_ae`, `example1_boundary_integral_eq_two`, `example1_permissibleLambdaSet_eq_Ioi`, `example1_optimalMeasure_eq_gammaMeasure_one_two`, `example1_optimalMeasure_isUniqueMinimizer`, `example2_boundary_lintegral_eq_top`, `example2_permissibleLambdaSet_eq_Ioi`, `hellinger_gamma5_2_integral_le`, `hellinger_gamma5_2_no_solution_counterexample` |
| Section V: Equivalence of $f$-Regularization via Transformation of the Empirical Risk (Theorem 2 `\label{Theo_ERMfDRType1To2}`, Example 3 `\label{Ex4_Type2}`) | `Papers.arxiv_2402_00501.RiskEquivalence` | `transformedRiskFun`, `isNormalizingBeta_transformedRiskFun`, `IsSimultaneousFDivMinimizer`, `theo_ERMfDRType1To2_optimalMeasure_eq`, `theo_ERMfDRType1To2_equivalence`, `theo_ERMfDRType1To2_fDiv_equivalence`, `theo_ERMfDRType1To2_fDiv_equivalence_of_fDivAtZero_eq_top`, `theo_ERMfDRType1To2_minValue_eq`, `theo_ERMfDRType1To2_minValue_shift_counterexample`, `theo_ERMfDRType1To2_printedSign_counterexample`, `example4TransformedRisk`, `example4_reverseKL_density_eq_kl_gibbs`, `example4_equivalence_fDiv_isUniqueMinimizer`, `theo_ERMfDRType1To2_nonvacuity_continuous` |
