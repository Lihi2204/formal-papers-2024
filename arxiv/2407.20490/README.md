# Adaptive Planning for Risk-Aware Predictive Digital Twins (`arXiv:2407.20490`)

Lean 4 formalization of the mathematical framework and results of Marco Tezzele, Steven Carr,
Ufuk Topcu, and Karen E. Willcox, *Adaptive planning for risk-aware predictive digital twins*.

## Formalization Notes

Source: Marco Tezzele, Steven Carr, Ufuk Topcu, and Karen E. Willcox, *Adaptive planning for
risk-aware predictive digital twins* (`arXiv:2407.20490v2`, dated 2024-08-24,
`main_with_bib.tex`).

### 1. Permutation-matrix characterization of deterministic actions (Section 3.1, lines 223–226 and 241–243)

- **Compiled source statement**: Section 3.1 defines the set of deterministic actions by
  $$\mathcal{A}^D := \{ u \in \mathcal{A} \mid \forall s \in \mathcal{S}, \; \exists s' \in \mathcal{S} \text{ s.t. } p(s' \mid s, u) = 1 \}$$
  (lines 223–226), and then states (lines 241–243): *"Let us consider an action $u^D \in \mathcal{A}^D$,
  then we have that $P(u^D)$ is a permutation of the identity matrix, which is known a priori."*
- **Note**: On any finite state space with $|\mathcal{S}| \ge 2$, membership
  $u^D \in \mathcal{A}^D$ ensures only that each row of the row-stochastic transition matrix
  $P(u^D)$ is a standard basis vector (equivalently, $P(u^D)_{s, s'} = \mathbf{1}_{f(s) = s'}$ for
  some deterministic transition map $f : \mathcal{S} \to \mathcal{S}$). If $f$ is not injective
  (for example, a deterministic reset/boundary action or the upper bidiagonal matrix $P(u^N; q)$ of
  Eq. (10) evaluated at $q = 1$), then two rows place their $1$ in the same column, another column
  vanishes identically, and $P(u^D)$ is not a permutation matrix.
- **Formalized counterexamples**:
  - `Papers.arxiv_2407_20490.not_exists_permMatrix_of_mem_detActionSet_fin2`
    (`Papers/arxiv_2407_20490/ParametricMDP.lean`): constructs a two-state finite MDP on `Fin 2`
    with deterministic action $u^D \in \mathcal{A}^D$ sending both states to `1`, whose transition
    matrix $\begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$ is row-stochastic and satisfies
    $u^D \in \mathcal{A}^D$ but equals $\sigma.\mathrm{permMatrix}\,\mathbb{R}$ for no
    $\sigma \in \mathrm{Equiv.Perm}\,(\mathrm{Fin}\,2)$.
  - `Papers.arxiv_2407_20490.upperBidiagonalTransition_one_not_permMatrix`
    (`Papers/arxiv_2407_20490/ParametricMDP.lean`): shows the same for $P(u^N; 1)$ on `Fin n` for
    every $n \ge 2$.
- **Amended characterization**:
  - `Papers.arxiv_2407_20490.mem_detActionSet_iff_exists_fun`
    (`Papers/arxiv_2407_20490/ParametricMDP.lean`): $u \in \mathcal{A}^D$ iff there exists
    $f : \mathcal{S} \to \mathcal{S}$ with $P(u)_{s, s'} = \mathbf{1}_{f(s) = s'}$.
  - `Papers.arxiv_2407_20490.exists_permMatrix_eq_mdpTransitionMatrix_iff` and
    `Papers.arxiv_2407_20490.exists_permMatrix_eq_mdpTransitionMatrix_iff_mem_colStochastic`
    (`Papers/arxiv_2407_20490/ParametricMDP.lean`): for $u \in \mathcal{A}^D$ with transition map
    $f : \mathcal{S} \to \mathcal{S}$, $P(u)$ is a permutation matrix if and only if $f$ is
    bijective (equivalently, $P(u)$ is also column-stochastic).

## Source & Attribution

- **Title**: Adaptive planning for risk-aware predictive digital twins
- **Authors**: Marco Tezzele, Steven Carr, Ufuk Topcu, Karen E. Willcox
- **Source**: <https://arxiv.org/abs/2407.20490> (`arXiv:2407.20490v2`, dated 2024-08-24;
  published version DOI `10.1007/978-981-96-9108-1_3`)
- **Copyright / Dedication**: Public domain dedication by the author(s) under CC0 1.0 Universal
- **Source Paper License**: CC0 1.0 Universal (Public Domain Dedication),
  <https://creativecommons.org/publicdomain/zero/1.0/>
  (legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: The source preprint is provided as-is without warranties of any
  kind, as set forth in Section 4(b) of the CC0 1.0 Universal legal code
  (<https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2407_20490/`,
  `Papers/arxiv_2407_20490.lean`, and this `README.md` constitute an AI-generated
  Lean 4 formalization adapted from the source preprint. No endorsement by or affiliation with the
  original authors is implied.

## Scope

- **Formalized mathematical content**: Covers all mathematical definitions, graphical-model
  factorizations, parametric MDP transition structures, Beta–Bernoulli conjugacy and sequential
  updating laws, VaR/CVaR definitions, coherence properties, conditional-expectation identities,
  Beta mode and CVaR closed forms, almost-sure reach-avoid safety characterizations, Bellman
  optimal policy existence and LP duality, stochastic monotonicity in risk-averse damage estimates,
  and regularized inverse-problem well-posedness and discretization bounds across Sections 2–4.
- **Out-of-scope empirical simulations**: Numerical experiments in Sections 4.2–4.5 (100 random
  sensor-noise realizations using Akselos Integra v4.5.9 SCRBE software yielding 75.4% confusion
  matrix accuracy, Storm probabilistic model-checker simulations on 40-step UAV missions yielding
  22% and 22.07% cost reductions, and pgmpy 70-step prediction plots) depend on external numerical
  software and are not formalized.
- **Statement discrepancies**: One statement discrepancy in Section 3.1 (lines 241–243) regarding
  permutation matrices for deterministic actions is documented with compiling counterexamples and
  a sharp repaired characterization in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 2 (Probabilistic graphical model formulation) | [`DigitalTwinPGM.lean`](Papers/arxiv_2407_20490/DigitalTwinPGM.lean) | Finite MDP transitions, argmax action selection, finite-horizon trajectory Markov property, dynamic Bayesian network DAG (`DTNode`, `dtPredictionDigraph`), acyclicity, CPT family, directed global/local Markov properties, exact assimilation and prediction factorizations, and forward belief propagation |
| Section 3.1 (Parametric MDPs, transition matrices) | [`ParametricMDP.lean`](Papers/arxiv_2407_20490/ParametricMDP.lean) | Row-stochastic transition matrices, action sets $\mathcal{A}^D$ and $\mathcal{A}^N$, permutation-matrix counterexample and bijectivity characterization, upper bidiagonal transition matrix $P(u^N; q)$, exact determinant and $t$-step binomial powers, time-varying products, stochastic monotonicity in state and $q$, and multi-step safety bounds |
| Section 3.1 (Parametric MDPs, Beta–Bernoulli process) & Section 4.1 (Beta mode formula) | [`BetaBernoulliConjugacy.lean`](Papers/arxiv_2407_20490/BetaBernoulliConjugacy.lean) | Conditionally i.i.d. Bernoulli sequence kernel, exact Beta–Bernoulli joint Bayes reversal and regular conditional posterior $\mathrm{Beta}(\alpha + k, \beta + n - k)$, sequential online updating, strict global unimodality at Beta mode $(\alpha - 1) / (\alpha + \beta - 2)$ for $\alpha, \beta > 1$, mode inversion for $\alpha = 2$, and UAV prior calibrations |
| Section 3.2 (Risk measures) | [`RiskMeasures.lean`](Papers/arxiv_2407_20490/RiskMeasures.lean) | $(1 - \alpha)$-level VaR and CVaR integral identities, continuous-distribution conditional expectation identity $\mathrm{CVaR}_{1-\alpha}(Q) = \mathbb{E}[Q \mid Q \ge \mathrm{VaR}_{1-\alpha}(Q)]$, $\alpha = 1$ boundary, coherence of CVaR vs. non-coherence of VaR, $\mathrm{VaR} \le \mathrm{CVaR}$, closed-form Beta CVaR via regularized incomplete beta functions, and strict ordering $\mathrm{mode} < \mathrm{mean} < \mathrm{CVaR}_{1-\alpha} < 1$ |
| Section 4 (Adaptive planning & digital state estimation) | [`AdaptivePlanning.lean`](Papers/arxiv_2407_20490/AdaptivePlanning.lean) | Parametric wing-damage product MDP, almost-sure reach-avoid safety dichotomy over randomized policies, CVaR/VaR/MAP risk estimation, Bellman optimal policy existence and strong LP duality, stochastic monotonicity of optimal values in damage probabilities, regularized Euclidean inverse problem on $[0, 0.8]^2 \to \mathbb{R}^{24}$ (existence, affine convexity/uniqueness, nearest-point discretization onto $\mathbb{D}$ within $\sqrt{2} / 20$), and concrete UAV delivery joint non-vacuity witness |
| Umbrella | [`../arxiv_2407_20490.lean`](Papers/arxiv_2407_20490/) | Re-exports all five modules |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2407_20490
```
