# An information-geometric approach for network decomposition using the q-state Potts model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexandre L. M. Levada, *An information-geometric approach for network decomposition using the q-state Potts model* (`arXiv:2406.17144v1`).

## Formalization Notes

During formalization of Alexandre L. M. Levada, *An information-geometric approach for network decomposition using the q-state Potts model* (`arXiv:2406.17144v1`, `paper.tex`), the following mathematical discrepancies were identified in the compiled source text. Each discrepancy is formalized with a compiling counterexample on a concrete `SimpleGraph` carrier in [`Errata.lean`](Papers/arxiv_2406_17144/Errata.lean).

### 1. Missing Logarithm in the Log-Pseudo-Likelihood Formula (Eq. 3)

- **Source location**: `paper.tex:101` (Equation 3).
- **Note**: Taking the logarithm of $PL(\beta) = \prod_{i=1}^n \exp(\beta U_i(x_i)) / \sum_{\ell=1}^q \exp(\beta U_i(\ell))$ (Equation 2, `paper.tex:97`) yields
  $$\log PL(\beta) = \sum_{i=1}^n \left[ \beta U_i(x_i) - \log \sum_{\ell=1}^q \exp\{\beta U_i(\ell)\} \right],$$
  whereas Equation (3) omits $\log$ before $\sum_{\ell=1}^q \exp\{\beta U_i(\ell)\}$. Equation (4) (`paper.tex:107`) subsequently differentiates the correct expression containing the logarithm.
- **Formalization & Counterexample**: [`logPseudoLikelihood_eq_sum`](Papers/arxiv_2406_17144/PottsModel.lean) proves the exact logarithmic identity, and [`erratum_eq3_missing_log`](Papers/arxiv_2406_17144/Errata.lean) verifies on the $1$-vertex graph `⊥ : SimpleGraph (Fin 1)` with $q = 2$ and $\beta = 0$ that $\log PL(0) = -\ln 2 \ne -2$.

### 2. Missing Square in the Intermediate Second-Order Fisher Expression (Eq. 14)

- **Source location**: `paper.tex:176` (Equation 14).
- **Note**: In the numerator of Equation (14) for $\Psi_i(\beta)$, the second subtracted bracket $\left[\sum_{\ell=1}^q U_i(\ell) \exp\{\beta U_i(\ell)\}\right]$ omits the exponent $2$; the square is restored in Equations (15) and (16) (`paper.tex:180, 184`).
- **Formalization & Counterexample**: [`localSecondFisher_eq_double_sum`](Papers/arxiv_2406_17144/FisherInfo.lean) proves Equation (16), and [`erratum_eq14_missing_square`](Papers/arxiv_2406_17144/Errata.lean) verifies on $K_3$ (`⊤ : SimpleGraph (Fin 3)`) with $q = 2$, constant labeling $x \equiv 0$, and $\beta = 0$ that $\Psi_0(0) = 1 \ne 3/2$.

### 3. Algebraic Step and Necessity Claims for Local Information Equality (Eqs. 17–21)

- **Source location**: `paper.tex:187-222` (Equations 17, 20, and 21).
- **Note**:
  1. Expanding $(U_i(x_i) - U_i(\ell))(U_i(x_i) - U_i(k)) = U_i(\ell)^2 - U_i(\ell) U_i(k)$ (Equation 17) leads to
     $$(U_i(x_i) - U_i(k))^2 + U_i(x_i) U_i(k) - U_i(x_i) U_i(\ell) = (U_i(\ell) - U_i(k))^2,$$
     whereas Equation (20) (`paper.tex:208`) places an extra $+ U_i(x_i) U_i(\ell)$ on the right-hand side without cancelling $- U_i(x_i) U_i(\ell)$ on the left-hand side.
  2. Uniform local neighbor counts $U_i(\ell) = U_i(x_i)$ for all $\ell$ are *sufficient* for $\Phi_i(\beta) = \Psi_i(\beta) = 0$, but neither uniform neighbor counts (`paper.tex:221`) nor $\beta = 0$ (`paper.tex:222`) is *necessary* for $\Phi_i(\beta) = \Psi_i(\beta)$.
- **Formalization & Counterexamples**: [`localFirstFisher_eq_localSecondFisher_of_uniform`](Papers/arxiv_2406_17144/FisherInfo.lean) proves the valid sufficiency direction; [`erratum_eq20_algebra_step`](Papers/arxiv_2406_17144/Errata.lean) verifies on $K_7$ with $q = 3$ and $x = (0, 0, 0, 0, 1, 1, 2)$ that $(U_0(x_0), U_0(1), U_0(2)) = (3, 2, 1)$ satisfies Equations (17)–(19) ($2 = 2$, $0 = 0$, $1 = 1$) while refuting Equation (20) ($1 \ne 7$); [`erratum_infoEquality_not_necessary_uniform`](Papers/arxiv_2406_17144/Errata.lean) shows $\Phi_i(0) = \Psi_i(0) = 1/4$ on $K_2$ with $x = (0, 1)$ despite $U_0(0) = 0 \ne 1 = U_0(1)$; and [`erratum_infoEquality_not_implies_beta_zero`](Papers/arxiv_2406_17144/Errata.lean) shows $\Phi_i(\ln 2) = \Psi_i(\ln 2) = 1/4$ (and $\Phi(\ln 2) = \Psi(\ln 2) = 1/4$) on $K_2$ with $q = 3$ and $x = (0, 1)$ at $\beta = \ln 2 \ne 0$.

### 4. Notation and Formalization Conventions (Def. 1, Eqs. 25–26, Quartiles)

- **Source location**: `paper.tex:114-129` (Definition 1), `paper.tex:265, 267`, and `paper.tex:291, 348`.
- **Note**:
  1. In Definition 1 (`paper.tex:117`), the exponent $2$ is typeset outside $\mathbb{E}[\cdots]$; [`discreteFirstFisherInfo`](Papers/arxiv_2406_17144/FisherInfo.lean) formalizes the standard expectation $\mathbb{E}[(\partial_\theta \log p(X; \theta))^2]$ for finite discrete parameterized families with smooth strictly positive probabilities $p(m; t) > 0$.
  2. In `paper.tex:265, 267`, the outer product $\vec{w}_i \otimes \vec{w}_i$ omits the transpose on the second factor; [`pottsWeightOuter`](Papers/arxiv_2406_17144/TensorShape.lean) uses $\vec{w}_i \otimes \vec{w}_i^T$ so the matrix dimensions match $\Lambda_i \in \mathbb{R}^{q \times q}$ in the Hadamard product.
  3. The source defines the threshold $T$ as the third quartile $Q_3$ ($75\%$ percentile) without specifying a finite-sample quantile interpolation rule; [`empiricalQuantile`](Papers/arxiv_2406_17144/Decomposition.lean) fixes the lower order-statistic convention $L[\lfloor p(|V| - 1) \rfloor]$ on the sorted node scores.

## Source & Attribution

- **Title**: *An information-geometric approach for network decomposition using the q-state Potts model*
- **Author(s)**: Alexandre L. M. Levada
- **Copyright**: Copyright © 2024 Alexandre L. M. Levada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17144 (`arXiv:2406.17144v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all definitions, algebraic and differential derivations, tensorial identities, and structural network-partition properties in Sections 2–6 of `arXiv:2406.17144v1` (`paper.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Isotropic $q$-state Potts MRF & pseudo-likelihood (Sections 2–3, 6)**: neighborhood label counts $U_i(m)$, local conditional probabilities $p(x_i = m \mid \eta_i, \beta)$, degeneration to the uniform distribution $1/q$ at $\beta = 0$, $2$-state Ising specialization, pseudo-likelihood $PL(\beta)$, exact log-pseudo-likelihood $\log PL(\beta)$, score derivative $\partial_\beta \log PL(\beta) = \sum_i U_i(x_i) - \sum_i \mathbb{E}[U_i]$, critical inverse temperature $\beta_c = \ln(1 + \sqrt{q})$, and capped estimator $\hat{\beta} = \min\{\beta_c, \beta_{\mathrm{MPL}}\}$.
- **First- and second-order Fisher information (Sections 4–5.1)**: general discrete parametric Fisher information $\mathbb{I}(\theta)$ and $\mathbb{II}(\theta)$ together with the classical information equality $\mathbb{I}(\theta) = \mathbb{II}(\theta)$; local and sample-averaged observed Fisher information $\Phi_i(\beta)$, $\Psi_i(\beta)$, $\Phi(\beta)$, and $\Psi(\beta)$; single-sum and double-sum expansions; symmetrized variance form $\Psi_i(\beta) \ge 0$; vanishing characterization $\Psi_i(\beta) = 0 \iff \forall \ell, k,\, U_i(\ell) = U_i(k)$; and sufficiency of uniform local neighbor label counts for $\Phi_i(\beta) = \Psi_i(\beta)$.
- **Tensorial notation & local shape operator (Section 5.2)**: elementwise matrix sum $\lVert M \rVert_+$ and its Kronecker multiplicativity, vectors $\vec{v}_i, \vec{w}_i$, matrices $A_i, B_i, \Lambda_i = A_i \odot B_i$, Hadamard–Kronecker expressions for $\Phi_i(\beta)$ and $\Psi_i(\beta)$, matrix and scalar shape operators $P = -\mathbb{II}\mathbb{I}^{-1}$, and the regularized local shape-operator curvature score $S_i(\beta) \le 0$ ($\lambda > 0$).
- **LO-HI decomposition & community metrics (Sections 5.3, 6, Figure 1)**: min-max normalization $\tilde{S}_i(\beta) \in [0, 1]$, empirical order-statistic quartiles $Q_1 \le Q_2 \le Q_3$, complementary bipartition $(V_L, V_H)$ and induced subgraphs $G_L = G[V_L]$ and $G_H = G[V_H]$, and the four community partition evaluation metrics (conductance, coverage, performance, and Newman modularity).

Computational benchmarks on empirical datasets (Tables 1–3 and Figures 2–6 of Section 6) are empirical simulations rather than mathematical theorems and are outside the scope of formal proof. Several minor algebraic and formula discrepancies in `arXiv:2406.17144v1` were identified and repaired during formalization; see `## Formalization Notes` for details and compiling counterexamples.

## Module Map

| Module | Source Coverage (`paper.tex`) | Contents |
|:--- |:--- |:--- |
| [`PottsModel.lean`](Papers/arxiv_2406_17144/PottsModel.lean) | Sections 2, 3, 6 (Eqs. 1–4, $\beta_c$) | Local conditional PMF, pseudo-likelihood, log-pseudo-likelihood derivative, critical inverse temperature |
| [`FisherInfo.lean`](Papers/arxiv_2406_17144/FisherInfo.lean) | Sections 4, 5.1 (Defs. 1–2, Eqs. 7–21) | Discrete Fisher information equality, observed $\Phi_i(\beta), \Psi_i(\beta)$, double-sum and variance identities |
| [`TensorShape.lean`](Papers/arxiv_2406_17144/TensorShape.lean) | Section 5.2 (Def. 3, Eqs. 22–28) | Hadamard/Kronecker reformulations, shape operator, regularized local curvature score $S_i(\beta)$ |
| [`Decomposition.lean`](Papers/arxiv_2406_17144/Decomposition.lean) | Sections 5.3, 6, Fig. 1 | Min-max normalization, quartiles $Q_1, Q_2, Q_3$, LO-HI induced subgraphs $(G_L, G_H)$, community metrics |
| [`Errata.lean`](Papers/arxiv_2406_17144/Errata.lean) | Eqs. 3, 14, 17, 20, 21; Section 5.3 | Compiling counterexamples for source discrepancies and a 4-vertex two-community bridge witness |
