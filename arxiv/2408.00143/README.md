# Observability of Complex Systems via Conserved Quantities (`arXiv:2408.00143v2`)

Lean 4 formalization of **Bhargav Karamched, Jack Schmidt, and David Murrugarra**, *"Observability of complex systems via conserved quantities"* (`arXiv:2408.00143v2`, revised 29 April 2025, updated 1 May 2025; initial preprint posted August 2024).

## Formalization Notes

The following four items record minor mathematical discrepancies between the compiled preprint (`revision.tex`, `arXiv:2408.00143v2`, revised 29 April 2025) and the exact statements proved under standard Lean axioms in this formalization.

---

### 1. Level-Set Restriction, Dimension Condition, and Chain-Rule Product Order in Theorem 4

- **Source location**: `revision.tex`, Section 2, Theorem 4 and its proof (lines 207–274).
- **Note**:
  1. Theorem 4 states that if $G : \mathbb{R}^n \to \mathbb{R}^\ell$ is a collection of conserved quantities with $\frac{\partial G}{\partial \mathbf{s}}(\mathbf{r}, \mathbf{s})$ invertible and $\frac{\partial G}{\partial \mathbf{r}}(\mathbf{r}, \mathbf{s})$ full rank, then there exists $\hat{g} : \mathbb{R}^{n-m} \to \mathbb{R}^m$ rendering the system observable, without explicitly restricting initial states to a fixed level set $G(\mathbf{r}, \mathbf{s}) = c$ of the conserved quantity (or noting $\ell = m$ so that $\frac{\partial G}{\partial \mathbf{s}}$ is square). On an open neighborhood $\Omega_0 \subseteq \mathbb{R}^n$ with $m \ge 1$, any observation $\hat{g}(\mathbf{r})$ independent of $\mathbf{s}$ cannot distinguish initial states with identical $\mathbf{r}$ and distinct conserved-quantity values $c \neq c'$.
  2. In the proof (line 268), the matrix product in the chain rule $\frac{\partial(\Phi \circ \psi)}{\partial \mathbf{r}} = \frac{\partial \Phi}{\partial \mathbf{s}} \frac{\partial \psi}{\partial \mathbf{r}}$ is written in reversed order $-\left[\frac{\partial G}{\partial \mathbf{s}}\right]^{-1}\frac{\partial G}{\partial \mathbf{r}} \frac{\partial \Phi}{\partial \mathbf{s}}$, and injectivity of $\hat{\Phi} = \Phi \circ \psi : \mathbb{R}^{n-m} \to \mathbb{R}^{km}$ holds only when $n - m \le m$ (whereas in the SIR application of Section 3.1, $n = 3, m = 1, n - m = 2 > 1$, so $\psi : \mathbb{R}^2 \to \mathbb{R}$ is not injective on $\mathbb{R}^2$, even though the trajectory map on the conserved level set $S + I + R = N$ is injective).
- **Lean counterexample & amended statement**:
  - Counterexample: `erratum_main_thm_global_counterexample` in [`Examples.lean`](Papers/arxiv_2408_00143/Examples.lean) shows that for the paper's two-variable linear system $\dot{R} = R, \dot{S} = -R$ ($n = 2, m = 1, \ell = 1$) with conserved quantity $G(R, S) = R + S$ ($\partial G/\partial S = 1, \partial G/\partial R = 1$), no function $\hat{g} : \mathbb{R} \to Y$ makes $(R, S) \mapsto \hat{g}(R)$ observable on $\mathbb{R}^2$.
  - Amended statement: `main_thm_level_set` and `main_thm_euclidean` in [`MainTheorem.lean`](Papers/arxiv_2408_00143/MainTheorem.lean) prove observability of $\hat{g} = g \circ \psi$ on $\Omega_0 \cap G^{-1}(\{c\})$, together with `main_thm_embedding_chain_rule` and `main_thm_embedding_locally_injective` when $\frac{\partial \Phi}{\partial \mathbf{s}}$ and $\frac{\partial G}{\partial \mathbf{r}}$ are injective.

---

### 2. Scalar Factors in Eq. (9) and Preimage Formula for Surjectivity of $\Phi$

- **Source location**: `revision.tex`, Section 3.1, lines 294–312 (Eq. (9)) and line 330.
- **Note**:
  1. Line 294 and Eq. (9) write $\mathcal{L}^1(R) = 2\lambda I$ and $\mathcal{L}^2(R) = 4\lambda(\beta S - \lambda)I$ (with extra scalar factors $2$ and $4$), whereas line 315 gives the exact time derivatives $\Phi(S, I, R) = (R, \dot{R}, \ddot{R})^T = (R, \lambda I, \lambda(\beta S I - \lambda I))^T$. Because rows 2 and 3 are rescaled by $2$ and $4$, $\det \mathcal{J} = -8\lambda^2 \beta I$ and $\det J_{\Phi} = -\lambda^2 \beta I$ share the exact same nonvanishing locus ($\beta \neq 0, \lambda \neq 0, I \neq 0$).
  2. In line 330, the preimage formula solving $\Phi(S, I, R) = (R, \lambda I, \lambda(\beta S I - \lambda I)) = (a, b, c)$ ($b \neq 0$) is printed as $S = \frac{c}{\lambda \beta b} + \frac{\lambda}{\beta}$, whose third coordinate evaluates to $c / \lambda$ rather than $c$ when $\lambda \neq 1$; the exact inverse is $S = \frac{c}{\beta b} + \frac{\lambda}{\beta}$.
- **Lean counterexample & amended statement**:
  - Counterexample: `erratum_sir_surjectivity_formula_counterexample` in [`Examples.lean`](Papers/arxiv_2408_00143/Examples.lean) verifies that for $\beta = 1, \lambda = 2$, evaluating `sirPhi 1 2` at the candidate preimage `(4 / (2 * 1 * 2) + 2 / 1, 2 / 2, 0) = (3, 1, 0)` yields third coordinate $2 \neq 4$, whereas `sirPhiInv 1 2 ![0, 2, 4] = ![4, 1, 0]` maps to `![0, 2, 4]`.
  - Amended statement: `sirPhi_bijOn`, `det_sirPhiJacobian`, and `det_sirPaperJacobian` in [`SIRModel.lean`](Papers/arxiv_2408_00143/SIRModel.lean).

---

### 3. $(2, 1)$-Entry and Full-Rank Locus of the Reduced SIR Jacobian in Eq. (10)

- **Source location**: `revision.tex`, Section 3.1, Eq. (10) (lines 354–361).
- **Note**:
  1. Differentiating the second component $g_2(S, R) = (\beta S - \lambda)(N - S - R)$ of $\Psi$ in line 348 with respect to $S$ gives $\frac{\partial g_2}{\partial S} = \beta(N - 2S - R) + \lambda$, whereas Eq. (10) (line 356) omits $+\lambda$ and prints $\beta(N - 2S - R)$.
  2. With the exact Jacobian $J_{\Psi_{\mathrm{red}}}$, its determinant is $\det J_{\Psi_{\mathrm{red}}} = -\beta(N - S - R)\big[(\beta S - \lambda)^2 + \beta(N - S - R)(\beta S + \lambda)\big]$, which vanishes not only when $I = N - S - R = 0$, but also along the hypersurface $(\beta S - \lambda)^2 + \beta(N - S - R)(\beta S + \lambda) = 0$ even when $\beta \neq 0$ and $\lambda \neq 0$. Observability on the level set $\{S + I + R = N, I \neq 0\}$ holds unconditionally for all $\beta \neq 0, \lambda \neq 0$.
- **Lean counterexample & amended statement**:
  - Counterexample: `erratum_sir_reduced_jacobian_counterexample` in [`Examples.lean`](Papers/arxiv_2408_00143/Examples.lean) shows that for $\beta = 1, \lambda = 1, N = 0$ and $(S, I, R) = (0, -1, 1)$ (satisfying $S + I + R = N$ and $I \neq 0$), `(sirPsiReducedJacobian 1 1 0 ![0, -1, 1]).det = 0`.
  - Amended statement: `det_sirPsiReducedJacobian`, `isUnit_det_sirPsiReducedJacobian_pos`, and `isObservableOn_sirField_I_levelSet` in [`SIRModel.lean`](Papers/arxiv_2408_00143/SIRModel.lean).

---

### 4. Level-Set Inequality Direction for the Lotka–Volterra Conserved Quantity

- **Source location**: `revision.tex`, Appendix B, line 622 (also minor symbol typo $N$ for $B$ in the intermediate integral on line 620).
- **Note**:
  For $h(r, m) = R \ln(m) + M \ln(r) - Dm - Br$ with $R, D, B, M > 0$, the elementary bound $\ln u \le u - 1$ implies $h(r, m) \le h(M/B, R/D)$ for all $(r, m) \in (0, \infty)^2$, with strict inequality $h(r, m) < h(M/B, R/D)$ whenever $(r, m) \neq (M/B, R/D)$. Line 622 states the reversed strict inequality $C > h(M/B, R/D)$ for non-equilibrium trajectories $h(r, m) = C$.
- **Lean counterexample & amended statement**:
  - Counterexample: `erratum_lv_level_set_inequality_counterexample` in [`Examples.lean`](Papers/arxiv_2408_00143/Examples.lean) shows that for $R = D = B = M = 1$ and $(r, m) = (2, 1)$, `lvConserved 1 1 1 1 ![2, 1] < lvConserved 1 1 1 1 (lvEquilibrium 1 1 1 1)`.
  - Amended statement: `lvConserved_le_equilibrium` and `lvConserved_lt_equilibrium_of_ne` in [`Examples.lean`](Papers/arxiv_2408_00143/Examples.lean).

## Source & Attribution

- **Title**: *Observability of complex systems via conserved quantities*
- **Author(s)**: Bhargav Karamched, Jack Schmidt, David Murrugarra
- **Copyright**: Copyright © 2025 Bhargav Karamched, Jack Schmidt, David Murrugarra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.00143v2 (`arXiv:2408.00143v2`); arXiv math.DS (2025; initial preprint posted August 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, theorems, propositions, algebraic identities, Jacobian rank conditions, inference-digraph source-node analyses, and worked biological and dynamical case studies from the compiled source (`revision.tex`) are formalized and machine-checked in Lean 4 (`v4.36.0`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

Four minor formula, domain-restriction, and sign discrepancies identified during formalization are documented with concrete compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Overview

| Module | Source Section (`revision.tex`) | Formalized Content |
|:--- |:--- |:--- |
| [`Papers/arxiv-2408.00143.lean`](Papers/arxiv_2408_00143/) | Full paper | Top-level module re-exporting all formalization components. |
| [`Papers/arxiv-2408.00143/Basic.lean`](Papers/arxiv_2408_00143/Basic.lean) | Section 1 (Eq. (1), Definition 1, Eq. (2), Definition 2, Eq. (3)) | Forward-time and global ODE trajectories (`IsTrajectory`), non-negative-time output observability (`IsObservableOn`, `IsLocallyObservableAt`), conserved quantities (`IsConservedQuantity`, `IsConservedByFDeriv`), coordinate inference digraphs (`inferenceDigraph`, `isSourceNode`), and Lie-derivative differential embeddings (`lieDeriv`, `diffEmbedding`). |
| [`Papers/arxiv-2408.00143/MainTheorem.lean`](Papers/arxiv_2408_00143/MainTheorem.lean) | Section 2 (Eqs. (6)–(8), Theorem 4) | Implicit Function Theorem reduction of sufficient observables onto conserved level sets (`main_thm_level_set`, `main_thm_euclidean`), differential embedding chain rule and full-column-rank / local-injectivity theorem (`main_thm_embedding_chain_rule`, `main_thm_embedding_fderiv_injective`, `main_thm_embedding_finrank`, `main_thm_embedding_locally_injective`), and a non-degenerate nonlinear witness. |
| [`Papers/arxiv-2408.00143/SIRModel.lean`](Papers/arxiv_2408_00143/SIRModel.lean) | Section 1 (Example 3, Eqs. (4)–(5)) & Section 3.1 (Eqs. (9)–(10)) | Constant-population SIR dynamics, total-population conservation, algebraic recovery from $(I, \dot{I}, N)$, Lie derivatives of $R$, Jacobian determinants and bijectivity of $\Phi$, unobservability of $I$ without $N$ vs. observability of $I$ on $S + I + R = N$, embedding commutative triangle, and inference digraph source-node transformations. |
| [`Papers/arxiv-2408.00143/MichaelisMenten.lean`](Papers/arxiv_2408_00143/MichaelisMenten.lean) | Section 3.2 (Eqs. (12)–(19)) | 4D Michaelis–Menten mass-action system, enzyme and substrate conservation laws, planar reduction, nondimensionalization and quasi-steady-state rate law, and inference digraph source-node analysis across all four conservation regimes. |
| [`Papers/arxiv-2408.00143/Examples.lean`](Papers/arxiv_2408_00143/Examples.lean) | Appendix A (Eqs. (20)–(21)) & Appendix B (Eq. (22)) | Two-variable linear system (explicit trajectories, Kalman rank matrices, conserved-quantity observability, and classification of all continuous conserved quantities), Lotka–Volterra predator–prey system (axis degeneracy, interior recovery, equilibrium linearization, complete inference digraph, logarithmic conserved quantity, and global maximum at coexistence equilibrium), and counterexamples for `## Formalization Notes`. |
