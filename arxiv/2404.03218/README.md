# An adaptive heavy ball method for ill-posed inverse problems (`arXiv:2404.03218v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Qinian Jin and Qin Huang, *"An adaptive heavy ball method for ill-posed inverse problems"* (`arXiv:2404.03218v1`). All declarations reside in `namespace Papers.arxiv_2404_03218` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Module Overview

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2404_03218/Defs.lean) | Sections 1 & 2.1 (Assumptions 1–2, Eqs. (10)–(11)) | `IsRegPotential`, `subdiff`, `bregmanDist`, `bregmanDistReal`, `bregmanDistReal_ge_of_mem_subdiff`, `conjGrad`, `norm_conjGrad_sub_le`, `WeaklyClosedOn`, `TangentialConeOn`, `InverseProblemAssumptions` |
| [`Solution.lean`](Papers/arxiv_2404_03218/Solution.lean) | Section 2.1 (Eq. (12)) | `existsUnique_rMinimizer`, `rMinimizer`, `rMinimizer_mem_closedBall_rho`, `rMinimizer_mem_closedBall_two_rho`, `rMinimizer_sub_mem_orthogonal_ker_quadratic` |
| [`Algorithms.lean`](Papers/arxiv_2404_03218/Algorithms.lean) | Sections 2.2 & 3 (Algorithms 1–2) | `StepSizeRule`, `AHBParams`, `AHBState`, `ahbAlpha`, `ahbBeta`, `ahbStep`, `ahbSeq`, `ahb0Alpha`, `ahb0Step`, `ahb0Seq`, `ahbAlpha_bounds`, `ahb0Alpha_bounds` |
| [`DiscrepancyTermination.lean`](Papers/arxiv_2404_03218/DiscrepancyTermination.lean) | Section 2.2 (Lemmas 2.1–2.2, Theorem 2.3) | `dualObjective`, `hasGradientAt_dualObjective`, `ahbSeq_of_dual_heavyBall`, `ahbSeq_gamma_le_gammaTilde`, `ahbSeq_mem_closedBall_two_rho`, `ahbSeq_bregmanDistReal_succ_le`, `exists_discrepancy_termination`, `discrepancyStop`, `discrepancyStop_spec` |
| [`ExactConvergence.lean`](Papers/arxiv_2404_03218/ExactConvergence.lean) | Section 3 (Lemmas 3.2–3.3, Proposition 3.4, Theorem 3.5) | `ahb0Seq_descent`, `ahb0Seq_mem_closedBall_two_rho`, `ahb0Seq_eq_of_apply_eq`, `ahb0Seq_eq_of_xi_succ_eq`, `exists_tendsto_bregmanDistReal_zero`, `prop34_erratum_counterexample`, `prop34_eq_rMinimizer_of_sub_mem_orthogonal_ker`, `ahb0Seq_strong_convergence`, `ahb0Seq_limit_eq_rMinimizer` |
| [`InverseModels.lean`](Papers/arxiv_2404_03218/InverseModels.lean) | Sections 2.2 & 4 (Examples 4.1–4.3, Eq. (22)) | `example1Kernel`, `example1Op`, `example1xDag`, `example1_inverseProblemAssumptions`, `example1_joint_feasible`, `nonlinOp`, `nonlin_inverseProblemAssumptions`, `nonlin_joint_feasible`, `discreteTV`, `example2Reg`, `isRegPotential_example2Reg`, `example3Reg`, `isRegPotential_example3Reg` |
| [`NoisyConvergence.lean`](Papers/arxiv_2404_03218/NoisyConvergence.lean) | Sections 3 & 4 (Theorem 3.1, Lemma 3.6, Theorem 3.7) | `ahbSeq_weak_subseq_convergence`, `ahbSeq_weak_convergence_quadratic`, `ahbSeq_tendsto_ahb0Seq`, `ahbSeq_tendsto_ahb0Seq_of_le_liminf`, `ahbSeq_strong_convergence`, `ahbSeq_strong_convergence_rMinimizer`, `example1_weak_convergence_rMinimizer`, `nonlin_strong_convergence_rMinimizer` |

## Scope and Verification

- **Analytical theorems (Sections 1–3)**: Every standing assumption, algorithm definition, intermediate lemma, and convergence theorem (`Lemmas 2.1, 2.2, 3.2, 3.3, 3.6`, `Proposition 3.4`, and `Theorems 2.3, 3.1, 3.5, 3.7`) is formalized in full generality for nonlinear operators $F : D \subseteq X \to Y$ between real Hilbert spaces with proper, lower semicontinuous, $\sigma$-strongly convex regularization functionals $\mathcal{R} : X \to (-\infty, \infty]$.
- **Section 4 models and numerical experiments**: The operator and regularization models of Examples 4.1–4.3, a strictly nonlinear $\ell^2(\mathbb{N})$ model, joint parameter feasibility (Eq. (22)), and end-to-end weak and strong convergence instantiations are formally proved; numerical simulation plots and CPU timing tables in Section 4 are empirical benchmarks outside the formal scope.
- **Note**: Proposition 3.4 requires an additional orthogonal-complement invariance assumption $\xi_0^{\mathrm{seq}} - \xi_0 \in \mathrm{Ker}(L(x^\dagger))^\perp$ to identify $x^* = x^\dagger$; see `## Formalization Notes` for the counterexample and adjusted formulation.
- **Axioms**: Every declaration depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### Proposition 3.4 (Eq. (26), `main_2024.tex`)

- **Compiled location**: Section 3, Proposition 3.4 (Eq. (26)), `main_2024.tex` (`arXiv:2404.03218v1`).
- **Original statement**: Proposition 3.4 considers a sequence $\{(x_n, \xi_n)\} \subset B_{2\rho}(x_0) \times X$ with $\xi_n \in \partial \mathcal{R}(x_n)$ satisfying: (i) $\{x_n\} \subset B_{2\rho}(x_0)$, (ii) $\lim_{n \to \infty} D_{\mathcal{R}}^{\xi_n}(\hat{x}, x_n)$ exists for every solution $\hat{x} \in B_{2\rho}(x_0) \cap \mathrm{dom}(\mathcal{R})$ of $F(x) = y$, (iii) $\lim_{n \to \infty} \|F(x_n) - y\| = 0$, and (iv) there exists a subsequence $\{n_k\}$ such that $\lim_{l \to \infty} \sup_{k \ge l} |\langle \xi_{n_k} - \xi_{n_l}, x_{n_k} - \hat{x} \rangle| = 0$ for every such $\hat{x}$. Its first conclusion constructs $x^* \in B_{2\rho}(x_0) \cap \mathrm{dom}(\mathcal{R})$ with $F(x^*) = y$ and $\lim_{n \to \infty} D_{\mathcal{R}}^{\xi_n}(x^*, x_n) = 0$. Its second claim asserts that if $\xi_{n+1} - \xi_n \in \mathrm{Ker}(L(x^\dagger))^\perp$ for all $n$, then $x^* = x^\dagger$.
- **Mathematical issue**: Requiring only the step differences $\xi_{n+1} - \xi_n \in \mathrm{Ker}(L(x^\dagger))^\perp$ constrains $\xi_n - \xi_0^{\mathrm{seq}}$, but imposes no relation between the sequence's initial dual element $\xi_0^{\mathrm{seq}}$ and the reference dual element $\xi_0 \in \partial \mathcal{R}(x_0)$ that defines $x^\dagger$. Consequently, $\xi_n - \xi_0$ need not lie in $\mathrm{Ker}(L(x^\dagger))^\perp$, and $x^*$ can be a solution in $B_{2\rho}(x_0)$ distinct from $x^\dagger$.
- **Counterexample (`prop34_erratum_counterexample` in [`ExactConvergence.lean`](Papers/arxiv_2404_03218/ExactConvergence.lean))**: Take $X = \mathbb{R}^2$, $Y = \mathbb{R}$, $D = \mathbb{R}^2$, $F(u_0, u_1) = u_0$, $L(x) = F$, $y = 0$, $\mathcal{R}(x) = \frac{1}{2}\|x\|^2$ ($\sigma = 1/2$), $x_0 = \xi_0 = (0, 0)$, $\rho = 2$, $\eta = 0$, and $L_{\max} = 1$. All standing assumptions hold, $\mathrm{Ker}(L(x^\dagger)) = \mathrm{span}\{(0, 1)\}$, and the unique $\mathcal{R}$-minimizing solution is $x^\dagger = (0, 0)$. The constant sequence $x_n = \xi_n = (0, 1) \in B_{2\rho}(x_0)$ satisfies $\xi_n \in \partial \mathcal{R}(x_n)$, all hypotheses (i)–(iv) of Proposition 3.4, and $\xi_{n+1} - \xi_n = 0 \in \mathrm{Ker}(L(x^\dagger))^\perp$, yet $x^* = (0, 1) \ne (0, 0) = x^\dagger$.
- **Adjusted formulation (`prop34_eq_rMinimizer_of_sub_mem_orthogonal_ker` in [`ExactConvergence.lean`](Papers/arxiv_2404_03218/ExactConvergence.lean))**: Adding the initialization condition $\xi_0^{\mathrm{seq}} - \xi_0 \in \mathrm{Ker}(L(x^\dagger))^\perp$ alongside $\xi_{n+1}^{\mathrm{seq}} - \xi_n^{\mathrm{seq}} \in \mathrm{Ker}(L(x^\dagger))^\perp$ for all $n \in \mathbb{N}$ implies $\xi_n^{\mathrm{seq}} - \xi_0 \in \mathrm{Ker}(L(x^\dagger))^\perp$ for all $n$. Since $x^\dagger - x^* \in \mathrm{Ker}(L(x^\dagger))$, this gives $\langle \xi_n^{\mathrm{seq}} - \xi_0, x^\dagger - x^* \rangle = 0$, which combines with the Bregman-distance minimization property of $x^\dagger$ to yield $x^* = x^\dagger$ for general strongly convex $\mathcal{R}$. In particular, because Algorithm 1 (`ahbSeq`) and Algorithm 2 (`ahb0Seq`) both initialize at $\xi_0^{\mathrm{seq}} = \xi_0$ (so $\xi_0^{\mathrm{seq}} - \xi_0 = 0 \in \mathrm{Ker}(L(x^\dagger))^\perp$), Theorem 3.5 (`ahb0Seq_limit_eq_rMinimizer`) and Theorem 3.7 (`ahbSeq_strong_convergence_rMinimizer`) hold unconditionally as stated for general strongly convex $\mathcal{R}$.

## Source & Attribution

- **Title**: An adaptive heavy ball method for ill-posed inverse problems
- **Authors**: Qinian Jin, Qin Huang
- **Copyright**: Copyright © 2024 Qinian Jin and Qin Huang
- **Source e-print**: `arXiv:2404.03218v1` (<https://arxiv.org/abs/2404.03218>)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty disclaimer**: As set forth in Section 5 of CC BY 4.0, the original material is provided as-is without warranties of any kind.
- **Modifications**: AI-generated Lean 4 formalization and accompanying documentation adapted from the LaTeX source in the source archive.
- **Non-endorsement**: No endorsement by the original authors or arXiv is implied.
