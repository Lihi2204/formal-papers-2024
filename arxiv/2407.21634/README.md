# Nonlinear Derivative-free Constrained Optimization with a Penalty-Interior Point Method and Direct Search (`arXiv:2407.21634`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancy was identified in the compiled LaTeX source (`Brilli_Custodio_Liuzzi_Silva_2025.tex`, `arXiv:2407.21634v3`):

### 1. Missing sign factor in the gradient of the equality penalty term and approximate equality multipliers

- **Source location**: Section 3, displayed equation (13) (merit gradient expansion in the proof of Theorem 3.5), the definition of $\mu_j(\mathbf{x}; \rho)$ immediately following it, and Appendix B, Theorem B.2 together with the corresponding merit-gradient and extended directional-derivative equations in `Brilli_Custodio_Liuzzi_Silva_2025.tex`.
- **Note**: For smoothing exponent $\nu \in (1, 2]$, the equality penalty term in the merit function $Z(\mathbf{x}; \rho)$ is $\rho^{1 - \nu} \sum_{j=1}^p |h_j(\mathbf{x})|^\nu$. The derivative of $t \mapsto |t|^\nu$ is $\nu \operatorname{sign}(t) |t|^{\nu - 1}$, so the exact equality contribution to $\nabla Z(\mathbf{y}_k^i; \rho_k)$ is
  $$\nu \sum_{j=1}^p \operatorname{sign}(h_j(\mathbf{y}_k^i)) \left(\frac{|h_j(\mathbf{y}_k^i)|}{\rho_k}\right)^{\nu-1} \nabla h_j(\mathbf{y}_k^i).$$
  In the compiled source, the factor $\operatorname{sign}(h_j(\cdot))$ is omitted in displayed equation (13), in the definition $\mu_j(\mathbf{x}; \rho) = \nu(|h_j(\mathbf{x})|/\rho)^{\nu-1}$, and in the corresponding expressions in Appendix B. Whenever $h_j(\mathbf{y}) < 0$ and $\nabla h_j(\mathbf{y})^\top \mathbf{d} \neq 0$, the unsigned formula differs in sign from the actual directional derivative of $Z(\cdot; \rho)$.
- **Impact on theorem statements**: The final statements of the bounded-multipliers theorem (Theorem B.2) and the main KKT convergence theorem (Theorem 3.5) remain true as stated:
  - Theorem 3.5 (`main_theorem`) asserts KKT stationarity with unrestricted-sign equality multipliers $\mu^* \in \mathbb{R}^p$, which holds using the exact signed multiplier $\tilde\mu_j(\mathbf{x}; \rho) = \nu \operatorname{sign}(h_j(\mathbf{x})) (|h_j(\mathbf{x})|/\rho)^{\nu-1}$.
  - Theorem B.2 (`theo_bounded_multipliers`) only asserts boundedness of the sequence $\mu_j(\mathbf{x}_k; \rho_k) = \nu(|h_j(\mathbf{x}_k)|/\rho_k)^{\nu-1}$, and $|\mu_j(\mathbf{x}_k; \rho_k)| = |\tilde\mu_j(\mathbf{x}_k; \rho_k)|$ for all $\nu > 1$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2407_21634.errata_eq_grad_Z_unsigned_false` in [`Implementation.lean`](Papers/arxiv_2407_21634/Implementation.lean) constructs a regular, compact-domain 2D problem `errataProblem` satisfying all standing assumptions where at $\mathbf{y} = (-1, 0)$ along $\mathbf{d} = (1, 0)$ (with $h_0(\mathbf{y}) = -1 < 0$, $\rho = 1$, $\nu = 2$), the true directional derivative is $\langle \nabla Z(\mathbf{y}; 1), \mathbf{d} \rangle = -2$, whereas the unsigned formula gives $+2 \neq -2$.
  - Amended statement: `ProblemP.hasGradientAt_meritReal` and `ProblemP.gradient_meritReal` in [`Optimality.lean`](Papers/arxiv_2407_21634/Optimality.lean), together with `ProblemP.muApprox` in [`Convergence.lean`](Papers/arxiv_2407_21634/Convergence.lean), include the exact `Real.sign (P.eqCon j x)` factor and prove both `theo_bounded_multipliers` (including the unsigned `ProblemP.muApproxPaper`) and `main_theorem`.

## Source & Attribution

- **Title**: *Nonlinear Derivative-free Constrained Optimization with a Penalty-Interior Point Method and Direct Search*
- **Author(s)**: Andrea Brilli, Ana L. Custódio, Giampaolo Liuzzi, Everton J. Silva
- **Copyright**: Copyright © 2024–2026 Andrea Brilli, Ana L. Custódio, Giampaolo Liuzzi, Everton J. Silva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.21634 (`arXiv:2407.21634v3`); arXiv math.OC (2024; revised 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory formalizes the mathematical theory of the LOG-DS mixed penalty-interior point direct search algorithm from `arXiv:2407.21634` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All analytical results from Sections 1–3, Appendices A–B, and the core scaling/metrics infrastructure of Sections 4.2 and 5 are formalized and proved with zero `sorry`s, including:
- Problem `(P)` over $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), the initial-point partition $(\mathcal{G}^{\mathrm{int}}, \mathcal{G}^{\mathrm{ext}})$, the extended-real merit function $Z(x; \rho)$, forcing functions $\xi$, polyhedral $\varepsilon$-tangent cones, and compactness of merit sublevel sets;
- Algorithm LOG-DS (search, poll, and penalty-barrier update steps) and the convergence theorem showing that $\mathcal{K}_\rho$ is infinite, $\rho_k \to 0$, and $\alpha_k \to 0$ along $\mathcal{K}_\rho$;
- Extended Mangasarian–Fromovitz constraint qualification (MFCQ), first-order KKT necessity at MFCQ local minima, feasible interior rejection steps, and exact directional mean value calculus for the merit function;
- Boundedness of approximate Lagrange multiplier subsequences under MFCQ and the main subsequential convergence theorem showing every limit point of $\{x_k\}_{k \in \mathcal{K}_\rho}$ satisfying MFCQ is a KKT stationary point;
- Section 4.2 default implementation constants, `scaled_convergence_eps` establishing penalty-barrier convergence ($\mathcal{K}_\rho$ infinite, $\rho_k \to 0$, and $\alpha_k \to 0$ along $\mathcal{K}_\rho$) for the scaled Section 4.2 variant with positive $(c_\rho, c_g, c_{\mathrm{ext}})$ and bounded expansion $\varphi_k \in [1, \varphi_{\max}]$ (whereas `theo_bounded_multipliers` and `main_theorem` are formalized for the canonical Sections 2–3 algorithm with $c_\rho = c_g = c_{\mathrm{ext}} = 1$ and constant $\varphi$), and Section 5 mathematical definitions (constraint violation, convergence test, performance and data profiles, linear constraint normalization, and Householder orthogonal direction matrices), alongside a joint non-vacuity witness on $\mathbb{R}^2$.

The Section 4.2 polynomial surrogate trust-region Search Step heuristic and the empirical CUTEst and SOLAR benchmark experiments reported in Section 5 lie outside the formal theorem-proving scope.

One mathematical discrepancy in intermediate gradient formulas in the compiled source (omission of the sign factor $\operatorname{sign}(h_j(x))$ when differentiating $|h_j(x)|^\nu$) is documented with a compiling counterexample and amended formulation in `## Formalization Notes`.

## Module Structure

| Module | Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| [`Problem.lean`](Papers/arxiv_2407_21634/Problem.lean) | Sections 1, 2.1–2.3, 4.2 | `ProblemP`, `meritFunction`, `IsForcingFunction`, `activeSet`, `epsActiveSet`, `tangentCone`, `epsTangentCone`, `prop_epsaccurate_estimate`, `IsGeometryAssumption`, `IsCompactAssumption`, `lemma_compactness` |
| [`Appendix.lean`](Papers/arxiv_2407_21634/Appendix.lean) | Appendices A and B | `lemma2_appendix`, `lemma3_appendix_abs`, `lemma3_appendix_max`, `hasDerivAt_abs_rpow`, `hasDerivAt_max_zero_rpow`, `lemma1_appendix` |
| [`Algorithm.lean`](Papers/arxiv_2407_21634/Algorithm.lean) | Sections 2.1, 2.3 | `ProblemP.gMin`, `LOGDSConfig`, `IsSuccessfulStep`, `IsUnsuccessfulStep`, `IsLOGDSSeq`, `Ks`, `Ku`, `Krho`, `theorem_convergence_eps` |
| [`Optimality.lean`](Papers/arxiv_2407_21634/Optimality.lean) | Section 3 | `ProblemP.IPlus`, `ProblemP.HasMFCQ`, `ProblemP.lagrangian`, `ProblemP.IsStationaryPoint`, `ProblemP.prop_bert`, `ProblemP.prop_feasibility`, `ProblemP.gradient_meritReal` |
| [`Convergence.lean`](Papers/arxiv_2407_21634/Convergence.lean) | Section 3, Appendix B | `ProblemP.lambdaApprox`, `ProblemP.muApprox`, `ProblemP.muApproxPaper`, `theo_bounded_multipliers`, `main_theorem_subseq`, `main_theorem`, `exists_clusterPt_Krho` |
| [`Implementation.lean`](Papers/arxiv_2407_21634/Implementation.lean) | Sections 4.2, 5.2–5.3 | `ScaledLOGDSConfig`, `scaled_convergence_eps`, `constraintViolation`, `performanceProfile`, `dataProfile`, `normalizeLinearConstraints`, `householderMatrixNormalized`, `errata_eq_grad_Z_unsigned_false`, `intended_domain_witness` |
| [`../arxiv_2407_21634.lean`](Papers/arxiv_2407_21634/) | Umbrella export | Re-exports all six submodules |
