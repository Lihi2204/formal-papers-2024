# Tight Bounds on Polynomials and Its Application to Dynamic Optimization Problems

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Eduardo M. G. Vila, Eric C. Kerrigan, Paul Bruce
- **Source**: `arXiv:2403.07707v4` (<https://arxiv.org/abs/2403.07707>)
- **Journal / DOI**: IEEE Transactions on Automatic Control, DOI [`10.1109/TAC.2026.3678437`](https://doi.org/10.1109/TAC.2026.3678437)
- **Source License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
- **Lean Namespace**: `Papers.arxiv_2403_07707`
- **Axioms**: Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `brief.tex` (`arXiv:2403.07707v4`).

### 1. Converse Implications in Lemma 1 (Eqs. (10)–(13))

- **Location**: `brief.tex`, Section II-A, Lemma 1, Equations (10)–(13):
  $$\beta_0 = \min \{\beta_j\}_{j=0}^{n_p} \iff \beta_0 = p_{\min}, \qquad \beta_{n_p} = \max \{\beta_j\}_{j=0}^{n_p} \iff \beta_{n_p} = p_{\max},$$
  $$\beta_0 = \max \{\beta_j\}_{j=0}^{n_p} \iff \beta_0 = p_{\max}, \qquad \beta_{n_p} = \min \{\beta_j\}_{j=0}^{n_p} \iff \beta_{n_p} = p_{\min}.$$
- **Note**: Because $p(0) = \beta_0$, $p(1) = \beta_{n_p}$, and $\min_j \beta_j \le p_{\min} \le p_{\max} \le \max_j \beta_j$ on $[0, 1]$, the forward implications ($\implies$) hold unconditionally for all polynomials of degree $\le n_p$. However, for degree $n_p \ge 3$, the converse implications ($\Longleftarrow$) fail: a polynomial can attain its minimum or maximum at $0$ or $1$ while having an interior Bernstein coefficient strictly below $p_{\min}$ or strictly above $p_{\max}$.
- **Lean Counterexample**: `Papers.arxiv_2403_07707.lemma1_converse_counterexample` in `Papers/arxiv_2403_07707/BernsteinBounds.lean` constructs the degree-3 Bernstein coefficient vector $\beta = (0, 2, -2, 1)$, representing $p(t) = 6t - 18t^2 + 13t^3$ on $[0, 1]$, which attains its maximum $p_{\max} = p(1) = \beta_3 = 1$ on $[0, 1]$ while $\max_j \beta_j = 2 \ne 1$, giving a counterexample to the converse of Eq. (11).
- **Amended Statements**: Forward implications `bernsteinCoeff_zero_eq_min_imp`, `bernsteinCoeff_last_eq_max_imp`, `bernsteinCoeff_zero_eq_max_imp`, and `bernsteinCoeff_last_eq_min_imp` in `Papers/arxiv_2403_07707/BernsteinBounds.lean`.

### 2. Sub-Interval Index Swap in Inter-Interval State Continuity (Eq. (33))

- **Location**: `brief.tex`, Section IV-B, Equation (33):
  $$\tilde{x}_n(1, x_i) = \tilde{x}_n(-1; x_{i-1}), \quad \forall i \in \{2, \dots, n_h\}.$$
- **Note**: In the paper's notation, the $i$-th sub-interval is $[\stackrel{\leftrightarrow}{t}_{i-1}, \stackrel{\leftrightarrow}{t}_i]$ and the $(i-1)$-th sub-interval is $[\stackrel{\leftrightarrow}{t}_{i-2}, \stackrel{\leftrightarrow}{t}_{i-1}]$, with $\tau = -1$ mapped to the left endpoint and $\tau = 1$ mapped to the right endpoint (Eq. (31) and Figure 6, `dynamic_variables.pdf`). Continuity at the shared node $\stackrel{\leftrightarrow}{t}_{i-1}$ requires equating the right endpoint of sub-interval $i-1$ with the left endpoint of sub-interval $i$, i.e., $\tilde{x}_n(1; x_{i-1}) = \tilde{x}_n(-1; x_i)$ (or $\tilde{x}_n(1; x_i) = \tilde{x}_n(-1; x_{i+1})$ in 0-based indexing). The printed condition $\tilde{x}_n(1, x_i) = \tilde{x}_n(-1; x_{i-1})$ instead equates the right endpoint of sub-interval $i$ with the left endpoint of sub-interval $i-1$, permitting a jump discontinuity at $\stackrel{\leftrightarrow}{t}_{i-1}$.
- **Lean Counterexample**: `Papers.arxiv_2403_07707.eq20_index_swap_counterexample` in `Papers/arxiv_2403_07707/DynamicOptimization.lean` constructs a 2-subinterval ($n_h = 2$), degree-1 ($n = 1$) state discretization with $x_0 = (0, 1)$ and $x_1 = (2, 0)$, which satisfies $\tilde{x}_1(1; x_1) = 0 = \tilde{x}_1(-1; x_0)$ while exhibiting a jump discontinuity $\tilde{x}_1(1; x_0) = 1 \ne 2 = \tilde{x}_1(-1; x_1)$ at $\stackrel{\leftrightarrow}{t}_1 = 1/2$.
- **Formalized statement**: `Papers.arxiv_2403_07707.continuousOn_piecewiseStateInterp` and `Papers.arxiv_2403_07707.DiscretizedSolution.IsFeasible` in `Papers/arxiv_2403_07707/DynamicOptimization.lean`.

## Source & Attribution

- **Title**: *Tight Bounds on Polynomials and Its Application to Dynamic Optimization Problems*
- **Author(s)**: Eduardo M. G. Vila, Eric C. Kerrigan, Paul Bruce
- **Copyright**: Copyright © 2026 Eduardo M. G. Vila, Eric C. Kerrigan, Paul Bruce (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.07707 (`arXiv:2403.07707`); DOI: https://doi.org/10.1109/TAC.2026.3678437
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Attribution

Adapted (AI-generated Lean 4 formalization) from: Eduardo M. G. Vila, Eric C. Kerrigan, Paul Bruce, *"Tight Bounds on Polynomials and Its Application to Dynamic Optimization Problems"*, `arXiv:2403.07707` (v4), <https://arxiv.org/abs/2403.07707>, DOI: <https://doi.org/10.1109/TAC.2026.3678437>. Original paper copyright © 2026 the author(s), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), provided without warranties (see <https://creativecommons.org/licenses/by/4.0/legalcode>). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.

## Scope

This formalization covers all mathematical definitions, propositions, lemmas, theorems, counterexamples, and analytical benchmark verifications in `arXiv:2403.07707v4`:

- **Section II (Tightly Bounded Polynomials)**: Monomial-to-Bernstein basis conversion matrix $B$, convex-hull bounds and endpoint tightness on $[0, 1]$ and $[a, b]$ (Lemma 1 forward implications and counterexample to the converse implications), small-step geometric series positivity (Lemma 2), non-tightness of general monotone polynomials (Section II-B / Figure 5), and existence of finite tightly bounded partitions for monotone, antitone, and piecewise-monotone polynomials (Theorem 1).
- **Section III (Dynamic Optimization Problems)**: Continuous-time DOP formulation $(\text{P})$, state and input box sets $\mathbb{X}, \mathbb{U}$, almost-everywhere dynamic equations, and slack-variable equivalence for general path inequality constraints.
- **Section IV (Flexible Discretizations)**: Fixed and flexible sub-interval partitions, recovery of fixed grids at $\phi = 0\%$, monotonicity of the flexible grid feasible set in $\phi$, affine sub-interval time mapping $\gamma(\tau; \stackrel{\leftrightarrow}{t}_{i-1}, \stackrel{\leftrightarrow}{t}_i)$, Legendre–Gauss–Radau (LGR) state and input Lagrange interpolations $\tilde{x}_n, \tilde{u}_n$, inter-interval $C^0$ state continuity (with counterexample to the literal index-swapped Eq. (33)), Lagrange-to-Bernstein conversion matrix $C = B V^{-1}$ and uniform enclosure on $[-1, 1]$, 3-point LGR nodal-only counterexample, and the main rigorous continuous-time constraint satisfaction theorem for $(\text{P}_n)$.
- **Section V & Appendix B (Assessment Criteria and Examples)**: Pointwise and $L^2$ inequality/dynamic constraint violation norms, zero inequality violation for $(\text{P}_n)$-feasible trajectories and zero dynamic violation for $(\text{P})$-feasible trajectories, analytical Bryson–Denham trajectory verification (continuity, ODE dynamics, box constraints, optimal cost $56/25$, and global optimality over absolutely continuous state trajectories), constrained cart-pole swing-up formulation, and the 3-subinterval Legendre–Gauss–Lobatto (LGL) sine approximation objective with $n_q = n_p + 2$.

Empirical nonlinear programming solver runs and numerical convergence plots (Figures 1–4 and 7–12) are outside the scope of deductive formalization.

## Module Structure

| Source Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Section II-A–C (Eqs. (3)–(14), Lemmas 1–2) | `Papers/arxiv_2403_07707/BernsteinBounds.lean` | `bernsteinCoeffMatrix`, `bernsteinEval`, `min_bernsteinCoeff_le_sInf_image`, `sSup_image_le_max_bernsteinCoeff`, `bernsteinCoeff_zero_eq_min_imp`, `lemma1_converse_counterexample`, `IsTightlyBoundedOn`, `exists_threshold_geometric_poly_nonneg`, `monotoneCounterexamplePoly` |
| Section II-C (Theorem 1) | `Papers/arxiv_2403_07707/FinitePartition.lean` | `IntervalPartition`, `exists_right_tightlyBoundedOn`, `exists_left_tightlyBoundedOn`, `exists_finite_partition_tightlyBoundedOn_of_monotoneOn`, `exists_finite_partition_tightlyBoundedOn_of_antitoneOn`, `exists_finite_partition_tightlyBoundedOn_of_piecewiseMonotone` |
| Section IV-E–F (Eqs. (39)–(43)) | `Papers/arxiv_2403_07707/LagrangeBernstein.lean` | `scaledNodes`, `scaledVandermonde`, `lagrangeToBernsteinMatrix`, `bernsteinEval_lagrangeToBernsteinMatrix_mulVec`, `lagrange_mem_Icc_of_coeff_mem_Icc`, `lgr3_nodal_bounds_insufficient` |
| Sections III–V, Appendix B | `Papers/arxiv_2403_07707/DynamicOptimization.lean` | `DynamicOptProblem`, `DynamicOptProblem.IsFeasible`, `path_ineq_iff_slack_eq`, `IsFlexiblyBoundedGrid`, `isFlexiblyBoundedGrid_zero_iff`, `isFlexiblyBoundedGrid_mono`, `continuousOn_piecewiseStateInterp`, `eq20_index_swap_counterexample`, `DiscretizedDOP`, `discretizedSolution_satisfies_box_constraints`, `totalInequalityViolation_eq_zero_of_feasible`, `dynamicViolationNorm`, `dynamicViolationNorm_eq_zero_of_isFeasible`, `brysonDenhamAnalytical_feasible_and_cost`, `brysonDenhamAnalytical_optimal`, `cartPoleProblem`, `sineApproxLGLQuadratureObj` |
