# A Short Perspective on A Posteriori Error Control and Adaptive Discretizations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`)
of the mathematical formulations, estimates, and proof sketches in `arXiv:2407.07768`.

## Formalization Notes

None.

All formalizable mathematical statements and proof sketches in `ch1arXiv.tex` (Sections 2.2–2.5 and 3.1) are mathematically sound under standard standing conventions (e.g., nonzero discretization error `0 < \epsilon_N(u, u_N)` in the effectivity index quotient `\eta_N / \epsilon_N`, positive degree-of-freedom budget `N \ge 1` in the approximation-class decay bound `N^{-s}`, and nonnegative local error indicators `\eta_K \ge 0`).

## Source & Attribution

- **Title**: *A short perspective on a posteriori error control and adaptive discretizations*
- **Author(s)**: Roland Becker, Stéphane P. A. Bordas, Franz Chouly, Pascal Omnes
- **Copyright**: Copyright © 2024 Roland Becker, Stéphane P. A. Bordas, Franz Chouly, Pascal Omnes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07768 (`arXiv:2407.07768v1`, dated `2024-07-10`); DOI: https://doi.org/10.1016/bs.aams.2024.03.002; Advances in Applied Mechanics, volume 58, chapter 1, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all formalizable mathematical content from the compiled TeX source
(`ch1arXiv.tex`, strictly before `\end{document}`):

- **Section 2.2 (`PetrovGalerkin.lean`)**: Continuous weak problems `a(u; v) = L(v)` (`\eqref{weak}`), discrete Petrov–Galerkin problems on finite-dimensional subspaces `V_N, W_N` (`\eqref{weakRG}`), standard Ritz–Galerkin specialization and Lax–Milgram solvability, coordinate recovery `(U_1, \dots, U_N) \in \mathbb{R}^N`, discretization error `\epsilon_N(u, u_N) = \|u - u_N\|_V` (`\eqref{def:discretizationerror}`), and numerical solver error triangle bounds.
- **Section 2.3 (`ErrorEstimation.lean`)**: Dual-norm residual estimator `\|L_G(\cdot) - a_G(u_N; \cdot)\|_\star` (`\eqref{dualnorm}`) with two-sided Lax–Milgram reliability (`C = 1 / \alpha`) and global efficiency (`\|B\|`), exact `C = 1` guaranteed upper bound for the Hilbert inner-product Riesz operator, reliability (`\eqref{upperbound}`), guaranteed upper bounds (`\eqref{guaranteedupperbound}`), effectivity index `eff = \eta_N / \epsilon_N` (`\eqref{efficiency}`), the equivalence between `eff \le c` and `\eta_N \le c \epsilon_N` (`\eqref{lowerbound}`), and asymptotic exactness `\lim_{N \to \infty} eff_N = 1` (`\eqref{assymptotiexact}`).
- **Section 2.4 (`AdaptiveRefinement.lean`)**: Four-stage adaptive loop (`Solve -> Estimate -> Mark -> Adapt`), cellwise estimator aggregation `\eta_\ell = (\sum_K \eta_K^2)^{1/2}` (`\eqref{eq:eta_somme_des_etaK}`), nested conforming spaces and Pythagorean error reduction `e_{\ell+1}^2 = e_\ell^2 - \|u_{\ell+1} - u_\ell\|_V^2`, geometric contraction from `e_\ell \le \beta \|u_{\ell+1} - u_\ell\|_V` (`\eqref{eq:simplearg}`), derivation of `\beta = C c / \theta` from Dörfler marking (`\eqref{eq:marking}`) and discrete-difference local lower bounds (`\eqref{eq:assumedlowerbound}`), and a concrete `L^2((0, 1))` / `P_1` finite element counterexample showing that local efficiency (`\eqref{efficiencyloc}`) does not imply `\eqref{eq:assumedlowerbound}`.
- **Sections 2.5 and 3.1 (`GoalAndOptimality.lean`)**: Goal-oriented error `|J(u) - J(u_N)|`, dual problem `B(v, z) = J(v)`, exact dual-weighted residual (DWR) representation and primal–dual estimator product bounds, nonlinear DWR remainder bounds, approximation classes `N^{-s}`, quasi-optimal adaptive convergence, and a concrete 1D Dirichlet Poisson / dyadic `P_1` finite element instantiation uniting Sections 2.2–3.1.

Sections 1, 2.1, 3.2, 4, and 5 of the preprint consist of historical perspective, engineering discussion, literature surveys, and summaries of other chapters in the edited volume without formal mathematical statements or proofs. (Conceptual Figures 1–2 referenced in Section 2.1 are not present in the arXiv source directory.)

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| §2.2 | `Papers/arxiv_2407_07768/PetrovGalerkin.lean` | `IsWeakProblemSolution`, `IsDiscretePetrovGalerkinSolution`, `discretizationError`, `numericalSolverError` |
| §2.3 (Error control) | `Papers/arxiv_2407_07768/ErrorEstimation.lean` | `dualResidualEstimator`, `IsReliableEstimator`, `IsGuaranteedUpperBound`, `effectivityIndex`, `IsAsymptoticallyExact` |
| §2.4 (Adaptive loop) | `Papers/arxiv_2407_07768/AdaptiveRefinement.lean` | `aggregatedEstimator`, `error_sq_succ_eq_sub_of_inner_eq_zero`, `geom_contraction_of_dorfler_marking`, `exists_unitInterval_localEfficiency_not_assumedLowerBound` |
| §2.5 & §3.1 (Goal & optimality) | `Papers/arxiv_2407_07768/GoalAndOptimality.lean` | `goalError`, `IsDualProblemSolution`, `InApproxClass`, `IsQuasiOptimalAdaptive`, `dirichletPoisson_isQuasiOptimalAdaptive_two`, `exists_joint_paper_pipeline_witness` |
| Umbrella | `Papers/arxiv_2407_07768.lean` | Re-exports all four modules |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2407_07768'
lake exe axioms --module 'Papers.arxiv_2407_07768'
```
