# A Distributionally Robust Optimization Framework for Stochastic Assessment of Power System Flexibility in Economic Dispatch (`arXiv:2407.14947v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, linear and moment duality theorems, mixed-integer linear programming (MILP) subproblem reformulations, McCormick envelope master projections, finite cutting-plane convergence, and Real-Time Economic Dispatch (RTED) formulations in:

> Xinyi Zhao, Lei Fan, Fei Ding, Weijia Liu, and Chaoyue Zhao,  
> *A Distributionally Robust Optimization Framework for Stochastic Assessment of Power System Flexibility in Economic Dispatch*,  
> `arXiv:2407.14947v1` (2024).

## Formalization Notes

All notes below refer to the compiled LaTeX source of `arXiv:2407.14947v1` (`Flexibility_metric.tex`).

1. **Primal sign convention vs. dual inequality in `(3)` and `(9b)`**:
   - In `(3)` (`\label{phifunction}`, lines 88–92), the inner recourse problem minimizes $\mathbf{1}^\top u$ over $(\mathbf{x}, u)$ subject to $A_1 \mathbf{x} - u_1 \le h_1 + H_1 \xi$, $A_2 \mathbf{x} + u_2^+ - u_2^- = h_2 + H_2 \xi$, and $u \ge 0$, with no sign restriction $\mathbf{x} \ge 0$ stated. Its exact linear programming dual has the equality constraint $A_1^\top \mu + A_2^\top \nu = 0$.
   - In `(9b)` (`\label{mu_c1}`, line 146), the dual problem writes $A_1^\top \mu + A_2^\top \nu \le 0$, which corresponds to the sign-constrained primal $\mathbf{x} \ge 0$.
   - Both formulations are formalized in parallel (`phi` paired with `IsDualMasFeasibleEq`, and `phiNonneg` paired with `IsDualMasFeasibleLiteral`), together with the standard variable-splitting transformation `splitFreeConstraintMatrices` (`x = x⁺ - x⁻` with `x⁺, x⁻ ≥ 0`) connecting them in [`InnerDuality.lean`](Papers/arxiv_2407_14947/InnerDuality.lean).

2. **Scenario quantifier placement in `(15h)`**:
   - In `(15)` (`\label{linear}`, lines 233–242), the scenario-indexed feasible set $\mathbf{X}(d)$ writes $\sum_{n \in \mathcal{G}} p^G_{n,t} + \sum_{i \in \mathcal{E}} p^{\text{ESS}}_{i,t} - \sum_{b \in \mathcal{B}} d_{b,t} = 0,\ \forall d_{b,t} \in \mathcal{U}_{b,t}$ inside `(15h)` (`\label{balance}`, line 240).
   - For a fixed realization $d$ in the two-stage recourse function $\phi(\xi)$, power balance holds at the realized demand $d$ (`IsRTEDSnapshotFeasible` and `IsRTEDHorizonFeasible` in [`RTED.lean`](Papers/arxiv_2407_14947/RTED.lean)), while robustness across all realizations in the uncertainty set is enforced by the outer deterministic or stochastic flexibility condition (`IsDetFlexFeasible` / `IsStoFlexFeasible`).

3. **Exactness of the dual multiplier box `-K ≤ γ ≤ K` (`\label{McCormick}`, line 212)**:
   - Line 212 describes imposing $-K \le \gamma \le K$ for a sufficiently large constant $K$ as a relaxation of the unrestricted moment multiplier $\gamma \in \mathbb{R}^N$.
   - Whenever $0 \le K$ and $\mathrm{coordLipBound}(M, b) \le K$ for every bus $b$ (in particular when $K \ge \mathrm{sumCoordLipBound}(M) = \sum_b (\sum_m \lvert H_{1,m,b} \rvert + \sum_m \lvert H_{2,m,b} \rvert)$), coordinatewise projection onto $[-K, K]^B$ never increases the minimax dual objective (`exists_mem_Icc_meanDualObj_eq_worstCaseExpectedViolation` in [`CuttingPlane.lean`](Papers/arxiv_2407_14947/CuttingPlane.lean)), so the box restriction is exact with zero relaxation gap.

4. **Interior fiber non-uniqueness in the McCormick master problem (`(13)–(14)`)**:
   - In the McCormick-relaxed master problem `(13)–(14)`, $\gamma_n$ enters only through the McCormick envelope inequalities `(14a)–(14b)` (`IsVecUnitSymMcCormick`), so at an interior point $0 < \lambda < 1$ a feasible triple $(\lambda, \gamma, w)$ need not satisfy $w_n = \lambda \gamma_n$ (`exists_mcCormickMasterFeasible_smul_ne` in [`CuttingPlane.lean`](Papers/arxiv_2407_14947/CuttingPlane.lean)).
   - Replacing $\gamma$ by the perspective recovery $\hat{\gamma} = \mathrm{vecPerspectiveRecover}(\lambda, w)$ ($\hat{\gamma}_b = w_b / \lambda$ for $\lambda \neq 0$ and $0$ for $\lambda = 0$) satisfies $\lambda \hat{\gamma} = w$ and yields zero optimal-value gap between the McCormick-relaxed master problem and the exact bilinear master problem (`isBilinearMasterFeasible_vecPerspectiveRecover` and `mcCormickMasterOpt_eq_bilinearMasterOpt` in [`CuttingPlane.lean`](Papers/arxiv_2407_14947/CuttingPlane.lean)).

## Source & Attribution

- **Title**: *A Distributionally Robust Optimization Framework for Stochastic Assessment of Power System Flexibility in Economic Dispatch*
- **Author(s)**: Xinyi Zhao, Lei Fan, Fei Ding, Weijia Liu, Chaoyue Zhao
- **Copyright**: Copyright © 2024 Xinyi Zhao, Lei Fan, Fei Ding, Weijia Liu, Chaoyue Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.14947 (`arXiv:2407.14947v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

- **Axioms**: Every theorem in `Papers.arxiv_2407_14947` is proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Scope**: Formalizes all mathematical formulations, duality identities, MILP reformulations, McCormick envelope projections, cutting-plane convergence guarantees, and RTED feasibility models in Sections II and III (`(1)–(15)`), together with a concrete two-bus RTED witness demonstrating strict stochastic flexibility gain (`detFlexOpt < stoFlexOpt`). Section IV reports empirical Gurobi timing and IEEE test-system benchmarks, which are outside the analytical theorem scope.

## Module Overview

All declarations live in `namespace Papers.arxiv_2407_14947` and are re-exported by [`Papers/arxiv_2407_14947.lean`](Papers/arxiv_2407_14947/):

- [`Papers/arxiv_2407_14947/Defs.lean`](Papers/arxiv_2407_14947/Defs.lean): Hyperbox net-load uncertainty set `U(λ)` (`netLoadHyperbox`), recourse violation LPs `φ(ξ)` and `φ₊(ξ)` (`phi`, `phiNonneg`), deterministic flexibility (`IsDetFlexFeasible`, `detFlexOpt`), equality-mean moment ambiguity sets `D(λ)` (`droAmbiguitySet`), stochastic DRO flexibility (`IsStoFlexFeasible`, `stoFlexOpt`), dual recourse LPs (`IsDualMasFeasibleEq`, `IsDualMasFeasibleLiteral`), Glover-linearized MILP subproblems (`MilpSubproblemVars`, `milpSubproblemObj`), and master problem cuts (`IsBilinearMasterFeasible`, `IsMcCormickMasterFeasible`).
- [`Papers/arxiv_2407_14947/InnerDuality.lean`](Papers/arxiv_2407_14947/InnerDuality.lean): Free-variable splitting (`splitFreeConstraintMatrices`), strong LP duality and simultaneous primal-dual attainment between `(3)` and `(9)` (`exists_isViolationPrimalFeasible_and_dualMasEq_eq`, `phi_eq_sSup_dualMasEq`), zero-violation equivalences (`phi_eq_zero_iff`), global convexity (`convexOn_univ_phi`), and attainment of the deterministic flexibility index (`isGreatest_detFlexOpt`).
- [`Papers/arxiv_2407_14947/StochasticDuality.lean`](Papers/arxiv_2407_14947/StochasticDuality.lean): Monotonicity and Lipschitz regularity of worst-case expected violation, global dominance `detFlexOpt ≤ stoFlexOpt` (`detFlexOpt_le_stoFlexOpt`), epigraph and minimax strong moment duality `(6) = (7) = (8)` (`worstCaseExpectedViolation_eq_sInf_epigraph`, `worstCaseExpectedViolation_eq_sInf_minmax`, `exists_gamma_meanDualObj_eq_worstCaseExpectedViolation`), attainment of `stoFlexOpt` (`isGreatest_stoFlexOpt`), minimax dual substitution `(5b) ↔ (10)`, and exact MILP subproblem reformulation `(11)–(12)` (`sSup_milpSubproblemObj_eq`, `isStoFlexFeasible_iff_exists_gamma_milp`).
- [`Papers/arxiv_2407_14947/CuttingPlane.lean`](Papers/arxiv_2407_14947/CuttingPlane.lean): Exact dual multiplier box sufficiency `-K ≤ γ ≤ K` (`isStoFlexFeasible_iff_exists_mem_Icc_of_sumCoordLipBound_le`), zero-gap McCormick master projection via perspective recovery (`isBilinearMasterFeasible_vecPerspectiveRecover`, `mcCormickMasterOpt_eq_bilinearMasterOpt`), finite extreme-point MILP cut pools (`extremeMilpCutPoolEq`, `extremeMilpCutPoolLiteral`), stopping-check global optimality (`fullMasterFeasible_of_stopping_check`), and finite cutting-plane convergence (`cuttingPlane_mcCormick_finite_termination`, `exists_cuttingPlane_mcCormick_trajectory`).
- [`Papers/arxiv_2407_14947/RTED.lean`](Papers/arxiv_2407_14947/RTED.lean): Real-Time Economic Dispatch model `(15a)–(15i)` (`RTEDNetwork`, `IsRTEDSnapshotFeasible`, `IsRTEDHorizonFeasible`), sequential interval decomposition (`isRTEDHorizonFeasible_iff_stepwise_and_budget`), exact LP matrix embedding (`rtedConstraintMatrices`, `phi_rtedConstraintMatrices_eq_zero_iff`), and a concrete well-formed two-bus power system witness (`twoBusWitnessNetwork`, `detFlexOpt_twoBusWitness_eq`, `detFlexOpt_lt_stoFlexOpt_twoBusWitness`).

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2407.14947v1`) | Lean Declaration(s) in `Papers.arxiv_2407_14947` |
|:--- |:--- |
| Section II-A, Eq. `(1)` | `netLoadHyperbox`, `netLoadHyperbox_eq_symBox`, `convex_netLoadHyperbox`, `isCompact_netLoadHyperbox` |
| Section II-B, Eqs. `(2)–(3)` | `ConstraintMatrices`, `phi`, `phiNonneg`, `IsDetFlexFeasible`, `detFlexOpt`, `phi_eq_zero_iff`, `isGreatest_detFlexOpt` |
| Section II-C, Eqs. `(4)–(5)` | `droAmbiguitySet`, `worstCaseExpectedViolation`, `IsStoFlexFeasible`, `stoFlexOpt`, `detFlexOpt_le_stoFlexOpt`, `isGreatest_stoFlexOpt` |
| Section II-C, Eqs. `(6)–(8)` | `worstCaseExpectedViolation_eq_sInf_epigraph`, `worstCaseExpectedViolation_eq_sInf_minmax`, `exists_gamma_meanDualObj_eq_worstCaseExpectedViolation` |
| Section II-C, Eqs. `(9)–(10)` | `dualMasObj`, `IsDualMasFeasibleEq`, `IsDualMasFeasibleLiteral`, `phi_eq_sSup_dualMasEq`, `isStoFlexFeasible_iff_exists_gamma_dualminmax` |
| Section II-C, Eqs. `(11)–(12)` | `MilpSubproblemVars`, `milpSubproblemObj`, `sSup_milpSubproblemObj_eq`, `isStoFlexFeasible_iff_exists_gamma_milp` |
| Section II-C, Eqs. `(13)–(14)` & Cutting-Plane Algorithm | `IsBilinearMasterFeasible`, `IsMcCormickMasterFeasible`, `mcCormickMasterOpt_eq_bilinearMasterOpt`, `cuttingPlane_mcCormick_finite_termination`, `exists_cuttingPlane_mcCormick_trajectory` |
| Section III, Eqs. `(15a)–(15i)` | `RTEDNetwork`, `IsRTEDSnapshotFeasible`, `IsRTEDHorizonFeasible`, `rtedConstraintMatrices`, `phi_rtedConstraintMatrices_eq_zero_iff`, `detFlexOpt_lt_stoFlexOpt_twoBusWitness` |

See `## Formalization Notes` for minor statement discrepancies and formalization notes on `arXiv:2407.14947v1`.
