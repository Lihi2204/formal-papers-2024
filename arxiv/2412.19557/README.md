# On second-order optimality conditions for $C^{1,1}$ optimization problems via Lagrangian functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2412.19557` (`main.tex`), establishing second-order necessary and sufficient optimality conditions for $C^{1,1}$-smooth scalar and multiobjective constrained optimization problems via the limiting (Mordukhovich) second-order subdifferential of the Lagrangian function.

## Formalization Notes

Source: Duong Thi Viet An and Nguyen Van Tuyen, *On second-order optimality conditions for $C^{1,1}$ optimization problems via Lagrangian functions*, `arXiv:2412.19557` (`main.tex`).

None.

## Source & Attribution

- **Title**: *On second-order optimality conditions for $C^{1,1}$ optimization problems via Lagrangian functions*
- **Author(s)**: Duong Thi Viet An, Nguyen Van Tuyen
- **Copyright**: Copyright © 2024 Duong Thi Viet An, Nguyen Van Tuyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.19557 (`arXiv:2412.19557v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, theorem, and worked example compiled in `main.tex` is formalized and proved in Lean 4 inside `namespace Papers.arxiv_2412_19557` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Module Map

- [`Papers/arxiv_2412_19557.lean`](Papers/arxiv_2412_19557/): Top-level umbrella module re-exporting all submodules.
- [`Papers/arxiv_2412_19557/SecondOrderCalculus.lean`](Papers/arxiv_2412_19557/SecondOrderCalculus.lean) (Section 2):
  - $C^{1,1}$ differentiability (`IsC11On`, `IsC11`) and limiting second-order subdifferential $\partial^2 f(\bar{x})(v)$ (`secondOrderSubdiff`) bridged to `VariationalAnalysis.innerSecondOrderSubdiff`.
  - Equation `(ct2.1)` (`secondOrderSubdiff_eq_innerLimitingSubdiff_inner`) and $C^2$ Hessian collapse (`secondOrderSubdiff_eq_singleton_hessian`).
  - Proposition 2.6 (`secondOrderSubdiff_smul_nonneg`, `secondOrderSubdiff_locally_bounded`, `secondOrderSubdiff_graph_closed`).
  - Theorem 2.7 (`secondOrder_taylor_c11`, second-order Taylor inequality for $C^{1,1}$ functions).
  - Theorems 2.8 and 2.9 (`unconstrained_secondOrder_necessary`, `unconstrained_secondOrder_sufficient`).
- [`Papers/arxiv_2412_19557/NecessaryConditions.lean`](Papers/arxiv_2412_19557/NecessaryConditions.lean) (Section 3):
  - Constrained nonlinear program `(P1)` (`ConstrainedProblem`) bridged to `Optimization.NonlinearProgram`, active index set $I^0(x)$, and critical cone $C(x)$.
  - Definition 3.1 (`IsIsolatedLocalSolOrder2`, `isIsolatedLocalSolOrder2_iff_nonneg`).
  - Definition 3.2 (`HasMSCQ`) and Proposition 3.3 (`posTangentConeAt_eq_linearizedCone_of_mscq`: MSCQ implies ACQ under pointwise differentiability).
  - Definition 3.4 (`lagrangian`, `lagrangeMultipliers`, `IsStationaryPoint`) and Theorem 3.5 (`secondOrder_necessary_part1`, `secondOrder_necessary_part2`, `secondOrder_necessary_part3`, `secondOrder_necessary`).
- [`Papers/arxiv_2412_19557/SufficientConditions.lean`](Papers/arxiv_2412_19557/SufficientConditions.lean) (Section 4):
  - Theorem 4.1 (`ConstrainedProblem.secondOrder_sufficient`).
  - Example 4.2 (`example42Problem`, `example42Obj_eq_integral`, `example42_unique_stationary`, `example42_activeMultiplierSet_eq_singleton`, `example42_criticalCone_eq_singleton`, `example42_isolated_local_sol_order2`).
  - Example 4.3 (`example43Problem`, `example43_unique_multiplier`, `example43_secondOrderSubdiff_lagrangian`, `example43_subdiff_pos`, `example43_isolated_local_sol_order2`).
- [`Papers/arxiv_2412_19557/Multiobjective.lean`](Papers/arxiv_2412_19557/Multiobjective.lean) (Section 5):
  - Constrained multiobjective problem `(MP)` (`MultiobjectiveProblem`), multiobjective Lagrangian, critical direction cone $K(x)$, and multiplier set $A(\bar{x})$ (Definition 5.1).
  - Definition 5.2 (`IsLocalWeakEfficient` bridged to `Multiobjective.IsLocallyWeaklyEfficient`, and `IsIsolatedLocalSolOrder2`).
  - Proposition 5.3 (`proposition_5_3`) and Theorem 5.4 (`MultiobjectiveProblem.secondOrder_sufficient`).
  - Example 5.5 (`example55Problem`, `example55_stationary`, `example55_tangentCone_eq`, `example55_criticalCone_eq`, `example55_secondOrderSubdiff_lagrangian`, `example55_isolated_local_sol_order2`).
