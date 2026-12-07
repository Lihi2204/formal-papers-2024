# Geometric Stabilization of Virtual Linear Nonholonomic Constraints (`arXiv:2411.01692`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the geometric framework, feedback stabilization law, and worked mechanical control examples in *Geometric stabilization of virtual linear nonholonomic constraints* (`arXiv:2411.01692`).

## Formalization Notes

Paper: *Geometric stabilization of virtual linear nonholonomic constraints* (`arXiv:2411.01692`), by Alexandre Anahory Simoes, Anthony Bloch, Leonardo Colombo, and Efstratios Stratoglou.

None.

## Source & Attribution

- **Title**: *Geometric stabilization of virtual linear nonholonomic constraints*
- **Author(s)**: Alexandre Anahory Simoes, Anthony Bloch, Leonardo Colombo, Efstratios Stratoglou
- **Copyright**: Copyright © 2024 Alexandre Anahory Simoes, Anthony Bloch, Leonardo Colombo, Efstratios Stratoglou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.01692 (`arXiv:2411.01692v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all definitions, remarks, lemmas, theorems, and worked mechanical systems across Sections 2–4 of `arXiv:2411.01692` inside `namespace Papers.arxiv_2411_01692`:
  - Section 2: mechanical Lagrangians, Riemannian gradients, unconstrained mechanical trajectories, orthogonal distribution projectors, the nonholonomic affine connection $\nabla^{nh}$, and nonholonomic mechanical trajectories (`Definition 1`, Eqs. `(1)`–`(5)`).
  - Section 3: input vector fields $Y^a = \sharp(f^a)$, input distributions $\mathcal{F}$ (`Definition 2`), controlled second-order vector fields $\Gamma$ on $TQ$ (`Eqs. (6)–(8)`), controlled Lagrangian specialization (`Remark 1`, `Eqs. (9)–(10)`), controlled invariant distributions (`Definition 3`), and existence/uniqueness of the invariant control law under transversality (`Theorem 1`).
  - Section 4: vertical derivative identity $(Y^a)^V(\hat{\mu}^b) = \mu^b(Y^a)$ and smooth invertibility of the pairing matrix $C^{ab}$ (`Lemma 1`), the stabilizing feedback control law $u^*_a = C_{ab}(-\hat{\mu}^b - G(\hat{\mu}^b))$, coincidence with the invariant control law on $\mathcal{D}$, exponential decay $\hat{\mu}^b(t) = \hat{\mu}^b(t_0) e^{-(t - t_0)}$ (`Theorem 2`), the rank-one specialization (`Remark 2`), and the coordinate formula for 1-dimensional virtual holonomic curve constraints (`Remark 3`).
  - Section 4 worked examples: the Chaplygin sleigh on $SE(2)$ with orthogonal (`Example 1`) and non-orthogonal (`Example 2`) control forces, and the controlled vertical rolling coin on $\mathbb{R}^2 \times \mathbb{S}^1 \times \mathbb{S}^1$ (`Example 3`), including exact matrix inversions, closed-loop differential equations, exponential decay, benchmark evaluations, and explicit closed-loop trajectory witnesses. Numerical ODE time-stepping plots (Figures 1–5) are omitted; all analytical closed-loop equations and initial-point benchmark quantities are proved.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2411_01692.lean` | Root export | Re-exports all modules in `Papers.arxiv_2411_01692` |
| `Papers/arxiv_2411_01692/NonholonomicSystem.lean` | Section 2 | `mechanicalLagrangian`, `riemannianGrad`, `NonholonomicMechanicalSystem`, `IsMechanicalTrajectoryOn`, `distOrthProj`, `distComplProj`, `nonholonomicConnection`, `IsNonholonomicTrajectoryOn` |
| `Papers/arxiv_2411_01692/VirtualConstraints.lean` | Section 3 | `inputVectorField`, `inputDistribution`, `unactuatedSecondOrderField`, `controlledSecondOrderField`, `IsControlledMechanicalTrajectoryOn`, `isMIntegralCurveOn_controlledSecondOrderField_iff`, `controlledLagrangianField`, `IsVirtualNonholonomicConstraint`, `fiberLinearForm`, `distributionOfOneForms` |
| `Papers/arxiv_2411_01692/Stabilization.lean` | Section 3 (`Theorem 1`) & Section 4 (`Lemma 1`, `Theorem 2`, `Remarks 2–3`) | `mvfderiv_verticalLift_fiberLinearForm`, `constraintControlMatrix`, `invertibility_of_transversal_pairing`, `stabilizingControlLaw`, `stabilizing_control_law_main`, `existence_uniqueness_virtual_constraint_control`, `stabilizing_control_law_trajectory_decay`, `stabilizingControlLaw_rankOne`, `holonomicCurveConstraint_controlLaw` |
| `Papers/arxiv_2411_01692/ChaplyginSleigh.lean` | Section 4 (`Examples 1–2`) | `se2Metric`, `se2OrthControlField`, `se2InvariantControl`, `se2StabilizingControl`, `se2ConstraintAlong_orth_exp_decay`, `se2RobotBenchmark_eval`, `exists_se2OrthClosedLoopTrajectory`, `se2NonorthControlField`, `se2ConstraintDist_eq_span`, `se2NonorthControlField_pairing`, `se2ConstraintAlong_nonorth_exp_decay`, `exists_se2NonorthClosedLoopTrajectory` |
| `Papers/arxiv_2411_01692/RollingCoin.lean` | Section 4 (`Example 3`) | `coinMetric`, `coinControlField1`, `coinControlField2`, `coinConstraintDist_eq_span`, `coinPairingMatrix`, `coinPairingInvMatrix`, `coinPairingMatrix_inv`, `coinStabilizingControl1`, `coinStabilizingControl2`, `coinStabilizingControl_eq_inv_mulVec`, `coinConstraintAlong1_exp_decay`, `coinConstraintAlong2_exp_decay`, `coinBenchmark_eval`, `exists_coinClosedLoopTrajectory` |
