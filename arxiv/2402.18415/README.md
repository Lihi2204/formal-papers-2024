# ECCBO: An Inherently Safe Bayesian Optimization with Embedded Constraint Control for Real-Time Optimization

Lean 4 formalization of the mathematical optimization formulations, safety guarantees, regret
definitions, and Williams-Otto reactor benchmark in Dinesh Krishnamoorthy, *ECCBO: An Inherently
Safe Bayesian Optimization with Embedded Constraint Control for Real-Time Optimization*
(`arXiv:2402.18415v1`).

## Source & Attribution

- **Title**: *ECCBO: An Inherently Safe Bayesian Optimization with Embedded Constraint Control for Real-Time Optimization*
- **Author(s)**: Dinesh Krishnamoorthy
- **Copyright**: Copyright © 2024 Dinesh Krishnamoorthy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.18415 (`arXiv:2402.18415v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, and theorems in this formalization are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.
Numerical ODE integration curves and empirical simulation trajectories plotted in `Fig:WOsim`
(`Section 4`) are outside the theorem scope; the algebraic Williams-Otto cost, constraints,
setpoint intervals, and closed-loop zero-violation instantiation are formalized in
`RegretAndExamples.lean`.

## Module Map

- [`Papers/arxiv_2402_18415.lean`](Papers/arxiv_2402_18415/): root module exporting both submodules.
- [`Papers/arxiv_2402_18415/Framework.lean`](Papers/arxiv_2402_18415/Framework.lean):
  - `rtoFeasibleSet`, `activeConstraints`, `rtoOptimalValue` (`\eqref{Eq:RTO}`, `ECCBO.tex:113-125`).
  - `setpointBox`, `setpointVector`, `assembleDecisionVector`, `eccboDecisionBox`,
    `eccboEqualityFeasibleSet`, `eccboEqualityFeasibleSet_subset_rtoFeasibleSet`,
    `eccboEqualityFeasibleSet_eq_rtoFeasibleSet_of_le_zBar`,
    `rtoOptimalValue_eq_eccboEqualityOptimalValue_of_le_zBar`,
    `eccboReducedOptimalValue_eq_rtoOptimalValue` (`\eqref{Eq:RTO2}`, `\eqref{Eq:RTO:BO}`,
    `ECCBO.tex:171-199`).
  - `PerfectConstraintControl`, `AsymptoticSetpointTracking`,
    `perfectConstraintControl_of_asymptotic` (`Assumption 2`,
    `ECCBO.tex:187-189`).
  - `IsAcquisitionMinimizer` (`\eqref{Eq:GPacq}`, `\eqref{Eq:CGP}`, `ECCBO.tex:134-145`).
  - `constraintViolation`, `cumulativeViolation`, `cumulativeViolation_eq_zero_iff`
    (`ECCBO.tex:207`).
  - `eccbo_step_violation_eq_zero`, `eccbo_zero_cumulative_violation`,
    `eccbo_zero_cumulative_violation_of_minimizers`, `positive_violation_of_negative_setpoint`
    (`Theorem 1`, `ECCBO.tex:218-223`).
- [`Papers/arxiv_2402_18415/RegretAndExamples.lean`](Papers/arxiv_2402_18415/RegretAndExamples.lean):
  - `eccboReducedOptimalValue`, `steadyStateRegret`, `cumulativeRegret`,
    `steadyStateRegret_nonneg`, `cumulativeRegret_nonneg`, `cumulativeRegret_eq_zero_iff`
    (`Remark 2`, `ECCBO.tex:224-229`).
  - `SelectorConstraintControl`, `overconstrained_eccbo_zero_cumulative_violation`,
    `card_activeConstraints_le` (`Remark 3`, `Fig:ECCBO`b, `ECCBO.tex:148-152`, `233-235`).
  - `williamsOttoRate1`, `williamsOttoRate2`, `williamsOttoRate3`, `williamsOttoCost`,
    `williamsOttoConstraints`, `williamsOttoZBar`, `williamsOtto_setpoint_box_iff`,
    `williamsOtto_concrete_zero_cumulative_violation` (`Section 4`, `\eqref{Eq:Cost}`,
    `ECCBO.tex:255-291`).
