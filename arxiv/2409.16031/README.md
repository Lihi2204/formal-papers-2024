# Formalization of *A new penalty method for elliptic quasivariational inequalities* (`arXiv:2409.16031`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization target: Piotr Bartman-Szwarc, Anna Ochal, Mircea Sofonea, and Domingo A. Tarzia,
*A new penalty method for elliptic quasivariational inequalities* (`arXiv:2409.16031v1`, 2024-09-24,
source file `main.tex`).

### 1. Omitted Nonnegativity Assumption on the Friction Bound (`main.tex:825`, Theorem 6)

- **Compiled source statement (`main.tex:825-827`, `main.tex:949-957`)**:
  In Section 4, the compiled load and smallness hypotheses (`main.tex:825-827`) state only
  $F_b \in L^2(\Gamma_3)$, $\boldsymbol{f}_0 \in L^2(\Omega)^d$,
  $\boldsymbol{f}_2 \in L^2(\Gamma_2)^d$, and $d_0^2 \|F_b\|_{L^2(\Gamma_3)} < m_{\mathcal{F}}$,
  without requiring $F_b \ge 0$ a.e. on $\Gamma_3$. Theorem 6 (`main.tex:949-957`)
  then asserts that the frictional contact problem $\mathcal{P}^c$ (`main.tex:838-844`) has a unique
  solution (relying on $\varphi(v) = \int_{\Gamma_3} F_b \|v_\tau\|\,da$ being convex and lower
  semicontinuous in `main.tex:1000-1008`).
- **Literal discrepancy & formal counterexample**:
  When $F_b < 0$ on a positive-measure part of $\Gamma_3$, the functional
  $\varphi(v) = \int_{\Gamma_3} F_b \|v_\tau\|\,da$ is concave in the tangential trace, and
  Problem $\mathcal{P}^c$ need not admit any solution even under every stated standing and local
  hypothesis (smooth bounded connected domain, elasticity/load/friction hypotheses at
  `main.tex:804-830`, and penalty/potential/boundary hypotheses at `main.tex:870-912`).
  In `Papers.arxiv_2409_16031.theorem_6_literal_counterexample`
  (`Papers/arxiv_2409_16031/ContactCounterexample.lean`), taking the smooth unit disk
  $\Omega = B(0, 1) \subset \mathbb{R}^2$ (`IsBoundedCkHolderDomain k 0` for all $k \ge 1$),
  clamped/free/contact arcs $\Gamma_1, \Gamma_2, \Gamma_3 \subset \partial B(0, 1)$ of positive
  surface measure, smooth outward unit normal $\nu(x) = x$, identity elasticity tensor
  $\mathcal{F} = \mathrm{id}$, zero body and traction loads $\boldsymbol{f}_0 = \mathbf{0}$,
  $\boldsymbol{f}_2 = \mathbf{0}$, normal potential $j_\nu(x, r) = \frac{1}{2}\max(r, 0)^2$,
  $\lambda_n = (n + 1)^{-1}$, and constant negative friction bound $F_b \equiv -c < 0$ satisfying
  $d_0^2 \|F_b\|_{L^2(\Gamma_3)} < 1 = m_{\mathcal{F}}$, all literal hypotheses of Theorem 6 hold
  while $\mathcal{P}^c$ has no solution (proved under standard Lean axioms).
- **Formalization**:
  Restoring `IsNonnegFrictionBound Ω Γ₃ F_b` ($0 \le F_b$ a.e. on $\Gamma_3$), $\varphi$ is
  convex and continuous on $V$ (`isConvexLsc_contactPhi`), and all three conclusions of Theorem 6
  hold in `Papers.arxiv_2409_16031.theorem_6_repaired`
  (`Papers/arxiv_2409_16031/ContactConvergence.lean`) — as well as in the sharp form
  `theorem_6_repaired_without_sm` without requiring the smallness condition
  $d_0^2 \|F_b\|_{L^2(\Gamma_3)} < m_{\mathcal{F}}$. Joint non-vacuity of the repaired
  hypotheses with a nontrivial solution $u \neq 0$ is verified in
  `Papers.arxiv_2409_16031.exists_section_4_nonvacuity_witness`.

### 2. Minor Proof Constant Note (`main.tex:1007`, `L_D = d_0^2 \|F_b\|_{L^2(\Gamma_3)}`)

- In the proof of Theorem 6 (`main.tex:1006-1007`), the Lipschitz constant of
  $\varphi(v) = \int_{\Gamma_3} F_b \|v_\tau\|\,da$ on $V$ is written as
  $L_D = d_0^2 \|F_b\|_{L^2(\Gamma_3)}$. From Cauchy–Schwarz, pointwise orthogonality
  $\|v_\tau\| \le \|\gamma v\|$, and a single application of the trace bound
  $\|\gamma v\|_{L^2(\Gamma)^d} \le d_0 \|v\|_V$ (`main.tex:788-790`), the bound
  actually holds with a single factor of $d_0$:
  $|\varphi(u) - \varphi(v)| \le \|F_b\|_{L^2(\Gamma_3)} \, d_0 \, \|u - v\|_V$
  (`Papers.arxiv_2409_16031.abs_contactPhi_sub_le` and `isBoundedBallLipschitz_contactPhi`).
- Note also that since $\varphi$ is defined on all of $V$ and already satisfies global Lipschitz
  continuity, the smallness condition ($d_0^2 \|F_b\|_{L^2(\Gamma_3)} < m_{\mathcal{F}}$)
  is not needed for Theorem 6 once $0 \le F_b$ a.e. on $\Gamma_3$ (`theorem_6_repaired_without_sm`).
  (In `main.tex:908`, the a.e. quantifier over $\boldsymbol{x} \in \Gamma_3$ applies
  pointwise to the boundary normal-potential hypothesis, formalized as `IsNormalPotentialPosNeg` in
  `ContactSetup.lean`.)

## Source & Attribution

- **Title**: *A new penalty method for elliptic quasivariational inequalities*
- **Author(s)**: Piotr Bartman-Szwarc, Anna Ochal, Mircea Sofonea, Domingo A. Tarzia
- **Copyright**: Copyright © 2024 Piotr Bartman-Szwarc, Anna Ochal, Mircea Sofonea, Domingo A. Tarzia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.16031v1 (`arXiv:2409.16031v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical framework and theorems of Bartman-Szwarc, Ochal, Sofonea,
and Tarzia (`arXiv:2409.16031v1`, source `main.tex`) inside
`namespace Papers.arxiv_2409_16031` strictly **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), reusing canonical Banach-space, Clarke calculus, KKM fixed-point,
Sobolev, trace, and Korn inequality carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

- **Abstract framework & convergence theory (§1–§3)**: Unique solvability of Problem $\mathcal{P}$
  (`theorem_1_existsUnique_solP`), existence for the unconstrained variational-hemivariational
  inequality Problem $\mathcal{Q}$ (`theorem_2_exists_solQ`), boundedness of approximate VI sequences
  (`lemma_4_bounded_of_approxVI`), the convergence criterion (`theorem_3_convergence_criterion`), and
  penalty convergence $\mathcal{Q}_n \to \mathcal{P}$ (`exists_solQn`,
  `theorem_5_penalty_convergence`), each paired with nontrivial joint non-vacuity witnesses.
- **Contact mechanics application & amended Theorem 6 (§4)**: Frictional Signorini contact
  space `ContactSpace`, trace compactness (`isCompactOperator_contactTraceL`), integral Clarke
  directional derivative identity (`clarkeDirDeriv_j_int_eq_integral`), formal literal
  counterexample to Theorem 6 when the omitted hypothesis $0 \le F_b$ a.e. on $\Gamma_3$ is absent
  (`theorem_6_literal_counterexample`), sharp amended Theorem 6 (`theorem_6_repaired` and
  `theorem_6_repaired_without_sm`), nontrivial unit-disk witness
  (`exists_section_4_nonvacuity_witness`), Remark 1 normal compliance bridge, and Examples 1, 2, 10
  including non-convexity of Example 10 (`not_convexOn_ex3Jν`). See `## Formalization Notes` for full details.
- **Section 5 FEM discretization & benchmark scope note**: Unique solvability and penalty convergence
  of the discrete finite-element problems $\mathcal{P}^{ch}$ and $\mathcal{P}^{ch}_n$ on arbitrary
  finite-dimensional subspaces $V^h \le V$ (`existsUnique_isSolPch`, `exists_isSolPchn`,
  `isPenaltyCompatK_discreteContactK`, `tendsto_isSolPchn_isSolPch`), the 2D isotropic Lamé tensor
  (`lameElasticTensor`, `isAdmissibleElasticityOp_lameElasticTensor`), and joint admissibility of the
  numerical benchmark parameters $E = 12000$, $\kappa = 0.42$, $\boldsymbol{f}_0 = (-200, -800)$,
  $F_b = 10$, $a = b = 0.1$ (`benchmark_contact_params_admissible`) are formalized in
  `ExamplesAndFEM.lean`. The external Python (`conmech`/Powell) simulation runs and visual plots in
  Section 5.2 (`fig:mesh`, `fig:results`, `fig:convergence`) are empirical output outside the scope
  of theorem formalization.

## Module Map

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2409_16031.lean` | Umbrella export | Imports all 7 modules below |
| `Papers/arxiv_2409_16031/Defs.lean` | §1–§3 definitions & weak continuity | `IsAdmissibleConstraint`, `IsAdmissibleOperator`, `IsConvexLsc`, `IsSolP`, `IsSolQ`, `IsAdmissiblePenaltyPotential`, `ApproxVICondition`, `IsPenaltyCompatK`, `continuousOn_weakSpace_closedBall_of_isCompactOperator` |
| `Papers/arxiv_2409_16031/ConvergenceAndExistence.lean` | §2 existence & convergence criterion | `stronglyMonotone_and_lipschitz_isPseudomonotone`, `theorem_1_existsUnique_solP`, `theorem_2_exists_solQ`, `lemma_4_bounded_of_approxVI`, `theorem_3_convergence_criterion`, `exists_section_2_nonvacuity_witness` |
| `Papers/arxiv_2409_16031/PenaltyMethod.lean` | §3 penalty method convergence | `IsSolQn`, `exists_solQn`, `theorem_5_penalty_convergence`, `exists_section_3_nonvacuity_witness` |
| `Papers/arxiv_2409_16031/ContactSetup.lean` | §4 Sobolev/trace setup & integral Clarke identity | `ContactSpace`, `IsContactBoundaryPartition`, `korn_norm_equivalence`, `isCompactOperator_contactTraceL`, `exists_traceBound_strain`, `IsSolPc`, `IsSolPcn`, `clarkeDirDeriv_j_int_eq_integral`, `isAdmissiblePenaltyPotential_j_int` |
| `Papers/arxiv_2409_16031/ContactConvergence.lean` | §4 bridge & amended Theorem 6 | `contactOpA`, `contactPhi`, `abs_contactPhi_sub_le`, `isSolPc_iff_isSolP`, `isSolPcn_iff_isSolQ`, `isPenaltyCompatK_contactK`, `existsUnique_isSolPc`, `exists_isSolPcn`, `theorem_6_repaired_without_sm`, `theorem_6_repaired` |
| `Papers/arxiv_2409_16031/ContactCounterexample.lean` | §4 unit-disk literal counterexample & non-vacuity | `theorem_6_literal_counterexample`, `exists_section_4_nonvacuity_witness` |
| `Papers/arxiv_2409_16031/ExamplesAndFEM.lean` | §4 normal compliance examples & §5 FEM / Lamé | `normalCompliancePotential`, `ex1Jν`, `ex2Jν`, `ex3Jν`, `not_convexOn_ex3Jν`, `IsSolPch`, `IsSolPchn`, `existsUnique_isSolPch`, `exists_isSolPchn`, `tendsto_isSolPchn_isSolPch`, `lameElasticTensor`, `isAdmissibleElasticityOp_lameElasticTensor`, `benchmark_contact_params_admissible` |
