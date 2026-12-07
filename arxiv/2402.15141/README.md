# Formalization of `arXiv:2402.15141v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records compiled mathematical discrepancies encountered in Pipi Hu,
*"A note on the adjoint method for neural ordinary differential equation network"*
(`arXiv:2402.15141v1`, `main.tex`), together with formal
counterexamples and adjusted formulations proved in Lean 4 under standard Lean axioms.

### 1. Section 6, Equation (49) (`main.tex:444-448`)

**Compiled claim**: In Section 6 (`main.tex:408-448`), the paper introduces the cumulative
multi-interval Lagrange functional
$$J(\theta) = L(z(t_1), \dots, z(t_N)) + \sum_{i=1}^N \int_{t_0}^{t_i} a(t)\bigl(\dot{z}(t) - f(t, z(t), \theta(t))\bigr)\,dt$$
using a single unindexed multiplier $a(t)$ subject to the $N$ terminal conditions
$a(t_i) = -\frac{\partial L}{\partial z(t_i)}\big|_*$ ($i = 1, \dots, N$), and then writes
(`main.tex:444-448`, Equation (49)) that $a(t)$ is computed piecewise on each subinterval
$[t_{i-1}, t_i]$ with reset terminal value $-\frac{\partial L}{\partial z(t_i)}\big|_*$ while
weighting the subinterval integrals by $N - i + 1$:
$$\frac{dJ(\theta)}{d\theta} = -\sum_{i=1}^N \int_{t_0}^{t_i} a(t)\frac{\partial f}{\partial \theta}\big|_*\,dt = -\sum_{i=N}^{1} (N - i + 1) \int_{t_{i-1}}^{t_i} a(t)\frac{\partial f}{\partial \theta}\big|_*\,dt,$$
concluding that this multi-label gradient differs from the piecewise jump-adjoint form of Section 5.

**Discrepancy**: The triangular Fubini identity
$\sum_{i=1}^N \int_{t_0}^{t_i} g(s)\,ds = \sum_{j=1}^N (N - j + 1) \int_{t_{j-1}}^{t_j} g(s)\,ds$
holds algebraically for a single unindexed integrand $g$ (formalized as
`Papers.arxiv_2402_15141.sum_cumulative_intervalIntegral_eq_weighted_sum`), but a single
continuous solution of $\dot{a} = -a f_z$ cannot satisfy $N$ distinct terminal conditions
$a(t_i) = -L_{z(t_i)}$ simultaneously. Resetting $a(t)$ on each subinterval $[t_{i-1}, t_i]$
to $-L_{z(t_i)}$ introduces jump discontinuities at interior checkpoints that are not accounted for
in the integration by parts, and weighting those reset branches by $(N - i + 1)$ overcounts earlier
subintervals.

**Formal counterexample**:
`Papers.arxiv_2402_15141.section6_piecewise_reset_weighted_grad_counterexample`
(in `Papers/arxiv_2402_15141/MultiLabelCumulative.lean`). On $Z = \Theta = \mathbb{R}$, $N = 2$,
checkpoints $t = (0, 1, 2)$, ODE $\dot{z}(s) = \theta$ with $z(\theta, 0) = 0$ (so
$z(\theta, s) = \theta s$, satisfying all standing properties of Sections 2, 5, and 6), and loss
$L(z_1, z_2) = z_1$, the true Fréchet derivative of $\theta \mapsto L(z(\theta, t_1), z(\theta, t_2))$
and the Section 5 jump-adjoint gradient both evaluate to $1$, whereas the piecewise-reset weighted
formula evaluates to $2 \ne 1$.

**Adjusted formulation**: Index the cumulative multipliers by checkpoint, using $N$ branches $a_i$ on
$[t_0, t_i]$ each solving $\dot{a}_i = -a_i \circ_L f_z$ with $a_i(t_i) = -L_{z(t_i)}$
(`Papers.arxiv_2402_15141.section6_cumulative_adjoint_gradient_of_ode`,
`Papers.arxiv_2402_15141.hasFDerivAt_multiLabelCost_of_cumulative_adjoint_ode`). By linear
superposition (`Papers.arxiv_2402_15141.section5_eq_section6_grad_of_ode`), this repaired
cumulative gradient agrees identically with the Section 5 piecewise jump-adjoint gradient.

### 2. Subsection 7.1, Equations (56)–(59) (`main.tex:498-511`)

**Compiled claim**: In Subsection 7.1 (`main.tex:498-511`, Equations (56)–(59)), transferring the
linearized operator $\mathcal{T} - \frac{\partial f}{\partial z}$ across the inner product yields
the literal equation
$$\left\langle \lambda, \left(\mathcal{T} - \frac{\partial f}{\partial z}\right)\frac{\partial z}{\partial \theta} \right\rangle = \left\langle \left(\mathcal{T}^* - \frac{\partial f}{\partial z}\right)\lambda, \frac{\partial z}{\partial \theta} \right\rangle$$
and the adjoint equation $\bigl(\mathcal{T}^* - \frac{\partial f}{\partial z}\bigr)\lambda = \frac{\partial L}{\partial z}$,
omitting the operator adjoint $*$ on the state Jacobian $\frac{\partial f}{\partial z}$.

**Discrepancy**: In a real inner product space $H$, transferring $\mathcal{T} - f_z$ to the left
slot of $\langle \cdot, \cdot \rangle$ requires taking the adjoint of both linear operators,
producing $(\mathcal{T}^* - f_z^*)\lambda = L_z$. Omitting the adjoint on $f_z$ fails whenever
$f_z$ is not self-adjoint.

**Formal counterexample**:
`Papers.arxiv_2402_15141.subsection7_1_nonselfadjoint_fz_counterexample`
(in `Papers/arxiv_2402_15141/OperatorAdjoint.lean`). On $H = \mathbb{R}^2$
(`EuclideanSpace ℝ (Fin 2)`) with $\mathcal{T}_0 = I$, $\mathcal{T}_\theta = 0$, non-symmetric
Jacobian $f_z(x_0, x_1) = (x_1, 0)$, sensitivity $z_\theta = (1, 1)$, forcing
$f_\theta = (I - f_z)z_\theta = (0, 1)$, and loss gradient $L_z = (1, 0)$, the true directional
loss gradient is $\langle L_z, z_\theta \rangle = 1$, whereas the literal equation
$(I - f_z)\lambda_{\mathrm{lit}} = L_z$ gives $\lambda_{\mathrm{lit}} = (1, 0)$ and
$\langle \lambda_{\mathrm{lit}}, f_\theta \rangle = 0 \ne 1$.

**Adjusted formulation**: Use the adjoint Jacobian $f_z^*$ in the adjoint equation
$(\mathcal{T}^* - f_z^*)\lambda = L_z$
(`Papers.arxiv_2402_15141.subsection7_1_operator_adjoint_gradient`,
`Papers.arxiv_2402_15141.subsection7_1_operator_adjoint_gradient_hilbert`), which recovers the
exact gradient $1$ on the counterexample above. The literal formula holds under the additional
assumption that $f_z$ is self-adjoint
(`Papers.arxiv_2402_15141.subsection7_1_operator_adjoint_gradient_selfAdjoint_fz`).

## Source & Attribution

- **Title**: *A note on the adjoint method for neural ordinary differential equation network*
- **Author(s)**: Pipi Hu
- **Copyright**: Copyright © 2024 Pipi Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15141 (`arXiv:2402.15141v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a Lean 4 formalization of the compiled mathematical content of Pipi Hu,
*"A note on the adjoint method for neural ordinary differential equation network"*
(`arXiv:2402.15141v1`, `main.tex`). All definitions, lemmas,
propositions, derivations, counterexamples, and repairs are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero `sorry`s.

Two mathematical discrepancies in the source preprint (Section 6 Equation (49) and Subsection 7.1
Equations (56)–(59)) are documented with compiling Lean 4 counterexamples and adjusted formulations in
[Formalization Notes](#formalization-notes). Sections 8 (Conclusion) and 9 (Acknowledgement) of `main.tex` are
prose-only.

## Module Structure

All declarations live in `namespace Papers.arxiv_2402_15141` and are re-exported by
[`Papers/arxiv_2402_15141.lean`](Papers/arxiv_2402_15141/):

- [`AdjointProof.lean`](Papers/arxiv_2402_15141/AdjointProof.lean): Section 2 problem setup (`terminalCost`,
  `lagrangeCost`, `lagrangeCostConst`, `adjointRhs`, `adjointGradCLM`), Proposition 1
  (`proposition_adjoint_method`, `proposition_adjoint_method_of_ode`,
  `hasFDerivAt_terminalCost_of_adjoint_ode`), and Section 3 variational perturbation proof
  including Lemma 1 (`lemma_eta_variational_ode`, `lemma_eta_initial_zero`,
  `lemma_eta_from_integral_ode`) and integration-by-parts variation cancellation.
- [`FlowMultiplier.lean`](Papers/arxiv_2402_15141/FlowMultiplier.lean): Section 3 linear-system duality
  (`hasDerivAt_adjoint_homogeneous_pairing`, `adjoint_homogeneous_pairing_const`,
  `adjoint_homogeneous_pairing_const_within`), Lemma 2 (`flowTerminalMultiplier`,
  `flowTerminalMultiplier_chain_rule`, `flowTerminalMultiplier_sub_eq`,
  `lemma_a_eq_flowTerminalMultiplier`, `hasDerivWithinAt_flowTerminalMultiplier`) using
  `ODE.nonautFlow`, Section 4 direct partial differentiation derivation (`lagrangeCostByParts`,
  `lagrangeCost_eq_lagrangeCostByParts`, `section4_direct_gradient_decomposition`,
  `section4_direct_gradient_of_adjoint`, `section4_direct_gradient_of_ode`), and concrete
  non-vacuity instantiations of Proposition 1 and Lemma 2.
- [`MultiLabel.lean`](Papers/arxiv_2402_15141/MultiLabel.lean): Section 5 multi-label loss setup (`multiLabelCost`,
  `multiLabelLagrangeCost`, `multiLabelAdjointAfter`, `multiLabelAdjointGradCLM`) and piecewise
  jump-adjoint gradient theorems (`section5_multiLabel_adjoint_gradient`,
  `section5_multiLabel_adjoint_gradient_of_ode`, `hasFDerivAt_multiLabelCost_of_adjoint_ode`).
- [`MultiLabelCumulative.lean`](Papers/arxiv_2402_15141/MultiLabelCumulative.lean): Section 6 repaired branch-indexed
  cumulative multi-interval adjoint theorem (`multiLabelCumulativeLagrangeCost`,
  `multiLabelCumulativeAdjointGradCLM`, `section6_cumulative_adjoint_gradient_of_ode`,
  `hasFDerivAt_multiLabelCost_of_cumulative_adjoint_ode`), superposition equivalence with Section 5
  (`section5_eq_section6_grad_of_ode`), algebraic Fubini triangular-sum identity
  (`sum_cumulative_intervalIntegral_eq_weighted_sum`), counterexample to the unindexed
  piecewise-reset formula (`section6_piecewise_reset_weighted_grad_counterexample`), and joint
  non-vacuity witness (`section5_and_section6_instantiation_nonvacuous`).
- [`OperatorAdjoint.lean`](Papers/arxiv_2402_15141/OperatorAdjoint.lean): Subsection 7.1 general operator adjoint
  derivation on a real inner product space (`hasFDerivAt_loss_inner`,
  `operator_constraint_linearized_eq`, `subsection7_1_operator_adjoint_gradient`,
  `subsection7_1_operator_adjoint_gradient_hilbert`,
  `subsection7_1_operator_adjoint_gradient_selfAdjoint_fz`, and
  `subsection7_1_nonselfadjoint_fz_counterexample`) and Subsection 7.2 continuous differential
  operator adjoint for multi-label neural ODEs (`diffConstraintOp`, `diffAdjointOp`,
  `diffAdjointOp_eq_zero_iff_adjointRhs`, `sum_integral_diffConstraintOp_by_parts`,
  `subsection7_2_operator_adjoint_gradient`, `hasFDerivAt_multiLabel_of_operator_adjoint`, and
  `hasDerivAt_operatorAdjoint_quadrature` for Abstract Result 1).
- [`DiscreteOperatorAdjoint.lean`](Papers/arxiv_2402_15141/DiscreteOperatorAdjoint.lean): Subsection 7.3 discrete shift
  and difference operators (`discreteShift`, `discreteDiffOp`, `discreteAdjointOp`), Remark 1
  explicit boundary residuals (`discreteShiftBoundaryResidual`, `discreteDiffBoundaryResidual`,
  `sum_discreteDiffOp_eq_sum_discreteAdjointOp_add_boundary`,
  `discreteDiffBoundaryResidual_eq_zero_of_zero_boundary`,
  `discreteDiffBoundaryResidual_eq_zero_of_adjoint_support`), Kronecker-delta multi-label impulse
  and discrete adjoint gradient theorem (`discreteLabelImpulse`,
  `subsection7_3_discrete_adjoint_gradient`, `subsection7_3_matched_scheme_nonvacuous`), and
  Subsection 7.4 exact gap decomposition, if-and-only-if equivalence between discrete adjoint and
  direct backpropagation, and scheme-mismatch witness (`subsection7_4_adjoint_backprop_gap`,
  `subsection7_4_adjoint_eq_backprop_iff`, `subsection7_4_adjoint_eq_backprop_iff_nonvacuous`,
  `subsection7_4_mismatched_scheme_gap_witness` for Abstract Results 2 and 3).

## Source Correspondence

| Source section / statement | Formalization declaration(s) |
|:--- |:--- |
| Abstract Result 1 (`main.tex:50, 68`) | `hasDerivAt_operatorAdjoint_quadrature` |
| Abstract Result 2 (`main.tex:50`) | `subsection7_4_mismatched_scheme_gap_witness` |
| Abstract Result 3 (`main.tex:50`) | `subsection7_4_adjoint_eq_backprop_iff` |
| Section 2, Proposition 1 (`main.tex:93-102`) | `proposition_adjoint_method`, `proposition_adjoint_method_of_ode`, `hasFDerivAt_terminalCost_of_adjoint_ode` |
| Section 3, Lemma 1 (`\label{lemma.eta}`, `main.tex:134-154`) | `lemma_eta_variational_ode`, `hasDerivAt_ode_rhs_perturbation`, `lemma_eta_initial_zero`, `lemma_eta_from_integral_ode` |
| Section 3, Linear system duality (`main.tex:215-225`) | `hasDerivAt_adjoint_homogeneous_pairing`, `adjoint_homogeneous_pairing_const`, `adjoint_homogeneous_pairing_const_within` |
| Section 3, Lemma 2 (`\label{lemma.a}`, `main.tex:229-280`) | `flowTerminalMultiplier`, `flowTerminalMultiplier_chain_rule`, `flowTerminalMultiplier_sub_eq`, `lemma_a_eq_flowTerminalMultiplier`, `hasDerivWithinAt_flowTerminalMultiplier` |
| Section 4, Direct proof (`main.tex:283-309`) | `lagrangeCostByParts`, `lagrangeCost_eq_lagrangeCostByParts`, `section4_direct_gradient_decomposition`, `section4_direct_gradient_of_adjoint`, `section4_direct_gradient_of_ode` |
| Section 5, Multi-label jump adjoint (`main.tex:310-392`) | `section5_multiLabel_adjoint_gradient`, `section5_multiLabel_adjoint_gradient_of_ode`, `hasFDerivAt_multiLabelCost_of_adjoint_ode` |
| Section 6, Cumulative multi-label form (`main.tex:394-449`) | `section6_cumulative_adjoint_gradient_of_ode`, `section5_eq_section6_grad_of_ode`, `sum_cumulative_intervalIntegral_eq_weighted_sum`, `section6_piecewise_reset_weighted_grad_counterexample` (see `## Formalization Notes`) |
| Subsection 7.1, General operator adjoint (`main.tex:456-512`) | `subsection7_1_operator_adjoint_gradient`, `subsection7_1_operator_adjoint_gradient_hilbert`, `subsection7_1_operator_adjoint_gradient_selfAdjoint_fz`, `subsection7_1_nonselfadjoint_fz_counterexample` (see `## Formalization Notes`) |
| Subsection 7.2, Continuous differential operator (`main.tex:513-578`) | `diffConstraintOp`, `diffAdjointOp`, `subsection7_2_operator_adjoint_gradient`, `hasFDerivAt_multiLabel_of_operator_adjoint` |
| Subsection 7.3, Remark 1 & discrete adjoint (`main.tex:580-636`) | `discreteShift`, `discreteDiffOp`, `discreteAdjointOp`, `discreteDiffBoundaryResidual`, `subsection7_3_discrete_adjoint_gradient` |
| Subsection 7.4, Scheme-mismatch gap (`main.tex:637-650`) | `subsection7_4_adjoint_backprop_gap`, `subsection7_4_adjoint_eq_backprop_iff`, `subsection7_4_mismatched_scheme_gap_witness` |
