# Equations of Motion for General Nonholonomic Systems from the d'Alembert Principle via an Algebraic Method (`arXiv:2405.13029v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four formula misprints in the compiled LaTeX source of Federico Talamucci, *Equations of motion for general nonholonomic systems from the d'Alembert principle via an algebraic method* (`arXiv:2405.13029v1`, `main.tex`), together with their mathematical repairs and compiling counterexamples in [`Papers/arxiv_2405_13029/ExamplesAndErrata.lean`](Papers/arxiv_2405_13029/ExamplesAndErrata.lean).

### 1. Explicit time-derivative term in the induced velocity, Eq. (21) (`main.tex:436`)

- **Compiled source statement**: In Section 2.4, Eq. (21), the physical velocity induced by a rheonomic coordinate transformation $\mathbf{r}(\mathbf{q}, t)$ is printed as
  $$\dot{\mathbf{r}}(\mathbf{q}, \dot{\mathbf{q}}, t) = \sum_{j=1}^n \frac{\partial \mathbf{r}}{\partial q_j} \dot{q}_j + \frac{\partial \mathbf{r}}{\partial q_j}.$$
- **Note**: The second term repeats $\partial \mathbf{r} / \partial q_j$ instead of the explicit partial time derivative $\partial \mathbf{r} / \partial t$.
- **Counterexample and formalization**: In `Papers/arxiv_2405_13029/ExamplesAndErrata.lean` (`erratum1_printed_rq_counterexample`), for $n = m = 1$ and $r(q, t) = 2q_0 + 5t$ at $q_0 = 0, \dot{q}_0 = 0, t = 0$, the literal printed expression evaluates to $2 \cdot 0 + 2 = 2$, whereas the chain rule gives $\frac{d}{dt} r(q(t), t) = 5$. The formalization defines `inducedVel` using `coordTimeDeriv r q t` ($\partial \mathbf{r} / \partial t$) and proves the chain rule `hasDerivAt_comp_trajectory` in [`Papers/arxiv_2405_13029/LagrangianCoordinates.lean`](Papers/arxiv_2405_13029/LagrangianCoordinates.lean).

### 2. Variation difference in Eq. (30) (`main.tex:561`)

- **Compiled source statement**: In Section 2.4, Eq. (30), the generalized-coordinate non-commutation relation is printed as
  $$\delta \dot{q}_j - \frac{d}{dt}\frac{d q_j}{dt} = \sum_{h=1}^n \omega_{j,h}\delta q_h.$$
- **Note**: The second term on the left-hand side prints $\frac{d}{dt}\frac{d q_j}{dt} = \ddot{q}_j$ instead of $\frac{d}{dt}(\delta q_j)$.
- **Counterexample and formalization**: In `Papers/arxiv_2405_13029/ExamplesAndErrata.lean` (`erratum2_printed_omega_counterexample`), for $n = 1$, $q_0(t) = t^2$, $\delta q_0(t) = 0$, $\delta \dot{q}_0 = 0$, and $\Omega = 0$, the literal printed left-hand side gives $0 - 2 = -2 \neq 0$, whereas $\delta \dot{q}_0 - \frac{d}{dt}(\delta q_0) = 0$. The formalization uses `δqdot j - dδq j` throughout `noncomm_matrix_relation_womega` and `transpositional_relation_constraint_lagrangian_omega`.

### 3. Contracted multiplier sum in Eq. (33) (`main.tex:605`)

- **Compiled source statement**: In Section 2.4, Eq. (33), the residual term $y_j$ is printed without an outer sum over $j$ and without the Lagrange multipliers $\mu_\nu$:
  $$y_j \delta q_j = \frac{d}{dt}\sum_{\nu=1}^\kappa \gamma_{\nu,j}\delta q_j.$$
- **Note**: Because $y_j$ is defined from the scalar identity $\sum_{j=1}^n y_j \delta q_j = \frac{d}{dt}\sum_{\nu=1}^\kappa \sum_{j=1}^n \mu_\nu \gamma_{\nu,j} \delta q_j$, the un-summed single-index identity without $\mu_\nu$ does not hold even for constant multipliers $\mu_\nu \equiv 1$ and $\gamma_{\nu,j} = \alpha_{\nu,j}$ when $\sum_{j=1}^n \gamma_{\nu,j} \delta q_j = 0$ holds only after summing over $j$.
- **Counterexample and formalization**: In `Papers/arxiv_2405_13029/ExamplesAndErrata.lean` (`erratum3_printed_yj_counterexample`), for $\kappa = 1, n = 2$, $\gamma = [1, 1]$, $\mu_0(t) = 1$, and Četaev-admissible variation $\delta q(t) = (t, -t)$, the contracted sum vanishes identically while the single-index right-hand side $\frac{d}{dt}(\gamma_{0,0}\delta q_0(t)) = 1 \neq 0$. The formalization uses the full contracted sum in `caseB_lagrangian_equations` and `caseB_lagrangian_y_zero_of_alpha_eq_gamma`.

### 4. Ignorable-coordinate consistency formula (`main.tex:1007–1008`)

- **Compiled source statement**: In Section 4, when $q_j$ is ignorable in $\mathcal{L}$, $F^{(j)}_{NP} = 0$, and $\partial g_\nu / \partial \dot{q}_j = 0$ for all $\nu$, the consistency condition from Eq. (59) is printed as
  $$\bar{p}_j = \sum_{h=1}^n \left(g_\nu - \sum_{h=1}^\kappa \frac{\partial g_\nu}{\partial \dot{q}_h}\omega_{h,j}\right).$$
- **Note**: Substituting $\mathcal{D}^{(q_j)}\mathcal{L} = 0$, $F^{(j)}_{NP} = 0$, and $\partial g_\nu / \partial \dot{q}_j = 0$ into Eq. (59) yields $0 = -\sum_{\nu=1}^\kappa \mu_\nu \mathcal{D}_1^{(q_j)} g_\nu$, whereas the printed formula equates the constant momentum $\bar{p}_j$ to an un-summed expression in $g_\nu$ rather than $\mathcal{D}_1^{(q_j)} g_\nu$.
- **Counterexample and formalization**: In `Papers/arxiv_2405_13029/ExamplesAndErrata.lean` (`erratum4_printed_ignorable_counterexample`), for $\kappa = 1, n = 1$, $\bar{p}_0 = 1$, $g_0 = 2$, $\partial g_0 / \partial \dot{q}_0 = 0$, $\mu_0 = 0$, and $\Omega = 0$, the literal printed equation evaluates to $1 = 2$, whereas the amended identity $0 = -\sum_{\nu=1}^\kappa \mu_\nu \mathcal{D}_1^{(q_j)} g_\nu$ holds (`ignorable_coord_caseB2_consistency`).

## Source & Attribution

- **Title**: *Equations of motion for general nonholonomic systems from the d'Alembert principle via an algebraic method*
- **Author(s)**: Federico Talamucci
- **Copyright**: Copyright © 2024 Federico Talamucci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.13029 (`arXiv:2405.13029v1`); arXiv physics.class-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, algebraic and differential identities, propositions, and corollaries of Federico Talamucci's `arXiv:2405.13029v1` (`main.tex`), placed entirely inside `namespace Papers.arxiv_2405_13029` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

Four minor formula misprints identified in the compiled preprint (`main.tex:436`, `main.tex:561`, `main.tex:605`, and `main.tex:1007–1008`) are documented with concrete counterexamples and verified repairs in `## Formalization Notes` and [`Papers/arxiv_2405_13029/ExamplesAndErrata.lean`](Papers/arxiv_2405_13029/ExamplesAndErrata.lean).

## Module Map

- [`Papers/arxiv_2405_13029.lean`](Papers/arxiv_2405_13029/): Public umbrella exporting all five formalization modules.
- [`Papers/arxiv_2405_13029/LinearAlgebra.lean`](Papers/arxiv_2405_13029/LinearAlgebra.lean): Sections 2.1–2.3 (`main.tex:209–427`) — linear-algebraic formulation of the d'Alembert principle, dimension of the virtual displacement subspace (`dim W = m - κ`), Case `(A)` (commuting variations) and Case `(B)` (non-commuting variations), Proposition 1 (Section 2.3), Proposition 2 (Section 2.3, Eqs. (19)–(20)), and Corollary 1 (`cor1_commutation_implies_zero2`, `cor1_converse_false`).
- [`Papers/arxiv_2405_13029/TranspositionalCalculus.lean`](Papers/arxiv_2405_13029/TranspositionalCalculus.lean): Sections 2.2, 2.4, 3 (`main.tex:295–386, 617–700, 792–825`) — Leibniz expansion for Case `(B)`, general and constraint-specific transpositional relations in physical and generalized coordinates (Eqs. (15), (18), (34), (40), (50)–(51)), and Lagrangian derivative operators `𝒟^{(r)}` and `𝒟^{(q_j)}`.
- [`Papers/arxiv_2405_13029/LagrangianCoordinates.lean`](Papers/arxiv_2405_13029/LagrangianCoordinates.lean): Section 2.4 (`main.tex:429–642`) — generalized coordinate maps `r(q, t)`, spatial Jacobian `∂r/∂q`, explicit time derivative `∂r/∂t`, induced velocity Eq. (21), virtual variations Eqs. (22)–(23), symmetry of mixed second derivatives along trajectories for `C²` maps, Property 1 (Section 2.4, Eq. (28)), matrix transformation Eq. (31), and generalized equations Eqs. (27) and (32).
- [`Papers/arxiv_2405_13029/NonholonomicApplications.lean`](Papers/arxiv_2405_13029/NonholonomicApplications.lean): Sections 3–4 (`main.tex:643–1011`) — nonlinear nonholonomic constraints `Ψ_ν(r, ṙ, t) = 0`, coordinate pullbacks `g_ν(q, q̇, t) = 0`, Četaev variations `δ^{(c)}` vs. vakonomic variations `δ^{(v)}`, chain rules Eq. (45), coordinate invariance Eq. (44), Proposition 3 (Section 3.1), Proposition 4 (Section 3.1, Eqs. (52)–(53)), and Section 4 comparisons (Eqs. (54), (56)–(62), and ignorable coordinates).
- [`Papers/arxiv_2405_13029/ExamplesAndErrata.lean`](Papers/arxiv_2405_13029/ExamplesAndErrata.lean): Non-degenerate intended-domain witness (`chaplyginSleighSystem_joint_satisfiability` on `ℝ³` with `N = 1, m = 3, κ = 1`) and compiling counterexamples for the four formalization notes in `arXiv:2405.13029v1`.

## Source-to-Lean Correspondence

| Compiled Source (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2405_13029`) |
|:--- |:--- |
| Virtual subspace `W` and `dim W = m - κ` (Section 2.2, `253–274`) | `virtualSubspace`, `mem_virtualSubspace_iff`, `finrank_virtualSubspace` |
| Case `(A)`: Eqs. (5)–(6) ↔ Eq. (8) (Section 2.2, `270–281`) | `dAlembert_caseA_iff`, `dAlembert_caseA_unique_multipliers` |
| Case `(B)`: Eqs. (10), (12) → Eqs. (13)–(14) (Section 2.2, `284–337`) | `dAlembert_caseB_iff`, `caseB_reduce_to_caseA_when_C_zero`, `caseB_leibniz_expansion`, `caseB_eq2_from_wdr` |
| General transpositional relations, Eqs. (15), (18) (Sections 2.2–2.3, `344–386`) | `transpositional_relation_cartesian`, `transpgen1_of_simultaneous` |
| Proposition 1 (Section 2.3; including Eq. (17), `364–398`) | `prop1_y1_zero_valid`, `prop1_existence_rho`, `prop1_eq1_eq2_equiv` |
| Proposition 2 (Section 2.3; Eqs. (19)–(20), `400–421`) | `prop2_zero1_iff_zero2` |
| Corollary 1 & non-converse (Section 2.3, `423–426`) | `cor1_commutation_implies_zero2`, `cor1_converse_false` |
| Generalized coordinates, Eqs. (21)–(23) (Section 2.4, `434–464`) | `coordJac`, `coordTimeDeriv`, `inducedVel`, `virtualDispCartesian`, `virtualVelVarCartesian`, `partial_inducedVel_qdot_eq_coordJac` |
| Property 1 (Section 2.4; Eq. (28), `533–555`) | `deriv_coordJac_eq_partial_inducedVel`, `delta_vel_sub_deriv_disp_eq`, `property1_commutation_iff_lagrangian` |
| Matrix relation, Eq. (31) (Section 2.4, `558–572`) | `noncomm_matrix_relation_womega` |
| Generalized equations, Eqs. (27), (32)–(33), (35) (Section 2.4, `489–641`) | `alphaCoeff`, `betaCoeff`, `gammaCoeff`, `alpha_full_rank_of_invertible_jac`, `caseA_lagrangian_equations`, `beta_sub_deriv_gamma_cancellation`, `caseB_lagrangian_equations`, `caseB_lagrangian_y_zero_of_alpha_eq_gamma` |
| Pullback constraints, variations, and gradient relations, Eqs. (42)–(45) (Section 3.1, `648–753`) | `cetaevVariationCartesian`, `vakonomicVariationCartesian`, `cetaevVariationCoord`, `vakonomicVariationCoord`, `pullbackConstraint`, `pullback_partial_q`, `pullback_partial_qdot`, `variation_coordinate_invariance`, `pullback_vel_jacobian_full_rank` |
| Proposition 3 (Section 3.1, `777–807`) | `prop3_cetaev_equations`, `prop3_vakonomic_equations`, `prop3_equivalence_when_both_hold` |
| Proposition 4 (Section 3.1; Eqs. (52)–(53), `830–842`) | `prop4_zero1lagr_iff_zero2lagr` |
| Section 4 vakonomic/Četaev comparisons & ignorable coordinates, Eqs. (54)–(62) (`861–1010`) | `linear_kinematic_cetaev_iff`, `caseB1_classical_vakonomic_eq`, `modifiedLagrangianDerivCoord`, `eqsb2_iff_eqsb2d1`, `eqs_right_iff_dj`, `caseB2_reconciliation_with_cetaev`, `d10_does_not_imply_componentwise_zero`, `ignorable_coord_cetaev_momentum`, `ignorable_coord_caseB2_consistency` |
