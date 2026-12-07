# From Sontag's to Cardano-Lyapunov Formula for Systems Not Affine in the Control: Convection-Enabled PDE Stabilization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **Mohamed Camil Belhadjoudja, Miroslav Krstić, Mohamed Maghenem, and Emmanuel Witrant**, *"From Sontag's to Cardano-Lyapunov Formula for Systems Not Affine in the Control: Convection-Enabled PDE Stabilization"* (`arXiv:2403.18071v1`).

## Formalization Notes

### 1. Missing Factor of 2 in the Expanded Flow-Convection Discriminant (Section II-B, Eq. (32))

- **Source location**: `arXiv:2403.18071v1` (`ACC-paper-V2.tex`, lines 355–360, Section II-B, Eq. (32)).
- **Source statement**: With $q = -\frac{3}{2}\bigl(\alpha(V) + |\phi|\bigr) - \frac{2\sqrt{3}}{9}|\beta|^{3/2}$ (Eq. (31)), where $\phi = \int_0^1 (u R(u) - \epsilon u_x^2)\,dx$ and $\beta = \frac{3\epsilon}{2} u_x(0)$, the expansion of $\Delta = q^2 / 4 + \beta^3 / 27$ on lines 356–359 writes
  $$\Delta = \frac{1}{4}\left(\frac{9}{4}\bigl(\alpha(V) + |\phi|\bigr)^2 + \frac{\sqrt{3}}{3}\bigl(\alpha(V) + |\phi|\bigr)|\beta|^{3/2} + \frac{4}{27}|\beta|^3\right) + \frac{\beta^3}{27} \ge \frac{1}{27}\bigl(|\beta|^3 + \beta^3\bigr) \ge 0.$$
- **Mathematical note**: Expanding $(a + b)^2 = a^2 + 2ab + b^2$ with $a = \frac{3}{2}(\alpha(V) + |\phi|)$ and $b = \frac{2\sqrt{3}}{9}|\beta|^{3/2}$ gives cross term $2ab = 2 \cdot \frac{3}{2} \cdot \frac{2\sqrt{3}}{9}(\alpha(V) + |\phi|)|\beta|^{3/2} = \frac{2\sqrt{3}}{3}(\alpha(V) + |\phi|)|\beta|^{3/2}$ inside $\frac{1}{4}(\cdots)$, rather than $\frac{\sqrt{3}}{3}(\alpha(V) + |\phi|)|\beta|^{3/2}$ (which omits the binomial factor of $2$). Because $\alpha(V) + |\phi| \ge 0$ and $|\beta|^{3/2} \ge 0$, the downstream lower bound $\Delta \ge \frac{1}{27}(|\beta|^3 + \beta^3) \ge 0$ and all subsequent results in Section II-B and Theorem 1 remain completely valid.
- **Counterexample in Lean**: `Papers.arxiv_2403_18071.delta1compu_literal_counterexample` exhibits a stationary classical left-Dirichlet solution $u(x, t) = 1 - x$ ($v(t) = 1$) of $u_t = \frac{2}{3} u_{xx} + (u^2)_x + 2u$ ($\epsilon = 2/3 > 0$, continuous $R(s) = 2s$ with $R(0) = 0$, class-$\mathcal{K}$ gain $\alpha = \mathrm{id}$) for which the true discriminant radicand `Real.depressedCubicRadicand β q` exceeds the literal line-358 expression by $\frac{\sqrt{3}}{72} \ne 0$.
- **Amended statement in Lean**: `Papers.arxiv_2403_18071.depressedCubicRadicand_posFlow_eq` proves the exact identity with cross-term coefficient $\frac{2\sqrt{3}}{3}$, and `Papers.arxiv_2403_18071.depressedCubicRadicand_posFlow_ge` deduces the unchanged lower bound $\frac{|\beta|^3 + \beta^3}{27} \le \Delta$.

### 2. Boundary Derivative Evaluation Point Under Right Dirichlet Actuation (Section II-D, Remark 1)

- **Source location**: `arXiv:2403.18071v1` (`ACC-paper-V2.tex`, lines 480–490, Section II-D, Remark 1, Eq. (61) immediately following Eqs. (59)–(60)).
- **Source statement**: Differentiating $V(u) = \frac{1}{2}\int_0^1 u(x)^2\,dx$ along regular solutions of $u_t = \epsilon u_{xx} - u_x + R(u)$ (Eq. (55)) subject to right Dirichlet actuation $u(0) = 0, u(1) = v$ (Eqs. (59)–(60)), the displayed identity on lines 488–489 (Eq. (61)) writes
  $$\dot{V} = \int_0^1 u(x)R(u(x))\,dx - \epsilon \int_0^1 u_x(x)^2\,dx - \frac{1}{2}v^2 + \epsilon v u_x(0).$$
- **Mathematical note**: In the integration by parts of the diffusion term
  $$\epsilon \int_0^1 u(x) u_{xx}(x)\,dx = \epsilon \bigl[u(x) u_x(x)\bigr]_{x=0}^{x=1} - \epsilon \int_0^1 u_x(x)^2\,dx,$$
  the right Dirichlet boundary conditions $u(0) = 0$ and $u(1) = v$ vanish at $x = 0$ and evaluate to $+\epsilon v u_x(1)$ at the actuated boundary $x = 1$, rather than $+\epsilon v u_x(0)$. Writing $u_x(0)$ in line 489 is a minor boundary-index slip carried over from the left-Dirichlet formula (Eq. (23)).
- **Counterexample in Lean**: `Papers.arxiv_2403_18071.rightDirichletCounterexampleSol` (`u(x, t) = e^x - 1`) with $\epsilon = 1 > 0$, zero reaction $R(s) = 0$, and boundary control $v(t) = e - 1$ satisfies `IsRightDirichletCRDSolutionOn` on $[0, 1] \times \mathbb{R}$ (`Papers.arxiv_2403_18071.isRightDirichletCRDSolutionOn_rightDirichletCounterexampleSol`). Because the profile is stationary, $\dot{V}(t) = 0$, whereas the literal expression with $+\epsilon v u_x(0)$ evaluates to $-(e - 1)^2 \ne 0$ (`Papers.arxiv_2403_18071.rightDirichletCounterexample_disproves_ux0_formula`).
- **Amended statement in Lean**: Replacing $u_x(0)$ by $u_x(1)$ yields the exact identity
  $$\dot{V} = \int_0^1 u(x)R(u(x))\,dx - \epsilon \int_0^1 u_x(x)^2\,dx - \frac{1}{2}v^2 + \epsilon v u_x(1),$$
  formalized in `Papers.arxiv_2403_18071.hasDerivAt_l2Lyapunov_negCounter_rightDirichlet_eq` (together with its negative-Buckmaster counterpart `Papers.arxiv_2403_18071.hasDerivAt_l2Lyapunov_negBuckmaster_rightDirichlet_eq` and the corresponding closed-loop right-Dirichlet stabilization theorems `Papers.arxiv_2403_18071.rightDirichlet_negCounterFeedbackPos_l2Lyapunov_deriv_le_I3` and `Papers.arxiv_2403_18071.rightDirichlet_negBuckmasterFeedbackPos_l2Lyapunov_deriv_le_I3`).

## Source & Attribution

- **Title**: *From Sontag's to Cardano-Lyapunov Formula for Systems Not Affine in the Control: Convection-Enabled PDE Stabilization*
- **Author(s)**: Mohamed Camil Belhadjoudja, Miroslav Krstić, Mohamed Maghenem, Emmanuel Witrant
- **Copyright**: Copyright © 2024 Mohamed Camil Belhadjoudja, Miroslav Krstić, Mohamed Maghenem, Emmanuel Witrant (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18071 (`arXiv:2403.18071v1`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, universal feedback formulas, integration-by-parts identities, and closed-loop Lyapunov stabilization theorems from the compiled preprint `arXiv:2403.18071v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical shared `Mathlib` and `PaperLib` carriers (`Real.signedCbrt`, `Real.depressedCubicRadicand`, `Real.cardanoRoot`, `Dynamics.cardanoLyapunovQ`, `Dynamics.cardanoLyapunovKappa`, `ODE.IsClassK`, and `ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul`):

- **Universal feedback controllers beyond control-affine systems (Section I-B)**:
  - Depressed cubic (Eqs. (4), (9)), quadratic (Eq. (5)), and depressed quartic (Eq. (6)) control-Lyapunov actuation polynomials $\gamma(v, u)$ in the non-affine CLF inequality $\dot{V}(u) \le \phi(u) + \gamma(v, u)$ (Eq. (3)).
  - The **Cardano-Lyapunov universal formula** (Eq. (10)) for $\dot{V} \le \phi + \beta v \pm v^3$ (wrapping `Dynamics.cardanoLyapunovKappa` and `Real.cardanoRoot`), together with universal quadratic and biquadratic feedback controllers for $\dot{V} \le \phi + \beta v - v^2$ and $\dot{V} \le \phi + \beta v - v^4$: continuity, vanishing at the origin $(V, \beta, \phi) = (0, 0, 0)$, nonnegativity of the associated discriminants, and the universal class-$\mathcal{K}$ decay bound $\dot{V} \le -\alpha(V)$ (Eq. (8)).
  - Trajectory comparison and global exponential decay $V(t) \le V(0) e^{-c t}$ when $\alpha(V) = c V$ ($c > 0$), including the choice $\alpha(V) = V$.
- **One-dimensional convection-reaction-diffusion PDEs and $L^2(0, 1)$ Lyapunov calculus (Section I-C & Section II-A)**:
  - The scalar convection-reaction-diffusion PDE $u_t = \epsilon u_{xx} + C(u)_x + R(u)$ on $(0, 1)$ (Eq. (12)) with left Dirichlet boundary actuation $u(0) = v, u(1) = 0$ (Eqs. (13)–(14)) and right Dirichlet boundary actuation $u(0) = 0, u(1) = v$ (Eqs. (59)–(60)).
  - Flow convection $C(u)_x = \pm(u^2)_x$ (Eq. (15)), counter-convection $C(u)_x = u_x$ (Eq. (16)), Buckmaster convection $C(u)_x = (u^3)_x$ (Eq. (17)), and the $L^2(0, 1)$ Lyapunov functional $V(u) = \frac{1}{2}\int_0^1 u(x)^2\,dx$ (Eq. (18)).
  - Classical $C^{2,1}$ solution predicate `IsRegularCRDSolutionOn` with a proved Leibniz differentiation-under-the-integral-sign theorem (`hasDerivAt_l2Lyapunov_of_isRegularCRDSolutionOn`), spatial integration by parts for the diffusion and convection terms (Eqs. (21), (22)), and the change-of-variables reduction $s = u(x)$ (Eq. (23)).
- **Convection-enabled boundary stabilization and main theorem (Section I-D & Section II-B–II-D)**:
  - Explicit boundary controllers, discriminant bounds (including the repaired expansion of Eq. (32) and stationary counterexample `delta1compu_literal_counterexample`; see `## Formalization Notes`), and closed-loop decay $\dot{V} \le -\alpha(V)$ for positive and negative flow convection (Eqs. (25)–(38)), counter-convection (Eqs. (40)–(44)), and Buckmaster convection (Eqs. (47)–(53)).
  - **Theorem 1** (Section I-D, Eq. (20)): existence of a reaction-independent continuous universal feedback law vanishing at the origin and enforcing $\dot{V} \le -\alpha(V)$ across all four convective structures and all continuous reactions $R$ with $R(0) = 0$, together with the exponential $L^2$ decay corollary `exists_universal_crd_feedback_exp_decay` for linear gains $\alpha(V) = c V$ ($c > 0$).
- **Remark 1, Section III example, and global-in-time closed-loop witness**:
  - **Remark 1** (Section II-D; Eqs. (55), (57), (59)–(61)): failure of $V$ to be a CLF under left Dirichlet actuation for $-u_x$ and $-(u^3)_x$ (verified algebraically and on the concrete $C^2$ profile $g(x) = x^2 (1 - x)$), recovery of the CLF property under right Dirichlet actuation $u(0) = 0, u(1) = v$ with boundary slope $u_x(1)$ (see `## Formalization Notes` for the boundary evaluation point slip on line 489), and the stationary counterexample $u(x, t) = e^x - 1$.
  - **Section III example** (Eq. (19)): formalization of the superlinear reaction-convection-diffusion PDE $u_t = \epsilon u_{xx} - (u^2)_x + \lambda u^3$ with parameters $\epsilon = 0.0002$, $\lambda = 0.01$, $\alpha(V) = V$, and initial profile $u_0(x) = -300(\cos(10\pi x) - 1)$, together with global closed-loop exponential $L^2$ decay $V(u(\cdot, t)) \le V(u(\cdot, 0)) e^{-t}$.
  - **Global-in-time closed-loop witness**: `active_closedLoop_counterConvection_witness` exhibits an explicit classical solution $u(x, t) = e^{-t/4} e^{-x} \sin(\frac{3\pi}{4}(1 - x))$ on $[0, \infty)$ satisfying the unstable-reaction counter-convection PDE under the exact active universal feedback `counterFeedbackPos`, with strictly positive energy $V(t) > 0$, strictly positive control $v(t) > 0$, and $V(t) \le V(0) e^{-t/2}$ for all $t \ge 0$.
  - Following the paper's formulation (Theorem 1 and Remark 2), stabilization is proved along classical closed-loop solutions; the numerical Crank–Nicolson / multiquadric radial-basis-function Matlab simulation plots in Figure 1 are not re-executed inside Lean.

## Section-to-Module Mapping

| Paper section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section I-A, I-B (Eqs. (3)–(10)) | `Papers/arxiv_2403_18071/UniversalControllers.lean` | `cardanoLyapunovFeedbackPos`, `cardanoLyapunovFeedbackNeg`, `cardanoLyapunovFeedbackPos_clf_le`, `cardanoLyapunovFeedbackNeg_clf_le`, `quadraticUniversalFeedbackPos`, `quadraticUniversalFeedbackNeg`, `quarticUniversalFeedbackPos`, `quarticUniversalFeedbackNeg`, `le_mul_exp_of_hasDerivAt_le_neg_linear`, `le_mul_exp_of_hasDerivAt_le_neg_id` |
| Section I-C, II-A (Eqs. (12)–(18), (21)–(23)) | `Papers/arxiv_2403_18071/ConvectionReactionDiffusion.lean` | `l2Lyapunov`, `crdDriftFunctional`, `posFlowConvection`, `negFlowConvection`, `counterConvection`, `buckmasterConvection`, `convectiveBoundaryIntegral`, `crdResidual`, `IsRegularCRDSolutionOn`, `IsLeftDirichletCRDSolutionOn`, `IsRightDirichletCRDSolutionOn`, `hasDerivAt_l2Lyapunov_of_isRegularCRDSolutionOn`, `hasDerivAt_l2Lyapunov_eq_new1`, `hasDerivAt_l2Lyapunov_leftDirichlet_eq_dirichlet2`, `hasDerivAt_l2Lyapunov_leftDirichlet_eq_dirichlet3`, `hasDerivAt_l2Lyapunov_rightDirichlet_eq` |
| Section I-D (Theorem 1, Eq. (20)), II-B–II-D (Eqs. (25)–(38), (40)–(44), (47)–(53)) | `Papers/arxiv_2403_18071/BoundaryStabilization.lean` | `posFlowFeedback`, `depressedCubicRadicand_posFlow_eq`, `delta1compu_literal_counterexample`, `posFlowFeedback_l2Lyapunov_deriv_le_I3`, `negFlowFeedback`, `negFlowFeedback_l2Lyapunov_deriv_le_I3`, `counterFeedbackPos`, `counterFeedbackNeg`, `counterFeedbackPos_l2Lyapunov_deriv_le_I3`, `buckmasterFeedbackPos`, `buckmasterFeedbackNeg`, `buckmasterFeedbackPos_l2Lyapunov_deriv_le_I3`, `exists_universal_crd_feedback_theorem1`, `exists_universal_crd_feedback_exp_decay` |
| Remark 1 & Section III (Eqs. (55)–(61), (19)) | `Papers/arxiv_2403_18071/ExamplesAndRemark1.lean` | `leftDirichlet_clf_obstruction_profile_witness`, `hasDerivAt_l2Lyapunov_negCounter_rightDirichlet_eq`, `rightDirichlet_negCounterFeedbackPos_l2Lyapunov_deriv_le_I3`, `rightDirichletCounterexample_disproves_ux0_formula`, `blowUpInitialProfile`, `blowUp_closedLoop_l2Lyapunov_exp_decay`, `active_closedLoop_counterConvection_witness` |
| Paper umbrella | `Papers/arxiv_2403_18071.lean` | Re-exports all four modules above |
