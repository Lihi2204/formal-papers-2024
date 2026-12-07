# A Systematic LMI Approach to Design Multivariable Sliding Mode Controllers (`arXiv:2411.10592v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, lemmas, propositions, theorems, and benchmark polytopic models in:

> Pedro Henrique Silva Coutinho, Iury Bessa, Victor Hugo Pereira Rodrigues, Tiago Roux Oliveira,
> *A Systematic LMI Approach to Design Multivariable Sliding Mode Controllers*,
> [`arXiv:2411.10592v2`](https://arxiv.org/abs/2411.10592).

## Scope

This formalization covers all mathematical definitions, stability theorems, reaching-time optimization conditions, and polytopic benchmark system constructions in the paper under standard Lean axioms (zero custom `axiom` or `megatheorem` declarations):

- **Section 1 & Problem 1 (Uncertain Polytopic Plant & Sliding Mode Control Formulation)**:
  - Unit simplex `unitSimplex` (`\Lambda`), polytopic matrix set `polytopicSet` (`\mathcal{B}`), convexity, compactness, and convex-hull characterization.
  - Componentwise signum VSC law `vscLaw`, closed-loop Filippov differential inclusion `vscClosedLoopField` (`\dot{\sigma} \in \mathcal{B} K \operatorname{sgn}(\sigma)`), Marchaud regularity, and global Carathéodory/Filippov solution existence (`exists_isVSCSolution`).
- **Section 2, Definition 1 & Theorem 1 (VSC Stability, Equivalent Control & Reaching-Time Optimization)**:
  - Square-root state transformation `vscSqrtCoord` ($x_i = \sqrt{|\sigma_i|}$), diagonal scaling `vscDiagScale`, extended equivalent control `extendedEquivControl` (Definition 1) and its interval integrability and almost-everywhere inclusion in $[-1, 1]^n$, and the Persidskii-type Lyapunov function `persidskiiLyapunov` ($V(\sigma) = x^\top P x$).
  - VSC synthesis LMI block `vscSynthesisBlock`, algebraic Lyapunov inequality across the polytope (`lyapunov_ineq_polytope_of_vscSynthesisBlock`), almost-everywhere dissipation $\dot{V} \le -\lambda_{\min}(Q)$, explicit reaching-time bound $t_r \le 2 V(\sigma(0)) / \lambda_{\min}(Q)$ (`vsc_reaching_time_bound_of_lyapunov_ineq`), and global finite-time and asymptotic stability (`vsc_isGloballyFiniteTimeStable_of_lmi`, `vsc_isGloballyAsymptoticallyStable_of_lmi`, Theorem 1).
  - Reaching-time and initial-condition LMI constraints `vscMaximizeQBlock`, `vscMaximizeV0Block`, sublevel containment `vscBallSigmaSet_subset_vscOmegaSet_of_vscMaximizeV0Block`, guaranteed reaching time $T_{\mathrm{vsc}} = 2\rho_{\mathrm{vsc}}$ (`vsc_guaranteed_reaching_time_of_ball`), and joint convexity of the VSC design SDP (`convex_vscFeasibleSet`).
- **Section 3 & Theorem 2 (UVC Stability & Reaching-Time Optimization)**:
  - Unit vector control law `uvcLaw`, set-valued unit-sphere extension `unitVectorFilippov`, closed-loop Filippov differential inclusion `uvcClosedLoopField`, and global solution existence (`exists_isUVCSolution`).
  - Normalized state transformation `uvcCoord` ($u = \sigma / \sqrt{\|\sigma\|_2}$), orthogonal radial projection `projMatrix` ($\Pi_\sigma = I - \sigma \sigma^\top / \|\sigma\|_2^2$), and UVC Lyapunov function `uvcLyapunov` ($U(\sigma) = u^\top P u$).
  - UVC synthesis LMI block `uvcSynthesisBlock`, Schur complement reduction (`uvc_riccati_polytope_of_uvcSynthesisBlock`), radial-projection matrix Young inequality (`uvc_projection_young_ineq`), strict state-dependent dissipation (`uvc_dissipation_matrix_posDef`), reaching-time bound $t_r \le U(\sigma(0)) / \lambda_{\min}(Q)$ (`uvc_reaching_time_bound_of_lmi`), and global finite-time and asymptotic stability (`uvc_isGloballyFiniteTimeStable_of_lmi`, `uvc_isGloballyAsymptoticallyStable_of_lmi`, Theorem 2).
  - Initial-condition LMI constraint `uvcMaximizeU0Block`, sublevel containment `uvcBallSigmaSet_subset_uvcOmegaSet_of_uvcMaximizeU0Block`, guaranteed reaching time $T_{\mathrm{uvc}} = \rho_{\mathrm{uvc}}$ (`uvc_guaranteed_reaching_time_of_ball`), and joint convexity of the UVC design SDP (`convex_uvcFeasibleSet`).
- **Section 4 (Numerical Benchmark Systems)**:
  - Exact polytopic vertex enclosures for the planar robotics visual servo system (`visualServoMatrix_mem_polytopicSet`, Example 1) and the four-thruster over-actuated underwater ROV system (`rovInputMatrix_mem_polytopicSet`, Example 2), together with explicit LMI feasibility and closed-loop stability witnesses for both VSC and UVC on both systems (`visualServo_vsc_feasible_and_stable`, `visualServo_uvc_feasible_and_stable`, `rov_vsc_feasible_and_stable`, `rov_uvc_feasible_and_stable`). Numerical SDP solver outputs and time-domain trajectory plots (`Figs. 1–4`) are numerical simulations outside theorem statements.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2411_10592.lean`](Papers/arxiv_2411_10592/) | Top-level umbrella re-exporting all submodules |
| [`Papers/arxiv_2411_10592/Defs.lean`](Papers/arxiv_2411_10592/Defs.lean) | Polytopic uncertainty, VSC/UVC Filippov inclusions, solution existence, state transforms, equivalent control, Lyapunov functions, sublevel sets, and AE dissipation engine |
| [`Papers/arxiv_2411_10592/VSCDesign.lean`](Papers/arxiv_2411_10592/VSCDesign.lean) | VSC synthesis LMI (Theorem 1), algebraic Lyapunov inequality, global finite-time/asymptotic stability, reaching-time LMIs, and VSC SDP convexity |
| [`Papers/arxiv_2411_10592/UVCDesign.lean`](Papers/arxiv_2411_10592/UVCDesign.lean) | UVC synthesis LMI (Theorem 2), Schur complement & projection Young inequality, global finite-time/asymptotic stability, initial-condition LMIs, and UVC SDP convexity |
| [`Papers/arxiv_2411_10592/Examples.lean`](Papers/arxiv_2411_10592/Examples.lean) | Example 1 (visual servo manipulator) and Example 2 (underwater ROV) polytopic models, exact vertex enclosures, and feasibility witnesses |
| `## Formalization Notes` | Record of formalization notes checked against `arXiv:2411.10592v2` |

## Source & Attribution

- **Title**: *A Systematic LMI Approach to Design Multivariable Sliding Mode Controllers*
- **Authors / Creators**: Pedro Henrique Silva Coutinho, Iury Bessa, Victor Hugo Pereira Rodrigues, Tiago Roux Oliveira
- **Copyright Notice**: Copyright © 2024 Pedro Henrique Silva Coutinho, Iury Bessa, Victor Hugo Pereira Rodrigues, Tiago Roux Oliveira
- **Source E-Print**: `arXiv:2411.10592v2` (<https://arxiv.org/abs/2411.10592>)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical license deed: <https://creativecommons.org/licenses/by/4.0/>; full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without warranties of any kind, express or implied, pursuant to Section 5 of the CC BY 4.0 Public License (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation & Modification Notice**: This repository directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from `arXiv:2411.10592v2`. All mathematical definitions, lemmas, theorems, and proofs were translated and formalized in Lean 4 on top of Mathlib, TauCeti, and PaperLib.
- **Non-Endorsement Notice**: No endorsement of this Lean 4 formalization or its authors by the original paper authors or licensors is implied.
