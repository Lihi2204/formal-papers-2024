# Goal-Oriented Error Estimation and Adaptivity for Stochastic Collocation FEM (`arXiv:2406.05028`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Goal-Oriented Error Estimation and Adaptivity for Stochastic Collocation FEM*
- **Author(s)**: Alex Bespalov, Dirk Praetorius, Thomas Round, Andrey Savinov
- **Copyright**: Copyright © 2024 Alex Bespalov, Dirk Praetorius, Thomas Round, Andrey Savinov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.05028 (`arXiv:2406.05028v2`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the mathematical theory, algorithms, and benchmark problem formulations in `goascfem_revised.tex` (`arXiv:2406.05028`). All 14 Lean modules sit inside `namespace Papers.arxiv_2406_05028`, exported through [Papers/arxiv_2406_05028.lean](Papers/arxiv_2406_05028/), and every proof compiles under standard Lean axioms with zero `sorry`s.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** As observed in Remark 1 of the preprint, proving saturation for SC-FEM remains an open problem; primal and dual saturation (`SatisfiesSaturation`) are passed as explicit mathematical hypotheses in the reliability bounds, Theorem 4 (`thm_error_estimate`), and stopping-criterion guarantees (`stopping_linear_goal_error_lt`, `stopping_nonlinear_goal_error_lt`), and are jointly inhabited on non-degenerate domain witnesses (`exists_nontrivial_linearGoalError_le`, `exists_nontrivial_thm_error_estimate`).

## Formalization Notes

### 1. Bochner $L^2_\pi(\Gamma; X)$ Lift of Continuous Gâteaux Differentiability (`goascfem_revised.tex`, Section 5, lines 1331–1334)

- **Compiled source statement (`goascfem_revised.tex`, lines 1331–1334 and Section 2, line 523)**:
  Assuming $Q \in C^1(\mathbb{X}; \mathbb{R})$ (continuous Gâteaux differentiability of $Q$ with continuous derivative $Q' : \mathbb{X} \to \mathbb{X}^*$), the preprint states that $\mathscr{Q}(v) := \int_\Gamma Q(v(\cdot, \mathbf{y}))\,\mathrm{d}\pi(\mathbf{y})$ is well-defined on $\mathbb{V} = L^2_\pi(\Gamma; \mathbb{X})$ and inherits continuous Gâteaux differentiability with continuous derivative $\mathscr{Q}' : \mathbb{V} \to \mathbb{V}^*$.
- **Counterexample (`Papers.arxiv_2406_05028.exists_gateauxC1_not_lifted_on_L2` in [GateauxGoal.lean](Papers/arxiv_2406_05028/GateauxGoal.lean))**:
  Without growth bounds on $Q$ and $Q'$ compatible with $L^2_\pi(\Gamma; \mathbb{X})$, $\mathscr{Q}$ need not be finite on all of $\mathbb{V}$, and even at a point $v \in \mathbb{V}$ where $\mathbf{y} \mapsto Q(v(\mathbf{y}))$ is $\pi$-integrable, $\mathscr{Q}$ can fail to be Gâteaux differentiable on $\mathbb{V}$. Specifically, on any nonempty bounded open domain $D \subset \mathbb{R}^2$, taking $\Gamma = [-1, 1]$ ($M = 1$) with a discrete Borel probability measure $\pi$ supported on dyadic slices, a unit direction $\varphi \in H^1_0(D)$, and $Q(w) = \langle \varphi, w \rangle_{H^1_0(D)}^4$ (which is everywhere $C^1$ on $H^1_0(D)$), `exists_gateauxC1_not_lifted_on_L2` constructs $v \in L^2_\pi(\Gamma; H^1_0(D))$ such that $\mathbf{y} \mapsto Q(v(\mathbf{y})) \in L^1_\pi(\Gamma)$ while no continuous linear functional $G'_v \in \mathbb{V}^*$ gives the directional derivative of $\mathscr{Q}$ at $v$.
- **Repaired theorem (`Papers.arxiv_2406_05028.isGateauxC1_goalFunctional` in [GateauxGoal.lean](Papers/arxiv_2406_05028/GateauxGoal.lean))**:
  Under global Lipschitz continuity of $Q' : \mathbb{X} \to \mathbb{X}^*$ (matching the global Lipschitz inequality in Section 5.2, so $|Q(w)|$ grows at most quadratically and $\|Q'(w)\|_{\mathbb{X}^*}$ grows at most linearly), `integrable_goalFunctional_of_lipschitz` proves $Q \circ v \in L^1_\pi(\Gamma)$ for every $v \in \mathbb{V}$ and `isGateauxC1_goalFunctional` proves `IsGateauxC1 (goalFunctional π Q) (liftedGateauxDeriv π Q' hJ hLip)`. All nonlinear goal functionals in Section 6 (Setups 3 and 4) are continuous quadratic forms and satisfy this global Lipschitz condition.

### 2. Shape-Regularity and Ellipticity Factor in Refinement-Type Inequalities (`goascfem_revised.tex`, Section 4.2 line 1053; Section 5.3 line 1573)

- **Compiled source statement (`goascfem_revised.tex`, lines 1051–1064 and 1571–1588)**:
  The first inequalities in (32) (line 1053) and the corresponding nonlinear display in Section 5.3 (line 1573) write unscaled constant-$1$ bounds $(\mu_\ell + \tau_\ell)(\eta_\ell + \sigma_\ell) \le (\bar\mu_\ell + \bar\tau_\ell)(\bar\eta_\ell + \bar\sigma_\ell)$ and $(\mu_\ell + \tau_\ell)(\mu_\ell + \tau_\ell + \eta_\ell + \sigma_\ell) \le (\bar\mu_\ell + \bar\tau_\ell)^2 + (\bar\mu_\ell + \bar\tau_\ell)(\bar\eta_\ell + \bar\sigma_\ell)$, whereas (17) (line 792) and (27) (line 889) provide $\mu_\bullet \lesssim \bar\mu_\bullet$ and $\eta_\bullet \lesssim \bar\eta_\bullet$ with a hidden constant depending on two-level mesh regularity and $a_{\min}^{-1}$.
- **Counterexample (`Papers.arxiv_2406_05028.exists_counterexample_unscaled_refType` in [Algorithm.lean](Papers/arxiv_2406_05028/Algorithm.lean))**:
  On the unit square $D = (0, 1)^2$ with initial conforming triangulation `T_b = uniformSquareInitialMesh 2`, $M = 1$, $\Lambda = \{\mathbf{1}\}$, Clenshaw–Curtis nodes, a three-point Borel probability measure on $[-1, 1]$, a nonzero fine-mesh detail-space orthogonal element $\varphi_\perp \in \mathbb{X}(\widehat{\mathcal{T}}_b) \cap \mathbb{X}(\mathcal{T}_b)^\perp$, and nonconstant affine diffusion coefficient $a(x, y) = c + \frac{c}{2} y_0$ with $c := \frac{1}{2(\#\mathcal{N}_b^+ + 1)}$, `exists_counterexample_unscaled_refType` proves that $\tau_\bullet = \bar\tau_\bullet = \sigma_\bullet = \bar\sigma_\bullet = 0$ and $0 < \bar\mu_\bullet = \bar\eta_\bullet < \mu_\bullet = \eta_\bullet$, so both unscaled constant-$1$ inequalities fail strictly.
- **Repaired theorems (`Papers.arxiv_2406_05028.ParamEllipticProblem.linear_product_estimate_le_refType` and `Papers.arxiv_2406_05028.ParamEllipticProblem.nonlinear_product_estimate_le_refType` in [Algorithm.lean](Papers/arxiv_2406_05028/Algorithm.lean))**:
  Setting $C_{\mathrm{mesh}} := \max(\mathrm{twoLevelMeshConst}(\mathcal{T}_\bullet) / a_{\min},\, 1)$, both motivating chains hold with the explicit factor $C_{\mathrm{mesh}}^2$.

### 3. Numerical Experiments Scope (`goascfem_revised.tex`, Section 6, lines 1692–2151)

- All four benchmark problems (Setups 1–4), their planar Fourier random fields, uniform ellipticity bounds, Gâteaux differentiability/Lipschitz verifications, a posteriori error estimates, and SC-FEM evaluation formulas are formalized; empirical convergence plots and MATLAB runtime timings (Figures 1–4) are outside formal theorem scope.

## Module Architecture

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| `ProblemFormulation.lean` | §2 | `DirichletH10 D`, `ParamDomain M`, `CombinedSpace D π`, `ParamEllipticProblem`, samplewise and combined weak formulations, Lax–Milgram well-posedness, `energyNorm_equiv`, `goalFunctional`, `linearGoalFunctional`. |
| `SparseGrid.lean` | §3.2 | One-based monotone index sets, `margin`, `reducedMargin`, `IsNodeCountFun`, `lejaNodeCount`, `ccNodeCount`, `ccDoubleSeq`, `sparseGridOnCube`, `lagrangeBasisCont`, `scInterpCont`, `scInterpLp`, `finrank_scFESpace`. |
| `SpatialMeshNVB.lean` | §3.1 | Newest vertex bisection (NVB) reference triangle bisections, interior edge-midpoint geometry, and 2D mesh refinement primitives. |
| `SpatialMesh.lean` | §3.1 | `SimplicialMesh2D D`, conforming 2D simplicial triangulations, NVB transport, and conformity preservation. |
| `SpatialMeshRefine.lean` | §3.1 | NVB closure (`nvbRefineByEdges`), recursive bisection termination, and minimal conforming refinement bounds. |
| `SpatialMeshUniform.lean` | §3.1 | `uniformRefine`, `newInteriorVertices`, `nvbRefineByMidpoints`, `nvbRefineByMidpoints_coarsest`, `unitSquareOpens`, `uniformSquareInitialMesh`. |
| `SpatialDiscrete.lean` | §§3.1–3.2 | Conforming $P_1$ FE space `feSpace`, midpoint detail space `detailSpace`, direct sum `feSpace_uniformRefine_eq_sup` & `disjoint_feSpace_detailSpace`, `samplewiseGalerkin`, `enhancedSamplewiseGalerkin`, `scSolution`. |
| `TwoLevelIndicator.lean` | §3.3 | Generalized `samplewiseGalerkinOf`, `fineMidpointHat`, `localSpatialIndicator`, `spatialIndicator`, and shape-regular 2D two-level indicator reliability bounds (`twoLevelMeshConst`). |
| `GateauxGoal.lean` | §§4.1, 5.1, 5.2 | `IsGateauxC1`, `secantFunctional`, `liftedGateauxDeriv`, `isGateauxC1_goalFunctional`, `exists_gateauxC1_not_lifted_on_L2`, `SatisfiesGateauxLip`, `samplewiseNonlinearDual`, `combinedNonlinearDual`, `correctedGoal`, `abs_sub_correctedGoal_le`. |
| `BenchmarkProblems.lean` | §6 | `uniformParamMeasure`, `fourierAffineField`, `fourierExpField` with $\zeta(2)$-based uniform ellipticity, `lShapedOpens`, `setup2Opens`, and `setup1Problem`–`setup4SpatialGoal`. |
| `ErrorEstimation.lean` | §3.3 | `enhancedSCSolution`, `spatialEstimate` ($\mu_\bullet$), `paramEstimate` ($\tau_\bullet$), `SatisfiesSaturation`, `norm_sub_scSolution_le`, `paramIndicator` ($\widetilde\tau_{\bullet\nu}$), `cumulSpatialIndicator`, `cumulParamIndicator`, and joint non-vacuity witness. |
| `LinearGoal.lean` | §§4.1, 4.3 | `samplewiseLinearDual`, `combinedLinearDual`, `dualSCSolution`, $\eta_\bullet$, $\sigma_\bullet$, `linearGoalError_le`, $\mathscr{F}(z_\bullet^{\mathrm{SC}}) = \mathscr{Q}(u_\bullet^{\mathrm{SC}})$, $\widetilde{\mathscr{Q}} = 2\mathscr{Q} - \mathscr{B}$, affine/quadratic tensor factorization, quadrature collapse, and joint non-vacuity witness. |
| `Algorithm.lean` | §§4.2, 5.3 | `refTypeIndicator`, scaled motivating bounds, unscaled constant-$1$ counterexample (`exists_counterexample_unscaled_refType`), minimal-cardinality Dörfler selection, `markingAlg2`, `markingAlg3`, `AdaptiveState`, `adaptiveStepLinear`/`Nonlinear`, stopping guarantees, and strict-progress witness. |
| `NonlinearGoal.lean` | §§5.1–5.3, 6 | `nlDualRhs`, `samplewiseNonlinearGalerkin`, `dualNonlinearSCSolution`, $\eta_\bullet$/$\sigma_\bullet$ bounds, Theorem 4 (`thm_error_estimate`), Remark 5 specializations, $\mathscr{F}(z_\bullet^{\mathrm{SC}}) \ne \mathscr{Q}(u_\bullet^{\mathrm{SC}})$ witness, Setups 1–4 end-to-end theorems, and joint non-vacuity witness. |
