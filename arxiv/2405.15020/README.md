# AdjointDEIS: Efficient Gradients for Diffusion Models (`arXiv:2405.15020v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical theory in *AdjointDEIS: Efficient Gradients for Diffusion Models* by Zander W. Blasingame and Chen Liu (`arXiv:2405.15020v3`).

## Source & Attribution

- **Title**: *AdjointDEIS: Efficient Gradients for Diffusion Models*
- **Author(s)**: Zander W. Blasingame, Chen Liu
- **Copyright**: Copyright © 2024 Zander W. Blasingame, Chen Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.15020 (`arXiv:2405.15020v3`); arXiv cs.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Coverage**: Covers every mathematical definition, proposition, lemma, theorem, solver derivation, and algorithm step in Sections 1–4 and Appendices A–E, G.1, and I of `arXiv:2405.15020v3` (`neurips_2024.tex`), strictly inside `namespace Papers.arxiv_2405_15020` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, including repaired statements and Lean counterexamples documented in [Formalization Notes](#formalization-notes). Empirical face-morphing experiments, dataset/recognition configurations, and hyperparameter ablations in Section 5 and Appendices F, G.2, and H (including the experimental DiM evaluation setup in Algorithm H.1) are experimental evaluations outside the scope of formal mathematical theorem proving.
- **Discrepancy Repairs**: Four mathematical statement discrepancies (Theorem 2.1's `O(h_max^2)` claim at `k = 1` and signed `h_max` formula, Lemma C.1's state-only VJP Lipschitz formula, Appendix E.2's double-negated backward Stratonovich diffusion sign, and Appendix I's `-2 * β₀ * t` linear-VP exponent typo) are formalized with compiling genuine-carrier counterexamples and repaired theorems; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2405_15020.lean`](Papers/arxiv_2405_15020/) | Top-level public export | Re-exports all eight submodules of `Papers.arxiv_2405_15020` |
| [`ExactAdjoint.lean`](Papers/arxiv_2405_15020/ExactAdjoint.lean) | Sections 1.2, 2, 2.1; Appendices A.2, B.1, I | `halfLogSNR`, `vpDrift`, `vpDiffusionSq`, `linearVPAlpha`, `linearVPSigma`, `vpDiffusionSq_linearVP`, `deriv_linearVPSigmaSq_ne_paper_typo`, `not_differentiableWithinAt_linearVPSigma_zero`, `adjointDPMGammaInv_eq_time`, `pfVectorField`, `adjoint_ode_exact_logSNR`, `pfAdjoint_ode_exact_logSNR`, `benchmark_adjoint_ode_exact_logSNR` |
| [`ScheduledConditioning.lean`](Papers/arxiv_2405_15020/ScheduledConditioning.lean) | Section 2.3 (Theorem 2.2); Appendix D | `TimePartition`, `IsScheduledConditionOn`, `augmentedScheduledField`, `augmentedScheduledJacobian`, `scheduledConditionAdjoint`, `scheduledCondition_theorem`, `piecewiseScheduledForwardFlow`, `piecewiseScheduledStateAdjoint`, `piecewiseScheduledCondition_main`, `benchmark_discontinuous_step_scheduledCondition`, `InterpolatesAtKnots`, `neuralCDEDriver`, `scheduledODE_hasRiemannStieltjesIntegral_of_scheduledCondition`, `scheduledODE_iff_neuralCDE_integral`, `exists_neuralCDE_integral_not_scheduledODE` |
| [`ExponentialSolvers.lean`](Papers/arxiv_2405_15020/ExponentialSolvers.lean) | Section 2.2; Appendices B.2–B.4, G.1 (Algorithm 1) | `integral_halfLogSNR_exp_neg_mul_pow_div_factorial`, `scaledVJPX`/`Z`/`Theta`, `adjoint_{x,z,theta}_exact_logSNR_taylor`, `adjointDEIS1Step`, `adjointDEIS1Run`, `tendsto_secant_logSNR_deriv`, `expm1_div_two_sub_phi2_mul_bound`, `tendsto_expm1_div_two_sub_phi2_mul_div_sq`, `adjointDEIS2ExactStep`, `adjointDEIS2MStep`, `adjointDEIS2MAlgStep_eq_adjointDEIS2MStep`, `adjointDEIS2MRun`, `adjointDEIS2MRun_one`, `adjointDEIS2MSDERun` |
| [`VJPLipschitz.lean`](Papers/arxiv_2405_15020/VJPLipschitz.lean) | Appendices C.1–C.2 (Lemma C.1) | `vjpStateLipschitzConst`, `vjpJointLipschitzConst`, `vjp_state_lipschitz_along_nonautFlow`, `vjp_joint_lipschitz_along_nonautFlow`, `vjp_joint_not_lipschitz_with_state_sup`, `hStep`, `hMax`, `stepRatio`, `discrete_gronwall_le`, `two_step_gronwall_le`, `linearVP_schedule_props`, `uniformLogSNRGrid` |
| [`ConvergenceFirstOrder.lean`](Papers/arxiv_2405_15020/ConvergenceFirstOrder.lean) | Section 2.2 (Theorem 2.1); Appendix C.3 | `adjointDEIS1_global_convergence_approx`, `adjointDEIS1_global_convergence`, `adjointDEIS1_not_order_two_counterexample` |
| [`Convergence.lean`](Papers/arxiv_2405_15020/Convergence.lean) | Section 2.2 (Theorem 2.1); Appendix C.4 | `adjointDEIS2M_global_convergence`, `adjointDEISRun`, `adjointDEIS_converges_order_k`, `benchmark_adjointDEIS_convergence` |
| [`StochasticFlows.lean`](Papers/arxiv_2405_15020/StochasticFlows.lean) | Section 3; Appendices E.1–E.2 | `twoSidedFiltration`, `backwardWiener`, `timeReversedBrownian`, `forwardStratonovichOpSum`, `leftItoOpSum`, `backwardStratonovichOpSum`, `additiveStratonovichIntegral`, `tendstoInMeasure_stratonovich_eq_ito_additive`, `tendstoInMeasure_stratonovich_to_ito_drift_correction`, `sdeStochasticFlow`, `sdeBackwardFlow`, `sdeBackwardFlow_eq_integral`, `sdeBackwardFlow_ne_sub_backwardStratonovich_limit`, `measurable_sdeStochasticFlow_twoSidedFiltration` |
| [`AdjointSDE.lean`](Papers/arxiv_2405_15020/AdjointSDE.lean) | Sections 3, 3.1 (Theorem 3.1, Proposition 3.1); Appendices E.3–E.5 | `sdeAdjointFlow`, `sdeBackwardAdjointFlow`, `sdeAdjointProcess`, `sdeBackwardAdjointFlow_eq_integral`, `sdeAdjointProcess_is_ode`, `sdeAdjointProcess_euclidean_wiener_is_ode`, `sdeDriftField`, `adjoint_sde_exact_logSNR`, `empiricalAdjoint_sde_exact_logSNR`, `sdeDPMSolver1Step`, `cycleSDENoise`, `cycleSDE_reconstruct_trajectory`, `benchmark_adjoint_sde_wiener` |

## Canonical Foundations Reused

The formalization builds directly on canonical shared carriers and results from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Nonautonomous Picard–Lindelöf ODE flows**: `ODE.nonautFlow`, composition, inverse, $C^k$/$C^\infty$ path regularity, and Gronwall perturbation bounds from `PaperLib.Analysis.ODE.NonautonomousFlow`.
- **Banach-space Riemann–Stieltjes integration & tagged subdivisions**: `PaperLib.MeasureTheory.HasRiemannStieltjesIntegral`, `RiemannStieltjesIntegrable`, `riemannStieltjesIntegral`, `hasRiemannStieltjesIntegral_of_hasDerivAt`, and `hasRiemannStieltjesIntegral_smulRight_id_of_finite_discont` (`PaperLib.MeasureTheory.Integral.RiemannStieltjesBanach`) over canonical `IntervalSubdivision` and `IntervalSubdivision.IsTag` (`PaperLib.Analysis.BoundedVariation.Polygonal.Basic` and `PaperLib.Analysis.RiemannStieltjes.Basic`).
- **Exponential integrator $\varphi$-series**: `NumericalAnalysis.phiSeries`, integral representations, and recurrences from `PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries`.
- **Stochastic calculus and Wiener spaces**: `ProbabilityTheory.thetaItoSum`, `stratonovichSum`, `IsGridPartition`, `uniformNNRealGrid`, `IsBrownianReal`, `IsFilteredIndepPreBrownian`, `gluedWienerProcess`, `stdWienerInfinitePi`, `piGluedWienerProcess`, and `piGluedWienerMeasure` from `PaperLib.Probability.StochasticCalculus.{Stratonovich,MultiIto,PathwiseStieltjes}` and `PaperLib.Probability.FunctionalLimit.PathConvergence`.
- **Normed and Hilbert geometry**: `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`) and Banach-space Fréchet/Taylor calculus from `Mathlib`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2405_15020'
```

## Formalization Notes

This document records mathematical statement discrepancies and typographical indexing notes observed in the compiled LaTeX source `neurips_2024.tex` of *AdjointDEIS: Efficient Gradients for Diffusion Models* (`arXiv:2405.15020v3`), together with the corresponding compiling Lean 4 counterexamples and repaired theorems inside `Papers.arxiv_2405_15020`.

### Statement Discrepancies

### 1. First-Order Convergence Exponent and Signed Step Norm in Theorem 2.1

- **Compiled location**: Section 2.2, Theorem 2.1 (`\label{thm:adjointDEIS_converges}`, line 476 of `neurips_2024.tex`).
- **Discrepancy**: For $k = 1, 2$, the statement prints $\tilde{\boldsymbol{a}}_{\boldsymbol{x}}(t_M) - \boldsymbol{a}_{\boldsymbol{x}}(T) = \mathcal{O}(h_{\max}^2)$, and defines $h_{\max} = \max_{1 \le j \le M}(\lambda_{t_i} - \lambda_{t_{i-1}})$ with an unbound index $i$ and without absolute values (so $\lambda_{t_j} - \lambda_{t_{j-1}} < 0$ because $\lambda_t$ is strictly decreasing). In contrast, Appendix C.3 (lines 1252 and 1269) derives global error $\mathcal{O}(h_{\max})$ for $k = 1$ and $\mathcal{O}(h_{\max}^2)$ for $k = 2$.
- **Lean counterexample**: `Papers.arxiv_2405_15020.adjointDEIS1_not_order_two_counterexample` in [`ConvergenceFirstOrder.lean`](Papers/arxiv_2405_15020/ConvergenceFirstOrder.lean) constructs a smooth bounded-Jacobian noise network on `EuclideanSpace ℝ (Fin 2)` over $[1/4, 3/4]$ with the linear VP schedule $(\beta_0 = 1/10, \beta_1 = 20)$ and uniform half log-SNR grids satisfying all regularity and mesh assumptions, and proves a positive linear lower bound $c_0 h_{\max} \le \|\tilde{\boldsymbol{a}}_{\boldsymbol{x}}(t_M) - \boldsymbol{a}_{\boldsymbol{x}}(3/4)\|$ ($c_0 > 0$) for all $M \ge 1$, refuting any $\mathcal{O}(h_{\max}^2)$ bound at $k = 1$.
- **Repaired formulation**: [`VJPLipschitz.lean`](Papers/arxiv_2405_15020/VJPLipschitz.lean) defines `hMax` using $|h_j| = |\lambda_{t_{j+1}} - \lambda_{t_j}|$, [`ConvergenceFirstOrder.lean`](Papers/arxiv_2405_15020/ConvergenceFirstOrder.lean) proves `adjointDEIS1_global_convergence` with $\mathcal{O}(h_{\max})$, and [`Convergence.lean`](Papers/arxiv_2405_15020/Convergence.lean) proves `adjointDEIS_converges_order_k` with global truncation error $\mathcal{O}(h_{\max}^k)$ across all three components $(\boldsymbol{a}_{\boldsymbol{x}}, \boldsymbol{a}_{\boldsymbol{z}}, \boldsymbol{a}_\theta)$ for $k \in \{1, 2\}$.

### 2. Omitted $(\boldsymbol{z}, \theta)$ Jacobian Blocks in Lemma C.1

- **Compiled location**: Appendix C.2, Lemma C.1 (`\label{lemma:vjp_is_lipschitz}`, lines 1219–1225 of `neurips_2024.tex`).
- **Discrepancy**: The lemma states that the joint vector-Jacobian product $(\boldsymbol{a}, t) \mapsto -\boldsymbol{a}^\top \partial \boldsymbol{f}_\theta(\boldsymbol{x}_t, \boldsymbol{z}, t) / \partial [\boldsymbol{x}_t, \boldsymbol{z}, \theta]$ is Lipschitz in $\boldsymbol{a}$ with constant $L = \sup_{t \in [0, T]} \lvert \partial \boldsymbol{f}_\theta(\boldsymbol{x}_t, \boldsymbol{z}, t) / \partial \boldsymbol{x}_t \rvert$ (omitting the $\boldsymbol{z}$ and $\theta$ Jacobian blocks, although the proof on line 1227 differentiates with respect to $[\boldsymbol{x}_t, \boldsymbol{z}, \theta]$).
- **Lean counterexample**: `Papers.arxiv_2405_15020.vjp_joint_not_lipschitz_with_state_sup` in [`VJPLipschitz.lean`](Papers/arxiv_2405_15020/VJPLipschitz.lean) takes $\boldsymbol{f}_\theta(\theta, x, z, t) = x + 3z$ on $\mathbb{R}$ over $[0, 1]$, verifying all hypotheses with `vjpStateLipschitzConst = 1 > 0`, while both the joint VJP and the $(\boldsymbol{x}, \boldsymbol{z}, \theta)$ block covector triple fail the `L_x = 1` Lipschitz inequality because $\lVert D_z \boldsymbol{f}_\theta \rVert = 3 > 1$.
- **Repaired formulation**: [`VJPLipschitz.lean`](Papers/arxiv_2405_15020/VJPLipschitz.lean) proves `vjp_state_lipschitz_along_nonautFlow` (sharpness of `vjpStateLipschitzConst` for the state VJP alone) and `vjp_joint_lipschitz_along_nonautFlow` (sharp Lipschitz bound for the full joint VJP using `vjpJointLipschitzConst` $= \sup_{t \in [0, T]} \lVert D_{[\boldsymbol{x}, \boldsymbol{z}, \theta]} \boldsymbol{f}_\theta(\boldsymbol{x}_t, \boldsymbol{z}, t) \rVert$).

### 3. Double-Negated Diffusion Integral in the Backward Stratonovich Flow Equation

- **Compiled location**: Appendix E.1–E.2 (`\label{app:detailed_sdes}`, lines 1430 and 1458 of `neurips_2024.tex`).
- **Discrepancy**: Line 1430 defines the backward Stratonovich integral $\int_0^T \widecheck{\boldsymbol{x}}_t \circ \mathrm{d}\widecheck{\boldsymbol{w}}_t$ via reversed increments $\widecheck{\boldsymbol{w}}_{t_{k-1}} - \widecheck{\boldsymbol{w}}_{t_k} = -(\boldsymbol{w}_{t_k} - \boldsymbol{w}_{t_{k-1}})$, so that $\int_s^t \boldsymbol{g} \circ \mathrm{d}\widecheck{\boldsymbol{w}}_u = -\int_s^t \boldsymbol{g} \circ \mathrm{d}\boldsymbol{w}_u$. Line 1458 then writes the inverse flow $\widecheck{\Psi}_{s,t} = \Phi_{s,t}^{-1}$ as $\widecheck{\Psi}_{s,t}(\boldsymbol{x}_t) = \boldsymbol{x}_t - \int_s^t \boldsymbol{f}(\widecheck{\Psi}_{u,t}(\boldsymbol{x}_t), u)\,\mathrm{d}u - \int_s^t \boldsymbol{g}(\widecheck{\Psi}_{u,t}(\boldsymbol{x}_t), u) \circ \mathrm{d}\widecheck{\boldsymbol{w}}_u$, which double-negates the diffusion integral and yields $\boldsymbol{x}_t + \int_s^t \boldsymbol{g} \circ \mathrm{d}\boldsymbol{w}_u$ instead of $\boldsymbol{x}_t - \int_s^t \boldsymbol{g} \circ \mathrm{d}\boldsymbol{w}_u$.
- **Lean counterexample**: `Papers.arxiv_2405_15020.sdeBackwardFlow_ne_sub_backwardStratonovich_limit` in [`StochasticFlows.lean`](Papers/arxiv_2405_15020/StochasticFlows.lean) verifies on standard Brownian motion (`gluedWienerProcess` under `stdWienerInfinitePi`) with $\boldsymbol{f} = 0$ and $\boldsymbol{g} = \mathrm{id}$ on $[0, 1]$ that almost surely the backward Stratonovich sum converges to $-w_1(\omega_0)$, whereas $\widecheck{\Psi}_{0,1}(0) = -w_1(\omega_0) \ne 0 - (-w_1(\omega_0))$.
- **Repaired formulation**: `sdeBackwardFlow_eq_integral` in [`StochasticFlows.lean`](Papers/arxiv_2405_15020/StochasticFlows.lean) proves the consistent identity $\widecheck{\Psi}_{s,t}(\boldsymbol{x}_t) = \boldsymbol{x}_t - \int_s^t \boldsymbol{f}(\widecheck{\Psi}_{u,t}(\boldsymbol{x}_t), u)\,\mathrm{d}u - \int_s^t \boldsymbol{g}(u) \circ \mathrm{d}\boldsymbol{w}_u$ (equivalently, $+ \int_s^t \boldsymbol{g}(u) \circ \mathrm{d}\widecheck{\boldsymbol{w}}_u$).

### 4. Linear VP Exponent Factor in Appendix I

- **Compiled location**: Appendix I (`\label{appendix:calc_coeff}`, lines 1811–1817 of `neurips_2024.tex`).
- **Discrepancy**: When squaring $\alpha_t = \exp(-\frac{\beta_1 - \beta_0}{4}t^2 - \frac{\beta_0}{2}t)$ in $\sigma_t^2 = 1 - \alpha_t^2$, lines 1812 and 1816 write $-\frac{\beta_1 - \beta_0}{2}t^2 - 2\beta_0 t$ in the exponent instead of $-\frac{\beta_1 - \beta_0}{2}t^2 - \beta_0 t$. Because line 1817 uses the correct exponent $-\beta_0 t$ when squaring $\alpha_t$, the exponential terms in the printed expression for $g^2(t)$ fail to cancel to $(\beta_1 - \beta_0)t + \beta_0$.
- **Lean counterexample**: `Papers.arxiv_2405_15020.deriv_linearVPSigmaSq_ne_paper_typo` in [`ExactAdjoint.lean`](Papers/arxiv_2405_15020/ExactAdjoint.lean) proves that at the paper's standing linear VP parameters $\beta_0 = 1/10, \beta_1 = 20$ and $t = 1 \in [0, 1]$, `deriv (linearVPSigmaSq (1 / 10) 20) 1` disagrees with the printed $-2\beta_0 t$ expression.
- **Repaired formulation**: `hasDerivAt_linearVPSigmaSq` and `vpDiffusionSq_linearVP` in [`ExactAdjoint.lean`](Papers/arxiv_2405_15020/ExactAdjoint.lean) establish the exact derivative with exponent $-\frac{\beta_1 - \beta_0}{2}t^2 - \beta_0 t$ and the resulting closed form $g^2(t) = (\beta_1 - \beta_0)t + \beta_0$.

### Formalization and Typographical Notes

- **Startup index in Algorithm 1** (Appendix G.1, line 1684 of `neurips_2024.tex`): In the initialization step outside the `for i = 1, ..., M - 1` loop, the first term of $\tilde{\boldsymbol{a}}_{\boldsymbol{x}}(t_1)$ writes $\frac{\alpha_{t_i}}{\alpha_{t_1}}\tilde{\boldsymbol{a}}_{\boldsymbol{x}}(t_0)$ with an unbound index $i$ rather than $\frac{\alpha_{t_0}}{\alpha_{t_1}}$ (cf. Section 2.2 Eq. (2.11), Appendix B.3 Eq. (B.22), and the $\alpha_{t_0}$ factors in lines 1684–1686). `adjointDEIS2MRun` and `adjointDEIS2MRun_one` in [`ExponentialSolvers.lean`](Papers/arxiv_2405_15020/ExponentialSolvers.lean) formalize this startup step with $\alpha_{t_0}/\alpha_{t_1}$.
