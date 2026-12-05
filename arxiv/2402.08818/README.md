# Corridor Geometry in Gradient-Based Optimization

Lean 4 formalization of **Benoit Dherin and Mihaela Rosca**, *"Corridor Geometry in Gradient-Based Optimization"* (`arXiv:2402.08818v1`).

## Source & Attribution

- **Title**: *Corridor Geometry in Gradient-Based Optimization*
- **Author(s)**: Benoit Dherin, Mihaela Rosca
- **Copyright**: Copyright © 2024 Benoit Dherin, Mihaela Rosca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08818 (`arXiv:2402.08818v1`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, examples, lemmas, propositions, theorems, and remarks in Sections 2, 3, and 4 and Appendices A and C of `arXiv:2402.08818v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4.2 and Appendix B report empirical neural-network experiments on CIFAR-10 and ImageNet and contain no mathematical theorem statements.

## Module Structure and Source Correspondence

| Paper Section / Result (`arXiv:2402.08818v1`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 2, Definition 2.1: Gradient flow, lines of steepest descent, and corridors | `Papers/arxiv_2402_08818/Corridors.lean` | `lossGrad`, `lossHessian`, `IsGFSolutionOn`, `IsConstantSpeedLineOn`, `lineOfSteepestDescent`, `lossSurface`, `liftedLineOfSteepestDescent`, `IsCorridor` |
| Section 2.1, Example 2.2: One-dimensional corridors are affine pieces | `Papers/arxiv_2402_08818/Corridors.lean` | `affineLoss1D`, `isCorridor_affineLoss1D`, `lossGrad_const_of_oneDim_corridor`, `exists_affine_of_oneDim_corridor` |
| Section 2.1, Examples 2.3 & 2.4: Convex and concave Euclidean cones $E(\theta) = \alpha \|\theta\|$ and $E(\theta) = \beta - \alpha \|\theta\|$ | `Papers/arxiv_2402_08818/Corridors.lean` | `convexConeLoss`, `lossGrad_convexConeLoss_of_ne_zero`, `lossHessian_convexConeLoss_apply`, `isCorridor_convexConeLoss_compl_zero`, `concaveConeLoss`, `isCorridor_concaveConeLoss_compl_zero` |
| Section 2.1, Examples 2.5 & 2.6: Ruled loss surfaces and glued unions of corridors | `Papers/arxiv_2402_08818/Corridors.lean` | `IsRuledLossSurface`, `IsCorridor.isRuledLossSurface`, `hyperbolicParaboloidLoss`, `isRuledLossSurface_hyperbolicParaboloidLoss_compl_zero`, `not_isCorridor_hyperbolicParaboloidLoss_compl_zero`, `isCorridor_iUnion` |
| Section 2.1, Example 2.7: Isotropic quadratic loss $E(\theta) = \|\theta\|^2 / 2$ has no corridor | `Papers/arxiv_2402_08818/Quadratics.lean` | `halfNormSqLoss`, `halfNormSqGFTraj`, `isGFSolutionOn_halfNormSqGFTraj`, `not_isConstantSpeedLineOn_halfNormSqGFTraj`, `not_isCorridor_halfNormSqLoss_of_exists_ne_zero`, `halfSqLoss1D` |
| Section 2.2, Lemma 2.8: $\frac{d}{dt} g(\theta(t)) = -H(\theta(t)) g(\theta(t))$ | `Papers/arxiv_2402_08818/Corridors.lean` | `hasDerivAt_lossGrad_comp_gf`, `deriv_lossGrad_comp_gf` |
| Section 2.2, Lemma 2.9: Constancy of the loss gradient on lines of steepest descent in corridors | `Papers/arxiv_2402_08818/Corridors.lean` | `eq_lineOfSteepestDescent_of_isConstantSpeedLineOn`, `IsCorridor.eq_lineOfSteepestDescent`, `IsCorridor.lossGrad_lineOfSteepestDescent` |
| Section 2.2, Proposition 2.10: Linear loss decrease $E(\theta - t g(\theta)) = E(\theta) - t \|g(\theta)\|^2$ and lift to the loss surface | `Papers/arxiv_2402_08818/Corridors.lean` | `IsCorridor.hasDerivAt_loss_comp_lineOfSteepestDescent`, `IsCorridor.apply_lineOfSteepestDescent`, `IsCorridor.liftedLineOfSteepestDescent_mem_lossSurface` |
| Section 2.2, Theorem 2.11: $U$ is a corridor iff $\forall \theta \in U, H(\theta) g(\theta) = 0$ | `Papers/arxiv_2402_08818/Corridors.lean` | `IsCorridor.lossHessian_apply_lossGrad_eq_zero`, `isCorridor_of_lossHessian_apply_lossGrad_eq_zero`, `isCorridor_iff_lossHessian_apply_lossGrad_eq_zero`, `isCorridor_iff_of_contDiffOn` |
| Section 3, Theorem 3.1: $U$ is a corridor iff gradient descent iterates step on the gradient flow $\theta(n h) = \theta_n$ | `Papers/arxiv_2402_08818/Optimization.lean` | `gdStep`, `gdIter`, `IsCorridor.gdIter_eq_lineOfSteepestDescent`, `IsCorridor.loss_gdIter`, `hasDerivAt_deriv_gf_eq_lossHessian_apply_lossGrad`, `GDStepsOnGF`, `isCorridor_iff_gdStepsOnGF`, `gdStepsOnGF_iff_lossHessian_apply_lossGrad_eq_zero` |
| Section 4 & Section 4.1: Corridor Learning Rate $h(\theta) = E(\theta) / \|g(\theta)\|^2$, one-step convergence, Polyak step size, Hazan–Kakade step size, and PL inequality | `Papers/arxiv_2402_08818/Optimization.lean`, `Papers/arxiv_2402_08818/Quadratics.lean` | `corridorLearningRate`, `corridorLRUpdate`, `corridorLearningRate_spec`, `IsCorridor.apply_corridorLRUpdate_eq_zero`, `polyakStepSize`, `polyakUpdate`, `hazanKakadeStepSize`, `corridorLearningRate_le_iff_polyakLojasiewicz`, `convex_not_corridor_and_concave_corridor_witness`, `convexCone_corridor_optimization_witness` |
| Appendix A.1, Lemma A.1, Remarks A.2–A.3: Momentum trajectories and piecewise-rescaled gradient flow ODE in corridors | `Papers/arxiv_2402_08818/Optimization.lean` | `momentumVel`, `momentumIter`, `IsCorridor.momentumVel_and_momentumIter_eq`, `IsCorridor.momentumVel_eq_div`, `IsCorridor.momentumIter_eq_div`, `IsCorridor.momentumIterGen_aligned_eq_lineOfSteepestDescent`, `momentumIterGen_one_ne_lineOfSteepestDescent`, `IsCorridor.scaled_gf_interval_step` |
| Appendix A.2: Fourth-order Runge–Kutta follows the gradient flow in corridors | `Papers/arxiv_2402_08818/Optimization.lean` | `rk4K1`, `rk4K2`, `rk4K3`, `rk4K4`, `rk4Step`, `rk4UnitStep`, `rk4Iter`, `IsCorridor.rk4_stages_eq`, `IsCorridor.rk4Step_eq_gdStep`, `IsCorridor.rk4Iter_eq_lineOfSteepestDescent` |
| Appendix A.3: Stochastic gradient descent drift and vanishing of $\frac{1}{2} \nabla \|g(\theta)\|^2 = H(\theta) g(\theta)$ in corridors | `Papers/arxiv_2402_08818/Optimization.lean` | `sgdStep`, `sgdStep_add_residual`, `sgdStep_ne_lineOfSteepestDescent`, `hasGradientAt_norm_lossGrad_sq`, `half_gradient_norm_lossGrad_sq`, `sgdModifiedFlowField`, `IsCorridor.sgdModifiedFlowField_eq` |
| Appendix C: General symmetric quadratic losses $E(\theta) = \frac{1}{2} \langle \theta, A \theta \rangle + \langle b, \theta \rangle + c$ displaying corridors are affine | `Papers/arxiv_2402_08818/Quadratics.lean` | `quadraticLoss`, `lossGrad_quadraticLoss`, `lossHessian_quadraticLoss`, `quadraticLoss_hessian_grad_eigenbasis`, `quadraticLoss_hessian_grad_eq_zero_iff_eigenbasis`, `lossGrad_quadraticLoss_eigenbasis_of_hessian_grad_eq_zero`, `quadraticLoss_eq_affine_on_of_hessian_grad_eq_zero`, `IsCorridor.quadraticLoss_eq_affine_on`, `isCorridor_quadraticLoss_open_iff_eq_zero` |
