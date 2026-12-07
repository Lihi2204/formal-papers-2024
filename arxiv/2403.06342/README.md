# Separable Physics-Informed Neural Networks for Solving the BGK Model of the Boltzmann Equation (`arXiv:2403.06342`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled text of `main.tex` (`arXiv:2403.06342`, SIAM Journal on Scientific Computing, 2025). Each discrepancy below is accompanied by a compiling Lean counterexample on genuine Theorem 2 carriers (satisfying all standing and local assumptions of the paper) and a sharp amended theorem in [`Errata.lean`](Papers/arxiv_2403_06342/Errata.lean), [`SeparableApproximation.lean`](Papers/arxiv_2403_06342/SeparableApproximation.lean), and [`PhaseSpaceUAT.lean`](Papers/arxiv_2403_06342/PhaseSpaceUAT.lean).

### 1. Theorem 2 Proof (`main.tex:355`): Weight Factor Exponent `1/2` vs. `1`

- **Source statement**: Applying Cauchy–Schwarz over velocity $C \subset \mathbb{R}^3$ for $\phi(\mathbf{v}) = 1 + |\mathbf{v}|^2$ (`main.tex:354–356`), the proof passes from
  $$\left[\int_\Omega \left(\int_C (f - f_\theta)^2\,d\mathbf{v} \int_C \phi^2\,d\mathbf{v}\right) dx\right]^{1/2}$$
  to
  $$\|f - f_\theta\|_{L^2(\Omega \times C)} (1 + |C|^2)^{1/2} m(C)^{1/2} + \frac{\epsilon}{2},$$
  carrying an exponent of $1/2$ on $(1 + |C|^2)$.
- **Note**: Since $\sup_{\mathbf{v} \in C} \phi(\mathbf{v}) = 1 + |C|^2$, the integrand $\phi(\mathbf{v})^2 \le (1 + |C|^2)^2$ produces $\left(\int_C \phi^2\,d\mathbf{v}\right)^{1/2} \le (1 + |C|^2)^1 m(C)^{1/2}$, not $(1 + |C|^2)^{1/2} m(C)^{1/2}$. (In `main.tex:333`, the cutoff tolerance had already divided by $(1 + |C|^2)^1$, so the exponent $1/2$ at line 355 is a typographical slip.)
- **Counterexample (`Errata.lean`)**: Taking $\Omega = [0, 1] \subset \mathbb{R}^1$ (`err1Omega`), $C = \overline{B(0, 2)} \subset \mathbb{R}^3$ (`err1VelSet`, so $|C| = 2$ and $1 + |C|^2 = 5$), the nonnegative phase-space target $f(x, \mathbf{v}) = \mathbf{1}_C(\mathbf{v})$ (`err1Target`, verified in $L^2(\Omega \times \mathbb{R}^3)$ with $M \in L^2(\Omega)$), and the rank-$0$ network `err1ZeroNet` ($f_\theta = 0$), theorem `erratum1_claimed_bound_counterexample` proves that the outer square root strictly exceeds $\|f - f_\theta\|_{L^2(\Omega \times C)} (1 + 2^2)^{1/2} m(C)^{1/2}$ (lower-bounding the integral over the annulus $3/2 < \|\mathbf{v}\| \le 2$ by $\frac{6253}{1024} m(C) > 5 m(C)$).
- **Formalization**: Theorem `erratum1_repaired_weight_bound` (and `sqrt_integral_velocity_moment_le_of_compact` in [`PhaseSpaceUAT.lean`](Papers/arxiv_2403_06342/PhaseSpaceUAT.lean)) proves the sharp factor $(1 + R^2)^1 m(C)^{1/2}$ whenever $\|\mathbf{v}\| \le R$ on $C$.

### 2. Theorem 2 Proof (`main.tex:335`): Discontinuous Zero Extension Outside $C$

- **Source statement**: After choosing a separable network $f_\theta$ approximating $f$ on $\Omega \times C$ (`main.tex:332–333`), the proof sets: *"For $C^c$, we extend $f_\theta$ by zero to $\Omega \times \mathbb{R}^3$."*
- **Note**: Every separable neural network (`NeuralNetwork.SeparableANN`) with a continuous activation function (such as `Real.sigmoid`, `Real.tanh`, or `Real.sin`) evaluates to an everywhere-continuous function on $\mathbb{R}^d \times \mathbb{R}^3$ (`continuous_spinnProdEval`). Extending a nonzero function on $C$ by $0$ on $C^c$ produces a jump discontinuity along $\partial C$, so the piecewise zero-extended function is not realized by any continuous-activation `SeparableANN`.
- **Counterexample (`Errata.lean`)**: `erratum2_piecewise_extension_not_continuous_spinn` (and its compact-set specialization `erratum2_compact_piecewise_extension_not_continuous_spinn`) proves that no continuous-activation `SeparableANN (d + 3) r` can agree with $\mathbf{1}_C \cdot g$ whenever $g(x_0, \mathbf{v}_0) \neq 0$ at a boundary point $\mathbf{v}_0 \in \partial C$; `erratum2_const_ball_not_spinn` instantiates this on $C = \overline{B(0, 1)} \subset \mathbb{R}^3$ and `Real.sigmoid`.
- **Formalization**: [`PhaseSpaceUAT.lean`](Papers/arxiv_2403_06342/PhaseSpaceUAT.lean) (`exists_singleHiddenLayer1D_sigmoid_approx_global`, `spinn_phaseSpace_universal_approx`, and `thm_uat_spinn_f`) establishes Theorem 2 directly for a single un-truncated global `Real.sigmoid` `SeparableANN` whose univariate velocity body networks have steepness-independent total variation and vanishing boundary values, yielding exponential tail decay in both $L^2(\mathbb{R}^3)$ and $(1 + \|\mathbf{v}\|^2) L^1(\mathbb{R}^3)$.

### 3. Theorem 1 vs. Theorem 2 Proof (`main.tex:267` vs. `main.tex:332`): Equal-Dimension Assumption

- **Source statement**: Theorem 1 (`\label{thm:uat_spinn}`, `main.tex:267`) is stated for compact sets $X, Y \subset \mathbb{R}^d$ in the same ambient dimension $d$, whereas the proof of Theorem 2 (`main.tex:332`) applies Theorem 1 to $\Omega \subset \mathbb{R}^d$ ($d \in \{1, 2, 3\}$) and $C \subset \mathbb{R}^3$.
- **Note**: For $d \in \{1, 2\}$, $\Omega$ and $C$ lie in Euclidean spaces of different dimensions ($d \neq 3$).
- **Formalization**: `spinn_universal_approx_L2_prod` in [`SeparableApproximation.lean`](Papers/arxiv_2403_06342/SeparableApproximation.lean) proves the separable $L^2(X \times Y)$ universal approximation theorem for arbitrary $X \subset \mathbb{R}^{d_1}$ and $Y \subset \mathbb{R}^{d_2}$ whenever $0 < d_1 + d_2$, covering all $d \in \{1, 2, 3\}$ with $d_1 = d$ and $d_2 = 3$ (`erratum3_dim_mismatch_and_repair` in [`Errata.lean`](Papers/arxiv_2403_06342/Errata.lean)).

## Source & Attribution

- **Title**: *Separable Physics-Informed Neural Networks for Solving the BGK Model of the Boltzmann Equation*
- **Author(s)**: Jaemin Oh, Seung Yeon Cho, Seok-Bae Yun, Eunbyung Park, Youngjoon Hong
- **Copyright**: Copyright © 2025 Jaemin Oh, Seung Yeon Cho, Seok-Bae Yun, Eunbyung Park, Youngjoon Hong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.06342 (`arXiv:2403.06342v1`); DOI: https://doi.org/10.1137/24m1668809; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Built directly on `NeuralNetwork.ANN`, `NeuralNetwork.SeparableANN`, and `NeuralNetwork.physicsResidual` (`PaperLib.NumericalAnalysis.NeuralNetwork.{Defs,Composition,PhysicsInformed,SigmoidUniversal}`), `MeasureTheory.globalMaxwellian` and equilibrium moment identities (`PaperLib.Analysis.NonlinearKineticDecoupling.{BoltzmannCollision,PenroseStability}`), `intervalIntegral.compositeTrapezoidal` (`PaperLib.NumericalAnalysis.Approximation.Trapezoidal`), and `NumericalAnalysis.relativeL2Error` (`PaperLib.NumericalAnalysis.Approximation.RelativeL2Error`).
- **Scope**: Formalizes all mathematical definitions, theorems, remarks, quadrature/splitting identities, Gaussian decay modulation properties, stop-gradient relative loss functionals, Section 4 error metrics, and smooth initial-data constructions of `main.tex` (`arXiv:2403.06342`). In the proof of Theorem 2 (`thm:uat_spinn_f`), rather than adopting the discontinuous piecewise-zero cutoff outside $C$, we establish Theorem 2 directly for an un-truncated global `Real.sigmoid` `SeparableANN` with exponential velocity tails (`spinn_phaseSpace_universal_approx`, `thm_uat_spinn_f`); the proof-level discrepancies and sharp bounds are separately proved in `Errata.lean` and summarized in `## Formalization Notes`. Empirical GPU timings (Table 1 in §3.1.2 and Appendix A) and numerical PDE training experiments in Section 4 (`sec:numerical_results`) and Appendices A–B are empirical evaluations rather than formal mathematical theorems; their underlying initial-data Maxwellian (`smooth1DF0`), quadrature rules, and error metrics are formalized.

## Module & Section Map

| Paper section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| §2.1–2.2, §3.2.1 (`eq:bgk`, `eq:bgk1`, `eq:bgk_bc`, `eq:Lp`, `eq:pinn_loss`, `eq:maxwellian_splitting`) | [`BGKModel.lean`](Papers/arxiv_2403_06342/BGKModel.lean) | `bgkWeight`, `velocityMoment`, `macroscopicDensity`, `macroscopicVelocity`, `macroscopicTemperature`, `bgkMaxwellianOf`, `bgkOperator`, `IsBGKSolution`, `IsBGKBoundarySatisfied`, `maxwellianSplitEval`, `pinnTotalLpLoss` |
| §3.1.1 (`thm:uat_spinn`, Remark 1) | [`SeparableApproximation.lean`](Papers/arxiv_2403_06342/SeparableApproximation.lean) | `euclidProdEquiv`, `spinnProdEval`, `spinn_universal_approx_compact_prod`, `spinn_universal_approx_L2_prod`, `spinn_universal_approx_L2`, `sigmoidIdentityLayer`, `exists_ann_depth_sigmoid_approx_compact`, `exists_separableANN_depth_sigmoid_approx_compact`, `spinn_depth_universal_approx_L2_prod` |
| §3.1.1 (`thm:uat_spinn_f`, Remark 2) | [`PhaseSpaceUAT.lean`](Papers/arxiv_2403_06342/PhaseSpaceUAT.lean) | `velBox`, `l1_le_sqrt_volume_mul_l2`, `sqrt_integral_velocity_moment_le_of_compact`, `exists_singleHiddenLayer1D_sigmoid_approx_global`, `hatCutoff`, `spinn_phaseSpace_universal_approx`, `thm_uat_spinn_f`, `phaseSpace_l1_le_sqrt_volume_mul_l2`, `spinn_truncated_l1_approx` |
| §3.1.2, §3.2.2–3.2.3, §4–4.1 (`eq:separable_integral`, `eq:gaussian`, `eq:l2`, `eq:relative_loss`, `sec:1d_smooth`) | [`FastMomentsAndDecay.lean`](Papers/arxiv_2403_06342/FastMomentsAndDecay.lean) | `spinnTimeSpaceVelEval`, `velocityMoment_spinnTimeSpaceVelEval_eq_sum_prod`, `tensorProdQuadrature_spinn_eq`, `compositeTrapezoidal_3D_factorized`, `gaussianDecayFactor`, `gaussianModulatedSpinnEval`, `gaussianModulatedSpinnEval_integrable_standard_acts`, `gaussianModulated_universal_approx_L2_prod`, `gaussianToyMseLoss`, `relativeStopGradWeight`, `relativeWeightedLoss`, `paperVelocityRelL2Error`, `smooth1DF0` |
| Proof discrepancies & adjusted formulations (`main.tex:267,332,335,355`) | [`Errata.lean`](Papers/arxiv_2403_06342/Errata.lean) | `erratum1_claimed_bound_counterexample`, `erratum1_repaired_weight_bound`, `erratum2_piecewise_extension_not_continuous_spinn`, `erratum2_const_ball_not_spinn`, `erratum3_dim_mismatch_and_repair` |
| Top-level umbrella export | [`../arxiv-2403.06342.lean`](Papers/arxiv_2403_06342/) | Re-exports all modules under `Papers.arxiv_2403_06342` |
