# Leveraging Continuous Time to Understand Momentum When Training Diagonal Linear Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Leveraging Continuous Time to Understand Momentum When Training Diagonal Linear Networks*
- **Author(s)**: Hristo Papazov, Scott Pesme, Nicolas Flammarion
- **Copyright**: Copyright © 2024 Hristo Papazov, Scott Pesme, Nicolas Flammarion (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.05293 (`arXiv:2403.05293v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the compiled mathematical results and proofs of Papazov, Pesme, and Flammarion (`arXiv:2403.05293v1`) on canonical `EuclideanSpace ℝ (Fin d)` and `EuclideanSpace ℝ (Fin d ⊕ Fin d)` carriers, reusing upstream variational analysis and first-order optimization foundations (`PaperLib.Optimization.FirstOrder.HeavyBallFlow`, `PaperLib.Optimization.FirstOrder.HyperbolicEntropy`, and `PaperLib.Optimization.FirstOrder.HeavyBall`).

All definitions, intermediate lemmas, main theorems, corollaries, sharpness counterexamples, and non-vacuity witnesses compile with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms.

### Scope & Clarifications

- **Mathematical coverage**: All 22 compiled assumptions, definitions, lemmas, propositions, theorems, and corollaries of Sections 2–4 and Appendices A–E, together with the unnumbered gradient-flow implicit bias statement (`implicit_bias_GF`), the time-varying momentum mirror descent derivation (`MGDmirror`), the continuous-time convergence discussion (Appendix C.1), the Appendix C.3 generalization equivalence, the Appendix C.5 small-$\lambda$ balancedness asymptotics, the Appendix D.2 link and safe-check computations, and the proof decomposition diagram, are formalized faithfully under explicit mathematical hypotheses (such as trajectory boundedness/convergence, nonzero asymptotic balancedness, zero-predictor initialization where assumed by Proposition 3, and coordinatewise non-stationarity where strict balancedness decrease is claimed).
- **Empirical / numerical plots**: Appendix F (`Experiments.tex`) and the empirical benchmark/simulation figures (`fig:mgfmgd`, `fig:teacher`, `fig:mgf`, `fig:mgd`, `fig:app:deep_linear_network`, `fig:app:mgd_mgf`, `fig:app:mgf_triple_1`, `fig:app:final_comparison`) report numerical experiments and plots rather than mathematical theorems and are outside formal proof scope.
- **Verified errata**: Six mathematical discrepancies in `arXiv:2403.05293v1` (Proposition 3 without $\theta_0 = 0$, the $1/4$ vs. $1/2$ prefactor in the hyperbolic entropy asymptotic, strict $\Delta_\infty < \Delta_0$ without non-stationarity in Corollaries 2 and 3, the extra squares in the main-text small-$\lambda$ display, the missing $\Omega(\alpha^2)$ / $|\tilde{\theta}_0| = O(\Delta_\infty)$ lower bound in Appendix C.3 `\label{consequences}`, and the missing $\lambda > 0$ sign hypothesis in Appendix E Lemma `\label{regularity}`) are documented with compiling counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers/arxiv_2403_05293/`)

- `Papers/arxiv_2403_05293.lean`: Root export umbrella (`Papers.arxiv_2403_05293`).
- [`Defs.lean`](Papers/arxiv_2403_05293/Defs.lean): Hadamard products, `dlnPair` isomorphism on `EuclideanSpace ℝ (Fin d ⊕ Fin d)`, overparametrised least-squares loss, 2-layer DLN loss `dlnLoss`, balancedness, $(w_+, w_-)$ reparametrisation, `IsDLNMGFSolution`, `IsDLNGFSolution`, `IsSMGDTrajectory`, and tilted hyperbolic entropy potential `mirrorPotential`.
- [`Discretisation.lean`](Papers/arxiv_2403_05293/Discretisation.lean): Section 2 MGD/MGF discretisation (`IsMGDTrajectory`, `IsMGFDiscretisation`), `prop_discretisation`, acceleration rule (`cor_speedup`), Appendix A central-difference scheme (`IsMGFCentralDiscretisation`), and unconditional least-squares MGF implicit bias (`prop_alvarez_least_squares_mgf`).
- [`ModifiedPrincipalValue.lean`](Papers/arxiv_2403_05293/ModifiedPrincipalValue.lean): Single-pole Cauchy and modified Cauchy principal values (`HasCauchyPVAtPole`, `HasModifiedPVAtPole`), chain predicates across isolated poles (`HasModifiedPVOn`, `HasCauchyPVOn`), and isolation radii (`exists_isIsolationRadiiOn`).
- [`MultiPolePV.lean`](Papers/arxiv_2403_05293/MultiPolePV.lean): Uniqueness, linearity, restriction/extension, pole insertion under asymmetric limits, and principal-value integration-by-parts/FTC lemmas for `HasModifiedPVOn` and `HasCauchyPVOn`.
- [`ScalarZeros.lean`](Papers/arxiv_2403_05293/ScalarZeros.lean): Non-simultaneous zeros, finiteness of `nonnegZeroFinset` on compact/convergent intervals, local simple-zero asymptotics, and the `scalar_pole_crossing_package` governing pole-crossing logarithmic integrals.
- [`GFAndODE.lean`](Papers/arxiv_2403_05293/GFAndODE.lean): Section 3.1 gradient-flow conservation and implicit bias (`gf_implicit_bias`), global Picard/energy existence, uniqueness, and $C^\infty$ smoothness of `IsDLNMGFSolution`, energy identity, and convergence of bounded DLN-MGF trajectories (`mgf_converges_of_bounded`, `mgf_limit_mem_interpolatorSet`).
- [`SmallLambdaEnergy.lean`](Papers/arxiv_2403_05293/SmallLambdaEnergy.lean): Strict coordinatewise kinetic-energy bound (`isDLNMGFSolution_integral_abs_deriv_sq_sub_lt`), proving $\int_0^\infty |\dot{u}_i^2 - \dot{v}_i^2|\,ds < \mathcal{L}(\theta_0)$ whenever $\mathcal{L}(\theta_0) > 0$, and the globally bounded $\theta_0 \neq 0$ counterexample `not_small_lambda_of_nonzero_init`.
- [`ContinuousFlow.lean`](Papers/arxiv_2403_05293/ContinuousFlow.lean): Small-$\lambda$ non-vanishing balancedness (`prop_small_lambda_finite`, `prop_small_lambda`, `prop_small_lambda_of_zero_init`), `lemma_gradient_integral`, and second-order time-varying mirror flow (`prop_second_order_mirror_flow`, `prop_second_order_mirror_flow_of_pos`).
- [`PoleCrossing.lean`](Papers/arxiv_2403_05293/PoleCrossing.lean): Well-definedness of `mgfOmegaPlus`/`mgfOmegaMinus`, `mgfBigLambdaPlus`/`mgfBigLambdaMinus`, `mgfIPlus`/`mgfIMinus`, and `mgfPerturbedInit` across zero crossings (`lemma_integral_quantities`), and `balancedness_limit_eq_mgf`.
- [`ContinuousBias.lean`](Papers/arxiv_2403_05293/ContinuousBias.lean): Section 3.2 Footnote 1 (`balancedness_zero_pos_of_limit_pos`), Theorem 1 (`thm_main_mgf_general`, `thm_main_mgf_general_of_bounded`), Corollary 2 (`cor_main_mgf`, `cor_main_mgf_of_small_lambda`), strict-inequality counterexamples (`not_main_mgf_strict_of_interpolator_init`, `not_main_mgd_strict_of_interpolator_init_dimTwo`), and Appendix C.3 generalization equivalences (`consequences_bregman_div_equiv_hyperbolicEntropy`, `consequences_mgf_bregman_equiv_hyperbolicEntropy`, plus counterexamples `not_consequences_bregman_div_equiv_without_lower_bound` and `not_consequences_mgf_bregman_equiv_small_init_without_scale_bounds`).
- [`SmallLambdaLaw.lean`](Papers/arxiv_2403_05293/SmallLambdaLaw.lean): Appendix C.5 small-$\lambda$ balancedness asymptotics (`deriv_div_wPlus_sq_decomp`, `deriv_div_wMinus_sq_decomp`, `integral_sq_add_isEquivalent_of_tendsto_ratio_zero`, `behavior_of_delta_asymptotics`), Erratum #4 refutation (`not_behavior_of_delta_squared_of_assumptions`), and $d = 2 > n = 1$ MGF non-vacuity and zero-feature sharpness witness (`mgf_non_vacuity_and_zero_feature_witness`).
- [`SmallLambdaWitness.lean`](Papers/arxiv_2403_05293/SmallLambdaWitness.lean): Explicit $d = 2 > n = 1$ MGF trajectory family (`behavior_of_delta_non_vacuity_and_squared_counterexample`) jointly inhabiting all 11 hypotheses of `behavior_of_delta_asymptotics` and refuting the main-text squared display (`Sections/Implicit_Bias.tex:176`).
- [`DiscreteTrajectory.lean`](Papers/arxiv_2403_05293/DiscreteTrajectory.lean): Explicit SMGD recursion (`smgdU`, `smgdV`), multivariate polynomial non-vanishing for Lebesgue-almost all $(\gamma, \beta)$ (`ae_smgd_wPlus_wMinus_ne_zero`), convergence to an interpolator (`smgd_limit_mem_interpolatorSet`), and complex-logarithm time-varying momentum mirror descent (`mgd_mirror_descent_rec`).
- [`DiscreteTime.lean`](Papers/arxiv_2403_05293/DiscreteTime.lean): Appendix E scale convergence (`lemma_convergence_alpha`), Lemma 2 (`lemma_discrete_I`), `balancedness_limit_eq`, Theorem 2 (`thm_main_mgd_general`), Corollary 3 (`cor_main_mgd`), sharpness counterexample (`not_main_mgd_strict_of_interpolator_init`), Appendix D.2 link and safe-check limits (`isEquivalent_bregmanRatioDiv_nhds_one`, `tendsto_exp_neg_sub_div_mgfLambda_div_rpow`), and intended-domain SMGD non-vacuity witness (`smgd_non_vacuity_witness`).

### Reusable Mathematical Foundations (`PaperLib/Optimization/FirstOrder/`)

- `PaperLib/Optimization/FirstOrder/HeavyBallFlow.lean`: First-order linear ODE convolution and $L^\infty$/$L^1$ regularity (`ode_convolution_*`, `ode_regularity_*`), `IsHeavyBallFlowAB` / `IsHeavyBallFlow` on normed/inner-product spaces, smoothness bootstrap, energy dissipation, stationarity under boundedness, and bounded real-analytic convergence via Łojasiewicz gradient inequality (`tendsto_heavyBallFlow_of_analyticOnNhd`).
- `PaperLib/Optimization/FirstOrder/HyperbolicEntropy.lean`: Hyperbolic entropy `Optimization.hyperbolicEntropy`, Euclidean gradient `Optimization.gradHyperbolicEntropy`, strict convexity, Bregman divergence `Optimization.hyperbolicBregmanDiv`, Bregman projection uniqueness (`Optimization.hyperbolicBregmanDiv_unique_minimizer`), small-scale $\ell_1$ asymptotic equivalence (`Optimization.isEquivalent_hyperbolicEntropy_nhdsGT_zero`, `Optimization.tendsto_hyperbolicEntropy_div_l1`), Bregman-to-entropy equivalence, and prefactor sharpness (`Optimization.not_isEquivalent_hyperbolicEntropy_finTwo_quarter`).

## Paper-to-Lean Correspondence

| Paper Location | Statement / Object | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Sec. 2 | MGF backward/central discretisation = MGD | `prop_discretisation`, `isMGFDiscretisation_iff_isMGDTrajectory` | `Discretisation.lean` |
| Sec. 2 | Acceleration rule & $\beta^\rho$ Taylor error | `cor_speedup`, `accelBeta_sub_rpow_isBigO` | `Discretisation.lean` |
| Sec. 3 (`\cite{alvarez_convex_heavy_ball}`) | Least-squares MGF limit & effective init | `prop_alvarez_least_squares_mgf`, `prop_alvarez_pythagoras` | `Discretisation.lean` |
| Sec. 3 (Def., `Implicit_Bias.tex:42`) | Balancedness $\Delta_t = \lvert u_t^2 - v_t^2 \rvert$ | `balancedness`, `balancedness_def`, `balancedness_ofLp` | `Defs.lean` |
| Sec. 3 (Footnote 1, `Implicit_Bias.tex:39`) | $\Delta_\infty > 0 \implies \Delta_0 > 0$ | `balancedness_zero_pos_of_limit_pos` | `ContinuousBias.lean` |
| Sec. 3.1 | Gradient flow hyperbolic-Bregman bias | `gf_implicit_bias`, `isDLNGFSolution_balancedness_eq` | `GFAndODE.lean` |
| Sec. 3.2 | Assumption 1 (bounded MGF trajectory) | Explicit binder `(hbdd : ∃ R, ∀ t ≥ 0, ‖u t‖ ≤ R ∧ ‖v t‖ ≤ R)` | `GFAndODE.lean`, `ContinuousBias.lean` |
| Sec. 3.2 | Assumption 2 ($\Delta_{\infty, i} > 0$) | Explicit binder `(hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i)` | `ContinuousFlow.lean`, `PoleCrossing.lean`, `ContinuousBias.lean` |
| Sec. 3.2 | Lemma 1: finiteness of $\Omega_\pm, \Lambda_\pm$ | `lemma_integral_quantities`, `mgfOmegaPlus`, `mgfOmegaMinus` | `PoleCrossing.lean` |
| Sec. 3.2 | Theorem 1: MGF interpolator & Bregman bias | `thm_main_mgf_general`, `thm_main_mgf_general_of_bounded` | `ContinuousBias.lean` |
| Sec. 3.3 | Corollary 2: positive-$\Delta_t$ MGF bias | `cor_main_mgf`, `cor_main_mgf_of_small_lambda`, `not_main_mgf_strict_of_interpolator_init` | `ContinuousBias.lean` |
| Sec. 3.3 | Proposition 3: small-$\lambda$ positive $\Delta_t$ | `prop_small_lambda_of_zero_init`, `prop_small_lambda_finite`, `isDLNMGFSolution_integral_abs_deriv_sq_sub_lt`, `not_small_lambda_of_nonzero_init` | `ContinuousFlow.lean`, `SmallLambdaEnergy.lean` |
| Sec. 3.3 | Small-$\lambda$ balancedness asymptotics | `behavior_of_delta_asymptotics`, `not_behavior_of_delta_squared_of_assumptions`, `behavior_of_delta_non_vacuity_and_squared_counterexample`, `mgf_non_vacuity_and_zero_feature_witness` | `SmallLambdaLaw.lean`, `SmallLambdaWitness.lean` |
| Sec. 3.4 | Proposition 4 & App. C.2 mirror flow | `prop_second_order_mirror_flow`, `prop_second_order_mirror_flow_of_pos` | `ContinuousFlow.lean` |
| Sec. 4 | Discrete convergence assumption | Explicit binders `(hu : Tendsto u atTop (𝓝 uInf))` / `hv` | `DiscreteTrajectory.lean`, `DiscreteTime.lean` |
| Sec. 4 | Discrete nonzero $\Delta_\infty$ assumption | Explicit binder `(hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i)` | `DiscreteTrajectory.lean`, `DiscreteTime.lean` |
| Sec. 4 | Lemma 2: convergence of $S_+, S_-$ | `lemma_discrete_I`, `ae_smgd_wPlus_wMinus_ne_zero` | `DiscreteTime.lean`, `DiscreteTrajectory.lean` |
| Sec. 4 | Theorem 2: SMGD interpolator & Bregman bias | `thm_main_mgd_general`, `balancedness_limit_eq` | `DiscreteTime.lean` |
| Sec. 4 | Corollary 3: constant-sign SMGD bias | `cor_main_mgd`, `not_main_mgd_strict_of_interpolator_init`, `smgd_non_vacuity_witness` | `DiscreteTime.lean`, `ContinuousBias.lean` |
| App. A (`\label{mpv}` & central diff.) | Modified Cauchy PV & central scheme | `HasModifiedPVAtPole`, `HasModifiedPVOn`, `IsMGFCentralDiscretisation` | `ModifiedPrincipalValue.lean`, `MultiPolePV.lean`, `Discretisation.lean` |
| App. B | $(w_+, w_-)$ ODE & SMGD recursions | `IsDLNMGFSolution.wPlus_ode`, `IsSMGDTrajectory.wPlus_rec` | `Defs.lean` |
| App. C.1 | Bounded real-analytic MGF convergence | `mgf_converges_of_bounded`, `Optimization.tendsto_heavyBallFlow_of_analyticOnNhd` | `GFAndODE.lean`, `HeavyBallFlow.lean` |
| App. C.2 | Gradient integral limit & $w_\pm$ bounds | `lemma_gradient_integral` | `ContinuousFlow.lean` |
| App. C.3 | Pole-crossing integrals & `fig:app:integral_decomposition` | `scalar_pole_crossing_package`, `balancedness_limit_eq_mgf` | `ScalarZeros.lean`, `PoleCrossing.lean` |
| App. C.3 | Small-$\alpha$ Bregman-to-entropy equivalence | `consequences_bregman_div_equiv_hyperbolicEntropy`, `consequences_mgf_bregman_equiv_hyperbolicEntropy`, `not_consequences_bregman_div_equiv_without_lower_bound`, `not_consequences_mgf_bregman_equiv_small_init_without_scale_bounds` | `ContinuousBias.lean` |
| App. D | Complex-log time-varying mirror descent | `mgd_mirror_descent_rec`, `discretePhi` | `DiscreteTrajectory.lean` |
| App. D.2 (`Discrete-Time_Theorems.tex:188`) | Continuous-time link & safe-check | `isEquivalent_bregmanRatioDiv_nhds_one`, `tendsto_exp_neg_sub_div_mgfLambda_div_rpow` | `DiscreteTime.lean` |
| App. E | Convergence of $\alpha_{\pm, N}$ | `lemma_convergence_alpha` | `DiscreteTime.lean` |
| App. E | $\psi_\Delta(\theta) \sim (1/2) \sum \ln(1/\Delta_i) \lvert\theta_i\rvert$ | `Optimization.isEquivalent_hyperbolicEntropy_nhdsGT_zero`, `Optimization.tendsto_hyperbolicEntropy_div_l1` | `HyperbolicEntropy.lean` |
| App. E | First-order ODE convolution formulas | `Optimization.ode_convolution_solution`, `Optimization.ode_convolution_integral` | `HeavyBallFlow.lean` |
| App. E | First-order ODE $L^\infty$/$L^1$/limit regularity | `Optimization.ode_regularity_linfty`, `Optimization.ode_regularity_integrableOn`, `Optimization.ode_regularity_tendsto_zero`, `Optimization.exists_ode_unbounded_of_neg_lam` | `HeavyBallFlow.lean` |

*(Note: App. E labels `\label{entropy_asymptotics}`, `\label{app:lemma:convergence_alpha}` live in `Appendix_Sections/Technical_Lemmas.tex`, labelled Section E in the compiled paper.)*

## Formalization Notes

### Verified Mathematical Errata for `arXiv:2403.05293v1`

Every entry below documents a mathematical discrepancy identified in the compiled source of Hristo Papazov, Scott Pesme, and Nicolas Flammarion, *Leveraging Continuous Time to Understand Momentum When Training Diagonal Linear Networks* (`arXiv:2403.05293v1`), together with a compiling Lean counterexample satisfying all stated hypotheses and the corresponding repaired formalization.

---

### 1. Missing $\theta_0 = 0$ (or Loss Bound) Hypothesis in Proposition 3

- **Source location**: `Sections/Implicit_Bias.tex:163-165`; proof at `Appendix_Sections/Technical_Lemmas.tex:101-133`.
- **Source statement**: For $\lambda \le \frac{n}{\|y\|_2^2} \min_{i \le d} \Delta_{0,i}$, the balancedness never vanishes: $\Delta_t \neq 0$ for all $t \in [0, +\infty]$.
- **Issue**: Line 104 of `Appendix_Sections/Technical_Lemmas.tex` replaces $\mathcal{L}(\theta_0)$ in the Lyapunov energy conservation law $\mathcal{L}(\theta_t) + \frac{\lambda}{2}\|\dot{w}_t\|_2^2 + \int_0^t \|\dot{w}_s\|_2^2\,ds = \mathcal{L}(\theta_0)$ by $\frac{\|y\|_2^2}{2n} = \mathcal{L}(0)$, which implicitly assumes $\theta_0 = u_0 \odot v_0 = 0$ (as in the uniform initialization $u_0 = \alpha\mathbf{1}, v_0 = 0$, whereas Section 3 only assumes $\dot{u}_0 = \dot{v}_0 = 0$ and $\Delta_{0,i} > 0$). When $\theta_0 \neq 0$, $\mathcal{L}(\theta_0)$ can be arbitrarily larger than $\frac{\|y\|_2^2}{2n}$ and balancedness can cross zero even when $\lambda \le \frac{n}{\|y\|_2^2} \min_i \Delta_{0,i}$. Once $\theta_0 = 0$ (or $2\lambda \mathcal{L}(\theta_0) \le \Delta_{0,i}$) and $\Delta_{0,i} > 0$ hold, `isDLNMGFSolution_integral_abs_deriv_sq_sub_lt` ([`SmallLambdaEnergy.lean`](Papers/arxiv_2403_05293/SmallLambdaEnergy.lean)) shows $\int_0^\infty |\dot{u}_i(s)^2 - \dot{v}_i(s)^2|\,ds < \mathcal{L}(\theta_0)$ strictly whenever $\mathcal{L}(\theta_0) > 0$, so the non-strict bound already guarantees a uniform positive lower bound $c > 0$ on $\Delta_{t,i}$ for all $t \in [0, \infty]$. (Also implicitly $y \neq 0$, $n > 0$, and $\lambda > 0$.)
- **Verified counterexample**: `Papers.arxiv_2403_05293.not_small_lambda_of_nonzero_init` in [`SmallLambdaEnergy.lean`](Papers/arxiv_2403_05293/SmallLambdaEnergy.lean) constructs $n = 1, d = 2$, $x_1 = (1, 0)$, $y_1 = 1$, $\lambda = 1$, $u_0 = (801 / 40, 2)$, $v_0 = (799 / 40, 0)$, whose MGF trajectory satisfies all standing assumptions including Assumption 1 (global boundedness on $[0, \infty)$), has $\Delta_{0,0} = 2$, $\Delta_{0,1} = 4$, and $\lambda = 1 \le 2 = \frac{n}{\|y\|_2^2}\min_i \Delta_{0,i}$, yet $\Delta_{t,0} = 0$ at some $t \in [0, 1 / 6]$.
- **Repaired formalization**:
  - Strict energy bound (`SmallLambdaEnergy.lean`): `isDLNMGFSolution_integral_abs_deriv_sq_sub_lt`.
  - General initialization (`ContinuousFlow.lean`): `prop_small_lambda_finite` (under $2\lambda \mathcal{L}(\theta_0) \le \Delta_{0,i}$, giving a uniform lower bound $c > 0$ with $c \le \Delta_{t,i}$ for all $t \ge 0$) and `prop_small_lambda`.
  - Zero-predictor case $\theta_0 = 0$: `prop_small_lambda_of_zero_init` (`ContinuousFlow.lean`, $\le$, uniform lower bound $c > 0$ for all $t \ge 0$) and `cor_main_mgf_of_small_lambda` (`ContinuousBias.lean`, $\le$).

---

### 2. Leading Constant $1/4$ vs. $1/2$ in the Hyperbolic Entropy Asymptotic

- **Source location**: `Appendix_Sections/Technical_Lemmas.tex:11-16`.
- **Source statement**: $\psi_\Delta(\theta) \sim_{\Delta \to 0} \frac{1}{4} \sum_{i=1}^d \ln\bigl(\frac{1}{\Delta_i}\bigr) |\theta_i|$ for
  $\psi_\Delta(\theta) = \frac{1}{4}\sum_{i=1}^d \bigl(2\theta_i \operatorname{arsinh}(2\theta_i / \Delta_i) - \sqrt{4\theta_i^2 + \Delta_i^2} + \Delta_i\bigr)$.
- **Issue**: Because $\operatorname{arsinh}(x) \sim_{|x|\to\infty} \operatorname{sgn}(x)\ln|x|$, the dominant term $2\theta_i \operatorname{arsinh}(2\theta_i/\Delta_i)$ is asymptotically $2|\theta_i|\ln(1/\Delta_i)$. Multiplying by the outer factor $\frac{1}{4}$ yields prefactor $\frac{1}{2}$, not $\frac{1}{4}$ (consistent with $\nabla\psi_\Delta(\theta) = \frac{1}{2}\operatorname{arsinh}(2\theta/\Delta)$ at `Appendix_Sections/Continuous-Time_Theorems.tex:458`).
- **Verified counterexample**: `Optimization.tendsto_hyperbolicEntropy_finTwo_div_quarter_l1` and `Optimization.not_isEquivalent_hyperbolicEntropy_finTwo_quarter` in [`PaperLib/Optimization/FirstOrder/HyperbolicEntropy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/HyperbolicEntropy.lean) prove that for $\theta = (1, -2) \in \mathbb{R}^2$, the ratio of $\psi_{(\delta,\delta)}(\theta)$ to $\frac{1}{4}\sum_i \ln(1/\delta)|\theta_i|$ converges to $2 \neq 1$ as $\delta \to 0^+$, refuting the $1/4$ asymptotic equivalence.
- **Repaired formalization**: `Optimization.isEquivalent_hyperbolicEntropyCoord_nhdsGT_zero`, `Optimization.isEquivalent_hyperbolicEntropy_nhdsGT_zero`, and `Optimization.tendsto_hyperbolicEntropy_div_l1` in `PaperLib/Optimization/FirstOrder/HyperbolicEntropy.lean` establish the sharp equivalence with exact prefactor $\frac{1}{2}$ (including at $\theta = 0$).

---

### 3. Strict Inequality $\Delta_\infty < \Delta_0$ Requires Coordinatewise Non-Stationarity in Corollary 2 and Corollary 3

- **Source locations**:
  - Corollary 2: `Sections/Implicit_Bias.tex:153-159`, proved at `Appendix_Sections/Continuous-Time_Theorems.tex:494-499`.
  - Corollary 3: `Sections/Implicit_Bias.tex:269-271`, proved at `Appendix_Sections/Discrete-Time_Theorems.tex:178-182`.
- **Source statements**: Assuming $\lambda > 0$ and $\Delta_t \neq 0$ on $[0, \infty]$ (Corollary 2), or $\gamma, \beta > 0$ and no sign changes of $w_{\pm,k}$ (Corollary 3), both corollaries assert strict decrease $\Delta_\infty < \Delta_0$ (interpreted coordinatewise per `Sections/Implicit_Bias.tex:50`).
- **Issue**: Non-vanishing balancedness (or constant signs of $w_{\pm,k}$) only ensures non-negativity of the integrands / Bregman ratio sums, giving $\Delta_{\infty, i} \le \Delta_{0, i}$ coordinatewise. Whenever coordinate $i$ remains stationary along the trajectory—for instance, if $(u_0, v_0)$ initializes at an interpolator $\theta_0 \in \mathcal{S}$, or even outside $\mathcal{S}$ when a feature coordinate satisfies $(x_j)_i = 0$ for all $j \in [n]$—we have $\dot{w}_{\pm, t, i} \equiv 0$ (resp. $w_{\pm, k, i} \equiv w_{\pm, 0, i}$), hence $I_{\pm, i} = 0$ (resp. $S_{\pm, i} = 0$) and $\Delta_{\infty, i} = \Delta_{0, i} > 0$.
- **Verified counterexamples**:
  - `Papers.arxiv_2403_05293.not_main_mgf_strict_of_interpolator_init` and `Papers.arxiv_2403_05293.not_main_mgd_strict_of_interpolator_init_dimTwo` in [`ContinuousBias.lean`](Papers/arxiv_2403_05293/ContinuousBias.lean) ($d = 2 > n = 1$, $x_1 = (1, 1), y_1 = 2$, $u_0 = (2, 1), v_0 = (1, 0)$).
  - `Papers.arxiv_2403_05293.not_main_mgd_strict_of_interpolator_init` in [`DiscreteTime.lean`](Papers/arxiv_2403_05293/DiscreteTime.lean).
  - `Papers.arxiv_2403_05293.mgf_non_vacuity_and_zero_feature_witness` in [`SmallLambdaLaw.lean`](Papers/arxiv_2403_05293/SmallLambdaLaw.lean) ($d = 2 > n = 1$ away from $\mathcal{S}$, $x_1 = (1, 0), y_1 = 0$, $u_0 = (2, 2), v_0 = (1, 0), \lambda = 1/16$): coordinate $0$ satisfies $\Delta_{\infty, 0} < \Delta_{0, 0}$, whereas the zero-feature coordinate $1$ satisfies $\Delta_{\infty, 1} = \Delta_{0, 1}$.
- **Repaired formalization**: `cor_main_mgf` (`ContinuousBias.lean`) and `cor_main_mgd` (`DiscreteTime.lean`) prove $\Delta_{\infty, i} \le \Delta_{0, i}$ for all coordinates $i$, and strict inequality $\Delta_{\infty, i} < \Delta_{0, i}$ on every coordinate $i$ where the trajectory sees at least one nonzero gradient ($\exists t \ge 0,\ (\nabla \mathcal{L}(\theta_t))_i \neq 0$ for MGF; $\exists k \ge 1,\ (\nabla \mathcal{L}_{\mathcal{B}_k}(\theta_k))_i \neq 0$ for SMGD). *(In addition, `cor_main_mgf` explicitly assumes trajectory convergence and `cor_main_mgd` takes $\beta \in (0, 1)$ per Section 4.)*

---

### 4. Spurious Squares in the Section 3.3 Small-$\lambda$ Law Display (`Sections/Implicit_Bias.tex:176`)

- **Source location**: Main-text display at `Sections/Implicit_Bias.tex:176` vs. derivation at `Appendix_Sections/Continuous-Time_Theorems.tex:529-536`.
- **Source display**: `Sections/Implicit_Bias.tex:176` states
  $$\Delta_\infty^2 \underset{\lambda \to 0}{\approx} \Delta_0^2 \odot \exp\Bigl(-2\lambda \int_0^\infty \nabla\mathcal{L}(\theta_s)^2\,ds\Bigr),$$
  whereas `Appendix_Sections/Continuous-Time_Theorems.tex:535` states
  $$\Delta_\infty \underset{\lambda \to 0}{\approx} \Delta_0 \exp\Bigl(-2\lambda \int_0^\infty \nabla\mathcal{L}(\theta_s^{(\lambda)})^2\,ds\Bigr).$$
- **Issue**: By Corollary 2,
  $\Delta_\infty = \Delta_0 \odot \exp\bigl(-\lambda \int_0^\infty [(\dot{w}_{+,t}/w_{+,t})^2 + (\dot{w}_{-,t}/w_{-,t})^2]\,dt\bigr)$.
  Since Appendix C.5 shows both $(\dot{w}_{+,t}/w_{+,t})^2$ and $(\dot{w}_{-,t}/w_{-,t})^2$ have $L^2(0,\infty)$-norm asymptotic to $\int_0^\infty \nabla\mathcal{L}(\theta_s)^2\,ds$ as $\lambda \to 0^+$, the exponent is $-2\lambda \int_0^\infty \nabla\mathcal{L}(\theta_s)^2\,ds$ for $\Delta_\infty / \Delta_0$ (the squared version $\Delta_\infty^2 / \Delta_0^2$ has $-4\lambda$ in the exponent, yielding an asymptotic exponent ratio of $2 \neq 1$).
- **Verified counterexamples**:
  - `Papers.arxiv_2403_05293.not_behavior_of_delta_squared_of_assumptions` in [`SmallLambdaLaw.lean`](Papers/arxiv_2403_05293/SmallLambdaLaw.lean) proves under the hypotheses of `behavior_of_delta_asymptotics` that $-\lambda^{-1}\ln((\Delta_{\infty,i}/\Delta_{0,i})^2) / \bigl(2\int_0^\infty (\nabla\mathcal{L}(\theta_t))_i^2\,dt\bigr) \to 2 \neq 1$, refuting the squared asymptotic equivalence.
  - `Papers.arxiv_2403_05293.behavior_of_delta_non_vacuity_and_squared_counterexample` in [`SmallLambdaWitness.lean`](Papers/arxiv_2403_05293/SmallLambdaWitness.lean) constructs an explicit $d = 2 > n = 1$ MGF family ($x_1 = (1, 0), y_1 = 0, u_0 = (2, 2), v_0 = (1, 0), \lambda \in (0, 1/16)$) satisfying all 11 hypotheses of `behavior_of_delta_asymptotics` at coordinate $0$ and proving the ratio limit $2 \neq 1$.
- **Repaired formalization**: `behavior_of_delta_asymptotics` in [`SmallLambdaLaw.lean`](Papers/arxiv_2403_05293/SmallLambdaLaw.lean) formalizes the exact Appendix C.5 asymptotic equivalences, including
  $-\lambda^{-1}\ln(\Delta_{\infty, i} / \Delta_{0, i}) \sim_{\lambda \to 0^+} 2 \int_0^\infty (\nabla\mathcal{L}(\theta_t))_i^2\,dt$. *(Note also the minor typo on `Appendix_Sections/Continuous-Time_Theorems.tex:527`, which omits $\nabla$ in the cross term $\pm 2\lambda \mathcal{L}(\theta_t^{(\lambda)})(\ddot{w}/w)$; the corrected identity with $\nabla\mathcal{L}$ is proved in `deriv_div_wPlus_sq_decomp` and `deriv_div_wMinus_sq_decomp`.)*

---

### 5. Missing $\Omega(\alpha^2)$ (or $|\tilde{\theta}_0| = O(\Delta_\infty)$) Lower Bound in Appendix C.3

- **Source location**: `Appendix_Sections/Continuous-Time_Theorems.tex:460,467,469` (`\label{consequences}`, equation `\eqref{eq:MGF_approx}`).
- **Source statement**: Writing $\Delta_\infty = O(\alpha^2)$ and $|\tilde{\theta}_0| = O(\alpha^2)$ (and asserting at line 469 that $|\tilde{\theta}_0| \ll |\theta^\star|$ alone suffices), Appendix C.3 deduces that $D_{\psi_{\Delta_\infty}}(\theta^\star, \tilde{\theta}_0) \sim_{\alpha \to 0^+} \psi_{\Delta_\infty}(\theta^\star)$ as $\alpha \to 0^+$.
- **Issue**: Line 467 claims $\operatorname{arsinh}(2\tilde{\theta}_{0,i} / \Delta_{\infty,i}) = O(1)$ solely from the upper bounds $\Delta_\infty = O(\alpha^2)$ and $|\tilde{\theta}_0| = O(\alpha^2)$. When $|\tilde{\theta}_{0,i}| / \Delta_{\infty,i} \to \infty$ as $\alpha \to 0^+$ (for instance, because $\Delta_{\infty,i}(\alpha) \ll \alpha^2$ while $|\tilde{\theta}_{0,i}(\alpha)| \sim \alpha^2$, or on an MGF trajectory with $|\tilde{\theta}_{0,i}| = \Theta(1)$ and $\Delta_{\infty,i} = \alpha^2$), the cross term $-\langle \nabla\psi_{\Delta_\infty}(\tilde{\theta}_0), \theta^\star \rangle = -\frac{1}{2}\sum_i \operatorname{arsinh}(2\tilde{\theta}_{0,i}/\Delta_{\infty,i})\theta^\star_i$ is of leading order $\Theta(\ln(1/\alpha))$ rather than $O(1)$ and shifts the ratio $D_{\psi_{\Delta_\infty}}(\theta^\star, \tilde{\theta}_0)/\psi_{\Delta_\infty}(\theta^\star)$ away from $1$.
- **Verified counterexamples**:
  - `Papers.arxiv_2403_05293.not_consequences_bregman_div_equiv_without_lower_bound` in [`ContinuousBias.lean`](Papers/arxiv_2403_05293/ContinuousBias.lean): for $d = 1$, $\theta^\star = (1)$, $\Delta(\alpha) = (\alpha^4)$, and $\theta_0(\alpha) = (\alpha^2)$, all upper-bound assumptions hold ($\Delta > 0$, $\Delta \le \alpha^2$, $|\theta_0| \le \alpha^2$, and $|\theta_0|/|\theta^\star| \to 0$), yet $D_{\psi_\Delta}(\theta^\star, \theta_0) / \psi_\Delta(\theta^\star) \to 1 / 2 \neq 1$.
  - `Papers.arxiv_2403_05293.not_consequences_mgf_bregman_equiv_small_init_without_scale_bounds` in [`ContinuousBias.lean`](Papers/arxiv_2403_05293/ContinuousBias.lean): along an explicit $d = 2 > n = 1$ constant interpolator MGF family ($x_1 = (1, 1), y_1 = 1/100, \theta^\star = (1, -99/100) \in \mathcal{S}$, $|\tilde{\theta}_{0,i}| \le 1/100 < |\theta^\star_i|$, $\Delta_\infty(\alpha) = (\alpha^2, \alpha^2)$), we have $D_{\psi_{\Delta_\infty}}(\theta^\star, \tilde{\theta}_0)/\psi_{\Delta_\infty}(\theta^\star) \to 99 / 199 \neq 1$, disproving the line 469 claim that $|\tilde{\theta}_0| \ll |\theta^\star|$ alone suffices.
- **Repaired formalization**: `consequences_bregman_div_equiv_hyperbolicEntropy` and `consequences_mgf_bregman_equiv_hyperbolicEntropy` in [`ContinuousBias.lean`](Papers/arxiv_2403_05293/ContinuousBias.lean) prove the asymptotic equivalence with the matching scale lower bound $c_1 \alpha^2 \le \Delta_{\infty,i}(\alpha)$ explicitly assumed.

---

### 6. Missing $\lambda > 0$ Sign Hypothesis in Appendix E Lemma

- **Source location**: `Appendix_Sections/Technical_Lemmas.tex:56-67`.
- **Source statement**: For $f : \mathbb{R}_{\ge 0} \to \mathbb{R}$ differentiable and $g : \mathbb{R}_{\ge 0} \to \mathbb{R}$ continuous satisfying $\lambda \dot{f}(t) + f(t) + g(t) = 0$ for some $\lambda \neq 0$, if $g \in L^\infty$ then $f \in L^\infty$; if $g \in L^1$ then $f \in L^1$; and if $\lim_{t\to\infty} g(t) = 0$ then $\lim_{t\to\infty} f(t) = 0$ (with $\int_0^\infty f = -\int_0^\infty g$ when $f(0) = 0$).
- **Issue**: The exponential damping factor $e^{-t/\lambda}$ in the convolution representation decays only when $\lambda > 0$; when $\lambda < 0$ it grows exponentially, so bounded (or even integrable/vanishing) forcing $g$ produces exponentially diverging solutions $f$.
- **Verified counterexample**: `Optimization.exists_ode_unbounded_of_neg_lam` in [`PaperLib/Optimization/FirstOrder/HeavyBallFlow.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/HeavyBallFlow.lean) constructs $\lambda = -1 < 0$, $g(t) \equiv 1 \in L^\infty([0, \infty))$, and $f(t) = e^t - 1$ satisfying $f(0) = 0$ and $\lambda \dot{f}(t) + f(t) + g(t) = 0$ for all $t \ge 0$, yet $f$ is unbounded on $[0, \infty)$.
- **Repaired formalization**: `Optimization.ode_regularity_linfty`, `Optimization.ode_regularity_l1_interval`, `Optimization.ode_regularity_integrableOn`, `Optimization.ode_regularity_tendsto_zero`, and `Optimization.ode_regularity_integral_eq_neg` in `PaperLib/Optimization/FirstOrder/HeavyBallFlow.lean` establish all stated conclusions under the sharp hypothesis $\lambda > 0$.
