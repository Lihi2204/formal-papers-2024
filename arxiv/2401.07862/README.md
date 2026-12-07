# Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic PDE

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maxence Lamarque, Luke Bhan, Yuanyuan Shi, and Miroslav Krstic, *"Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic PDE"* (`arXiv:2401.07862v1`).

## Source & Attribution

- **Title**: *Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic PDE*
- **Author(s)**: Maxence Lamarque, Luke Bhan, Yuanyuan Shi, Miroslav Krstic
- **Copyright**: Copyright © 2024 Maxence Lamarque, Luke Bhan, Yuanyuan Shi, Miroslav Krstic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.07862 (`arXiv:2401.07862v1`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Status

- **Formalized scope**: Every theorem, lemma, backstepping kernel construction, target PDE transformation, Lyapunov stability proof, and passive-identifier stability proof in Sections 1–6 and Appendices A–C of `Adaptive-DeepONet-Automatica.tex` (`arXiv:2401.07862v1`) is formalized inside `namespace Papers.arxiv_2401_07862` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Empirical / simulation material**: Section 7 (`Simulations`, lines 1190–1255, numerical upwind discretization, DeepXDE training timings in Table 1, and Figures 1–3) and Section 8 (`Conclusion`, lines 1258–1260) contain numerical experiments and prose commentary rather than formal mathematical claims and are omitted.

## Formalization Notes

1. **$C^0$ pair approximation vs. branch $C^1$ differentiability in Theorem 3, Lemma 3, and Theorem 4** (`Adaptive-DeepONet-Automatica.tex`, lines 397–405 `\label{theorem:NO_k}` / `\label{eq:khat_property}`, lines 417 & 463 `\label{thm-main}`, lines 608–633 `\label{lemma:V_bound}`, line 665 `\label{eq:kt_weak_bound}`):
   - `\label{theorem:NO_k}` supplies an uncoupled pair of $C^0$ neural operators $(\hat{\mathcal{K}}, \hat{\mathcal{K}}_1)$ approximating $(\mathcal{K}, \mathcal{K}_1)$ uniformly on $H_{M,K}$, whereas the proof of `\label{lemma:V_bound}` at `\label{eq:kt_weak_bound}` (line 665) differentiates $\hat{k}(\cdot, t) = \hat{\mathcal{K}}(\hat{\beta}(\cdot, t))$ in time and bounds $\|\hat{k}_t(t)\| \le M \|\hat{\beta}_t(t)\| + \varepsilon$ as though $\hat{k}_t$ agreed with $\hat{\mathcal{K}}_1(\hat{\beta}, \hat{\beta}_t)$. Moreover, `\label{thm-main}` (line 463) keeps $\hat{\beta}_t(\cdot, t)$ in the fixed compact set $H = H_{M,K}$ without recording $B \le M$ when $H$ is shared with the $B$-projected estimate.
   - `Papers.arxiv_2401_07862.not_lyapunov_vdot_bound_of_theorem_NO_k_only` (`Papers/arxiv_2401_07862/LyapunovCounterexample.lean`) exhibits a single-hidden-layer `Real.tanh` `DeepONet` pair satisfying `\label{eq:khat_property}` and all hypotheses of `\label{lemma:V_bound}` (with $\hat{k}_t$ given by the actual time chain rule of $\hat{\mathcal{K}}$) for which $\dot{V}(0) > 0$, refuting `\label{eq-bound-Vdot}` under $C^0$-only pair approximation.
   - `Papers.arxiv_2401_07862.exists_c1_deeponet_approx_kernel` (`Papers/arxiv_2401_07862/C1KernelDeepONet.lean`) proves that a single `Real.tanh` `DeepONet` simultaneously approximates $\mathcal{K}(\alpha)$ in supremum norm and $\mathcal{K}_1(\alpha, \alpha_1)$ via the directional Fréchet derivative of its branch realization, supplying the exact time-derivative estimate (`lyapunov_vdot_bound`) needed for Theorem 4 (`lyapunov_adaptive_stability_of_deeponet`, `lyapunov_adaptive_stability`) with explicit `B ≤ M`.

2. **Omitted factors in the $L^2$ derivative bound for Barbalat's lemma** (`Adaptive-DeepONet-Automatica.tex`, line 793 `\label{eq:w_l2_bound}`):
   - `\label{eq:w_l2_bound}` omits a factor of $2$ on $w^2(0, t)/2$ (from $\frac{d}{dt}\|w\|^2 = 2\int_0^1 w w_t\,dx$) and omits $|w(0, t)|$ on $2B\|w(t)\|$.
   - `Papers.arxiv_2401_07862.not_w_l2_deriv_bound_literal` (`Papers/arxiv_2401_07862/LyapunovWitnesses.lean`) constructs a smooth closed-loop solution ($B = 1/100$, $c = 1$, $\hat{k} = 0$, $u(x, t) = (1 - (x + t))^{10}\mathbf{1}_{x+t\le 1}$) satisfying all standing and Lyapunov hypotheses while having $|\frac{d}{dt}\|w\|^2(0)| = 1$ strictly above the literal right-hand side of line 793.
   - `Papers.arxiv_2401_07862.w_l2_deriv_bound_of_vdot` and `Papers.arxiv_2401_07862.lyapunov_stability_of_vdot` (`Papers/arxiv_2401_07862/LyapunovStability.lean`) establish the exact bound on $\frac{d}{dt}\|w(t)\|^2$ with the sharp coefficients (`w(0, t)^2 + 2 B |w(0, t)| ‖w(t)‖ + ...`) and complete the Barbalat convergence proof.

3. **Spatial regularity of $C^0$ kernels in target-system derivations** (`Adaptive-DeepONet-Automatica.tex`, Appendix B line 1406 `\label{eq:wx_appendix}` and Appendix C line 1458 `\label{eq:wx_identifier_computations}`):
   - Both appendices formally differentiate $\hat{k}$ or $\breve{k}$ in $x$ and integrate by parts, although Lemma 1 and Theorems 3 and 5 supply only $C^0$ spatial regularity. `backstepping_transformed_pde` (`Papers/arxiv_2401_07862/LyapunovTargetSystem.lean`) and `passive_observer_target_system` (`Papers/arxiv_2401_07862/PassiveTargetSystem.lean`) commute the Volterra convolution $\int_0^x k(y, t) u(x - y, t)\,dy$ and differentiate $u$ in $x$, requiring zero spatial differentiability of $\hat{k}$ or $\breve{k}$.

4. **Characteristic pointwise bound for $u(x, t)$ in Lyapunov stability** (`Adaptive-DeepONet-Automatica.tex`, line 778 `\label{eq:u-from-alpha_infty_bound_lyap}`):
   - Line 778 omits the time shift in $\int_0^x |\alpha(y, t)|\,dy$ for $x + t \ge 1$; `lyapunov_stability_of_vdot` (`Papers/arxiv_2401_07862/LyapunovStability.lean`) shifts the characteristic $\alpha(y, t) = \alpha(1 - x + y, t + x - 1)$ at fixed time $s = t + x - 1$ to obtain the sharp bound $\big((Be^B + \bar{k}) + B(1 + Be^B)\big)(1 + \bar{l})\|w(t + x - 1)\|$.

5. **Passive-identifier error ISS bound, $L^1$ weights, and global prefactor $R$** (`Adaptive-DeepONet-Automatica.tex`, line 1088 `\label{eq:e_infty_bound}`, lines 1129–1135 `\label{eq:l_1_bound}`/`\label{eq:l_2_bound}`/`\label{eq-l1bar}`, line 1180 `\label{eq-Rbound}`):
   - Line 1088 writes $|u(0, t)|$ inside $\max_{t-1 \le s \le t}$ instead of $|u(0, s)|$ and retains an extraneous $e^{1+\mu}$; `passive_error_hat_transport_bound` (`Papers/arxiv_2401_07862/PassiveTransport.lean`) proves the integrating-factor characteristic bound $2B \sup_{s \in [\max(t-1,0), t]} |u(0, s)|$.
   - Line 1135 uses $\max$ rather than $+$ (`passiveL1Bar` sums both terms, bounded by `2 * passiveL1BarMax`); line 1130 writes $\|l_2\|_2$ for $\|l_2\|_1$; line 1132 swaps $G_1 = 1 + Be^B, G_2 = 1 + B$ to $Be^B, B$; and line 1180 (`\label{eq-Rbound}`, recorded as `passiveGlobalRPaper`) omits the initial Lyapunov-to-norm factor $M_0(B, \gamma) := \max(2/\gamma, 4 + e^3(1 + Be^B)^2)$ from line 1173, which `passiveGlobalR` restores.

6. **Domain and notation normalizations** (`Adaptive-DeepONet-Automatica.tex`, lines 147, 229, 246, 442, 875, 943):
   - Plant PDE `\label{eq:ut_def}` (line 147) is posed on $[0, 1) \times \mathbb{R}^+$ (`Ico 0 1`) and extended to $[0, 1]$ (`Icc 0 1`) via `ut_eq_ux_add_beta_mul_u0_on_Icc_of_Ico` (`Papers/arxiv_2401_07862/PassiveIdentifier.lean`) and closure continuity (`Papers/arxiv_2401_07862/LyapunovTargetSystem.lean`). Line 229 writes $[0, B]$ for the parameter interval $[-B, B]$ in eq. 235 (`projOp`); line 246 (Theorem 1) writes $K > 0$ for $R > 0$; line 442 omits the square on $w(x, t)$ in $\|w(t)\|_c^2$; line 875 writes $\mathrm{Proj}(\tau, \tau_x)$ for $\mathrm{Proj}(\tau, \hat{\beta})$; and line 943 (Theorem 6) writes $\hat{k}(x - y, t)$ for $\hat{k}(1 - y, t)$ in $U(t)$.

## Module Map

### Supporting Library Modules (`PaperLib/`)

- [`PaperLib.NumericalAnalysis.NeuralNetwork.C1Approximation`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/NeuralNetwork/C1Approximation.lean): Simultaneous $C^1$ uniform approximation of multivariate polynomials on compact sets in `EuclideanSpace ℝ (Fin d)` by single-hidden-layer `Real.tanh` neural networks (`exists_singleHiddenLayer_c1_poly_approx_compact`).
- [`PaperLib.NumericalAnalysis.DeepOperator.UniversalApproximation`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/DeepOperator/UniversalApproximation.lean): Sensor/latent padding and vector-/scalar-valued DeepONet universal approximation theorems on compact function domains (`exists_deepONet_approx_compact`, `exists_deepONet_scalar_approx_compact`).
- Reused upstream modules: `PaperLib.Analysis.ODE.BarbalatSplit`, `PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz`, `PaperLib.Analysis.Polynomial.Bernstein`, `PaperLib.Analysis.IntegralEquation.HalfLineVolterra`, `PaperLib.Analysis.IntegralEquation.Volterra.Resolvent`.

### Paper Modules (`Papers/arxiv_2401_07862/`)

Root umbrella: [`Papers.arxiv_2401_07862`](Papers/arxiv_2401_07862/).

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [`KernelAlgebra`](Papers/arxiv_2401_07862/KernelAlgebra.lean) | Spatial Volterra convolution, `adjConv01`, $\mathcal{B}$, $\mathcal{W}$, $\mathcal{K}$, $\mathcal{K}_1$, and Appendix A Lemmas 5–8 (`lem-invol`, `lem-W`, `lem-k0k1`). |
| [`L2Bounds`](Papers/arxiv_2401_07862/L2Bounds.lean) | `l2Sq01`, `l2Norm01`, `weightedL2Sq01` (`\|w(t)\|_c^2`), Cauchy–Schwarz, Minkowski, Young convolution, and `adjConv01` estimates. |
| [`KernelRegularity`](Papers/arxiv_2401_07862/KernelRegularity.lean) | Section 2 Lemma 1 (`lemma_k_existence_and_bound`: existence, uniqueness, exponential bound, joint continuity, time differentiation of $\breve{k}$), Section 3 Lipschitz continuity of $(\mathcal{K}, \mathcal{K}_1)$, and Section 5 Lemma 2 (`lemma_inverse_kernel_properties`). |
| [`NeuralOperatorApprox`](Papers/arxiv_2401_07862/NeuralOperatorApprox.lean) | Compact set $H_{M,K}$ (`lipBoundedSet01`, Arzelà–Ascoli), Theorems 2, 3, and 5 (`exists_deeponet_approx_lipBoundedSet01`, `exists_deeponet_pair_approx_kernel_and_deriv`, `exists_deeponet_approx_exactKernelOp`), and `projOp` invariants. |
| [`C1KernelDeepONet`](Papers/arxiv_2401_07862/C1KernelDeepONet.lean) | Joint continuity and time chain rule for `Real.tanh` DeepONets, plus strengthened simultaneous $C^1$ DeepONet kernel approximation (`exists_c1_deeponet_approx_kernel`). |
| [`LyapunovCounterexample`](Papers/arxiv_2401_07862/LyapunovCounterexample.lean) | Closed-loop `DeepONet` counterexample (`not_lyapunov_vdot_bound_of_theorem_NO_k_only`) showing literal $C^0$ approximation (`theorem:NO_k`) is insufficient for `\label{lemma:V_bound}`. |
| [`LyapunovDefs`](Papers/arxiv_2401_07862/LyapunovDefs.lean) | `lyapunovTau`, `lyapunovFunctional`, `lyapunovStateNormSq`, `lyapunovGamma0`, `lyapunovEps0` (positivity, $B$-monotonicity, $c \to \infty$ decay), and unit-speed characteristics (`transport_characteristics_unit`). |
| [`LyapunovTargetSystem`](Papers/arxiv_2401_07862/LyapunovTargetSystem.lean) | Appendix B perturbed target system (`lyapunov_perturbed_target_system`) without spatial differentiability of $\hat{k}$, exact specialization, and `exact_backstepping_transport`. |
| [`LyapunovEstimate`](Papers/arxiv_2401_07862/LyapunovEstimate.lean) | Weighted $L^2_c$ derivative (`hasDerivWithinAt_weightedL2Sq01`), spatial IBP, `lyapunovTau` $L^2$ bound, and repaired Section 5 Lemma 3 (`lyapunov_vdot_bound`). |
| [`LyapunovStability`](Papers/arxiv_2401_07862/LyapunovStability.lean) | $\varepsilon$-independent constants `lyapunovGlobalR`, `lyapunovGlobalRho`, and Section 5 global stability + Barbalat uniform convergence (`lyapunov_stability_of_vdot`). |
| [`LyapunovAdaptiveTheorems`](Papers/arxiv_2401_07862/LyapunovAdaptiveTheorems.lean) | Repaired Theorem 4 (`lyapunov_adaptive_stability_of_deeponet`, `lyapunov_adaptive_stability`) and Theorem 1 (`exact_adaptive_stability`). |
| [`LyapunovWitnesses`](Papers/arxiv_2401_07862/LyapunovWitnesses.lean) | Closed-loop counterexample to literal `\label{eq:w_l2_bound}` (`not_w_l2_deriv_bound_literal`) and non-vacuity witnesses (`lyapunov_stability_nonvacuity_witness`). |
| [`PassiveIdentifier`](Papers/arxiv_2401_07862/PassiveIdentifier.lean) | `passiveTau`, `passiveIdentifierLyapunov`, `passiveStateNormSq`, `passiveEps0`, calculus/improper-integral helpers, and Section 6 Lemma 4 (`passive_identifier_properties`). |
| [`PassiveTargetSystem`](Papers/arxiv_2401_07862/PassiveTargetSystem.lean) | Appendix C perturbed observer target system (`passive_observer_target_system`) without spatial differentiability of $\breve{k}$ or time continuity of $\hat{\beta}_t$. |
| [`PassiveObserver`](Papers/arxiv_2401_07862/PassiveObserver.lean) | Krstic–Kanellakopoulos–Kokotović (1995) Lemma B.6 (`krstic_lemma_B6`) and observer target Lyapunov estimate (`passive_lyapunov_vdot_bound`). |
| [`PassiveTransport`](Papers/arxiv_2401_07862/PassiveTransport.lean) | `sup01`, `passiveL2Bar`, `passiveL1Bar`, `passiveGlobalR`, `passiveGlobalRho`, `passive_exact_backstepping_transport`, characteristic ISS error bound (`passive_error_hat_transport_bound`), and sliding-window $L^1$ lemma. |
| [`PassiveStability`](Papers/arxiv_2401_07862/PassiveStability.lean) | Section 6 Theorem 6 (`passive_identifier_stability`: $L^2 \cap L^\infty$, uniform convergence $\|u\|_\infty, \|\hat{u}\|_\infty \to 0$, global stability). |
| [`PassiveWitnesses`](Papers/arxiv_2401_07862/PassiveWitnesses.lean) | DeepONet specialization of Theorem 6 (`deeponet_passive_identifier_stability`) and decaying-wave non-vacuity witness (`passive_stability_nonvacuity_witness`). |
