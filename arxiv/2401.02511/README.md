# Gain Scheduling with a Neural Operator for a Transport PDE with Nonlinear Recirculation (`arXiv:2401.02511v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maxence Lamarque, Luke Bhan, Rafael Vazquez, and Miroslav Krstic, *Gain Scheduling with a Neural Operator for a Transport PDE with Nonlinear Recirculation* (`arXiv:2401.02511v1`), inside `namespace Papers.arxiv_2401_02511`.

## Source & Attribution

- **Title**: *Gain Scheduling with a Neural Operator for a Transport PDE with Nonlinear Recirculation*
- **Author(s)**: Maxence Lamarque, Luke Bhan, Rafael Vazquez, Miroslav Krstic
- **Copyright**: Copyright © 2024 Maxence Lamarque, Luke Bhan, Rafael Vazquez, Miroslav Krstic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02511 (`arXiv:2401.02511v1`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every compiled definition, Volterra kernel regularity bound, DeepONet operator approximation theorem, perturbed-target $H^1$ Lyapunov stability estimate, plant–target norm equivalence, and closed-loop local exponential stabilization theorem in `main.tex` (`arXiv:2401.02511v1`) is formalized with zero `sorry`s and strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Both the **full-kernel** approach (Theorem 2, Theorem 3 — approximating $k, k_\nu, k_{x\nu}, k_x$) and the **gain-only** approach (Theorem 4, Theorem 5 — approximating $k, k_\nu$ with exact backstepping transformation and perturbed boundary condition $w(1, t) = \Gamma(t)$) are proved end-to-end, including full constructive proofs of the DeepONet $C^0$, $C^{0,1}$, and $C^{1,1}$ universal approximation theorems in `PaperLib`.
- Minor local issues discovered during proof verification (small-$c$ overshoot in Theorem 5, compactness/nonemptiness hypotheses in Theorem 1, Theorem 2, and Theorem 4, and local constant/index adjustments in the Lyapunov estimates and Lemma 2) are documented with formal counterexamples and repaired theorems under [Formalization Notes](#formalization-notes).
- Empirical simulation tables, the numerical simulation figures, and DeepXDE numerical benchmarks in Section 9 (Simulations) and prose remarks in Section 9 / Conclusion are computational illustrations and carry no extra theorem obligations.
- Unconditional non-vacuity on both equilibrium (`u ≡ 0`) and strictly nonzero $C^\infty$ travelling-wave closed-loop PDE solutions (`0 < u 0 0` and `0 < plantNormSq u 0`) is proved in `Papers.arxiv_2401_02511.theorem_loc_stability_base_nonvacuity_zero`, `Papers.arxiv_2401_02511.theorem_loc_stability_base_nonvacuity_nonzero`, `Papers.arxiv_2401_02511.theorem_loc_stability_base_exact_k_nonvacuity_zero`, and `Papers.arxiv_2401_02511.theorem_loc_stability_base_exact_k_nonvacuity_nonzero`.

## Module Inventory

### Paper Modules (`Papers/arxiv_2401_02511/`)

- [`Papers/arxiv_2401_02511.lean`](Papers/arxiv_2401_02511/) — Root module re-exporting all 11 submodules.
- [`Defs.lean`](Papers/arxiv_2401_02511/Defs.lean) — Rectangular domain `[0, 1] × [-Bν, Bν]` (`domainRect`), Volterra backstepping and inverse kernels (`backsteppingKernel`, `inverseKernel`), partial derivatives (`dx`, `dnu`, `dxnu`, `dnuReal`, `dxnuReal`), $L^2$/$H^1$ norms (`l2Sq`, `l2Norm`, `plantNormSq`, `targetNormSq`, `targetNormSqPbc`), closed-loop PDE (`IsClosedLoopPlantSolution`, `backsteppingTransform`, `feedbackControl`), target PIDE error/nonlocal terms (`kernelErr`, `deltaErr`, `delta2Err`, `omegaTarget`, `gammaBoundary`), Lyapunov functionals (`lyapV`, `lyapVPbc`), admissible gain classes (`IsAdmissibleGainFull`, `IsStrictAdmissibleGainFull`, `IsAdmissibleGainWeak`), and DeepONet kernel evaluator (`evalDeepONetKernel`).
- [`ConvolutionCalculus.lean`](Papers/arxiv_2401_02511/ConvolutionCalculus.lean) — Parametric Volterra continuity, zero-anchored convolution commutativity and associativity, Grönwall estimates, Leibniz differentiation, and Schwarz mixed-partial symmetry on rectangles.
- [`KernelRegularity.lean`](Papers/arxiv_2401_02511/KernelRegularity.lean) — Existence, uniqueness, joint continuity, derivative Volterra equations, and exponential upper bounds (Lemma 1) on `[0, 1] × [-Bν, Bν]` and `[0, 1] × ℝ`.
- [`OperatorMLipschitz.lean`](Papers/arxiv_2401_02511/OperatorMLipschitz.lean) — Explicit Lipschitz estimates for `backsteppingKernel` and its partial derivatives $\partial_\nu$, $\partial_x$, $\partial_\nu \partial_x$ (Lemma 2).
- [`OperatorApprox.lean`](Papers/arxiv_2401_02511/OperatorApprox.lean) — DeepONet universal approximation (Theorem 1), operator $\mathcal{M}$ (Definition 1, `operatorM`), Arzelà–Ascoli compactness and homeomorphism of gain classes, and uniform/pointwise DeepONet approximation (Theorem 2, Theorem 4).
- [`PerturbedTargetPDE.lean`](Papers/arxiv_2401_02511/PerturbedTargetPDE.lean) — Inverse kernel bounds and inversion identity (Lemma 3), residual estimates, full-kernel perturbed target PIDE and spatial-derivative PIDE, and Agmon's inequality (`agmon_ineq_zero_of_one`).
- [`FullKernelLyapunov.lean`](Papers/arxiv_2401_02511/FullKernelLyapunov.lean) — Explicit full-kernel stability constants (`fullKernelR0`, `fullKernelEpsStar`, `fullKernelPsi0`, `fullKernelDelta`, `fullKernelRho`, `fullKernelF`, `fullKernelM`, `fullKernelOmega0`), `O(·)` asymptotics, and $H^1$ Lyapunov decay (Lemma 4).
- [`FullKernelStability.lean`](Papers/arxiv_2401_02511/FullKernelStability.lean) — Full-kernel target stability (Lemma 5), plant–target $H^1$ norm equivalence (Lemma 6), closed-loop stabilization (Theorem 3), uniform DeepONet instantiation (`theorem_loc_stability_base_deepONet`), and zero/nonzero non-vacuity witnesses.
- [`GainOnlyTargetPDE.lean`](Papers/arxiv_2401_02511/GainOnlyTargetPDE.lean) — Exact inverse kernel bounds and $\nu$-derivative estimates (Lemma 7), boundary perturbation $\Gamma(t)$ and $\Gamma_t(t)$ bounds, and gain-only perturbed-boundary target PIDE.
- [`GainOnlyLyapunov.lean`](Papers/arxiv_2401_02511/GainOnlyLyapunov.lean) — Gain-only stability constants (both `c ≥ 1` and repaired all-`c > 0` thresholds), `O(·)` asymptotics, and perturbed-boundary $H^1$ Lyapunov decay (Lemma 8).
- [`GainOnlyStability.lean`](Papers/arxiv_2401_02511/GainOnlyStability.lean) — Gain-only target stability (Lemma 9), exact-kernel norm equivalence (Lemma 10), closed-loop stabilization (Theorem 5), uniform DeepONet instantiation, small-`c` counterexample, sharp all-`c > 0` repair, and zero/nonzero non-vacuity witnesses.

### Shared Reusable Modules Added (`PaperLib/`)

- [`PaperLib/NumericalAnalysis/DeepOperator/RectDomainApproximation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/DeepOperator/RectDomainApproximation.lean) — Hyperbolic tangent non-polynomiality (`DeepOperator.not_isPolynomialFun_tanh`), compact rectangular query boxes (`DeepOperator.rectBox`), `ContinuousOn` DeepONet approximation wrapper (`DeepOperator.exists_deepONet_approx_compactOn`), constant-operator realization witness, and polynomial-activation impossibility witness.
- [`PaperLib/NumericalAnalysis/DeepOperator/SmoothRectClosure.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/DeepOperator/SmoothRectClosure.lean) — Rectangular $C^{1,1}$ ridge closure (`DeepOperator.C11Closure2D`) and bivariate polynomial density (`DeepOperator.polynomial_c11_mem`, `DeepOperator.exists_singleHiddenLayerZeroBias_c11_poly_approx`).
- [`PaperLib/NumericalAnalysis/DeepOperator/SmoothRectPolynomial.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/DeepOperator/SmoothRectPolynomial.lean) — Simultaneous bivariate polynomial and zero-outer-bias single-hidden-layer neural network approximation in $C^{1,1}$ and $C^{0,1}$ on compact rectangles (`DeepOperator.exists_bivariatePoly_c11_approx`, `DeepOperator.exists_bivariatePoly_c01_approx`, `DeepOperator.exists_singleHiddenLayerZeroBias_c11_approx_rect`, `DeepOperator.exists_singleHiddenLayerZeroBias_c01_approx_rect`).
- [`PaperLib/NumericalAnalysis/DeepOperator/SmoothRectApproximation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/DeepOperator/SmoothRectApproximation.lean) — Rectangular $C^{1,1}$ and $C^{0,1}$ DeepONet universal approximation theorems (`DeepOperator.exists_deepONet_c11_approx_compact`, `DeepOperator.exists_deepONet_c01_approx_compact`), bilinear `Real.tanh` mixed-derivative witness (`DeepOperator.exists_deepONet_c11_bilinear_witness`), and affine-trunk impossibility witness (`DeepOperator.not_exists_deepONet_c11_affine_approx`).

## Correspondence to Source Statements

| Source Statement | Primary Lean Declaration(s) |
| :--- | :--- |
| Lemma 1 | `lemma_k_knu_global`, `backsteppingKernel_abs_le_rectSupNorm`, `backsteppingKernel_dnu_abs_le_rectSupNorm`, `backsteppingKernel_dxnu_abs_le_rectSupNorm`, `lemma_k_knu_global_dxnu` |
| Theorem 1 | `deepONet_universal_approximation`, `deepONet_scalar_universal_approximation` |
| Definition 1 | `operatorK`, `operatorK1`, `operatorK2`, `operatorK3`, `operatorM`, `operatorM_regularity` |
| Lemma 2 | `M_lipschitz`, `operatorM_lipschitz` |
| Theorem 2 | `theorem_NO_k_uniform`, `theorem_NO_k` |
| Theorem 3 | `theorem_loc_stability_base`, `theorem_loc_stability_base_deepONet` |
| Lemma 3 | `lemma_inverse_kernel_bound`, `inverseKernel_abs_le`, `backsteppingTransform_inverse_eq` |
| Lemma 4 | `fullKernelR0`, `fullKernelEpsStar`, `lemma_V_bound` |
| Lemma 5 | `fullKernelPsi0`, `lemma_local_stability_target` |
| Lemma 6 | `fullKernelDelta`, `fullKernelRho`, `lemma_equiv_norm_target_base` |
| Theorem 4 | `theorem_NO_k_weak_uniform`, `theorem_NO_k_weak`, `theorem_NO_k_weak_strict` |
| Theorem 5 | `theorem_loc_stability_base_exact_k`, `theorem_loc_stability_base_exact_k_deepONet`, `theorem_loc_stability_base_exact_k_repaired`, `theorem_loc_stability_base_exact_k_counterexample` |
| Lemma 7 | `lemma_l_bound` |
| Lemma 8 | `gainOnlyR0`, `gainOnlyEpsStar`, `lemma_lyap_loc_estimate_pbc` |
| Lemma 9 | `gainOnlyPsi0`, `lemma_loc_exp_stability_target_pbc` |
| Lemma 10 | `gainOnlyDelta`, `gainOnlyRho`, `lemma_equiv_norm_target_base_pbc` |

## Formalization Notes

During formalization of *Gain Scheduling with a Neural Operator for a Transport PDE with Nonlinear Recirculation* (`arXiv:2401.02511v1`, `main.tex`), several minor local discrepancies were identified in intermediate inequalities, compactness/nonemptiness hypotheses, and small-$c$ parameter regimes. All items below are formalized strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2401_02511`.

1. **Small-$c$ overshoot in Theorem 5 (`main.tex:987–1008`)**
   - **Observation**: While Lemma 8 (`main.tex:1048`) and Lemma 9 (`main.tex:1237`) explicitly restrict to $c \ge 1$ (noting at `main.tex:1061–1065` that $c \in (0, 1)$ requires replacing $c$ by $1$), Theorem 5 (`main.tex:987`) is stated for all $c > 0$ with overshoot constant $M(c, \breve{B}) = f(\breve{B}) c e^c$ where $f(\breve{B}) > 0$ is independent of $c$. For any $f(\breve{B}) > 0$, choosing $0 < c \le \min(1/2, 1/(2 e f(\breve{B})))$ yields $M(c, \breve{B}) \le 1/2 < 1$, which contradicts $\Omega(u(0)) \le M(c, \breve{B}) \Omega(u(0))$ at $t = 0$ on any nonzero solution with $0 < \Omega(u(0)) \le \Omega_0$.
   - **Counterexample**: `Papers.arxiv_2401_02511.theorem_loc_stability_base_exact_k_counterexample` (`GainOnlyStability.lean`), constructed on a genuine $C^\infty$ travelling-wave closed-loop PDE solution $u(x, t) = \delta \cdot \mathrm{expNegInvGlue}(1 - (x + t))$ with $\beta \equiv 0$, $\hat{k} \equiv 0$, and $0 < \Omega(u_0) \le \Omega_0$.
   - **Repairs**:
     - Under the intended regime $c \ge 1$, the paper's exact overshoot formula $M(c, \breve{B}) = 4 \rho \delta c e^c$ holds verbatim (`Papers.arxiv_2401_02511.theorem_loc_stability_base_exact_k`, `Papers.arxiv_2401_02511.theorem_loc_stability_base_exact_k_deepONet`).
     - For all $c > 0$, replacing $c$ in the threshold definitions by $c_{\mathrm{eff}} := \max(1, c)$ and taking $M_{\mathrm{rep}}(c, \breve{B}) := 4 e \rho \delta \max(1, c) e^c$ yields exponential decay $\Omega(u(t)) \le M_{\mathrm{rep}}(c, \breve{B}) \Omega(u(0)) e^{-\frac{c}{2} t}$ for every $c > 0$ (`Papers.arxiv_2401_02511.theorem_loc_stability_base_exact_k_repaired`).

2. **Nonemptiness and compactness hypotheses in DeepONet approximation theorems (`main.tex:312–330, 439–450, 957–977`)**
   - **Observation**:
     - Theorem 1 (`main.tex:312–322`) selects $m \ge m^*$ sensor points $x_j \in X$, which requires $X \ne \emptyset$ (`hX_ne : X.Nonempty`).
     - In `main.tex:326–330` and `main.tex:957–961`, the admissible set $H$ is defined using strict bounds $\|\beta\|_\infty < B_\beta, \dots$ and an existential Lipschitz constant ("with the same Lipschitz constant"), which is precompact rather than closed in $C([0, 1] \times [-B_\nu, B_\nu])$ and therefore does not admit a single uniform DeepONet across all $K > 0$ without fixing $K > 0$ and taking closed bounds $\le B_*$. Moreover, the bullet list at `main.tex:959` writes "$\beta, \beta_x$ are Lipschitz" whereas the prose at `main.tex:962` and Theorem 5 (`main.tex:992`) clarify that $\beta, \beta_\nu$ are Lipschitz (since $k, k_\nu$ are approximated).
   - **Formalization**: Both the uniform compact-class theorems (`theorem_NO_k_uniform` on `IsAdmissibleGainFull` and `theorem_NO_k_weak_uniform` / `theorem_NO_k_weak` on `IsAdmissibleGainC01` / `IsAdmissibleGainWeak`, with closed bounds $\le B_*$ and fixed $K > 0$) and the pointwise strict-bound theorems (`theorem_NO_k` on `IsStrictAdmissibleGainFull` and `theorem_NO_k_weak_strict`, with $< B_*$ and existential $K > 0$) are proved (`OperatorApprox.lean`).

3. **Local constant, inequality, and index adjustments in Lipschitz, Lyapunov, and norm-equivalence estimates (`main.tex:367, 536, 619, 670, 699, 707–708, 718, 786, 909–910, 1179, 1189, 1191, 1200, 1202, 1227, 1276, 1298`)**
   - **Observation**:
     - In the proof of Lemma 2, equation (40) (`main.tex:367`) displays a strict inequality $\|\mathcal{K}(\beta_1) - \mathcal{K}(\beta_2)\|_\infty < C \|\beta_1 - \beta_2\|_\infty$, which fails when $\beta_1 = \beta_2$; the non-strict inequality $\le$ (matching equation (39)) is formalized in `OperatorMLipschitz.lean`.
     - At `main.tex:718` (equation (115) in the proof of Lemma 4), expanding $(a + b)^2 \le 2a^2 + 2b^2$ requires a factor of $2$ on each term ($4 \bar{\Omega}^2 V w_x^2(0, t) + 2 \varepsilon^2 (1 + B_\beta + \sqrt{2V}\bar{\Omega})^2 w^2(0, t)$), reflected in the factor $8$ in `fullKernelEpsStar` (`FullKernelLyapunov.lean`).
     - In the proof of Lemma 8, at `main.tex:1179` (the $I_{21}$ bound), the factor $\bar{\Gamma}_1^2$ multiplies $4 \varepsilon^2 w_x^2(0, t) V_1(t)$; at `main.tex:1189, 1200`, the bracket factors $\varepsilon^2$ over $\bar{\Omega}^2$; and at `main.tex:1191, 1202`, $\bar{\Omega}_{x1}^2$ appears in place of $\bar{\Omega}^2$. Adding $+ 1$ guards in `goR1`, `goR2` ensures strictly positive denominators even when $B_\beta = 0$ (`GainOnlyLyapunov.lean`).
     - At `main.tex:619, 786` (Lemma 4) and `main.tex:1227` (Lemma 8), the Lyapunov initial radii $R_0 = \min(R_3, B_\nu^2 / 2)$ and $R_0 = \min(R_2, B_\nu^2 / 8)$ give $|u(0, t)| \le B_\nu$ rather than strict $|u(0, t)| < B_\nu$ needed for open-neighborhood time differentiation (`Ioo (-Bν) Bν`); halving the radius (`fullKernelR0 := (1/2) * min R_3 (B_\nu^2 / 2)` and `gainOnlyR0 := (1/2) * min R_2 (B_\nu^2 / 8)`) preserves all $\mathcal{O}_{c \to \infty}$ asymptotics while keeping $|u(0, t)| < B_\nu$ strictly for all $t \ge 0$.
     - At `main.tex:1276` (proof of Lemma 10), the display for $\rho$ prints $6 + 4 \bar{l}^2 + 4 \bar{l}^2$ instead of $7 + 4 \bar{l}^2 + 4 \bar{l}_x^2$ (matching equation (145) in the proof of Lemma 6 at `main.tex:885`), and at `main.tex:1298` (proof of Theorem 5) the display for $M$ omits the factor $4$ inherited from Lemma 9 (`main.tex:1239`); `gainOnlyRho` (`7 + 4 \bar{l}^2 + 4 \bar{l}_x^2`) and `gainOnlyM` (`4 \rho \delta c e^c`) incorporate the exact factors.
     - Minor typographical slips in the source TeX (equation (65) at `main.tex:536` and equation (107) for $w_{xt}$ at `main.tex:699` misplacing a closing parenthesis around $\tilde{k}(0, w(0, t)) \Omega(x, t)$; equation (101) at `main.tex:670` writing $\delta(x, t)$ for $\delta(x, w(0, t))$; equations (112)–(113) at `main.tex:707–708` writing $w_x(w, t)$ for $w_x(x, t)$; `main.tex:909–910` writing $e^{-c^* t}$ for $e^{-\frac{c}{2} t}$; and `main.tex:985` writing $B_{\beta_{\nu x}}$ for $B_{\beta_\nu}$) are resolved in the corresponding Lean definitions and theorem statements.
