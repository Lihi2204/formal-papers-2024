# Sensitivity Analysis and Monte Carlo Based Uncertainty Quantification of the In-process Modal Parameters in Milling (`arXiv:2407.10202v1`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the analytical regenerative chatter stability model, inverse multivariate Newton–Raphson modal parameter identification scheme, boundary discrepancy metrics, and deterministic and Monte Carlo sensitivity estimators from M. Hashemitaheri, T. T. Le, T. Khan, and H. Cherukuri (`arXiv:2407.10202v1`).

## Formalization Notes

No mathematical discrepancies were found in the compiled preprint `main.tex` (`arXiv:2407.10202v1`). The notes below document minor typographical and boundary-condition clarifications required to express the preprint's equations and algorithms with full precision in Lean 4:

1. **Zero-denominator guards in Equations (5)–(6) and Algorithm 2**:
   - In Equation (5) (`p_i^* ← p_i^* - (MLAE × S_i / ||S||^2) × α`), division by `‖S‖ ^ 2` requires `S ≠ 0` (at a stationary point `S = 0` or exact zero `MLAE = 0`, `newtonStep` leaves `p` unchanged). Similarly, finite-difference sensitivity `S_i` in Equation (6) requires a nonzero step `ε ≠ 0`.
   - In Algorithm 2, uniform sampling over `[(1 - t) p_j, (1 + t) p_j]` requires `0 < t` (for non-degenerate uniform intervals) and `t < 1` together with `0 < p_j` so that every sampled parameter vector stays strictly positive (`0 < q_j`) inside the physical modal domain where `sldDepthGrid` is continuous and bounded.

2. **Explicit formulation of the Altintas–Budak zero-order SLD equations (`Sec.~\ref{sec:2}`)**:
   - Section 2 of `main.tex` invokes the Altintas–Budak zero-order Fourier series solution (`\cite{altintacs1995analytical, budak1998analytical, altintas2012manufacturing}`) to map structural dynamics parameters `(f_{nx}, k_x, \zeta_x, f_{ny}, k_y, \zeta_y)` and cutting parameters `(k_t, k_n, \phi_s, \phi_e, N_t)` to limiting axial depth of cut `b^*` across spindle speeds `\Omega`. `AltintasBudakSLD.lean` formalizes these underlying zeroth-order Fourier directional force factors, oriented transfer matrix, parametric stability lobe equations, and multi-lobe harmonic envelope explicitly from the cited formulation.

3. **Typographical notation in Algorithm 2 (`\label{alg:2}`, lines 396–397)**:
   - In the compiled LaTeX source of Algorithm 2, the summation lower index in `meanMSE_j` and `stdMSE_j` is written `\sum_{path=i}^{N}` (a typographical slip for `path = 1` to `N`), which is formalized cleanly as the finite average over `Fin N`.

## Source & Attribution

- **Title**: *Sensitivity Analysis and Monte Carlo Based Uncertainty Quantification of the In-process Modal Parameters in Milling*
- **Author(s)**: M. Hashemitaheri, T. T. Le, T. Khan, H. Cherukuri
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2407.10202 (`arXiv:2407.10202v1`); arXiv math.NA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All Lean declarations are isolated inside `namespace Papers.arxiv_2407_10202` and exported via `Papers/arxiv_2407_10202.lean`. The formalization covers the mathematical definitions, analytical identities, optimization guarantees, probabilistic convergence theorems, and numerical benchmark tables of the compiled preprint (`main.tex`, `arXiv:2407.10202v1`):

1. **Structural Dynamics Modal Parameters & Complex FRFs (`ModalFRF.lean`)**:
   - Single-degree-of-freedom structural vibration modes $(f_n, k, \zeta)$, physicality domain `ModalMode.IsPhysical`, complex compliance Frequency Response Function $G(\omega)$, dynamic-stiffness reciprocal identity, and steady-state forced harmonic oscillator ODE verification ($m q'' + c q' + k q = e^{i\omega t}$).
   - Spectral landmarks: static compliance $G(0) = k^{-1}$, quadrature resonance $G(\omega_n) = -i(2k\zeta)^{-1}$, strict passivity $\mathrm{Im}\,G(\omega) < 0$ for $\omega > 0$, Tlusty's exact global minimum real receptance $-(4 k \zeta (1 + \zeta))^{-1}$ attained at $\omega = \omega_n\sqrt{1 + 2\zeta}$, multi-mode FRF superposition `multiModeFRF`, Euclidean coordinate equivalences `modalModeEquiv` and `planarModalEquiv`, cutting process configurations `CuttingConfig`, and exact benchmark records from Tables 1–4.

2. **Altintas–Budak Zero-Order Fourier Series SLD Model (`AltintasBudakSLD.lean`)**:
   - Zeroth-order Fourier directional dynamic milling force factors $\alpha_{xx}, \alpha_{xy}, \alpha_{yx}, \alpha_{yy}$ with Fundamental Theorem of Calculus proofs of the immersion integrals, two-degree-of-freedom oriented transfer matrix $G_0(\omega_c)$, quadratic characteristic equation $\det(I + \Lambda G_0(\omega_c)) = a_0\Lambda^2 + a_1\Lambda + 1$, and principal right-half-plane complex square root `complexRightSqrt`.
   - Parametric stability lobe boundary `(lobeCritDepth, lobePhase, lobeSpindleSpeed)` with exact regenerative tooth-passing delay identity $-\frac{N_t}{4\pi} b_{\lim} k_t (1 - e^{-i\omega_c T}) = \Lambda$, axisymmetric slot-milling closed form with Intermediate Value Theorem surjectivity onto all positive spindle speeds $\Omega > 0$, continuous two-DOF multi-lobe harmonic SLD evaluator `sldDepth` / `sldDepthGrid` on $\{v \in \mathbb{R}^6 \mid \forall j,\, 0 < v_j\}$, stiffness and frequency scaling laws, and the in-process leftward lobe shift on the Eynian benchmark.

3. **Stability Lobe Error Metrics & Finite-Sample Aggregators (`ErrorMetrics.lean`)**:
   - Discretized stability lobe boundary point sets `StabilityDiagram` (Equations 1–3), Mean Log Absolute Error `mlaeError` and parameter-space objective `mlaeObjective` (Equation 4) with metric axioms, continuity (`continuous_mlaeObjective`, `continuousOn_mlaeObjective`), and exact derivatives away from zero residuals.
   - Critical-point weighted MLAE `weightedMlaeError` with strict error amplification under mass-preserving weight transfers toward larger-residual critical points, Mean Squared Error `mseError` with the Jensen/Cauchy–Schwarz bound `mlaeError_le_log_one_add_sqrt_mseError`, and finite-sample Monte Carlo path aggregators `pathMean`, `pathVariance`, `pathStd` (Algorithm 2).

4. **Multivariate Minimum-Norm Newton–Raphson Identification (`NewtonIdentification.lean`)**:
   - Forward finite-difference partial sensitivities $S_i = (L(p + \varepsilon e_i) - L(p)) / \varepsilon$ (Equation 6) with convergence to the true gradient as $\varepsilon \to 0$, and the damped minimum-norm multivariate Newton–Raphson step $p \leftarrow p - \frac{L(p) S}{\|S\|^2}\alpha$ (Equation 5) with its exact Moore–Penrose / Pythagorean minimum-norm characterization at $\alpha = 1$.
   - Fejér / Polyak contraction, $O(T^{-1/2})$ complexity, geometric linear convergence under sharp error bounds, explicit non-monotone valley trajectories that still converge to the root, and the Section 2 convergence-enhancing adjustments (relative jumps `relJump`, greedy jump acceptance `acceptedJump` with local-minimum escape, stagnation-triggered jumps `stagnationJumpStep`, stopping threshold `meetsThreshold`, and multi-start pilot selection `bestPilotGuess`).

5. **Deterministic & Monte Carlo SLD Sensitivity Analysis (`SensitivityMonteCarlo.lean`)**:
   - One-at-a-time relative coordinate perturbations $p_j \mapsto (1 + \varepsilon)p_j$ (`Algorithm 1`), exact local quadratic asymptotic law $\lim_{\varepsilon \to 0} \mathrm{MSE}_{j,\varepsilon}(p)/\varepsilon^2 = p_j^2 \frac{1}{n}\sum_{i=1}^n (\partial_{p_j} b_i(p))^2$, and product uniform probability measure `neighborhoodBoxMeasure` on $\prod_{j=1}^m [(1 - t)p_j, (1 + t)p_j]$ (`Algorithm 2`).
   - Unconditional $L^2$/$L^1$ integrability for continuous forward boundary maps, exact Monte Carlo unbiasedness, $\sigma^2 / N$ mean-square error rate, almost-sure strong law convergence of `mcMeanMSE` and `mcStdMSE` as $N \to \infty$, shrinking-neighborhood recovery as $t \to 0^+$, closed-form $(1 + t^2/3)$ Jensen amplification benchmark, end-to-end instantiations on `sldDepthGrid` and `ex1PredictedModal`, and Table 5 natural-frequency sensitivity dominance inequalities.

Physical accelerometer data collection and external numerical simulation runs referenced in the preprint are empirical procedures outside the scope of formal deductive proof.

## Source-to-Lean Correspondence

| Source Item (`arXiv:2407.10202v1`) | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Sec. 1 & Table 1 | `ModalFRF.lean` | `CuttingConfig`, `ex1Cutting`, `ex2Cutting`, `ex3Cutting`, `ex1TargetModal`, `ex2TargetModal`, `ex3TargetModal` |
| Sec. 1–2 (`\label{sec:2}`, Eqs. 1–3) & Altintas–Budak SLD | `AltintasBudakSLD.lean` | `alphaXX`, `alphaXY`, `alphaYX`, `alphaYY`, `orientedTransferMatrix`, `det_one_add_smul_orientedTransferMatrix`, `lobeCritDepth`, `lobeSpindleSpeed`, `regenerative_factor_eq_lambda`, `sldDepth`, `sldDepthGrid`, `continuousOn_sldDepthGrid` |
| Sec. 2, Eq. 4 & critical-point weights | `ErrorMetrics.lean` | `StabilityDiagram`, `mlaeError`, `mlaeObjective`, `mlaeError_triangle`, `continuousOn_mlaeObjective`, `weightedMlaeError`, `weightedMlaeError_lt_shiftWeight` |
| Sec. 2, Eqs. 5–6 & adjustments | `NewtonIdentification.lean` | `fdSensitivity`, `tendsto_fdSensitivity_of_hasGradientAt`, `newtonStep`, `fdNewtonIter`, `pythagorean_newtonStep_one`, `norm_newtonStep_sub_root_sq_le`, `exists_nonmonotone_newton_trajectory`, `acceptedJump`, `stagnationJumpStep`, `bestPilotGuess` |
| Sec. 3.1 & Tables 2–4 | `ModalFRF.lean`, `AltintasBudakSLD.lean` | `ex1PredictedModal`, `ex2PredictedModal`, `ex3PredictedModal`, `eynianIdleMode`, `eynianNewtonMode`, `axisymSlotCritDepth`, `exists_axisymSlot_lobe_at_spindleSpeed`, `eynian_inProcess_leftward_shift` |
| Sec. 3.2, Alg. 1–2 & Table 5 | `ErrorMetrics.lean`, `SensitivityMonteCarlo.lean` | `mseError`, `pathMean`, `pathVariance`, `pathStd`, `exactSensitivityMSE`, `tendsto_exactSensitivityMSE_div_sq`, `neighborhoodBoxMeasure`, `mcMeanMSE`, `mcStdMSE`, `integral_mcMeanMSE`, `ae_tendsto_mcMeanMSE`, `ae_tendsto_mcStdMSE`, `ex1PredictedModal_sldDepthGrid_mc_unbiased_and_mse`, `table5_naturalFreq_mean_dominance` |
