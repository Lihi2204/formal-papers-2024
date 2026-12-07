# A Proposal of Quasi-Local Mass for 2-Surfaces of Timelike Mean Curvature

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bowen Zhao, Shing-Tung Yau, and Lars Andersson, *"A proposal of quasi-local mass for 2-surfaces of timelike mean curvature"* (`arXiv:2407.00593v1`).

## Scope

* **Source version**: `arXiv:2407.00593v1` (`Main.tex`, lines 1–423 up to `\end{document}`, plus the four figure files `Schwarzschild-QLM.pdf`, `RN-QLM.pdf`, `ExtremalRN-QLM.pdf`, and `Kerr-QLM.pdf`).
* **Namespace**: All declarations live in `namespace Papers.arxiv_2407_00593`, exported by [`Papers/arxiv-2407.00593.lean`](Papers/arxiv_2407_00593/).

## Module Overview

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| [`CanonicalGauge.lean`](Papers/arxiv_2407_00593/CanonicalGauge.lean) | §2–§3 (`Main.tex:86–195`) | `spacelikeCanonicalV`, `spacelikeCanonicalU`, `spacelikeQLE`, `spacelikeQLM`, `timelike_observer_pairing_pos`, `no_timelike_canonical_gauge_on_closed`, `no_timelike_canonical_gauge_schwarzschild_sphere` |
| [`TimelikeFrame.lean`](Papers/arxiv_2407_00593/TimelikeFrame.lean) | §3.1 (`Main.tex:198–241`) | `timelikeCanonicalV`, `timelikeCanonicalU`, `timelikeGaugeAngle`, `generalizedMeanCurvatureVector`, `maximizer_angle_neg_mgradient_eq_timelikeGaugeAngle` |
| [`TimelikeQLE.lean`](Papers/arxiv_2407_00593/TimelikeQLE.lean) | §3.1–§3.2 (`Main.tex:242–296`) | `referenceGaugeAngle`, `timelikeSurfaceAngle`, `tildeRho1`, `tildeRho2`, `timelikeMassDensity`, `timelikeCurrent`, `timelikeQLE`, `timelikeQLM`, `timelikeMassDensity_pos`, `timelikeQLM_nonneg`, `timelikeQLE_eq_timelikeQLM_of_divergence_eq_zero` |
| [`TimelikeVariation.lean`](Papers/arxiv_2407_00593/TimelikeVariation.lean) | §3.2 (`Main.tex:268–297`) | `hasDerivAt_eight_pi_mul_timelikeQLE`, `timelikeQLM_pos`, `timelikeQLE_sphere_two_neg_witness` |
| [`SphericalBlackHoles.lean`](Papers/arxiv_2407_00593/SphericalBlackHoles.lean) | §3.4 (`Main.tex:344–369`; Figs. 1–3, `384–407`) | `schwarzschildQLM`, `roundSphereTwo_constant_qlm_schwarzschild_outside`, `roundSphereTwo_constant_qlm_schwarzschild_inside`, `schwarzschildQLM_at_maxRadius`, `rnQLM`, `roundSphereTwo_constant_qlm_rn_outside`, `roundSphereTwo_constant_qlm_rn_between_horizons`, `roundSphereTwo_constant_qlm_rn_inside`, `tendsto_rnQLM_zero_right`, `tendsto_rnQLM_extremal_zero_right` |
| [`KerrHorizon.lean`](Papers/arxiv_2407_00593/KerrHorizon.lean) | §3.4 (`Main.tex:370`; Fig. 4, `410–416`) | `kerrOuterHorizon`, `kerrHorizonGaussCurvature`, `hasSectionalCurvatureAt_kerrHorizonWarp`, `kerrHorizonGaussCurvature_pos_iff`, `kerrHorizonGaussCurvature_slow_pos`, `kerrHorizonGaussCurvature_fast_pole_neg` |
| [`MinkowskiReference.lean`](Papers/arxiv_2407_00593/MinkowskiReference.lean) | §2, §3, §3.4 (`Main.tex:87–108, 143–161, 180, 344–345`) | `minkowskiTimeFunction`, `minkowskiReferenceNormalU₀`, `minkowskiInner_meanCurvature_timeVec_eq_neg_laplaceBeltrami`, `isIsometricEmbedding_spatialSlice_of_const_time`, `integral_abs_laplaceBeltrami_pos_of_not_isometricEmbedding_R3` |
| [`HorizonLogRewrite.lean`](Papers/arxiv_2407_00593/HorizonLogRewrite.lean) | §3.3 (`Main.tex:302–322`) | `normalConnectionOneForm_nullFrame_timelike`, `normalConnectionOneForm_nullFrame_spacelike`, `timelikeHorizonLogMinus`, `timelikeHorizonLogPlus`, `timelikeQLE_horizon_logPlus_decomposition`, `timelikeQLE_horizon_logMinus_decomposition`, `timelikeOEE_horizon_logMinus_iff` |
| [`HorizonContinuity.lean`](Papers/arxiv_2407_00593/HorizonContinuity.lean) | §3.3 (`Main.tex:323–331`) | `real_mul_log_ge_neg_inv_exp`, `integral_max_laplaceBeltrami_eq_half_integral_abs`, `eventually_integral_abs_laplaceBeltrami_ge_of_not_isometricEmbedding_R3`, `spacelikeQLE_tendsto_atTop_at_horizon`, `timelikeQLE_tendsto_atBot_at_horizon`, `no_spacelikeOEE_solution_near_horizon`, `no_timelikeOEE_solution_near_horizon`, `spacelikeQLE_tendsto_atTop_and_no_OEE_of_not_isometricEmbedding_R3`, `timelikeQLE_tendsto_atBot_and_no_OEE_of_not_isometricEmbedding_R3` |
| [`HorizonNullBlowup.lean`](Papers/arxiv_2407_00593/HorizonNullBlowup.lean) | §3.3 (`Main.tex:308–331`) | `timelikeQLE_nullFrame_tendsto_atBot_and_no_OEE_of_not_isometricEmbedding_R3`, `spacelikeQLE_nullFrame_tendsto_atTop_and_no_OEE_of_not_isometricEmbedding_R3` |
| [`HorizonEmbeddableLimit.lean`](Papers/arxiv_2407_00593/HorizonEmbeddableLimit.lean) | §3.3–§3.4 (`Main.tex:332–335, 353`) | `integral_norm_sq_mgradient_tendsto_zero_of_ratio_bound`, `spacelikeQLE_tendsto_horizon_area_integral`, `timelikeQLE_tendsto_horizon_area_integral` |
| [`ErrataWitnesses.lean`](Papers/arxiv_2407_00593/ErrataWitnesses.lean) | Errata (`Main.tex:161, 311, 316, 365`) | `erratum_line161_linear_vs_quadratic_laplacian`, `erratum_line311_sign_check`, `erratum_line316_missing_connection_terms`, `erratum_line365_interval_direction` |

## Source & Attribution

- **Title**: *A proposal of quasi-local mass for 2-surfaces of timelike mean curvature*
- **Author(s)**: Bowen Zhao, Shing-Tung Yau, Lars Andersson
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2407.00593 (`arXiv:2407.00593v1`); arXiv gr-qc (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The following four typographical slips appear in the compiled LaTeX source `Main.tex` (`arXiv:2407.00593v1`, lines 1–423). Each repaired statement is formalized under standard Lean axioms (`CanonicalGauge.lean`, `HorizonLogRewrite.lean`, `SphericalBlackHoles.lean`) together with an explicit compiling counterexample on a genuine geometric carrier in [`ErrataWitnesses.lean`](Papers/arxiv_2407_00593/ErrataWitnesses.lean).

1. **Quadratic Laplacian inside the square roots of the Wang--Yau mass density (`Main.tex:161`)**
   * **Source text**: The unnumbered display equation on `Main.tex:161` prints
     $$\rho = \frac{\langle H,v\rangle - \langle H_0,v_0\rangle}{\sqrt{1 + |\nabla\tau|^2}} = \frac{\sqrt{|H_0|^2 + \frac{\Delta\tau}{1 + |\nabla\tau|^2}} - \sqrt{|H|^2 + \frac{\Delta\tau}{1 + |\nabla\tau|^2}}}{\sqrt{1 + |\nabla\tau|^2}}$$
     with $\Delta\tau$ to the first power instead of $(\Delta\tau)^2$.
   * **Correction**: Because $\sinh\theta = -\Delta\tau / (|H|\sqrt{1 + |\nabla\tau|^2})$, $\cosh\theta = \sqrt{1 + (\Delta\tau)^2 / (|H|^2(1 + |\nabla\tau|^2))}$, so the quadratic term $(\Delta\tau)^2$ appears inside each square root (`spacelikeMassDensity`, `timelikeMassDensity`, and `tildeRho1`).
   * **Disproof witness**: `Papers.arxiv_2407_00593.erratum_line161_linear_vs_quadratic_laplacian` on the unit $2$-sphere $S^2 \subset \mathbb{R}^3$ with $\tau(q) = \frac{1}{2} q_0$, $|H_0| \equiv 2$, $|H| \equiv 1$ at $p = e_0$: both printed radicands ($3 \ge 0$ and $0 \ge 0$) are nonnegative, yet the printed formula gives $\sqrt{3}$ whereas `spacelikeMassDensity` equals $\sqrt{5} - \sqrt{2}$.

2. **Omitted $\nabla\ln|H|$ term and signs in $8\pi\,\mathrm{QLE}^{\mathrm{new}}$ (`Main.tex:311`)**
   * **Source text**: The displayed equation for $8\pi\,\mathrm{QLE}^{\mathrm{new}}$ (`Main.tex:311`) literally prints
     $$8\pi\,\mathrm{QLE}^{\mathrm{new}} = \int_{\hat{\Sigma}} \hat{k} + \int_\Sigma \sqrt{(\Delta\tau)^2 + |H|^2(1 - |\nabla\tau|^2)} + \nabla\tau \cdot \nabla\ln|\Theta_-| + \frac{1}{2}\langle \overline{\nabla}_{\nabla\tau}\, l^-, l^+ \rangle + \tau\Delta y,$$
     omitting $+2\,\nabla\tau \cdot \nabla\ln|H|$ and printing $+$ instead of $-$ on both $\nabla\tau \cdot \nabla\ln|\Theta_-|$ and $\frac{1}{2}\langle \overline{\nabla}_{\nabla\tau}\, l^-, l^+ \rangle$.
   * **Correction**: Substituting $\alpha_J(\nabla\tau) = \nabla\tau \cdot \nabla\ln|H| - \nabla\tau \cdot \nabla\ln|\Theta_-| - \frac{1}{2}\langle \overline{\nabla}_{\nabla\tau}\, l^-, l^+ \rangle$ and $\nabla\theta = \nabla\ln|H| - \nabla y$ into `QLE^{new}` yields $+2\,\nabla\tau\cdot\nabla\ln|H| - \nabla\tau\cdot\nabla\ln|\Theta_-| - \frac{1}{2}\langle \overline{\nabla}_{\nabla\tau}\, l^-, l^+ \rangle + \tau\Delta y$ (`timelikeQLE_horizon_logMinus_decomposition`, and in $\tilde{y} = \ln|H| + \theta$ via `timelikeQLE_horizon_logPlus_decomposition`).
   * **Disproof witness**: `Papers.arxiv_2407_00593.erratum_line311_sign_check` on $S^2$ with $\tau(x) = \frac{1}{2}x_0$, $|H_0| \equiv 1$, $\alpha_{H_0} \equiv 0$, future-trapped expansions $\Theta_+ \equiv -1$, $\Theta_-(x) = -(2 + x_0)$, and $\alpha_J = -\frac{1}{2}\nabla\ln(2 + x_0) - \nabla x_0$ satisfying all positivity, trappedness, $|\nabla\tau| < 1$, and null-connection hypotheses, showing the literal printed integral differs from $8\pi\,\mathrm{QLE}^{\mathrm{new}}$.

3. **Missing normal-connection and $\nabla\ln|H|$ terms in the $\Delta y$ optimal embedding equation (`Main.tex:316`)**
   * **Source text**: With $y = \ln|H| - \theta$, the unnumbered display equation on `Main.tex:316` writes $\Delta y = \nabla \cdot (\tilde{\rho}_1 \nabla\tau - \alpha_{H_0} - \nabla\theta_0)$, omitting $+\nabla\ln|H| + \alpha_J$ inside the divergence.
   * **Correction**: Since $j^{\mathrm{new}} = \tilde{\rho}_1\nabla\tau - \nabla\theta_0 + \nabla\theta - \alpha_{H_0} + \alpha_J$ and $\nabla\theta = \nabla\ln|H| - \nabla y$, the optimal embedding equation $\nabla \cdot j^{\mathrm{new}} = 0$ is equivalent to $\Delta y = \nabla \cdot (\tilde{\rho}_1\nabla\tau - \alpha_{H_0} - \nabla\theta_0 + \nabla\ln|H| + \alpha_J)$ (`timelikeOEE_horizon_logMinus_iff`).
   * **Disproof witness**: `Papers.arxiv_2407_00593.erratum_line316_missing_connection_terms` on $S^2$ with $\tau \equiv 0$, $|H_0| \equiv 1$, $|H|(x) = \exp(x_0)$, and $\alpha_{H_0} = \alpha_J = 0$: $\nabla\cdot j^{\mathrm{new}} = 0$ holds everywhere on $S^2$, yet $\Delta y(e_0) = -2 \neq 0 = \nabla\cdot(\tilde{\rho}_1\nabla\tau - \alpha_{H_0} - \nabla\theta_0)(e_0)$.

4. **Inequality direction in the Reissner--Nordström inter-horizon range (`Main.tex:365`)**
   * **Source text**: The middle case of the piecewise Reissner--Nordström formula on `Main.tex:365` prints $r_- \le r \ge r_+$.
   * **Correction**: The inter-horizon trapped region is $r_- \le r \le r_+$ (`rnQLM_eq_add_abs_of_between_horizons`, `roundSphereTwo_constant_qlm_rn_between_horizons`).
   * **Disproof witness**: `Papers.arxiv_2407_00593.erratum_line365_interval_direction` for Reissner--Nordström with $M = 1$ and $Q = 1/2$: $r = 1 \in [r_-, r_+]$ has negative lapse $f_{\mathrm{RN}}(1) = -3/4$ and `rnQLM 1 (1/2) 1 = 1 + √(3/4)`, yet $1 \notin \{r \in \mathbb{R} \mid r_- \le r \wedge r_+ \le r\}$.

In `HorizonContinuity.lean`, `HorizonNullBlowup.lean`, and `HorizonEmbeddableLimit.lean`, the horizon-limit results (Theorem 3.2 and Remark 3.3) are formalized on a fixed closed Riemannian manifold `M` with a sequence of smooth extrinsic and gauge data (`|H_k|`, `τ_k`, etc.) satisfying explicit uniform smoothness, gradient, and Laplacian bounds.
