# Realtime Global Optimization of a Fail-Safe Emergency Stop Maneuver (`arXiv:2405.08401v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, integral reformulation, precomputed antiderivative algorithm, and asymptotic complexity analysis from F. Duerr, J. Ziehn, R. Kohlhaas, M. Roschani, M. Ruf, and J. Beyerer, *"Realtime Global Optimization of a Fail-Safe Emergency Stop Maneuver for Arbitrary Electrical / Electronical Failures in Automated Driving"* (`arXiv:2405.08401v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`rootDuerr.tex`) of `arXiv:2405.08401v1` (*"Realtime Global Optimization of a Fail-Safe Emergency Stop Maneuver for Arbitrary Electrical / Electronical Failures in Automated Driving"*, by F. Duerr, J. Ziehn, R. Kohlhaas, M. Roschani, M. Ruf, and J. Beyerer), together with their compiling Lean 4 counterexamples on physical parameters and repaired formalizations.

---

### 1. Missing Linear Displacement Term in the Single Stopping Trajectory (Section III-B)

- **Source location**: `arXiv:2405.08401v1`, Section III-B ("A Single Stopping Trajectory"), displayed piecewise definition of $\sigma(t, v_0, t_{\mathrm{fail}}, a)$ (`rootDuerr.tex`, lines 328–333).
- **Note**: For the decelerating phase $t_{\mathrm{fail}} < t < t_\blacksquare = t_{\mathrm{fail}} - v_0 / a$, the displayed piecewise formula writes
  $$\sigma(t, v_0, t_{\mathrm{fail}}, a) = v_0 \, t_{\mathrm{fail}} + \frac{a \, (t - t_{\mathrm{fail}})^2}{2},$$
  omitting the displacement $v_0 (t - t_{\mathrm{fail}})$ from the initial speed $v_0$ at $t_{\mathrm{fail}}$. Under the paper's standing assumptions $v_0 > 0$ and $a < 0$, this expression gives negative velocity $a(t - t_{\mathrm{fail}}) < 0$ immediately after failure and approaches $v_0 t_{\mathrm{fail}} + v_0^2 / (2a)$ as $t \to t_\blacksquare^-$, which differs from the stopping distance $s_\blacksquare = v_0 t_{\mathrm{fail}} - v_0^2 / (2a)$ by $v_0^2 / a \neq 0$, producing a jump discontinuity at $t_\blacksquare$. Subsequent formulas in Section IV (`rootDuerr.tex`, lines 491, 497, 679, 755) use the kinematically consistent expression $v_0 t + \frac{1}{2} a (t - t_{\mathrm{fail}})^2$.
- **Counterexample and formalization**:
  - `not_continuousAt_rawStoppingTiming` (`Kinematics.lean`) and `erratum_stoppingTiming_middleBranch` (`ErrataAndWitnesses.lean`) prove that at the Fig. 3 parameters ($v_0 = 15\,\mathrm{m/s}$, $t_{\mathrm{fail}} = 0\,\mathrm{s}$, $a = -4\,\mathrm{m/s^2}$), the literal formula evaluates to $-225/8$ for $t < 15/4$ while jumping to $s_\blacksquare = +225/8$ at $t = 15/4$, so it is not continuous at $t_\blacksquare$.
  - `stoppingTiming` (`Kinematics.lean`) uses the repaired middle branch $v_0 t + \frac{1}{2} a (t - t_{\mathrm{fail}})^2$, proved globally continuous (`continuous_stoppingTiming`) and globally $C^1$ (`hasDerivAt_stoppingTiming`, `continuous_stoppingVelocity`).

---

### 2. Inverted Valve Speed Factor in the Transition Time Formula (Section III-C)

- **Source location**: `arXiv:2405.08401v1`, Section III-C ("Adaptation to the Actual Problem"), inline equation (`rootDuerr.tex`, line 352).
- **Note**: The inline text states $t_{\mathrm{valve}} = t_{\mathrm{now}} + \kappa (a_{\mathrm{next}} - a_{\mathrm{prev}})$ using a signed valve speed $\kappa$ with $\mathrm{sign}(\kappa) = \mathrm{sign}(a_{\mathrm{next}} - a_{\mathrm{prev}})$. By contrast, Table I (`rootDuerr.tex`, lines 314–315) specifies $\kappa = 100\,\mathrm{m\,s^{-3}}$ and $\Delta t_{\mathrm{valve}} \le (a_{\max} - a_{\min}) / \kappa = 0.08\,\mathrm{s}$, and Section IV writes $a(t_{\mathrm{fail}}) = a_{\mathrm{prev}} + \kappa t_{\mathrm{fail}}$ (`rootDuerr.tex`, line 679). Multiplying by $\kappa$ rather than dividing by $\kappa$ yields units of $\mathrm{m}^2\,\mathrm{s}^{-5}$ and, for $a_{\mathrm{prev}} = -1\,\mathrm{m/s^2}$, $a_{\mathrm{next}} = -9\,\mathrm{m/s^2}$, gives $t_{\mathrm{now}} - 800\,\mathrm{s}$ (or $t_{\mathrm{now}} + 800\,\mathrm{s}$ with signed $\kappa = -100$), violating $0 \le t_{\mathrm{valve}} - t_{\mathrm{now}} \le 0.08\,\mathrm{s}$.
- **Counterexample and formalization**:
  - `erratum_valveTransitionTime_factor` (`ErrataAndWitnesses.lean`) verifies the Table I counterexample for both $\kappa = 100$ and $\kappa = -100$.
  - `valveTransitionTime` (`Kinematics.lean`) defines $t_{\mathrm{valve}} = t_{\mathrm{now}} + |a_{\mathrm{next}} - a_{\mathrm{prev}}| / \kappa$ for positive scalar valve speed $\kappa > 0$, yielding $0.08\,\mathrm{s}$ and the $32\%$ transition probability $0.08 / 0.25 = 0.32$ cited in the text.

---

### 3. Upper Integration Limits in $\langle P \rangle^{\mathbf{C}}_{\boldsymbol{\varepsilon}}$ (Section IV)

- **Source location**: `arXiv:2405.08401v1`, Section IV ("Problem Simplification"), displayed formula for $\langle P \rangle^{\mathbf{C}}_{\boldsymbol{\varepsilon}}$ (`rootDuerr.tex`, lines 547 and 554).
- **Note**: The inner spatial integrals for $\mathbf{C}_1$ and $\mathbf{C}_2$ write upper integration limits $\sigma^{\mathbf{B}}(t, t - \varepsilon_4)$ and $\sigma^{\mathbf{B}}(t, t_{\mathrm{plan}})$ rather than $\sigma^{\mathbf{C}}(t, t - \varepsilon_4)$ and $\sigma^{\mathbf{C}}(t, t_{\mathrm{plan}})$, even though $\mathbf{C}$ consists of trajectories failing at $t_{\mathrm{fail}} \in [t_{\mathrm{valve}}, t_{\mathrm{plan}}]$ with completed valve deceleration $a_{\mathrm{next}}$ (as later used in Section V-C, lines 959 and 970).
- **Counterexample and formalization**:
  - `erratum_regionC_upperLimit` (`ErrataAndWitnesses.lean`) shows at Fig. 3 parameters ($v_0 = 15$, $a_{\mathrm{prev}} = -4$, $a_{\mathrm{next}} = -2$, $\kappa = 100$, $t_{\mathrm{plan}} = 0.25$, $t = 2$) that $\sigma^{\mathbf{B}}(2, 0.25) = 497.25/8 \neq 431/16 = \sigma^{\mathbf{C}}(2, 0.25)$.
  - `epsIntegralCMulti`, `tendsto_epsIntegralCMulti_eq_penaltyC`, `epsIntegralC`, and `tendsto_eps_integral_C` (`MultiparameterLimits.lean`) use the $\sigma^{\mathbf{C}}$ upper limits and prove convergence to `expectedPenaltyC` (`= penaltyC`) as $\boldsymbol{\varepsilon} \to \boldsymbol{0}^+$.

---

### 4. Quadratic Root Parenthesization and $\alpha_0$ Typo in $\tau_{\mathrm{fail}}^{\mathbf{B}}$ (Sections IV-A1 and IV-A2)

- **Source location**: `arXiv:2405.08401v1`, Sections IV-A1 and IV-A2, displayed formulas for $\tau_{\mathrm{fail}}^{\mathbf{B}}(t, s)$ and $\tau_{\mathrm{fail}}^{\mathbf{B}, \pm}(t, s)$ and definition of $\gamma_\blacksquare$ (`rootDuerr.tex`, lines 703 and 733–735).
- **Note**:
  1. Both displays write $-\frac{\beta_\blacktriangleright \pm \mathrm{sign}(\kappa)}{2 \alpha_\blacktriangleright} \sqrt{D_\blacktriangleright}$ and $\frac{-\beta_\blacksquare \pm \mathrm{sign}(\kappa)}{2 \alpha_\blacksquare} \sqrt{D_\blacksquare}$, placing the discriminant square root outside the fraction multiplying $-\beta \pm \mathrm{sign}(\kappa)$ rather than inside the numerator as $\frac{-\beta \pm \mathrm{sign}(\kappa)\sqrt{D}}{2 \alpha}$.
  2. In Section IV-A2 (line 735), $\gamma_\blacksquare = -v_0^2 - 2 \alpha_0 s$ uses the symbol $\alpha_0$ instead of $a_{\mathrm{prev}}$.
- **Counterexample and formalization**:
  - `erratum_tauB_outerSqrt` (`ErrataAndWitnesses.lean`) proves on Fig. 3 parameters ($v_0 = 15$, $a_{\mathrm{prev}} = -4$, $\kappa = 100$, $t = 2$, $s = 28$ for $\mathbf{B}_\blacktriangleright$ and $s = 753/20$ for $\mathbf{B}_\blacksquare$) that the literal expressions `rawTauBPlay`, `rawTauBStop`, and `rawTauBStopAlpha0` (built with `rawGammaBStop`) fail to satisfy the defining quadratic equations $\tilde{\sigma}^{\mathbf{B}}(t, \tau) = s$ and $\sigma^{\mathbf{B}}_\blacksquare(\tau) = s$ (accompanied by minimal algebraic checks `rawTauBPlay_counterexample` and `rawTauBStop_counterexample` in `SubstitutionCalculus.lean`).
  - `tauBPlay` and `tauBStop` (`SubstitutionCalculus.lean`) implement the repaired quadratic roots and are proved right-inverses (`approxSigmaBPlay_tauBPlay`, `sigmaBStop_tauBStop`) with exact derivatives (`hasDerivAt_tauBPlay`, `hasDerivAt_tauBStop`).

---

### 5. Singular Failure-Time Interval in $\mathbf{B}_\blacksquare$ (Section IV-A2)

- **Source location**: `arXiv:2405.08401v1`, Section IV-A2 ("$\mathbf{B}_\blacksquare$---Vehicle at rest, valve stopped in transition"), inline text and equivalence (`rootDuerr.tex`, lines 739–743).
- **Note**: For $\kappa < 0$ (when $a_{\mathrm{next}} < a_{\mathrm{prev}} < 0$), the singular points of $\sigma^{\mathbf{B}}_\blacksquare(t_{\mathrm{fail}})$ are $t_{\mathrm{fail}}^\pm = (-a_{\mathrm{prev}} \pm \sqrt{-\frac{1}{2}\kappa v_0}) / \kappa$. The text states that only $t_{\mathrm{fail}}^+$ can lie in $[t_{\mathrm{now}}, t_{\mathrm{valve}}]$ and writes $t_{\mathrm{fail}}^+ \in [t_{\mathrm{now}}, t_{\mathrm{valve}}] \iff v_0 < -2 a_{\mathrm{next}}^2 / \kappa$. In fact, under $t_{\mathrm{now}} = 0$, $a_{\mathrm{prev}} < 0$, $v_0 \ge 0$, and $\kappa < 0$, the numerator $-a_{\mathrm{prev}} + \sqrt{-\frac{1}{2}\kappa v_0}$ is strictly positive, so $t_{\mathrm{fail}}^+ < 0$ always; it is the other root $t_{\mathrm{fail}}^-$ that can lie in $[0, t_{\mathrm{valve}}]$, and $t_{\mathrm{fail}}^- \in [0, (a_{\mathrm{next}} - a_{\mathrm{prev}})/\kappa]$ holds if and only if both bounds $-2 a_{\mathrm{prev}}^2 / \kappa \le v_0 \le -2 a_{\mathrm{next}}^2 / \kappa$ hold.
- **Counterexample and formalization**:
  - `erratum_singInterval_BStop` (`ErrataAndWitnesses.lean`) exhibits Table I parameters ($a_{\mathrm{prev}} = -5$, $a_{\mathrm{next}} = -9$, $\kappa = -100$, $v_0 = 0.1$) where $0 < v_0 < 1.62 = -2 a_{\mathrm{next}}^2 / \kappa$ yet neither $t_{\mathrm{fail}}^+$ nor $t_{\mathrm{fail}}^-$ lies in $[0, 0.04]$, as well as $v_0 = 1.0 \in [0.5, 1.62]$ where $t_{\mathrm{fail}}^+ < 0$ while $t_{\mathrm{fail}}^- \in [0, 0.04]$.
  - `tauBStopSingPlus_neg_of_neg` and `tauBStopSingMinus_mem_Icc_iff` (`SubstitutionCalculus.lean`) prove the general sign and interval equivalence.

---

### 6. Partial Derivatives $\partial \tau_{\mathrm{fail}}^{\mathbf{B}} / \partial s$ and $\partial \tau_{\mathrm{fail}}^{\mathbf{C}} / \partial s$ (Section IV-A5)

- **Source location**: `arXiv:2405.08401v1`, Section IV-A5 ("Partial Derivatives of $\tau_{\mathrm{fail}}(t, s)$ over $\mathbf{B} \mathbin{\dot{\cup}} \mathbf{C}$"), displayed piecewise formulas (`rootDuerr.tex`, lines 791 and 809).
- **Note**:
  1. In the $\mathbf{B}_\blacktriangleright$ branch (`rootDuerr.tex`, line 791), the radicand is printed as $\sqrt{\beta_\blacktriangleright - 4 \alpha_\blacktriangleright \gamma_\blacktriangleright + 4 \alpha_\blacktriangleright s}$, omitting the square on $\beta_\blacktriangleright$.
  2. In the $\mathbf{C}_\blacktriangleright$ branch (`rootDuerr.tex`, line 809), the denominator is printed as $\sqrt{-a_{\mathrm{next}}} \sqrt{2 v_0 t + 2 s}$ with $+2s$ instead of $-2s$ (Section V-C, line 941, uses the correct $\sqrt{2 v_0 \hat{t} - 2 \hat{s}}$).
- **Counterexample and formalization**:
  - `rawDerivTauCPlay_counterexample` (`SubstitutionCalculus.lean`), `erratum_derivTauBPlay_missingSquare`, and `erratum_derivTauCPlay_sign` (`ErrataAndWitnesses.lean`) prove both discrepancies on Fig. 3 parameters ($v_0 = 15$, $a_{\mathrm{prev}} = -4$, $t = 2$, $s = 28$): the un-squared $\mathbf{B}_\blacktriangleright$ radicand is $-4640 < 0$ (versus true derivative $1/196$), and the $+2s$ formula gives $(2\sqrt{116})^{-1} \neq 1/4$.
  - `hasDerivAt_tauBPlay` and `hasDerivAt_tauCPlay` (`SubstitutionCalculus.lean`) establish the exact derivatives via `HasDerivAt`.

---

### 7. Discretization Envelopes, First-Step Deviation Bound, and $\mathcal{I}^{\mathbf{B}}$ Lookup (Sections V-A and V-B)

- **Source location**: `arXiv:2405.08401v1`, Sections V-A and V-B (`rootDuerr.tex`, lines 842–843, 865, and 912).
- **Note**:
  1. The envelope definitions (`rootDuerr.tex`, lines 842–843) set $\sigma_{\min}(t) = \sigma(t, t_{\mathrm{fail}} = (a_{\max} - a_{\mathrm{prev}})/\kappa, a_{\max})$ and $\sigma_{\max}(t) = \sigma(t, t_{\mathrm{fail}} = (a_{\min} - a_{\mathrm{prev}})/\kappa, a_{\min})$, swapping $a_{\min}$ and $a_{\max}$ (since $a_{\min} < a_{\max} < 0$, stronger braking $a_{\min}$ gives shorter distances). Moreover, even after un-swapping $a_{\min}$ and $a_{\max}$ with $\kappa > 0$, $\sigma_{\min}(t) \le \sigma_{\max}(t)$ holds for all $t$ only when $2 a_{\mathrm{prev}} \le a_{\min} + a_{\max}$; in general, the uniform envelope over all $t_{\mathrm{fail}} \in [t_{\mathrm{now}}, t_{\mathrm{plan}}]$ and $a_{\mathrm{next}} \in [a_{\min}, a_{\max}]$ is $[\sigma(t, v_0, t_{\mathrm{now}}, a_{\min}),\, \sigma(t, v_0, t_{\mathrm{plan}}, a_{\max})]$.
  2. The first-step positional approximation bound (`rootDuerr.tex`, line 865) writes $v_0 t - (v_0 t + \frac{1}{2} a_{\max} \hat{\Delta} t) \le \frac{1}{2} a_{\max} \hat{\Delta} t^2 = 4.5\,\mathrm{cm}$, omitting the square on $\hat{\Delta} t$ on the left-hand side and writing $a_{\max} = -1\,\mathrm{m/s^2}$ (which gives $-0.005\,\mathrm{m} < 0$) instead of $-a_{\min} = 9\,\mathrm{m/s^2}$ (which gives $\frac{1}{2} \cdot 9 \cdot (0.1)^2 = 0.045\,\mathrm{m} = 4.5\,\mathrm{cm}$).
  3. The discrete antiderivative $\mathcal{I}^{\mathbf{B}}(\hat{t}, \hat{s})$ (`rootDuerr.tex`, line 912) subtracts the point value $-W^{\mathbf{B}}(\hat{t}, \sigma(\hat{t}, t_{\mathrm{now}}))$ rather than the cumulative prefix sum $-\sum_{\{s \in \hat{S}(\hat{t}) \mid s \le \sigma(\hat{t}, t_{\mathrm{now}})\}} W^{\mathbf{B}}(\hat{t}, s)$, leaving uncancelled grid contributions strictly below $\sigma(\hat{t}, t_{\mathrm{now}})$.
- **Counterexample and formalization**:
  - `erratum_sigmaMinMax_bounds`, `erratum_firstStepBound_sign`, and `erratum_antiderivB_pointSubtraction` (`ErrataAndWitnesses.lean`), together with `sigmaMinEnvelope_gt_sigmaMaxEnvelope_counterexample` and `rawSigmaMaxEnvelope_lt_rawSigmaMinEnvelope_counterexample` (`DiscretizationAndComplexity.lean`), prove all three counterexamples on Table I and Fig. 3 parameters (and `rawAntiderivB_counterexample` in `DiscretizationAndComplexity.lean` gives a minimal two-point grid witness on $\{0, 1\}$).
  - `familyTiming_mem_uniformEnvelope`, `firstStepPosDiff_le`, `evalB`, `evalB_eq_sum_Ioc`, and `evalB_eq_sum_Ioc_of_nonpos` (`DiscretizationAndComplexity.lean`) establish the repaired uniform enclosure, sharp first-step bound, and exact prefix-sum difference equivalence.

## Source & Attribution

- **Title**: *Realtime Global Optimization of a Fail-Safe Emergency Stop Maneuver for Arbitrary Electrical / Electronical Failures in Automated Driving*
- **Author(s)**: F. Duerr, J. Ziehn, R. Kohlhaas, M. Roschani, M. Ruf, J. Beyerer
- **Copyright**: Copyright © 2024 F. Duerr, J. Ziehn, R. Kohlhaas, M. Roschani, M. Ruf, J. Beyerer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.08401 (`arXiv:2405.08401v1`); DOI: https://doi.org/10.1109/ITSC45102.2020.9294578; 2020 IEEE 23rd International Conference on Intelligent Transportation Systems (ITSC)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

All definitions, lemmas, and theorems in this formalization are proved in Lean 4 with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and no custom axioms.

- **Included in formalization**:
  - **Section III (Mathematical Model)**: Planar rear-axle trajectories, arc-length path–velocity decomposition $\xi(t) = \bar{\xi}(\sigma(t))$, Euler–Lagrange and risk penalty functionals, $C^1$ regularity and monotonicity of single stopping trajectories $\sigma(t, v_0, t_{\mathrm{fail}}, a)$, linear valve transition dynamics $\alpha(a_{\mathrm{prev}}, a_{\mathrm{next}}, t_{\mathrm{fail}})$, and the expected-risk optimization problem $\arg\min_{a_{\mathrm{next}}} \frac{1}{\Delta t_{\mathrm{plan}}} \langle P(\dots, a_{\mathrm{next}}, \dots) \rangle$.
  - **Section IV (Problem Simplification)**: Joint continuity of the two-parameter trajectory family on the reachable space–time rectangle, Fubini interchange of the time and failure-time integrals, partition of the integration domain into $\mathbf{A} \sqcup \mathbf{B}_1 \sqcup \mathbf{B}_2 \sqcup \mathbf{C}_1 \sqcup \mathbf{C}_2$, invariance of $\langle P \rangle^{\mathbf{A}}$ with respect to $a_{\mathrm{next}}$, degeneracy $\langle P \rangle^{\mathbf{B}} = 0$ when $a_{\mathrm{next}} = a_{\mathrm{prev}}$, cubic Taylor expansion and truncation error bound $|\sigma^{\mathbf{B}} - \tilde{\sigma}^{\mathbf{B}}| \le \frac{|\kappa|}{2} t_{\mathrm{valve}}^3$ on $\mathbf{B}_\blacktriangleright$, quadratic root inverses $\tau_{\mathrm{fail}}^{\mathbf{B}}$ and $\tau_{\mathrm{fail}}^{\mathbf{C}}$, partial derivatives $\partial \tau_{\mathrm{fail}} / \partial s$, singular failure-time classification on $\mathbf{B}_\blacksquare$, pushforward change-of-variables identities, and $\boldsymbol{\varepsilon} \to \boldsymbol{0}^+$ convergence of the regularized spatial integrals.
  - **Section V (Problem Solution)**: Discretized grids $\hat{T}, \hat{S}, \hat{S}(t), \hat{A}$, uniform trajectory envelopes, first-step positional approximation bound, candidate-invariant weights $W^{\mathbf{B}}, W^{\mathbf{C}_\blacktriangleright}, W^{\mathbf{C}_\blacksquare}$, cumulative prefix-sum antiderivatives $\mathcal{I}^{\mathbf{B}}, \mathcal{I}^{\mathbf{C}_\blacktriangleright}, \mathcal{I}^{\mathbf{C}_\blacksquare}$, exact equivalence between table-lookup evaluators and direct spatial sums across moving, stopped, and transition-crossing regimes, and global minimizer attainment over finite candidate sets $\hat{A}$.
  - **Section VI (Practical Results)**: Exact operation-count and space-cell formulas, asymptotic complexity bounds $\mathcal{O}(|\hat{A}|\,|\hat{T}|\,|\hat{S}|)$ for the direct solver versus $\mathcal{O}(|\hat{S}|\,|\hat{T}| + |\hat{A}|\,|\hat{T}|)$ time and $\mathcal{O}(|\hat{S}|\,|\hat{T}|)$ space for the precomputed antiderivative solver, strict operation-count improvement and $\Omega(\min(|\hat{A}|, |\hat{S}|))$ speedup bounds, and full instantiations on the reference parameters and scenarios from Table I, Fig. 3, and Fig. 7.
  - **Statement Discrepancies**: Compiling Lean counterexamples and amended theorems for formula and sign discrepancies in `arXiv:2405.08401v1` (see `## Formalization Notes`).
- **Outside formal scope**: Hardware wall-clock timings measured on Intel Core i7-2600, Intel Core i5-470UM, and Raspberry Pi 3 processors and synthetic Brownian-noise / traffic-simulation visualizations in Section VI are empirical software evaluations rather than formal mathematical theorems; their underlying operation-count complexity laws and scenario parameters are verified formally.

## Section-to-Module Mapping

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section III-A–C | [`Papers/arxiv_2405_08401/Kinematics.lean`](Papers/arxiv_2405_08401/Kinematics.lean) | `PlanarTrajectory`, `IsPathVelocityDecomp`, `eulerLagrangePenalty`, `riskPenalty`, `stoppingTime`, `stoppingDist`, `stoppingTiming`, `hasDerivAt_stoppingTiming`, `valveTransitionTime`, `effectiveAccel`, `familyTiming`, `expectedPenalty`, `normalizedExpectedPenalty`, `IsOptimalDeceleration` |
| Section IV & Section V-A | [`Papers/arxiv_2405_08401/FubiniDecomposition.lean`](Papers/arxiv_2405_08401/FubiniDecomposition.lean) | `sigmaA`, `sigmaC`, `expectedPenalty_fubini_swap`, `penaltyA`, `penaltyB`, `penaltyC`, `expectedPenalty_eq_penaltyA_add_penaltyB_add_penaltyC`, `isMinOn_expectedPenalty_iff_penaltyB_add_penaltyC`, `penaltyB_eq_zero_of_eq`, `penaltyB_add_penaltyC_sub_short` |
| Section IV-A1–A5 | [`Papers/arxiv_2405_08401/SubstitutionCalculus.lean`](Papers/arxiv_2405_08401/SubstitutionCalculus.lean) | `sigmaBPlay`, `approxSigmaBPlay`, `abs_sigmaBPlay_sub_approxSigmaBPlay_le`, `tauBPlay`, `tauBStop`, `tauBStopSingMinus_mem_Icc_iff`, `tauCPlay`, `tauCStop`, `derivTauB`, `derivTauC`, `tauStopCurveB_spec`, `derivTauB_nonneg` |
| Section IV-A5 | [`Papers/arxiv_2405_08401/PushforwardLimits.lean`](Papers/arxiv_2405_08401/PushforwardLimits.lean) | `integral_stoppingTiming_C_eq`, `integral_approxSigmaBPlay_eq`, `integral_sigmaBStop_eq`, `expectedPenaltyC_eq_penaltyC`, `abs_penaltyB_sub_expectedPenaltyBQuadApprox_le`, `expectedPenaltyBQuadApprox_eq_play_add_middle_add_stop` |
| Section IV (Eqs. 25–27) | [`Papers/arxiv_2405_08401/MultiparameterLimits.lean`](Papers/arxiv_2405_08401/MultiparameterLimits.lean) | `epsFilter2`, `epsFilter3`, `epsIntegralCMulti`, `tendsto_epsIntegralCMulti_eq_penaltyC`, `epsIntegralBPlayMulti`, `epsIntegralBBandMulti`, `epsIntegralBStopMulti`, `tendsto_epsIntegralBMulti`, `tendsto_epsIntegralBThreeZone_eq_quadApprox`, `tendsto_eps_integral_C`, `tendsto_eps_integral_B` |
| Section V-A–C & Section VI | [`Papers/arxiv_2405_08401/DiscretizationAndComplexity.lean`](Papers/arxiv_2405_08401/DiscretizationAndComplexity.lean) | `timeGrid`, `spaceGrid`, `activeSpaceGrid`, `accelGrid`, `familyTiming_mem_uniformEnvelope`, `firstStepPosDiff_le`, `prefixSum`, `antiderivB`, `antiderivCPlay`, `antiderivCStop`, `evalB_eq_sum_Ioc`, `evalB_eq_sum_Ioc_of_nonpos`, `evalCSplit_eq_sum_Ioc`, `evalCandidateTotal_eq_sum`, `exists_minOn_accelGrid`, `directSolverOps_isBigO`, `proposedTotalOps_isBigO`, `proposedTotalOps_speedup_factor` |
| Table I, Fig. 3, Fig. 7 & Formalization notes | [`Papers/arxiv_2405_08401/ErrataAndWitnesses.lean`](Papers/arxiv_2405_08401/ErrataAndWitnesses.lean) | `erratum_stoppingTiming_middleBranch`, `erratum_valveTransitionTime_factor`, `erratum_tauB_outerSqrt`, `erratum_singInterval_BStop`, `erratum_derivTauCPlay_sign`, `erratum_derivTauBPlay_missingSquare`, `erratum_regionC_upperLimit`, `erratum_firstStepBound_sign`, `erratum_sigmaMinMax_bounds`, `erratum_antiderivB_pointSubtraction`, `witness_figure2_transition`, `witness_figure5a_constantValve`, `witness_figure5b_strongerBraking`, `witness_tableI_discreteGrid`, `witness_nonsingular_B_and_evalCandidateTotal` |
| Umbrella Export | [`Papers/arxiv_2405_08401.lean`](Papers/arxiv_2405_08401/) | Re-exports all seven submodules under `Papers.arxiv_2405_08401` |
