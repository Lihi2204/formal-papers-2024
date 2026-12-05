# Nonlinear Integral Extension of PID Control (`arXiv:2404.02502v3`)

## Formalization Notes

All items below refer to compiled statements in `ADJ_paper_ACCEPTED_for_Arxiv.tex` (`arXiv:2404.02502v3`).

### 1. Sign of Decay Parameters $\lambda_1, \lambda_2$ in Pole Placement (Section 3.2, eqs. (19)–(21))

- **Note**: Section 3.2 assumes real parameters $\lambda_1, \lambda_2 < 0$ while stating that the stable closed-loop transfer function $S_{\sigma y}(s)$ has a double pole at $-\lambda_1$ and a simple pole at $-\lambda_2$, with control gains $a = 2\lambda_1 + \lambda_2$, $b = \lambda_1^2 + 2\lambda_1\lambda_2$, $\Omega = \lambda_1^2 \lambda_2$ (eq. (19)) and step response $y(t) = \Gamma(\exp(-\lambda_2 t) - (1 - (\lambda_2 - \lambda_1)t)\exp(-\lambda_1 t))$ (eq. (20)). If $\lambda_1, \lambda_2 < 0$, then $a < 0$ and $\Omega < 0$ (violating the standing positivity conditions $a, b, \Omega > 0$), the poles $-\lambda_1, -\lambda_2 > 0$ lie in the open right half-plane, and $y(t)$ diverges exponentially as $t \to +\infty$.
- **Counterexample and formalization**: Formalized in `Papers/arxiv_2404_02502/Errata.lean`:
  - `erratum_negative_lambda_counterexample` exhibits $\lambda_1 = -1 < 0, \lambda_2 = -2 < 0$, where $a = -4 < 0$, $\Omega = -2 < 0$, `pidMatrix (-4) 5 (-2)` fails Hurwitz stability (having real eigenvalue $1 > 0$), and $y(t) \to +\infty$.
  - `erratum_positive_lambda_repaired` proves that for $\lambda_1, \lambda_2 > 0$, all gains $a, b, \Omega > 0$ satisfy $\Omega < a b$, `pidMatrix a b Ω` is Hurwitz stable, and $y(t) \to 0$ as $t \to \infty$ (with $\lambda_1 \neq \lambda_2$ giving the non-degenerate unit-step response).

### 2. Actuator-Extended Loop Transfer Function Denominator (Section 3.4, eq. (24))

- **Note**: When the double-integrator plant $G(s) = s^{-2}$ is cascaded with actuator dynamics $F(s)$ (giving $G_{\mathrm{ext}}(s) = F(s)/s^2$) in feedback with the linear PID controller $C(s) = (a s^2 + b s + c)/s$, the closed-loop transfer function from the nonlinear feedback signal to the integral output $z = \int y\,dt$ is
  $$H_{\mathrm{true}}(s) = \frac{1}{s} \cdot \frac{G_{\mathrm{ext}}(s)}{1 + C(s) G_{\mathrm{ext}}(s)} = \frac{F(s)}{s^3 + F(s)(a s^2 + b s + c)},$$
  rather than $F(s) / (s^3 + a s^2 + b s + c)$ (eq. (24)), which omits the factor $F(s)$ multiplying $a s^2 + b s + c$ in the denominator.
- **Counterexample and formalization**: Formalized in `Papers/arxiv_2404_02502/Errata.lean`:
  - `erratum_actuator_tf_counterexample` shows that for $F(s) = 2 / (s + 1)$ and $a = b = c = 1$ at $s = 0$, $H_{\mathrm{true}}(0) = 1$ whereas eq. (24) evaluates to $2 \neq 1$.
  - `erratum_actuator_tf_repaired` establishes $H_{\mathrm{true}}(0) = 1/c$ whenever $F(0) \neq 0$ and $c \neq 0$ (and `actuatorLoopTF_eq_feedback` in `DisturbanceRejection.lean` proves the general algebraic identity for all $s \neq 0$).

### 3. Signed Frequency Variable in $|S_{\sigma y}(j\omega)|$ (Section 3.2, eq. (17))

- **Note**: Section 2 ("Notations") defines $\omega \in \mathbb{R}$ as a signed angular frequency, and eq. (17) writes $|S_{\sigma y}(j\omega)| = \omega / \sqrt{(b\omega - \omega^3)^2 + (\Omega - a\omega^2)^2}$ with $\omega$ rather than $|\omega|$ in the numerator (which holds for $\omega \ge 0$ but is negative for $\omega < 0$).
- **Counterexample and formalization**: Formalized in `Papers/arxiv_2404_02502/Errata.lean` (`erratum_signed_freq_modulus_counterexample` at $a = 1, b = 2, \Omega = 1, \omega = -1$, where $\|S_{\sigma y}(-j)\| = 1$ while the signed expression equals $-1$; `erratum_abs_freq_modulus_repaired` proves the exact identity with $|\omega|$ for all $\omega \in \mathbb{R}$).

### 4. Omitted Input Vector $B$ in State-Space Transfer Function Formula (Section 2.2, eq. (6))

- **Note**: Eq. (6) prints $H(s) = C(sI - A)^{-1} + D$ omitting the input vector $B$; Section 3.1 (eq. (13)) uses the standard SISO expression $H(s) = C(sI - A)^{-1} B$ (with $D = 0$), which is formalized via `Matrix.sisoTransferFun` in `Papers/arxiv_2404_02502/Basic.lean`.

## Source & Attribution

- **Title**: *Nonlinear integral extension of PID control with improved convergence of perturbed second-order dynamic systems*
- **Author(s)**: Michael Ruderman
- **Copyright**: Copyright © 2025 Michael Ruderman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02502 (`arXiv:2404.02502v3`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

This Lean 4 development formalizes all mathematical definitions, propositions, theorems, remarks, and analytical examples of Michael Ruderman, *Nonlinear integral extension of PID control with improved convergence of perturbed second-order dynamic systems* (`arXiv:2404.02502v3`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2404_02502`.

- **Scope note**: Sections 1–3 (all control-theoretic models, transfer functions, Routh–Hurwitz and circle-criterion stability theorems, disturbance rejection and unit-step transient response analysis, numerical example verifications, and actuator dynamics extension) and the normalized parameter table of Section 4 (Table 1) are formalized in full; the hardware voice-coil actuator experiment of Section 4 is empirical and omitted.
- **Source discrepancies**: Four minor formula/sign discrepancies in `arXiv:2404.02502v3` (the sign of $\lambda_1, \lambda_2$ in Section 3.2 eqs. (19)–(21), the missing $F(s)$ factor in the denominator of Section 3.4 eq. (24), the omitted input vector $B$ in Section 2.2 eq. (6), and the absolute value $|\omega|$ in the numerator of Section 3.2 eq. (17)) are documented with compiling counterexamples and amended theorems in `## Formalization Notes` and `Papers/arxiv_2404_02502/Errata.lean`.

## Module Map

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1, eqs. (1)–(4) | `Papers/arxiv_2404_02502/Basic.lean` | `pidMatrix`, `charpoly_pidMatrix`, `isHurwitzStable_pidMatrix_iff`, `linearPid_const_disturbance_exp_conv` |
| Section 2.2, Theorem 1, eqs. (5)–(7) | `Papers/arxiv_2404_02502/Basic.lean` | `InSectorZeroK`, `circle_criterion_timeVarying_sector`, `circle_criterion_pid_ground_witness` |
| Section 3.1, Theorem 2, Remark 1, eqs. (8)–(13) | `Papers/arxiv_2404_02502/AbsoluteStability.lean` | `nlPidGain`, `nlPidControl`, `nlPidField`, `nlPidSectorNonlinearity`, `nlPidCircleLHS`, `circleCond_nlPid_iff`, `nlPid_globally_asymptotically_stable`, `exists_global_nlPid_trajectory`, `nlPidCircleLHS_zero`, `tendsto_nlPidCircleLHS_cobounded` |
| Section 3.2, eqs. (14)–(21) | `Papers/arxiv_2404_02502/DisturbanceRejection.lean` | `doubleIntegratorTF`, `frozenPidTF`, `disturbanceOutputTF`, `disturbanceFreqMag`, `norm_disturbanceOutputTF_imag`, `disturbanceFreqMag_anti_lowFreq`, `disturbanceFreqMag_resonant_strictMono`, `stepTransientResp`, `stepTransientRespOmega`, `stepTransientResp_ode`, `stepTransientRespOmega_strictAnti` |
| Section 3.2 Numerical Example & Section 4 Table 1 | `Papers/arxiv_2404_02502/DisturbanceRejection.lean` | `numExample_hurwitz`, `numExample_poles_2c`, `numExample_circleCond_d_le_three`, `table1_nlPid_hurwitz` |
| Section 3.4, eqs. (22)–(24) | `Papers/arxiv_2404_02502/DisturbanceRejection.lean` | `actuatorExtendedPlantTF`, `actuatorLoopTF_exact`, `actuatorLoopTF_eq_feedback`, `firstOrderActuatorTF` |
| Formalization notes counterexamples & repairs | `Papers/arxiv_2404_02502/Errata.lean` | `erratum_negative_lambda_counterexample`, `erratum_positive_lambda_repaired`, `erratum_signed_freq_modulus_counterexample`, `erratum_abs_freq_modulus_repaired`, `erratum_actuator_tf_counterexample`, `erratum_actuator_tf_repaired` |
