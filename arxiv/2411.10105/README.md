# Parametric Autoresonance with Time-Delayed Control

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical model, multiple-scales slow-flow derivation, linear stability analysis, and critical time-delay thresholds in Somnath Roy, Mattia Coccolo, and Miguel A. F. Sanjuán, *Parametric Autoresonance with Time-Delayed Control* (`arXiv:2411.10105v2`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following three algebraic discrepancies appear in the compiled LaTeX source (`SANJUAN_main_R1.tex`, `arXiv:2411.10105v2`):

### 1. Characteristic Polynomial Sign and Routh–Hurwitz Trace Inequality (`Eq. (16)` and Section II.B)

- **Source text**: `Eq. (16)` writes the characteristic equation of the linearized $2 \times 2$ slow-flow Jacobian $J$ as
  $$s^2 + \mathrm{Tr}(J)s + \det(J) = 0,$$
  and the text immediately following `Eq. (17)` states that the steady-state vibration is asymptotically stable if and only if $\mathrm{Tr}(J) > 0$ and $\det(J) > 0$.
- **Exact formulation**: For a $2 \times 2$ real matrix $J$, the characteristic polynomial is $\det(sI_2 - J) = s^2 - \mathrm{tr}(J)s + \det(J)$ (`slowFlowJacobian_charpoly_eval`), and the two-dimensional Routh–Hurwitz criterion (`IsQuasiSteadyFixedPoint.isHurwitzStable_jacobian_iff`) requires
  $$\mathrm{tr}(J) < 0 \quad \text{and} \quad \det(J) > 0$$
  for all eigenvalues to have strictly negative real part (`IsQuasiSteadyFixedPoint.isLocallyAsymptoticallyStable`). Notably, the threshold locus $\mathrm{tr}(J) = 0$ yielding $k_{\mathrm{th}} = \gamma\omega / \sin(\omega\bar{\beta})$ (`Eq. (18)`) is unaffected, while $k > k_{\mathrm{th}}$ (with $\sin(\omega\bar{\beta}) > 0$) corresponds to $\mathrm{tr}(J) > 0$, i.e., linear instability of the quasi-steady fixed point and onset of autoresonant amplitude growth.
- **Compiling counterexample**: `errata_trace_pos_not_hurwitz` in [`Papers/arxiv_2411_10105/Stability.lean`](Papers/arxiv_2411_10105/Stability.lean) constructs an explicit non-degenerate nontrivial quasi-steady fixed point $(\hat{A}, \hat{\psi}) = (1, -\pi/12)$ of the slow-flow equations (with strictly positive parameters $\Lambda = 1$, $\Gamma = 1$, $h = 1/5$, $g = 21/10$, $\beta = \pi/6$, $\zeta = 1$, $\tau_0 = 1$, $\sigma = 5/4 + 11\sqrt{3}/10$) at which $\mathrm{tr}(J) = 1/20 > 0$ and $\det(J) = 3\sqrt{3}/80 > 0$, yet `J.charpoly.eval 1 ≠ 1 ^ 2 + J.trace * 1 + J.det` and $J$ is not Hurwitz stable.

### 2. Factor of $1/2$ in the Quasi-Steady Detuning and Amplitude Formulas (`Eq. (12)` and `Eq. (13)`)

- **Source text**: Eliminating $\hat{\psi}$ from $F_1(\hat{A}, \hat{\psi}) = 0$ and $F_2(\hat{A}, \hat{\psi}) = 0$ at a nontrivial quasi-steady fixed point ($\hat{A} \neq 0$), `Eq. (12)` writes
  $$\sigma = \frac{1}{\omega^2}\left[\left(2\mu t + k\cos(\omega\bar{\beta}) - \frac{3\alpha\hat{A}^2}{4}\right) \pm \left(\omega^4 h^2 - 4(\omega\gamma - k\sin(\omega\bar{\beta}))^2\right)^{1/2}\right],$$
  and `Eq. (13)` carries the same unscaled radical into $\hat{A}$.
- **Exact formulation**: From $\frac{h}{4}\sin(2\hat{\psi}) = \frac{\Gamma - g\sin\beta}{2}$ and $\frac{h}{4}\cos(2\hat{\psi}) = \frac{3\Lambda\hat{A}^2/4 + \sigma - 2\zeta\tau_0 - g\cos\beta}{2}$, squaring and summing via $\sin^2(2\hat{\psi}) + \cos^2(2\hat{\psi}) = 1$ gives
  $$\left(\sigma - \left(2\zeta\tau_0 + g\cos\beta - \frac{3\Lambda\hat{A}^2}{4}\right)\right)^2 = \frac{h^2 - 4(\Gamma - g\sin\beta)^2}{4},$$
  so solving for $\sigma$ and $\hat{A}^2$ includes a factor of $\frac{1}{2}$ in front of the square root (`IsQuasiSteadyFixedPoint.detuning_physical_branches` and `IsQuasiSteadyFixedPoint.amplitude_sq_physical_branches`).
- **Compiling counterexample**: `errata_eq12_missing_half_factor` in [`Papers/arxiv_2411_10105/SlowFlow.lean`](Papers/arxiv_2411_10105/SlowFlow.lean) exhibits the non-degenerate nontrivial quasi-steady fixed point $(\hat{A}, \hat{\psi}) = (1, 0)$ with strictly positive parameters $\omega = 1$, $\omega_0 = 1/2$, $\varepsilon = 1/2$, $\gamma = 1$, $\alpha = 1$, $h = 1/2$, $k = 1$, $\bar{\beta} = \pi/2$, $\mu = 1$, $\tau_0 = 1$, satisfying $\omega_0^2/\omega^2 = 1 - \varepsilon\sigma$ and $\sigma = 3/2$, whereas the unscaled radical yields detuning values $7/4, 3/4 \neq 3/2$ and squared-amplitude values $4/3, 0 \neq 1$.

### 3. Frequency Factor $\omega$ in the Time-Chirp Term (`2\mu t` vs `2\mu\tau_0 = 2\omega\mu t` in `Eq. (12)` and `Eq. (13)`)

- **Source text**: Both `Eq. (12)` and `Eq. (13)` write `2\mu t` inside the bracketed physical-parameter formulas `(1/\omega^2)[2\mu t + \dots]` and `[4/(3\alpha)][2\mu t + \dots]`, and compiled `Fig. 1` plots the literal `Eq. (13)` expression.
- **Exact formulation**: Under the dimensionless time $\tau = \omega t$ (`Eq. (2)`), the fast scale $\tau_0 = \varepsilon^0 \tau = \omega t$ (`Eq. (4)`), and the rescaled chirp rate $\zeta = \mu / \omega^2$, the term $2\zeta\tau_0$ in `Eq. (11)` becomes
  $$2\zeta\tau_0 = \frac{2\mu\tau_0}{\omega^2} = \frac{2\mu(\omega t)}{\omega^2} = \frac{2\omega\mu t}{\omega^2},$$
  contributing $2\mu\tau_0 = 2\omega\mu t$ rather than $2\mu t$ inside the physical bracket (`IsQuasiSteadyFixedPoint.detuning_physical_branches_of_time` and `IsQuasiSteadyFixedPoint.amplitude_sq_physical_branches_of_time`).
- **Compiling counterexample**: `errata_eq12_eq13_missing_omega_factor` in [`Papers/arxiv_2411_10105/SlowFlow.lean`](Papers/arxiv_2411_10105/SlowFlow.lean) exhibits the nontrivial quasi-steady fixed point $(\hat{A}, \hat{\psi}) = (1, 0)$ for $\omega = 1/2$, $\omega_0 = 1/4$, $\varepsilon = 3/5$, $\gamma = 1/2$, $\alpha = 1$, $h = 1/2$, $k = 1/4$, $\bar{\beta} = \pi$, $\mu = 1$, $t = 1$, $\tau_0 = \omega t = 1/2$, $\sigma = 5/4$, where even with the $1/2$ radical factor restored, substituting $2\mu t$ instead of $2\mu\omega t$ yields detuning values $21/4, 19/4 \neq 5/4$ and squared-amplitude values $7/3, 13/6 \neq 1$.

## Source & Attribution

- **Title**: *Parametric Autoresonance with Time-Delayed Control*
- **Author(s)**: Somnath Roy, Mattia Coccolo, Miguel A. F. Sanjuán
- **Copyright**: Copyright © 2024 Somnath Roy, Mattia Coccolo, Miguel A. F. Sanjuán (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.10105 (`arXiv:2411.10105v2`); arXiv nlin.CD (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Formalized analytical content**: All analytical equations, derivations, stability criteria, threshold formulas, and benchmark bounds from Section II (`Eq. (1)`–`Eq. (18)`, plus the analytical plot context of compiled `Fig. 1`) and the analytical threshold curve `Eq. (19)` (`Fig. 5` in Section III) are formalized in Lean 4 under standard Lean axioms. The numerical simulation figures in Section III (compiled `Fig. 2`, `Fig. 3`, `Fig. 4`, and `Fig. 6`, corresponding to LaTeX labels `fig:1`–`fig:4`) report numerical ODE/DDE integration experiments and exponential envelope fits rather than analytical theorems.
- **Discrepancies documented in `## Formalization Notes`**: Three algebraic sign/scaling discrepancies in the source preprint (`Eq. (16)` / Section II.B trace inequality for Routh–Hurwitz stability, the missing factor of $1/2$ in front of the square root in `Eq. (12)`–`Eq. (13)`, and the missing frequency factor $\omega$ on $2\mu t$ from $\tau_0 = \omega t$ in `Eq. (12)`–`Eq. (13)`) are formalized with exact amended statements and compiling non-degenerate counterexamples.

## Module Map

- [`Papers/arxiv_2411_10105.lean`](Papers/arxiv_2411_10105/): Root module importing all three formalization components.
- [`Papers/arxiv_2411_10105/Model.lean`](Papers/arxiv_2411_10105/Model.lean): Physical time-delayed chirped Duffing–Ueda equation (`Eq. (1)`), constant-delay phase-space formulation and well-posedness in the linear Mathieu-delay case ($\alpha = 0$), and exact dimensionless rescaling equivalence (`Eq. (2)`).
- [`Papers/arxiv_2411_10105/SlowFlow.lean`](Papers/arxiv_2411_10105/SlowFlow.lean): Two-scale differential chain rules (`Eq. (4)`), detuning relation and order-by-order perturbation hierarchy (`Eq. (3)`, `Eq. (5)`, `Eq. (6)`), zeroth-order ansatz (`Eq. (7)`), harmonic expansion (`Eq. (8)`, `Eq. (9)`), slow-flow equations (`Eq. (10)`, `Eq. (11)`), and quasi-steady detuning and squared-amplitude formulas in both $\tau_0$ and physical time $\tau_0 = \omega t$ (`Eq. (12)`, `Eq. (13)`).
- [`Papers/arxiv_2411_10105/Stability.lean`](Papers/arxiv_2411_10105/Stability.lean): Linearized slow-flow Jacobian (`Eq. (14)`, `Eq. (15)`), characteristic polynomial (`Eq. (16)`), trace and determinant identities (`Eq. (17)`), Routh–Hurwitz and local asymptotic stability criteria, critical delay strength $k_{\mathrm{th}}$ (`Eq. (18)`), critical delay time $\bar{\beta}_{\mathrm{th}}$ (`Eq. (19)`), strict anti-monotonicity in $k$, and benchmark enclosures for $\bar{\beta} = 0.1$ and $\bar{\beta} = 0.3$.
- `## Formalization Notes`: Formalized statement discrepancies and compiling counterexamples.
