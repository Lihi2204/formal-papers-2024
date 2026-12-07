# Exact Solutions and Reductions of Nonlinear Schrödinger Equations with Delay

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrei D. Polyanin and Nikolay A. Kudryashov, *"Exact solutions and reductions of nonlinear Schrödinger equations with delay"* (`arXiv:2411.19349v2`, *Journal of Computational and Applied Mathematics*, Vol. 462, 2025, 116477; DOI: `10.1016/j.cam.2024.116477`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` of Andrei D. Polyanin and Nikolay A. Kudryashov, *"Exact solutions and reductions of nonlinear Schrödinger equations with delay"* (`arXiv:2411.19349v2`). Compiling Lean counterexamples and repairs are formalized in [`Papers/arxiv_2411_19349/ErrataCounterexamples.lean`](Papers/arxiv_2411_19349/ErrataCounterexamples.lean).

### 1. Nodal Non-Differentiability of `|sin|` Amplitude Profiles (`Section 3.4, 2°`, line 546)

- **Compiled statement**: For $F(|u|, |\bar u|) = f(|u|^2 + |\bar u|^2)$, Eq. `\label{eq09a**}` writes the periodic amplitude profile as $r(z) = \beta_n |\sin(\sigma_n z + C_4)|$.
- **Note**: At nodal points where $\sigma_n z + C_4 \in \pi \mathbb{Z}$ (with $\beta_n \neq 0$, $\sigma_n \neq 0$), $|\sin(\sigma_n z + C_4)|$ has left derivative $-|\beta_n \sigma_n|$ and right derivative $+|\beta_n \sigma_n|$, so $r(z)$ is not classically differentiable at nodes and therefore does not satisfy the second-order delay ODE `\label{eq09**}` on all of $\mathbb{R}$.
- **Counterexample and formalization**: `erratum1_abs_sin_not_differentiableAt_zero` proves `¬ DifferentiableAt ℝ (fun z : ℝ ↦ |Real.sin z|) 0`. Either (a) `\label{eq09a**}` holds classically on every non-nodal open region where $\sin(\sigma_n z + C_4) > 0$ (`isDelayNlsSolOn_waveSuperpos_abs_sin` in `WaveSuperpositions.lean`), or (b) removing the absolute-value bars gives the smooth signed amplitude $r(z) = \beta_n \sin(\sigma_n z + C_4)$ (`erratum1_signed_sin_differentiable`), which satisfies `r(z)^2 + r(z - \tau_1)^2 = \beta_n^2` everywhere and yields a global classical solution on all of $\mathbb{R}^2$ (`isDelayNlsSol_waveSuperpos_sin` in `WaveSuperpositions.lean`).

### 2. Linear-Amplitude Formula for Generalized Difference Potentials (`Section 5.1, 3°`, lines 698–700)

- **Compiled statement**: Section 5.1 (`3°`) states that for $F(|u|, |\bar u|) = f(g(|u|) - g(|\bar u|))$ with arbitrary functions $f$ and $g$, the equation admits both the linear-amplitude formula `\label{equ07}` ($r = C_1 x + 2 k C_1 C_2 t + C_3$, $\varphi = -C_2 x + [f(2 k C_1 C_2 \tau) - k C_2^2] t + C_4$) and the periodic-wave formula `\label{equ07x}`–`\label{equ07y}`.
- **Note**: For `\label{equ07}`, $r - \bar r = 2 k C_1 C_2 \tau$ is constant, whereas $g(r) - g(\bar r)$ generally depends on $(x, t)$ when $g$ is nonlinear (including the explicit example $g(w) = w^2$, $f(z) = z$, $F(|u|, |\bar u|) = b(|u|^2 - |\bar u|^2)$ on line 702).
- **Counterexample and formalization**: `erratum2_linear_ansatz_residual_ne_zero` and `erratum2_not_isDelayNlsSolOn` show that for $F(z_1, z_2) = z_1^2 - z_2^2$ and $k = \tau = C_1 = C_2 = 1$, $C_3 = C_4 = 0$, the ansatz `\label{equ07}` leaves residual $18 e^{-3 i} \neq 0$ at $(x, t) = (3, 0)$, even on the positive-amplitude open set $\{ (x, t) \mid r(x, t) > 0 \wedge r(x, t - \tau) > 0 \}$. The periodic-wave solution `\label{equ07x}`–`\label{equ07y}` holds unconditionally for all $f$ and $g$ (`genDiffPot_periodicWave_isDelayNlsSol` in `OtherNonlinearities.lean`), while `\label{equ07}` holds whenever $g(r(x, t)) - g(r(x, t - \tau)) = 2 k C_1 C_2 \tau$ on the domain (`genDiffPot_linear_isDelayNlsSolOn_of_eq`, e.g., when $C_1 C_2 \tau = 0$ or $g(w) = w + c_0$).

### 3. Generalized Ratio Potentials `f(g(|ū|) / g(|u|))` (`Section 5.1, 6°`, lines 800–805)

- **Compiled statement**: Section 5.1 (`6°`) considers $F(|u|, |\bar u|) = f(g(|\bar u|) / g(|u|))$, states "where $f(z)$ and $g(w)$ are arbitrary constants" (typo for "arbitrary functions"), and states that exact solutions are determined by the formulas in `$3^\circ$` and `$4^\circ$`.
- **Note**:
  1. For separated solutions $r = a(x) b(t)$ (`4°`, `\label{equ11}`–`\label{equ13}`), the ratio $g(a(x) b(t - \tau)) / g(a(x) b(t))$ depends on $x$ unless $g$ is homogeneous ($g(w) = C w^\gamma$, which reduces to `4°` by replacing $f(z)$ with $f(z^\gamma)$) or $b(t - \tau) = b(t)$ ($C_2 = 0$).
  2. The periodic wave solution is item `5°` (`\label{equ07xx}`–`\label{equ07yy}`), not item `3°` (`\label{equ07x}`–`\label{equ07y}`): at $r = \bar r \neq 0$, $g(\bar r) / g(r) = 1$, so the phase frequency shift is $f(1)$ rather than $f(0)$.
- **Counterexample and formalization**: `erratum3a_separated_ansatz_not_zero_at_both` and `erratum3a_no_separated_delayNlsSol` prove that for $F(z_1, z_2) = (z_2 + 1) / (z_1 + 1)$ ($f(z) = z$, $g(w) = w + 1$) and $r(x, t) = e^{x - t}$, no $x$-independent phase $\varphi = d(t)$ satisfies the equation; `erratum3b_f0_shift_residual_ne_zero` shows that using $f(0)$ from `\label{equ07y}` produces a nonzero residual for $F(z_1, z_2) = z_2 / z_1$, whereas using $f(1)$ from `\label{equ07yy}` yields an exact classical solution (`erratum3b_f1_shift_isDelayNlsSolOn`, `genRatioPot_periodicWave_isDelayNlsSolOn` in `OtherNonlinearities.lean`), and `\label{equ13}` holds whenever $g(r(x, t - \tau)) / g(r(x, t)) = e^{C_2 \tau}$ (`genRatioPot_expSep_isDelayNlsSol_of_const_time`).

### 4. Quadratic Potential Factorization Discriminant (`Section 5.2, 2°`, lines 853–854)

- **Compiled statement**: Section 5.2 (`2°`) states that any quadratic potential $F(|u|, |\bar u|) = b_1 |u|^2 + b_2 |u| |\bar u| + b_3 |\bar u|^2$, subject to $b_1^2 - 4 b_1 b_2 \ge 0$, reduces to the factored form $b(|u| - c_1 |\bar u|)(|u| - c_2 |\bar u|)$.
- **Note**: The quadratic polynomial $b_1 z_1^2 + b_2 z_1 z_2 + b_3 z_2^2$ has discriminant $\Delta = b_2^2 - 4 b_1 b_3$ (with $b_1 \neq 0$), rather than $b_1^2 - 4 b_1 b_2$; moreover, positive roots $c_1, c_2 > 0$ require $b_2 / b_1 < 0$ and $b_3 / b_1 > 0$.
- **Counterexample and formalization**: `erratum4_discriminant_nonneg` and `erratum4_sum_of_squares_not_factored` prove that $(b_1, b_2, b_3) = (1, 0, 1)$ satisfies $b_1^2 - 4 b_1 b_2 = 1 \ge 0$, yet $z_1^2 + z_2^2$ admits no real factorization $b(z_1 - c_1 z_2)(z_1 - c_2 z_2)$. Under the corrected discriminant hypothesis $b_1 \neq 0$ and $b_2^2 - 4 b_1 b_3 \ge 0$, `quadDelayPot_eq_factorCubicPot_of_disc_nonneg` and `quadDelayPot_expTravel_solutions_of_pos_roots` (`PowerDifferenceNonlinearities.lean`) establish the exact factorization and both exponential traveling-wave solution branches.

### Minor Typographical Note

- In Section 4.2, item `2°` (`main.tex`, line 608), the inline potential is typeset as $F(|u|, |\bar u|) = b u |\bar u|$ (missing absolute-value bars around $u$, whereas `\label{eq01aa}` on line 318 prints $F(|u|, |\bar u|) = b |u| |\bar u|$). System `\label{equ04}` uses the real potential $F(r, \bar r) = b r \bar r$ (`cubicDelayPot2` in `Defs.lean` and `IsCubicSepVarSys2` in `CubicSeparable.lean`).

## Source & Attribution

- **Title**: *Exact solutions and reductions of nonlinear Schrödinger equations with delay*
- **Author(s)**: Andrei D. Polyanin, Nikolay A. Kudryashov
- **Copyright**: Copyright © 2024 Andrei D. Polyanin, Nikolay A. Kudryashov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19349 (`arXiv:2411.19349v2`); *Journal of Computational and Applied Mathematics*, Vol. 462 (2025), 116477 (`doi:10.1016/j.cam.2024.116477`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical reductions, exact solution families, quadrature representations, and cubic/non-Kerr specializations presented in Sections 2–5 of `main.tex` (`arXiv:2411.19349v2`), together with explicit domain conditions where needed (e.g., positive-amplitude domains for polar equivalence, non-nodal intervals for `|sin|` profiles, and compatibility conditions for generalized difference and ratio potentials; see `## Formalization Notes`). All results are proved unconditionally under standard Lean axioms.

## Module Map

- [`Papers/arxiv_2411_19349.lean`](Papers/arxiv_2411_19349/): Top-level module re-exporting all submodules.
- [`Papers/arxiv_2411_19349/Defs.lean`](Papers/arxiv_2411_19349/Defs.lean): Partial derivative operators (`dt`, `dx`, `dxx`, `rdt`, `rdx`, `rdxx`), constant- and variable-delay nonlinear Schrödinger equations, the three highlighted cubic potentials, and the polar amplitude-phase representation and coupled real PDE system.
- [`Papers/arxiv_2411_19349/Transformations.lean`](Papers/arxiv_2411_19349/Transformations.lean): Section 2.2 six-parameter scaling, shift, and phase-rotation invariance (`\label{eq01*}`–`\label{eq01**}`) and polar derivative identities and equivalence (`\label{eq03}`–`\label{eq04}`).
- [`Papers/arxiv_2411_19349/GeneralSolutions.lean`](Papers/arxiv_2411_19349/GeneralSolutions.lean): Sections 3.1–3.3 and Remarks 3–4 — constant-amplitude traveling waves, time-periodic spatial-amplitude reductions and quadratures (`\label{eq05}`–`\label{eq08**}`), and time-dependent amplitude generalized separable solutions (`\label{eq09}`–`\label{eq12}`).
- [`Papers/arxiv_2411_19349/WaveSuperpositions.lean`](Papers/arxiv_2411_19349/WaveSuperpositions.lean): Section 3.4 — nonlinear superpositions of traveling waves, constant-phase delay ODE reduction (`\label{eq05*}`–`\label{eq09**}`), and periodic wave solutions (`\label{eq09a**}`–`\label{eq09b**}`) for `F(|u|, |ū|) = f(|u|² + |ū|²)` and cubic `b(|u|² + |ū|²)`.
- [`Papers/arxiv_2411_19349/CubicSeparable.lean`](Papers/arxiv_2411_19349/CubicSeparable.lean): Section 4 — generalized separable solutions (`\label{equ01}`–`\label{equ02}`) and mixed ODE/DDE systems (`\label{equ03}`–`\label{equ05}`) for all three cubic potentials, `a = 0` quadrature integration, and variable delay `τ(t)`.
- [`Papers/arxiv_2411_19349/OtherNonlinearities.lean`](Papers/arxiv_2411_19349/OtherNonlinearities.lean): Section 5.1 — weakly nonlinear and ratio-dependent delay potentials `f(|u| - |ū|)`, `f(g(|u|) - g(|ū|))`, `f(|ū| / |u|)`, and `f(g(|ū|) / g(|u|))` (`\label{equ06xyz}`–`\label{equ07yy}`, `\label{equ08}`–`\label{equ14}`, biquadratic dispersion, and Riccati/Abel reduction).
- [`Papers/arxiv_2411_19349/PowerDifferenceNonlinearities.lean`](Papers/arxiv_2411_19349/PowerDifferenceNonlinearities.lean): Section 5.2 — power-difference potentials `f(|u|^p - c |ū|^p)`, factorized potentials `f((|u|^p - c₁ |ū|^p) g(|u|, |ū|))`, cubic factorizations `b(|u| - c₁ |ū|)(|u| - c₂ |ū|)`, and quadratic discriminant reduction (`\label{equ06aa}`–`\label{equ06xy}`).
- [`Papers/arxiv_2411_19349/ErrataCounterexamples.lean`](Papers/arxiv_2411_19349/ErrataCounterexamples.lean): Formal counterexamples and verified repairs for the four statement discrepancies in `## Formalization Notes`.
