# Representation of Linear Waves in Inhomogeneous Media (`arXiv:2410.13197v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer strictly to the compiled text of `main.tex` (`arXiv:2410.13197v2`, stopping at `\end{document}` on line 605). Each mathematical discrepancy has a compiling counterexample and a repaired formalization in the corresponding Lean module.

1. **Section 1, line 70 (sign of $X'_t(I_2)$ in first-rank representation)**:
   - *Source text*: Writes $p = A(x)(T(I_1) + X(I_2)) + A_1(x)(T'_t(I_1) + X'_t(I_2))$.
   - *Note*: In Section 3 (`\label{U=}` and line 221), the symmetric reduction uses $B = A$ and $B_1 = -A_1$, giving $A_1(x)(T'(I_1) - X'(I_2))$. Requiring both `\label{T T1}` and `\label{X X1}` with $B = A$ and $B_1 = +A_1$ forces $A_1'' = 0$ (`deriv2_eq_zero_of_rankOne_same_sign`), which fails on Euler's $u_{tt} = x^{4/3} u_{xx}$.
   - *Counterexample & repair*: `not_isRankOneBackwardSystemOn_same_sign_euler43` and `rankOneAnsatz_isOneDimWaveSolutionOn_iff` (`FirstRankSolutions.lean`).

2. **Section 2, lines 114, 123–126, and 132 (`\label{FirstIn}` vs `\label{Char}` variable swap)**:
   - *Source text*: `\label{FirstIn}` writes $\mathcal{D}_2 v + s_1 v = 0$ and $\mathcal{D}_1 w + s_2 w = 0$, whereas `\label{Char}` pairs $v$ with $\lambda_1, s_2$ and $w$ with $\lambda_2, s_1$, and line 132 writes $v = A T(I_1)$, $w = B X(I_2)$.
   - *Counterexample & repair*: For Euler's $u_{tt} = x^4 u_{xx}$ ($\lambda_1 = x^2$, $\lambda_2 = -x^2$, $s_1 = x$, $s_2 = -x$), $v(t, x) = x(t + 1/x)$ solves $\mathcal{D}_1 v + s_2 v = 0$ while $(\mathcal{D}_2 v + s_1 v)(0, 1) = 2 \neq 0$ (`euler_char_label_swap_counterexample`; repaired index assignment in `isHyperbolicSolutionOn_rankZeroAnsatz`, `LaplaceCascade.lean`).

3. **Section 3, line 232 (power of $A$ in $m = m_1 = 0$ wave speed $K^2$)**:
   - *Source text*: Prints $K^2 = \left(\frac{b c_1 A - 3 r}{c_1 A}\right)^{4/3} \frac{A^{8/3}}{r^2}$.
   - *Note*: From $a = ((b c_1 A - 3 r)/(c_1 A))^{1/3}$ and $a' = r / (-A a)^2$, one has $K^2 = 1 / (a')^2 = a^4 A^4 / r^2 = \left(\frac{b c_1 A - 3 r}{c_1 A}\right)^{4/3} \frac{A^4}{r^2}$ (equivalently $\left(\frac{b c_1 A - 3 r}{c_1}\right)^{4/3} \frac{A^{8/3}}{r^2}$).
   - *Counterexample & repair*: `line232PrintedSpeedSq_ne_inv_deriv_sq` and `not_isOneDimWaveSolutionOn_line232Printed`; repaired in `rankOneMZeroSpeedSq`, `inv_deriv_sq_rankOne_m_zero`, and `rankOneMZero_isOneDimWaveSolutionOn` (`FirstRankSolutions.lean`).

4. **Section 3, line 237 (`\label{B=A}` inverted ratio in cube root)**:
   - *Source text*: Prints $a = d \left(\frac{c_1 x + c_2}{s_1 x + s_2}\right)^{1/3}$ alongside $K^2 = [(s_1 x + s_2)(c_1 x + c_2)^2]^{4/3}$.
   - *Note*: Inverting the quotient inside the cube root produces $1 / (a')^2 = [(s_1 x + s_2)^2 (c_1 x + c_2)]^{4/3}$, swapping $(s_1, s_2)$ and $(c_1, c_2)$ relative to `\label{GenEuler}`.
   - *Counterexample & repair*: `line237PrintedCoord_inv_deriv_sq_ne` and `not_isOneDimWaveSolutionOn_line237Printed`; repaired via `genEulerCoord` ($a = d((s_1 x + s_2)/(c_1 x + c_2))^{1/3}$) in `inv_deriv_sq_genEulerCoord` and `genEuler_rankOne_solution` (`FirstRankSolutions.lean`).

5. **Section 3, lines 263 & 265 (`\label{x=y}` oblique asymptotes)**:
   - *Source text*: States that $x = y - \tanh y$ and its inverse $y = a(x)$ have asymptotes $x = y$ and $y = x$.
   - *Note*: Because $\tanh y \to \pm 1$ as $y \to \pm\infty$, $x(y) - y \to \mp 1$ and $a(x) - x \to \pm 1$, so the oblique asymptotes are $x = y \mp 1$ ($y = x \pm 1$).
   - *Counterexample & repair*: `not_tendsto_riccatiTanhCoord_sub_id_atTop_zero`, `not_tendsto_riccatiTanhCoord_sub_id_atBot_zero`, `not_tendsto_riccatiTanhInv_sub_id_atTop_zero`, `not_tendsto_riccatiTanhInv_sub_id_atBot_zero`; sharp limits in `tendsto_riccatiTanhCoord_oblique_atTop/atBot` and `tendsto_riccatiTanhInv_oblique_atTop/atBot` (`RiccatiExamples.lean`).

6. **Section 3, line 271 (smoothness of inverse of $x = y - \tan(y + b)$ at $x = -b$)**:
   - *Source text*: States that the inverse function $y = a(x)$ is smooth everywhere on $\mathbb{R}$.
   - *Note*: At $y = -b$ ($x = -b$), $\frac{dx}{dy}(-b) = -\tan^2(0) = 0$, so $a(x)$ has a vertical tangent at $x = -b$ and is not differentiable there, while being $C^\infty$ on $\mathbb{R} \setminus \{-b\}$.
   - *Counterexample & repair*: `not_differentiableAt_riccatiTanInv_neg` and `contDiffAt_riccatiTanInv` (`RiccatiExamples.lean`).

7. **Section 3, line 277 (overall sign in third Riccati example)**:
   - *Source text*: Prints $x = \frac{b + e^{2y}}{b y + (y - 2) e^{2y}}$ for `\label{Ric}` with $r = 1, c_1 = 1, c_2 = 0, m = 1, m_1 = -1$.
   - *Counterexample & repair*: At $b = 0$ on $(-\infty, 2)$, the printed formula violates `\label{Ric}` (`not_isRiccatiEx3Printed`); the negated formula `riccatiEx3` solves it for all $b \in \mathbb{R}$ (`isRiccatiCascadeSolutionOn_riccatiEx3`, `RiccatiExamples.lean`).

8. **Section 3, lines 280–284 (fourth Riccati example)**:
   - *Source text*: Prints $x = -\frac{(\sqrt{3} - 3y - 6)S_1 + b(\sqrt{3} + 3y + 6)S_2}{(\sqrt{3} - 3y + 3)S_1 + b(\sqrt{3} + 3y - 3)S_2}$ with exponential factors $S_1, S_2$ for $r = c_1 = m = 1$, $c_2 = m_1 = -1$.
   - *Note*: For these parameters, `\label{Ric}` reduces to $x'(y) = (x - 1)^2 (1 - y)^2$, whose general solution is $x(y) = 1 + 3 / ((1 - y)^3 + b)$ (plus the equilibrium $x(y) = 1$).
   - *Counterexample & repair*: `not_isRiccatiEx4Printed` (at $b = 0, y = 1$, derivative $9 \neq 0$); repaired in `isRiccatiCascadeSolutionOn_riccatiEx4` and `isRiccatiCascadeSolutionOn_riccatiEx4_const` (`RiccatiExamples.lean`).

9. **Section 3, lines 292–293 (second-rank ODE system `\label{2rang}`)**:
   - *Source text*: Announces four ODEs and prints five equations with dropped derivatives and a spurious equation ($A' = 0$, $A a' = 0$, $A a' + 2 A' a' + A_1' = 0$, $A_1 a' + 2 A_1' a' + A_2' = 0$, $A_2 a'' + 2 A_2' a' a' = 0$).
   - *Counterexample & repair*: Euler's $x^{8/5}$ rank-2 data satisfies the true four-equation system $A'' = 0$, $A a'' + 2 A' a' + A_1'' = 0$, $A_1 a'' + 2 A_1' a' + A_2'' = 0$, $A_2 a'' + 2 A_2' a' = 0$ (`IsRankTwoSystemOn`) and solves $u_{tt} = x^{8/5} u_{xx}$ (`eulerRankTwo_isOneDimWaveSolutionOn`), while giving a counterexample to `IsRankTwoPrintedSystemOn` (`eulerRankTwo_refutes_line292_printed`, `RankTwoSolutions.lean`).

10. **Section 4, line 307 (mixed dependent-variable labels in Legendre-dual equation)**:
    - *Source text*: Prints $a(\xi, \eta) v_{\eta\eta} - b(\xi, \eta) u_{\xi\eta} + c(\xi, \eta) u_{\xi\xi} = 0$ (using $u$ in the second and third terms instead of $v$).
    - *Counterexample & repair*: `not_legendre_printed_u_coords` (for $u(x, y) = x^2 + y^2 / 2$ with $u_{xx} - 2 u_{yy} = 0$, $v_{\eta\eta} - 2 u_{\xi\xi} = -3 \neq 0$); repaired in `IsLegendreDualLinearSolOn` and `legendreTransform_pde_iff` (`LegendreLagrange.lean`).

11. **Section 4, lines 342–346 (Euler–Poisson–Darboux coordinate exponent and $1/y$ factor)**:
    - *Source text*: Substitutes $y = x^{1-\alpha}/(1-\alpha)$ into $u_{tt} = x^\alpha u_{xx}$ and writes the reduced equation as $v_{tt} = v_{yy} + \frac{\alpha}{\alpha - 1} v_y$.
    - *Note*: The substitution $y = x^{1-\alpha}/(1-\alpha)$ yields $(y')^{-2} = x^{2\alpha}$ rather than $x^\alpha$, and even for $u_{tt} = x^{2\alpha} u_{xx}$ the drift term carries a $1/y$ factor ($\frac{\alpha}{\alpha - 1}\frac{1}{y} v_y$); for $u_{tt} = x^\alpha u_{xx}$ ($\alpha \neq 2$), the substitution $y = \frac{2}{2 - \alpha} x^{1 - \alpha/2}$ reduces to $v_{tt} = v_{yy} + \frac{\alpha}{\alpha - 2}\frac{1}{y} v_y$.
    - *Counterexamples & repair*: `not_epdPrintedCoord_reduces_powerWave` ($\alpha = 4, x = 2$), `not_epdPrinted_const_drift` ($v(t, y) = -(1/y)\sin(t - y)$ for $\alpha = 2$), and `epd_reduction_iff` (`OneDimEquivalence.lean`).

12. **Section 4, lines 352–354 (generalized Euler damped reduction coordinate)**:
    - *Source text*: Substitutes $y = q ((c_1 x + c_2)/(s_1 x + s_2))^{1/3}$ from `\label{B=A}` into `\label{GenEuler}`, obtaining $v_{tt} = v_{yy} - 2 \frac{c_1 q^3 + 2 s_1 y^3}{y(c_1 q^3 - s_1 y^3)} v_y$.
    - *Note*: As in item 4, the inverted ratio reduces the dual equation $u_{tt} = [(s_1 x + s_2)^2(c_1 x + c_2)]^{4/3} u_{xx}$ to line 354 (`line352Printed_dual_damped_reduction_iff`), whereas `\label{GenEuler}` reduces via `genEulerCoord` to `genEulerDampedDrift` (with $s_1$ and $c_1$ swapped).
    - *Counterexample & repair*: `not_line352PrintedCoord_reduces_genEuler` and `genEuler_damped_reduction_iff` (`OneDimEquivalence.lean`).

13. **Section 4, lines 374, 384, and 397 (2D conformal Cauchy–Riemann equation `\label{CR}` and notation typos)**:
    - *Source text*: Line 397 prints $f_x^2 = \pm g_y$, $f_y = \mp g_x$ instead of $f_x = \pm g_y$, $f_y = \mp g_x$. (In addition, line 374 prints $c_1^2(x, y)$ and $u_{y_1 y_1}$ for $c_1^2(x_1, y_1)$ and $v_{y_1 y_1}$, and line 384 prints $g_{yyy}$ for $g_{yy}$.)
    - *Counterexample & repair*: For $\Phi(z) = 2 z$ ($f(x, y) = 2x$, $g(x, y) = 2y$), `ConformalAt Φ 0` and `\label{Eqfg}` hold, while $f_x(0)^2 = 4 \neq \pm 2 = \pm g_y(0)$ (`not_line397_printed_CR`; repaired in `SatisfiesCRAt` and `eqfg_nondeg_iff_CR_and_iff_conformalAt`, `ConformalEquivalence.lean`).

14. **Section 4, line 454 (exponent of $r$ in 3D Kelvin transformation)**:
    - *Source text*: Writes $x_1 = x/r^2, y_1 = y/r^2, z_1 = z/r^2$ with $v = u / r$ (where $r^2 = x^2 + y^2 + z^2$), asserting that solutions of $u_{tt} = \Delta u$ map to solutions of $v_{tt} = (x_1^2 + y_1^2 + z_1^2)^2 \Delta v$.
    - *Note*: With $r = \|\mathbf{x}\| = \|\mathbf{x}_1\|^{-1}$, $v = u / r$ means $v(t, \mathbf{x}_1) = \|\mathbf{x}_1\|\,u(t, \mathbf{x}_1/\|\mathbf{x}_1\|^2)$, whereas the Kelvin transform requires $v(t, \mathbf{x}_1) = \|\mathbf{x}_1\|^{-1} u(t, \mathbf{x}_1/\|\mathbf{x}_1\|^2) = r u$ (equivalently $u = v / r$).
    - *Counterexample & repair*: For the constant solution $u \equiv 1$ of $u_{tt} = \Delta u$, $v_{\mathrm{print}}(t, \mathbf{x}_1) = \|\mathbf{x}_1\|$ has $\partial_{tt} v_{\mathrm{print}} = 0$ while $\|\mathbf{x}_1\|^4 \Delta(\|\mathbf{x}_1\|) = 2 \|\mathbf{x}_1\|^3 \neq 0$ (`not_wave3D_printed_div_norm`; repaired via `InnerProductSpace.kelvinTransform` in `wave3D_kelvinTransform_iff`, `ConformalEquivalence.lean`).

## Source & Attribution

- **Title**: *Representation of Linear Waves in Inhomogeneous Media* (compiled TeX title: *Integration of acoustic wave equations for inhomogeneous media.*)
- **Author(s)**: O. V. Kaptsov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2410.13197 (`arXiv:2410.13197v2`); arXiv math-ph (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes Sections 1–5 of `main.tex` (`arXiv:2410.13197v2`) inside `namespace Papers.arxiv_2410_13197` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`InnerProductSpace.laplacian`, `InnerProductSpace.HarmonicAt`, `ConformalAt`, `InnerProductSpace.kelvinTransform`, `ContDiffAt.laplacian_comp_norm`, `EuclideanSpace ℝ (Fin 2)`, `EuclideanSpace ℝ (Fin 3)`, `ℂ`, and `ℝ`). Background historical/motivational literature citations (such as Smirnov–Sobolev functionally invariant solutions, Olver's equivalence theory, and integer-indexed $\sinh(y)$ equations) are cited by the source only as context and are not needed as assumptions for the paper's derivations.
- **Discrepancies & repairs**: Mathematical discrepancies between the compiled preprint statements and valid PDE/ODE derivations (signs, exponents, asymptotes, smoothness loci, inverted ratios, and scaling powers) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Source Scope | Highlights |
|:--- |:--- |:--- |
| [Papers/arxiv_2410_13197.lean](Papers/arxiv_2410_13197/) | Root export | Public umbrella importing all eight modules below |
| [Defs.lean](Papers/arxiv_2410_13197/Defs.lean) | Sections 1–5 | Differential operators, Clairaut symmetry, PDE predicates, cascade operators, ansätze |
| [LaplaceCascade.lean](Papers/arxiv_2410_13197/LaplaceCascade.lean) | Sections 1–2 (`53–59`, `84–177`) | Principal symbol, Darboux–Laplace factorizations, rank-$n$ cascade, $h = 0 \iff K = \pm(m_1 x + m_2)^2$, $u_{tt} = x^4 u_{xx}$ |
| [FirstRankSolutions.lean](Papers/arxiv_2410_13197/FirstRankSolutions.lean) | Sections 1, 3 (`69–77`, `179–247`) | Rank-1 ODE systems, integration, $m = m_1 = 0$, generalized Euler, $x^{8/3}$ and $x^{4/3}$ |
| [RiccatiExamples.lean](Papers/arxiv_2410_13197/RiccatiExamples.lean) | Section 3 (`248–284`) | Riccati equivalence, Examples 1–4 (`y - \tanh y`, `y - \tan(y + b)`, repaired rational/exponential families) |
| [RankTwoSolutions.lean](Papers/arxiv_2410_13197/RankTwoSolutions.lean) | Section 3 (`285–297`) | Repaired 4-ODE rank-2 system, integration (`a' = r / A_2^2`), Euler's $x^{8/5}$ rank-2 wave solution |
| [LegendreLagrange.lean](Papers/arxiv_2410_13197/LegendreLagrange.lean) | Section 4 (`298–328`) | 2D Legendre transformation via inverse function theorem, Lagrange gas equation (`\label{Lag}` ↔ `\label{LinLag}`), non-vacuous Euler gas wave |
| [OneDimEquivalence.lean](Papers/arxiv_2410_13197/OneDimEquivalence.lean) | Sections 4–5 (`330–367`, `471–486`) | Damped reductions (`\label{vtt=}`, EPD, generalized Euler), spherical/cylindrical reductions + 3D/2D radial bridges |
| [ConformalEquivalence.lean](Papers/arxiv_2410_13197/ConformalEquivalence.lean) | Section 4 (`368–464`) | 2D conformal pullback, Cauchy–Riemann, circle inversion, complex $\exp$, 3D Kelvin equivalence |
