# Boundary Behavior of $\alpha$-Harmonic Functions and Their Riesz–Fejér Inequalities (`arXiv:2410.12137`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bo-Yong Long, *"Boundary behavior of $\alpha$-harmonic functions and their Riesz-Fejér inequalities"*, `arXiv:2410.12137v1` (`main.tex`). All declarations live inside `namespace Papers.arxiv_2410_12137` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Angular Jump Limit Weights in Theorem 1.3 for $\alpha \ne 0$

- **Source location**: `arXiv:2410.12137` (`main.tex`), Section 1.2, `Theorem 1.3` (`\label{Th1.3}`, lines 169–180), and Section 3, proof of Theorem 1.3 (lines 465–492).
- **Note**: Theorem 1.3 states that if $f$ is piecewise continuous on the unit circle $\mathbb{T}$ with one-sided limits $L_- = \lim_{\theta \to \theta_0^-} f(e^{i\theta})$ and $L_+ = \lim_{\theta \to \theta_0^+} f(e^{i\theta})$ at $e^{i\theta_0}$, and $z \in \mathbb{D}$ approaches $e^{i\theta_0}$ along an interior chord making an angle $\gamma \in (0, \pi)$ with the tangent line, then
  $$\lim_{z \to e^{i\theta_0}} P_\alpha[f](z) = \frac{\gamma}{\pi} L_- + \left(1 - \frac{\gamma}{\pi}\right) L_+.$$
  In Section 3 (lines 479–489), the asymptotic kernel integral after rescaling $t - \theta_0 = s (\sin\gamma \cdot \tau + \cos\gamma)$ is evaluated using the harmonic ($\alpha = 0$) arctangent primitive, omitting the exponent $(\alpha + 2)/2$ in the denominator $(1 + \tau^2)^{(\alpha+2)/2}$. For general $\alpha > -1$, the true asymptotic limit depends on $\alpha$ and is given by
  $$\lim_{s \to 0^+} P_\alpha[f]\!\left(e^{i\theta_0} + s i e^{i(\theta_0 + \gamma)}\right)
    = \left(\frac{1}{2} + W_\alpha(\gamma)\right) L_- + \left(\frac{1}{2} - W_\alpha(\gamma)\right) L_+,$$
  where
  $$W_\alpha(\gamma) = \frac{\int_0^{\gamma - \pi/2} (\cos\psi)^\alpha \, d\psi}{\int_{-\pi/2}^{\pi/2} (\cos\psi)^\alpha \, d\psi}.$$
  The weights reduce to $\frac{\gamma}{\pi}$ and $1 - \frac{\gamma}{\pi}$ if and only if $\alpha = 0$ (classical harmonic Poisson integral) or $\gamma = \pi/2$ (radial/normal approach, where $W_\alpha(\pi/2) = 0$).
- **Counterexample (`JumpBehavior.lean`)**: `Papers.arxiv_2410_12137.theorem_1_3_counterexample` (`Papers/arxiv_2410_12137/JumpBehavior.lean`) constructs the bounded piecewise continuous indicator function $f(e^{it}) = \mathbf{1}_{(0, \pi)}(t)$ on $[0, 2\pi)$ with $\alpha = 2$, $\theta_0 = 0$, and $\gamma = \pi/4$. Here $L_+ = 1 \ne 0 = L_-$, $W_2(\pi/4) = -\left(\frac{1}{4} + \frac{1}{2\pi}\right)$, and
  $$\lim_{s \to 0^+} P_2[f]\!\left(1 + s i e^{i\pi/4}\right) = \frac{3}{4} + \frac{1}{2\pi} \ne \frac{3}{4} = \frac{\pi/4}{\pi} L_- + \left(1 - \frac{\pi/4}{\pi}\right) L_+.$$
- **Amended Statement (`JumpBehavior.lean`)**:
  - `Papers.arxiv_2410_12137.theorem_1_3_repaired` proves the exact general formula with weights $\frac{1}{2} \pm W_\alpha(\gamma)$ for all $\alpha > -1$ and $\gamma \in (0, \pi)$.
  - `Papers.arxiv_2410_12137.theorem_1_3_harmonic_or_normal` recovers the paper's stated formula $\frac{\gamma}{\pi} L_- + \left(1 - \frac{\gamma}{\pi}\right) L_+$ whenever $\alpha = 0$ or $\gamma = \pi/2$.

## Source & Attribution

- **Title**: Boundary behavior of $\alpha$-harmonic functions and their Riesz-Fejér inequalities (arXiv metadata title: *Boundary behavior of alppha-harmonic functions and their Riesz-Fejer inequalities*)
- **Author**: Bo-Yong Long (School of Mathematical Sciences, Anhui University, Hefei 230601, China)
- **e-Print**: `arXiv:2410.12137` (`math.CV`, submitted 2024-10-15), <https://arxiv.org/abs/2410.12137>
- **Copyright & License**: Original paper copyright (c) 2024 Bo-Yong Long, licensed under Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Adaptation Notice**: This Lean 4 formalization translates and proves the paper's mathematical definitions, lemmas, propositions, and theorems in Lean 4 on canonical `Mathlib` and `TauCeti` carriers (with an explicit counterexample and repaired angular jump weight for Theorem 1.3 documented in `## Formalization Notes`). No endorsement by the original author is implied.

## Scope & Overview

This formalization covers all main definitions, propositions, and theorems of `arXiv:2410.12137` (`main.tex`) under standard Lean axioms:

1. **$\alpha$-Harmonic PDE, $\alpha$-Poisson Kernel & Series Expansion (`Theorem A`)**:
   - The second-order elliptic operator $T_\alpha$ (`alphaOperator`, `alphaOperatorReal`) and $\alpha$-harmonicity (`IsAlphaHarmonic`, `IsAlphaHarmonicReal`) on $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$.
   - The $\alpha$-Poisson kernel $K_\alpha(z) = c_\alpha (1 - |z|^2)^{\alpha+1} |1 - z|^{-\alpha-2}$ (`alphaPoissonKernel`) and $\alpha$-Poisson integral $P_\alpha[f]$ (`alphaPoissonIntegral`, `alphaPoissonIntegralReal`), including smooth $\alpha$-harmonicity of $P_\alpha[f]$ for $\alpha > -1$ (`isAlphaHarmonic_alphaPoissonIntegral`).
   - Homogeneous hypergeometric series modes $F(-\alpha/2, n - \alpha/2; n + 1; |z|^2) z^n$ and $\bar{z}^n$ (`alphaModePos`, `alphaModeNeg`, `alphaSeries`), smooth $\alpha$-harmonicity of convergent series (`isAlphaHarmonic_alphaSeries_of_growthCond`), and the radial Fourier coefficient formula (`radialFourierCoeff_eq_mul_alphaRadialBasis`).
2. **Boundary Correspondence & Continuous Dirichlet Problem (`Theorem 1.1`, `Theorem 1.2`)**:
   - Continuity of $P_\alpha[f]$ at every point of continuity of bounded circle-integrable boundary data $f$ (`theorem_1_1`) and its continuous extension `alphaDirichletExtension` to $\overline{\mathbb{D}}$ (`continuousOn_alphaDirichletExtension`).
   - Uniqueness of solutions to the Dirichlet problem $T_\alpha(u) = 0$ on $\mathbb{D}$, $u|_{\mathbb{T}} = f$ continuous on $\overline{\mathbb{D}}$ (`eq_zero_on_unitDisk_of_isAlphaHarmonic_of_eq_zero_on_unitCircle`, `theorem_1_2`).
3. **Angular Jump Behavior (`Theorem 1.3`)**:
   - Sharp limit of $P_\alpha[f](z)$ as $z \in \mathbb{D}$ approaches a jump discontinuity $e^{i\theta_0}$ along an interior chord at angle $\gamma \in (0, \pi)$ with the tangent (`theorem_1_3_repaired`), with weights $\frac{1}{2} \pm W_\alpha(\gamma)$ where $W_\alpha(\gamma) = \frac{\int_0^{\gamma - \pi/2} \cos^\alpha \psi \, d\psi}{\int_{-\pi/2}^{\pi/2} \cos^\alpha \psi \, d\psi}$.
   - Specialization to $\alpha = 0$ or $\gamma = \pi/2$ (`theorem_1_3_harmonic_or_normal`), recovering $\frac{\gamma}{\pi} L_- + (1 - \frac{\gamma}{\pi}) L_+$, and an explicit counterexample (`theorem_1_3_counterexample`) showing that the harmonic weight $\gamma/\pi$ fails for $\alpha = 2$, $\gamma = \pi/4$ (see `## Formalization Notes`).
4. **Subharmonicity & Optimal Subharmonic Radius (`Theorem 1.4`, `Proposition 1.5`)**:
   - Nonnegativity and subharmonicity (`TauCeti.SubharmonicOn`) of $P_\alpha[f]$ for nonnegative $f$ on $\mathbb{D}_{r_0}$ (`subharmonicOn_alphaPoissonIntegralReal`, `theorem_1_4`) with sharp radius $r_0 = \frac{|\sqrt{1+\alpha} - 1|}{\sqrt{1+\alpha} + 1}$ (`subharmonicRadius_optimal`).
   - Existence of globally subharmonic $\alpha$-harmonic functions on $\mathbb{D}$ (`proposition_1_5` via `alphaRadialZeroMode`).
5. **$\alpha$-Harmonic Hardy Spaces & Riesz–Fejér Inequalities (`Theorem 1.5`, `Theorem B`)**:
   - Boundary $L^p(\mathbb{T})$ Poisson representation for $u \in h_\alpha^p(\mathbb{D})$ when $\alpha > -1$ and $p > 1$ (`exists_boundary_function_of_inAlphaHardySpace`).
   - The Riesz–Fejér $L^p$ inequality $\int_{-1}^1 \|u(r e^{is})\|^p \, dr \le C(\alpha, p) \int_0^{2\pi} \|f(e^{i\theta})\|^p \, d\theta$ for $-1 < \alpha \le 0$, $p > 1$, $\alpha + 2/p > 0$ (`riesz_fejer_alphaPoissonIntegral`, `theorem_1_5`, `theorem_1_5_continuous`), continuity and $\alpha \to 0^-$ asymptotic sharpness of $C(\alpha, p)$ (`continuousAt_rieszFejerAlphaConst`, `tendsto_rieszFejerAlphaConst_zero`), and specialization to classical harmonic functions (`theorem_b_harmonic_riesz_fejer`).

## Module Map

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1.0–§1.4 Definitions (`\label{1.1}`–`\label{1.8}`, $C(\alpha, p)$) | `Papers/arxiv_2410_12137/Defs.lean` | `alphaOperator`, `IsAlphaHarmonic`, `alphaPoissonKernel`, `alphaPoissonIntegral`, `InAlphaHardySpace`, `subharmonicRadius`, `rieszFejerAlphaConst` |
| §2 Preliminaries (Schur test, ${}_2F_1$, subharmonicity) | `Papers/arxiv_2410_12137/Preliminaries.lean` | `schur_test_lintegral`, `schur_test_lp`, `ordinaryHypergeometric_monotoneOn_of_mul_nonneg`, `subharmonicOn_of_contDiffOn_laplacian_nonneg` |
| §1.0 & §3 Kernel regularity & $T_\alpha(P_\alpha[f]) = 0$ | `Papers/arxiv_2410_12137/KernelProperties.lean` | `alphaKernelMean_eq_ordinaryHypergeometric`, `tendsto_alphaKernelMean_one`, `laplacian_alphaPoissonKernel_eq`, `isAlphaHarmonic_alphaPoissonIntegral` |
| §1.0 `Theorem A` (homogeneous series modes) | `Papers/arxiv_2410_12137/SeriesModes.lean` | `alphaRadialBasis`, `alphaModePos`, `alphaModeNeg`, `alphaSeries`, `isAlphaHarmonic_alphaModePos`, `isAlphaHarmonic_alphaModeNeg` |
| §1.0 `Theorem A` (convergence & smoothness of series) | `Papers/arxiv_2410_12137/SeriesExpansion.lean` | `contDiffOn_top_alphaSeries_of_growthCond`, `isAlphaHarmonic_alphaSeries_of_growthCond` |
| §1.1 & §3 `Theorem 1.1` | `Papers/arxiv_2410_12137/BoundaryBehavior.lean` | `tendsto_alphaPoissonIntegral_of_continuousWithinAt`, `theorem_1_1`, `alphaDirichletExtension`, `continuousOn_alphaDirichletExtension` |
| §1.1 & §3 `Theorem 1.2` | `Papers/arxiv_2410_12137/DirichletUniqueness.lean` | `radialFourierCoeff_eq_mul_alphaRadialBasis`, `eq_alphaPoissonIntegral_of_isAlphaHarmonic_of_continuousOn`, `theorem_1_2` |
| §1.2 & §3 `Theorem 1.3` | `Papers/arxiv_2410_12137/JumpBehavior.lean` | `angularChordPoint`, `alphaJumpWeight`, `theorem_1_3_repaired`, `theorem_1_3_harmonic_or_normal`, `theorem_1_3_counterexample` |
| §1.3 & §3 `Theorem 1.4` & `Proposition 1.5` | `Papers/arxiv_2410_12137/Subharmonicity.lean` | `subharmonicOn_alphaPoissonIntegralReal`, `subharmonicRadius_optimal`, `theorem_1_4`, `proposition_1_5` |
| §3 Hardy space $h_\alpha^p(\mathbb{D})$ boundary representation | `Papers/arxiv_2410_12137/HardyBoundary.lean` | `tendsto_radialFourierCoeff_alphaPoissonIntegral`, `exists_boundary_function_of_inAlphaHardySpace` |
| §1.4 & §3 $C(\alpha, p)$ & radial Schur bound | `Papers/arxiv_2410_12137/RieszFejer.lean` | `continuousAt_rieszFejerAlphaConst`, `tendsto_rieszFejerAlphaConst_zero`, `rieszFejerTestFn`, `alphaPoissonIntegralReal_rieszFejerTestFn_le` |
| §3 Adjoint Beta-integral bound | `Papers/arxiv_2410_12137/RieszFejerAdjoint.lean` | `sin_cos_rpow_integral_eq_beta`, `rieszFejerAdjointIntegral_le` |
| §1.4 & §3 `Theorem 1.5` & `Theorem B` | `Papers/arxiv_2410_12137/RieszFejerBoundary.lean` | `riesz_fejer_alphaPoissonIntegral`, `theorem_1_5`, `theorem_1_5_continuous`, `theorem_b_harmonic_riesz_fejer` |
