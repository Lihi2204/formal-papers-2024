# A quantitative second order Sobolev regularity for (inhmogeneous) normalized $p(\cdot)$-Laplace equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Yuqing Wang, Yuan Zhou
- **Title**: *A quantitative second order Sobolev regularity for (inhmogeneous) normalized $p(\cdot)$-Laplace equations*
- **Source**: `arXiv:2403.03784v1` (2024-03-06), <https://arxiv.org/abs/2403.03784>

## Mathematical Overview

Let $\Omega \subset \mathbb{R}^n$ ($n \ge 2$) be a domain, $p \in C^{0,1}_{\mathrm{loc}}(\Omega; (1, \infty))$ a locally Lipschitz variable exponent, and $f \in C^0(\Omega)$ a continuous source term. This formalization establishes the quantitative second-order Sobolev regularity theory of Wang and Zhou (`arXiv:2403.03784v1`) for viscosity solutions $u$ to the homogeneous and inhomogeneous normalized $p(\cdot)$-Laplace equations
$$-\Delta^N_{p(\cdot)} u := -\Delta u - (p(x) - 2)\frac{\Delta_\infty u}{|Du|^2} = f \quad \text{in } \Omega,$$
including:

- **Theorem 1.1** (`thm1_1_homogeneous_dim2`): planar ($n = 2$) $W^{1,2}_{\mathrm{loc}}(\Omega)$ and $W^{1,2+\delta}_{\mathrm{loc}}(U)$ regularity of $|Du|^\beta Du$ for all $\beta \ge 0$, $D^2 u \in L^2_{\mathrm{loc}}(\Omega)$, local planar quasiregularity of $(x_1, x_2) \mapsto |Du|^\beta (u_{x_1}, -u_{x_2})$ (eq. (1.4)), and the quantitative reverse-Hölder estimate (eq. (1.5)).
- **Theorem 1.2** (`thm1_2_homogeneous_dim_ge3`): higher-dimensional ($n \ge 3$) $L^2_{\mathrm{loc}}(\Omega_n^\ast)$ and $L^{2+\delta}_{\mathrm{loc}}(U)$ Hessian regularity on the subcritical locus $\Omega_n^\ast = \{x \in \Omega \mid p(x) < 3 + \frac{2}{n-2}\}$ with the pointwise $\sigma_2$-estimate (eq. (1.7)), together with $W^{1,2+\delta}_{\mathrm{loc}}(U)$ regularity and quantitative bounds for $|Du|^\beta Du$ whenever $\beta > \beta_\star(n, p^U_+)$ and $\beta \ge 0$.
- **Theorem 1.3** (`thm1_3_inhomogeneous_dim2`) and **Theorem 1.4** (`thm1_4_inhomogeneous_dim_ge3`): planar ($n = 2$) and higher-dimensional ($n \ge 3$) second-order $L^2_{\mathrm{loc}}$ and $W^{1,2+\delta}_{\mathrm{loc}}$ regularity and quantitative inhomogeneous estimates (eq. (1.8)) for continuous right-hand sides $f \in C^0(\Omega)$.
- **Section 2–4 intermediate results**: Definition 2.1 (`def2_1_viscositySupersolution_iff`, `def2_1_viscositySubsolution_iff`, `def2_1_viscositySolution_iff`), Lemmas 2.1–2.5 (`lem2_1_fundamental_eq_dim2`, `lem2_1_fundamental_ineq_dim_ge3`, `lem2_2_sigma2_powerGradient_id`, `lem2_3_sigma2_ibp_smooth`, `lem2_4_sigma2_ibp_weak`, `lem2_5_gehring_ball`), Lemma 3.1 (`lem3_1_sigma2_and_caccioppoli`), Theorem 4.1 (`thm4_1_sobolev_reg_and_sigma2`), and Lemma 4.1 (`lem4_1_higher_integrability`), together with non-constant variable-exponent witnesses (`nonvacuity_homogeneous_variable_exponent`, `nonvacuity_inhomogeneous_variable_exponent`).

## Module Map

All paper-specific declarations reside in `namespace Papers.arxiv_2403_03784`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2403_03784/Defs.lean` | Standing domain/subdomain/exponent predicates, `pMinus`/`pPlus`, Definition 2.1 equivalences & formalization notes counterexample, and Lemmas 2.1–2.5 |
| `Papers/arxiv_2403_03784/Regularization.lean` | Maximum principle and interior equicontinuity for classical solutions of the regularized equation |
| `Papers/arxiv_2403_03784/StabilityCalculus.lean` | Negation symmetry and second-order Taylor/Rayleigh quotient perturbation bounds |
| `Papers/arxiv_2403_03784/StabilityCritical.lean` | Quartic-touching perturbation analysis for noncritical gradients and degenerate regime $p(x_0) \ge 2$ |
| `Papers/arxiv_2403_03784/Stability.lean` | Singular regime $1 < p(x_0) < 2$ and locally uniform viscosity stability as $\varepsilon_k \to 0^+$ |
| `Papers/arxiv_2403_03784/Approximation.lean` | Smooth mollification on balls, regularized Dirichlet approximation (`exists_reg_approx_seq_on_closedBall`), and interior $C^1$ regularity of viscosity solutions |
| `Papers/arxiv_2403_03784/CaccioppoliPointwise.lean` | Explicit constants (`caccioppoliEta`, `caccioppoliSigma2Const`, `caccioppoliRhsConst`, `caccioppoliConst`) and pointwise $\sigma_2$ estimate (eq. (3.2)) |
| `Papers/arxiv_2403_03784/Caccioppoli.lean` | Integral Caccioppoli inequality (eq. (3.3)), Lemma 3.1 (`lem3_1_sigma2_and_caccioppoli`), radial cutoff, and concentric-ball estimate (eq. (4.6)) |
| `Papers/arxiv_2403_03784/WeakGluing.lean` | Local $W^{1,q}_{\mathrm{loc}}$ / $W^{2,q}_{\mathrm{loc}}$ ball gluing, weak Jacobian compatibility, Hilbert double-dual surjectivity, and uniform power-gradient convergence |
| `Papers/arxiv_2403_03784/WeakCompactness.lean` | Weak $W^{1,2}$ compactness, weak $\sigma_2$ continuity passage to $\varepsilon \to 0^+$, and Theorem 4.1 (`thm4_1_sobolev_reg_and_sigma2`) |
| `Papers/arxiv_2403_03784/HigherIntegrability.lean` | Sobolev–Poincaré + Gehring higher-integrability bootstrap and explicit exponent/constant API (`higherIntegrabilityDelta`, `higherIntegrabilityConst`) |
| `Papers/arxiv_2403_03784/MainTheorems.lean` | Lemma 4.1 (`lem4_1_higher_integrability`), Theorems 1.1–1.4, and non-constant variable-exponent witnesses |

Reusable PDE foundations live in `PaperLib/Analysis/PDE/NormalizedPLaplace/{Defs,Viscosity,RegularityPillars,HessianAlgebra,WeakJacobian,Sigma2IBP,Sigma2Continuity,BallGehring,SobolevPoincare}.lean`. See `## Formalization Notes` for the sign repair in Definition 2.1 (`main.tex` L743).

## External Axioms (`PaperLib` Megatheorems)

Beyond Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), this formalization relies on two external published PDE results declared as `PaperLib` megatheorems in `PaperLib/Analysis/PDE/NormalizedPLaplace/RegularityPillars.lean` (matching `status.axioms` in `formalization.yaml` and the Section 4 citations of `arXiv:2403.03784v1`):

- `PaperLib.NormalizedPLaplace.gilbargTrudinger_regNormalizedPLaplace_dirichlet`: classical Dirichlet solvability in $C^\infty(B(z, R)) \cap C(\overline{B(z, R)})$ for the uniformly elliptic regularized equation $-\Delta v - (p(x) - 2)\frac{\Delta_\infty v}{\|\nabla v\|^2 + \varepsilon} + v = g$ on a ball with continuous boundary datum (Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001, Theorems 15.18 and 6.17).
- `PaperLib.NormalizedPLaplace.siltakoski_regNormalizedPLaplace_holder_grad`: uniform interior $L^\infty$ and $C^{0,\alpha}$ gradient bounds independent of $\varepsilon \in (0, 1]$ for classical solutions of the regularized normalized $p(\cdot)$-Laplace equation (Siltakoski, *J. Math. Anal. Appl.* 513 (2022), Paper 126187, Theorem 1.1 and Section 3).

No custom axioms or `sorry`s are introduced in `Papers/arxiv_2403_03784/`.

## Formalization Notes

- **Source**: Yuqing Wang and Yuan Zhou, *"A quantitative second order Sobolev regularity for (inhmogeneous) normalized $p(\cdot)$-Laplace equations"*, `arXiv:2403.03784v1` (2024-03-06).

### 1. Sign of the inhomogeneous right-hand side in Definition 2.1 (`main.tex` L743)

- **Location in compiled source**: Section 2, Definition 2.1 (`main.tex` L743).
- **Statement as written**: *"An upper semicontinuous function $u:\Omega\to\mathbb{R}$ is a viscosity subsolution to $-\Delta^N_{p(\cdot)}u= f$ in $\Omega$ if $-u$ is a viscosity supersolution."*
- **Mathematical analysis**: Because the normalized $p(\cdot)$-Laplace operator satisfies $-\Delta^N_{p(\cdot)}(-u) = \Delta^N_{p(\cdot)} u$, requiring $-u$ to be a viscosity supersolution with the unnegated right-hand side $f$ instead of $-f$ is inconsistent whenever $f \not\equiv 0$. On the planar unit disk $\Omega = B(0, 1) \subset \mathbb{R}^2$ with constant exponent $p(x) \equiv 2$, source $f(x) \equiv 2$, and smooth quadratic function $u(x) = -\frac{1}{2}\|x\|^2$, one has $-\Delta^N_{p(\cdot)} u = -\Delta u \equiv 2 = f$ everywhere in $\Omega$, whereas $-u(x) = \frac{1}{2}\|x\|^2$ satisfies $-\Delta^N_{p(\cdot)}(-u) = -\Delta(-u) \equiv -2 = -f < 2$ and therefore fails the viscosity supersolution inequality for right-hand side $+f$ at $x_0 = 0$ against the smooth test function $\varphi = -u$.
- **Counterexample and formalization**:
  - Formal counterexample: `Papers.arxiv_2403_03784.def2_1_unnegated_subsolution_counterexample` in `Papers/arxiv_2403_03784/Defs.lean`.
  - Amended formulation: `PaperLib.NormalizedPLaplace.IsNormalizedPLaplaceViscositySubsolution Ω p f u` (`PaperLib/Analysis/PDE/NormalizedPLaplace/Viscosity.lean`) and `Papers.arxiv_2403_03784.def2_1_viscositySubsolution_iff` (`Papers/arxiv_2403_03784/Defs.lean`), characterizing viscosity subsolutions of $-\Delta^N_{p(\cdot)} u = f$ via local maxima of $u - \varphi$ and equivalently via $-u$ being a viscosity supersolution to $-\Delta^N_{p(\cdot)}(-u) = -f$. All subsequent arguments and main theorems in `arXiv:2403.03784v1` use this standard negated-source convention.

## Source & Attribution

- **Original Title**: *A quantitative second order Sobolev regularity for (inhmogeneous) normalized $p(\cdot)$-Laplace equations*
- **Original Authors**: Yuqing Wang, Yuan Zhou
- **Copyright Notice**: Copyright © 2024 Yuqing Wang, Yuan Zhou
- **Source**: <https://arxiv.org/abs/2403.03784> (`arXiv:2403.03784v1`, 2024-03-06)
- **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical summary <https://creativecommons.org/licenses/by/4.0/>, full legal code <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: Provided without warranties of any kind (see CC BY 4.0 Section 5, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation & Modification Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted and modified from the `arXiv:2403.03784v1` LaTeX preprint; mathematical definitions, lemmas, and theorems have been translated into formal Lean 4 code.
- **Non-Endorsement**: No endorsement by the original authors is implied.
