# Accuracy Improvements for Convolutional and Differential Distance Function Approximations (`arXiv:2412.09200v1`)

Lean 4 formalization of the analytical, asymptotic, convolutional, partial differential equation,
Taylor-extrapolation, and variational results in **Alexander Belyaev and Pierre-Alain Fayolle**,
*"Accuracy Improvements for Convolutional and Differential Distance Function Approximations"*
(`arXiv:2412.09200v1`).

## Formalization Notes

All numbered equations (`(1)`–`(19)`) and unnumbered differential, asymptotic, and variational
identities in Sections I–IV of Alexander Belyaev and Pierre-Alain Fayolle, *Accuracy Improvements
for Convolutional and Differential Distance Function Approximations* (`arXiv:2412.09200v1`,
`distConv4arXiv.tex`), hold as stated under standard smoothness,
integrability, and domain-regularity hypotheses. One prose remark in Section II is clarified below.

### 1. Universal Value $K = d / 2$ in Self-Normalized Laplace Asymptotics (`arXiv:2412.09200v1`, Section II, lines 139–141)

- **Source location**: `distConv4arXiv.tex`
  (`arXiv:2412.09200v1`), Section II (*Laplace's method*), lines 139–141, following Equations (4)
  and (5).
- **Mathematical note**: Equation (4) states that for smooth
  $\varphi \colon \mathbb{R}^d \to \mathbb{R}$ with global minimum $\varphi^* = \varphi(p^*)$,
  $$\frac{\int_{\mathbb{R}^d} \varphi(p)\,\mathrm{e}^{-\lambda\varphi(p)}\,\mathrm{d}p}{\int_{\mathbb{R}^d} \mathrm{e}^{-\lambda\varphi(p)}\,\mathrm{d}p} = \varphi^* + \frac{K}{\lambda} + O\!\left(\frac{1}{\lambda^2}\right) \qquad (\lambda \to \infty)$$
  for a constant $K > 0$, and lines 139–141 remark that while $K$ can be determined analytically,
  it depends on the value of $\varphi(p)$ and its derivatives at $p^*$.

  In the smooth nondegenerate Laplace regime of Section II (where Equation (1) holds with
  $\lambda^{d/2}$ scaling — namely, $\varphi$ is $C^4$ at a well-separated global minimizer
  $p^* \in \mathbb{R}^d$ with positive-definite Hessian $\nabla^2\varphi(p^*) \succ 0$),
  Equation (4) holds with the universal constant
  $$K = \frac{d}{2},$$
  independently of $\varphi(p^*)$, $\nabla^2\varphi(p^*)$, and all higher derivatives of $\varphi$
  at $p^*$. Because the self-normalized ratio equals
  $-\frac{\mathrm{d}}{\mathrm{d}\lambda}\log\int_{\mathbb{R}^d} \mathrm{e}^{-\lambda\varphi(p)}\,\mathrm{d}p$
  and $\int_{\mathbb{R}^d} \mathrm{e}^{-\lambda\varphi(p)}\,\mathrm{d}p = C_0 \lambda^{-d/2}\mathrm{e}^{-\lambda\varphi^*}\bigl(1 + c_1 \lambda^{-1} + O(\lambda^{-2})\bigr)$,
  the Hessian-dependent prefactor $\log C_0$ differentiates to zero with respect to $\lambda$, and
  the fourth-order Taylor coefficient $c_1$ enters the ratio only at order $O(\lambda^{-2})$.
  Dependence of $K$ on higher derivatives arises only when the Hessian at $p^*$ is degenerate (for
  example, $\varphi(x) = x_0^4$ on $\mathbb{R}^1$ yields $K = 1/4$ rather than $1/2$), while in the
  finite discrete sums of Section III heuristic choices of $K$ remain natural at finite grid
  resolutions.
- **Lean verification and counterexample to derivative dependence (`Papers/arxiv_2412_09200/LaplaceCombination.lean` & `PaperLib/Analysis/Asymptotics/MultivariateLaplace/PhaseExpansion.lean`)**:
  - `Papers.arxiv_2412_09200.selfNormalizedLaplace_const_add_half_quadForm` and
    `Papers.arxiv_2412_09200.selfNormalizedLaplace_quadForm_sub_min_eq`: for arbitrary minimum values
    $c_1, c_2 \in \mathbb{R}$ and arbitrary positive-definite Hessian matrices $H_1, H_2$ on
    `EuclideanSpace ℝ (Fin d)`, the smooth global-minimum phases
    $\varphi_i(p) = c_i + \frac{1}{2}\langle p, H_i p\rangle$ satisfy every standing assumption of
    Section II and have identical exact excess
    $\mathrm{selfNormalizedLaplace}\,\varphi_i\,\varphi_i\,\lambda - c_i = \frac{d / 2}{\lambda}$
    for all $\lambda > 0$.
  - `Papers.arxiv_2412_09200.isBigO_selfNormalizedLaplace_phase_sub` and
    `Papers.arxiv_2412_09200.eq_half_dim_of_isBigO_selfNormalizedLaplace_phase_sub`: for every measurable phase
    $\varphi$ on `EuclideanSpace ℝ (Fin d)` that is $C^4$ at a separated global minimizer $p^*$ with
    positive-definite Hessian and integrable at some base scale $\sigma_0$, Equation (4) holds with
    $K = d / 2$, and any real constant $K$ satisfying Equation (4) necessarily equals $d / 2$.
  - `Asymptotics.div_integral_quartic_mul_exp_eq`: degenerate-Hessian comparison on
    `EuclideanSpace ℝ (Fin 1)` with $\varphi(x) = x_0^4$, where the exact coefficient becomes
    $K = 1 / 4$.
  - Both the general-$K$ blending results (`Papers.arxiv_2412_09200.isBigO_laplaceCombinedApprox_sub`,
    `Papers.arxiv_2412_09200.eventually_abs_laplaceCombinedApprox_sub_lt` for $0 < K < d$) and the exact
    $K = d / 2$ cancellation (`Papers.arxiv_2412_09200.isBigO_laplaceCombinedApprox_exact_sub`, achieving
    $O\bigl((\lambda\log\lambda)^{-1}\bigr) = o(\lambda^{-1})$) are formalized in full.

## Source & Attribution

- **Title**: Accuracy Improvements for Convolutional and Differential Distance Function Approximations
- **Authors**: Alexander Belyaev and Pierre-Alain Fayolle
- **Copyright**: Copyright © 2024 Alexander Belyaev and Pierre-Alain Fayolle (retained under the source license)
- **Source**: https://arxiv.org/abs/2412.09200 (formalized version: `arXiv:2412.09200v1`, December 12, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided under CC BY 4.0 on an "as-is" and "as-available" basis without warranties or representations of any kind, as set forth in Section 5 of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2412_09200.lean` and `Papers/arxiv_2412_09200/*.lean`, together with `Papers/arxiv_2412_09200/README.md`, constitute an AI-generated formalization adapted from `arXiv:2412.09200v1` by translating and proving its mathematical definitions, equations, and derivations in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All mathematical definitions, identities, inequalities, asymptotic expansions, PDE transformations,
Varadhan limits, Taylor extrapolations, and variational equivalences in **Sections I–IV** of
`arXiv:2412.09200v1` are proved in **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero unproven conjecture
hypotheses (all paper declarations live inside `namespace Papers.arxiv_2412_09200`):

- **Formalized in full (Sections I–IV)**:
  - **Section II (`Laplace's method`)**: multivariate Laplace asymptotics (1),
    logarithmic Laplace free-energy asymptotics and eventual strict underestimation (2),
    self-normalized Laplace strict lower bounds and convergence (3),
    second-order $O(\lambda^{-2})$ self-normalized phase expansion (4),
    and blended weight accuracy improvements (5).
  - **Section III (`Convolutional distance function estimation`)**: discrete LogConv and SoftMin
    approximations (6)–(7), strict underestimation and overestimation bounds, exact logarithmic
    derivative identity (8), continuous boundary-integral convolutional distance transforms on
    compact domain boundaries, and blended convolutional estimators.
  - **Section IV (`Differential distance function estimation`)**: screened Poisson Dirichlet
    problem (9), maximum/comparison principles and uniqueness, exponential Cole–Hopf equivalence
    with the viscous eikonal equation (10)–(11), unit-gradient eikonal property of the Euclidean
    boundary distance function, uniform and pointwise Varadhan convergence (12), boundary-integral
    logarithmic differentiation (13)–(14), first- and second-order $\lambda$-differentiated
    screened Poisson PDEs ((16) and the second-derivative PDE), exact algebraic equivalence between
    first- and second-order differential estimators (15) and (19) and Taylor extrapolations in
    $s = 1/\lambda$ (17)–(18), smooth closed-form 1D and 3D Euclidean ball solutions demonstrating
    curvature-bias cancellation, and the equivalence between the gradient-normalization
    least-squares variational problem and the Dirichlet Poisson equation $\Delta w_n = \mathrm{div}(g)$.
- **Empirical / narrative sections without formal theorems (Sections V–VI)**:
  - **Section V (`Numerical experiments`)** consists solely of empirical MATLAB experiments and
    error visualizations on 2D binary shape images.
  - **Section VI (`Discussion, conclusion, and future work`)** discusses qualitative comparisons and
    open directions for graphs, curved surfaces, Finsler metrics, and Padé approximants.

## Section-to-Module Mapping

| Paper Section (`arXiv:2412.09200v1`) | Source Equations & Content | Lean Module(s) |
|:--- |:--- |:--- |
| Umbrella export | Re-exports all paper modules | `Papers/arxiv_2412_09200.lean` |
| Section II (*Laplace's method*) | multivariate Gaussian & Laplace integrals (1), log-Laplace (2), self-normalized ratio (3)–(4), blending weights (5) | `PaperLib/Analysis/Asymptotics/MultivariateLaplace/Basic.lean`, `PaperLib/Analysis/Asymptotics/MultivariateLaplace/PhaseExpansion.lean`, `Papers/arxiv_2412_09200/LaplaceCombination.lean` |
| Section III (*Convolutional distance function estimation*) | discrete LogConv (6), SoftMin (7), log-derivative identity (8), boundary-integral and blended convolutional distance transforms | `Papers/arxiv_2412_09200/ConvolutionalDistance.lean`, `Papers/arxiv_2412_09200/LaplaceCombination.lean` |
| Section IV (*Differential distance function estimation*, PDEs & Taylor extrapolations) | screened Poisson (9), Cole–Hopf & viscous eikonal (10)–(11), Varadhan limit (12), $\lambda$-derivatives & Taylor extrapolations (13)–(19), 1D & 3D ball closed-form solutions | `Papers/arxiv_2412_09200/ScreenedPoisson.lean` |
| Section IV (*Differential distance function estimation*, gradient normalization) | normalized gradient $g = \nabla w / \lvert\nabla w\rvert$ and equivalence of $\min_{w_n\rvert_{\partial\Omega}=0} \int_\Omega \lvert\nabla w_n - g\rvert^2\,\mathrm{d}x$ with $\Delta w_n = \mathrm{div}(g)$, $w_n\rvert_{\partial\Omega} = 0$ | `Papers/arxiv_2412_09200/GradientNormalization.lean` |

## Notes on Formalization Findings

As documented in `## Formalization Notes`, every numbered equation `(1)`–`(19)` holds as
stated. In addition, the formalization sharpens Equation (4): at
any smooth nondegenerate interior global minimizer $p^* \in \mathbb{R}^d$ ($\nabla^2\varphi(p^*) \succ 0$),
the analytical $O(\lambda^{-1})$ constant is universally $K = d / 2$, independent of $\varphi(p^*)$
and the derivatives of $\varphi$ at $p^*$ (`Papers.arxiv_2412_09200.isBigO_selfNormalizedLaplace_phase_sub`,
`Papers.arxiv_2412_09200.eq_half_dim_of_isBigO_selfNormalizedLaplace_phase_sub`), so blending with $K = d / 2$
cancels both the $O(\lambda^{-1}\log\lambda)$ and $O(\lambda^{-1})$ bias terms to achieve
$O\bigl((\lambda\log\lambda)^{-1}\bigr) = o(\lambda^{-1})$ accuracy
(`Papers.arxiv_2412_09200.isBigO_laplaceCombinedApprox_exact_sub`). Both general-$K$ and exact $K = d / 2$
theorems are proved.
