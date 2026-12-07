# Formalization of `arXiv:2402.09983`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *Optimistix: modular optimisation in JAX and Equinox*
**Authors**: Jason Rader, Terry Lyons, and Patrick Kidger (2024)
**Source**: [https://arxiv.org/abs/2402.09983](https://arxiv.org/abs/2402.09983) (`arXiv:2402.09983v1`)
**Umbrella module**: `Papers.arxiv_2402_09983` (`Papers/arxiv-2402.09983.lean`)

## Formalization Notes

**Paper**: Jason Rader, Terry Lyons, and Patrick Kidger, *Optimistix: modular optimisation in JAX
and Equinox*, `arXiv:2402.09983v1` (2024-02-15, <https://arxiv.org/abs/2402.09983>).

All items below refer exclusively to compiled LaTeX text in `main.tex`
of `arXiv:2402.09983v1` prior to `\end{document}`.

---

### 1. Sign in the Denominator of the Trust-Region Ratio (`Section 3.2`, Eq. (8), line 455)

- **Compiled source location (`arXiv:2402.09983v1`)**: `main.tex`,
  Section 3.2 (*Searches in Optimistix*), Equation (8) (line 455):
  $$\sigma_k^{(2)} = \frac{f(x_k) - f(x_k + \delta_k)}{m_k(0) + m_k(\delta_k)}.$$
- **Note**: Immediately after Equation (8) (lines 458–461), the paper identifies
  $\sigma_k^{(2)}$ as the classical trust-region ratio of Conn, Gould, and Toint (2000, Section 6.1),
  measuring how accurately the local quadratic model $m_k$ predicted the decrease in $f$ from taking
  step $\delta_k$. Because $m_k(0) = f(x_k)$, the predicted decrease is $m_k(0) - m_k(\delta_k)$,
  whereas the typeset denominator writes the sum $m_k(0) + m_k(\delta_k)$. When $f$ is a strictly
  convex quadratic with positive values, $m_k$ equals $f(x_k + \cdot)$ identically everywhere so the
  model prediction is exact, yet $m_k(0) + m_k(\delta_k)$ can be much larger than the actual decrease
  $f(x_k) - f(x_k + \delta_k)$, causing the printed ratio to fall below the lower cutoff $C_1$ and
  shrink the trust-region radius on an exact quadratic step.
- **Lean counterexample on genuine carriers**:
  `Papers.arxiv_2402_09983.paperTrustRegionRatio_exact_quad_shrinks_counterexample` in
  `Papers/arxiv-2402.09983/SearchAndDescent.lean` instantiates the smooth strictly convex quadratic
  $f(z) = \frac{1}{2}(z_0^2 + z_1^2) + 10$ on `Fin 2 → ℝ` at $x_k = (2, 0)$ with exact gradient
  $g_k = (2, 0)$, exact positive-definite Hessian $H_k = I_2$, exact Newton step
  $\delta_k = (-2, 0)$, initial radius $\sigma_k^{(1)} = 2$, and standard trust-region parameters
  $c_1 = 1/4 \in (0, 1)$, $c_2 = 2 > 1$, $C_1 = 1/4$, $C_2 = 3/4$. Here $f(x_k + p) = m_k(p)$ for
  every $p \in \mathbb{R}^2$ and the printed denominator $m_k(0) + m_k(\delta_k) = 22$ is strictly
  positive, yet `paperTrustRegionRatio` evaluates to $1/11 < C_1$ (shrinking the radius from $2$ to
  $1/2$), whereas the predicted-decrease ratio evaluates to $1 > C_2$ (expanding the radius to $4$).
- **Formalized statement**: `Papers.arxiv_2402_09983.connTrustRegionRatio` uses $m_k(0) - m_k(\delta_k)$, proved
  equal to `(f x - f (x + δ)) / Optimization.trPredDec H g δ`
  (`Papers.arxiv_2402_09983.connTrustRegionRatio_eq_div_trPredDec`), equal to `1` on any exact quadratic model
  with nonzero predicted decrease (`Papers.arxiv_2402_09983.connTrustRegionRatio_eq_one_of_exact_quad`), and
  having strictly positive denominator on every nonzero Moré–Sorensen trust-region KKT step
  (`Papers.arxiv_2402_09983.trPredDec_pos_of_isTrBallKKT`).

---

### 2. Codomain Dimension and Quantifier Variable in the Implicit Function Theorem Summary (`Section 5.1`, lines 653 and 661)

- **Compiled source location (`arXiv:2402.09983v1`)**: `main.tex`,
  Section 5.1 (*Forward-Autodiff and Backpropagation Using the Implicit Function Theorem*), lines
  653–666 (Equations (12)–(14)):
  line 653 writes $F : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}$, line 656 assumes
  $\det\left(\frac{\mathrm{d}F}{\mathrm{d}x}(x_0, \theta_0)\right) \neq 0$, line 661 writes
  $F(x^*(\theta), \theta) = 0 \ \forall x \in N_{\theta_0}$, and line 665 writes
  $\frac{\mathrm{d}x^*}{\mathrm{d}\theta} = -\left(\frac{\mathrm{d}F}{\mathrm{d}x}(x_0, \theta_0)\right)^{-1}
  \frac{\mathrm{d}F}{\mathrm{d}\theta}(x_0, \theta_0)$.
- **Note**: As confirmed by line 671 ($F(x, \theta) = f(x, \theta) - x$ for
  fixed-point iteration and $F(x, \theta) = \frac{\mathrm{d}f}{\mathrm{d}x}(x, \theta)$ for
  minimisation), the intended codomain of $F$ is $\mathbb{R}^n$ rather than $\mathbb{R}$ (and the
  universal quantifier on line 661 ranges over $\theta \in N_{\theta_0}$ rather than $x \in
  N_{\theta_0}$, with line 665 giving $\frac{\mathrm{d}x^*}{\mathrm{d}\theta}(\theta_0)$). For
  $n \ge 2$, a scalar-valued $C^1$ function $F : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}$
  has a $1 \times n$ state derivative (for which matrix determinant and two-sided inverse are not
  defined), and even maximal rank (surjectivity of $\frac{\mathrm{d}F}{\mathrm{d}x}(x_0, \theta_0)$)
  leaves an $(n - 1)$-dimensional family of local implicit branches with distinct derivatives at
  $\theta_0$.
- **Lean counterexample on genuine carriers**:
  `Papers.arxiv_2402_09983.exists_scalar_ift_nonunique_branches_fin2` in
  `Papers/arxiv-2402.09983/ImplicitAndCheckpointing.lean` exhibits the smooth map
  $F : (\mathrm{Fin}\, 2 \to \mathbb{R}) \times (\mathrm{Fin}\, 1 \to \mathbb{R}) \to \mathbb{R}$,
  $F(x, \theta) = x_0 + x_1 - \theta_0$, satisfying $F(0, 0) = 0$ and surjective state derivative at
  $(0, 0)$, together with the continuum of smooth branches
  $x^*_c(\theta) = ((1/2 + c)\theta_0, (1/2 - c)\theta_0)$ ($c \in \mathbb{R}$) all satisfying
  $x^*_c(0) = 0$ and $F(x^*_c(\theta), \theta) = 0$ everywhere while taking distinct coordinate
  Jacobians at $\theta_0 = 0$ and disagreeing inside every open neighborhood of $(0, 0)$.
- **Formalized statement**: `Papers.arxiv_2402_09983.exists_rootFind_implicitSensitivity` (and its fixed-point,
  minimisation, and nonlinear least-squares specializations
  `Papers.arxiv_2402_09983.exists_fixedPoint_implicitSensitivity`,
  `Papers.arxiv_2402_09983.exists_minimiser_implicitSensitivity`, and
  `Papers.arxiv_2402_09983.exists_leastSquares_implicitSensitivity`) establishes local existence, uniqueness,
  $C^1$ regularity, and Equation (14) at $\theta_0$ for vector-valued
  $F : (\iota \to \mathbb{R}) \to (\kappa \to \mathbb{R}) \to (\iota \to \mathbb{R})$ with
  nonsingular square state Jacobian.

---

### 3. Absolute Values on Reference Terms in Mixed-Tolerance Denominators (`Section 6`, line 762 & `Appendix A.1`, line 948)

- **Compiled source location (`arXiv:2402.09983v1`)**: `main.tex`,
  Section 6 (*Termination Condition*, line 762):
  $$\left\lvert\frac{f(x_{k + 1}) - f(x_k)}{\varepsilon_a + \varepsilon_r f(x_k)}\right\rvert < 1
    \quad \text{and} \quad
    \left\lVert\frac{x_{k + 1} - x_k}{\varepsilon_a + \varepsilon_r x_k}\right\rVert < 1,$$
  and Appendix A.1 (*Methodology*, line 948):
  $$\frac{\lvert f(x_N) - f(x^*) \rvert}{\epsilon_a + \epsilon_r f(x^*)} < 1.$$
- **Note**: Section 6 (line 768) states that this mixed absolute/relative
  tolerance condition follows the standard numerical differential-equation convention of Hairer,
  Nørsett, and Wanner (2008, Section II.4) and Diffrax, where the tolerance scale is
  $\varepsilon_a + \varepsilon_r \lvert u \rvert$. On nonnegative quantities $u \ge 0$ (such as
  squared-residual objectives $g(x) = \sum_i r_i(x)^2 \ge 0$), $\varepsilon_a + \varepsilon_r u$ and
  $\varepsilon_a + \varepsilon_r \lvert u \rvert$ coincide (`Papers.arxiv_2402_09983.mixedAbsTolScale_of_nonneg`).
  However, when an objective minimum $f(x^*)$ is negative with $f(x^*) < -\epsilon_a / \epsilon_r$
  under positive tolerances $\epsilon_a, \epsilon_r > 0$, the printed denominator
  $\epsilon_a + \epsilon_r f(x^*)$ in Appendix A.1 (line 948) is strictly negative while the
  numerator $\lvert f(x_N) - f(x^*) \rvert$ is nonnegative, so the printed quotient is $\le 0 < 1$
  for every $x_N$ regardless of how far $f(x_N)$ is from $f(x^*)$ (and in Section 6, line 762, the
  denominator vanishes whenever $f(x_k) = -\varepsilon_a / \varepsilon_r$).
- **Lean counterexample on genuine carriers**:
  `Papers.arxiv_2402_09983.paperSignedKnownMinRatio_neg_min_accepts_arbitrary_error` in
  `Papers/arxiv-2402.09983/TerminationAndProfiles.lean` evaluates the smooth strictly convex
  quadratic $f(x) = x_0^2 + x_1^2 - 1$ on `Fin 2 → ℝ` (unique global minimum $x^* = 0$ with
  $f(x^*) = -1$) under the positive tolerances $\epsilon_a = 10^{-6}$ and $\epsilon_r = 10^{-5}$
  from Section 1.1 (line 236). The denominator $\epsilon_a + \epsilon_r f(x^*) = -9 \times 10^{-6}$
  is nonzero and strictly negative, so `paperSignedKnownMinRatio` satisfies $< 1$ at **every**
  $x_N \in \mathbb{R}^2$ — including $x_{\mathrm{far}} = (1000, 0)$ where
  $\lvert f(x_{\mathrm{far}}) - f(x^*) \rvert = 10^6$ — whereas `knownMinAccuracyStop` rightly
  rejects $x_{\mathrm{far}}$ (`¬ knownMinAccuracyStop 1e-6 1e-5 (f ![1000, 0]) (f 0)`).
- **Formalized statement**: `Papers.arxiv_2402_09983.mixedAbsTolScale`, `Papers.arxiv_2402_09983.optimistixCauchyStop`,
  `Papers.arxiv_2402_09983.optimistixInftyCauchyStop`, and `Papers.arxiv_2402_09983.knownMinAccuracyStop` use the
  Hairer–Nørsett–Wanner scale $\varepsilon_a + \varepsilon_r \lvert u \rvert$, which is strictly
  positive for all $u \in \mathbb{R}$ whenever $\varepsilon_a > 0$ and $\varepsilon_r \ge 0$
  (`Papers.arxiv_2402_09983.mixedAbsTolScale_pos`) and guarantees eventual termination along every convergent
  iterate sequence of a continuous objective (`Papers.arxiv_2402_09983.eventually_optimistixInftyCauchyStop_of_tendsto`).

---

### Minor Typographical and Implicit-Hypothesis Notes

The following routine conventions and minor typographical slips in `arXiv:2402.09983v1` are handled
directly in the formal signatures without separate counterexamples:

- **Positive definiteness in quadratic minimization (`Section 2`, line 280)**: Unconstrained global
  minimization of $m_k(p) = f(x_k) + \nabla f(x_k)^T p + \frac{1}{2} p^T H_k p$ at
  $p = -H_k^{-1} \nabla f(x_k)$ assumes $H_k$ is symmetric positive definite (`Matrix.PosDef`); when
  $H_k$ is indefinite, $-H_k^{-1} \nabla f(x_k)$ is stationary while $m_k$ is unbounded below
  (`Papers.arxiv_2402_09983.not_bddBelow_range_trQuadModel_of_neg_curv`,
  `Papers.arxiv_2402_09983.exists_indefinite_stationary_not_isMinOn_fin2`).
- **Sign and notation in `Section 3` (lines 316, 401, 441–445, 502–504, 509)**: Line 316 writes
  $\alpha \nabla f(x_k)$ informally for the gradient step magnitude whereas lines 388 and 492 include
  the descent minus sign $-\alpha H_k^{-1} \nabla f(x_k)$; line 401 writes $\lVert \Delta_k \rVert$
  for the nonnegative scalar $\Delta_k$; lines 441–445 omit the tie cases $\sigma_k^{(2)} \in
  \{C_1, C_2\}$ in $s_{\mathrm{TR}}$ (formalized as retaining $\sigma_k^{(1)}$); line 502 writes
  $\delta_{\mathrm{TR}}$ where $\delta_{\mathrm{LS}}$ is meant, and lines 503–504 write $(r_k, J_k)$
  in $-\alpha_k (d^{(2)})^{-1} d^{(1)}$ (which coincides with the Gauss–Newton normal-equation step
  $-(J_k^T J_k)^{-1} J_k^T r_k$ when $J_k$ is square invertible, proved in
  `Papers.arxiv_2402_09983.precondNewtonDir_gaussNewtonHessian_eq_of_isUnit_det`, while rectangular
  least-squares problems pass $(J_k^T r_k, J_k^T J_k)$); and line 509 (Equation (11))
  prints an extra $\nabla$ in $\nabla(d_k^{(2)})^T p$ where $d_k^{(2)} = \nabla f(x_k)$ is already
  the gradient vector.
- **Problem-conversion hypotheses (`Section 4`, line 626)**: As noted in the text ("when
  appropriate"), global minimisers of $\sum_i r_i(x)^2$ coincide with roots $r(x) = 0$ when at least
  one root exists (`Papers.arxiv_2402_09983.isMinOn_univ_rootToLeastSquaresObj_iff_eq_zero`), and local
  minimisers are roots when $J_r(x)^T$ is injective
  (`Papers.arxiv_2402_09983.eq_zero_of_isLocalMin_rootToLeastSquaresObj_of_injective`, with singular-Jacobian
  sharpness shown by `Papers.arxiv_2402_09983.spuriousResidual`).

## Source & Attribution

- **Title**: *Optimistix: modular optimisation in JAX and Equinox*
- **Author(s)**: Jason Rader, Terry Lyons, and Patrick Kidger
- **Source**: [https://arxiv.org/abs/2402.09983](https://arxiv.org/abs/2402.09983) (arXiv record: [`arXiv:2402.09983v1`](https://arxiv.org/abs/2402.09983v1), 2024-02-15)
- **Copyright**: Copyright © 2024 Jason Rader, Terry Lyons, and Patrick Kidger (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided without warranties under CC BY 4.0, subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2402.09983.lean` and `Papers/arxiv-2402.09983/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: the mathematical formulations, reductions, differentiation identities, stopping criteria, and performance-profile claims were translated into Lean 4 declarations with machine-checked proofs (and statement discrepancies documented in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Scope

- **Foundation**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported megatheorems, and zero assumed open conjectures.
- **Scope**: `arXiv:2402.09983v1` introduces the nonlinear optimization library Optimistix in JAX and Equinox, combining mathematical formulations of preconditioned quadratic models, modular search and descent abstractions, flattened step-rejection line searches, trust-region and Powell dogleg methods, problem-type lowerings (`fixed_point` → `root_find` → `least_squares` → `minimise`), implicit-function and checkpointed/treeverse automatic differentiation, mixed-tolerance Cauchy termination, Levenberg–Marquardt conditioning, and Dolan–Moré performance profiles with Python code listings and empirical benchmark measurements. Every mathematical definition, algorithm step, equivalence, differentiation formula, stopping rule, conditioning identity, and performance-profile property in the compiled paper is formalized on `Mathlib`, `TauCeti`, and `PaperLib` carriers. Python/JAX/Equinox software implementation details and empirical hardware millisecond runtime/compile-time tables and plots (Tables 1–3 and Figures 1–9 in Section 7 and Appendix A) are physical measurements outside the scope of mathematical formalization.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2402_09983'
```

## Module Layout

| File | Lines | Scope (`arXiv:2402.09983v1`) |
|:--- | ---: |:--- |
| [`PreconditionedModels.lean`](Papers/arxiv_2402_09983/PreconditionedModels.lean) | 942 | Section 1.1 Rosenbrock residual & squared-loss objective (`Fin 100 → ℝ` benchmark witness); Section 2 local quadratic models, completion of squares, SPD global minimization at $-H_k^{-1} \nabla f(x_k)$, indefinite unboundedness sharpness, diagonal & BFGS inverse preconditioners; Sections 3.3 & 7.1 Gauss–Newton and Levenberg–Marquardt normal equations (`LM1`) vs augmented linear least-squares (`LM2`) equivalence and Gram condition-number squaring $\kappa_2(J^T J) = \kappa_2(J)^2$. |
| [`SearchAndDescent.lean`](Papers/arxiv_2402_09983/SearchAndDescent.lean) | 1402 | Section 3 modular `OptimistixSearch` & `OptimistixDescent` abstractions, caching linearity of preconditioned line-search descents; backtracking Armijo search, finite-step acceptance along descent directions, and exact equivalence with flattened single-loop step rejection; trust-region interior full-step optimality, radius update $s_{\mathrm{TR}}$, and predicted-decrease ratio analysis; Powell dogleg curve monotonicity & model decrease, and Section 3.1 `HybridMinimiser` instantiated on linear regression (`Fin 3 → ℝ`) and Rosenbrock. |
| [`ProblemConversions.lean`](Papers/arxiv_2402_09983/ProblemConversions.lean) | 940 | Section 4 lowering maps `fixedPointToRootMap`, `paramFixedPointToRootMap`, `rootToLeastSquaresObj`, `normSqLeastSquaresObj`, and `fixedPointToMinObj`; global-minimiser equivalences; Gauss–Newton coordinate gradient $2 J_r(x)^T r(x)$; local-minimiser root & fixed-point recovery under injective $J_r(x)^T$ / nonsingular square Jacobian; singular-Jacobian spurious local minimum sharpness and contraction fixed-point witness on `Fin 2 → ℝ`. |
| [`ImplicitAndCheckpointing.lean`](Papers/arxiv_2402_09983/ImplicitAndCheckpointing.lean) | 1416 | Section 5.1 vector-valued $C^1$ Implicit Function Theorem and sensitivity matrix $-(\partial_x F)^{-1} \partial_\theta F$ specialized to root-finding, fixed-point iteration, scalar minimisation, and nonlinear least-squares; forward-mode JVP and reverse-mode VJP single-linear-solve characterizations; scalar-codomain non-uniqueness counterexample on `Fin 2 → ℝ`; Section 5.2 unrolled iterative differentiability where IFT fails, order-embedded $N$-checkpoint segment recomputation Fréchet/VJP equivalence, and online treeverse binomial step horizon $\binom{c+d}{c}$. |
| [`TerminationAndProfiles.lean`](Papers/arxiv_2402_09983/TerminationAndProfiles.lean) | 777 | Section 6 mixed absolute/relative Cauchy stopping criterion (`optimistixCauchyStop`, `optimistixInftyCauchyStop`) and Appendix A.1 known-minimum accuracy criterion (`knownMinAccuracyStop`), eventual termination along convergent trajectories, and negative-minimum signed-scale counterexample; Section 7.2 Dolan–Moré runtime & compile-time performance profiles, large-$\tau$ solved-proportion theorem, and base-2 log window $[1, 2^7]$; Appendix A.1 three-solver vs pairwise performance-profile rank-reversal theorem. |
| [`../arxiv-2402.09983.lean`](Papers/arxiv_2402_09983/) | 127 | Umbrella module re-exporting all five submodules. |

## Paper-to-Lean Correspondence

| Paper item (`arXiv:2402.09983v1`) | Module | Key Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1.1 (*Contributions*): Rosenbrock nonlinear least-squares example ($N = 100$, scaling $10$, initial $0$) | `PreconditionedModels.lean`, `SearchAndDescent.lean` | `Papers.arxiv_2402_09983.rosenbrockStepRes`, `Papers.arxiv_2402_09983.rosenbrockUnitRes`, `Papers.arxiv_2402_09983.rosenbrockSqLoss`, `Papers.arxiv_2402_09983.rosenbrockSqLoss_eq_zero_iff`, `Papers.arxiv_2402_09983.isLeast_range_rosenbrockSqLoss`, `Papers.arxiv_2402_09983.rosenbrockSqLoss_ten_zero_fin100`, `Papers.arxiv_2402_09983.hybridMinimiserStep_rosenbrock_fin2` |
| Section 2 (*Background: Preconditioned Gradient Methods*, Eq. (1)): Quadratic model $m_k(p)$, preconditioned gradient step $-H_k^{-1} \nabla f(x_k)$, diagonal & BFGS inverse preconditioners | `PreconditionedModels.lean` | `Papers.arxiv_2402_09983.add_trQuadModel_eq_quadraticModel`, `Papers.arxiv_2402_09983.precondNewtonDir`, `Papers.arxiv_2402_09983.invPrecondDir`, `Papers.arxiv_2402_09983.invPrecondDir_diagonal`, `Papers.arxiv_2402_09983.precondNewtonDir_bfgsUpdate`, `Papers.arxiv_2402_09983.add_trQuadModel_eq_complSq`, `Papers.arxiv_2402_09983.isLeast_range_add_trQuadModel`, `Papers.arxiv_2402_09983.dotProduct_precondNewtonDir_lt_zero`, `Papers.arxiv_2402_09983.not_bddBelow_range_trQuadModel_of_neg_curv` |
| Section 3.1 (*Creating a Novel Optimiser with Ease: an Example*): `HybridMinimiser` combining BFGS, Powell dogleg descent, and fixed learning rate $0.1$ on linear regression | `SearchAndDescent.lean` | `Papers.arxiv_2402_09983.powellDoglegCurve`, `Papers.arxiv_2402_09983.powellDoglegStep`, `Papers.arxiv_2402_09983.doglegDescent`, `Papers.arxiv_2402_09983.hybridMinimiserStep`, `Papers.arxiv_2402_09983.hybridMinimiserStep_linearRegression_fin3` |
| Section 3.2 (*Search*, Eqs. (2), (5)–(6)): Search $s : \mathcal{D} \times \mathcal{S} \to \mathbb{R}$, Armijo backtracking, trust-region interior full step, and trust-region radius update $s_{\mathrm{TR}}$ | `SearchAndDescent.lean` | `Papers.arxiv_2402_09983.OptimistixSearch`, `Papers.arxiv_2402_09983.learningRateSearch`, `Papers.arxiv_2402_09983.armijoStepCond`, `Papers.arxiv_2402_09983.armijoStepCond_iff_satisfiesArmijo`, `Papers.arxiv_2402_09983.armijoSearch`, `Papers.arxiv_2402_09983.exists_pow_armijoStepCond`, `Papers.arxiv_2402_09983.isMinOn_ball_trQuadModel_precondNewtonDir`, `Papers.arxiv_2402_09983.trustRegionRadiusSearch`, `Papers.arxiv_2402_09983.connTrustRegionRatio`, `Papers.arxiv_2402_09983.connTrustRegionRatio_eq_one_of_exact_quad`, `Papers.arxiv_2402_09983.paperTrustRegionRatio_exact_quad_shrinks_counterexample` |
| Section 3.3 (*Descent*, Eqs. (10)–(11), bilevel loop flattening): Descent $\delta : \mathbb{R} \times \mathcal{D} \times \mathcal{R} \to \mathbb{R}^N$, caching linearity, dogleg norm/model monotonicity, and flattened step-rejection Armijo loop | `SearchAndDescent.lean` | `Papers.arxiv_2402_09983.OptimistixDescent`, `Papers.arxiv_2402_09983.modularOptStep`, `Papers.arxiv_2402_09983.precondLineSearchDescent`, `Papers.arxiv_2402_09983.precondLineSearchDescent_caching_linearity`, `Papers.arxiv_2402_09983.flattenedArmijoOuterStep`, `Papers.arxiv_2402_09983.iterate_flattenedArmijoOuterStep_eq_accepted`, `Papers.arxiv_2402_09983.norm_steepestQuadStep_le_precondNewtonDir`, `Papers.arxiv_2402_09983.norm_powellDoglegCurve_mono`, `Papers.arxiv_2402_09983.trQuadModel_powellDoglegCurve_anti` |
| Section 4 (*Converting Between Problem Types*): Automatic problem conversions `fixed_point` → `root_find` → `least_squares` → `minimise` | `ProblemConversions.lean` | `Papers.arxiv_2402_09983.fixedPointToRootMap`, `Papers.arxiv_2402_09983.fixedPointToRootMap_eq_zero_iff`, `Papers.arxiv_2402_09983.rootToLeastSquaresObj`, `Papers.arxiv_2402_09983.isMinOn_univ_rootToLeastSquaresObj_iff_eq_zero`, `Papers.arxiv_2402_09983.fixedPointToMinObj`, `Papers.arxiv_2402_09983.isMinOn_univ_fixedPointToMinObj_iff_isFixedPt`, `Papers.arxiv_2402_09983.coordGrad_rootToLeastSquaresObj`, `Papers.arxiv_2402_09983.eq_zero_of_isLocalMin_rootToLeastSquaresObj_of_injective`, `Papers.arxiv_2402_09983.spuriousResidual` |
| Section 5.1 (*Forward-Autodiff and Backpropagation Using the Implicit Function Theorem*, Eqs. (12)–(14)): Forward-autodiff & backpropagation via the Implicit Function Theorem across all four problem types | `ImplicitAndCheckpointing.lean` | `Papers.arxiv_2402_09983.exists_rootFind_implicitSensitivity`, `Papers.arxiv_2402_09983.exists_fixedPoint_implicitSensitivity`, `Papers.arxiv_2402_09983.exists_minimiser_implicitSensitivity`, `Papers.arxiv_2402_09983.exists_leastSquares_implicitSensitivity`, `Papers.arxiv_2402_09983.existsUnique_jvp_linearSolve`, `Papers.arxiv_2402_09983.vjp_implicitBranch_of_adjointSolve`, `Papers.arxiv_2402_09983.exists_scalar_ift_nonunique_branches_fin2` |
| Section 5.2 (*Backpropagation using Online Treeverse*): Unrolled solver backpropagation without IFT regularity, $N$-checkpoint segment recomputation, and online treeverse horizon | `ImplicitAndCheckpointing.lean` | `Papers.arxiv_2402_09983.unrolledIter`, `Papers.arxiv_2402_09983.differentiableAt_unrolledIter`, `Papers.arxiv_2402_09983.exists_unrolledIter_diff_where_ift_fails`, `Papers.arxiv_2402_09983.checkpointTerminal_checkpointTable_eq_unrolledIter`, `Papers.arxiv_2402_09983.fderiv_checkpointTerminal_eq_fderiv_unrolledIter`, `Papers.arxiv_2402_09983.vjp_checkpointTerminal_eq`, `Papers.arxiv_2402_09983.treeverseMaxSteps`, `Papers.arxiv_2402_09983.treeverseMaxSteps_succ_succ`, `Papers.arxiv_2402_09983.exists_treeverseMaxSteps_ge` |
| Section 6 (*Termination Condition*): Mixed absolute/relative Cauchy convergence criterion | `TerminationAndProfiles.lean` | `Papers.arxiv_2402_09983.mixedAbsTolScale`, `Papers.arxiv_2402_09983.optimistixCauchyStop`, `Papers.arxiv_2402_09983.optimistixInftyCauchyStop`, `Papers.arxiv_2402_09983.optimistixInftyCauchyStop_iff_forall`, `Papers.arxiv_2402_09983.optimistixInftyCauchyStop_self`, `Papers.arxiv_2402_09983.eventually_optimistixInftyCauchyStop_of_tendsto` |
| Section 7.1 (*Summary of Experiments*, line 819): Levenberg–Marquardt normal equations (`LM1`, $(J_k^T J_k + \lambda I)p = -J_k^T r_k$) condition-number squaring vs equivalent least-squares solve (`LM2`) | `PreconditionedModels.lean` | `Papers.arxiv_2402_09983.lmNormalMatrix`, `Papers.arxiv_2402_09983.lmNormalStep`, `Papers.arxiv_2402_09983.lmAugMatrix`, `Papers.arxiv_2402_09983.isLeastSquaresSol_lmAugMatrix_iff_eq_lmNormalStep`, `Papers.arxiv_2402_09983.cond_gaussNewtonHessian_toEuclideanLin`, `Papers.arxiv_2402_09983.cond_gaussNewtonHessian_diagonal_fin2` |
| Section 7.2 (*Benchmarking with Performance Profiles*) & Appendix A.1 (*Methodology*): Known-minimum accuracy gate, Dolan–Moré runtime & compile-time performance profiles, log window $[1, 2^7]$, and 3-solver rank reversal | `TerminationAndProfiles.lean` | `Papers.arxiv_2402_09983.knownMinAccuracyStop`, `Papers.arxiv_2402_09983.paperSignedKnownMinRatio_neg_min_accepts_arbitrary_error`, `Papers.arxiv_2402_09983.solvesToKnownMin`, `Papers.arxiv_2402_09983.perfProfile_eq_zero_of_lt_one`, `Papers.arxiv_2402_09983.compilePerfProfile_one_eq_one_of_forall_le`, `Papers.arxiv_2402_09983.perfProfile_eq_solved_fraction_of_ge_maxSolvedPerfRatio`, `Papers.arxiv_2402_09983.logPerfProfile_plot_window_Icc_zero_seven`, `Papers.arxiv_2402_09983.rankReversal_three_vs_two_solvers`, `Papers.arxiv_2402_09983.exists_three_solver_perfProfile_rank_reversal` |
