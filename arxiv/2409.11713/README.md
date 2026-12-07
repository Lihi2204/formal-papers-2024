# From exponential to finite/fixed-time stability: Applications to optimization (`arXiv:2409.11713v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ibrahim K. Ozaslan and Mihailo R. Jovanović,
*"From exponential to finite/fixed-time stability: Applications to optimization"* (`arXiv:2409.11713v1`).

## Formalization Notes

### 1. Theorem 2, Equation `(16)`: Upper Bound Simplification Requires $k_2 \ge 1$

- **Compiled Location**: `CDC24_arXiv.tex`, Section 3, Theorem 2, equation `(16)`:
  $$\bar{T} \le \frac{2 k_2^{1 + \frac{\beta\lambda_2}{2}}}{k_3} \left( \frac{2 L^{\lambda_1}}{\eta_1 \lambda_1} + \frac{1}{\eta_2 m^{\lambda_2} \beta \lambda_2} \right).$$
- **Mathematical Issue**:
  In the proof of Theorem 2, the Lyapunov comparison lemma yields the exact upper bound
  $$\bar{T}_{\mathrm{exact}} = \frac{2 L^{\lambda_1} k_2^{\alpha_1}}{k_3 \eta_1 \lambda_1} + \frac{2 k_2^{\alpha_2}}{k_3 \eta_2 m^{\lambda_2} \beta \lambda_2}, \qquad \alpha_1 = 1 - \frac{\lambda_1}{2}, \quad \alpha_2 = 1 + \frac{\beta\lambda_2}{2}.$$
  Since $\lambda_1 \in (0, 1)$ and $\beta, \lambda_2 > 0$, we have $\alpha_1 < 1 < \alpha_2$. The proof then asserts: *"Since $\alpha_1 \le \alpha_2$, replacing $\alpha_1$ by $\alpha_2$ completes the proof."*
  - When $k_2 \ge 1$, the map $\alpha \mapsto k_2^\alpha$ is nondecreasing, so $k_2^{\alpha_1} \le k_2^{\alpha_2}$ and equation `(16)` holds verbatim. Note that any quadratic Lyapunov function $V$ can be normalized without loss of generality by replacing $(V, k_1, k_2, k_3)$ with $(V/k_2, k_1/k_2, 1, k_3/k_2)$, which satisfies $k_2 = 1$.
  - When $0 < k_2 < 1$, however, $\alpha_1 < \alpha_2$ implies $k_2^{\alpha_1} > k_2^{\alpha_2}$, so replacing $\alpha_1$ by $\alpha_2$ strictly decreases the bound and can make the claimed settling time $\bar{T}$ in equation `(16)` strictly smaller than the true settling time of a trajectory.
- **Counterexample & Formalized Repairs**:
  - **Counterexample (`Papers.arxiv_2409_11713.theorem_fxd_counterexample_small_k2`)**: On $H = \mathbb{R}$ (`EuclideanSpace ℝ (Fin 1)`) with $F(x) = -x$, $V(x) = 10^{-4}\|x\|^2$, $(k_1, k_2, k_3) = (10^{-4}, 10^{-4}, 2\cdot 10^{-4})$, $(L, m, \beta) = (1, 1, 1)$, and $(\eta_1, \eta_2, \lambda_1, \lambda_2) = (1, 1, 1/2, 2)$, all standing hypotheses of Theorem 2 hold with $0 < k_2 < 1$. Equation `(16)` evaluates to $\bar{T} = 4.5 \times 10^{-4}$, whereas a global trajectory starting at $\|x(0)\| = 1$ satisfies $\|\dot{x}(t)\| \le 2$ whenever $\|x(t)\| \le 1$, so $\|x(4.5 \times 10^{-4})\| \ge 1 - 9 \times 10^{-4} > 0$ and $x(\bar{T}) \ne 0$.
  - **Unsimplified Bound for All $k_2 > 0$ (`Papers.arxiv_2409_11713.theorem_fxd_unsimplified`)**: Proves global fixed-time stability for every $k_2 > 0$ with the exact settling-time bound $\bar{T}_{\mathrm{exact}}$ retaining $k_2^{\alpha_1}$ and $k_2^{\alpha_2}$.
  - **Simplified Bound under $1 \le k_2$ (`Papers.arxiv_2409_11713.theorem_fxd`)**: Proves equation `(16)` verbatim under the explicit normalization condition $1 \le k_2$.

### 2. Lemma 1: $C^1$ Regularity vs. Footnote 1

- **Compiled Location**: `CDC24_arXiv.tex`, Section 2.1, Lemma 1 (citing Haddad–Chellaboina 2008, Theorem 3.11) and Footnote 1.
- **Scope Detail**: Lemma 1 (`Papers.arxiv_2409_11713.lemma_exp`) formalizes Haddad–Chellaboina Theorem 3.11 under the stated hypothesis that $F$ is globally Lipschitz and continuously differentiable (`ContDiff ℝ 1 F`) with $F(0) = 0$. Footnote 1 remarks that $C^1$ regularity of $F$ can be relaxed to local Lipschitz continuity for non-smooth $F$; this non-$C^1$ converse is not needed downstream in Sections 3–4, since Theorems 1–2 explicitly take a quadratic Lyapunov certificate $(V, k_1, k_2, k_3)$ and Lemma 4 (`lemma_exst_uni_fin`, `lemma_exst_uni_fxd`) directly assumes global exponential stability (`IsGloballyExpStable F`) together with global Lipschitz continuity of $F$ without requiring `ContDiff ℝ 1 F`.

## Source & Attribution

- **Title**: From exponential to finite/fixed-time stability: Applications to optimization
- **Authors / Creators**: Ibrahim K. Ozaslan, Mihailo R. Jovanović
- **Copyright**: Copyright © 2024 the author(s)
- **Source Preprint**: `arXiv:2409.11713v1` — https://arxiv.org/abs/2409.11713
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer**: Provided without warranties (see `CC BY 4.0` §5 at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation Notice**: This repository directory contains an adapted work (AI-generated Lean 4 formalization) translating and formalizing the mathematical definitions, theorem statements, and proofs of the preprint into Lean 4.
- **Non-Endorsement**: No endorsement by the original authors or by Creative Commons is implied.

## Module Map

### Paper Modules (`Papers.arxiv_2409_11713`)

- [`Papers/arxiv_2409_11713/StabilityDefs.lean`](Papers/arxiv_2409_11713/StabilityDefs.lean): Section 2 stability definitions (`IsGloballyExpStable`, `IsQuadraticLyapunov`, `IsGloballyFiniteTimeStable`, `IsGloballyFixedTimeStable`), Lyapunov comparison lemmas (`lemma_exp`, `lemma_fin`, `lemma_fxd`), and non-vacuity/nonzero witnesses (`settlingTime_pos_witness`, `stabilityDefs_fin2_witness`).
- [`Papers/arxiv_2409_11713/NormalizedFlows.lean`](Papers/arxiv_2409_11713/NormalizedFlows.lean): Section 3 state-dependent scaling laws (`normalizedField`, `finScaling`, `HasLowerGrowthBound`, `fxdScaling`), finite- and fixed-time stabilization theorems (`theorem_fin`, `theorem_fxd_unsimplified`, `theorem_fxd`, `theorem_fxd_counterexample_small_k2`), Remark 2 (`grad_lower_of_lipschitzGrad_lyapunov`), existence/uniqueness of continuous trajectories (`lemma_exst_uni_fin`, `lemma_exst_uni_fxd`), and `Fin 2`/nonzero evaluation witnesses (`normalizedFlows_fin2_witness`).
- [`Papers/arxiv_2409_11713/OptimizationFlows.lean`](Papers/arxiv_2409_11713/OptimizationFlows.lean): Section 4 applications to primal–dual gradient flows: Corollary 1 (`cor_pal_fxd`), Corollary 2 (`cor_gen_lag_fxd`), Remark 5 (`remark_eq_ineq_constraints`), positive-orthant invariance of dual multipliers (`genLag_dual_orthant_invariant`), and non-vacuity witnesses (`optimizationFlows_fin2_witness`, `theorem_fxd_counterexample_small_k2_nonvacuous`).

### Reusable Library Modules (`PaperLib`)

- [`PaperLib/Analysis/ODE/ConverseQuadraticLyapunov.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/ConverseQuadraticLyapunov.lean): Finite-time Lyapunov comparison inequality (`ODE.eq_zero_of_finiteTime_deriv_le`, `ODE.finiteTime_lyapunov`) and converse quadratic Lyapunov theorem for globally Lipschitz $C^1$ exponentially stable vector fields (`ODE.exists_contDiff_quadraticLyapunov_of_expDecay`, `ODE.isExpStableOn_iff_exists_quadraticLyapunov`).
- [`PaperLib/Optimization/PrimalDual/AugmentedLagrangianFlow.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/PrimalDual/AugmentedLagrangianFlow.lean): Proximal and generalized augmented Lagrangian primal–dual vector fields (`Optimization.proxAugLagField`, `Optimization.genAugLagField`), global Lipschitz continuity, equilibrium existence and uniqueness, tilted quadratic Lyapunov exponential stability (`Optimization.proxAugLagField_quadraticLyapunov`, `Optimization.genAugLagField_quadraticLyapunov`), and dual nonnegativity (`Optimization.genAugLag_dual_nonneg_of_scaled_flow`).

## Correspondence to Paper Results

| Paper Reference | Description | Lean Declaration |
| --- | --- | --- |
| Sec. 2–2.1, eqs. `(2)`–`(4)` | Global exponential stability & quadratic Lyapunov bounds | `IsGloballyExpStable`, `IsQuadraticLyapunov` |
| Lemma 1 | Converse quadratic Lyapunov theorem | `lemma_exp` |
| Sec. 2.2, eqs. `(5)`–`(6)`, Lemma 2 | Global finite-time stability & settling-time bound | `IsGloballyFiniteTimeStable`, `lemma_fin` |
| Sec. 2.3, eqs. `(7)`–`(8)`, Lemma 3 | Global fixed-time stability & settling-time bound | `IsGloballyFixedTimeStable`, `lemma_fxd` |
| Sec. 3, eqs. `(9)`–`(13)` | Normalized dynamics, finite-time & fixed-time scaling | `normalizedField`, `finScaling`, `HasLowerGrowthBound`, `fxdScaling` |
| Theorem 1, eq. `(14)` | Global finite-time stabilization via $\sigma_{\mathrm{fin}}$ | `theorem_fin` |
| Theorem 2, eq. `(16)` | Global fixed-time stabilization via $\sigma_{\mathrm{fxd}}$ | `theorem_fxd_unsimplified`, `theorem_fxd`, `theorem_fxd_counterexample_small_k2` |
| Remark 2 | Lower growth bound from Lipschitz gradient | `grad_lower_of_lipschitzGrad_lyapunov` |
| Lemma 4 | Existence and uniqueness of continuous solutions | `lemma_exst_uni_fin`, `lemma_exst_uni_fxd` |
| Sec. 4.1, eqs. `(18)`–`(20)`, Corollary 1 | Fixed-time proximal augmented Lagrangian flow | `cor_pal_fxd` |
| Sec. 4.2, eqs. `(21)`–`(24)`, Corollary 2 | Fixed-time generalized augmented Lagrangian flow | `cor_gen_lag_fxd` |
| Remark 5 | Joint linear equality and inequality constraints | `remark_eq_ineq_constraints` |
| Sec. 4.2 (dual invariance) | Positive-orthant invariance of dual multipliers | `genLag_dual_orthant_invariant` |

## Scope

- All mathematical definitions, lemmas, theorems, corollaries, and substantive remarks (Remarks 2 and 5, plus Section 4.2 dual positive-orthant invariance) in Sections 1–4 of `arXiv:2409.11713v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms (see `## Formalization Notes` for the $1 \le k_2$ condition in Theorem 2 eq. `(16)` and the `ContDiff ℝ 1 F` hypothesis in Lemma 1; Remarks 1, 3, and 4 consist of background commentary and literature comparisons without separate formal claims).
- Section 5 consists solely of numerical simulations illustrating Corollaries 1 and 2 on total variation denoising and constrained quadratic programming examples and contains no formal mathematical claims.
