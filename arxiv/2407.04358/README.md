# Formalization of `arXiv:2407.04358v1`: An Adaptive Stochastic Gradient Method with Non-negative Gauss-Newton Stepsizes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, and convergence theorems in Antonio Orvieto and Lin Xiao, *An Adaptive Stochastic Gradient Method with Non-negative Gauss-Newton Stepsizes* (`arXiv:2407.04358v1`, submitted 2024-07-05), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

Read against `main.tex` (`arXiv:2407.04358v1`, submitted 2024-07-05).

1. **Unscaled harmonic-sum bound in the proof of annealed convex NGN (`\label{thm:stoc_cvx_dec}`, `main.tex:1331–1334`)**:
   - *Source text*: In the proof of Theorem `\label{thm:stoc_cvx_dec}`, the `K`-th harmonic number is bounded by $H_K := \sum_{k=0}^{K-1} \frac{1}{k+1} \le \ln(K + 1)$.
   - *Counterexample*: Because $\ln\bigl(\frac{k+2}{k+1}\bigr) < \frac{1}{k+1}$ for every integer $k \ge 0$, telescoping yields $\ln(K + 1) < H_K$ strictly for every $K \ge 1$. Formalized in `log_succ_lt_harmonic_sum` in `Papers/arxiv_2407_04358/WitnessesAndErrata.lean`.
   - *Resolution*: The statement of Theorem `\label{thm:stoc_cvx_dec}` with the exact published constants $C_1$ and $C_2$ holds unmodified. Replacing the fixed-$\sigma$ step bound $T_1(\sigma_k^2) \le 6 L \sigma_k^2$ by the tighter bound $4 L \sigma_k^2$ (`ngn_one_step_convex_annealed_pointwise` in `Papers/arxiv_2407_04358/PreliminaryLemmas.lean`) together with the valid bound $H_K \le \frac{3}{2}\ln(K + 1)$ for all $K \ge 2$ (`harmonic_sum_le_three_halves_log`) preserves the exact constants $4 \cdot \frac{3}{2} = 6$ and $\frac{2}{3} \cdot \frac{3}{2} = 1 \le 2$ (`ngn_stoch_convex_annealed_rate` and `ngn_stoch_convex_annealed_rate_trajectory` in `Papers/arxiv_2407_04358/NonconvexAndAnnealed.lean`).

2. **Extremum direction for $\eta_\sigma$ in the remark after convex NGN (`\label{thm:stoc_cvx}`, `main.tex:865`)**:
   - *Source text*: In the first bullet under "Comment on the rate" following `\label{thm:stoc_cvx}`, the text writes that $\min_\sigma \eta_\sigma$ is achieved at $\sigma = 1 / (2 L)$, where $\eta_\sigma = \frac{2\sigma}{(1 + 2\sigma L)^2}$.
   - *Counterexample*: Because $\eta_\sigma$ appears in the denominator of the leading optimization-error term $\frac{\mathbf{E}\|x^0 - x^*\|^2}{\eta_\sigma K}$, $\sigma = \frac{1}{2L}$ **maximizes** $\eta_\sigma$ over $(0, \infty)$ (attaining $\frac{1}{4L}$, which minimizes the rate coefficient $1/\eta_\sigma$), and does not minimize $\eta_\sigma$ (for instance $\eta_{1/L} = \frac{2}{9L} < \frac{1}{4L} = \eta_{1/(2L)}$). Formalized for every $L > 0$ in `isMaxOn_ngnEta_and_not_isMinOn` in `Papers/arxiv_2407_04358/WitnessesAndErrata.lean`, alongside `ngnEta_le_one_div_four_mul` and `ngnEta_eq_one_div_four_mul_iff` in `Papers/arxiv_2407_04358/ConvexConvergence.lean`.

## Source & Attribution

- **Title**: *An Adaptive Stochastic Gradient Method with Non-negative Gauss-Newton Stepsizes*
- **Author(s)**: Antonio Orvieto, Lin Xiao
- **Copyright**: Copyright © 2024 Antonio Orvieto, Lin Xiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.04358 (`arXiv:2407.04358v1`, submitted 2024-07-05); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

All formal mathematical derivations, definitions, intermediate lemmas, and convergence theorems from Sections 2, 3, and 4 of `main.tex` are formalized on canonical shared inner-product, smoothness, Polyak-stepsize, finite-sum, Sherman–Morrison, and probability carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Section 2 (Deterministic NGN)**: Non-negative Gauss–Newton surrogate `ngnApprox`, GD surrogate `gdApprox`, Sherman–Morrison and coordinate-free normal-equation derivations, unique global optimality, stepsize interval bounds `ngnStepsize ∈ [σ / (1 + σ L), σ]`, harmonic-mean representation with the `f^*`-agnostic Polyak stepsize, `σ → ∞` and `σ → 0⁺` limits, and 1D quadratic stability versus divergence of constant-step GD and `APS_max`.
- **Section 3 (Generalized Gauss–Newton Perspective)**: First-order chain rule and second-order Hessian decomposition for composite objectives `f(x) = h(c(x))`, GGN quadratic model optimality, and exact specializations to quadratic (`h(c) = c²`), monomial (`h(c) = (α / p) c^p`), and negative-logarithm (`h(y) = -log y`) losses.
- **Section 4 (Stochastic Setting)**: Trajectory-level and pointwise fundamental equalities and inequalities (constant and annealed `σ_k`), `γ = ρ + ε` stepsize decomposition, interpolation and position gaps (`Δ_int`, `Δ_pos`), i.i.d. uniform index-sampling measure and step-wise expectation reduction, `O(1/K) + O(σ)` convex and linear-to-`O(σ)` strongly convex NGN convergence rates, `SPS_max` comparison rates and `O(1)` bias lower bounds, `O(1/(σ K)) + O(σ L Δ_noise²)` non-convex convergence rate, `O(ln(K + 1) / (√K - 1))` annealed regularization rate with the exact published constants `C₁` and `C₂`, and two-dimensional Euclidean witnesses across all gap, variance, non-convex, and warmup regimes.
- **Excluded Empirical Content**: Numerical experiments, plots, and empirical benchmark comparisons (Section 2.3 LIBSVM experiments, Section 4.2.2 linear-regression/Olivetti plots, Section 4.4 SVHN/CIFAR-10/ImageNet training runs, and qualitative summary Table 1) are non-theorem experimental evaluations and are outside formal proof scope.

Two minor mathematical statement discrepancies encountered in the source preprint are documented and repaired in `## Formalization Notes`, with machine-checked counterexamples in [`WitnessesAndErrata.lean`](Papers/arxiv_2407_04358/WitnessesAndErrata.lean).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`../arxiv-2407.04358.lean`](Papers/arxiv_2407_04358/) | Root export importing all modules of the formalization |
| [`Deterministic.lean`](Papers/arxiv_2407_04358/Deterministic.lean) | NGN/GD quadratic surrogates, Sherman–Morrison derivation, stepsize range, Polyak interpolation, 1D quadratic bounds |
| [`GeneralizedGaussNewton.lean`](Papers/arxiv_2407_04358/GeneralizedGaussNewton.lean) | Composite gradient/Hessian decomposition, GGN surrogate optimality, quadratic/monomial/neg-log specializations |
| [`PreliminaryLemmas.lean`](Papers/arxiv_2407_04358/PreliminaryLemmas.lean) | Pointwise fundamental equalities/inequalities, `δ`-analysis, `γ = ρ + ε` decomposition, repaired annealed and SPS bounds |
| [`StochasticModel.lean`](Papers/arxiv_2407_04358/StochasticModel.lean) | Finite-sum gaps, strong convexity characterization, gradient variance, i.i.d. uniform trajectory measure, moment propagation |
| [`ConvexConvergence.lean`](Papers/arxiv_2407_04358/ConvexConvergence.lean) | Fixed-`σ` convex and strongly convex NGN rates and `SPS_max` comparison theorems |
| [`NonconvexAndAnnealed.lean`](Papers/arxiv_2407_04358/NonconvexAndAnnealed.lean) | Non-convex stochastic NGN rate and annealed `σ_k = σ₀ / √(k + 1)` convex/non-convex rates |
| [`WitnessesAndErrata.lean`](Papers/arxiv_2407_04358/WitnessesAndErrata.lean) | Square-root chain rule, Euclidean gap/non-convex/warmup witnesses, and discrepancy counterexamples |
