# Data-driven Discovery of Delay Differential Equations with Discrete Delays (`arXiv:2407.19640`)

## Source & Attribution

- **Title**: *Data-driven Discovery of Delay Differential Equations with Discrete Delays*
- **Author(s)**: Alessandro Pecile, Nicola Demo, Marco Tezzele, Gianluigi Rozza, and Dimitri Breda
- **Source**: https://arxiv.org/abs/2407.19640
- **Source Paper License**: CC0-1.0 (https://creativecommons.org/publicdomain/zero/1.0/)
- **Copyright**: Dedicated to the public domain under CC0-1.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

Formalization in Lean 4 of the mathematical theory and benchmark models from:

> Alessandro Pecile, Nicola Demo, Marco Tezzele, Gianluigi Rozza, and Dimitri Breda,
> *Data-driven Discovery of Delay Differential Equations with Discrete Delays*,
> `arXiv:2407.19640` (staged source dated `2024-07-28`, DOI `10.1016/j.cam.2024.116439`).

Source file: `main_with_bib.tex`.
Umbrella module: `Papers/arxiv-2407.19640.lean` (`Papers.arxiv_2407_19640`).

## Scope

All declarations are formally verified in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

- **Formalized in full**: the Banach history-space and discrete-delay RFDE framework (Section 2); global existence, uniqueness, equilibria, positivity/negativity properties, and bifurcation thresholds of the four benchmark equations (Examples 1–4 and Section 6.1–6.4); SINDy matrix vs. columnwise $\ell_1$-regularized regression, delayed polynomial library counts, uniform-grid linear interpolation error bounds, and Footnote 4 trigonometric collinearity (Section 3, Section 3.1, Footnote 1, Footnote 4); exponential quadratic (RBF) Gaussian process laws, strict positive definiteness with sharpness witnesses, noise-free GP posterior inference, and Expected Improvement acquisition properties (Section 4); candidate delay/parameter optimization, closed-loop BO exhaustion and early stopping, superfluous-delay embeddings, ordered-pair swap symmetry, Footnote 3 small-delay degeneracy and finite-difference collapse, reconstructed RFDE trajectory prediction, and end-to-end discovery witnesses (Section 1 Figure 1, Section 5, and Section 6).
- **Outside formal scope**: empirical numerical simulations (`dde23`, `pySINDy` STLS runs, `Emukit` average call counts, and CPU runtime measurements) reported in Section 6 are experimental software runs and are not proved as formal theorems, while the underlying differential equations, candidate library cardinalities, grid counts, and exact sparse representations are verified directly.

## Section-to-Module Mapping

| Paper Section | Module | Key Formalized Content |
|:--- |:--- |:--- |
| Section 2 | [`RetardedBanach.lean`](Papers/arxiv_2407_19640/RetardedBanach.lean) | History space $C([-\tau,0], \mathbb{R}^n)$, infinite dimensionality, `banachRetardedSemigroup`, `discreteDelayField`, global well-posedness, Grönwall continuous dependence |
| Section 2 (Examples 1–4) & Section 6.1–6.4, Footnote 4 | [`BenchmarkDDEs.lean`](Papers/arxiv_2407_19640/BenchmarkDDEs.lean) | Delay logistic equation ($1/e$ and $\pi/2$ regimes), delayed SIR system (constant total population and non-positivity), Mackey–Glass equation (Hill response, positivity, global well-posedness), multiple-delay equation, Footnote 4 $\cos(3t)$ collinearity |
| Section 3, Section 3.1 (Equations (9)–(12)), Footnote 1, Section 6 grids | [`SindyRegression.lean`](Papers/arxiv_2407_19640/SindyRegression.lean) | Snapshot/derivative/library matrices, `PolyExponent` cardinality $\binom{(k+1)n+d}{d}$, convex $\ell_1$ regression existence and $\lambda \to 0^+$ residual convergence, uniform-grid piecewise linear interpolation bounds, exact SINDy factorizations for all 4 benchmarks, ordered-pair counts (`171`, `820`, `1830`) |
| Section 4 (Equation (13)) | [`GaussianProcessOpt.lean`](Papers/arxiv_2407_19640/GaussianProcessOpt.lean) | Exponential quadratic (RBF) kernel, projective GP path law, `PosDef` Gram matrix theorem and sharpness counterexamples, noise-free posterior mean/covariance and conditional Gaussian distribution, MAP optimality, Expected Improvement closed form and positivity/vanishing theorems |
| Section 1 (Figure 1), Section 5 (Equation (14), Footnotes 2–3), Section 6 integration | [`DelayDiscovery.lean`](Papers/arxiv_2407_19640/DelayDiscovery.lean) | Frobenius matrix residual minimization, closed-loop GP Expected Improvement exhaustion (`boTrajectory_global_min`) and early stopping, multivariate superfluous-delay embedding (`multiDelay_embed_exact`), swap symmetry (`isMinOn_ordered_iff_distinct`), Footnote 3 $\tau = 0$ non-uniqueness and $\tau \to 0$ finite-difference collapse, reconstructed RFDE prediction (`sindyReconstructedRHS`, `sec6_logistic_reconstructed_prediction_eqOn`), end-to-end 1D logistic and 2D Mackey–Glass $(\tau, \alpha)$ BO witnesses |

## Verification

Build, linter, module-system, and axiom checks run against the umbrella target `Papers.arxiv_2407_19640` confirm zero `sorry`s, zero warnings, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

No mathematical discrepancies were identified in the compiled LaTeX source (`main_with_bib.tex`, staged `2024-07-28`, DOI `10.1016/j.cam.2024.116439`). Routine standing conventions (such as positive sampling instants $t_i > 0$, nonzero RBF hyperparameters $\sigma \ne 0$ and $\ell \ne 0$, uniform-grid assumptions for discrete shifts and linear interpolation, and non-negativity for the Mackey–Glass feedback denominator) are made explicit in the formalized theorem hypotheses.
