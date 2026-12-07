# Random Search with Resetting in Heterogeneous Environments

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical results in Luiz Menon Jr. and Celia Anteneodo, *Random search with resetting in heterogeneous environments* (`arXiv:2408.04726v1`). All formalized definitions and theorems live inside `namespace Papers.arxiv_2408_04726` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to compiled source lines in `MAIN.tex` (`arXiv:2408.04726v1`).

1. **Exponent sign in the semi-infinite no-reset Laplace survival probability (`MAIN.tex`, Section IV.B, line 611)**
   - **Printed statement**: The Laplace-transformed survival probability without resetting is written as
     $$\tilde{Q}_0(x_0, s) = \frac{1}{s}\left(1 - e^{\sqrt{s}\, y(x_0)}\right).$$
   - **Note**: Because survival probability decays with initial distance from the absorbing target at $x = 0$, the exponential carries a negative exponent $-\sqrt{s}\,y(x_0)$. With the printed positive sign $+\sqrt{s}\,y(x_0)$ (`paperNoResetLaplaceSurvival` in `Papers/arxiv_2408_04726/Asymptotics.lean`), $\tilde{Q}_0(x_0, s) < 0$ for all $s > 0$ and $y(x_0) > 0$, and substituting into the renewal quotient yields $\lim_{s \to 0^+} \tilde{Q}(1, s) = e^{-1} - 1 < 0$ for $D \equiv 1$, $r = 1$, $x_0 = x_r = 1$, whereas the true MFPT is $e^1 - 1 > 0$.
   - **Formalization**: Both the corrected formula `noResetLaplaceSurvival` (used to prove `tendsto_resetLaplaceSurvival_nhdsGT_zero`) and the compiling counterexample `paper_eq611_false_sign` are formalized in `Papers/arxiv_2408_04726/Asymptotics.lean`.

2. **Initial-position argument in the semi-infinite renewal relation (`MAIN.tex`, Section IV.B, line 607)**
   - **Printed statement**: The Laplace-transformed survival probability under stochastic resetting is written as
     $$\tilde{Q}(x_0, s) = \frac{\tilde{Q}_0(x_r, r + s)}{1 - r \tilde{Q}_0(x_r, r + s)}.$$
   - **Note**: In standard renewal theory for stochastic resetting from initial position $x_0$ to reset position $x_r$, the numerator records trajectories surviving without resetting from the initial position $x_0$, so it must be evaluated at $x_0$ rather than $x_r$:
     $$\tilde{Q}(x_0, s) = \frac{\tilde{Q}_0(x_0, r + s)}{1 - r \tilde{Q}_0(x_r, r + s)}.$$
     The printed expression coincides with the exact formula when $x_r = x_0$ (the main regime studied in the paper), but differs whenever $x_r \neq x_0$. For $D \equiv 1$, $r = 1$, $x_r = 1$, and $x_0 = 2$, the printed numerator gives limit $e^1 - 1$, whereas the true semi-infinite MFPT from $x_0 = 2$ is $e^1 - e^{-1}$.
   - **Formalization**: The corrected renewal relation `resetLaplaceSurvival` (`tendsto_resetLaplaceSurvival_nhdsGT_zero`) and the compiling counterexample `paper_eq607_distinct_x0_xr` are formalized in `Papers/arxiv_2408_04726/Asymptotics.lean`.

## Source & Attribution

- **Title**: *Random search with resetting in heterogeneous environments*
- **Author(s)**: Luiz Menon, Celia Anteneodo
- **Copyright**: Copyright © 2024 Luiz Menon, Celia Anteneodo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.04726 (`arXiv:2408.04726v1`); DOI: https://doi.org/10.1103/PhysRevE.110.054111; arXiv cond-mat.stat-mech (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the analytical differential-equation, special-function, asymptotic, and renewal-theory results of `arXiv:2408.04726v1` under standard Lean axioms:

- **Backward Fokker–Planck MFPT boundary value problems and uniqueness**: the spatial operator $D(x)^{A/2}\partial_x[D(x)^{1-A/2}\partial_x T(x)]$, absorbing–reflecting and two-absorbing boundary value problems on $[0, L]$, transformation under the Lamperti travel-time coordinate $y(x) = \int_0^x D(u)^{-1/2}\,du$, and maximum-principle uniqueness for $r > 0$.
- **Arbitrary diffusivity in the Stratonovich interpretation ($A = 1$)**: closed-form MFPT $T(x_0)$ in terms of $y(x)$, verification and uniqueness as the BVP solution, specialization to constant diffusivity, zero-mean property of oscillatory cosine profiles $D(x) = D_0 + d\cos(k\pi x/L)$, and strict Jensen lower bound $L/\sqrt{D_0} < y(L)$ showing that non-constant profiles with mean $D_0$ strictly increase the Stratonovich MFPT at $x_0 = x_r = L$.
- **Exact solutions for linear diffusivity profiles**: Bessel-function solution $T(x_0)$ for $D(x) = D_0 + \alpha(x - L/2)$ with reflecting boundary at $L$ and arbitrary noise prescription $A \ge 0$, BVP verification and uniqueness, Stratonovich specialization ($A = 1$), punctured homogeneous limit $\alpha \to 0$, and right-boundary duality $(\alpha, A) \leftrightarrow (-\alpha, 2 - A)$ for arbitrary $A \in \mathbb{R}$.
- **Two absorbing boundaries ($x = 0$ and $x = L$)**: exact modified-Bessel Wronskian solution for linear diffusivity, nonvanishing of the determinant denominator, space-inversion symmetry $(\alpha, x_r, x_0) \leftrightarrow (-\alpha, L - x_r, L - x_0)$, BVP verification and uniqueness, Stratonovich reduction, homogeneous solution for arbitrary $A$, and punctured homogeneous limit $\alpha \to 0$.
- **Asymptotic approximations and semi-infinite limit ($L \to \infty$)**: first-order large-$r$ WKB approximation, boundary conditions, Stratonovich exactness, exact spatial operator residual, small-$r$ perturbation series and Green's function recursion, homogeneous optimality threshold $x_0 / L < 1 - 1/\sqrt{5}$, semi-infinite limit $L \to \infty$, and Laplace-domain renewal relation for $A = 1$.

Numerical Monte Carlo trajectory simulations and figure plots in the source article are empirical visualizations of these analytical formulas and are outside the scope of theorem formalization.

## Module Map

- `Papers/arxiv_2408_04726/Defs.lean`: backward MFPT operator, boundary value problem predicates, Lamperti travel-time coordinate, linear and cosine diffusivity profiles, modified Bessel auxiliary kernels, and spatial operator coordinate transformation.
- `Papers/arxiv_2408_04726/Uniqueness.lean`: maximum-principle uniqueness theorems for reflecting and two-absorbing MFPT boundary value problems on $[0, L]$.
- `Papers/arxiv_2408_04726/Stratonovich.lean`: closed-form Stratonovich ($A = 1$) MFPT for arbitrary positive diffusivity, BVP verification and uniqueness, constant-diffusivity reduction, and Jensen comparison inequalities.
- `Papers/arxiv_2408_04726/LinearProfile.lean`: exact linear-profile reflecting MFPT in terms of modified Bessel functions, BVP verification and uniqueness, $A = 1$ reduction, $\alpha \to 0$ homogeneous limit, and right-boundary reflection symmetry.
- `Papers/arxiv_2408_04726/TwoAbsorbing.lean`: exact linear and homogeneous MFPT formulas for two absorbing boundaries, BVP verification and uniqueness, space-inversion symmetry, $A = 1$ reduction, and $\alpha \to 0$ limit.
- `Papers/arxiv_2408_04726/Asymptotics.lean`: large-$r$ WKB approximation, small-$r$ perturbation hierarchy, homogeneous threshold $1 - 1/\sqrt{5}$, semi-infinite $L \to \infty$ limit, renewal relation, and counterexamples to two printed sign/argument discrepancies.
