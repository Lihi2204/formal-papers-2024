# Classical Exponential Bounds for $p$-Generalized Circular and Hyperbolic Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yogesh J. Bagul** and **Bharti O. Fande**, *"Classical exponential bounds for p-generalized circular and hyperbolic functions"*, `arXiv:2403.09649v1` (*Honam Mathematical Journal*, 47(1), 2025, 34–43).

## Formalization Notes

Source inspected: `Exponential_bounds_for_p-generalized_circular_and_hyperbolic_functions.tex` (`arXiv:2403.09649v1`).

### 1. Section 2 — Right-Endpoint Differentiability of $\cos_p$ at $\pi_p / 2$ (`Exponential_bounds_for_p-generalized_circular_and_hyperbolic_functions.tex`, line 89, `arXiv:2403.09649v1`)

- **Compiled statement**: Line 89 states
  $$\frac{d(\cos_p x)}{dx} = -\cos_p^{2-p} x \sin_p^{p-1} x, \quad x \in [0, \pi_p / 2].$$
- **Note**: For every $p > 1$, the derivative formula holds throughout $[0, \pi_p / 2)$ (and more generally on $(-\pi_p / 2, \pi_p / 2)$ with the signed power of $\sin_p$), and at the right endpoint $x = \pi_p / 2$ it holds when $1 < p \le 2$. When $p > 2$, however, $2 - p < 0$ while $\cos_p(\pi_p / 2) = 0$ and $\sin_p(\pi_p / 2) = 1$, so $\cos_p'(x) \to -\infty$ as $x \to (\pi_p / 2)^-$ and $\cos_p$ is not differentiable at $\pi_p / 2$. (None of the subsequent lemmas or theorems differentiate $\cos_p$ at $\pi_p / 2$.)
- **Lean disproof & amended statements**:
  - Endpoint non-differentiability for $p > 2$: `Papers.arxiv_2403_09649.not_differentiableAt_cosP_piP_div_two` (`Papers/arxiv_2403_09649/Preliminaries.lean`).
  - Derivative on $[0, \pi_p / 2)$ for all $p > 1$ and at $\pi_p / 2$ for $1 < p \le 2$: `Papers.arxiv_2403_09649.hasDerivAt_cosP_of_mem_Ico` and `Papers.arxiv_2403_09649.hasDerivAt_cosP_piP_div_two_of_le_two` (`Papers/arxiv_2403_09649/Preliminaries.lean`).

### 2. Theorem 3.2 — Interval Variable Typo and $p = 1$ Boundary (`Exponential_bounds_for_p-generalized_circular_and_hyperbolic_functions.tex`, lines 182–198, `arXiv:2403.09649v1`)

- **Compiled statement**: Line 183 states: *"Let $p \geq 1$ and $a \in (0, a)$, where $a < \frac{\pi_p}{2}$. Then the inequalities $e^{\alpha_1 x^p} < \cos_p x < e^{\beta_1 x^p}$ hold with the best possible constants $\alpha_1 = \frac{\ln(\cos_p a)}{a^p}$ and $\beta_1 = -\frac{1}{p}$."*
- **Note**:
  1. Writing $a \in (0, a)$ is a typographical slip for $x \in (0, a)$ (with $0 < a < \pi_p / 2$), as used in line 190 of the proof (`x \in (0, a)`) and in the $p = 2$ specialization (3.5) on line 224 (`x \in (0, a), a < \pi / 2`).
  2. Sections 1 and 2 define $\pi_p = \frac{2\pi}{p \sin(\pi / p)}$, $\arcsin_p$, $\sin_p$, and $\cos_p$ under the standing condition $1 < p < \infty$ (lines 79 and 85), and Lemma 2.2 invoked in line 195 assumes $p > 1$. As $p \to 1^+$, $\sin(\pi / p) \to 0^+$ so $\pi_p / 2 \to +\infty$; furthermore, on $[0, 1)$ the $p = 1$ integral $\int_0^y (1 - t)^{-1}\,dt = -\ln(1 - y)$ inverts to $\sin_1(x) = 1 - e^{-x}$ on $[0, \infty)$ with derivative $\cos_1(x) = e^{-x}$, for which $\alpha_1 = \frac{\ln(e^{-a})}{a^1} = -1 = -\frac{1}{1} = \beta_1$ and $e^{\alpha_1 x} = e^{-x} = e^{\beta_1 x}$ for all $a > 0$ and $x \in (0, a)$ (because the exponent $p - 1$ in $-\frac{1}{p}(\tan_p x / x)^{p-1}$ on line 194 vanishes at $p = 1$, making the derivative ratio constant rather than strictly decreasing).
- **Lean boundary verification & amended statements**:
  - Divergence $\lim_{p \to 1^+} \pi_p / 2 = +\infty$ and equality collapse in the $p = 1$ limiting model: `Papers.arxiv_2403_09649.tendsto_piP_div_two_nhdsGT_one` and `Papers.arxiv_2403_09649.cosOne_limiting_exp_bounds_eq` (`Papers/arxiv_2403_09649/CircularBounds.lean`).
  - Sharp strict bounds and best-possible-constant optimality for all $p > 1$: `Papers.arxiv_2403_09649.cosP_exp_bounds` and `Papers.arxiv_2403_09649.cosP_best_exp_bounds` (`Papers/arxiv_2403_09649/CircularBounds.lean`).

### 3. Theorem 3.5 — Equality Collapse at $p = 1$ (`Exponential_bounds_for_p-generalized_circular_and_hyperbolic_functions.tex`, lines 253–269, `arXiv:2403.09649v1`)

- **Compiled statement**: Lines 254–258 state that the strict double inequality
  $$e^{\lambda_1 x^p} < \cosh_p x < e^{\eta_1 x^p}$$
  holds for $p \ge 1$ and $x \in (0, d)$ ($d > 0$) with best possible constants $\lambda_1 = \frac{\ln(\cosh_p d)}{d^p}$ and $\eta_1 = \frac{1}{p}$.
- **Note**: The generalized hyperbolic functions $\mathrm{arcsinh}_p$, $\sinh_p$, and $\cosh_p$ (lines 104–111) are smooth and well-defined for all $p > 0$. At $p = 1$, however, $\mathrm{arcsinh}_1(y) = \int_0^y (1 + t)^{-1}\,dt = \ln(1 + y)$ for $y \ge 0$, so $\sinh_1(x) = e^x - 1$ and $\cosh_1(x) = e^x$ for $x \ge 0$. Consequently, for every $d > 0$ and $x \in (0, d)$, $\lambda_1 = \frac{\ln(e^d)}{d^1} = 1 = \frac{1}{1} = \eta_1$ and
  $$e^{\lambda_1 x^1} = \cosh_1 x = e^{\eta_1 x^1} = e^x,$$
  so both strict inequalities in (3.8) become equalities at $p = 1$ (since the derivative ratio $\frac{1}{p}(\tanh_p x / x)^{p-1}$ in line 265 has exponent $p - 1 = 0$ and is constant at $p = 1$).
- **Lean counterexample & amended statements**:
  - Explicit $p = 1$ equality and concrete counterexample ($p = 1, d = 2, x = 1 \in (0, 2)$): `Papers.arxiv_2403_09649.coshP_one_exp_bounds_eq` and `Papers.arxiv_2403_09649.coshP_exp_bounds_counterexample_p_eq_one` (`Papers/arxiv_2403_09649/HyperbolicBounds.lean`).
  - Sharp strict bounds and best-possible-constant optimality for all $p > 1$: `Papers.arxiv_2403_09649.coshP_exp_bounds` and `Papers.arxiv_2403_09649.coshP_best_exp_bounds` (`Papers/arxiv_2403_09649/HyperbolicBounds.lean`).
  - Non-strict inequality $e^{\lambda_1 x^p} \le \cosh_p x \le e^{\eta_1 x^p}$ valid for all $p \ge 1$: `Papers.arxiv_2403_09649.coshP_exp_bounds_le` (`Papers/arxiv_2403_09649/HyperbolicBounds.lean`).

## Source & Attribution

- **Title**: *Classical exponential bounds for p-generalized circular and hyperbolic functions*
- **Author(s)**: Yogesh J. Bagul, Bharti O. Fande
- **Copyright**: Copyright © 2023 Yogesh J. Bagul, Bharti O. Fande (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09649 (`arXiv:2403.09649v1`); DOI: https://doi.org/10.5831/hmj.2025.47.1.34; Honam Math. J., 47(1), 2025, 34-43
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, preliminary calculus identity, monotonicity lemma, main exponential bound (together with best-possible-constant optimality), corollary, and classical $p = 2$ specialization in `arXiv:2403.09649v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external axioms:

- **Generalized circular and hyperbolic functions**: Building on the generalized half-period $\pi_p = \frac{2\pi}{p \sin(\pi / p)}$ (`Real.piP`) and the $p$-generalized sine and cosine (`Real.arcsinP`, `Real.sinP`, `Real.cosP`), this formalization defines the generalized circular functions $\tan_p$, $\sec_p$ and the generalized hyperbolic functions $\mathrm{arcsinh}_p$, $\sinh_p$, $\cosh_p$, $\tanh_p$, $\mathrm{sech}_p$, establishing their integral representations, inverse laws, generalized Pythagorean identities, derivatives, origin limits, and $p = 2$ reductions to classical trigonometric and hyperbolic functions.
- **Monotonicity rules and auxiliary quotients**: Formalizes the Anderson–Vamanamurthy–Vuorinen monotone l'Hôpital rule (Lemma 2.1) for both left- and right-endpoint chord quotients in weak and strict increasing/decreasing forms, strict decreasing monotonicity of $x / \tan_p x$ on $(0, \pi_p / 2)$ for $p > 1$ (Lemma 2.2), and strict increasing monotonicity of $x / \tanh_p x$ on $(0, \infty)$ (as well as its continuous extension at $0$ on $[0, \infty)$) for $p > 1$ (Lemma 2.3).
- **Sharp exponential bounds**: Establishes the strict two-sided exponential inequalities and `IsGreatest`/`IsLeast` optimality of the constants for $\frac{\sin_p x}{x}$ on $(0, \pi_p / 2)$ ($p \ge 2$, Theorem 3.1), $\cos_p x$ on $(0, a)$ with $0 < a < \pi_p / 2$ ($p > 1$, Theorem 3.2), $\frac{x}{\tan_p x}$ on $(0, b)$ with $0 < b < \pi_p / 2$ ($p \ge 2$, Theorem 3.3), $\frac{x}{\sinh_p x}$ on $(0, c)$ ($p \ge 2$, Theorem 3.4), $\cosh_p x$ on $(0, d)$ ($p > 1$ strict and $p \ge 1$ non-strict, Theorem 3.5), $\frac{\tanh_p x}{x}$ on $(0, m)$ ($p \ge 2$, Theorem 3.6), the comparison $\frac{x}{\tan_p x} < \frac{\tanh_p x}{x}$ on $(0, b)$ and $(0, \pi_p / 2)$ ($p \ge 2$, Corollary 3.7), and all six classical $p = 2$ inequalities (Equations 3.4–3.6 and 3.11–3.13).
- **Boundary notes (`## Formalization Notes`)**: Documents three boundary/typographical details in `arXiv:2403.09649v1` with Lean proofs: right-endpoint non-differentiability of $\cos_p$ at $\pi_p / 2$ when $p > 2$ (Section 2, line 89); the typographical slip $a \in (0, a)$ for $x \in (0, a)$ and the $p = 1$ boundary in Theorem 3.2; and the equality collapse $\cosh_1 x = e^x$ at $p = 1$ in Theorem 3.5.

## Module Structure

| Paper section | Lean module | Contents |
|:--- |:--- |:--- |
| Sections 1 & 2 | `Papers/arxiv_2403_09649/Preliminaries.lean` | Circular and hyperbolic $p$-functions (`tanP`, `secP`, `arcsinhP`, `sinhP`, `coshP`, `tanhP`, `sechP`), calculus and Pythagorean identities, classical $p = 2$ and $p = 1$ specializations, Lemma 2.1 (monotone l'Hôpital rule), Lemma 2.2 ($x / \tan_p x$), Lemma 2.3 ($x / \tanh_p x$), and best-possible-constant optimality criteria |
| Section 3 (circular) | `Papers/arxiv_2403_09649/CircularBounds.lean` | Theorems 3.1, 3.2, and 3.3 (`sinP_div_self_exp_bounds`, `cosP_exp_bounds`, `div_tanP_exp_bounds` and best-constant theorems), classical $p = 2$ specializations (Equations 3.4–3.6), and $p \to 1^+$ boundary analysis |
| Section 3 (hyperbolic) | `Papers/arxiv_2403_09649/HyperbolicBounds.lean` | Theorems 3.4, 3.5, and 3.6 (`div_sinhP_exp_bounds`, `coshP_exp_bounds`, `tanhP_div_self_exp_bounds` and best-constant theorems), non-strict $p \ge 1$ bound and $p = 1$ equality counterexample for $\cosh_p$, and classical $p = 2$ specializations (Equations 3.11–3.13) |
| Section 3 (comparison) | `Papers/arxiv_2403_09649/Comparison.lean` | Corollary 3.7 and full-interval inequality $\frac{x}{\tan_p x} < \frac{\tanh_p x}{x}$ on $(0, \pi_p / 2)$ (Equation 3.10), classical $p = 2$ specialization, and joint non-classical benchmark verification at $p = 5 / 2$ |
| Umbrella | `Papers/arxiv_2403_09649.lean` | Top-level re-export and complete source-to-Lean correspondence |
