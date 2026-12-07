# Forward-Euler Time-Discretization for Wasserstein Gradient Flows Can Be Wrong

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yewei Xu and Qin Li, *"Forward-Euler time-discretization for Wasserstein gradient flows can be wrong"* (`arXiv:2406.08209v1`, June 2024).

## Formalization Notes

The notes below record two minor formula discrepancies identified in `main.tex` (`arXiv:2406.08209v1`, Yewei Xu and Qin Li, *"Forward-Euler time-discretization for Wasserstein gradient flows can be wrong"*) during formalization, along with the normalized expressions used in the Lean development and formal counterexample theorems.

### 1. Gaussian Normalization Constant (`main.tex`, Section 3.1 line 169 & Section 3.2 line 251)

- **Source statement**: In Example 1 (`line 169`) and Example 2 (`line 251`), the standard Gaussian potential on `ℝ` is written with normalizing constant $\ln(2\sqrt{\pi})$:
  $$V(x) = \frac{x^2}{2} + \ln(2\sqrt{\pi}), \qquad U(x) = \frac{x^2}{2} + \ln(2\sqrt{\pi}).$$
- **Note**: Because $\int_{\mathbb{R}} \exp(-x^2/2)\,dx = \sqrt{2\pi}$ rather than $2\sqrt{\pi}$, the function $\exp(-(x^2/2 + \ln(2\sqrt{\pi})))$ integrates to $1/\sqrt{2} \neq 1$ and is not a probability density (later in `line 295`, the proof of Theorem 1 uses the normalized Gaussian density $\frac{1}{\sqrt{2\pi}}\exp(-x^2/2)$).
- **Lean counterexample & resolution**:
  - Counterexample: `Papers.arxiv_2406_08209.example2_erratum_gaussian_norm_integral` (`Papers/arxiv_2406_08209/Example2LowerBound.lean`) proves
    $$\int_{\mathbb{R}} \exp\!\left(-\left(\frac{x^2}{2} + \ln(2\sqrt{\pi})\right)\right) dx = \frac{1}{\sqrt{2}} \neq 1.$$
  - Resolution: `example1InitPotential` (`Papers/arxiv_2406_08209/Example1Cubic.lean`) and `example2TargetPotential` (`Papers/arxiv_2406_08209/Example2Iterate.lean`) use the normalized constant $\ln(\sqrt{2\pi})$, under which `gibbsMeasure example2TargetPotential = ProbabilityTheory.gaussianReal 0 1` (`gibbsMeasure_example2TargetPotential_eq_gaussianReal`).

### 2. Integrand in the Definition of $D_0$ (`main.tex`, Section 3.2 line 265)

- **Source statement**: Equation `\eqref{eqn:def_d0_reg}` (`line 265`) writes the normalizing constant $D_0$ for $p_0(x) = \frac{1}{D_0}\exp(-V_0(x))$ as
  $$D_0 = \int_{\mathbb{R}} V_0(x)\,dx = \sqrt{2\pi}\,\mathrm{Erf}\!\left(\frac{1}{\sqrt{2}}\right) + \frac{2}{\sqrt{e}}.$$
- **Note**: Since $V_0(x) = |x| - \frac{1}{2}$ for $|x| \ge 1$ and $V_0(x) = \frac{x^2}{2} \ge 0$ for $|x| < 1$, $V_0$ is not Lebesgue integrable on $\mathbb{R}$; the normalizing integral for $p_0(x) = \frac{1}{D_0}\exp(-V_0(x))$ has integrand $\exp(-V_0(x))$.
- **Lean counterexample & resolution**:
  - Counterexample: `Papers.arxiv_2406_08209.example2_erratum_initPotential_not_integrable` (`Papers/arxiv_2406_08209/Example2LowerBound.lean`) proves `¬ Integrable example2InitPotential volume`.
  - Resolution: `example2NormalizingConst` (`Papers/arxiv_2406_08209/Example2Iterate.lean`) is defined as $\sqrt{2\pi}\,\mathrm{erf}(1/\sqrt{2}) + 2/\sqrt{e}$, and `integral_exp_neg_example2InitPotential` proves $\int_{\mathbb{R}} \exp(-V_0(x))\,dx = D_0$.

## Source & Attribution

- **Title**: *Forward-Euler time-discretization for Wasserstein gradient flows can be wrong*
- **Author(s)**: Yewei Xu, Qin Li
- **Copyright**: Copyright © 2024 Yewei Xu, Qin Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.08209 (`arXiv:2406.08209v1`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This development formalizes all mathematical definitions, propositions, and theorems from `main.tex` (`arXiv:2406.08209v1`) inside `namespace Papers.arxiv_2406_08209`, verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **KL Wasserstein gradient flow & Forward-Euler pushforward** (`ForwardEuler.lean`): defines the Gibbs reference measure `gibbsMeasure U = volume.tilted (-U)` and relative entropy functional `klEnergy U : TauCeti.WassersteinSpace 2 E → EReal`, establishes single-branch and multi-branch 1D Lebesgue density pushforward formulas (`map_withDensity_of_measurableEquiv_1d`, `map_withDensity_eq_of_branches_1d`), and proves the weak-derivative regularity bridge (`hasWeakLineDerivOn_of_descendingSlope_klEnergy_lt_top`, `descendingSlope_klEnergy_eq_top_of_not_hasWeakLineDerivOn`, `wassersteinSubdifferential_klEnergy_eq_empty_of_not_hasWeakLineDerivOn`) showing that failure of local weak differentiability forces infinite descending slope (`|∂F|(ρ) = ⊤`) and empty Wasserstein subdifferential.
- **Example 1 — Non-injectivity blow-up** (`Example1Cubic.lean`): formalizes Section 3.1 (`Proposition 1` and `Table 1`). For `U(x) = x^2/2 + x^4/4 + C_0` and standard Gaussian `ρ_0`, for every step size `h > 0`, the Forward-Euler map `T(x) = x - h x^3` folds three intervals onto `(-y_*, y_*)` with `y_* = (2/3)√(1/(3h))`, producing a one-step density `p_1` that blows up as `y ↑ y_*` and fails to admit a weak derivative (`example1_proposition1`).
- **Example 2 — Derivative consumption & persistent KL gap** (`Example2Iterate.lean`, `Example2LowerBound.lean`): formalizes Section 3.2 (`Proposition 2` and `Theorem 1`). For `U(x) = x^2/2 + log(√(2π))` and the piecewise-quadratic/linear initial potential `V_0`, `klEnergy` is `1`-geodesically convex along Wasserstein geodesics with unique minimizer `N(0, 1)`; for every step-size sequence `h_k ∈ (0, 1)`, the Forward-Euler iterates `ρ_k` retain the exact piecewise density formula (`example2IterMeasure_eq_withDensity`), jump-discontinuous at `±1` (`example2_proposition2`), and satisfy `F(ρ_k) > 0.019` for all `k : ℕ` via Pinsker's inequality (`example2_theorem1`).
- **Generic loss of two derivatives** (`GenericRegularity.lean`): formalizes Section 3.3 (`Proposition 3`). On `EuclideanSpace ℝ (Fin d)`, for smooth `U` with `Hess U ≤ M I`, `V_0 ∈ C^{m+2}` with `-M_0 I ≤ Hess V_0`, and `h_0 ∈ (0, 1/(M + M_0))`, the Forward-Euler map `T_0` is a global `C^{m+1}` diffeomorphism whose inverse pushes `exp(-V_0)` forward to `exp(-V_1)` with `V_1 ∈ C^m` (`forwardEulerPushforwardPotential_contDiff`), losing two orders of regularity (illustrated sharply by `sharpPotential₀`, a `C^2` potential whose one-step pushforward potential is not differentiable at `0`).

## Module Map

| Module | Source section | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2406_08209.lean` | Umbrella export | Re-exports all five modules below |
| `Papers/arxiv_2406_08209/ForwardEuler.lean` | Sections 2 & 3 | `gibbsMeasure`, `klEnergy`, `klVelocity`, `forwardEulerStepMap`, `forwardEulerPushforward`, `map_withDensity_eq_of_branches_1d`, `descendingSlope_klEnergy_eq_top_of_not_hasWeakLineDerivOn`, `wassersteinSubdifferential_klEnergy_eq_empty_of_not_hasWeakLineDerivOn` |
| `Papers/arxiv_2406_08209/Example1Cubic.lean` | Section 3.1 (`Prop. 1`, `Table 1`) | `example1TargetPotential`, `example1InitPotential`, `example1StepDensity`, `example1Step_measure_eq_withDensity`, `example1StepDensity_tendsto_atTop_nhdsLT`, `example1_proposition1` |
| `Papers/arxiv_2406_08209/Example2Iterate.lean` | Section 3.2 (`Prop. 2`) | `example2TargetPotential`, `example2InitPotential`, `example2NormalizingConst`, `example2_klEnergy_geodesicallyConvex`, `example2IterDensity`, `example2IterMeasure_eq_withDensity`, `example2_proposition2` |
| `Papers/arxiv_2406_08209/Example2LowerBound.lean` | Section 3.2 (`Theorem 1`) | `erf_one_div_sqrt_two_gt`, `example2LowerBound_const_gt`, `klDiv_example2IterMeasure_ge_const`, `example2_theorem1`, `example2_erratum_gaussian_norm_integral`, `example2_erratum_initPotential_not_integrable` |
| `Papers/arxiv_2406_08209/GenericRegularity.lean` | Section 3.3 (`Prop. 3`) | `forwardEulerPushforwardPotential`, `forwardEulerHomeomorph`, `forwardEulerPushforward_gibbs`, `forwardEulerPushforwardPotential_contDiff`, `sharpPotential₀_pushforwardPotential_not_differentiableAt` |
