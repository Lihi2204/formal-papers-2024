# A note on the completeness of Fourier-based metrics on measures

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source of Evan Randles, *A note on the completeness of Fourier-based metrics on measures*, `arXiv:2402.03983v2` (submitted 6 February 2024; `main.tex`).

### 1. Typographical Misprint in Lemma 3

- **Source location**: `main.tex`, lines 140–145 (`\label{lem:Lipshitz}`, `arXiv:2402.03983v2`).
- **Printed statement**: For $\delta_1, \delta_2 > 0$,
  $$d_m(\mu_{1/\delta_1}, \mu_{1/\delta_2}) \le |\delta_2 - \delta_2|.$$
- **Note**: The right-hand side $|\delta_2 - \delta_2| = 0$ is a typographical misprint for $|\delta_1 - \delta_2|$ (or $|\delta_2 - \delta_1|$, denoted $\rho$ in line 147 and written $|\delta_1 - \delta_2|$ at the end of the proof on line 160). Whenever $d \ge 1$ and $\delta_1 \neq \delta_2$ are positive, $\phi_{\delta_1} \neq \phi_{\delta_2}$, so $d_m(\mu_{1/\delta_1}, \mu_{1/\delta_2}) > 0$ and the literal printed bound fails.
- **Minor intermediate display typos in the proof**: On line 149 of `main.tex`, the first display of the proof of `\label{lem:Lipshitz}` prints
  $$\frac{|\phi_{\delta_1}(\xi) - \phi_{\delta_2}(\xi)|}{|\xi|^m} = |\xi|^2 |\sin(1/|\xi|^2)| \, |e^{-\delta_1/|\xi|^2} - e^{\delta_2/|\xi|^2}| \, e^{-|\xi|^{2m}},$$
  which has $\sin(1/|\xi|^2)$ in place of $\sin(1/|\xi|^m)$ and $e^{\delta_2/|\xi|^2}$ in place of $e^{-\delta_2/|\xi|^2}$. The bound on the following line, $|\xi|^2(1 - e^{-\rho/|\xi|^2})$ for $\rho = |\delta_2 - \delta_1|$, is valid and yields the intended bound $d_m(\mu_{1/\delta_1}, \mu_{1/\delta_2}) \le |\delta_1 - \delta_2|$.
- **Formalized counterexample**: In `Papers/arxiv_2402_03983/CounterexampleFamily.lean`:
  - `Papers.arxiv_2402_03983.not_fourierDist_phiMeasure_le_self_sub` proves that for every $d \ge 1$ (`[NeZero d]`), $m \ge 1$, moment family $M$, and distinct $\delta_1, \delta_2 > 0$ ($\delta_1 \neq \delta_2$),
    $$\neg \bigl(\mathrm{fourierDist}\; m\; (\mathrm{phiMeasure}\; d\; m\; M\; \delta_1)\; (\mathrm{phiMeasure}\; d\; m\; M\; \delta_2) \le |\delta_2 - \delta_2|\bigr),$$
    evaluating at $\xi = e_0 = (1, 0, \dots, 0)$ where the ratio equals $\sin(1) |e^{-\delta_1} - e^{-\delta_2}| e^{-1} > 0$.
  - `Papers.arxiv_2402_03983.not_fourierDist_phiMeasure_le_self_sub_witness` instantiates this refutation on the concrete parameters $d = 1$, $m = 2$, $M = 0$, $\delta_1 = 1$, $\delta_2 = 2$, where $\mu_1, \mu_{1/2} \in \mathcal{M}_2^0$ are genuine complex Borel measures on $\mathbb{R}^1$ satisfying all standing and local hypotheses of the paper.
- **Formalized amended statement**: `Papers.arxiv_2402_03983.fourierDist_phiMeasure_le` in `Papers/arxiv_2402_03983/CounterexampleFamily.lean` proves that for all $d \in \mathbb{N}$, $m \ge 1$, $M : \mathrm{MultiIndex}\; d \to \mathbb{C}$, and $\delta_1, \delta_2 > 0$,
  $$\mathrm{fourierDist}\; m\; (\mathrm{phiMeasure}\; d\; m\; M\; \delta_1)\; (\mathrm{phiMeasure}\; d\; m\; M\; \delta_2) \le |\delta_1 - \delta_2|,$$
  which suffices to prove that the sequence $\{\mu_{1/(j+1)}\}_{j \ge 0}$ is $d_m$-Cauchy in `Papers.arxiv_2402_03983.cauchySeq_phiMeasure`.

## Source & Attribution

- **Title**: *A note on the completeness of Fourier-based metrics on measures*
- **Author(s)**: Evan Randles
- **Copyright**: Copyright © 2024 Evan Randles (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.03983 (`arXiv:2402.03983v2`, submitted 6 February 2024); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This directory formalizes in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the paper *A note on the completeness of Fourier-based metrics on measures* (`arXiv:2402.03983v2`) by Evan Randles.

For $d \ge 1$, an integer $m \ge 2$, and a prescribed family of complex moments $M = \{M_\beta\}_{|\beta| \le m} \subseteq \mathbb{C}$, let $\mathcal{M}_m^M$ be the set of complex finite Borel measures $\mu$ on $\mathbb{R}^d$ having finite absolute moment $\int_{\mathbb{R}^d} \|x\|^m\,\mathrm{d}|\mu|(x) < \infty$ and prescribed multi-index moments $\int_{\mathbb{R}^d} x^\beta\,\mathrm{d}\mu(x) = M_\beta$ for all $|\beta| \le m$, equipped with the Fourier-based metric
$$d_m(\mu, \nu) = \sup_{\xi \neq 0} \frac{\|\widehat{\mu}(\xi) - \widehat{\nu}(\xi)\|}{\|\xi\|^m}.$$
Whereas M. Stawiska showed that the analogous space of probability measures is complete when $m$ is even, Randles proves that in the complex Borel measure setting, $(\mathcal{M}_m^M, d_m)$ is a non-empty metric space that is never complete for any $d \ge 1$, $m \ge 2$, and moment family $M$.

Every compiled definition, intermediate lemma, and theorem of `main.tex` (`arXiv:2402.03983v2`) is formalized under standard Lean axioms without `sorry`:
- The standing ambient dimension hypothesis $d \ge 1$ (`[NeZero d]`), used in the paper via the first coordinate unit vector $e_1 \in \mathbb{R}^d$, is stated explicitly on the non-smoothness and incompleteness theorems.
- In Lemma 3, the printed upper bound $|\delta_2 - \delta_2|$ is a typographical misprint for $|\delta_1 - \delta_2|$. We formalize both the amended bound (`fourierDist_phiMeasure_le`) and explicit Lean counterexamples (`not_fourierDist_phiMeasure_le_self_sub`, `not_fourierDist_phiMeasure_le_self_sub_witness`) to the literal printed expression; see `## Formalization Notes`.

## Module & Declaration Map

All declarations live inside `namespace Papers.arxiv_2402_03983` and are re-exported by [Papers/arxiv_2402_03983.lean](Papers/arxiv_2402_03983/).

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Introduction: Fourier transform & uniqueness | [MeasureFourier.lean](Papers/arxiv_2402_03983/MeasureFourier.lean) | `fourierTransform`, `norm_fourierTransform_le`, `continuous_fourierTransform`, `ext_of_fourierTransform`, `fourierTransform_injective` |
| Introduction: Moments, $\mathcal{M}_m^M$, and $d_m$ | [MeasureFourier.lean](Papers/arxiv_2402_03983/MeasureFourier.lean) | `MultiIndex`, `multiIndexOrder`, `multiIndexFactorial`, `coordMonomial`, `HasFiniteMoment`, `moment`, `momentMeasureSet`, `MomentMeasureSpace`, `fourierDist` |
| `\label{lem:MomentsAndSmoothness}` (Lemma 1) | [MeasureFourier.lean](Papers/arxiv_2402_03983/MeasureFourier.lean) | `contDiff_fourierTransform`, `coordinateDeriv_fourierTransform`, `multiIndexDeriv_fourierTransform`, `multiIndexDeriv_fourierTransform_zero` |
| `\label{lem:SchwartzFunctions}` (Lemma 2) | [CounterexampleFamily.lean](Papers/arxiv_2402_03983/CounterexampleFamily.lean) | `momentPoly`, `multiIndexDeriv_momentPoly_zero`, `oscPerturb`, `contDiff_oscPerturb`, `iteratedFDeriv_oscPerturb_zero`, `phi`, `phiSchwartz`, `phiInv`, `phiMeasure`, `hasFiniteMoment_phiMeasure`, `fourierTransform_phiMeasure`, `phiMeasure_mem_momentMeasureSet` |
| `\label{lem:Lipshitz}` (Lemma 3, repaired & disproof) | [CounterexampleFamily.lean](Papers/arxiv_2402_03983/CounterexampleFamily.lean) | `fourierDist_phiMeasure_le`, `not_fourierDist_phiMeasure_le_self_sub`, `not_fourierDist_phiMeasure_le_self_sub_witness` |
| `\label{lem:NotSmooth}` (Lemma 4) | [NonCompleteness.lean](Papers/arxiv_2402_03983/NonCompleteness.lean) | `differentiable_phi_zero`, `not_differentiableAt_fderiv_phi_zero`, `not_differentiable_fderiv_phi_zero`, `not_contDiff_two_phi_zero`, `not_contDiff_phi_zero` |
| `\label{thm:Metric_Not_Compete}` (Theorem 1: metric space & incompleteness) | [NonCompleteness.lean](Papers/arxiv_2402_03983/NonCompleteness.lean) | `bddAbove_fourierDist`, `fourierDist_triangle_of_mem`, `eq_of_fourierDist_eq_zero`, `momentMetricSpace`, `nonempty_momentMeasureSpace`, `cauchySeq_phiMeasure`, `not_tendsto_phiMeasure`, `not_completeSpace_momentMeasureSpace`, `metric_not_complete` |
| Non-vacuity & concrete witnesses | [NonCompleteness.lean](Papers/arxiv_2402_03983/NonCompleteness.lean) | `exists_distinct_mem_momentMeasureSpace`, `concrete_nondegenerate_momentMeasureSpace_witness` |
