# Nonuniform Complete Observability; Preservation by Output Feedback and Duality Results

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ignacio Huerta, *"Nonuniform complete observability; preservation by output feedback and duality results"*, `arXiv:2410.04656v1` (October 2024), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Overview

This formalization covers all definitions, propositions, lemmas, theorems, examples, and remarks across Sections 1–5 of `arXiv:2410.04656v1` for finite-dimensional real linear time-varying (LTV) control and observation systems $\dot{x}(t) = A(t)x(t) + B(t)u(t)$, $y(t) = C(t)x(t)$ on $[0, +\infty)$:

1. **Carathéodory transition matrix & Section 1 linear observability** (`TransitionMatrix.lean`, `UniquenessAndDuhamel.lean`, `LinearObservability.lean`):
   - Locally bounded measurable matrix functions on $[0, +\infty)$ in Euclidean operator norm (`IsLocBoundedMeasurable`) and the Carathéodory state-transition matrix $\Phi_A(t, s)$ (`transitionMatrix`), including cocycle semigroup, inverse, norm lower bound, and adjoint identity $\Phi_{-A^\top}(t, \tau) = \Phi_A(\tau, t)^\top$ (Eq. (3.3)).
   - Carathéodory integral-equation uniqueness, constant-coefficient exponential specialization, left and right Duhamel perturbation formulas (Eq. (4.7)), LTV and LTI observability Gramians (Eq. (1.3)), Gramian positivity/invertibility criteria, LTI Kalman rank equivalences (Eqs. (1.1a)–(1.1b)), the $C^q$ derivative-matrix rank criterion, and uniform complete observability (UCO) implications (Definition 1.1 / Eq. (1.4)).
2. **Core predicates & Section 2 controllability/Kalman analysis** (`Defs.lean`, `ControllabilityKalman.lean`):
   - Class $\mathcal{B}$ (`MapsBoundedToBounded`), nonuniform bounded growth (`HasNonuniformBoundedGrowthOn`, `HasNonuniformBoundedGrowthWith`, `HasNonuniformBoundedGrowth`), controllability Gramians $W$ and $K$, nonuniform complete controllability (`IsNUCC`), nonuniform Kalman property (`HasNonuniformKalmanProperty`), nonuniform complete observability (`IsNUCO`), uniform exponential stability (`IsUniformlyExpStable`), and uniform exponential detectability (`IsUniformlyExpDetectable`).
   - Unconditional directions between the $W$-Gramian estimates, $K$-Gramian estimates, and the nonuniform Kalman property for arbitrary horizon thresholds $\sigma_0(t) > 0$, smooth $1 \times 1$ counterexamples when $\sigma_0(t) = t + 1$ is unbounded, and the repaired three-way equivalence under a uniform threshold $\bar{\sigma} > 0$ (Lemma 2.1 / Eq. (2.4), Theorem 2.1).
3. **Section 3 duality & quantitative example** (`DualityAndExample.lean`):
   - Remark 3 (a)–(c): single-exponent NUCO equivalence, recovery of UCO under zero exponents and constant horizon threshold, and complete observability from NUCO.
   - Section 3.1 Theorem 3.1: Gramian duality (Eq. (3.4)), preservation of nonuniform bounded growth under $-A^\top$, and full duality between NUCO of $(A, C)$ and NUCC of $(-A^\top, C^\top)$.
   - Section 3.2 Example: sharp quantitative observability Gramian bounds and NUCO criterion under nonuniform bounded growth and exponential bounds $c_0 e^{-2\gamma_0 t} I \le C(t)^\top C(t) \le c_1 e^{2\gamma_1 t} I$, together with counterexamples to the literal $c_0^2, c_1^2$ and swapped $\sigma$-rate formulas.
4. **Section 4 feedback invariance & Section 5 detectability** (`OutputFeedback.lean`, `InputFeedback.lean`):
   - Section 4.1 Lemma 4.1 and Theorem 4.1: quantitative preservation of nonuniform bounded growth and preservation of NUCO under output feedback $A \mapsto A - KC$ (proved both with $-a + \varepsilon + \delta > 0$ and unconditionally for all $a \in \mathbb{R}$).
   - Section 4.2 Theorem 4.2: quantitative preservation of nonuniform bounded growth and preservation of NUCC under input feedback $A \mapsto A - BL$, plus a non-degenerate `Fin 2` witness jointly satisfying all main-theorem hypotheses.
   - Section 5 (Eq. (5.1), Definition 5.1): observer error dynamics, uniform exponential decay under uniform exponential detectability, and preservation of NUCO under uniformly bounded observer gains.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Root export | `Papers/arxiv_2410_04656.lean` | Exports all submodules in `Papers.arxiv_2410_04656` |
| Sections 1.2, 2, 3.1 (Eq. (3.3)) | `Papers/arxiv_2410_04656/TransitionMatrix.lean` | `IsLocBoundedMeasurable`, `transitionMatrix`, `transitionMatrix_mul`, `transitionMatrix_neg_transpose` |
| Sections 1, 4 (Eqs. (1.3), (1.4), (4.7)) | `Papers/arxiv_2410_04656/UniquenessAndDuhamel.lean` | `eq_transitionMatrix_mul_of_integral`, `transitionMatrix_sub_eq_sub_integral`, `observabilityGramian`, `IsUniformlyCompletelyObservable` |
| Sections 1.3, 2, 3, 5 (Defs 2.1–2.2, 3.1, 5.1) | `Papers/arxiv_2410_04656/Defs.lean` | `MapsBoundedToBounded`, `HasNonuniformBoundedGrowthWith`, `IsNUCC`, `HasNonuniformKalmanProperty`, `IsNUCO`, `IsUniformlyExpStable`, `IsUniformlyExpDetectable` |
| Section 1 (Eqs. (1.1a)–(1.1b), Def 1.1) | `Papers/arxiv_2410_04656/LinearObservability.lean` | `isObservableOn_iff_posDef_observabilityGramian`, `isObservableOn_of_rank_ltvObsDerivMatrix_eq_card`, `IsUniformlyCompletelyObservable.isNUCO` |
| Section 2 (Lemma 2.1 / Eq. (2.4), Thm 2.1) | `Papers/arxiv_2410_04656/ControllabilityKalman.lean` | `hasControllabilityGramianKAt_of_WAt_and_kalman`, `exists_isNUCC_not_hasNonuniformKalmanProperty`, `theorem_p2l3_uniform_sigma` |
| Section 3 (Remark 3, Thm 3.1, Sec 3.2) | `Papers/arxiv_2410_04656/DualityAndExample.lean` | `isNUCO_iff_isNUCC_dual`, `observabilityGramian_bounds_of_nubg`, `isNUCO_of_nubg_and_output_bounds`, `section32_upper_bound_counterexample`, `section32_lower_bound_counterexample` |
| Sections 4.1 & 5 (Lem 4.1, Thm 4.1, Def 5.1) | `Papers/arxiv_2410_04656/OutputFeedback.lean` | `hasNonuniformBoundedGrowthWith_sub_gain`, `isNUCO_iff_outputFeedback_of_nubg`, `theorem_observableconK`, `observer_error_decay_of_expStable`, `isNUCO_iff_observerGain_of_nubg` |
| Section 4.2 (Thm 4.2) | `Papers/arxiv_2410_04656/InputFeedback.lean` | `hasNonuniformBoundedGrowthWith_sub_inputFeedback`, `theorem_inputFeedback_invariance`, `isNUCC_iff_inputFeedback_of_nubg`, `benchmark_joint_main_theorems` |

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Ignacio Huerta, *"Nonuniform complete observability; preservation by output feedback and duality results"*, `arXiv:2410.04656v1` (compiled LaTeX source `Observabilidad_No_uniforme.tex`), together with compiling Lean counterexamples and amended formulations.

### 1. Section 2: Unbounded Horizon Threshold $\sigma_0(t)$ in the Nonuniform Kalman Equivalence

- **Source location**: `arXiv:2410.04656v1`, Section 2 (`Observabilidad_No_uniforme.tex`, lines 234–291, Lemma 2.1 / Eq. (2.4) and Theorem 2.1).
- **Note**: In Section 2, the horizon threshold $\sigma_0(t) > 0$ in the definition of nonuniform complete controllability (`IsNUCC`) is allowed to depend arbitrarily on $t \ge 0$, while the nonuniform Kalman condition (Eq. (2.4)) requires the same exponents $\mu_0, \mu_1 \ge 0$ to govern the transition-matrix bound $\|\Phi_A(t, s)\|$ for all $|t - s| \le \sigma(t)$ with $\sigma(t) \ge \sigma_0(t)$. When $\sigma_0(t)$ grows unboundedly as $t \to +\infty$ (for instance, $\sigma_0(t) = t + 1$), the upper controllability Gramian bound on $[t, t + \sigma_0(t)]$ does not prevent $\|\Phi_A(t + \sigma_0(t), t)\|$ from growing faster than any fixed exponential $e^{\tilde{\mu}_1 t}$ in $t$. Consequently, `IsNUCC` (and the simultaneous $W$- and $K$-Gramian bounds with unbounded $\sigma_0(t)$) does not imply the nonuniform Kalman property without an upper bound on $\sigma_0(t)$.
- **Counterexamples**:
  - `Papers.arxiv_2410_04656.exists_isNUCC_not_hasNonuniformKalmanProperty` (`Papers/arxiv_2410_04656/ControllabilityKalman.lean`): constructs a smooth $1 \times 1$ system $(A, B)$ that satisfies `IsNUCC` (with threshold $\sigma_0(t) = t + 1$) and yet violates `HasNonuniformKalmanProperty`.
  - `Papers.arxiv_2410_04656.exists_hasControllabilityGramianW_and_K_not_hasNonuniformKalmanProperty` (`Papers/arxiv_2410_04656/ControllabilityKalman.lean`): constructs a smooth $1 \times 1$ system satisfying both `HasControllabilityGramianW` and `HasControllabilityGramianK` (with $\sigma_0(t) = t + 1$) while failing `HasNonuniformKalmanProperty`.
- **Formalized statement**:
  - For arbitrary $\sigma_0(t) > 0$, `hasControllabilityGramianKAt_of_WAt_and_kalman` and `hasControllabilityGramianWAt_of_KAt_and_kalman` prove that `HasNonuniformKalmanProperty` together with either Gramian estimate implies the other with the exact same $\sigma_0(t)$.
  - Assuming a uniform horizon threshold $\bar{\sigma} > 0$ (`IsUniformSigmaNUCC`), `hasNonuniformKalmanProperty_of_uniformSigmaNUCC` and `theorem_p2l3_uniform_sigma` (`Papers/arxiv_2410_04656/ControllabilityKalman.lean`) recover the full three-way equivalence among the $W$-Gramian bounds, the $K$-Gramian bounds, and the nonuniform Kalman property.

### 2. Section 3.2: Output-Bound Coefficients and $\sigma$-Rate Exponents in the Observability Gramian Bounds

- **Source location**: `arXiv:2410.04656v1`, Section 3.2 (`Observabilidad_No_uniforme.tex`, lines 391–419).
- **Note**: Under nonuniform bounded growth $\|\Phi_A(t, \tau)\| \le K_0 e^{\varepsilon \tau + a |t - \tau|}$ and output bounds $c_0 e^{-2\gamma_0 t} I \le C(t)^\top C(t) \le c_1 e^{2\gamma_1 t} I$:
  1. The leading constants $c_0, c_1$ in $C(t)^\top C(t)$ enter linearly in the observability Gramian $\int_t^{t+\sigma} \Phi_A(s, t)^\top C(s)^\top C(s) \Phi_A(s, t)\,ds$, whereas the text squares them to $c_0^2, c_1^2$ (lines 405, 412, 415).
  2. In the upper Gramian estimate, for $s \in [t, t + \sigma]$ we have $\|\Phi_A(s, t)\|^2 \le K_0^2 e^{2\varepsilon t + 2a(s - t)}$, so the $s$-integrand has exponential rate $2(a + \gamma_1)s$ (not $2(a + \varepsilon + \gamma_1)s$ as written on lines 403–405). Conversely, in the lower Gramian estimate, $\|\Phi_A(t, s)\|^2 \le K_0^2 e^{2\varepsilon s + 2a(s - t)}$ places the $\varepsilon s$ factor inside the $s$-integral, yielding the rate $2(a + \varepsilon + \gamma_0)s$ (not $2(a + \gamma_0)s$ as written on lines 410–412).
- **Counterexamples**:
  - `Papers.arxiv_2410_04656.section32_upper_bound_counterexample` (`Papers/arxiv_2410_04656/DualityAndExample.lean`): provides a counterexample to the literal upper Gramian inequality with $c_1^2$ and $(a + \varepsilon + \gamma_1)$ on a $1 \times 1$ system.
  - `Papers.arxiv_2410_04656.section32_lower_bound_counterexample` (`Papers/arxiv_2410_04656/DualityAndExample.lean`): provides a counterexample to the literal lower Gramian inequality with $c_0^2$ and $(a + \gamma_0)$ on a $1 \times 1$ system.
- **Formalized statement**:
  - `Papers.arxiv_2410_04656.observabilityGramian_bounds_of_nubg` and `Papers.arxiv_2410_04656.isNUCO_of_nubg_and_output_bounds` (`Papers/arxiv_2410_04656/DualityAndExample.lean`) establish the sharp corrected lower and upper Gramian bounds with linear $c_0, c_1$ and $\sigma$-rates $2(a + \varepsilon + \gamma_0)$ and $2(a + \gamma_1)$, respectively, and deduce `IsNUCO` with constant threshold $\sigma_0 = 1$.

## Source & Attribution

- **Title**: *Nonuniform complete observability; preservation by output feedback and duality results*
- **Author(s)**: Ignacio Huerta
- **Copyright**: Copyright © 2024 Ignacio Huerta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04656 (`arXiv:2410.04656`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
