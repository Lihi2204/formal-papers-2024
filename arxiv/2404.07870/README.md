# Flexible-step MPC for Switched Linear Systems with No Quadratic Common Lyapunov Function

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Flexible-step MPC for Switched Linear Systems with No Quadratic Common
Lyapunov Function* (`arXiv:2404.07870v2`).

## Formalization Notes

Compiled specification: `main.tex` (`arXiv:2404.07870v2`, revised `2025-05-17`, updated
`2025-05-20`; initial preprint submitted April 2024). Theorem, lemma, definition, and problem
numbers below follow the compiled `amsart` numbering under the shared section-level counter.

### Printed Weight Normalizations

#### 1. Section 3.1 Printed Weight Sum (lines 485–490)

- **Source text**: For $m = 10$ and $n = 3$, Section 3.1 reports the ten weights
  $\sigma_1 = 0.0055$, $\sigma_2 = 0.0524$, $\sigma_3 = 0.0660$, $\sigma_4 = 0.0655$,
  $\sigma_5 = 0.0762$, $\sigma_6 = 0.0952$, $\sigma_7 = 0.1201$, $\sigma_8 = 0.1479$,
  $\sigma_9 = 0.1745$, $\sigma_{10} = 0.1967$ as a solution to the LMI system in Equations (10)–(12).
- **Note**: Because $\sum_{j=1}^{10} \sigma_j = 1$, we have
  $\frac{1}{10} \sum_{j=1}^{10} \sigma_j = \frac{1}{10} < 1$ and
  $\operatorname{trace}(\Lambda) = \frac{3}{10} < 3 = n$, so the literally printed 10-tuple does not
  satisfy Equation (4) or Equation (12).
- **Lean counterexample** (`Papers/arxiv_2404_07870/LinearExample.lean`):
  - `Papers.arxiv_2404_07870.ex1PrintedWeights_sum_eq`: proves `∑ j, ex1PrintedWeights j = 1`.
  - `Papers.arxiv_2404_07870.ex1PrintedWeights_not_isADCWeightVec`: proves
    `¬ IsADCWeightVec 10 ex1PrintedWeights`.
  - `Papers.arxiv_2404_07870.ex1PrintedWeights_trace_lt`: proves
    `(adcWeightBlockMatrix 3 10 ex1PrintedWeights).trace = 3 / 10` and `< 3`.
  - `Papers.arxiv_2404_07870.ex1PrintedWeights_not_isADCLMISolution`: proves
    `∀ ε : ℝ, ¬ IsADCLMISolution ex1A ex1B ex1K 10 ε ex1PrintedWeights`.
- **Amended statement & proof** (`Papers/arxiv_2404_07870/LinearExample.lean`): Interpreting the
  printed values as the diagonal block coefficients $\sigma_j / 10$ of $\Lambda$, i.e., setting
  `ex1ScaledWeights = 10 • ex1PrintedWeights`, gives $\sum_j \sigma_j = 10$,
  $\operatorname{trace}(\Lambda) = 3$, and satisfies all three LMIs in Equations (10)–(12) for
  every $0 < \varepsilon \le 1/20$, and in particular for $\varepsilon = 10^{-10}$:
  - `Papers.arxiv_2404_07870.ex1ScaledWeights_isADCWeightVec`,
  - `Papers.arxiv_2404_07870.ex1ScaledWeights_isADCLMISolution_one_twentieth`,
  - `Papers.arxiv_2404_07870.ex1ScaledWeights_isADCLMISolution`,
  - `Papers.arxiv_2404_07870.ex1_isGeneralizedDCLFZero`,
  - `Papers.arxiv_2404_07870.ex1_problem_isMPCFeasible`.

#### 2. Section 4 Printed Weight Sum in Lemma 4.5 (Equation (20), lines 664–667)

- **Source text**: For $m = 10$ and $n = 2$, Equation (20) in the proof of Lemma 4.5 reports the ten
  weights $\sigma_1 = 0.0644$, $\sigma_2 = 0.0570$, $\sigma_3 = 0.0589$, $\sigma_4 = 0.0655$,
  $\sigma_5 = 0.0775$, $\sigma_6 = 0.0959$, $\sigma_7 = 0.1227$, $\sigma_8 = 0.1646$,
  $\sigma_9 = 0.2488$, $\sigma_{10} = 0.5447$ as a solution to Equations (10)–(12) for both
  $\theta = 1$ and $\theta = -1$.
- **Note**: Here $\sum_{j=1}^{10} \sigma_j = 1.5$, so
  $\frac{1}{10} \sum_{j=1}^{10} \sigma_j = \frac{3}{20} < 1$ and
  $\operatorname{trace}(\Lambda) = \frac{3}{10} < 2 = n$, violating Equation (4) and Equation (12).
- **Lean counterexample** (`Papers/arxiv_2404_07870/SwitchedSystems.lean`):
  - `Papers.arxiv_2404_07870.ex4PrintedWeights_sum_eq`: proves `∑ j, ex4PrintedWeights j = 3 / 2`.
  - `Papers.arxiv_2404_07870.ex4PrintedWeights_not_isADCWeightVec`: proves
    `¬ IsADCWeightVec 10 ex4PrintedWeights`.
  - `Papers.arxiv_2404_07870.ex4PrintedWeights_trace_lt`: proves
    `(adcWeightBlockMatrix 2 10 ex4PrintedWeights).trace = 3 / 10` and `< 2`.
  - `Papers.arxiv_2404_07870.ex4PrintedWeights_not_isADCLMISolution` and
    `Papers.arxiv_2404_07870.ex4PrintedWeights_not_isADCLMISolution_neg`: prove failure of
    `IsADCLMISolution` with `ex4K1` and `ex4Km1` for every `θ, ε : ℝ`.
- **Amended statement & proof** (`Papers/arxiv_2404_07870/SwitchedSystems.lean`): Again
  interpreting the printed numbers as the diagonal block coefficients $\sigma_j / 10$ of $\Lambda$
  via `ex4ScaledWeights = 10 • ex4PrintedWeights` gives $\sum_j \sigma_j = 15$,
  $\operatorname{trace}(\Lambda) = 3 \ge 2$, and certifies both coupled LMIs at
  $\varepsilon = 10^{-5}$ as well as common and arbitrary-switching generalized DCLFs:
  - `Papers.arxiv_2404_07870.ex4ScaledWeights_isADCWeightVec`,
  - `Papers.arxiv_2404_07870.ex4ScaledWeights_coupled_LMI`,
  - `Papers.arxiv_2404_07870.switchedSys_admits_quadratic_common_gdclf`,
  - `Papers.arxiv_2404_07870.switchedSys_admits_arbitrary_switching_gdclf_m10`.

### Definitions, Proof Exposition, and Problem Data

1. **Definition 4.1 (`main.tex`, lines 525–527)**: The printed definition of "uniformly
   asymptotically stable" states only the uniform Lyapunov $\varepsilon$–$\delta$ bound
   $\|x^k\| < \varepsilon$ (and abuses notation $\theta \in \Theta$ for switching signals
   $\theta : \mathbb{N} \to \Theta$), without writing the uniform attractivity condition
   $\|x^k\| \to 0$. In `Papers/arxiv_2404_07870/SwitchedSystems.lean`,
   `Papers.arxiv_2404_07870.IsUniformLyapunovStable` formalizes the literal $\varepsilon$–$\delta$
   condition, while `Papers.arxiv_2404_07870.IsUniformAsymptoticallyStable` adds uniform
   attractivity (and `.tendsto_zero`) and is proved from `Papers.arxiv_2404_07870.IsCommonCLF` in
   `Papers.arxiv_2404_07870.isUniformAsymptoticallyStable_of_isCommonCLF`.
2. **Lemma 4.4 proof exposition (lines 628–648)**: In the written proof of Lemma 4.4, adding the
   inequalities for $\theta = 1$ and $\theta = -1$ reuses the single input symbol $u$ in both modes
   rather than independent mode-specific inputs $u_1$ and $u_{-1}$. The lemma statement itself
   remains true without restriction on $u_1, u_{-1}$, since
   $(x_1 - y)^T P (x_1 - y) + (x_{-1} - y)^T P (x_{-1} - y) = (x_1^T P x_1 - y^T P y) + (x_{-1}^T P x_{-1} - y^T P y) \ge 0$
   holds for any $u_1, u_{-1} \in \mathbb{R}$ at $y = [-P_{11}, (P_{01} + P_{10}) / 2]^T$, as proved
   in `Papers.arxiv_2404_07870.no_quadratic_common_clf_switchedSys_general`.
3. **Problem 4.6 (lines 686–692)**: The state matrix in Problem 4.6 prints $-0.5$ ($-\alpha$) in the
   $(2, 1)$ entry instead of $-(1 + \alpha) = -1.5$ from Equation (18). The problem is feasible
   under both values; `Papers.arxiv_2404_07870.ex4_problem_feasible_switched` proves feasibility for
   arbitrary $\alpha \in \mathbb{R}$, and
   `Papers.arxiv_2404_07870.ex4_problem_feasible_switched_at_init` instantiates both
   $\alpha = 1 / 2$ ($-1.5$) and $\alpha = -1 / 2$ ($-0.5$) at $x_0 = [4, 5]^T$.

## Source & Attribution

- **Title**: *Flexible-step MPC for Switched Linear Systems with No Quadratic Common Lyapunov
  Function*
- **Authors**: Annika Fürnsinn, Christian Ebenbauer, Bahman Gharesifard
- **Copyright**: Copyright © 2024–2025 the authors, retained under CC BY 4.0 (no separate copyright
  macro appears in the compiled LaTeX source).
- **Source**: [https://arxiv.org/abs/2404.07870v2](https://arxiv.org/abs/2404.07870v2)
  (`arXiv:2404.07870v2`, category `math.OC`; initial submission April 2024, v2 submitted
  `2025-05-17`, updated `2025-05-20`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work and this adaptation are provided "as-is" without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2404_07870.lean` and
  `Papers/arxiv_2404_07870/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint, translating its definitions,
  statements, and proofs into Lean 4. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **Deductive coverage**: Formalizes all mathematical definitions, lemmas, theorems, and
  feasibility problems in Sections 1.1, 2, 3 (including Section 3.1), and 4 of `main.tex` using
  only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on Mathlib,
  `TauCeti`, and the shared control-theory modules `PaperLib.Optimization.Control.StateRollout` and
  `PaperLib.Optimization.Control.DiscreteLyapunov.{Basic,Stein}`.
- **Printed-weight rescaling**: The ten literally printed weights in Section 3.1 and Lemma 4.5
  (Equation (20)) sum to $1$ and $3/2$ respectively, corresponding to the diagonal block weights
  $\sigma_j / 10$ of $\Lambda$ rather than $\sigma_j$, and therefore violate
  $(1 / m) \sum_j \sigma_j \ge 1$. The formalization includes explicit Lean counterexamples for the
  unscaled printed vectors and proves LMI and MPC feasibility for the 10×-rescaled weight vectors
  (`Papers.arxiv_2404_07870.ex1ScaledWeights` and `Papers.arxiv_2404_07870.ex4ScaledWeights`); see
  `## Formalization Notes`.
- **Numerical simulations and prior stability theorem**: MATLAB `sedumi`/`fmincon` solver
  trajectories, Figures 1–5, and the empirical standard-MPC comparison with Riccati / $480 x^T x$
  terminal costs are numerical illustrations outside the formalization; Lean replaces those
  numerical evaluations with verified Schur-stability certificates, exact integer-scaled LMI
  minor/quadratic-form proofs, and constructive existence of ADC-feasible control sequences. The
  preprint cites prior work for the general infinite-horizon closed-loop asymptotic stability
  theorem of flexible-step MPC (Section 2), while proving the common-CLF uniform asymptotic
  stability criterion in Section 4 directly.

## Module Structure & Source Mapping

| Module | Paper Section / Results | Key Declarations (`Papers.arxiv_2404_07870.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2404_07870.lean` | Umbrella re-export | Imports `Defs`, `LinearLMI`, `LinearExample`, `SwitchedSystems` |
| [`Defs.lean`](Papers/arxiv_2404_07870/Defs.lean) | Sec. 1.1, Sec. 2 (Definitions 2.1–2.2, Equations (1)–(7), Algorithm 1) | `IsPosDefFun`, `IsRadiallyUnbounded`, `controlMatRollout`, `feasibleControls`, `IsADCWeightVec`, `IsGeneralizedDCLFZero`, `IsGeneralizedDCLFPos`, `IsGeneralizedDCLF`, `HasGeneralizedDCLF`, `mpcHorizonCost`, `IsMPCFeasible`, `exists_descentIndex_of_adc`, `exists_mpcFeasible_of_isGeneralizedDCLFZero` |
| [`LinearLMI.lean`](Papers/arxiv_2404_07870/LinearLMI.lean) | Sec. 3 (Equations (8)–(14), Theorem 3.1) | `linearDynamics`, `quadLyapunov`, `epsQuadDecay`, `feedbackControlMat`, `stackedClosedLoopPow`, `adcWeightBlockMatrix`, `IsADCLMISolution`, `isGeneralizedDCLFZero_of_isADCLMISolution`, `isMPCFeasible_of_isADCLMISolution`, `eventually_exists_isADCLMISolution_of_isSchurStable`, `eventually_exists_pos_isADCLMISolution_of_isSchurStable`, `exists_isADCLMISolution_of_eigenvalues_lt_one` |
| [`LinearExample.lean`](Papers/arxiv_2404_07870/LinearExample.lean) | Sec. 3.1 (Problem 3.2) | `ex1A`, `ex1B`, `ex1K`, `ex1StageCost`, `ex1PrintedWeights`, `ex1ScaledWeights`, `ex1_isSchurStable`, `ex1_eigenvalues_lt_one`, `ex1PrintedWeights_not_isADCLMISolution`, `ex1ScaledWeights_isADCLMISolution_one_twentieth`, `ex1ScaledWeights_isADCLMISolution`, `ex1_isGeneralizedDCLFZero`, `ex1_problem_isMPCFeasible` |
| [`SwitchedSystems.lean`](Papers/arxiv_2404_07870/SwitchedSystems.lean) | Sec. 4 (Equations (15)–(20), Definitions 4.1–4.2, Theorem 4.3, Lemmas 4.4–4.5, Problem 4.6) | `switchedRollout`, `IsUniformLyapunovStable`, `IsUniformAsymptoticallyStable`, `IsCommonCLF`, `IsWeakCommonCLF`, `isUniformAsymptoticallyStable_of_isCommonCLF`, `IsCommonGeneralizedDCLFZero`, `IsSwitchedGeneralizedDCLFZero`, `no_quadratic_common_clf_switchedSys_general`, `no_quadraticCommonCLF_switchedSys`, `ex4_isSchurStable_pos`, `ex4_isSchurStable_neg`, `ex4ScaledWeights_coupled_LMI`, `switchedSys_admits_quadratic_common_gdclf`, `switchedSys_admits_arbitrary_switching_gdclf_m10`, `switchedSys_admits_arbitrary_switching_gdclf_m2`, `theorem_4_1_switchedSys`, `ex4_problem_feasible_switched`, `ex4_problem_feasible_switched_at_init` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2404_07870
lake exe module-system PaperLib
```
