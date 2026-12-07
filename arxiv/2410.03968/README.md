# Decoding Game: On Minimax Optimality of Heuristic Text Generation Strategies (`arXiv:2410.03968v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Decoding Game: On Minimax Optimality of Heuristic Text Generation Strategies* by Sijin Chen, Omar Hagrass, and Jason M. Klusowski (`arXiv:2410.03968v3`). All formalized definitions, lemmas, propositions, theorems, corollaries, and algorithmic formulas are proved in `namespace Papers.arxiv_2410_03968` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Statement discrepancies identified while formalizing *Decoding Game: On Minimax Optimality of Heuristic Text Generation Strategies* by Sijin Chen, Omar Hagrass, and Jason M. Klusowski (`arXiv:2410.03968v3`), together with compiling counterexamples on `Convexity.StdSimplex ℝ (Fin 3)` in [`ConsequencesAndExamples.lean`](Papers/arxiv_2410_03968/ConsequencesAndExamples.lean) and the sharp amended hypotheses used in the formalization.

1. **Inverted probability ratio in Algorithm 1 (`experiments.tex:12`)**
   - **Note**: In the $\tau \neq 1$ branch of Algorithm 1, the printed threshold sum is
     $$S_I = (1 - 1/\tau)^{-1} \sum_{i=1}^{I-1} \hat p_i \bigl(1 - (\hat p_i / \hat p_I)^{1 - 1/\tau}\bigr).$$
     Under non-increasing ordering $\hat p_1 \ge \dots \ge \hat p_d > 0$ (Assumption 4.1), $\hat p_i / \hat p_I \ge 1$ for $i < I$. Whenever $\hat p_I < \hat p_1$ and $\tau \in (0, 1) \cup (1, \infty)$, the term $(1 - 1/\tau)^{-1}\bigl(1 - (\hat p_i / \hat p_I)^{1 - 1/\tau}\bigr)$ has strictly negative leading contribution, so $S_I < 0 < \epsilon$ for every index $I$ with $\hat p_I < \hat p_1$, preventing truncation ($\hat I = \max\{I : S_I \le \epsilon\} = d$) and disagreeing with the $\tau \to 1$ logarithmic limit $\sum_{i=1}^{I-1} \hat p_i \log(\hat p_i / \hat p_I) \ge 0$.
   - **Counterexample**: [`printedGameSamplingSum_neg`](Papers/arxiv_2410_03968/ConsequencesAndExamples.lean) proves `printedAlg1ThresholdSum pHat τ ⟨1, hd⟩ < 0` for every sorted positive distribution with $\hat p_2 < \hat p_1$ and every $\tau \in (0, 1) \cup (1, \infty)$.
   - **Formalization**: Deriving $S_I$ from Corollary 4.8 with $f_\tau(x) = \frac{x^{1 - 1/\tau} - 1}{1 - 1/\tau}$ and $f_\tau'(x) = x^{-1/\tau}$ yields the reciprocal ratio $(\hat p_I / \hat p_i)^{1 - 1/\tau}$:
     $$S_I = (1 - 1/\tau)^{-1} \sum_{i=1}^{I-1} \hat p_i \bigl(1 - (\hat p_I / \hat p_i)^{1 - 1/\tau}\bigr),$$
     formalized as [`gameSamplingThresholdSum`](Papers/arxiv_2410_03968/ConsequencesAndExamples.lean). Theorem `gameSamplingThresholdSum_eq_firstOrderSum` verifies its exact match with Corollary 4.8, `gameSamplingThresholdSum_nonneg` proves $S_I \ge 0$, and `tendsto_gameSamplingThresholdSum_nhdsNE_one` establishes convergence to the $\tau = 1$ logarithmic sum as $\tau \to 1$.

2. **Possible vanishing difference quotient $f(\hat p_1) - f(\hat p_1 - \epsilon) = 0$ under Assumption 4.6 (`theory.tex:73–88`, `appendix.tex:124–127, 177–178`)**
   - **Note**: Assumption 4.6 (`ass:epsilon-f`) requires only that $f$ is non-decreasing and concave on $(0, \infty)$ (rather than strictly increasing), allowing $f$ to be constant on $[\hat p_1 - \epsilon, \hat p_1]$ (or more generally on $[\hat p_i - \epsilon, \hat p_i]$ for active indices $\hat p_i > \epsilon$). In that case, the denominator $f(\hat p_1) - f(\hat p_1 - \epsilon)$ vanishes in Theorem 4.7 (`thm: general-form`) and in the KKT dual variables (`appendix.tex:124–127, 177–178`), leaving $S_I$ and the normalized strategy $\tilde q_i \propto \epsilon / (f(\hat p_i) - f(\hat p_i - \epsilon))$ ill-defined at coordinate $1$.
   - **Counterexample**: On `errataSimplex = (6/10, 3/10, 1/10)` with $\epsilon = 1/10$ and $f(x) = \min(\log x, \log(3/10))$ (`flatTopLog`), [`errata_flatTopLog_zero_denom`](Papers/arxiv_2410_03968/ConsequencesAndExamples.lean) verifies `IsSortedPosSimplex errataSimplex` and `SatisfiesGenObjectiveAss flatTopLog errataSimplex (1 / 10)` (regime `(i)`), while `flatTopLog (6/10) - flatTopLog (5/10) = 0`, even though `StdSimplex.single 0` is the unique true minimax-optimal strategy.
   - **Formalization**: [`thm_general_form`](Papers/arxiv_2410_03968/GeneralMinimax.lean) includes the sharp non-degeneracy hypothesis `f (pHat.weights 0 - ε) < f (pHat.weights 0)` (which by concavity implies $f(\hat p_i) - f(\hat p_i - \epsilon) > 0$ at every active coordinate $\hat p_i > \epsilon$), and [`thm_general_form_of_strictMonoOn`](Papers/arxiv_2410_03968/GeneralMinimax.lean) derives it automatically when $f$ is strictly increasing on $(0, \infty)$.

3. **Possible vanishing derivative $f'(\hat p_1) = 0$ in Corollary 4.8 (`theory.tex:89–92`)**
   - **Note**: Adding differentiability to Assumption 4.6 does not prevent $f'(\hat p_1) = 0$ when $f$ is constant on $[\hat p_1, \infty)$, even if every finite difference $f(\hat p_i) - f(\hat p_i - \epsilon)$ is strictly positive. Consequently, the first-order formulas $1 / f'(\hat p_i)$ and $(f(\hat p_i) - f(\hat p_I)) / f'(\hat p_i)$ in Corollary 4.8 can still divide by zero at $i = 1$.
   - **Counterexample**: On `errataSimplex = (6/10, 3/10, 1/10)` with $\epsilon = 1/10$ and the $C^1$ capped logarithm `smoothCappedLog`, [`errata_smoothFlatTop_zero_deriv`](Papers/arxiv_2410_03968/ConsequencesAndExamples.lean) verifies `IsSortedPosSimplex`, `SatisfiesGenObjectiveAss`, `DifferentiableOn ℝ smoothCappedLog (Set.Ioi 0)`, and strictly positive finite differences `smoothCappedLog (pHat_i - ε) < smoothCappedLog (pHat_i)` at every active coordinate, yet `deriv smoothCappedLog (errataSimplex.weights 0) = 0`.
   - **Formalization**: [`coro_opt_q_gen`](Papers/arxiv_2410_03968/GeneralMinimax.lean) includes `0 < deriv f (pHat.weights 0)` (which by concavity implies $f'(\hat p_i) > 0$ for all $i$), and [`coro_opt_q_gen_of_strictMonoOn`](Papers/arxiv_2410_03968/GeneralMinimax.lean) derives it automatically when $f$ is strictly increasing, concave, and differentiable on $(0, \infty)$.

## Source & Attribution

- **Title**: *Decoding Game: On Minimax Optimality of Heuristic Text Generation Strategies*
- **Author(s)**: Sijin Chen, Omar Hagrass, Jason M. Klusowski
- **Copyright**: Copyright © 2025 Sijin Chen, Omar Hagrass, Jason M. Klusowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.03968 (`arXiv:2410.03968v3`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, assumptions, constructions, and theoretical results from Sections 3–5 and Appendix A of `arXiv:2410.03968v3` (the $T$-step autoregressive Decoding Game, no-foresight reduction, inner minimization over the total-variation polytope, general $f$-Decoding Game KKT optimality, log-likelihood specialization, surprisal-entropy equivalence, exclusive log characterization, temperature-scaling family, and Algorithm 1). Empirical language-model benchmarks (GPT-2, GPT-J-6B, Llama-2-7B perplexity, repetition, MAUVE tables, and Figure 1 plots in Section 5 and Appendix B) lie outside the mathematical theorem scope. Three minor statement clarifications required for exact division-by-zero avoidance and Algorithm 1 sign consistency are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2410_03968.lean`](Papers/arxiv_2410_03968/) | Top-level export of all `Papers.arxiv_2410_03968` modules |
| [`Defs.lean`](Papers/arxiv_2410_03968/Defs.lean) | `Convexity.StdSimplex` ↔ `PMF` equivalence, total-variation ball (`MeasureTheory.tvDist` bridge), and `EReal` payoffs (`InformationTheory.pmfCrossEntropy` bridge) |
| [`GameFormulation.lean`](Papers/arxiv_2410_03968/GameFormulation.lean) | One-step optimality predicates, `MultiStepModel`, `HasNoForesight`, `SatisfiesMultiStepBudget`, `IsSortedPosSimplex`, `SatisfiesLogBudget`, `SatisfiesGenObjectiveAss`, and cutoff/weight definitions |
| [`MultiStepReduction.lean`](Papers/arxiv_2410_03968/MultiStepReduction.lean) | Chain-rule decomposition, separability of Nature's minimization, existence of optimal responses, finiteness bounds, and Proposition 3.3 (`prop_greedy`, `prop_greedy_univ`) |
| [`InnerMinimization.lean`](Papers/arxiv_2410_03968/InnerMinimization.lean) | Difference-quotient monotonicity, vertex reduction of `oneStepObjWorstCase` in both budget regimes, and rearrangement ordering (`oneStepObjWorstCase_le_sortDesc`) |
| [`GeneralMinimax.lean`](Papers/arxiv_2410_03968/GeneralMinimax.lean) | Explicit KKT primal-dual certificates, Theorem 4.7 (`thm_general_form`), and Corollary 4.8 (`coro_opt_q_gen`) |
| [`LogDecodingGame.lean`](Papers/arxiv_2410_03968/LogDecodingGame.lean) | Theorem 4.3 (`thm_opt_p_log`), zero-budget greedy remark, Theorem 4.4 (`thm_opt_q_log`), Corollary 4.5 (`coro_opt_q_log`), surprisal-entropy equivalence, and Footnote 2 bounds |
| [`ConsequencesAndExamples.lean`](Papers/arxiv_2410_03968/ConsequencesAndExamples.lean) | Log uniqueness (`1 / f'(x) = x`), `tempObjective` (`f_τ`), Algorithm 1 (`gameSamplingDist`), and formalization notes counterexamples |
| [`Benchmarks.lean`](Papers/arxiv_2410_03968/Benchmarks.lean) | Joint intended-domain non-vacuity checks on `Fin 3` simplices and `MultiStepModel 2 3` across both budget regimes and Algorithm 1 |

## Main Source-to-Lean Correspondence

| Source item (`arXiv:2410.03968v3`) | Lean declaration(s) |
|:--- |:--- |
| Section 3.1–3.2 `(MDG)`, `(ODG)` | `MultiStepModel`, `multiStepCriterion`, `multiStepNeighborhood`, `oneStepLogPayoff`, `oneStepWorstCase` |
| Eq. `(eq:multi-step-2)` | `multiStepCriterion_eq_sum_step`, `inf_multiStepNeighborhood_eq_sum_worstCase` |
| Definition 3.1, Assumption 3.2 | `HasNoForesight`, `SatisfiesMultiStepBudget` |
| Proposition 3.3 (`prop-greedy`) | `prop_greedy`, `prop_greedy_univ`, `oneStepGameValue_bounds` |
| Assumptions 4.1, 4.2 | `IsSortedPosSimplex`, `SatisfiesLogBudget` |
| Theorem 4.3 (`thm:opt-p-log`) | `thm_opt_p_log`, `isOptOneStepLogQ_zero_single_zero` |
| Theorem 4.4 (`thm:opt-q-log`) | `thm_opt_q_log`, `logSupportThreshold_le_activeThreshold` |
| Corollary 4.5 (`coro:opt-q-log`) | `coro_opt_q_log`, `tendsto_logRegWeight_nhdsGT_zero` |
| Surprisal-entropy & Footnote 2 | `logFirstOrderThresholdSum_le_iff_surprisal_le_entropy`, `prefixMass_bounds_of_lt` |
| Assumption 4.6 (`ass:epsilon-f`) | `SatisfiesGenObjectiveAss` |
| Theorem 4.7 (`thm: general-form`) | `thm_general_form`, `thm_general_form_of_strictMonoOn` |
| Corollary 4.8 (`coro:opt-q-gen`) | `coro_opt_q_gen`, `coro_opt_q_gen_of_strictMonoOn`, `tendsto_genRegWeight_nhdsGT_zero` |
| Exclusive advantage of log | `inv_deriv_eq_id_iff_eq_log_add_const`, `inv_deriv_eq_id_on_Ioi_iff_eq_log_add_const` |
| Temperature scaling (`f_τ`) | `tempObjective`, `inv_deriv_tempObjective`, `tendsto_tempObjective_nhdsNE_one` |
| Algorithm 1 (`alg:game_sampling`) | `gameSamplingThresholdSum`, `gameSamplingCutoff`, `gameSamplingDist`, `gameSamplingThresholdSum_eq_firstOrderSum` |
