# Installation of Renewable Capacities to Meet Emission Targets and Demand under Uncertainty

Formalization in Lean 4 of Nacira Agram, Fred Espen Benth, and Giulia Pucci, *Installation of renewable capacities to meet emission targets and demand under uncertainty* (`arXiv:2407.05774`, `math.OC`, 2024), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following notes record statement discrepancies observed while formalizing the compiled source (`ABP-2.7.tex`, `arXiv:2407.05774`) of Nacira Agram, Fred Espen Benth, and Giulia Pucci, *Installation of renewable capacities to meet emission targets and demand under uncertainty*.

### 1. Tail-Probability Continuity in Lemma 2.4 (`arXiv:2407.05774`, Section 2, Lemma 2.4, lines 261–281)

- **Source statement**: Lemma 2.4 states that for every $\varepsilon \in [0, 1]$ and $L > 0$ satisfying
  $$\mathbb{P}\!\left(e_F \int_0^T \min(D(s), C_F)\,ds \ge L\right) \gg \varepsilon,$$
  Problem 2.3 (requiring $\mathbb{P}(E(T) \ge L) = \varepsilon$) is well-defined (feasible). The proof argues that since
  $$I(\xi) := \int_0^T \min\bigl(\max(D(s) - \xi V(s), 0), C_F\bigr)\,ds$$
  is continuous in $\xi$, the function $\xi \mapsto \mathbb{P}(I(\xi) \ge L / e_F)$ covers a neighborhood of $\varepsilon$ and therefore attains $\varepsilon$ by the Intermediate Value Theorem.
- **Note**: Even though $\xi \mapsto I(\xi)(\omega)$ is continuous pathwise, the exceedance probability $\varphi(\xi) := \mathbb{P}(I(\xi) \ge L / e_F)$ need not be continuous in $\xi$ when the law of $I(\xi)$ has atoms (for instance, when $D$ and $V$ are deterministic predictable processes, which are permitted by the standing assumptions in Section 2). Moreover, if $V(s) = 0$ identically, $I(\xi)$ is independent of $\xi$ and never decays to $0$ as $\xi \to \infty$.
- **Counterexample (`Papers.arxiv_2407_05774.lemma2_4_counterexample` in `Papers/arxiv_2407_05774/Model.lean`)**: On the probability space `Unit` equipped with `Measure.dirac ()`, take constant predictable processes $D(s) \equiv 10$ and $V(s) \equiv 1$, with $C_F = 10$, $e_F = 1$, $T = 1$, $L = 5$, and $\varepsilon = 1/2$. Then $\mathbb{P}(e_F \int_0^T \min(D(s), C_F)\,ds \ge L) = 1 > 1/2$, satisfying Lemma 2.4's baseline exceedance condition, yet for every admissible capacity expansion schedule $E(T)$ is deterministic so $\mathbb{P}(E(T) \ge L) \in \{0, 1\} \neq 1/2$.
- **Amended formalization (`Papers.arxiv_2407_05774.problem2_feasible_of_continuous_tail` in `Papers/arxiv_2407_05774/Model.lean`)**: Adding continuity of $\xi \mapsto \mathbb{P}(I(\xi) \ge L / e_F)$ on $[0, \infty)$ (which holds whenever $I(\xi)$ has an atomless distribution at $L / e_F$) and $\lim_{\xi \to \infty} \mathbb{P}(I(\xi) \ge L / e_F) = 0$ restores the Intermediate Value Theorem proof and yields $\xi > 0$ with $\mathbb{P}(e_F I(\xi) \ge L) = \varepsilon$.

### 2. Cumulative Capacity Bound in Multi-Intervention Global Optimality (`arXiv:2407.05774`, Sections 4.1 & 5, lines 502, 567, 787, 803)

- **Source statement**: Sections 4.1 and 5 state the two- and $N$-intervention constraints as $\xi_i \in (0, \xi_M]$ for each $i = 1, \dots, N$, and deduce that intervening once is optimal from interior first-order criticality ($\partial L / \partial t_i = 0$, $\partial L / \partial \xi_i = 0$).
- **Note**: In the high-discount regime $\rho > \xi_M / z_\varepsilon$ (Case 3 of Theorem 3.2, formalized as `theorem3_1_case3`), bounding each $\xi_i \le \xi_M$ individually without bounding the cumulative installed capacity $C_R(T) = \sum_{i=1}^N \xi_i \le \xi_M$ (compare the single-intervention maximum installed capacity $\xi_M$ in Section 3, line 313, and the total-capacity formulation $\xi_1 + \xi_2 = \xi_M^{tot}$ in Section 4.3, line 713) allows $N \ge 2$ interventions to install up to $N \xi_M > \xi_M$ total capacity and achieve strictly lower discounted cost than any single intervention capped at $\xi_M$.
- **Amended formalization (`theorem4_1_twoInterventions_optimal_is_single` in `TwoInterventions.lean` and `theorem5_1_multiInterventions_optimal_is_single` in `MultiInterventions.lean`)**: Under the cumulative capacity constraint $\sum_{i=1}^N \xi_i \le \xi_M$, combining $N$-point Jensen convexity of the reduced cost profile on $(-\infty, T)$ with discrete Cauchy–Schwarz proves global optimality (and strict suboptimality of any non-degenerate multi-intervention split) across all three discount-rate regimes.

### 3. Sign Typo in the Derivative of $g(t_2)$ (`arXiv:2407.05774`, Section 4.3, line 778)

- **Source statement**: For $g(t_2) = e^{-\rho t_2} - (1 - \rho(t_2 - \hat{t}_1)) e^{-\rho \hat{t}_1}$ (line 773), line 778 displays $\frac{\partial}{\partial t_2} g(t_2) = -\rho e^{\rho t_2} + \rho e^{-\rho(T - z_\varepsilon / \xi_M)}$.
- **Note**: The exponent in the first term is $-\rho t_2$ rather than $+\rho t_2$: $\frac{\partial}{\partial t_2} g(t_2) = -\rho e^{-\rho t_2} + \rho e^{-\rho \hat{t}_1}$. With this sign, $g'(t_2)$ indeed changes sign once at $t_2 = \hat{t}_1$ (`maxTotalCapacity_g_eq_zero_iff` in `Papers/arxiv_2407_05774/TwoInterventions.lean`).

### 4. Compiled Theorem Numbering vs. Lean Declaration Names (`Theorem 3.2`)

- **Note**: In the compiled source (`ABP-2.7.tex`), Remark 3.1 precedes the main single-intervention optimality theorem in Section 3, so the theorem compiles as **Theorem 3.2**. The corresponding Lean declarations in `Papers/arxiv_2407_05774/OneIntervention.lean` are named `theorem3_1_case1`, `theorem3_1_case2`, `theorem3_1_case3`, and `theorem3_1_optimal_solution` (retained for compatibility with existing downstream references and probes).

## Source & Attribution

- **Title**: *Installation of renewable capacities to meet emission targets and demand under uncertainty*
- **Author(s)**: Nacira Agram, Fred Espen Benth, Giulia Pucci
- **Copyright**: Copyright © 2024 Nacira Agram, Fred Espen Benth, Giulia Pucci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.05774 (`arXiv:2407.05774`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalization Notes

All definitions, lemmas, propositions, and theorems in Sections 2–5 of `arXiv:2407.05774` (`ABP-2.7.tex`) are formalized on canonical `Mathlib` and `TauCeti` carriers (`MeasureTheory.Measure`, `ProbabilityTheory.cdf`, `MeasureTheory.Measure.quantile`, `TauCeti.Probability.uniformMeasure`, `intervalIntegral`, and `StrictConvexOn`) under standard Lean axioms:

- **Section 2 (Model formulation)**: Multi-dimensional piecewise-constant renewable capacity expansion trajectories, fixed and proportional installation costs with exponential discounting, priority renewable dispatch and regulated fossil power (Section 2), domestic and import-penalized accumulated emissions (Section 2), well-posedness of the penalty formulation via the do-nothing strategy (Problem 2.1, Lemma 2.2), the Hölder moment bound on `[0, T]`, and the chance-constrained formulation (Problem 2.3). In Lemma 2.4, the intermediate-value feasibility argument requires continuity of the exceedance tail probability $\xi \mapsto \mathbb{P}(I(\xi) \ge L / e_F)$; we formalize both the repaired feasibility theorem under tail continuity (`problem2_feasible_of_continuous_tail`) and a compiling deterministic-process counterexample (`lemma2_4_counterexample`) showing why tail continuity cannot be omitted (see `## Formalization Notes`).
- **Section 3 (Case I: One intervention)**: Single-intervention emission reduction under $D \ge \xi_M V$, partial derivatives with respect to intervention time and capacity, terminal infeasibility under the baseline emission condition, exact equivalence of the chance constraint $\mathbb{P}(E(t, \xi, T) > L) = \varepsilon$ with $(T - t)\xi = z_\varepsilon$ via `MeasureTheory.Measure.quantile` at level $1 - \varepsilon$, global strict convexity of the reduced cost profile on $(-\infty, T)$, and exact characterization with strict uniqueness of the optimal intervention $(\hat{t}, \hat{\xi}_\varepsilon)$ across all three discount-rate regimes (Theorem 3.2, formalized as `theorem3_1_case1`–`theorem3_1_case3` and `theorem3_1_optimal_solution`). Section 3.1's waiting-time criterion and uniform benchmark (`T = 30`, `L = 2700`, `ε = 0.2`, `ξ_M = 1000`, `e_F = 0.7`, `κ = 1`, `ρ = 0.08`, `V ~ Uniform(0, 1]`, `D ~ Uniform(1000, 1500]`) are verified directly from the text parameters (the raster image `Cost.png` referenced in Figure 1 is not bundled in the arXiv source archive).
- **Sections 4 & 5 (Cases II & III: Two and multiple interventions)**: Two-intervention and $N$-intervention linear emission reductions, first-order stationarity collapse, the sequential two-stage decomposition (Section 4.2), the fixed-total-capacity reduction (Section 4.3), and global strict optimality of a single intervention over any $N \ge 2$ interventions under the cumulative capacity constraint $\sum_{i=1}^N \xi_i \le \xi_M$ (see `## Formalization Notes`), proved across all discount-rate regimes via $N$-point Jensen convexity and discrete Cauchy–Schwarz.

## Module Structure

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Model formulation) | `Papers/arxiv_2407_05774/Model.lean` | `installedCapacity`, `regulatedPower`, `emissionRate`, `accumulatedEmissions`, `costObjective1`, `lemma2_2_problem1_well_defined`, `intervalIntegral_pow_le_mul_integral_pow`, `problem2_feasible_of_continuous_tail`, `lemma2_4_counterexample` |
| Section 3 (One intervention, Theorem 3.2) | `Papers/arxiv_2407_05774/OneIntervention.lean` | `oneIntEmissions`, `oneInt_chance_iff_quantile`, `strictConvexOn_reducedCost`, `theorem3_1_case1`, `theorem3_1_case2`, `theorem3_1_case3`, `theorem3_1_optimal_solution`, `section3_1_uniform_benchmark` |
| Section 4 (Two interventions, Theorems 4.1–4.3) | `Papers/arxiv_2407_05774/TwoInterventions.lean` | `twoIntEmissions_eq_linear`, `twoInt_firstOrder_stationary_collapse`, `twoInt_reduces_to_single_global`, `theorem4_1_twoInterventions_optimal_is_single`, `theorem4_2_sequential_reduction`, `theorem4_3_maxTotalCapacity_optimal_is_single` |
| Section 5 (Multiple interventions, Theorem 5.1) | `Papers/arxiv_2407_05774/MultiInterventions.lean` | `multiIntEmissions_eq_linear`, `multiInt_firstOrder_stationary_collapse`, `multiInt_reduces_to_single_global`, `theorem5_1_multiInterventions_optimal_is_single` |
| Umbrella export | `Papers/arxiv_2407_05774.lean` | Re-exports all four modules under `Papers.arxiv_2407_05774` |
