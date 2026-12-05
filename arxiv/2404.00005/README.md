# Swarm-Based Gradient Descent for Non-Convex Optimization (`arXiv:2404.00005`)

Lean 4 formalization of Janina Tikko's bachelor thesis *Introduction: Swarm-based gradient descent for non convex optimization* (`arXiv:2404.00005`, `Thesis.tex`), proving all mathematical definitions, continuous-time and discrete-time algorithm invariants, Armijo backtracking step-size bounds, tolerance-factor operators, gradient-norm summability, band convergence, and local Łojasiewicz / Polyak–Łojasiewicz convergence rates under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following three mathematical discrepancies appear in the compiled source `Thesis.tex` (`arXiv:2404.00005`). Each item is accompanied by a compiling counterexample on genuine carriers in `Papers/arxiv_2404_00005/ErrataCounterexamples.lean` and the amended statement formalized in `Papers/arxiv_2404_00005/BandConvergence.lean` and `Papers/arxiv_2404_00005/ConvergenceRate.lean`.

### 1. Proposition 5.2 (`Thesis.tex:831`, Eq. (5.5)): Missing `- F(x^*)` Offset and Non-Strict Inequality

- **Compiled statement**: Proposition 5.2 (`Thesis.tex:824–833`) asserts that
  $$\sum_{n=0}^\infty \min\bigl\{\lvert \nabla F(\mathbf{X}_+^n) \rvert, \lvert \nabla F(\mathbf{X}_-^n) \rvert, \lvert \nabla F(\mathbf{X}_+^n) \rvert \cdot \lvert \nabla F(\mathbf{X}_-^n) \rvert\bigr\}^2 < C \min_{i \in J} F(\mathbf{x}_i^0).$$
- **Note**:
  1. When telescoping `F(X_-^n) - F(X_-^{n+1})` from `n = 0` to `N - 1`, the partial sum is bounded above by `C * (F(X_-^0) - F(X_-^N)) ≤ C * (F(X_-^0) - F^*)`, where `F^*` is a lower bound on `F` (`F^* ≤ F(x)`). Omitting `- F^*` makes the right-hand side negative whenever `min_{i ∈ J} F(x_i^0) < 0` (even though `F` is smooth and bounded below), while the left-hand side is a sum of squares `≥ 0`.
  2. When all agents are initialized at stationary points (`∇F(x_i^0) = 0`), the left-hand side is `0`, so the strict inequality `<` fails whenever `F(X_-^0) = F^*` (where the right-hand side is also `0`).
- **Counterexamples**:
  - `Papers.arxiv_2404_00005.errata_prop52_neg_min_counterexample`: on `ℝ` with `2`-smooth objective `F(x) = x² - 1` and a `1`-agent swarm initialized at `x₀ ≡ 0`, the series evaluates to `0` while `C * F(0) = -C < 0` for every `C > 0`.
  - `Papers.arxiv_2404_00005.errata_prop52_strict_lt_counterexample`: on `ℝ` with `2`-smooth objective `F(x) = x²` initialized at `x₀ ≡ 0`, both sides equal `0`, giving a counterexample to strict `<`.
- **Amended formalization**: `sbgd_tsum_min_grad_sq_le` proves `∑' n, (stepGradTerm ... n)^2 ≤ bandConstant L γ lam M * (sbgdMinVal ... 0 - FStar)`, and `sbgd_tsum_min_grad_sq_lt` proves strict `<` whenever at least one iteration has `0 < stepGradTerm ... n₀`.

### 2. Proof of Proposition 5.2 (`Thesis.tex:854–866`): Intermediate-Agent Overtaking in Scenario 2 and Constant Factor

- **Compiled derivation**: In Scenario 2 (`Thesis.tex:852–868`), when the active minimizer `i_n` does not become the heaviest agent after mass redistribution (`m_{i_n}^{n+1} < m_+^{n+1}`), the proof writes `m_+^{n+1} = m_+^n - η_{j_n}^n m_+^n`, implicitly assuming that the previous heaviest agent `j_n` still attains `m_+^{n+1}`. In addition, `Thesis.tex:885` replaces `1 - λ m̃_{i_n}^{n+1}` by `1 / 2` without recording the resulting factor of `2` in `C` (`Thesis.tex:902`).
- **Note**: An intermediate agent `k ∉ {i_n, j_n}` with mass close to `m_{j_n}^n` and smaller relative height `η_k^n < η_{j_n}^n` sheds a smaller fraction of its mass than `j_n` and can overtake `j_n` as the heaviest agent at step `n + 1`, so `m_+^{n+1} > (1 - η_{j_n}^n) m_+^n` and `m̃_{i_n}^{n+1} > η_{j_n}^n / (1 - η_{j_n}^n)` can fail.
- **Counterexample**: `Papers.arxiv_2404_00005.errata_prop52_scenario2_overtaking_counterexample` constructs a `4`-agent swarm on `ℝ` with `F(x) = x`, positions `![1/3, 1/100, 0, 1]`, and valid all-positive masses `![49/100, 48/100, 2/100, 1/100]` (`p = 1`, `i_n = 2`, `j_n = 0`), where agent `1` overtakes agent `0` (`m'_1 = 14256/30000 > m'_0 = 9800/30000 > m'_2 = 5944/30000`), falsifying both `m_+^{n+1} = (1 - η_0) m_+^n` and `m̃_2^{n+1} > η_0 / (1 - η_0)`.
- **Amended formalization**: `sbgdMinVal_one_step_decrease_aux` uses only `m_+^{n+1} ≤ m_+^n` (since every non-minimizer has non-increasing mass), which yields `m̃_{j_n}^{n+1} ≥ 1 - η_{j_n}^n` and `m̃_{i_n}^{n+1} > η_{j_n}^n` directly without assuming `j_n` remains heaviest, and incorporates the factor of `2` into `bandConstant`.

### 3. Theorem 5.4 (`Thesis.tex:982–984`): Missing `(β / (2 - β))^(β / (2 - β))` Factor in the Riccati Rate Constant

- **Compiled statement**: In the proof of Theorem 5.4 (`Thesis.tex:981–984`) for `β ∈ (1, 2)`, solving the discrete Riccati inequality `E_{n_α + 1} ≤ E_{n_α} - λ h_- (μ E_{n_α})^{2/β}` with `β' = β / (2 - β) > 1` produces the upper bound `C * (1 / n_α)^{β / (2 - β)}` with `C = (L / (2 μ γ λ (1 - λ)))^{β/(2-β)} (1 / μ)^{2/(2-β)}`. (Line 977 also prints exponent `1/β` before line 982 uses the intended exponent `2/β`.)
- **Note**: Integrating or telescoping `E_{k+1} ≤ E_k - c E_k^{1 + 1/β'}` yields `E_k^{-1/β'} ≥ E_0^{-1/β'} + (c / β') k`, so `E_k ≤ (β' / c)^{β'} k^{-β'}`. Omitting the factor `(β')^{β'} = (β / (2 - β))^{β / (2 - β)}` underestimates the sharp constant `C` whenever `β' > 1` (i.e., `β ∈ (1, 2)`).
- **Counterexample**: `Papers.arxiv_2404_00005.errata_thm54_riccati_constant_counterexample` takes `β = 3 / 2` (`β' = 3`, `2 / β = 4 / 3`), `c = 1`, and the exact Riccati sequence `E_{k+1} = E_k - E_k^{4/3}` with `E₀ = 1 / 8`, proving `0 < E_k` for all `k` while `E₄ ≥ 1 / 58 > 1 / 64 = (1/c)^3 (1/4)^3` and `E₅ ≥ 1 / 80 > 1 / 125 = (1/c)^3 (1/5)^3`.
- **Amended formalization**: `riccati_rpow_decay_bound` and `sbgdMinVal_lojasiewicz_sublinear_rate` prove the exact rate bound with `lojasiewiczRateConstant L γ lam μ β = ((β / (2 - β)) * (L / (2 * γ * lam * (1 - lam)))) ^ (β / (2 - β)) * (1 / μ) ^ (2 / (2 - β))`.

## Source & Attribution

- **Title**: *Introduction: Swarm-based gradient descent for non convex optimization*
- **Author(s)**: Janina Tikko
- **Copyright**: Copyright © 2024 Janina Tikko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00005 (`arXiv:2404.00005`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2404.00005` (`Thesis.tex`).
- **Mathematical scope**:
  - **Section 2** (Swarm-based gradient descent): agent states, probability-simplex mass invariant, maximum and relative masses `m_+` and `m̃_i`, step-size modulation `ψ_q(m̃) = m̃^q`, Armijo backtracking line search, active agent set, extreme objective values `F_min` and `F_max`, relative heights `η_i`, communication kernel `φ_p(η) = η^p`, continuous-time ODE dynamics with total-mass conservation, and discrete-time `SBGD_{p,q}` updates with mass conservation, simplex invariance, and worst-agent elimination.
  - **Section 3** (Benchmark objective & communication-free baseline): analytical properties (exact derivative and uniform interval bounds on `[-3, 3]`) of `F(x) = exp(sin(2 x²)) + (1/10)(x - π/2)`, monotone objective decrease of the communication-free backtracking gradient descent baseline (`Section 3.2`), and a concrete multi-agent Euclidean joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`. Numerical Julia simulation plots (`Figures 3.1–3.6`) and empirical parameter tables (`Tables 3.1` and `4.1`) are experimental illustrations rather than formal mathematical claims.
  - **Section 4** (Implementation & tolerance factors): active-agent count shrinkage, strict active-agent drop under mass redistribution, and the three tolerance operators (`tolm` mass pruning, `tolmerge` proximity mass merging with simplex preservation, and `tolres` residual stopping).
  - **Section 5** (Convergence & error analysis): Lemma 5.1 backtracking step-size lower bound, per-agent Armijo sufficient decrease, uniform range bound (Section 5.2, Eq. (5.4)), Proposition 5.2 gradient-norm series summability and upper bounds (Section 5.2, Eq. (5.5)), active-agent stabilization, vanishing minimizer gradients, Theorem 5.3 subsequential convergence to a band of stationary points with equal heights and full-sequence convergence when stationary values are distinct, and Theorem 5.4 exponential (`β = 2`, Polyak–Łojasiewicz) and algebraic (`β ∈ (1, 2)`, Łojasiewicz) convergence rates in the canonical regime.
  - **Statement discrepancies**: Three mathematical discrepancies in Section 5 of `arXiv:2404.00005` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Overview

- `Papers/arxiv_2404_00005.lean`: Root umbrella module re-exporting all six formalization modules.
- `Papers/arxiv_2404_00005/Algorithm.lean`: Swarm state, mass simplex, relative mass/height, step modulation, communication kernel, Armijo backtracking step size, continuous-time ODE mass conservation, and discrete `sbgdStep` / `sbgdRun` dynamics (Sections 2 and 4.1–4.2).
- `Papers/arxiv_2404_00005/StepSizeAndDescent.lean`: Active-agent elimination bounds, tolerance-factor operators (`defaultTolm`, `defaultTolmerge`, `defaultTolres`, `pruneSmallMass`, `mergeCloseAgents`, `IsWithinResidualTol`), Lemma 5.1 step-size lower bound, and per-agent sufficient decrease (Sections 4 and 5.1).
- `Papers/arxiv_2404_00005/BandConvergence.lean`: Range bound (Section 5.2, Eq. (5.4)), Proposition 5.2 gradient-norm summability (Section 5.2, Eq. (5.5)), active-set stabilization, gradient convergence, and Theorem 5.3 convergence to a band of stationary points with equal heights (Section 5.2).
- `Papers/arxiv_2404_00005/ConvergenceRate.lean`: Local Łojasiewicz (Section 5.3, Eq. (5.12)) and Polyak–Łojasiewicz (Section 5.3, Eq. (5.13)) conditions, discrete Riccati decay bound, and both branches (`β = 2` and `β ∈ (1, 2)`) of Theorem 5.4 (Section 5.3).
- `Papers/arxiv_2404_00005/BenchmarkAndExamples.lean`: Section 3 benchmark function analysis, Section 3.2 communication-free backtracking descent baseline, and a non-degenerate `EuclideanSpace ℝ (Fin 2)` joint witness.
- `Papers/arxiv_2404_00005/ErrataCounterexamples.lean`: Compiling counterexamples on genuine carriers for the three Section 5 statement discrepancies.

## Source Correspondence

| Compiled source (`Thesis.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Section 2.1–2.2 (`The agents`, `The step size protocol`) | `Swarm`, `IsSimplexMass`, `uniformMass`, `maxMass`, `relMass` | `Algorithm.lean` |
| Section 2.3 (Backtracking, Eqs. (2.1)–(2.2)) | `IsArmijoStep`, `stepModulation`, `defaultInitStep`, `backtrackStepCount`, `backtrackingStepSize` | `Algorithm.lean` |
| Section 2.4–2.5 (Relative heights Eq. (2.3), discrete SBGD update Eq. (2.4)) | `activeAgents`, `fMin`, `fMax`, `relHeight`, `commKernel`, `IsContinuousSwarmTrajectory`, `hasDerivAt_sum_continuousMass_eq_zero`, `massUpdate`, `positionUpdate`, `sbgdStep`, `sbgdRun`, `sum_massUpdate`, `isSimplexMass_massUpdate`, `massUpdate_max_eq_zero` | `Algorithm.lean` |
| Section 3 (Benchmark example) | `benchmarkObjective`, `benchmarkGrad`, `hasDerivAt_benchmarkObjective`, `benchmarkObjective_lower_bound`, `benchmarkObjective_upper_bound` | `BenchmarkAndExamples.lean` |
| Section 3.2 (Communication-free baseline) | `noCommStep`, `noCommRun`, `noCommStep_apply_le`, `noCommRun_apply_le` | `BenchmarkAndExamples.lean` |
| Section 4.1–4.3 (Algorithms 4.1–4.3, Eq. (4.1)) | `activeAgents_massUpdate_subset`, `card_activeAgents_massUpdate_lt`, `defaultTolm`, `defaultTolmerge`, `defaultTolres`, `pruneSmallMass`, `mergeCloseAgents`, `isSimplexMass_mergeCloseAgents`, `IsWithinResidualTol` | `StepSizeAndDescent.lean` |
| Section 5.1 (Lemma 5.1, Eqs. (5.1)–(5.3), descent property) | `armijo_of_hasLipschitzGrad_of_le`, `exists_armijo_of_hasLipschitzGrad`, `backtrackingStepSize_ge_of_hasLipschitzGrad`, `backtrackingStepSize_defaultInit_ge`, `backtrackingStepSize_defaultInit_armijo`, `sbgdStep_agent_descent`, `sbgdStep_apply_le` | `StepSizeAndDescent.lean` |
| Section 5.2, Range bound (Eq. (5.4)) | `sbgdRun_apply_le_fMax_init`, `sbgdMaxMassVal_sub_sbgdMinVal_le` | `BandConvergence.lean` |
| Section 5.2, Proposition 5.2 (Eq. (5.5)) | `bandConstant`, `stepGradTerm`, `sbgdMinVal_one_step_decrease`, `sbgd_gradient_series_summable`, `sbgd_tsum_min_grad_sq_le`, `sbgd_tsum_min_grad_sq_lt` | `BandConvergence.lean` |
| Section 5.2, Theorem 5.3 | `exists_stabilized_activeAgents`, `tendsto_norm_grad_sbgdMinPos`, `sbgdMinPos_subseq_critical_and_equal_heights`, `sbgdMinPos_tendsto_of_distinct_critical_values` | `BandConvergence.lean` |
| Section 5.3 (Łojasiewicz Eq. (5.12), Polyak–Łojasiewicz Eq. (5.13)) | `HasLojasiewiczOn`, `HasPolyakLojasiewiczOn`, `hasPolyakLojasiewiczOn_of_lojasiewicz_two` | `ConvergenceRate.lean` |
| Section 5.3, Theorem 5.4 (and Eq. (5.19)) | `canonicalMinStep`, `lojasiewiczRateConstant`, `sbgdMinVal_canonical_step_decrease`, `sbgdMinVal_pl_one_step`, `pl_contraction_factor_bounds`, `sbgdMinVal_pl_linear_rate`, `sbgdMinVal_pl_linear_rate_subseq`, `riccati_rpow_decay_bound`, `sbgdMinVal_lojasiewicz_sublinear_rate`, `sbgdMinVal_lojasiewicz_sublinear_rate_subseq` | `ConvergenceRate.lean` |
