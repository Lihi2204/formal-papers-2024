# Formalization of `arXiv:2411.16745`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. V. Gasnikov, M. S. Alkousa, A. V. Lobanov, Y. V. Dorn, F. S. Stonyakin,
I. A. Kuruzov, and S. R. Singh, *On quasi-convex smooth optimization problems by a comparison
oracle*, `arXiv:2411.16745v1` (`mainFullpaper.tex`).

## Scope

All definitions, algorithms, lemmas, theorems, counterexamples, and non-vacuity witnesses in
`Papers/arxiv_2411_16745/` are formalized and proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorem axioms and no `sorry`s.

Five localized discrepancies in the source preprint (affecting the global gradient lower-bound
paraphrase in Definition 2.1, the stationary-point hypothesis in Lemma 2.2, the tournament slack
and binary-search branch direction in Algorithm 2, the global bounded-domain hypothesis in
Algorithms 3–4 and Lemma 4.3, and hardcoding `γ := ε` together with the `log(n δ / ε)` typo in
Algorithm 3 / Lemma 4.3 / Theorem 4.4) are formally shown not to hold as stated via counterexample in
`Counterexamples.lean` and amended so that every section result and the main
`O((n D² / ε²) log(n D / ε))` convergence and query-complexity theorem are proved in full. See
`## Formalization Notes` for details.

## Module Structure

- `Papers/arxiv_2411_16745.lean`: umbrella entry point importing all five submodules.
- `Papers/arxiv_2411_16745/Basic.lean`: Section 2 (`sect_basics`) — quasiconvexity
  (`QuasiconvexOn ℝ Set.univ f`), first-order characterization
  (`quasiconvexOn_iff_inner_grad_nonpos`), strict quasiconvexity (`IsStrictlyQuasiconvex`),
  Nesterov's auxiliary quantity (`nesterovV`) and suboptimality modulus (`nesterovModulus`),
  amended Lemma 2.2 (`sub_le_nesterovModulus_nesterovV_of_grad_ne_zero`,
  `sub_le_nesterovModulus_nesterovV_of_strictlyQuasiconvex`), compactness existence of a localized
  gradient lower bound (`exists_grad_lower_bound_on_closedBall`), and comparison oracles
  (`IsComparisonOracle`, `stdComparisonOracle`).
- `Papers/arxiv_2411_16745/GradientEstimation.lean`: Section 3 (`section_EGDbyComp`) —
  Algorithm 1 (`directionalPreference`), Algorithm 2 (`gdeDelta`, `gdeBinarySteps`, `gdeSign`,
  `gdeTournamentStep`, `gdeApproxMaxIdx`, `gdeBinarySearchStep`, `gdeAlpha`, `gdeRawAlpha`,
  `comparisonGDE`, `comparisonGDEQueries`), and Theorem 3.1 (`norm_comparisonGDE_eq_one`,
  `comparisonGDE_error_le`, `comparisonGDEQueries_le`).
- `Papers/arxiv_2411_16745/ApproxAdaptNGD.lean`: Section 4 — Algorithm 4 (`adaptiveStep`,
  `approxAdaptNGD`) and Lemma 4.2 (`approxAdaptNGD_min_nesterovV_le_sharp`,
  `approxAdaptNGD_min_nesterovV_le`, `exists_approxAdaptNGD_nesterovV_le`).
- `Papers/arxiv_2411_16745/ComparisonAdaNGD.lean`: Section 4 (`sect:quasicompamethod`) —
  Problem 4.1 (`IsApproxSolution`, `sub_le_nesterovModulus_of_isApproxSolution`), Algorithm 3
  (`comparisonAdaNGDNumIters`, `comparisonAdaNGDDelta`, `comparisonAdaNGD`,
  `comparisonAdaNGDQueries`), amended Lemma 4.3 (`comparisonAdaNGD_min_nesterovV_le`,
  `exists_comparisonAdaNGD_isApproxSolution`), and amended Theorem 4.4
  (`comparisonAdaNGDQueries_le`, `comparisonAdaNGD_rate`, `exists_gamma_comparisonAdaNGD_rate`).
- `Papers/arxiv_2411_16745/Counterexamples.lean`: compiling counterexamples for all five entries
  in `## Formalization Notes` and a concrete 2D non-vacuity instantiation (`nonvacuity_comparisonAdaNGD_fin_two`)
  showing joint satisfiability of the hypotheses of Theorem 4.4.

## Formalization Notes

This section records localized discrepancies encountered in the compiled LaTeX source
`mainFullpaper.tex` (`arXiv:2411.16745v1`) together with
compiling counterexamples and adjusted formulations proved under standard Lean axioms.

### 1. Global uniform gradient lower bound in Definition 2.1 (`def:quasiconvex`)

- **Location**: `mainFullpaper.tex:130-133` (`arXiv:2411.16745v1`).
- **Source statement**: After defining strict quasiconvexity as quasiconvexity together with
  `∀ y ∈ ℝ^n, f(y) > f^* ⟹ ‖∇ f(y)‖_* > 0`, the text adds the paraphrase:
  `∃ γ > 0, such that ‖∇ f(y)‖_* ≥ γ > 0, ∀ y ∈ ℝ^n`.
- **Note**: Every differentiable function on `ℝ^n` attaining a global minimum at `x_*`
  satisfies `∇ f(x_*) = 0`, so no global positive lower bound `γ > 0` can hold on all of `ℝ^n`.
- **Formal counterexample**:
  - `Papers.arxiv_2411_16745.not_exists_global_grad_lower_bound` (general impossibility at any
    global minimizer) and
  - `Papers.arxiv_2411_16745.counterexample_def_strictlyQuasiconvex_global_bound` (concrete 2D
    witness `f(x) = (1 / 2) ‖x‖²` on `EuclideanSpace ℝ (Fin 2)`).
- **Formalization**: Retain the non-vanishing gradient condition `f xStar < f y → g y ≠ 0` in
  `IsStrictlyQuasiconvex`, and derive a localized positive lower bound `γ > 0` on
  `Metric.closedBall xStar D ∩ {x | ε < nesterovV g x xStar}` via compactness when `xStar` is the
  unique global minimizer (`Papers.arxiv_2411_16745.exists_grad_lower_bound_on_closedBall`).

### 2. Stationary-point hypothesis in Lemma 2.2 (Nesterov's suboptimality lemma)

- **Location**: `mainFullpaper.tex:148-157` (`arXiv:2411.16745v1`).
- **Source statement**: For any quasiconvex `f` with global minimum `x_*`, every `y ∈ ℝ^n`
  satisfies `f(y) - f(x_*) ≤ ω(v_f(y, x_*))`, where `v_f(y, x_*) = 0` whenever `∇ f(y) = 0`
  (`eq:vfDef`, lines 137–143).
- **Note**: For a smooth quasiconvex function that is not strictly quasiconvex, a point
  `y` can satisfy `∇ f(y) = 0` while `f(y) > f(x_*)`. At such a point `v_f(y, x_*) = 0` and
  `ω(0) = 0 < f(y) - f(x_*)`.
- **Formal counterexample**: `Papers.arxiv_2411_16745.counterexample_nesterov_lemma` constructs a
  `6`-smooth quasiconvex function on `EuclideanSpace ℝ (Fin 2)` (`f(x) = hermiteStep(x₀)`) with
  global minimizer `0` and stationary point `y = e₀` satisfying
  `nesterovModulus f 0 (nesterovV g y 0) = 0 < 1 = f y - f 0`.
- **Formalization**: Require either `g y ≠ 0`
  (`Papers.arxiv_2411_16745.sub_le_nesterovModulus_nesterovV_of_grad_ne_zero`) or strict
  quasiconvexity (`Papers.arxiv_2411_16745.sub_le_nesterovModulus_nesterovV_of_strictlyQuasiconvex`).

### 3. Step 3 tournament slack and Step 4 binary-search update in Algorithm 2 (`alg:comparison-GDE`)

- **Location**: `mainFullpaper.tex:206` and `mainFullpaper.tex:210-213` (`arXiv:2411.16745v1`).
- **Source statements**:
  1. Line 206 claims the sequential pairwise tournament outputs `i*` satisfying
     `g_{i*} ≥ max_{1 ≤ i ≤ n} {g_i - √2 Δ}`.
  2. Line 210 updates the binary search midpoint `α_i` from `1 / 2` to `3 / 4` when
     `α_i g_{i*} - g_i ≥ -√2 Δ`, and to `1 / 4` when `α_i g_{i*} - g_i ≤ √2 Δ`, claiming
     `g_i - √2 Δ ≤ α_i g_{i*} ≤ g_i + √2 Δ` upon termination.
- **Discrepancies**:
  1. Sequential pairwise comparisons accumulate up to `√2 Δ` slack per round, giving a worst-case
     gap of `(n - 1) √2 Δ` rather than `√2 Δ` for `n ≥ 3`.
  2. The binary-search update branches are inverted: when `α_i g_{i*} - g_i ≥ -√2 Δ`, `α_i` is
     approximately too large and must decrease (moving to `[l, m]`, e.g. `1 / 4`), whereas when
     `α_i g_{i*} - g_i ≤ √2 Δ`, `α_i` must increase (moving to `[m, u]`, e.g. `3 / 4`).
- **Formal counterexamples**:
  - `Papers.arxiv_2411_16745.counterexample_gde_tournament_sqrt2` (`1`-smooth quadratic on `ℝ³`
    at `0` where the tournament selects `i* = 2` with `g₂ = 8 < 10 - √2 = g₀ - √2 Δ`).
  - `Papers.arxiv_2411_16745.counterexample_gde_binarySearch_swapped_branch` (`1`-smooth strictly
    quasiconvex quadratic `f(x) = (1 / 2) ‖x‖²` on `ℝ²` at `x = (100, 0)` where the swapped update
    drives `α₁` into `[1 / 2, 1]`, violating `α₁ g_{i*} ≤ g₁ + √2 Δ`).
- **Formalization**: Use the true tournament slack `(n - 1) √2 Δ` (`gdeApproxMaxIdx_spec`) and the
  correct binary-search branch direction (`gdeBinarySearchStep`). With the paper's exact parameter
  `Δ = δ γ / (4 n^(3/2))` and `⌈log₂(γ / Δ) + 1⌉` binary-search steps, Theorem 3.1
  (`comparisonGDE_error_le`, `comparisonGDEQueries_le`) holds in full.

### 4. Global bounded-domain condition `‖x - x_*‖ ≤ D, ∀ x ∈ ℝ^n` in Algorithms 3–4 and Lemma 4.3

- **Location**: `mainFullpaper.tex:245`, `mainFullpaper.tex:262`, and `mainFullpaper.tex:341`
  (`arXiv:2411.16745v1`).
- **Source statement**: Algorithms 3 and 4 and Lemma 4.3 state `D > 0` such that
  `‖x - x_*‖ ≤ D; ∀ x ∈ ℝ^n`.
- **Note**: For any `n ≥ 1`, `ℝ^n` is unbounded, so `∀ x ∈ ℝ^n, ‖x - x_*‖ ≤ D` is
  unsatisfiable and would make the theorems vacuous.
- **Formal counterexample**: `Papers.arxiv_2411_16745.not_exists_global_diameter_bound`.
- **Formalization**: Require the iterate-wise bound `∀ k < N, ‖x_k - x_*‖ ≤ D`, which matches the
  paper's abstract (line 80) and introduction (line 92), and is sufficient for Lemma 4.2,
  Lemma 4.3, and Theorem 4.4.

### 5. Hardcoded `γ := ε` in Algorithm 3, Lemma 4.3, and Theorem 4.4 (and `log(n δ / ε)` typo)

- **Location**: `mainFullpaper.tex:246`, `mainFullpaper.tex:340-353`, and
  `mainFullpaper.tex:358-382` (`arXiv:2411.16745v1`).
- **Source statements**: Algorithm 3 (line 246) hardcodes `γ := ε` as a lower bound on
  `‖∇ f(x)‖_*`; Lemma 4.3 (line 347) and Theorem 4.4 (line 369) invoke `Comparison-GDE` with
  `γ = ε`; and Theorem 4.4 (line 361) prints `log(n δ / ε)` instead of `log(n D / ε)` (compare
  the proof at line 380 and the abstract at line 80).
- **Note**: Hardcoding `γ := ε` does not guarantee `‖∇ f(x_k)‖ ≥ γ` even on an `L`-smooth
  strictly quasiconvex objective with a unique global minimizer and bounded iterates. When
  `L` is small relative to `ε / D`, the `DP` step size `2 Δ / L` becomes large enough that
  `Comparison-GDE` produces reversed signs and `Comparison-AdaNGD` oscillates away from `x_*`
  without ever achieving `v_f(x_k, x_*) ≤ ε`.
- **Formal counterexample**: `Papers.arxiv_2411_16745.counterexample_comparisonAdaNGD_hardcoded_gamma`
  exhibits `f(x) = (L / 2) ‖x‖²` on `EuclideanSpace ℝ (Fin 1)` with `L = 1 / 9280000`, `D = 2000`,
  `ε = 1`, `xStar = 0`, `x₁ = (-580) • e₀`, and `stdComparisonOracle f`: every standing and
  amended hypothesis holds (`L`-smooth, strictly quasiconvex, unique global minimizer,
  `δ = ε / (2 D) ≤ 1`, and `‖x_k - 0‖ ≤ D` for all `k`), yet `v_f(x_k, 0) ≥ 2 > ε` for every
  `k : ℕ`.
- **Formalization**: Parameterize Algorithm 3 (`comparisonAdaNGD`) by a localized positive lower
  bound `γ > 0` holding on `closedBall xStar D ∩ {v_f > ε}` (whose existence is proved by
  compactness in `exists_grad_lower_bound_on_closedBall` and discharged in
  `exists_gamma_comparisonAdaNGD_rate`), use integer iteration budget `N = ⌈18 D² / ε²⌉`, and
  state the total query bound with `log₂(2 n D / ε) + 1` matching `O((n D² / ε²) log(n D / ε))`
  (proof line 380). Note also that in the intermediate Abel summation display in the proof of
  Lemma 4.2 (line 314), the boundary term `-‖x_{N+1} - x_*‖² / (2 h_N)` is nonpositive rather than
  positive, which yields the sharper leading constant `√2 D / √N + δ D`
  (`approxAdaptNGD_min_nesterovV_le_sharp`) and implies the paper's `3 D / √(2 N) + δ D` bound
  (`approxAdaptNGD_min_nesterovV_le`).

## Source & Attribution

- **Title**: *On quasi-convex smooth optimization problems by a comparison oracle*
- **Author(s)**: A. V. Gasnikov, M. S. Alkousa, A. V. Lobanov, Y. V. Dorn, F. S. Stonyakin, I. A. Kuruzov, S. R. Singh
- **Copyright**: Copyright © 2024 A. V. Gasnikov, M. S. Alkousa, A. V. Lobanov, Y. V. Dorn, F. S. Stonyakin, I. A. Kuruzov, S. R. Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.16745 (`arXiv:2411.16745v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
