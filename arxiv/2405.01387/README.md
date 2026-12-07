# Lexicographic Optimization: Algorithms and Stability (`arXiv:2405.01387`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Lexicographic Optimization: Algorithms and Stability*
- **Author(s)**: Jacob Abernethy, Robert E. Schapire, Umar Syed
- **Copyright**: Copyright © 2024 Jacob Abernethy, Robert E. Schapire, Umar Syed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.01387 (`arXiv:2405.01387v1`, 2024-05-02); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, theorems, propositions, lemmas, algorithms, and counterexamples of Jacob Abernethy, Robert E. Schapire, and Umar Syed, *Lexicographic Optimization: Algorithms and Stability* (`arXiv:2405.01387v1`, `2024-05-02`), in Lean 4 (`v4.36.0`, `module` system).

All Lean declarations are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. Six minor statement discrepancies between literal expressions in the source preprint and the sharp mathematical conclusions are documented in [Formalization Notes](#formalization-notes), accompanied by explicit Lean counterexamples and repaired theorems under standard Lean axioms.

## Canonical Shared Carriers & Library Structure

Paper-independent objects and textbook theorems are placed in `PaperLib` and reused alongside `TauCeti` and `Mathlib`:

- **`PaperLib.Optimization.Multiobjective.LexicographicMax`** (`namespace Multiobjective`): order-sorted coordinate maps `sortedCoord` (`3`-Lipschitz in `ℓ∞` via `abs_sortedCoord_sub_le`), sorted lexicographic preorder `lexSortedLe`, lexicographic maximum set `lexmaxSet`, asymmetric distortion `lexDistort`, compact existence `lexmaxSet_nonempty_of_isCompact`, convex uniqueness `lexmaxSet_subsingleton_of_convex`, progressive filling sets `lexPrefixConstraintSet` and `iterativeLexMaxSet` (with `iterativeLexMaxSet_zero_eq_lexmaxSet` and `mem_iterativeLexMaxSet_iff_forall_le`), and lexicographic stability `IsLexStable`.
- **Reused shared modules**: `TauCeti.Analysis.Convex.StdSimplex` (`Convexity.StdSimplex`), `PaperLib.Optimization.GameTheory.{Basic,ZeroSum}`, `PaperLib.Optimization.FirstOrder.Smoothness` (`TauCeti.HasLipschitzGrad`), `PaperLib.Optimization.FrankWolfe.LineSearch` (`Optimization.IsLinearMinOracle`, `Optimization.IsFrankWolfeSeq`), and `Mathlib.Analysis.InnerProductSpace.PiL2` (`EuclideanSpace ℝ (Fin n)`).

## Paper Modules (`Papers.arxiv_2405_01387`)

Every declaration in `Papers/arxiv_2405_01387.lean` and `Papers/arxiv_2405_01387/*.lean` lives inside `namespace Papers.arxiv_2405_01387`.

| Module | Key Declarations | Source Correspondence |
| :--- | :--- | :--- |
| `Papers.arxiv_2405_01387` (`Papers/arxiv_2405_01387.lean`) | Public re-export of all 7 paper modules | Full paper umbrella |
| `Basic` | `expLoss`, `setLInfNorm`, `expNegSetLInfNorm`, `IsNearExpLossMin`, `lexmaxSet_nonempty`, `lexmaxSet_unique`, `iterativeLexMaxSet_zero_eq`, `sortedCoord_lipschitz`, `sortedCoord_continuous`, `prefixMaxValue`, `mem_iterativeLexMaxSet_iff_forall_prefixMaxValue`, `nonCoordMin`, `fiberMaxValue`, `fiberMaxValue_le_prefixMaxValue`, `fiberMaxValue_le_prefixMaxValue_of_nonempty`, `exists_fiberMaxValue_gt_prefixMaxValue`, `concaveOn_nonCoordMin`, `fiberMaxValue_concave` | Equation (1), `‖X‖_∞` and `x_{c,γ}` (Section 2), Theorem 1, Theorem 2, Theorem 3, Theorem 11, Equation (9), Proposition 1, `f_I` and Equation (12), Proposition 2, Lemma 2 (concavity) |
| `RatesAndBounds` | `sortedCoord_sub_log_le_of_mem_lexPrefixConstraintSet`, `sortedCoord_le_sup_helper`, `lexDistort_tendsto_zero_of_isLexStable`, `lexDistort_singleton_zero_le`, `lexDistort_singleton_one_le`, `lexDistort_pair_zero_one_le`, `exists_thm_upper_literal_counterexample`, `twoSegment_sharp_lower_bound`, `twoSegment_not_isLexStable`, `lineSegment_slow_rate_lower_bound` | Theorem 5, Lemma 1, Theorem 6 (and instability), Theorem 7, Theorem 8 |
| `ConvexPolytopeStability` | `fiberMaxValue_lowerSemicontinuousOn_convexHull`, `isLexStable_convexHull_finset`, `lexDistort_tendsto_zero_of_convexHull_finset`, `compactNonStableSet`, `isCompact_compactNonStableSet`, `convex_compactNonStableSet`, `lexmaxSet_compactNonStableSet`, `mem_iterativeLexMaxSet_compactNonStableSet`, `not_isLexStable_compactNonStableSet` | Lemma 2 (lower semicontinuity), Theorem 4 (and Claims 1–2), polytope `L_c` convergence, Equation (3) compact convex non-stable counterexample |
| `ZeroSumMWU` | `IsZeroSumEquilibrium`, `isZeroSumEquilibrium_iff_isSaddlePointOn`, `isZeroSumEquilibrium_iff_isNashEquilibriumOn`, `exists_isZeroSumEquilibrium`, `IsColLexMaxStrategy`, `IsRowLexMinStrategy`, `exists_isColLexMaxStrategy`, `exists_isRowLexMinStrategy`, `IsColLexMaxStrategy.exists_equilibrium`, `isZeroSumEquilibrium_of_isRowLexMinStrategy_of_isColLexMaxStrategy`, `mwuWeights`, `IsMwuTrajectory`, `mwuAvgP`, `mwuAvgQ`, `exists_isMwuTrajectory`, `alg_mwu_init_not_mem_stdSimplex_of_ne`, `alg_mwu_init_argmax_iff` | Section 5.3 zero-sum matrix game & von Neumann minimax, Algorithm 2, lexicographic equilibria |
| `SyedCounterexample` | `syedCounterexampleMatrix`, `lexmaxSet_syedMatrix`, `isColLexMaxStrategy_syedMatrix_iff`, `syed_mwu_alternates_of_exp_gt`, `syed_mwu_alternates`, `syed_mwu_no_convergence_of_exp_gt`, `syed_mwu_no_convergence`, `not_tendsto_mwuAvgQ_syedMatrix`, `exists_syed_mwu_no_convergence` | Theorem 9 (informal summary of Syed (2010), Theorem 3.7) |
| `MultiplicativeWeights` | `logExpLoss`, `softmaxWeights`, `matrixFrobNormSq`, `isMinOn_logExpLoss_iff_isMinOn_expLoss`, `hasFDerivAt_logExpLoss`, `hasLipschitzGrad_logExpLoss`, `not_unnormalized_c_smooth_logExpLoss`, `logExpLoss_add_inner_le`, `convexOn_logExpLoss`, `mwu_eq_frankWolfe`, `mwu_logExpLoss_rate`, `image_mulVec_stdSimplex_eq_convexHull`, `isLexStable_image_mulVec_stdSimplex`, `mwu_isNearExpLossMin_eventually`, `mwu_lexDistort_eventually_lt` | Section 5.3 `H_c` smoothness, Theorem 10 (Frank–Wolfe equivalence with `η_t = c / t` and `O(c log T / T)` rate), and lexicographic convergence on polytopes `{M q : q ∈ Δ_n}` |
| `HartmanComparison` | `HartmanEpsDominates`, `IsHartmanLexApprox`, `hartmanSet`, `lexmaxSet_hartmanSet`, `lexDistort_hartmanSet_le_iff`, `isHartmanLexApprox_hartmanSet_iff`, `exists_hartman_lexDistort_separation` | Appendix C (Comparison with Hartman et al. (2023)) |

## Formalization Notes

The notes below record six minor statement discrepancies encountered while formalizing *Lexicographic Optimization: Algorithms and Stability* (`arXiv:2405.01387v1`, `2024-05-02`), together with Lean counterexamples and repaired statements proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2405_01387`.

---

### 1. Unbound index `k` in Theorem 7

- **Source statement**: Theorem 7 states that for all `n ≥ 2`, `X ⊆ ℝ^n`, `x* ∈ lexmax X`, `c > 0`, and `γ ∈ [0, 1)`,
  $$d_{\{1, 2\}}(x^* \mid x_{c, \gamma}) \le \frac{1}{c} \log\left(\frac{n - k + 1}{1 - \gamma}\right).$$
- **Discrepancy**: The index `k` is free on the right-hand side (`d_{\{1, 2\}}` already takes the maximum over `k ∈ {1, 2}`). Evaluating the formula at `k = 2` (the larger index in `{1, 2}`) gives `(1 / c) * log ((n - 1) / (1 - γ))`, which equals `0` when `n = 2` and `γ = 0`. For `n = 2`, `c = 1`, `γ = 0`, and `X = {(0, 0), (-1/2, 10)}`, the unique exact minimizer of `L_1` is `x_{1,0} = (-1/2, 10)` while `x* = (0, 0)`, yielding `d_{\{1, 2\}}(x* \mid x_{1,0}) = 1/2 > 0`.
- **Lean counterexample**: `Papers.arxiv_2405_01387.exists_thm_upper_literal_counterexample` (`Papers/arxiv_2405_01387/RatesAndBounds.lean`).
- **Sharp repair**: Individual coordinate bounds hold (`lexDistort_singleton_zero_le` with `n / (1 - γ)` and `lexDistort_singleton_one_le` with `(n - 1) / (1 - γ)`), and the sharp combined `{1, 2}` (`{0, 1}` 0-indexed) bound is `(1 / c) * log (n / (1 - γ))`, proved in `Papers.arxiv_2405_01387.lexDistort_pair_zero_one_le`.

---

### 2. Missing feasibility assumption in Proposition 2

- **Source statement**: Proposition 2 states that for `k ∈ [n]` and `I ⊆ [n]` with `|I| = k - 1`, `H_k(x) ≥ G_I(x)` for **all** `x ∈ ℝ^n`.
- **Discrepancy**: The proof invokes `σ_k(x) ≤ H_k(x)` and `σ_k(z) ≤ H_k(x)`, which requires `x ∈ X` (or `X_{k-1}(x) ≠ ∅`). Outside `X`, `X_{k-1}(x)` can be empty even when `X` is nonempty, compact, and convex and `G_I(x)` is finite: for `X = {(1, 0)}`, `I = {0}` (`k = 1` in `Fin 2`), and `x = (1, 100)`, we have `G_I(x) = 0 > -∞ = H_k(x)`.
- **Lean counterexample**: `Papers.arxiv_2405_01387.exists_fiberMaxValue_gt_prefixMaxValue` (`Papers/arxiv_2405_01387/Basic.lean`).
- **Sharp repair**: Both `Papers.arxiv_2405_01387.fiberMaxValue_le_prefixMaxValue` (under `x ∈ X`, which is all that the proof of Theorem 4 uses) and the sharper `Papers.arxiv_2405_01387.fiberMaxValue_le_prefixMaxValue_of_nonempty` (under `(lexPrefixConstraintSet X k.val x).Nonempty`) are proved in `Basic.lean`.

---

### 3. Initial weight dimension in Algorithm 2

- **Source statement**: Algorithm 2 initializes `p_1 ← (1/n, ..., 1/n)^⊤` for `M ∈ ℝ^{m × n}`.
- **Discrepancy**: Since `p_t` weights the `m` rows of `M`, `p_1 ∈ Δ_m` requires `1/m` in each of the `m` coordinates rather than `1/n`; whenever `m ≠ n`, `∑_{i=1}^m 1/n = m/n ≠ 1`, so `p_1 ∉ Δ_m`.
- **Lean verification & clarification**: `Papers.arxiv_2405_01387.alg_mwu_init_not_mem_stdSimplex_of_ne` proves `p_1 ∉ Δ_m` for `m ≠ n`, while `Papers.arxiv_2405_01387.alg_mwu_init_argmax_iff` shows that scaling `p_1` from `1/m` to `1/n` does not alter `arg max_{q ∈ Δ_n} p_1^⊤ M q` (and later iterates `p_{t+1}` are explicitly normalized by `Z_{t+1}`).

---

### 4. Row vs. column player in Theorem 9 (Syed (2010) summary)

- **Source statement**: Theorem 9 states that for a family of `3 × 4` matrices `M`, running Algorithm 2 with constant stepsize `η_t = η` causes `q̄_T` not to converge to a lexmax equilibrium strategy `"for the row player"`.
- **Discrepancy**: In the paper's notation (Section 5.3), `q̄_T ∈ Δ_n` (`n = 4`) is the averaged strategy of the **column player**, and `"lexmax equilibrium strategy"` is defined exclusively for the column player (`M q* ∈ lexmax X`, whereas the row player uses `"lexmin"`).
- **Lean formalization**: `Papers/arxiv_2405_01387/SyedCounterexample.lean` formalizes the counterexample family for the column player (`isColLexMaxStrategy_syedMatrix_iff`, `syed_mwu_no_convergence`, `not_tendsto_mwuAvgQ_syedMatrix`, and `exists_syed_mwu_no_convergence`).

---

### 5. Unnormalized smoothness constant of `H_c` (Section 5.3)

- **Source statement**: Section 5.3 states that `H_c` is `c`-smooth, i.e., `‖∇ H_c(q) - ∇ H_c(q')‖ ≤ c ‖q - q'‖` for all `q, q' ∈ Δ_n`, without normalizing by `M`.
- **Discrepancy**: Smoothness scales quadratically in `M`: taking `M = 2 I_2`, `c = 1`, `q = (1, 0)^⊤`, and `q' = (0, 1)^⊤` gives `‖∇ H_1(q) - ∇ H_1(q')‖_2 > ‖q - q'‖_2`.
- **Lean counterexample & sharp repair**: `Papers.arxiv_2405_01387.not_unnormalized_c_smooth_logExpLoss` refutes unnormalized `c`-smoothness, while `Papers.arxiv_2405_01387.hasLipschitzGrad_logExpLoss` proves the sharp Euclidean (`ℓ₂`) smoothness constant `c * ‖M‖_F²` (`c * matrixFrobNormSq M`), yielding the explicit rate `(2 * ‖M‖_F² * c * log T) / T` in `Papers.arxiv_2405_01387.mwu_logExpLoss_rate` (matching `O(c log T / T)` for fixed `M`).

---

### 6. Missing `M^⊤` in `∇ H_c` and `t = 0` alignment in the proof of Theorem 10

- **Source statement**: The proof of Theorem 10 writes `∇ H_c(q̄_{t-1}) ∝ -exp(-c M q̄_{t-1})` and initializes Frank–Wolfe with an arbitrary `q̄_0 ∈ Δ_n`.
- **Discrepancy**: By the chain rule, `∇_q H_c(q) = -M^⊤ softmax(-c M q) ∈ ℝ^n` rather than `-exp(-c M q) ∈ ℝ^m`, and matching Algorithm 2's initial uniform distribution `p_1 = (1/m, ..., 1/m)^⊤` corresponds to `q̄_0 = 0` (so that `-c M q̄_0 = 0` gives uniform softmax weights, and `q̄_t ∈ Δ_n` from `t ≥ 1` onward).
- **Lean verification**: `Papers.arxiv_2405_01387.hasFDerivAt_logExpLoss` establishes the exact gradient `-Mᵀ softmaxWeights M c q`, and `Papers.arxiv_2405_01387.mwu_eq_frankWolfe` establishes `p t = softmaxWeights M c (mwuAvgQ q t)` for all `t`, identical linear minimization oracles, and the exact Frank–Wolfe sequence `Optimization.IsFrankWolfeSeq` on `Δ_n` starting from `mwuAvgQ q 1 = q 0`.

## Verification

```bash
lake build PaperLib.Optimization.Multiobjective.LexicographicMax
lake exe runLinter --no-build PaperLib.Optimization.Multiobjective.LexicographicMax
lake exe module-system Papers.arxiv_2405_01387 PaperLib.Optimization.Multiobjective.LexicographicMax
lake exe axioms --module Papers.arxiv_2405_01387 PaperLib.Optimization.Multiobjective.LexicographicMax
```
