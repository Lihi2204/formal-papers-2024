# Formalization of `arXiv:2405.18926v2`: *Newton Method Revisited: Global Convergence Rates up to $\mathcal{O}(k^{-3})$ for Stepsize Schedules and Linesearch Procedures*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries, algorithm analyses, and benchmark objective characterizations from:

- **Title**: *Newton Method Revisited: Global Convergence Rates up to $\mathcal{O}\left(k^{-3}\right)$ for Stepsize Schedules and Linesearch Procedures*
- **Authors**: Slavomír Hanzely, Farshed Abdukhakimov, Martin Takáč
- **Source**: `arXiv:2405.18926v2` (`https://arxiv.org/abs/2405.18926`, `UN.tex`)

## Source & Attribution

- **Title**: *Newton Method Revisited: Global Convergence Rates up to $\mathcal {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures*
- **Author(s)**: Slavomír Hanzely, Farshed Abdukhakimov, Martin Takáč
- **Copyright**: Copyright © 2024 Slavomír Hanzely, Farshed Abdukhakimov, Martin Takáč (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18926 (`arXiv:2405.18926v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Namespace & Carriers**: Every declaration resides in `namespace Papers.arxiv_2405_18926` over finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin d)`, built on canonical `Mathlib` calculus/convexity/inner-product APIs and `PaperLib.Optimization.TrustRegion.QuadraticModel`.
- **Theoretical Scope**: Covers 100% of the mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, and algorithm analyses in Sections 1–6 and Appendices B–G of `UN.tex` (`arXiv:2405.18926v2`), together with mathematical characterizations of all three Section 7 experiment objectives (`logisticRegressionObj`, `polytopeFeasibilityObj`, `rosenbrockObj`) and joint non-vacuity instantiation of Theorems 3–8 (including Theorem 6 / Appendix G Theorem 8 and Theorem 7), Theorem 10, Corollaries 1–2, and Definitions 2–3 on a concrete non-quadratic 2D regularized binary logistic regression objective (`sampleLogisticObj`). Empirical runtime benchmarks and numerical plot curves (Figures 1–4 in Section 7 and Appendix A) are experimental measurements rather than mathematical theorems.
- **Statement Repairs**: Several source inequalities and side conditions in `arXiv:2405.18926v2` require repaired constants, directions, or standing hypotheses; each discrepancy is documented with a compiling genuine-carrier counterexample and sharp repaired theorem under `## Formalization Notes` below.

## Module Map

| Module | `UN.tex` (`arXiv:2405.18926v2`) Coverage |
| :--- | :--- |
| `Papers/arxiv_2405_18926.lean` | Umbrella export of all 20 top-level formalization modules (re-exporting all 31 submodule files) |
| `LocalNorms.lean` | Section 1.2, Section 1.4 (Lemma 2), Section 3.3 (Lemma 5), Section 4 (Assumption 1): SPD operators, `HasPosDefHessian`, `localNorm`, `localDualNorm`, `newtonDir`, `secondOrderTaylor`, `levelSetDiam`, `HasBoundedLevelSet`, `HasBoundedHessianChange`, Lemma 2, Lemma 5 |
| `RegularizedStepsize.lean` | Section 1.3 (Eq. (4)), Section 1.4, Section 3 (Theorem 1), Appendix C, Appendix E: `regTaylorModel`, `rootStepsize`, Theorem 1, AICN cubic stepsize analysis, unbounded stepsizes |
| `RateLemma.lean` | Section 4 (Lemma 6): `HasOneStepDecrease`, telescoping dual-norm sum, repaired Lemma 6 + counterexample |
| `HolderDefs.lean`, `HolderTaylorBounds.lean`, `HolderBounds.lean` | Section 1.4 (Lemma 1), Section 3.1 (Definition 1, Proposition 1), Appendix D: `IsLocalHessianHolder`, `IsLocalThirdDerivHolder`, general `p : ℕ` `IsLocalHolderSmooth`, `IsLocalHolderSmoothQ`, log-convexity, Taylor remainder bounds, Proposition 1, Lemma 1 |
| `RootNewton.lean` | Sections 3.2–3.3 (Lemmas 3–4, Theorem 2, Algorithm 1), Appendix D (Lemma 8), and Corollary 3: Lemmas 3–4, Corollary 3, Theorem 2, Algorithm 1 (`rnSeq`), Lemma 8 + counterexamples |
| `UniversalBacktrackingDefs.lean`, `UniversalBacktracking.lean` | Section 5 (Algorithm 2), Section 6 (Lemma 7, Theorem 5): Algorithm 2 (`unSeq`), `universalParam`, Lemma 7, oracle complexity, Theorem 5 + counterexamples |
| `SelfConcordant.lean`, `ConvergenceRN.lean` | Section 4 (Proposition 2, Theorem 3, Theorem 4): strong-convexity and self-concordance Hessian stability, Proposition 2, Theorem 3, Theorem 4 + counterexample |
| `Linesearch.lean` | Section 5 (Eq. (24), Corollary 1): Newton line-search segments, `GRLS` (`grlsSeq`), Corollary 1 |
| `GreedyStep.lean`, `GreedyLowerBounds.lean`, `GreedyDecreaseBase.lean`, `GreedyDecrease.lean` | Section 5 (Eq. (27), Corollary 2): `IsGreedyNewtonStep`, `greedyStep`, `greedySeq`, Greedy Newton one-step decrease (`3 / 5 ≤ c_bar`), `rnStep` bound (`0 < c_bar`), and threshold decrease/contraction bounds (`p ∈ {2, 3}`) |
| `GreedyLinesearch.lean` | Section 5 (Corollary 2): unconditional Corollary 2 across all `0 ≤ c_bar` (`suboptimality_le`, `suboptimality_le_ciInf`, `suboptimality_greedySeq_le_ciInf`, `suboptimality_le_of_segment_bound`) and small-`c_bar` counterexample (`exists_counterexample_greedy_decrease_small_c_bar`) |
| `GreedyAppendix.lean` | Appendix B (Eq. (32)): decrease ratio comparison, segment dual-norm bounds, Remarks 1–3 + counterexamples |
| `StarConvexityDefs.lean`, `ThirdOrderOptamiTaylor.lean`, `ThirdOrderOptamiModel.lean`, `StarConvexity.lean` | Section 6 (Definition 3, Theorem 7), Appendix F: `IsUniformlyStarConvex`, `localThirdOrderTaylor`, `IsThirdOrderOptamiSeq`, `starConvexRateRoot`, Theorem 7 |
| `StarConvexityWitnesses.lean` | Section 6 & Appendix F: quadratic witness `isUniformlyStarConvex_half_norm_sq` and 4 compiling Theorem 7 / Appendix F discrepancy counterexamples |
| `RelativeSize.lean` | Section 6 (Definition 2), Appendix G (Lemma 9 and gradient-norm suboptimality bound): `bregmanSymm`, `bregmanMax`, `relativeSize`, `HasBoundedRelativeSize`, log-convexity, Remarks 1–2, Lemma 9 |
| `RelativeSizeStep.lean`, `RelativeSizeDoikov.lean`, `RelativeSizeLinear.lean` | Section 6 (Theorem 6), Appendix G (Lemma 10, Theorem 8, Theorem 9, Theorem 10): Lemma 10, Theorems 6 & 8, Theorem 9, Theorem 10, and `RN`/`UN`/`GRLS`/`GN` linear rate specializations |
| `RelativeSizeCounterexamples.lean` | Section 6 & Appendix G: 4 compiling counterexamples for Lemma 10, Theorem 9, and Theorem 10 `γ`-placement |
| `TheoremEightCounterexamples.lean` | Appendix G (Theorem 10): 3 compiling exact-`relativeSize` counterexamples for Theorem 10 (`ε > f_m^*`, inverted bracket, and `s = q` missing Stage 1 term) |
| `Benchmarks.lean` | Section 7 (Logistic regression, Eq. (28), Eq. (29)): smoothness, convexity, minimizer, and non-quadratic/non-convexity theorems for the three Section 7 experiment objectives |
| `LogisticWitness.lean` | Section 7 (Logistic regression): eigenvalue-based Bregman/relative-size bounds and unconditional joint instantiation of Theorems 3–8 and 10, Corollaries 1–2, and Definitions 2–3 on `sampleLogisticObj` |

## Formalization Notes

During formalization of `UN.tex` (`arXiv:2405.18926v2`), we identified and repaired the following statement discrepancies. Every declaration referenced below resides in `namespace Papers.arxiv_2405_18926`; for each statement discrepancy, the Lean formalization commits a compiling standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) counterexample on genuine `HasPosDefHessian` / `EuclideanSpace ℝ (Fin d)` carriers satisfying all standing paper assumptions alongside the sharp repaired theorem and all downstream proofs.

**Legacy declaration naming note**: Some counterexample and witness declaration names (and the filename `TheoremEightCounterexamples.lean`) retain pre-compilation statement numbers from reading the `.tex` source before LaTeX counter resolution. Their correspondence to the compiled `arXiv:2405.18926v2` numbering is:

- `_lemma_ten_` (`exists_counterexample_lemma_ten_theta_lower_bound`) → compiled **Lemma 8** (Appendix D)
- `_lemma_nine_` (`exists_counterexample_lemma_nine_next_norm`) → compiled **Lemma 10** (Appendix G)
- `_theorem_six_` (`sampleLogisticObj_theorem_six`) → compiled **Theorem 7** (uniform star-convexity global superlinear rate)
- `_theorem_seven_` (`exists_counterexample_theorem_seven_gamma_numerator`, `exists_counterexample_theorem_seven_gt_gamma_numerator`) → compiled **Theorem 9** (Appendix G)
- `_theorem_eight_` (`exists_counterexample_theorem_eight_gamma_numerator`, `exists_counterexample_theorem_eight_eps_gt_fm_star`, `exists_counterexample_theorem_eight_inverted_bracket`, `exists_counterexample_theorem_eight_limit_missing_stage_one`, and `TheoremEightCounterexamples.lean`) → compiled **Theorem 10** (Appendix G)

### 1. Cubic Regularization Normalization Factor `2` (Eq. (4), Table 1)

- **Source location**: `UN.tex`, Section 1.3 (lines 117–129, Eq. (4)) and Section 3 Table 1 note (2) (lines 332 and 350), `arXiv:2405.18926v2`.
- **Observation**:
  1. Lines 117–120 minimize the cubic model $\Phi_x(y) + \frac{\sigma}{3}\|y - x\|_x^3$ (`regTaylorModel f σ 1 x`), whose first-order optimality polynomial is $1 - \alpha - \alpha^2 \sigma \|\nabla f(x)\|_x^* = 0$ with unique positive root $\frac{2}{1 + \sqrt{1 + 4\sigma \|\nabla f(x)\|_x^*}}$ (`rootStepsize_one_eq_aicnStepsize_two_mul`). Line 128 (Eq. (4)) instead quotes $\frac{2}{1 + \sqrt{1 + 2\sigma \|\nabla f(x^k)\|_{x^k}^*}}$ (`aicnStepsize f σ x`), which corresponds to the $\frac{\sigma}{6}\|y - x\|_x^3$ scaling of Hanzely et al. (2022) (`regTaylorModel f (σ / 2) 1 x`).
  2. Table 1 note (2) (line 350) writes the rationalized AICN stepsize as $\frac{-1 + \sqrt{1 + L_{2,1} g_x}}{L_{2,1} g_x}$, omitting the factor `2` inside the square root that appears in Footnote 2 (line 123).
- **Lean witness & repair** (`RegularizedStepsize.lean`):
  - `rootStepsize_one_lt_aicnStepsize_of_pos`, `exists_hasPosDefHessian_rootStepsize_one_ne_aicnStepsize`, and `aicnStepsize_gt_unscaled_rationalized`;
  - Exact correspondences: `rootStepsize_half_sigma_one_eq_aicnStepsize`, `isMinOn_regTaylorModel_half_sigma_one_aicn`, `rootStepsize_one_eq_aicnStepsize_two_mul`, and `aicnStepsize_eq_rationalized`.

### 2. Omitted Factor `1 / 2` in Corollary 3 Proof

- **Source location**: `UN.tex`, Appendix (Corollary 3, line 1652, and proof of Theorem 2, line 1682), `arXiv:2405.18926v2`.
- **Observation**: Substituting `c₁ = 1` from Lemma 3 into Eq. (17) (`1 / (2 c₁ θ_k)`) yields $\frac{1}{2\theta_k}$ rather than $\frac{1}{\theta_k}$ on line 1652, and likewise halves the leading constant in line 1682 (while line 1688 and Theorem 2 line 455 include the `1 / 2` / `1 / 12` factor).
- **Lean witness & repair** (`RootNewton.lean`):
  - Counterexample: `exists_counterexample_corollary_three_missing_half` (`f(t) = (3/4) t^2 + 6\pi t - (1/2) \cos t` on `EuclideanSpace ℝ (Fin 1)`);
  - Repaired statement: `IsLocalHessianHolder.dampedNewton_decrease_ge_doikov`.

### 3. Direction of the Regularization Bound in Lemma 8

- **Source location**: `UN.tex`, Appendix D (Lemma 8, line 1114), `arXiv:2405.18926v2`.
- **Observation**: Line 1114 asserts that for $\nu > 0$, a lower bound $\theta_k \ge \|\nabla f(x^k)\|_{x^k}^{*\varepsilon}$ ($\varepsilon > 0$) with bounded Hessian change guarantees superlinear local gradient convergence from line 1102. Because $(\theta_k + C \alpha_k^\nu g_k^\nu)\alpha_k \ge \frac{\theta_k}{1 + \theta_k}$, a constant schedule $\theta_k = 1$ satisfies $\theta_k \ge g_k^\varepsilon$ whenever $g_k \le 1$ yet gives only linear convergence $g_{k+1} = \frac{1}{2} g_k$ on $\frac{1}{2}\|x\|_2^2$. Replacing the lower bound by an upper bound $\theta_k \le C \|\nabla f(x^k)\|_{x^k}^{*\varepsilon}$ ($\varepsilon > 0$) yields superlinear contraction.
- **Lean witness & repair** (`RootNewton.lean`):
  - Counterexample: `exists_counterexample_lemma_ten_theta_lower_bound`;
  - Repaired statement: `IsLocalHessianHolder.localDualNorm_next_le_superlinear`.

### 4. Placement of the Hessian-Change Constant `γ` (Lemma 6, Theorems 4–6 and 8–10, Corollaries 1–2)

- **Source location**: `UN.tex`, lines 525, 533, 559, 588, 649, 677, 1318–1325, 1337, 1355–1362, 1774, and 1792, `arXiv:2405.18926v2`.
- **Observation**: Assumption 1 (line 489) defines $0 < \gamma \le \frac{\|\nabla f(x^{k+1})\|_{x^k}^{*2}}{\|\nabla f(x^{k+1})\|_{x^{k+1}}^{*2}}$ (e.g., $\gamma = \mu / L \le 1$ on $\mu$-strongly convex, $L$-smooth objectives, line 494). In the telescoping arithmetic-geometric mean step (Appendix proof of Lemma 6, line 1774, and likewise lines 1337, 1385), bounding $\prod_{t=0}^{n-1} \frac{\|\nabla f(x^{t+1})\|_{x^t}^{*2}}{\|\nabla f(x^t)\|_{x^t}^{*2}}$ from below introduces $\gamma$ in the numerator of the telescoping lower bound, which becomes $\gamma^{-1}$ in the denominator of the telescoping inequality and therefore $\gamma^{-1}$ (not $\gamma$) in the upper rate bounds of Lemma 6, Theorem 4, Corollaries 1–2, Theorem 5, Theorem 6 / Appendix G Theorem 8, Theorem 9, and Theorem 10. (In addition, Lemma 6 lines 525, 1780, and 1792 print $\exp(-k/4)$ in place of $\exp(-n/4)$.)
- **Lean witnesses & repairs**:
  - Counterexamples: `exists_counterexample_lemma_six_gamma_numerator` (`RateLemma.lean`), `exists_counterexample_theorem_four_gamma_numerator` (`ConvergenceRN.lean`), `exists_counterexample_theorem_seven_gamma_numerator` and `exists_counterexample_theorem_seven_gt_gamma_numerator` (`RelativeSizeCounterexamples.lean`), and `exists_counterexample_theorem_eight_gamma_numerator` (`RelativeSizeCounterexamples.lean`).
  - Repaired theorems: `suboptimality_le_of_one_step_decrease` (`RateLemma.lean`), `IsLocalHolderSmoothQ.suboptimality_rnSeq_le` (`ConvergenceRN.lean`), `IsGRLSSeq.suboptimality_le` (`Linesearch.lean`), `IsGreedyNewtonSeq.suboptimality_le` (`GreedyLinesearch.lean`), `suboptimality_unSeq_le` (`UniversalBacktracking.lean`), and `sub_min_le_of_linrate_lt`, `linrate_one_gt_of_one_step_decrease`, `linrate_one_eq_of_one_step_decrease` (`RelativeSizeDoikov.lean`), `linrate_two_lt_of_one_step_decrease`, `linrate_two_eq_of_one_step_decrease` (`RelativeSizeLinear.lean`).

### 5. Universal Backtracking Parameter Conflation & Initial Condition (Algorithm 2, Lemma 7, Theorem 5)

- **Source location**: `UN.tex`, Section 5 Algorithm 2 (line 597) and Section 6 (Lemma 7, Theorem 5, lines 629–652, 1829–1862), `arXiv:2405.18926v2`.
- **Observation**:
  1. The macro `\cbound` ($\gamma$) denotes both the Hessian-change lower bound in Assumption 1 and the backtracking multiplier $c > 1$ in Algorithm 2 (also written $c$ in $\log_c$ on lines 640 and 1842–1844). In the $j_k = 0$ branch of Lemma 7 (`UN.tex`, lines 1828–1835), preserving $\sigma_{k+1} = \sigma_k / c \le \mathcal{H}(x^k)$ from $\sigma_k \le \mathcal{H}(x^{k-1})$ and $g_k / g_{k-1} \le 2 / \sqrt{\gamma}$ (proof of Lemma 7) requires $(\max(1, 2/\sqrt{\gamma}))^\beta \le c$, rather than arbitrary $c > 1$. Separating $c$ and $\gamma$ and propagating $\gamma^{-1}$ replaces $4\gamma^2(q-1)$ on line 649 by $4 c \gamma^{-1} (q - 1)$. (On line 1844, `\univ{\normMd{x^{k-1}}{x^{k-1}}}` is a typographical nesting for `\univ{x^{k-1}}`.)
  2. Theorem 5 (`UN.tex`, lines 644–652) omits the initial condition $0 < \sigma_0 \le \mathcal{H}(x^0)$ assumed in Lemma 7; without $\sigma_0 \le \mathcal{H}(x^0)$, an oversized $\sigma_0$ causes Theorem 5's rate bound to fail.
- **Lean witnesses & repairs** (`UniversalBacktracking.lean`):
  - Counterexamples: `exists_counterexample_lemma_seven_small_backtracking_factor` (smooth strictly convex objective with $1 < c < (2/\sqrt{\gamma})^\beta$ violating $\sigma_2 \le \mathcal{H}(x^1)$) and `exists_counterexample_theorem_five_large_sigma_zero` (on $\frac{1}{2}\|z\|_2^2$ with $\sigma_0 > \mathcal{H}(x^0)$);
  - Repaired statements: `unSigmaSeq_succ_le_universalParam`, `unTotalCalls_le`, and `suboptimality_unSeq_le`.

### 6. Greedy Newton Corollary 2 & Appendix B

- **Source location**: `UN.tex`, Section 5 (Corollary 2, lines 585–590) and Appendix B (lines 937–1018), `arXiv:2405.18926v2`.
- **Observations**:
  1. **Sign reversal on negative differences** (`UN.tex`, lines 939–940): Since $f(y) - f(x^k) \le 0$, replacing $\|\nabla f(y)\|_{x^k}^{*2}$ by the larger $\bar{c}^2 \|\nabla f(x^k)\|_{x^k}^{*2}$ requires multiplying the LHS by $\bar{c}^2$ (reversing the printed inequality): $\bar{c}^2 \frac{f(y) - f(x^k)}{\|\nabla f(y)\|_{x^k}^{*2}} \le \frac{f(y) - f(x^k)}{\|\nabla f(x^k)\|_{x^k}^{*2}}$. Witnessed by `exists_counterexample_appendix_b_sign_reversal`; repaired in `greedy_decrease_ratio_ge` (`GreedyAppendix.lean`).
  2. **Reversed monotonicity in Eq. (32)** (`UN.tex`, line 980): When $\|\nabla f(x^k)\|_{x^k}^* \le \|\nabla f(x^0)\|_{x^0}^*$, taking reciprocals yields $(1 + \theta(x^0))^{-1} \le (1 + \theta(x^k))^{-1}$ rather than the opposite direction printed on line 980. Witnessed by `exists_counterexample_appendix_b_aup_limit`; repaired in `aup_limit_inv_le_of_dualNorm_le` (`GreedyAppendix.lean`).
  3. **Missing factor `2` in Remark 3** (`UN.tex`, lines 1010–1015): For $L_{2,0}$-Hölder objectives with $1 \le L_{2,0}$, the damped Newton gradient bound is $|1 - \alpha| + L_{2,0} \alpha$ rather than $|1 - \alpha| + \frac{L_{2,0}}{2} \alpha$. Witnessed by `exists_counterexample_appendix_b_remark_three_half`; repaired in `localDualNorm_dampedNewton_zero_le` and `localDualNorm_newtonSegmentOn_zero_le` (`GreedyAppendix.lean`).
  4. **Additional condition notes**:
     - The single-step inequality (`IsGreedyNewtonStep.decrease_ge` and `IsGreedyNewtonSeq.hasOneStepDecrease` in `GreedyDecreaseBase.lean`) holds for `3 / 5 ≤ c_bar` and genuinely fails when `0 < c_bar < 3 / 5`, as witnessed on a 1D quartic-perturbed quadratic in `exists_counterexample_greedy_decrease_small_c_bar` (`GreedyLinesearch.lean`); for general `0 < c_bar` at a single step, `IsGreedyNewtonStep.decrease_ge_of_rnStep_bound` compares against `rnStep`.
     - Globally along any `IsGreedyNewtonSeq`, Corollary 2 (`IsGreedyNewtonSeq.suboptimality_le`, `IsGreedyNewtonSeq.suboptimality_le_ciInf`, and `suboptimality_greedySeq_le_ciInf` in `GreedyLinesearch.lean`) nevertheless holds unconditionally for every `0 ≤ c_bar` via a prefix/suffix split at threshold `θ_* = 9 / 5` (`p = 2`) or `θ_* = 59 / 50` (`p = 3`, using `p2_decrease_ge_of_theta_ge`/`p2_dualNorm_contraction_of_theta_lt` and `p3_decrease_ge_of_theta_ge`/`p3_dualNorm_contraction_of_theta_lt` in `GreedyDecrease.lean`), as well as under the full-segment bound of Appendix B (`IsGreedyNewtonSeq.suboptimality_le_of_segment_bound`).
     - In Appendix B Remark 2 (`UN.tex`, line 998), the upper bound $\le \max_{\alpha \in \{\underline{\alpha}, \overline{\alpha}, 1\}} \varphi(\alpha)$ holds for all $0 \le \underline{\alpha} \le \overline{\alpha}$ (`IsLocalHessianHolder.localDualNorm_newtonSegmentOn_le_max`), while exact equality $\sup_{\alpha \in [\underline{\alpha}, \overline{\alpha}]} \varphi(\alpha) = \max_{\alpha \in \{\underline{\alpha}, \overline{\alpha}, 1\}} \varphi(\alpha)$ requires $\underline{\alpha} \le 1 \le \overline{\alpha}$ (`sSup_hessianSegmentBound_eq_max` in `GreedyAppendix.lean`).

### 7. Global Superlinear Rate Under Uniform Star-Convexity (Theorem 7, Appendix F)

- **Source location**: `UN.tex`, Section 6 (Theorem 7, lines 699–711) and Appendix F (lines 1136–1171), `arXiv:2405.18926v2`.
- **Observations** (all witnessed in `StarConvexityWitnesses.lean` and repaired in `StarConvexity.lean`):
  1. **Algorithm mismatch at `p = 2`**: Appendix F (`UN.tex`, lines 1139–1143) assumes the model-minimization decrease satisfied by `regTaylorStep` (Eq. (10)) and Greedy Newton (`IsGreedyNewtonSeq`), whereas Algorithm 1 (`rnSeq`, RN) need not satisfy that inequality (`exists_counterexample_optami_rnSeq`).
  2. **Taylor remainder factorial constant**: Line 1145 writes $\frac{M_q}{(p+1)!}$ for general $q = p + \nu$, whereas for $p = 2, \nu \in [0, 1]$ Proposition 1 yields $\frac{M_q}{(1 + \nu)(2 + \nu)}$ (`exists_counterexample_optami_factorial_const`; e.g., $M_q / 2$ at $\nu = 0$ rather than $M_q / 6$).
  3. **Strict positivity `0 < μ_s`**: Existence of a positive rate root $\hat{\eta}_k \in (0, 1]$ (`starConvexRateRoot`, line 1155) requires $0 < \mu_s$ rather than $\mu_s \ge 0$ (`exists_counterexample_optami_mu_zero`).
  4. **Third-order Taylor model at `p = 3`**: At $p = 3$, majorizing $f(y)$ requires the third-order local-norm regularized Taylor model `localThirdOrderTaylor` (`IsThirdOrderOptamiSeq` with $\frac{M_q}{(1+\nu)(2+\nu)} \le \sigma$, yielding $\frac{M_q}{(1+\nu)(2+\nu)(3+\nu)} + \frac{\sigma}{3+\nu}$) rather than the quadratic model `secondOrderTaylor` (`exists_counterexample_optami_secondOrderTaylor_p3`).

### 8. Relative-Size Linear Convergence (Lemma 10, Theorem 10)

- **Source location**: `UN.tex`, Appendix G (Lemma 10, line 1285, and Theorem 10, lines 1351–1365, 1424), `arXiv:2405.18926v2`.
- **Observations** (witnessed in `RelativeSizeCounterexamples.lean` and `TheoremEightCounterexamples.lean`, and repaired in `RelativeSizeStep.lean` and `RelativeSizeLinear.lean`):
  1. **Next-point vs current-point local dual norm in Lemma 10** (`UN.tex`, line 1285): The lemma statement writes $\|\nabla f(x_{k+1})\|_{x_{k+1}}^{*2}$ in the numerator, whereas lines 1302 and 1310 of its proof prove the bound with $\|\nabla f(x_{k+1})\|_{x_k}^{*2}$ (which then introduces $\gamma^{-1}$ upon transitioning to $x_{k+1}$). Witnessed by `exists_counterexample_lemma_nine_next_norm`; repaired in `strictly_one_step_of_gt`, `strictly_one_step_of_lt`, and `strictly_one_step_of_eq`.
  2. **Omitted switching threshold $\varepsilon \le f_m^*$ in Theorem 10** (`UN.tex`, lines 1351–1358): The two-stage bound with optimal switch $f_m^* = (\frac{s}{s-1})^{s-1} \frac{V_f D^s}{D_s^s}$ (`linrateThreshold s V D D_s`) holds for $\varepsilon \le f_m^*$; when $\varepsilon > f_m^*$, the printed formula can become negative (`exists_counterexample_theorem_eight_eps_gt_fm_star` in `TheoremEightCounterexamples.lean`).
  3. **Inverted ratio inside the bracket of Theorem 10** (`UN.tex`, line 1356 vs line 1424): Substituting $f_m^*$ into line 1424 moves $(f_m^*)^{-1} = \left(\frac{s - 1}{s}\right)^{s-1} \frac{D_s^s}{V_f D^s}$ inside the bracket, whereas line 1356 prints $\left(\frac{s}{s - 1}\right)^{s-1}$. Witnessed by `exists_counterexample_theorem_eight_inverted_bracket` (`TheoremEightCounterexamples.lean`); repaired in `linrate_two_lt_of_one_step_decrease`.
  4. **Missing Stage 1 `+ (q - 1)` term in the `s = q` limit of Theorem 10** (`UN.tex`, line 1363): Taking $s \to q^-$ in the Stage 1 + Stage 2 sum retains the constant Stage 1 term $2 \gamma^{-1} \frac{(q - 1)^2}{q} \left(\frac{9 M_q D_q^q}{V_f}\right)^{1/(q-1)}$ alongside the Stage 2 logarithm. Witnessed by `exists_counterexample_theorem_eight_limit_missing_stage_one` (`TheoremEightCounterexamples.lean`); repaired in `linrate_two_eq_of_one_step_decrease`.

### 9. Appendix D Algebraic Display Note

- **Source location**: `UN.tex`, Appendix D (line 1070 and lines 1088–1095), `arXiv:2405.18926v2`.
- **Note**: On line 1070, substituting $\tau = (L_{2,\gamma} / L_{3,\nu})^{1/(1+\nu-\gamma)}$ into line 1068 cancels $\tau$ and produces exponents $\frac{\nu}{1 + \nu - \gamma}$ on $L_{2,\gamma}$ and $\frac{1 - \gamma}{1 + \nu - \gamma}$ on $L_{3,\nu}$ (as verified in `localDualNorm_thirdDerivVec_le_interp` in `HolderBounds.lean`, matching line 1072 at $\gamma = 0, \nu = 1$), whereas line 1070 leaves an uncancelled $\tau^{1-\gamma}$ and prints $1 / (1 + \nu - \gamma)$ on $L_{3,\nu}$. In lines 1088–1095, the local operator norms at distinct basepoints $x$ and $y$ depend on their local Hessians unless related by Hessian stability; the pointwise operator bounds at $x$ hold unconditionally (`localDualNorm_thirdDerivVec_le_three_halves_sqrt`).
