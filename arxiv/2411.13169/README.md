# A Unified Analysis for Finite Weight Averaging

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peng Wang, Li Shen, Zerui Tao, Yan Sun, Guodong Zheng, and Dacheng Tao, *A Unified Analysis for Finite Weight Averaging* (`arXiv:2411.13169v1`), constructed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using shared mathematical abstractions from `Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

The following discrepancies occur between the compiled LaTeX statements in `arXiv:2411.13169v1` (*A Unified Analysis for Finite Weight Averaging*, Wang, Shen, Tao, Sun, Zheng, Tao) and the exact mathematical inequalities verified in Lean 4 under `namespace Papers.arxiv_2411_13169`. Each item identifies the compiled location in the source archive, gives a verified counterexample satisfying the paper's standing assumptions, and notes the formalization's amended statement.

1. **Weight indexing in convex FWA uniform stability (`convex.tex:22-28`, `appendix.tex:91`)**
   - *Compiled source statement*: Theorem 5 states the stability bound $\frac{2L^2}{nk}\left(\sum_{t=1}^k\sum_{i=1}^t \rho_i \alpha_i + \sum_{t=k+1}^T\sum_{i=t-k+1}^t \rho_{i-(t-k)}\alpha_i\right)$, placing the weight factor $\rho_{i-(t-k)}$ inside the inner sum over prefix steps $i$ rather than pairing the outer average index $t \in [T-k+1, T]$ with weight $\rho_{t-(T-k)}$.
   - *Discrepancy and counterexample*: For non-constant weights $\rho_j \in \{0, 1\}$, averaging the last $k$ checkpoints weights the cumulative gradient over $[1, t]$ by $\rho_{t-(T-k)}$, not the individual gradient at step $i$ by $\rho_{i-(t-k)}$. With $n = 2$, $T = 4$, $k = 2$, $\alpha_1 = 2$, $\alpha_2 = \alpha_3 = \alpha_4 = 1$, $\rho_1 = 0$, $\rho_2 = 1$, and $L = \beta = 1$, the expected loss difference at $z = \mathrm{true}$ is $5/2 > 3/2$. Verified in `not_fwa_uniformStability_convex_general_rho` (`ConvexStability.lean`).
   - *Formalized statement*: `fwa_integral_abs_sub_convex` and `fwa_uniformStability_convex` establish the bound $\frac{2L^2}{nk}\sum_{t=T-k+1}^T \rho_{t-(T-k)}\sum_{i=1}^t \alpha_i$, which agrees with the printed formula whenever $\rho_j = 1$ on $1 \le j \le k$ (`fwa_uniformStability_convex_unitWeights`).

2. **Trailing additive offset in constant-stepsize convex FWA and SWA bounds (`convex.tex:70-92`)**
   - *Compiled source statement*: Corollary 7 (`convex.tex:74`), Remark 9 (`convex.tex:83`), and Corollary 10 (`convex.tex:90`) state $\frac{2\alpha L^2}{n}(T - \frac{k}{2})$ (respectively $\frac{2cL^2}{n}(1 - \frac{k}{2T})$ for $\alpha = c/T$, and $\frac{\alpha T L^2}{n}$ for SWA at $k = T$).
   - *Discrepancy and counterexample*: Summing $\sum_{t=T-k+1}^T t = k\bigl(T - \frac{k-1}{2}\bigr)$ produces $T - \frac{k-1}{2}$ rather than $T - \frac{k}{2}$, and $\frac{T+1}{2}$ rather than $\frac{T}{2}$ when $k = T$. At $n = 2$, $T = 4$, $k = 2$ ($\alpha = L = \beta = 1$), the expected loss difference is $7/2 > 3$ (`not_fwa_uniformStability_convex_const_paper`); at $n = 2$, $T = k = 2$ ($\alpha = L = \beta = 1$), it is $3/2 > 1$ (`not_swa_uniformStability_convex_const_paper`).
   - *Formalized statement*: `fwa_uniformStability_convex_const`, `fwa_uniformStability_convex_inv_T`, and `swa_uniformStability_convex_const` prove the exact bounds $\frac{2\alpha L^2}{n}(T - \frac{k-1}{2})$, $\frac{2cL^2}{n}(1 - \frac{k-1}{2T})$, and $\frac{\alpha (T+1) L^2}{n}$ (`ConvexStability.lean`).

3. **Identical tail-sample hypothesis in non-convex tail-average expansion (`non-convex.tex:9-23`, `appendix.tex:116-138`)**
   - *Compiled source statement*: Lemma 12 bounds $\Vert w'_T - w_T \Vert$ by $e^{\frac{c\beta k}{T}}\bar{\delta}_T$ (constant $\alpha_t = c/T$) and $e^{\frac{c\beta k}{T-k}}\bar{\delta}_T$ (decaying $\alpha_t = c/t$) without requiring the two runs $S$ and $S'$ to pick identical samples during steps $[T-k+1, T-1]$.
   - *Discrepancy and counterexample*: If the single differing index is sampled at step $T-1$ (step index $T-1$ in 0-based update order), $w_{T-1} = w'_{T-1}$ and $w_T \neq w'_T$, so $\bar{\delta}_T = \frac{1}{k}\Vert w_T - w'_T \Vert$ while the exponential factor satisfies $e^{c\beta k / T} < k$ (for $k = 2, c = 2, \beta = 1/2$, $e^{1/2} < 2$). Verified for both stepsize schedules on a $[0,1]$-valued $(1/2)$-smooth loss in `not_norm_sgdIterate_sub_le_exp_without_same_tail` (`NonConvexConstStability.lean`).
   - *Formalized statement*: `norm_sgdIterate_sub_le_exp_const_of_same_tail` and `norm_sgdIterate_sub_le_exp_decay_of_same_tail` assume `S (idx s) = S' (idx s)` on `Finset.Ico (T - k + 1) T`. Note that Theorem 13 itself remains valid (`fwa_uniformStability_nonconvex_const` and `fwa_uniformStability_nonconvex_const_paperBound`), and holds even without the $[0,1]$-boundedness hypothesis, via the pointwise hitting-time recurrence `noHitDiff_succ_le`.

4. **Exponent in decaying-stepsize non-convex FWA stability (`non-convex.tex:40-45, 71`, `appendix.tex:287-335`)**
   - *Compiled source statement*: Theorem 15 claims uniform stability $\mathcal{O}\bigl(T^{\frac{kc\beta + c^2\beta^2}{2kc\beta + c^2\beta^2 + k^2(1 - c\beta)}} / n\bigr)$. In `appendix.tex:287-335`, the proof substitutes $t_0 = T^{c\beta / (c\beta + k)}$ prior to minimizing over $t_0$ and assumes $\frac{c\beta}{k} - \frac{kc\beta}{c\beta + k} > 0$, which fails whenever $k \ge 2$ and $c\beta \le 1$.
   - *Discrepancy and counterexample*: When $c\beta \in (0,1)$ and $k^2 - k > \frac{c\beta}{1 - c\beta}$, the printed exponent falls below the SGD exponent $\frac{c\beta}{1 + c\beta}$, whereas a trajectory that hits the differing sample near $t_0 \asymp T^{c\beta / (1 + c\beta)}$ expands at rate $(T/t_0)^{c\beta}$ after hitting. For $k = 2$, $c = 1$, $\beta = 1/2$, $L = 1$, and $\alpha_t = 1/t$, every constant $C \ge 0$ admits $T \ge 2$ and $n = 2T$ whose expected absolute loss difference is at least $\frac{1}{128} T^{3/10} / n$, strictly exceeding $C T^{5/17} / n$ (`3/10 > 5/17`). Verified in `not_fwa_uniformStability_nonconvex_decay_paper` (`NonConvexDecayStability.lean`).
   - *Formalized statement*: `fwa_uniformStability_nonconvex_decay` and `fwa_genError_nonconvex_decay` prove the rate $\mathcal{O}(T^{c\beta / (1 + c\beta)} / n)$ for all $k \in [1, T]$, which specializes to the printed exponent in the regime $c\beta < 1$ and $k^2 - k \le \frac{c\beta}{1 - c\beta}$ (`fwa_uniformStability_nonconvex_decay_small_k`).

5. **Non-negativity and normalization of weights in general FWA convergence (`convergence.tex:7-14`, `appendix.tex:345`)**
   - *Compiled source statement*: Proposition 19 omits the assumptions $\rho_j \ge 0$ and $\sum_{j=1}^k \rho_j = k$ needed for the Jensen step $\mathbb{E}[F(\bar{w}_T^k) - F(w)] \le \frac{1}{k}\sum_{t=T-k+1}^T \rho_{t-(T-k)} \mathbb{E}[F(w_t) - F(w)]$ (`appendix.tex:345`).
   - *Discrepancy and counterexample*: Without $\sum_{j=1}^k \rho_j = k$, the inequality fails already for binary weights $\rho_1 = 0, \rho_2 = 1$ at $T = 4, k = 2$ on a strictly convex quadratic over $W = [9, 11]$ with $w_\star = 10$ and $\alpha_t = 1/\sqrt{t}$, where the right-hand side is $\le 5/8$ while the left-hand side is $\ge 81/8$. Verified in `not_fwa_projectedSgd_prop_without_sum_eq` (`ProjectedSgd.lean`).
   - *Formalized statement*: `fwa_projectedSgd_prop_convergence` adds `∀ j ∈ Finset.Icc 1 k, 0 ≤ ρ j` and `∑ j ∈ Finset.Icc 1 k, ρ j = k`. (In `convergence.tex:11`, the printed numerator inside the first sum also writes $\rho_{t-(T-k+1)}$ in the second fraction instead of indexing at $t - 1$ relative to $T - k$, matching `ρ ((t - 1) - (T - k)) = ρ (t - (T - k + 1))` for $t \ge T - k + 2$.)

6. **Epoch-count range in LAWA convergence (`convergence.tex:46-52`, `appendix.tex:482-531`)**
   - *Compiled source statement*: Theorem 24 slices $T = Ed$ steps into $E$ epochs of length $d$, averages the final $k$ end-of-epoch checkpoints $w_{E-k+1, d}, \dots, w_{E, d}$, and states the range condition as $1 \le k \le \frac{Ed}{2}$.
   - *Discrepancy and counterexample*: Because $k$ counts epochs rather than single iterations (averaging $k$ checkpoints spaced $d$ steps apart across $E$ total epochs), allowing $k \le \frac{Ed}{2}$ permits $k > E$, so the epoch window $[E - k + 1, E]$ includes non-positive indices $i \le 0$. Moreover, whenever $d \ge 8$ and $\frac{e^2}{2}E < k \le \frac{Ed}{2}$ (for example $E = 2$, $d = 10$, $k = 10$), we have $2d + d\log\bigl(\frac{T}{2kd}\bigr) = d\bigl(2 + \log\frac{E}{2k}\bigr) < 0$, rendering the printed right-hand side strictly negative while $\mathbb{E}[F(\bar{w}_T^k) - F(w^\star)] \ge 0$ at any minimizer $w^\star \in W$ (`not_lawa_projectedSgd_convergence_paper_range`, `LawaConvergence.lean`).
   - *Formalized statement*: `lawa_projectedSgd_convergence` (`LawaConvergence.lean`) proves the exact bound $\frac{2d + d\log(T / (2kd))}{\sqrt{T}}\bigl(\frac{D^2}{c} + 2cG^2\bigr)$ for all valid epoch counts $1 \le k \le E$, strictly extending the proof's $1 \le k \le \lfloor E/2 \rfloor$ range (`appendix.tex:512-528`) up to $k = E$.

7. **Minor typographical slips in proof derivations (not affecting theorem statements)**
   - In `appendix.tex:14`, an intermediate line of Appendix A.1 (Proof of FWA's update rules) omits the leading minus sign before restoring it in `appendix.tex:20`.
   - In `appendix.tex:451` (Appendix C.3, Proof of Theorem 21), the intermediate sum $\bigl(\frac{D^2}{c} + 2cG^2\bigr)\frac{1}{\sqrt{T}} + \frac{1 + \log T}{\sqrt{T}}\bigl(\frac{D^2}{2c} + cG^2\bigr)$ is written $\le \frac{2+\log T}{\sqrt{T}}\bigl(\frac{D^2}{2c} + cG^2\bigr)$ instead of the stated bound $\frac{2+\log T}{\sqrt{T}}\bigl(\frac{D^2}{c} + 2cG^2\bigr)$ in Theorem 21 (`convergence.tex:31`); `sgd_projected_last_iterate_convergence` proves the stated `convergence.tex:31` bound directly.

## Source & Attribution

- **Title**: *A Unified Analysis for Finite Weight Averaging*
- **Author(s)**: Peng Wang, Li Shen, Zerui Tao, Yan Sun, Guodong Zheng, Dacheng Tao
- **Copyright**: Copyright © 2024 Peng Wang, Li Shen, Zerui Tao, Yan Sun, Guodong Zheng, Dacheng Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.13169 (`arXiv:2411.13169v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Theoretical coverage**: All mathematical definitions, assumptions, lemmas, propositions, theorems, and corollaries compiled in `main.tex`, `preliminary.tex`, `convex.tex`, `non-convex.tex`, `convergence.tex`, and `appendix.tex` of `arXiv:2411.13169v1` are formalized faithfully in `namespace Papers.arxiv_2411_13169`.
- **Empirical / narrative boundaries**: Section `experiment.tex` (Adult and CIFAR10 empirical training/generalization plots in Figures 1–5) and narrative summary sections (`abstract.tex`, `introduction.tex`, `related_work.tex`, `conclusion.tex`) contain empirical evaluations and commentary rather than mathematical proofs and are outside the formal theorem scope.
- **Sampling regime**: Following Section 3 of `arXiv:2411.13169v1` (`convex.tex`, `non-convex.tex`), the stability theorems formalize uniform sampling with replacement (`unifIdxMeasure n T`); sampling without replacement is only mentioned in passing in `preliminary.tex` and is absent from all compiled stability theorems.
- **Formalization notes repaired**: Several quantitative constants, weight normalizations, and conditioning hypotheses in `arXiv:2411.13169v1` require correction or sharpening as stated; see `## Formalization Notes` for exact compiled locations, counterexamples, and repaired formalizations.

## Module Map

| Module | Summary | Source Correspondence (`arXiv:2411.13169v1`) |
|:--- |:--- |:--- |
| [Papers/arxiv-2411.13169.lean](Papers/arxiv_2411_13169/) | Root umbrella re-exporting all seven submodules | Compiled `main.tex` |
| [Defs.lean](Papers/arxiv_2411_13169/Defs.lean) | Population/empirical risks, generalization error, uniform stability, Hardt–Recht–Singer expectation theorem, SGD/FWA updates, gradient non-expansiveness and `(1 + αβ)`-expansiveness | `preliminary.tex:3-112`, `appendix.tex:1-49` |
| [UniformSampling.lean](Papers/arxiv_2411_13169/UniformSampling.lean) | Finite-horizon uniform-with-replacement product measure `unifIdxMeasure n T`, `Fin.snoc` expectation splitting, hitting-time union bound, and stability-to-generalization bridge | `preliminary.tex:50-52, 91-112`, `appendix.tex:95-115` |
| [ConvexStability.lean](Papers/arxiv_2411_13169/ConvexStability.lean) | Convex smooth FWA/SWA stability and generalization bounds (general weights, constant stepsizes, `c / T`, decaying `c / t`), three sharpness counterexamples, and 2D nonlinear convex witness | `convex.tex:12-98`, `appendix.tex:50-94` |
| [NonConvexConstStability.lean](Papers/arxiv_2411_13169/NonConvexConstStability.lean) | Bounded-Lipschitz conditioning inequality, tail-average exponential lemma (identical-tail repair + counterexample), and constant-stepsize non-convex stability and generalization bounds | `non-convex.tex:1-36, 101-103`, `appendix.tex:95-218` |
| [NonConvexDecayStability.lean](Papers/arxiv_2411_13169/NonConvexDecayStability.lean) | Decaying-stepsize non-convex stability and generalization bounds (`O(T^{cβ / (1 + cβ)} / n)`), small-`k` corollary, `k = 2` exponent counterexample, and 2D non-convex witness | `non-convex.tex:40-108`, `appendix.tex:220-336` |
| [ProjectedSgd.lean](Papers/arxiv_2411_13169/ProjectedSgd.lean) | Projected SGD trajectory predicate `IsProjSgdTraj`, single-step and cumulative expected descent, general weighted FWA suboptimality bound, and weight-sum sharpness counterexample | `preliminary.tex:17-40`, `convergence.tex:7-14`, `appendix.tex:339-396` |
| [LawaConvergence.lean](Papers/arxiv_2411_13169/LawaConvergence.lean) | Tail-averaging FWA, last-iterate projected SGD, and LAWA `O(log T / √T)` convergence bounds (`1 ≤ k ≤ E_epochs`) plus 2D non-smooth convex witness | `preliminary.tex:53-59`, `convergence.tex:20-56`, `appendix.tex:398-532` |

## Upstream Abstractions Reused

* `TauCeti.HasLipschitzGrad`, `TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound` (`PaperLib.Optimization.FirstOrder.{Smoothness,StrongSmooth}`)
* `Optimization.metricProj`, `Optimization.metricProj_mem`, `Optimization.metricProj_eq_self`, `Optimization.lipschitzWith_one_metricProj`, `Optimization.continuous_metricProj` (`PaperLib.Optimization.TrustRegion.ProjectedGradient`)
* `Optimization.sum_inv_succ_le_log` (`PaperLib.Optimization.FirstOrder.AdaptiveStepsize`)
* `ProbabilityTheory.populationRisk` (`PaperLib.Probability.Decision.OnlineRegret.OnlineToBatch`)
* `ProbabilityTheory.empiricalExpectation` (`PaperLib.Probability.EmpiricalProcess.Basic`)
* `ProbabilityTheory.uniformOn` (`Mathlib.Probability.UniformOn`), `MeasureTheory.Measure.pi`, `ProbabilityTheory.Filtration`, and `EuclideanSpace ℝ (Fin 2)`

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2411_13169'
lake exe axioms --module 'Papers.arxiv_2411_13169'
```
