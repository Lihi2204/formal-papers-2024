# Simple and Optimal Sublinear Algorithms for Mean Estimation (`arXiv:2406.05254`)

Lean 4 (`v4.36.0`) formalization of Beatrice Bertolotti, Matteo Russo, Chris Schwiegelshohn, and
Sudarshan Shyam, *Simple and Optimal Sublinear Algorithms for Mean Estimation* (`arXiv:2406.05254`).
All declarations live in `namespace Papers.arxiv_2406_05254`, exported via
`Papers/arxiv_2406_05254.lean`, and are proved with zero `sorry` under standard Lean axioms.

## Source & Attribution

- **Title**: *Simple and Optimal Sublinear Algorithms for Mean Estimation*
- **Author(s)**: Beatrice Bertolotti, Matteo Russo, Chris Schwiegelshohn, Sudarshan Shyam
- **Copyright**: Copyright © 2024 Beatrice Bertolotti, Matteo Russo, Chris Schwiegelshohn, Sudarshan Shyam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.05254 (`arXiv:2406.05254`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2406_05254.lean`](Papers/arxiv_2406_05254/) — top-level module re-exporting all submodules.
- [`Papers/arxiv_2406_05254/Defs.lean`](Papers/arxiv_2406_05254/Defs.lean) — Euclidean mean, squared-distance cost, `(1 + ε)`-approximate mean predicate, Algorithm 1 (`meanEstimatePMF`), Inaba's lemma (`lem:inaba`), and high-dimensional mean-variance decomposition (`lem:magic`).
- [`Papers/arxiv_2406_05254/FastGD.lean`](Papers/arxiv_2406_05254/FastGD.lean) — Algorithm 2 (`fastGD`), event `E` (`lem:eventE`), gradient lower bound and contraction (`lem:gradientnorm`), stability inside the `11r`-ball (`lem:gd-ball`), coordinate-wise median initialization (`lem:initialization`), Theorem `thm:grad-descent` with operation-count bound `fastGDTime_bound`, existence of the geometric median (`exists_geomMedian`), and Corollary `cor:alg2`.
- [`Papers/arxiv_2406_05254/Generalization.lean`](Papers/arxiv_2406_05254/Generalization.lean) — measure-theoretic population cost, mean, optimal risk, continuous mean-variance decomposition, continuous Inaba identity, block-extraction measure preservation, and Corollary `cor:generalization` for arbitrary probability distributions supported on the closed unit Euclidean ball.
- [`Papers/arxiv_2406_05254/OrderStats.lean`](Papers/arxiv_2406_05254/OrderStats.lean) — Algorithms 3 and 4 (`minSumSelect`, `computeWinner`), `lem:timeCW`, deterministic selection lemmas (`lem:select1`, `lem:induction`), balanced cluster tree bounds, counterexample and sharp repairs for `lem:chernoff`, and Theorem `thm:alg1`.
- [`Papers/arxiv_2406_05254/LowerBounds.lean`](Papers/arxiv_2406_05254/LowerBounds.lean) — randomized and deterministic `Ω(ε⁻¹ log δ⁻¹)` high-probability sample complexity lower bounds (`sec4.1_lem:eventE`) and `Ω(ε⁻¹ δ⁻¹)` empirical-mean lower bound (`sec4.2_lem:eventE`).
- [`Papers/arxiv_2406_05254/Witnesses.lean`](Papers/arxiv_2406_05254/Witnesses.lean) — unconditional non-degenerate joint-hypothesis witnesses on concrete 2D point sets (`optCost = 4 > 0`) and 2D unit-ball probability measures (`distRisk = 1 > 0`).

## Formalized Results

All compiled algorithms, lemmas, theorems, and corollaries in `main.tex` are formalized under `namespace Papers.arxiv_2406_05254`:

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Algorithm 1 (`\label{alg:empirical}`, L186–196) | `empiricalMean`, `meanEstimatePMF` | `Defs.lean` |
| Lemma 2.1 (`\label{lem:inaba}`, L227–230) | `inaba_expected_sq_dist`, `inaba_pmf_sum_sq_dist` | `Defs.lean` |
| Lemma 2.2 (`\label{lem:magic}`, L234–238) | `mean_variance_decomposition`, `optCost_le_sqCost` | `Defs.lean` |
| Algorithm 2 (`\label{alg:median}`, L276–288) | `coordMedian`, `geomMedianGrad`, `lineProj`, `fastGDStep`, `fastGD` | `FastGD.lean` |
| Theorem 3.1 (`\label{thm:grad-descent}`, L295–301) | `thm_grad_descent_general`, `thm_grad_descent`, `fastGDTime_bound` | `FastGD.lean` |
| Lemma 3.2 (`\label{lem:eventE}`, L313–316) | `lem_eventE` | `FastGD.lean` |
| Lemma 3.3 (`\label{lem:gradientnorm}`, L342–352) | `lem_gradientnorm_part_a`, `lem_gradientnorm_part_b` | `FastGD.lean` |
| Lemma 3.4 (`\label{lem:gd-ball}`, L420–426) | `lem_gd_ball`, `fastGDStep_iterate_le_eleven_of_le` | `FastGD.lean` |
| Lemma 3.5 (`\label{lem:initialization}`, L505–508) | `lem_initialization_sqrt`, `lem_initialization` | `FastGD.lean` |
| Corollary 3.6 (`\label{cor:alg2}`, L558–561) | `exists_geomMedian`, `geomMedian_dist_le_of_eventE`, `cor_alg2` | `FastGD.lean` |
| Corollary 3.7 (`\label{cor:generalization}`, L571–576) | `distCost_eq_distRisk_add_sq`, `inaba_measure`, `cor_generalization` | `Generalization.lean` |
| Algorithm 3 (`\label{alg:minsum}`, L586–602) | `minSumSelect`, `minSumSelectAgg`, `balancedDims` | `OrderStats.lean` |
| Algorithm 4 (`\label{alg:winners}`, L604–615) | `winnerThreshold`, `kClosestSum`, `computeWinnerIdx`, `computeWinner` | `OrderStats.lean` |
| Theorem 4.1 (`\label{thm:alg1}`, L617–624) | `thm_alg1_repaired_accuracy`, `thm_alg1_fixed_depth` | `OrderStats.lean` |
| Lemma 4.2 (`\label{lem:timeCW}`, L628–631) | `computeWinnerTime`, `lem_timeCW` | `OrderStats.lean` |
| Lemma 4.3 (`\label{lem:induction}`, L643–646) | `lem_induction_metric`, `lem_induction` | `OrderStats.lean` |
| Lemma 4.4 (`\label{lem:select1}`, L649–652) | `lem_select1_metric`, `lem_select1` | `OrderStats.lean` |
| Lemma 4.5 (`\label{lem:chernoff}`, L699–702) | `lem_chernoff_counterexample`, `lem_chernoff_repaired`, `lem_chernoff_repaired_fixed_b` | `OrderStats.lean` |
| Theorem 5.1 (`\label{sec4.1_lem:eventE}`, L747–750) | `thm_lower_bound_high_prob` (`δ ∈ (0, 1/4]`), `thm_lower_bound_high_prob_deterministic` (`δ ∈ (0, 1)`) | `LowerBounds.lean` |
| Theorem 5.2 (`\label{sec4.2_lem:eventE}`, L774–777) | `exists_hard_instance_empirical_mean`, `thm_lower_bound_empirical_mean` | `LowerBounds.lean` |

## Upstream Reuse

The formalization directly builds on existing `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier` libraries:

- **`Cslib`**: `Cslib.Probability.PMF.uniformOfFintype`.
- **`CslibFrontier`**:
  - `CslibFrontier.Probability.IID` (`Cslib.Probability.PMF.iid`, `iid_uniformOfFintype`, `iid_eq_pi`)
  - `CslibFrontier.Probability.Chernoff` (`pi_sum_le_one_sub_mul`, `pi_sum_ge_one_add_mul_of_le_one`, `pi_sum_ge_one_add_mul_le_exp_log`)
  - `CslibFrontier.Probability.PMF.Event`, `Expect`, `ToReal` (`toOuterMeasure_toReal_eq_sum_ite`, `toOuterMeasure_toReal_add_compl`)
  - `CslibFrontier.Foundations.Data.Finset.Median` (`Cslib.median`, `median_le`, `le_median`, `abs_median_sub_le`)
  - `CslibFrontier.Foundations.Data.Finset.Expect` (`Fintype.expect_apply_pair`, `Fintype.expect_expect_update`)
  - `CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds`
- **`TauCeti`**:
  - `TauCeti.MeasureTheory.Constructions.Pi` (`TauCeti.measurePreserving_eval_pair`, `TauCeti.measurePreserving_piCurry`)
  - `TauCeti.Probability.Moments.Pi` (`TauCeti.mgf_sum_pi`)
- **`Mathlib`**: `EuclideanSpace`, inner product spaces, Bochner integration, `Measure.pi`, MGF Chernoff (`measure_le_le_exp_mul_mgf`), and compactness on finite-dimensional normed spaces.

## Formalization Notes

### Parameter condition in Lemma `\label{lem:chernoff}` (`main.tex:699-713`) and Theorem `\label{thm:alg1}` (`main.tex:617-624`, `arXiv:2406.05254`)

In `main.tex` (lines 699–713), Lemma `\label{lem:chernoff}` states that for $a \ge 2 \cdot 25^{i+1} \cdot (10/3)^{i+1}$ and $b = 3$, among $m = b \log \delta^{-1}$ independent empirical means of size $s = a / \varepsilon$, at least a $1 - (3/10)^{i+1}$ fraction are $5^{-(i+1)}$-good with probability at least $1 - \delta$. In the proof (line 710), the Chernoff exponent is evaluated as
$$\exp\!\left(-\frac{25^{i+1}}{3a} \cdot b \log \delta^{-1}\right) \le \delta \quad \text{"by our choice of } b\text{"}.$$
Substituting $a = 2 \cdot 25^{i+1} \cdot (10/3)^{i+1}$ and $b = 3$ yields $\frac{25^{i+1} \cdot b}{3a} = \frac{1}{2}\left(\frac{3}{10}\right)^{i+1} \le \frac{3}{20} < 1$, which does not suffice to bound the failure probability by $\delta$.

- **Counterexample (`Papers.arxiv_2406_05254.lem_chernoff_counterexample`)**: At recursion depth $i = 1$, $a = 13889 \ge 2 \cdot 25^2 \cdot (10/3)^2$, $b = 3$, $\varepsilon = 1$, $\delta = e^{-10/3} \in (0, 1)$, and $m = 10 = b \log \delta^{-1}$, on the $N = 350000$ point set in $\mathbb{R}^1$ consisting of one point at $1$ and $349999$ points at $0$, hitting the point $1$ even once causes an empirical mean to fail to be $5^{-2}$-good. Because $(1 - (3/10)^2) \cdot 10 = 9.1 > 9$, the desired event requires all $10$ subsamples to avoid the point $1$, which occurs with probability $(349999/350000)^{138890} \le e^{-1/3} \le 13/18 < 7/8 \le 1 - e^{-10/3} = 1 - \delta$.
- **Sharp repairs**:
  1. `Papers.arxiv_2406_05254.lem_chernoff_repaired`: retaining the $(3/10)^{i+1}$ factor in the Chernoff exponent and choosing $b \ge 6 \cdot (10/3)^{i+1}$ with $a \ge 2 \cdot 25^{i+1} \cdot (10/3)^{i+1}$ recovers the $1 - \delta$ probability guarantee for all $i \ge 0$, $\varepsilon > 0$, $\delta > 0$. Combining this with `lem_induction` and balanced cluster trees yields `Papers.arxiv_2406_05254.thm_alg1_repaired_accuracy` and `Papers.arxiv_2406_05254.thm_alg1_fixed_depth` (preserving the paper's fixed-depth sample complexity $O_i(\varepsilon^{-1}\log \delta^{-1})$ and running time $O_i((\varepsilon^{-1} + \log^{2^{-i}}\delta^{-1})\log \delta^{-1} \cdot d)$ for every constant depth $i$, as well as the $\mathrm{poly}(\log \log \delta^{-1})$ factor at $i = \log \log \log \delta^{-1}$).
  2. `Papers.arxiv_2406_05254.lem_chernoff_repaired_fixed_b`: alternatively, keeping $b = 3$ fixed independently of $i$ and choosing $a \ge 25^{i+1} \cdot (10/3)^{i+1} \cdot \exp\!\left(1 + \tfrac{1}{3}(10/3)^{i+1}\right)$ also recovers the $1 - \delta$ probability bound via the sharp multiplicative Chernoff inequality.
