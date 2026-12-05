# Constructing Decision Trees from Data Streams (`arXiv:2403.19867`)

Lean 4 (`v4.36.0`) formalization of Huy Pham, Hoang Ta, and Hoa T. Vu, *"Constructing Decision
Trees from Data Streams"* (TeX title: *"Finding Decision Tree Splits in Streaming and Massively
Parallel Models"*), `arXiv:2403.19867`.

Every compiled definition, lemma, theorem, algorithm, and Figure 1 example in
`main.tex` is formalized in `namespace Papers.arxiv_2403_19867`
and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`, zero custom axioms, and zero megatheorems. Where a compiled
statement in `main.tex` requires a small constant, grid-endpoint, or sampling-rate adjustment,
both a formal counterexample to the literal formulation and the repaired theorem are proved under
standard Lean axioms (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Constructing Decision Trees from Data Streams*
- **Author(s)**: Huy Pham, Hoang Ta, Hoa T. Vu
- **Copyright**: Copyright © 2024 Huy Pham, Hoang Ta, Hoa T. Vu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19867 (`arXiv:2403.19867`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2403_19867.Defs` | Regression MSE loss (`regLoss`, `regOpt`), numerical and categorical classification loss (`classLoss`, `classOpt`, `catClassLoss`, `catClassOpt`), and multi-attribute reduction (`multiAttrBestSplit`). |
| `Papers.arxiv_2403_19867.MonotoneSearch` | Monotone binary search (`monotoneBinarySearch`), batched multi-round search (`monotoneBatchSearch`, `batchQueryPoints`), and geometric grids (`geomGrid`, `intGeomGrid`). |
| `Papers.arxiv_2403_19867.Concentration` | Binomial Chernoff bounds (`thm:chernoff`), range-count sampling (`thm:sampling`), Hoeffding counterexample and two-sided Hoeffding (`thm:hoeffding`), additive Chernoff bounds, and 4th-moment Paley–Zygmund anti-concentration. |
| `Papers.arxiv_2403_19867.Regression` | Monotonicity (`lem:monotonicity`), split stability (`lem:split-point`), Algorithm 1 exact streaming (`thm:main-regression` (1) + `SpaceLE`), Algorithm 3 literal-grid counterexample, discretization floor, and `(1 + ε)`-approximations (`thm:main-regression` (3)–(4)). |
| `Papers.arxiv_2403_19867.RegressionAdditive` | Algorithm 2 two-pass additive regression approximation (`thm:main-regression` (2)), candidate-split construction, and bucket moment decompositions. |
| `Papers.arxiv_2403_19867.Classification` | Numerical classification (`thm:main-classification` (1)–(3)): three repairs for additive 1-pass/2-pass streaming (including deterministic 1-pass `Õ(1/ε)`-space dyadic Misra–Gries with `SpaceLE`) and Algorithm 5 `(1 + ε)`-approximations. |
| `Papers.arxiv_2403_19867.ClassificationCounterexample` | Constant-probability anti-concentration counterexamples to linear `1 / ε` uniform sampling in Algorithm 4 (`p = C log N / (ε m)`) and 1-round MPC classification (`p = C log N / √m`). |
| `Papers.arxiv_2403_19867.ClassificationLowerBound` | Exact 1-pass categorical classification (`thm:main-classification-categorical` (1) + `SpaceLE`), repaired categorical sampling, `thm:disjoiness`, and the `Ω(N / p)` multi-pass randomized streaming space lower bound (`thm:main-classification-categorical` (2)). |
| `Papers.arxiv_2403_19867.MPC` | Sorted MPC utility (`lem:mpc-utility`), bucket moment/label reconstruction, MPC regression (`mpc:regression` (1)–(2)), and MPC classification (Theorem 11 (1)–(2)). |
| `Papers.arxiv_2403_19867.Witnesses` | Exact verification of Figure 1 (regression `OPT = 4 / 7`, classification `OPT = 3 / 13`) and joint non-vacuity witnesses across all streaming, lower-bound, and MPC theorems. |

## Result Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2403_19867` | Status |
| :--- | :--- | :--- |
| Figure 1 (`main.tex:115–169`) | `figure1_regression_opt`, `figure1_classification_opt` | Faithful |
| Multi-attribute reduction (`main.tex:172–174`) | `multiAttrBestSplit`, `multiAttrBestSplit_additive`, `multiAttrBestSplit_multiplicative` | Faithful |
| Theorem `thm:main-regression` (1) & Algorithm 1 (`main.tex:182, 326–365`) | `regExactAlg`, `regExactAlg_keys_card`, `regExactAlg_correct`, `regExactWordAlg_spaceLE` | Faithful |
| Theorem `thm:main-regression` (2) & Algorithm 2 (`main.tex:183, 467–576`) | `buildCandidateSplits_of_good`, `regressionAdditive_of_good`, `regressionAdditive_highProb` | Faithful |
| Theorem `thm:main-regression` (3)–(4) & Algorithm 3 (`main.tex:184–187, 582–656`) | `alg3_literal_grid_counterexample`, `sumSqDev_ge_of_grid`, `regressionMultiplicative_correct`, `regressionBatchedMultiplicative_correct` | Repaired (Note 2) |
| Theorem `thm:main-classification` (1) & Algorithm 4 (`main.tex:209, 672–747`) | `alg4_linear_eps_counterexample`, `alg4_linear_eps_fails_high_prob`, `classificationAdditiveSampling_highProb`, `dyadicMGClassAlg_correct`, `dyadicMGClassAlg_spaceLE`, `classificationAdditiveTwoPass_highProb` | Repaired (Note 3) |
| Theorem `thm:main-classification` (2)–(3) & Algorithm 5 (`main.tex:210–214, 752–811`) | `classificationMultiplicative_correct`, `classificationBatchedMultiplicative_correct` | Faithful |
| Theorem `thm:main-classification-categorical` (1) (`main.tex:229, 820–835`) | `catClassExactAlg_correct`, `catClassExactAlg_spaceLE`, `catClassSampling_highProb` | Repaired (Note 3) |
| Theorem `thm:main-classification-categorical` (2) (`main.tex:230, 852–860`) | `catDisjointStreamA`, `catDisjointStreamB`, `streamCatClassOpt_eq_zero_iff_disjoint`, `categorical_multipass_space_lower_bound` | Faithful |
| Theorem `thm:sampling` (`main.tex:303–309, 945–967`) | `sampling_range_estimation`, `sampling_range_estimation_clamped`, `sampling_total_count_bound` | Faithful |
| Lemma `lem:monotonicity` (`main.tex:372–398`) | `sumSqDev_mono`, `sumSqDev_finset_mono`, `regErrLeft_mono`, `regErrRight_anti` | Faithful |
| Lemma `lem:split-point` (`main.tex:405–463`) | `regLoss_le_add_of_lt` | Faithful |
| Theorem `thm:hoeffding` (`main.tex:692–698`) | `hoeffding_without_factor_two_false`, `hoeffding_two_sided` | Repaired (Note 1) |
| Theorem `thm:disjoiness` (`main.tex:845–848`) | `disjointness_publicCoin_lower_bound`, `disjointness_privateCoin_lower_bound` | Faithful |
| Lemma `lem:mpc-utility` (`main.tex:878–880, 971–1001`) | `mpc_interior_unique_machine`, `mpc_boundary_pairs_card_le`, `mpc_interior_pairs_card_le`, `mpc_utility_total_messages_le`, `mpc_tree_aggregation_rounds`, `mpc_reconstruct_buckets`, `mpc_reconstruct_regErrLeft`, `mpc_reconstruct_regErrRight`, `mpc_reconstruct_classCounts` | Repaired (Note 4) |
| Theorem `mpc:regression` (1)–(2) (`main.tex:884–909`) | `mpc_regression_additive`, `mpc_regression_multiplicative` | Faithful / Note 4 |
| Theorem 11 (1)–(2) (`main.tex:912–923`) | `mpc_classification_one_round_sampling_counterexample`, `mpc_classification_additive_const_rounds`, `mpc_classification_additive_one_round_sampling`, `mpc_classification_multiplicative` | Repaired (Notes 3–4) |
| Theorem `thm:chernoff` (`main.tex:931–940`) | `binomial_chernoff_lower`, `binomial_chernoff_upper` | Faithful |

## Upstream Declarations Reused

The formalization directly reuses upstream `Mathlib`, `Cslib`, and `CslibFrontier` libraries:

- **`Cslib.Streaming.Algorithm` & `SpaceLE`** (`CslibFrontier.Computability.Streaming.Basic`): formal 1-pass streaming state-space bounds for Algorithm 1 (`regExactWordAlg_spaceLE`), deterministic dyadic Misra–Gries (`dyadicMGClassAlg_spaceLE`), and exact categorical classification (`catClassExactAlg_spaceLE`).
- **`Cslib.Streaming.misraGries`** (`CslibFrontier.Computability.Streaming.MisraGries`): `run_le_count`, `count_sub_div_le_run`, `state_le`, and `card_toFinset_state_le` for deterministic 1-pass `Õ(1/ε)`-space numerical classification.
- **`Cslib.Streaming.MultiPass.Randomized`** (`CslibFrontier.Computability.Streaming.MultiPass`): `ecomplexityFun_le_of_spaceLE` for the `p`-pass streaming-to-communication reduction in `categorical_multipass_space_lower_bound`.
- **`Cslib.Communication.disjointness`** (`CslibFrontier.Computability.Communication.Disjointness`): `PublicCoin.le_mul_ecomplexityFun_disjointness_add` and `PrivateCoin.le_mul_ecomplexityFun_disjointness_add` for `thm:disjoiness` and `thm:main-classification-categorical` (2).
- **`Cslib.Probability`** (`CslibFrontier.Probability.{Chernoff, PMF.Coin, PMF.Event, PMF.Union}`): Bernoulli product distributions, Chernoff bounds (`pi_sum_ge_exp_le`, `pi_sum_le_exp_le`), and finite union bounds (`toOuterMeasure_toReal_biUnion_finset_le`).

## Formalization Notes

The following four adjustments were needed relative to the compiled LaTeX source of
`arXiv:2403.19867` (`main.tex`). In every case, both a formal
counterexample to the literal formulation and the corresponding repaired statement are proved in
full under standard Lean axioms.

1. **Factor of `2` in the two-sided Hoeffding inequality (`thm:hoeffding`, `main.tex:692–698`)**:
   The statement in `main.tex:696` omits the factor of `2` on the right-hand side of the two-sided
   tail bound $\mathbb{P}(|\sum_i X_i - \mathbb{E}[\sum_i X_i]| \ge t) \le
   \exp(-2 t^2 / \sum_i (b_i - a_i)^2)$. For a single fair Bernoulli variable
   $X_1 \in \{0, 1\}$ and $t = 1 / 2$, the left-hand side equals $1$ whereas
   $\exp(-2 (1/2)^2 / 1) = e^{-1/2} < 1$, formalized in
   `Papers.arxiv_2403_19867.hoeffding_without_factor_two_false`. The standard two-sided bound
   with factor `2` is proved in `Papers.arxiv_2403_19867.hoeffding_two_sided`.

2. **Lower endpoint of the multiplicative regression grid (Algorithm 3 at `main.tex:586` and
   `thm:main-regression` (3)–(4) at `main.tex:184–187`)**:
   Algorithm 3 iterates over the geometric grid $\{0, 1 + \varepsilon, (1 + \varepsilon)^2, \dots,
   m M^2\}$, leaving a gap $(0, 1 + \varepsilon)$ in which strictly positive regression errors can
   lie whenever labels take non-integer values in $[0, M]$ (e.g., $y \in \{0, 1/2\}$). On such
   instances, `Papers.arxiv_2403_19867.alg3_literal_grid_counterexample` shows that every grid
   pair $(z_1, z_2)$ in `intGeomGrid` misses the optimal split's error pair by an arbitrarily large
   multiplicative factor, causing Algorithm 3 to output a split with loss strictly larger than
   $(1 + \varepsilon) \mathrm{OPT}$. Under the paper's standing word-size discretization
   $y_i \in \Delta \mathbb{Z} \cap [0, M]$ ($\Delta > 0$), `Papers.arxiv_2403_19867.sumSqDev_ge_of_grid`
   establishes the positive error floor $\mathrm{sumSqDev}(S) = 0 \lor \Delta^2 / 2 \le
   \mathrm{sumSqDev}(S)$, and replacing the lower endpoint with $\Delta^2 / 2$ via
   `geomGrid (Δ ^ 2 / 2) (m * M ^ 2) ε` restores the exact $(1 + \varepsilon)$-approximation in
   `Papers.arxiv_2403_19867.regressionMultiplicative_correct` and
   `Papers.arxiv_2403_19867.regressionBatchedMultiplicative_correct` (with the same
   $O(\log(m M / \Delta) / \varepsilon)$ grid size).

3. **Sampling rate `p = C log N / (ε m)` in numerical classification (Algorithm 4 at
   `main.tex:672–747`, `thm:main-classification` (1) at `main.tex:209`), categorical sampling
   (`thm:main-classification-categorical` (1) at `main.tex:229, 820–835`), and 1-round MPC
   classification (Theorem 11 (1) at `main.tex:912–923`)**:
   In Algorithm 4 (`main.tex:675`), sampling each observation independently with probability
   $p = C \log N / (\varepsilon m)$ yields sample standard deviation
   $\Theta(\sqrt{m p} / p) = \Theta(m \sqrt{\varepsilon / (C \log N)})$ for balanced prefix
   counts of size $\Theta(m)$, which exceeds the required additive tolerance $\Theta(\varepsilon m)$
   whenever $\varepsilon \ll 1 / (C \log N)$ (the proof at `main.tex:724–728` divides by $m$ before
   summing $m$ rescaled indicators of range $1 / p$, giving $\sum (b_i - a_i)^2 = m / p^2$ and
   hence exponent $\propto \varepsilon^2 m p$ rather than $\varepsilon m p$).
   `Papers.arxiv_2403_19867.alg4_linear_eps_counterexample` and
   `Papers.arxiv_2403_19867.alg4_linear_eps_fails_high_prob` construct, for every $N \ge 3$ and
   every $C > 0$, a balanced 3-point dataset on $\{1, 2, 3\} \subseteq [1, N]$ where Algorithm 4
   with $p = C \log N / (\varepsilon m)$ incurs additive error $4 \varepsilon > \varepsilon$ with
   constant probability at least $729 / 4194304$ (hence success probability strictly below
   $1 - 1 / N$ for all $N \ge 6000$). The same 5-block construction with $m = (12 R)^2$ shows in
   `Papers.arxiv_2403_19867.mpc_classification_one_round_sampling_counterexample` that 1-round
   MPC uniform sampling at $p = C \log N / \sqrt{m}$ (`main.tex:912, 919`) incurs additive error
   $48 / \sqrt{m} > 1 / \sqrt{m}$ with probability at least $729 / 4194304$.
   We provide complete repairs matching every complexity goal of the paper:
   - *1-pass `O(1)` update time, `Õ(1 / ε²)` space*:
     `Papers.arxiv_2403_19867.classificationAdditiveSampling_highProb` uses
     $p = \min(1, C \log N / (\varepsilon^2 m))$.
   - *1-pass `Õ(1 / ε)` space (deterministic)*:
     `Papers.arxiv_2403_19867.dyadicMGClassAlg_correct` and
     `Papers.arxiv_2403_19867.dyadicMGClassAlg_spaceLE` maintain $\lceil \log_2(N + 2) \rceil$
     parallel `Cslib.Streaming.misraGries` sketches over dyadic intervals, deterministically
     achieving $\mathrm{OPT} + \varepsilon$ in one pass and $\tilde{O}(1 / \varepsilon)$ bits.
   - *2-pass `O(1)` update time, `Õ(1 / ε)` space*:
     `Papers.arxiv_2403_19867.classificationAdditiveTwoPass_highProb` combines Pass 1 range
     sampling (`p = min 1 (4 C log N / (ε m))`) with Pass 2 exact evaluation via
     `classLoss_le_add_of_lt`.
   - *Categorical classification (`thm:main-classification-categorical` (1))*: exact 1-pass
     `O(N log m)`-bit space is achieved deterministically by
     `Papers.arxiv_2403_19867.catClassExactAlg_correct` and
     `Papers.arxiv_2403_19867.catClassExactAlg_spaceLE`, while the sampling-based
     $\varepsilon$-additive approximation holds with $p = \min(1, C N / (\varepsilon^2 m))$ in
     `Papers.arxiv_2403_19867.catClassSampling_highProb`.
   - *MPC classification (Theorem 11 (1))*: `O(1)` rounds with `Õ(√m)` memory per machine achieves
     $\mathrm{OPT} + 1 / \sqrt{m}$ with probability at least $1 - 2 / N$ in
     `Papers.arxiv_2403_19867.mpc_classification_additive_const_rounds` (matching Table 2 at
     `main.tex:276`), while 1-round uniform sampling at $p = \min(1, C \log N / \sqrt{m})$ achieves
     $\mathrm{OPT} + m^{-1/4}$ in
     `Papers.arxiv_2403_19867.mpc_classification_additive_one_round_sampling`.

4. **MPC machine count and `N = poly(m)` scope (`lem:mpc-utility` at `main.tex:878–880, 971–1001`,
   `mpc:regression` (2) at `main.tex:888, 903–909`, and Theorem 11 (2) at `main.tex:920`)**:
   The proof of `lem:mpc-utility` at `main.tex:988` bounds the total number of boundary splits by
   $2 m^\beta$ rather than $2 P = 2 m^{1 - \beta}$ (which matches $O(m^\beta)$ when $\beta = 1/2$,
   as in `mpc:regression` (1), and aggregates in $O(1 / \beta)$ fan-in-$S$ tree rounds for general
   $\beta \in (0, 1)$). Likewise, fitting $N^\beta / \varepsilon^2$ queries into
   $\tilde{O}(m^\beta / \varepsilon^2)$ memory in `mpc:regression` (2) and Theorem 11 (2) uses a
   batch step size of $m^\beta$ queries per guess per round, giving $O(c / \beta)$ rounds under
   the standard polynomial-universe assumption $N \le m^c$. We prove the exact general message
   bound $\le 2 P + k$ in `Papers.arxiv_2403_19867.mpc_utility_total_messages_le`, the
   $O(1 / \beta)$-round aggregation tree depth in
   `Papers.arxiv_2403_19867.mpc_tree_aggregation_rounds`, and the explicit $N \le m^c$,
   $m^\beta$-query-per-round theorems `Papers.arxiv_2403_19867.mpc_regression_multiplicative` and
   `Papers.arxiv_2403_19867.mpc_classification_multiplicative`.
