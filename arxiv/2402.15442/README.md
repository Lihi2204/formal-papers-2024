# GROS: A General Robust Aggregation Strategy (`arXiv:2402.15442`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Alejandro Cholaquidis, Emilien Joly, and Leonardo Moreno, *GROS: A General Robust Aggregation
Strategy* (`arXiv:2402.15442`, 2024).

## Source & Attribution

- **Title**: *GROS: A General Robust Aggregation Strategy*
- **Author(s)**: Alejandro Cholaquidis, Emilien Joly, Leonardo Moreno
- **Copyright**: Copyright © 2024 Alejandro Cholaquidis, Emilien Joly, Leonardo Moreno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15442 (`arXiv:2402.15442v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, constructions, lemmas, propositions, theorems, and
corollaries in Sections 2–4 of `arXiv:2402.15442` under standard Lean axioms:

- **Section 2 (`Core.lean`, `Quantile.lean`, `Concentration.lean`)**:
  - **`Core.lean` & `Concentration.lean`**: the $K$-group majority depth functional
    (`\eqref{eq:def}`), exact $(\lfloor K / 2 \rfloor + 1)$-subset and order-statistic identities,
    attainment and Borel measurable selection on proper metric spaces alongside a complete
    separable metric counterexample (`PolishNoMinimizerCarrier`), the deterministic majority lemma
    (`lem:binomial_argument`), Donoho's finite-sample replacement breakdown point (`Definition 1`,
    $\lceil K / 2 \rceil / n$ vs. $\lfloor (K - 1) / 2 \rfloor / n$), binomial/Hoeffding exceedance
    tail bounds (`\eqref{boundbinom}`), i.i.d. block-splitting independence and identical
    distribution, and sub-Gaussian concentration inequalities (`Theorem 1`, `\eqref{concentration}`,
    `\eqref{concentration2}`).
  - **`Quantile.lean`**: the $q$-quantile generalization $\mu_q^*$ (`manuscript.tex:146-152`) for
    $q \in [0, 1)$, attainment and selector, refutation of the $q = 1$ endpoint, exact breakdown
    point $(K - \lfloor K q \rfloor) / n$ for $q \in [1/2, 1)$ with counterexample against
    $\lceil K / 2 \rceil / n$, and repaired sub-Gaussian concentration for
    $K \ge 2 \log(\delta^{-1}) / (1 - q)^2$ alongside a fixed-$K$ counterexample at $q = 60 / 61$.
- **Section 2.1 & Section 3 (`Misspecification.lean`)**: restricted GROS optimization over
  misspecified target sets $\tilde{\mathcal{M}}$ (`\label{missesp}`, `lem:missesp`, and its
  concentration corollary), and sample-restricted practical GROS optimization over
  $\{\mu_1, \dots, \mu_K\}$ (`\eqref{eq:def_jstar}`, `lem:binomial_practical`, and
  `\eqref{eq:practical_concentration}`), including unconditional attainment, measurable lowest-index
  selection, and sharpness of the factor $3$.
- **Section 4 (`Bandits.lean`, `BanditRegret.lean`, `ClusteringAndRegression.lean`, `SetAndPersistence.lean`)**:
  - **Section 4.2 (`Bandits.lean`, `BanditRegret.lean`)**: stochastic multi-armed bandit
    pseudo-regret decomposition, classical UCB (`\eqref{UCB0}`), Bubeck–Cesa-Bianchi–Lugosi
    Assumption 1 (`\eqref{cond1}`, `\eqref{cond3}`), repaired Remark `\label{bandits}` ($c = 256$
    on exact multiples and $c = 512$ for arbitrary sample sizes $n \ge \lceil 8 \log(\delta^{-1})\rceil$
    via truncated blocks across all $\delta \in (0, 1)$, plus a two-point variance-$1$
    counterexample refuting $c = 16$), Robust UCB logarithmic regret (`rucb_pseudoRegret_le_log`, `gros_rucb_pseudoRegret_le_log`,
    `gros_rucb_pseudoRegret_of_warmup_ceil_le_log`), explicit stochastic Rademacher witness
    (`exists_nontrivial_gros_rucb_witness`), and counterexamples refuting the constant $32$ and the
    fixed-$t_0$ warm-up remark.
  - **Section 4.1 & Section 4.3 (`ClusteringAndRegression.lean`)**: normalized within-cluster sum
    of squares $W_n$, `RobustkM` sample-restricted GROS centroid updates (`robustKMeansCenter`,
    `robustKMeansStep`, Borel measurability of finite centroids, concentration around true cluster
    centers), permutation-invariant classification error (`\eqref{error}`), empirical mesh $L^2$
    pseudometric on `ProbabilityTheory.EmpiricalL2 z`, piecewise-group robust Nadaraya–Watson
    regression (`RANW`, `ranwPiecewiseEstimator`), and end-to-end Nadaraya–Watson minimax
    concentration via Györfi et al. (2002, Theorem 5.2).
  - **Section 4.4 & Section 4.5 (`SetAndPersistence.lean`)**: sample-restricted GROS convex hull
    estimation (`RChull`) under the Hausdorff metric instantiated directly on `compactConvexHull` /
    `sampleConvexHull` with Borel measurability and outlier resilience against full-sample convex
    hulls, and sample-restricted GROS persistence diagram estimation (`RDgm`) on
    `AlgebraicTopology.Wasserstein1DiagramSpace` under the $1$-Wasserstein metric (and comparison to
    the planar bottleneck distance).
  - *Note on numerical experiments*: Monte Carlo simulation plots and boxplots in Section 4
    (`fig_mediasp`–`box_diag`) are empirical numerical experiments rather than mathematical
    theorems and are not reproduced as numerical tables; all underlying mathematical definitions,
    objectives, and theoretical bounds are formalized.

See [Formalization Notes](#formalization-notes) for statement discrepancies identified during formalization and their
compiling counterexamples and repairs.

## Module Map

- [`Papers/arxiv_2402_15442.lean`](Papers/arxiv_2402_15442/) — root export importing all modules
  in `Papers.arxiv_2402_15442`.
- [`Papers/arxiv_2402_15442/Core.lean`](Papers/arxiv_2402_15442/Core.lean) — GROS depth functional, order-statistic
  identity, proper-space attainment and Polish counterexample, deterministic majority lemma, and
  Donoho finite-sample breakdown point.
- [`Papers/arxiv_2402_15442/Quantile.lean`](Papers/arxiv_2402_15442/Quantile.lean) — quantile GROS generalization
  $\mu_q^*$, $q = 1$ refutation, quantile breakdown point, and sub-Gaussian concentration with
  fixed-$K$ counterexample.
- [`Papers/arxiv_2402_15442/Concentration.lean`](Papers/arxiv_2402_15442/Concentration.lean) — binomial/Hoeffding tail
  bounds, block-splitting i.i.d. lemmas, and sub-Gaussian concentration inequalities.
- [`Papers/arxiv_2402_15442/Misspecification.lean`](Papers/arxiv_2402_15442/Misspecification.lean) — misspecified target
  set $\tilde{\mathcal{M}}$ stability/concentration and sample-restricted practical GROS (`j*`).
- [`Papers/arxiv_2402_15442/Bandits.lean`](Papers/arxiv_2402_15442/Bandits.lean) — heavy-tailed multi-armed bandit
  primitives, Assumption 1, and repaired Remark `\label{bandits}` ($c = 256$ / $c = 512$ and
  counterexample to `c = 16`).
- [`Papers/arxiv_2402_15442/BanditRegret.lean`](Papers/arxiv_2402_15442/BanditRegret.lean) — Robust UCB logarithmic
  pseudo-regret theorems (`rucb_pseudoRegret_le_log`, `gros_rucb_pseudoRegret_le_log`), Rademacher
  witness, and counterexamples to constant $32$ and fixed-$t_0$ warm-up.
- [`Papers/arxiv_2402_15442/ClusteringAndRegression.lean`](Papers/arxiv_2402_15442/ClusteringAndRegression.lean) — `RobustkM`
  clustering, permutation classification error, piecewise-group `RANW` regression, and Nadaraya–Watson
  minimax rates.
- [`Papers/arxiv_2402_15442/SetAndPersistence.lean`](Papers/arxiv_2402_15442/SetAndPersistence.lean) — `RChull` Hausdorff
  set estimation on `compactConvexHull` and `RDgm` $1$-Wasserstein / bottleneck persistence diagram
  aggregation.
- [`PaperLib/AlgebraicTopology/PersistentHomology/WassersteinDiagramSpace.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicTopology/PersistentHomology/WassersteinDiagramSpace.lean) —
  reusable $1$-Wasserstein matching cost, quotient metric space `Wasserstein1DiagramSpace`,
  second countability, Borel structure, and comparison with planar bottleneck distance.

## Formalization Notes

During the Lean 4 formalization of Alejandro Cholaquidis, Emilien Joly, and Leonardo Moreno,
*GROS: A General Robust Aggregation Strategy* (`arXiv:2402.15442`, `manuscript.tex`),
the following statement discrepancies were identified and resolved with compiling counterexamples
and sharp repaired theorems under standard Lean axioms.

1. **Attainment of GROS minimizers on general Polish metric spaces (Section 2, line 144)**
   - **Discrepancy**: Line 144 states that because $\mathcal{M}$ is assumed to be a complete and
     separable metric space (a Polish space), the set of minimizers $\mu^*$ of `\eqref{eq:def}` is
     nonempty. In infinite-dimensional or non-locally-compact Polish metric spaces, closed balls
     need not be compact and `grosDepth` need not attain its infimum.
   - **Counterexample**: In [`Papers/arxiv_2402_15442/Core.lean`](Papers/arxiv_2402_15442/Core.lean),
     `exists_polishSpace_not_exists_isGrosMinimizer` constructs the closed discrete subset
     `polishNoMinimizerSet = {2 e₀, -2 e₀, 6 e₀} ∪ {(1 + 1/(m + 1)) e_{m+1} : m ∈ ℕ}` of
     $\ell^2(\mathbb{N})$ (`PolishNoMinimizerCarrier`), proves it is a nonempty complete separable
     (Polish) metric space, and shows that for $\mu_1 = 2 e_0, \mu_2 = -2 e_0, \mu_3 = 6 e_0$ the
     depth values $\sqrt{4 + (1 + 1/(m + 1))^2}$ decrease strictly to $2$ without attaining a
     minimum.
   - **Repair**: Assuming `[ProperSpace M]` and `[Nonempty M]` (closed balls are compact),
     `exists_isGrosMinimizer_of_properSpace` proves existence of a global minimizer and
     `exists_measurable_isGrosMinimizer` constructs a Borel measurable selector.

2. **Maximum-safe vs. minimum-corrupting convention in Donoho's breakdown point (Section 2,
   Definition 1 and line 165)**
   - **Discrepancy**: Definition 1 (lines 155–163) defines the breakdown point $\epsilon_n^* = p^* / n$
     via the *maximum-safe* replacement count
     $p^* = \max\{p \ge 0 : \forall \mathbf{y} \in \mathcal{X}_p,\, \hat{\theta}_n(\mathbf{y}) \text{ is bounded}\}$,
     whereas line 165 states that the finite-sample breakdown point of $\mu^*$ is
     $\lceil K / 2 \rceil / n$. When $p = \lceil K / 2 \rceil = \lfloor (K + 1) / 2 \rfloor$,
     corrupting a single observation in each of $\lceil K / 2 \rceil$ blocks leaves at most
     $\lfloor K / 2 \rfloor$ uncorrupted blocks and drives $\mu^*$ unboundedly.
   - **Counterexample & Repair**: In [`Papers/arxiv_2402_15442/Core.lean`](Papers/arxiv_2402_15442/Core.lean),
     `not_isBreakdownSafe_blockSampleMean_half_succ` proves that for every $K, \ell \ge 1$ and
     every real dataset $x \in \mathbb{R}^{K \ell}$, replacing $\lceil K / 2 \rceil$ coordinates
     drives `blockPartitionEstimator sampleMean` outside every closed ball in $\mathbb{R}$.
     `donohoMinCorruptPoint_blockSampleMean` proves that the Donoho–Huber *minimum-corrupting*
     breakdown point equals $\lceil K / 2 \rceil / n$, while `donohoMaxSafePoint_blockSampleMean`
     proves that the literal maximum-safe fraction of Definition 1 equals
     $\lfloor (K - 1) / 2 \rfloor / n$.

3. **Strict vs. weak inequality in the misspecification lemma (Section 2.1,
   lines 218–225)**
   - **Discrepancy**: The proof of Lemma 3 establishes
     $d(\tilde{\mu}, \eta) \le 2t + \epsilon + \delta$ for every $\delta > 0$ and concludes strict
     inequality $d(\tilde{\mu}, \eta) < 2t + \epsilon$. Passing to the limit $\delta \downarrow 0$
     yields weak inequality $d(\tilde{\mu}, \eta) \le 2t + \epsilon$, and equality can hold.
   - **Counterexample**: In [`Papers/arxiv_2402_15442/Misspecification.lean`](Papers/arxiv_2402_15442/Misspecification.lean),
     `not_dist_lt_two_mul_add_infDist_counterexample` takes $M = \mathbb{R}$, $K = 3$,
     $\mu = (0, 0, 2)$, $\eta = 0$, $t = 0$, and $\tilde{\mathcal{M}} = [1, 2]$, so
     $\epsilon = d(\eta, \tilde{\mathcal{M}}) = 1 > 0$ and $\tilde{\mu} = 1$ is the unique
     restricted minimizer with $d(\tilde{\mu}, \eta) = 1 = 2t + \epsilon$.
   - **Repair**: `dist_le_two_mul_add_infDist_of_isGrosRestrictedMinimizer` proves the sharp bound
     $d(\tilde{\mu}, \eta) \le 2t + \mathrm{infDist}(\eta, \tilde{\mathcal{M}})$.

4. **Notation in the misspecification corollary and proof of Lemma 4 (Section 2.1, line 229, and
   Section 3, line 254)**
   - **Discrepancy**: In the corollary following Lemma 3 (line 229), the target characteristic is
     introduced as $\mu$ in the first sentence and denoted $\eta$ in
     $d(\eta, \tilde{\mathcal{M}}) = \epsilon$ and $d(\tilde{\mu}, \eta)$. In the proof of Lemma 4
     (`\label{lem:binomial_practical}`, line 254), the text writes "$|I_0|$ at least $K / 2$"
     whereas `\eqref{eq:def_jstar}` gives $|I_0| > K / 2$ (needed for $|I| + |I_0| > K$ when $K$ is
     even).
   - **Repair**: [`Papers/arxiv_2402_15442/Misspecification.lean`](Papers/arxiv_2402_15442/Misspecification.lean) states
     `gros_concentration_misspecified` consistently with $\eta$ as the target parameter and uses the
     exact strict majority `K / 2 < I₀.card` in `dist_le_three_mul_of_isGrosSampleMinimizer`.

5. **Confidence constant $c = 16$ in Remark `\label{bandits}`, regret constant $32$, and fixed-$t_0$
   warm-up (Section 4.2, Remark `\label{bandits}`, line 356, and lines 364–370)**
   - **Discrepancy**: Remark `\label{bandits}` (`manuscript.tex:356`) states that GROS with
     $K = \lceil 8 \log(\delta^{-1}) \rceil$ groups fulfills Assumption 1 with $\epsilon = 1$,
     $v = \mathbb{V}(P_i)$, and $c = 16$. When $n = K \ell$ observations are split into $K$
     groups of size $\ell = n / K$, each group sample mean has variance
     $\mathbb{V}(P_i) / \ell = K \mathbb{V}(P_i) / n$, so Theorem 1 gives confidence radius
     $4 \sqrt{K v / n} = \sqrt{16 \lceil 8 \log(\delta^{-1}) \rceil v / n}$, which scales at least
     as $128 \log(\delta^{-1}) v / n$ rather than $16 \log(\delta^{-1}) v / n$, and $c = 16$ fails
     even at $\ell = 1$. Moreover, at $\epsilon = 1$ with confidence schedule $\delta_t = t^{-2}$ and
     index $\hat{\mu} + v^{1/2}(c \log(t^2) / s)^{1/2}$, solving $2 r(s, t) \le \Delta_i$ gives
     $s \ge 8 c v \log(t) / \Delta_i^2 = 128 v \log(t) / \Delta_i^2$ (leading coefficient $128$,
     not $32$, even at $c = 16$). Finally, lines 364–366 (`manuscript.tex:364-366`) verify
     $N_{t_0, i} / \lceil 8 \log(t_0^2) \rceil \ge 1$ only at a fixed warm-up time $t_0$, whereas
     for any fixed pull count $N_0 \ge 1$ there exist rounds $t > t_0$ with
     $N_0 < \lceil 8 \log(t^2) \rceil$.
   - **Counterexamples & Repairs**:
     - In [`Papers/arxiv_2402_15442/Bandits.lean`](Papers/arxiv_2402_15442/Bandits.lean):
       `not_gros_fulfillsRobustMean_c16` constructs the $61$-fold product of the two-point
       mean-$0$, variance-$1$ distribution $\frac{9}{13}\delta_{-2/3} + \frac{4}{13}\delta_{3/2}$
       with $K = n = 61$ and $\delta = e^{-61/8} \in (0, 1)$, proving
       $\mathbb{P}(\mu^* > \sqrt{16 \log(\delta^{-1}) / n}) > \delta$.
       `gros_fulfillsRobustMean_exact_group` proves the exact radius $4\sqrt{K v / n}$,
       `gros_fulfillsRobustMean_repaired` proves Assumption 1 holds with $c = 256$ on exact
       multiples $n = K \ell$ for all $\delta \in (0, 1)$ (via Cantelli's one-sided inequality
       when $K = 1$, $\delta > e^{-1/8}$), and `gros_fulfillsRobustMeanAssumption` proves
       `FulfillsRobustMeanAssumption` with $c = 512$ for all $\delta \in (0, 1)$ and all
       arbitrary sample sizes $n \ge \lceil 8 \log(\delta^{-1})\rceil$ via uniform truncated
       blocks (`unbalancedBlock`).
     - In [`Papers/arxiv_2402_15442/BanditRegret.lean`](Papers/arxiv_2402_15442/BanditRegret.lean):
       `not_rucb_regret_const_32_from_c16` establishes the exact $4\times$ discrepancy between
       $32$ and $128$, `not_warmup_t0_sufficient_for_all_t` refutes the fixed-$t_0$ warm-up claim,
       `rucb_pseudoRegret_eps_one_le_log` proves logarithmic pseudo-regret with explicit constant
       $16 c$ under $\delta_t = t^{-4}$, `gros_rucb_pseudoRegret_le_log` and
       `gros_rucb_pseudoRegret_of_warmup_ceil_le_log` instantiate Robust UCB with
       `grosBanditMeanEstimator` ($c = 512$) and horizon-calibrated warm-up
       $m_0 = \lceil 8 \log(T^4) \rceil$, and `exists_nontrivial_gros_rucb_witness` constructs a
       jointly non-vacuous two-armed stochastic Rademacher witness.

6. **Missing parentheses and Lipschitz prefactor in the regression rate display (Section 4.3,
   line 436)**
   - **Discrepancy**: Substituting $h = c' (K / n)^{1 / (d + 2)}$ into the Györfi et al. MSE
     bound $c (\sigma^2 + \sup_{x \in \mathcal{X}} m(x)^2) / ((n / K) h^d) + \lambda^2 h^2$ gives
     $(c (c')^{-d} (\sigma^2 + \sup_{x \in \mathcal{X}} m(x)^2) + \lambda^2 (c')^2) (n / K)^{-2 / (d + 2)}$.
     Line 436 prints the exponents without parentheses as `2/d+2` and `-2/d+2` and omits the
     additive $\lambda^2 (c')^2$ bias term in
     $c'' (\sigma^2 + \sup_{x \in \mathcal{X}} m(x)^2)^{2 / (d + 2)} (n / K)^{-2 / (d + 2)}$, which
     vanishes when $\sigma = 0$ and $m = 0$ even when $\lambda > 0$.
   - **Counterexample & Repair**: In
     [`Papers/arxiv_2402_15442/ClusteringAndRegression.lean`](Papers/arxiv_2402_15442/ClusteringAndRegression.lean),
     `not_gyorfi_line436_formula_when_zero_target` verifies that the true Györfi bandwidth bound is
     strictly positive at $\sigma = 0, M_\infty = 0, \lambda = 1$ while the right-hand side of
     line 436 is $0$, while `gyorfi_bandwidth_mse_rate`, `gyorfi_gros_concentration_rate`,
     `ranw_nadarayaWatson_minimax_concentration`, and
     `ranw_piecewise_nadarayaWatson_minimax_concentration` prove the corrected MSE and
     end-to-end Nadaraya--Watson minimax GROS concentration rates.

7. **Quantile GROS endpoint $q = 1$, breakdown point, and fixed-$K$ concentration (Section 2,
   Remark, `manuscript.tex:146-152`)**
   - **Discrepancy**: The Remark in Section 2 (`manuscript.tex:146-152`) defines the quantile
     generalization $\mu_q^* = \arg\min_{\nu \in \mathcal{M}} \min_{I : |I| > K q} \max_{j \in I}
     d(\mu_j, \nu)$ for $q \in [1/2, 1]$ and asserts that all results presented for $q = 1/2$
     remain true for any $q \in [1/2, 1]$. Three aspects fail for $q \in (1/2, 1]$:
     (a) at $q = 1$, no subset $I \subseteq \{1, \dots, K\}$ satisfies $|I| > K \cdot 1 = K$, so the
     subset family is empty for every $K$; (b) for $q \in (1/2, 1)$, the Donoho minimum-corrupting
     breakdown point is $(K - \lfloor K q\rfloor)/n = \lceil K(1-q)\rceil/n$ rather than
     $\lceil K/2\rceil/n$; and (c) concentration at failure level $\delta$ fails if $K$ is kept at
     the $q = 1/2$ value $\lceil 8 \log(\delta^{-1})\rceil$ when $q > 1/2$.
   - **Counterexamples & Repairs**: In [`Papers/arxiv_2402_15442/Quantile.lean`](Papers/arxiv_2402_15442/Quantile.lean):
     - `grosQuantileSubsetFamily_one_eq_empty` and `not_exists_subset_card_gt_mul_one` refute
       $q = 1$ feasibility for every $K$.
     - `donohoMinCorruptPoint_quantileBlockSampleMean` establishes the exact breakdown point
       $(K - \lfloor K q\rfloor)/n$ for $q \in [1/2, 1)$, whereas
       `not_donohoMinCorruptPoint_quantile_eq_half_ceil` proves that at $K = 4, \ell = 1, q = 3/4$
       the breakdown point equals $1/4 \neq 1/2 = \lceil K/2\rceil/n$.
     - `not_grosQuantile_concentration_fixed_K` constructs an i.i.d. two-point mean-$0$,
       variance-$1$ distribution ($9$ with probability $1/82$, $-1/9$ with probability $81/82$) at
       $K = 61 = \lceil 8 \log(\delta^{-1})\rceil$, $\delta = e^{-61/8}$, and $q = 60/61$, proving
       $\mathbb{P}(d(\mu_q^*, 0) > 4\sqrt{1}) = 1 - (81/82)^{61} > \delta$.
     - `grosQuantile_concentration_unbalanced` and `grosQuantile_concentration_theoretical` prove
       the sharp bound $\mathbb{P}(d(\mu_q^*, \mu) > 2\sqrt{2/(1-q)}\sqrt{v}) \le \delta$ for
       $q \in [1/2, 1)$ whenever $K \ge 2 \log(\delta^{-1}) / (1 - q)^2$.
