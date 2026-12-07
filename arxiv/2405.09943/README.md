# Formalization of `arXiv:2405.09943v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Tino Werner, *"Robust Statistics meets elicitability: When fair model validation breaks down"* (`arXiv:2405.09943v1`, `arXiv:2405.09943v1`, source `RobElic.tex`).

## Formalization Notes

All items below concern compiled text in `RobElic.tex` (`arXiv:2405.09943v1`, `arXiv:2405.09943v1`). Every discrepancy is witnessed on genuine probability-measure and permutation carriers satisfying all standing assumptions of the paper and accompanied by a amended theorem proved in [`Papers/arxiv_2405_09943/Errata.lean`](Papers/arxiv_2405_09943/Errata.lean) under standard Lean axioms.

---

### 1. Normalization Factor in the Oracle-Cleaned Empirical Average (Section 3.3, line 255)

- **Compiled statement**: In the Example of Section 3.3 (`RobElic.tex`, line 255), given i.i.d. observations $Y_i \sim F_t = (1 - t)F + tG$ ($t \in (0, 1)$) with weights $w_i = \mathbf{1}(Y_i\text{ stems from }F)$, the text states that
  $$\frac{1}{n} \sum_{i=1}^n w_i (Y_i - \mu)^2$$
  converges to $\mathbb{E}_F[(Y_1 - \mu)^2]$.
- **Note**: Because $w_i (Y_i - \mu)^2$ equals $(Y_i - \mu)^2$ on the $(1 - t)$-proportion of observations drawn from $F$ and $0$ on the $t$-proportion drawn from $G$, its expectation under the paired mixture law `(1 - t) • δ_true × F + t • δ_false × G` (`oracleMixtureLaw`) is $(1 - t)\,\mathbb{E}_F[(Y_1 - \mu)^2]$. By the strong law of large numbers (`oracleCleanedSqAvg_tendsto_ae`), the $1/n$-normalized average converges almost surely to $(1 - t)\,\mathbb{E}_F[(Y_1 - \mu)^2]$ rather than $\mathbb{E}_F[(Y_1 - \mu)^2]$. For the paper's Gaussian–Cauchy mixture $0.5\,\mathcal{N}(0, 1) + 0.5\,\mathrm{Cauchy}(0, 1)$ at $\mu = 0$ (`oracleCleanedSqAvg_discrepancy_benchmark`), the limit is $1/2 \neq 1 = \mathbb{E}_{\mathcal{N}(0,1)}[Y^2]$.
- **Formalization**: Dividing by the realized clean count $\sum_{i=1}^n w_i$ (`oracleSelfNormSqAvg_tendsto_ae`, and more generally under random thinning `oracleThinnedSelfNormAvg_tendsto_ae` in `ContaminationAndTrimming.lean`) or by $n(1 - t)$ (`oracleRescaledSqAvg_tendsto_ae`) restores almost-sure convergence to $\mathbb{E}_F[(Y_1 - \mu)^2]$ for all $t \in [0, 1)$. Moreover, when $t < 1$ is fixed, scaling squared error by $(1 - t)$ remains strictly consistent for the mean (`scaled_squaredLoss_isMeasureStrictlyConsistent_mean`), matching the paper's qualitative elicitability conclusion.

---

### 2. Supremum Placement in the Breakdown Upper Bound (Section 3.4, Proposition `\ref{fsbdpLE}`, line 293)

- **Compiled statement**: Proposition `\ref{fsbdpLE}` (`RobElic.tex`, line 293) writes for an unbounded loss $L$ in the setting of Definition `\ref{bdpcons}`:
  $$\varepsilon^*(L, k, \mathcal{F}, r) = \min\Bigl\{\frac{m}{k} \;\Big|\; \sup_{F_r^{(1)},\dots,F_r^{(m)}, F_0^{(1)},\dots,F_0^{(k-m)}} \mathbb{E}[L(t, (Y_1,\dots,Y_k))] = \infty \Bigr\},$$
  describing the right-hand side as an upper bound on $\varepsilon^*(L, k, \mathcal{F}, r)$ (and pairing it with `=` in Eq. `\ref{fsbdpLE}`).
- **Note**: Placing $\sup$ over the marginals *outside* the expectation $\mathbb{E}[L(t, \cdot)]$ fails in both directions (`=` and `≤`) even when $L$ is unbounded (`absLoss_unbounded`), $k = 1$, and $\mathcal{F} = \{\mathcal{N}(\mu, 1) \mid \mu \in \mathbb{R}\}$:
  1. **Counterexample to `=` (`prop_fsbdpLE_equality_counterexample`)**: Under the $1$-Wasserstein distance `TauCeti.wassersteinEDist 1` at radius $r = 2$, the absolute loss $L_1(x, y) = |x - y|$ is strictly consistent for the mean on $\mathcal{F}$ (`absLoss_isMeasureStrictlyConsistent_gauss`), breaks down at fraction $1$ via symmetric two-point mixtures where the mean and median disagree (`bdpStrictConsistency = fullBdpStrictConsistency = 1`, bridged via `bdpStrictConsistency_wassersteinEDist_absLoss_eq_one` in `BreakdownOfElicitability.lean`), yet every individual measure $P$ with $W_1(\mathcal{N}(\mu_0, 1), P) \le 2$ satisfies $\int |t - y|\,\mathrm{d}P(y) \le 6$, so `infSupScoreSet = ∅` and $1$ does not witness divergence of $\sup \mathbb{E}[L_1]$.
  2. **Counterexample to `≤` (`prop_fsbdpLE_upper_bound_counterexample`)**: Under the finite-second-moment total-variation distance `tvL2EDist` at radius $r = 1$, squared loss $(x - y)^2$ remains integrable and strictly consistent on the entire contamination ball (`fullStrictConsBreakdownSet = ∅`, so no breakdown exists—`∞` on the unguarded breakdown set, or `1` under the `[0, 1]`-guarded convention), whereas the sequence $Q_K = \frac{1}{2}\mathcal{N}(0, 1) + \frac{1}{4}(\delta_{-K} + \delta_K)$ lies inside the radius-$1$ ball with mean $0$ and satisfies $\mathbb{E}_{Q_K}[(0 - Y)^2] \to \infty$ as $K \to \infty$, giving `1 ∈ infSupScoreSet`.
- **Formalization**: Replacing the family-wide supremum by single-tuple non-integrability—existence of a contaminated $k$-tuple marginal profile `marg` for which $y \mapsto L(t, y)$ fails $(⨂_i \mathrm{marg}_i)$-integrability (`singleTupleNonIntegrableSet`)—yields a valid, sharp upper bound on the full strict-consistency breakdown point (`sInf_fullStrictConsBreakdownSet_le_sInf_singleTupleNonIntegrableSet` in `Errata.lean`, bridged to `fullBdpStrictConsistency_le_sInf_singleTupleNonIntegrableSet` in `BreakdownOfElicitability.lean`). (On Eq. `\ref{fsbdpL}` of Definition `\ref{bdpcons}`, note also that when expectations fail to exist, formalizing strict-consistency breakdown via `fullStrictConsBreakdownSet` captures non-integrability alongside integrable score reversals `strictConsBreakdownSet`.)

---

### 3. Sign Convention in the Hard Ranking Loss Formula (Section 5.3.1, line 432)

- **Compiled statement**: Section 5.3.1 (`RobElic.tex`, line 432) cites strict consistency of the hard ranking loss from Werner (2021) (cf. Section 3.4, Eq. `\ref{rankloss}`) and writes:
  $$L(\pi, \hat{\pi}) = \frac{1}{K(K - 1)} \sum_{k \ne l} \mathbf{I}\bigl((\pi_k < \pi_l)(\hat{\pi}_k < \hat{\pi}_l)\bigr).$$
- **Note**: In the indicator formula above, $(\pi_k < \pi_l)(\hat{\pi}_k < \hat{\pi}_l)$ tests $\pi_k < \pi_l \land \hat{\pi}_k < \hat{\pi}_l$, which counts **concordant** rather than **discordant** pairs (contrast Eq. `\ref{rankloss}`, $(y_i - y_j)(\hat{y}_i - \hat{y}_j) < 0$). As formalized on permutations `Equiv.Perm (Fin K)` via `hardRankingLossRaw`, for every $K \ge 2$ and every permutation $\sigma$:
  - the true ranking receives loss $1/2$ (`hardRankingLossRaw_self_eq_half`),
  - the completely reversed ranking $\sigma \circ \mathrm{rev}$ achieves loss $0 < 1/2$ (`hardRankingLossRaw_rev_eq_zero`, `hardRankingLossRaw_rev_lt_self`), and
  - `hardRankingLossRaw` maximizes rather than minimizes expected loss at $\sigma$, failing even weak consistency on Condorcet-consistent distributions (`hardRankingLossRaw_not_isMeasureConsistent_condorcet`).
- **Formalization**: Counting discordant ordered pairs $\sigma(k) < \sigma(l) \land \hat{\sigma}(l) < \hat{\sigma}(k)$ (`hardRankingLoss`, and its score-vector form `hardRankingLossScore` / `hardRankingLossPerm` in `RankingAndMedianElicitability.lean`) gives `hardRankingLoss K σ σHat = 0 ↔ σHat = σ` (`hardRankingLoss_eq_zero_iff`), strict consistency for `condorcetRankSet K` on `condorcetMeasureFamily K` (`hardRankingLoss_isMeasureStrictlyConsistent_condorcet`), and exact agreement with Kendall's $\tau_b$ via $\tau_b(r, \hat{r}) = 1 - 4 L_{\mathrm{hard}}(r, \hat{r})$ (`kendallTauB_eq_one_sub_four_mul_hardRankingLossScore`).

## Source & Attribution

- **Title**: *Robust Statistics meets elicitability: When fair model validation breaks down*
- **Author(s)**: Tino Werner
- **Copyright**: Copyright © 2024 Tino Werner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09943 (`arXiv:2405.09943v1`, `arXiv:2405.09943v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

Every mathematical definition, lemma, proposition, analytical example, counterexample, and amended statement in the compiled manuscript (`RobElic.tex`, `arXiv:2405.09943v1`) is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or external axiomatized pillars (`#print axioms Papers.arxiv_2405_09943`). Empirical R simulation runs and JPEG plots are outside mathematical theorem scope (see below).

- **Included**: measure-level elicitability and identifiability (`PaperLib.Statistics.Elicitability.Measure`), squared-loss order preservation and Gaussian linear-regression SNR/risk (`Sec. 1.1–1.2`), Osband's variance non-elicitability and Fissler–Ziegel joint `(mean, variance)` elicitability (`Sec. 2.1`), contamination neighborhoods and finite-sample breakdown points for mean/median/`arctan`-mean (`Sec. 2.2`), Cauchy contamination moment breakdown and body comparability (`Sec. 1.3`), target mismatch under contamination (`Sec. 3.1`, `Sec. 6`), non-elicitability/non-identifiability of trimmed means vs. Huber-trimmed test evaluation (`Sec. 3.2`), oracle cleaning/random thinning, clipped-loss shift invariance, and `arctan ∘ squaredLoss` bias (`Sec. 3.3`), strict-consistency and elicitability breakdown points, mean breakdown at every positive radius, and pairwise ranking breakdown point `1/2` (`Sec. 1.5`, `Sec. 3.4`), empirical BDP asymptotics, U-statistic subset contamination, cross-validation fold bounds, LOO/inner/outer trimming heuristics, and regression/classification DGP and 36-scenario parameter grids (`Sec. 3.5`, `Sec. 4.1–4.2`, `Sec. 5.1–5.2`), hard/weak ranking validation losses and Kendall's `τ_b` identity (`Sec. 5.3.1`, `Sec. 5.4.1`), and modified median-elicitability counterexamples (`Sec. 6`), together with formalized counterexamples and repairs for three compiled-source discrepancies in `## Formalization Notes`.
- **Outside mathematical theorem scope**: empirical software runs in R (`lm`, `ltsReg`, `glmrob`, `glmnet`, `sparseLTS`, `glmboost`) and the empirical JPEG figures referenced by `RobElic.tex` (image files are not included in the staged archive), as well as `%`-commented draft blocks excluded from compilation.

## Module Inventory

- **Reusable library module (`PaperLib`)**:
  - `PaperLib/Statistics/Elicitability/Measure.lean`: measure-level consistency, strict consistency, elicitability, identifiability, Osband's convex-level-sets principle, Radon–Nikodym `withDensity` bridge, `meanMeasureSet`, `not_isMeasureElicitable_variance`, `isMeasureStrictlyConsistent_meanVariance` (Fissler–Ziegel), and Cauchy tail/convex-mixture non-integrability (`ProbabilityTheory.not_integrable_*_cauchyMeasure`).
- **Paper formalization (`Papers.arxiv_2405_09943`)**:
  - `Papers/arxiv_2405_09943.lean`: top-level umbrella importing all seven submodules.
  - `Papers/arxiv_2405_09943/Preliminaries.lean`: Sec. 1.1–1.2, 1.4, and 2.1–2.2 (`isConsistentFor`, `isStrictlyConsistentFor`, `squaredLoss_orderPreserving`, `regressionSNR`, `linearRegression_risk_unique_minimizer`, `variance_not_measureElicitable`, `meanVariance_joint_measureElicitable`, `contaminationBall`, `convexContaminationBall`, `finiteSampleBDP` for sample mean, sample median, and `arctan ∘ sampleMean`).
  - `Papers/arxiv_2405_09943/Errata.lean`: formal counterexamples and amended theorems for the three statement discrepancies in Sec. 3.3, Sec. 3.4 (`\ref{fsbdpLE}`), and Sec. 5.3.1.
  - `Papers/arxiv_2405_09943/ContaminationAndTrimming.lean`: Sec. 1.3, 3.1–3.3, and 6 (`cauchyContaminatedLaw`, Gaussian/Cauchy body comparability, `ideal_mean_suboptimal_under_contamination`, `trimmedMean_not_isMeasureElicitable`, `trimmedMean_not_isMeasureIdentifiable`, `empiricalFiniteMeasure_trimmed_mem_measureTrimmingSet`, `oracleThinnedLaw`, `clippedLoss_intercept_shift_invariant`, `arctan_squaredLoss_not_isMeasureConsistent_mean`).
  - `Papers/arxiv_2405_09943/BreakdownOfElicitability.lean`: Sec. 1.5 and 3.4 (`contBallUnion`, `statTVEDist`, `StrictConsistencyBreaksDown`, `ElicitabilityBreaksDown`, `mean_elicitabilityBreaksDown_of_pos`, `bdpStrictConsistency`, `fullBdpStrictConsistency`, and bridges to `Errata`).
  - `Papers/arxiv_2405_09943/RankingBreakdownAndEmpiricalBDP.lean`: Sec. 3.4–3.5 (`pairwiseRankLoss`, `pairwiseRankLossPerm_isMeasureStrictlyConsistent`, `coordTupleBdpStrictConsistency_pairwiseRankLossPerm_eq_half`, `familyEmpiricalBDP`, `badTupleSubsets`, `card_badTupleSubsets_eq_sum`, `empiricalUStat_ge_of_one_bad_tuple`).
  - `Papers/arxiv_2405_09943/TrimmingAndSimulation.lean`: Sec. 3.2, 3.5, 4.1–4.2, and 5.1–5.2 (`trimmedTestMSE`, `empiricalUStat_eq_integral_subsampleSampleLaw`, `exists_fold_contamination_gt_half`, `loo_contamination_rate_le_half`, `innerTrimmedMean`, `outerTrimmedMean`, `variance_sum_gaussian_signal`, `centeredLogitProb`, `RegressionScenario`, `ClassificationScenario`, and 36-row benchmark grids).
  - `Papers/arxiv_2405_09943/RankingAndMedianElicitability.lean`: Sec. 5.3.1, 5.4.1, and 6 (`hardRankingLossScore`, `hardRankingLossPerm`, `kendallTauB_eq_one_sub_four_mul_hardRankingLossScore`, `weakRankingLoss`, `IsMeasureMedianConsistent`, `IsMeasureMedianStrictlyConsistent`, `squaredLoss_not_isMeasureMedianConsistent_mean`, `exists_medianStrictlyConsistent_contaminated_suboptimal`).

See `## Formalization Notes` for detailed mathematical notes on the three compiled-source discrepancies.
