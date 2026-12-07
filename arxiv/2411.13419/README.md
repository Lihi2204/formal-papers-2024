# Forest Fire Model on $\mathbb{Z}_+$ with Delays (`arXiv:2411.13419`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Compiled source: `revision1__1_.tex` (Satyaki Bhattacharya and
Stanislav Volkov, *"Forest Fire Model on $\mathbb{Z}_+$ with Delays"*, revision 1 dated
31 March 2025; `arXiv:2411.13419`, DOI `10.1017/jpr.2025.10040`, *Journal of Applied Probability*).

### 1. Section 3.2, Theorem 3.6(d): Pathwise Almost-Sure Limit vs. Deterministic Essential Upper Bound

- **Location**: `revision1__1_.tex`, Section 3.2 (*Non-identically
  distributed $\Delta$'s*), Theorem 3.6(d) (line 383) and proof (line 418).
- **Compiled statement vs. proof**:
  Part (d) of the theorem states the tail hypothesis for $c > 1$ as
  $$\mathbb{E}\Delta_x = \frac{c + o(1)}{x}, \qquad \mathbb{P}\!\left(\lim_{x \to \infty} |\Delta_x|\sqrt{x} = 0\right) = 1.$$
  In the proof (line 418), however, the authors write $0 \le \Delta_x \le C_x$ a.s. with
  $C_x \le \delta/\sqrt{2x}$ for all large $x$, in order to apply Hoeffding's inequality to
  $\sum_{x=0}^{n-1} \Delta_x^{(i)}$ with $\sum_{x=1}^{n-1} C_x^2 \le \delta^2 \log n$.
  The weaker pathwise almost-sure condition $\mathbb{P}(\lim_{x\to\infty} |\Delta_x|\sqrt{x} = 0) = 1$
  does not yield deterministic essential bounds $C_x = o(1/\sqrt{x})$ and is insufficient for the
  conclusion.
- **Genuine-carrier counterexample** (`inhomog_part_d_counterexample` in
  [`InhomogeneousDelay.lean`](Papers/arxiv_2411_13419/InhomogeneousDelay.lean), built on `inhomogCounterLaw` in
  [`AnalyticEstimates.lean`](Papers/arxiv_2411_13419/AnalyticEstimates.lean)):
  Take $\theta \equiv 0$, unit-rate $\exp(1)$ regrowth times, and at each site $x \in \mathbb{N}$
  let $(\Delta_{x,i})_{i \ge 0}$ be i.i.d. with law $\mu_x = \delta_1$ for $x \le 1$ and
  $$\mu_x = \left(1 - \frac{2}{x^2}\right)\delta_0 + \frac{2}{x^2}\delta_x \qquad (x \ge 2).$$
  On the canonical product space `ForestFireSample` with measure
  `forestFireMeasure 1 (fun _ _ ↦ Measure.dirac 0) (fun x _ ↦ inhomogCounterLaw x)`:
  1. All standing independence and per-site i.i.d. assumptions hold (`IsIndepForestFire`).
  2. Every $\Delta_{x,0}$ is integrable with $x\,\mathbb{E}[\Delta_{x,0}] = 2 \to 2 > 1$.
  3. Since $\sum_{x \ge 2} 2/x^2 < \infty$, the first Borel–Cantelli lemma implies $\Delta_{x,0} = 0$
     for all sufficiently large $x$ a.s., so $|\Delta_{x,i}|\sqrt{x} \to 0$ as $x \to \infty$ a.s.
     for every $i$.
  4. Nevertheless, because the partial sums $\sum_{j \ge 0} \Delta_{x_0 + j, 0}$ are a.s. finite
     for each $x_0$, almost surely no infinite fire occurs (`firstInfFire = ⊤` a.s., refuting
     `∀ᵐ ω ∂P_ce, firstInfFire < ⊤`).
- **Amended formalization**:
  [`ae_firstInfFire_lt_top_of_tendsto_mul_integral_and_essSup`](Papers/arxiv_2411_13419/InhomogeneousDelay.lean) proves the
  intended conclusion (`firstInfFire < ⊤` a.s.) under the deterministic essential upper-bound
  assumption used in line 418 of the proof: there exists $C : \mathbb{N} \to \mathbb{R}$ such that
  $C_x\sqrt{x} \to 0$ and $\Delta_{x,0} \le C_x$ a.s. for every $x$.

## Source & Attribution

- **Title**: *Forest fire model on $\mathbb{Z}_+$ with delays*
- **Author(s)**: Satyaki Bhattacharya, Stanislav Volkov
- **Copyright**: Copyright © 2025 Satyaki Bhattacharya, Stanislav Volkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.13419v2 (`arXiv:2411.13419v2`); DOI: https://doi.org/10.1017/jpr.2025.10040; Journal of Applied Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the compiled mathematical content of
`revision1__1_.tex` (revision 1, 31 March 2025; published in
*Journal of Applied Probability*, DOI `10.1017/jpr.2025.10040`), including its graphical
representation (`represent-constant.jpeg`, `represent.jpeg`, and inline figure `fig3`), inside
`namespace Papers.arxiv_2411_13419` and re-exported by `Papers/arxiv-2411.13419.lean`.

- **Conditional results**: Following the source paper, Lemma 4.6(b)
  (`ae_eventually_recordMax_succ_le_rpow_of_secondBurnLogConjecture`) and Theorem 4.5
  (`ae_exists_pos_eventually_siteFireTime_le_mul_log_of_secondBurnLogConjecture`) assume the open
  Conjecture 4.4 explicitly via `SecondBurnLogConjectureFor` and `SecondBurnLogConjecture`.
- **Formalization note & repair**: In Section 3.2(d), the statement assumes only the pathwise limit
  $\mathbb{P}(\lim_{x \to \infty} |\Delta_x|\sqrt{x} = 0) = 1$, whereas the proof relies on
  deterministic essential upper bounds $\Delta_x \le C_x$ a.s. with $C_x = o(1/\sqrt{x})$.
  We supply both a genuine-carrier counterexample (`inhomog_part_d_counterexample`) and the sharp
  amended theorem (`ae_firstInfFire_lt_top_of_tendsto_mul_integral_and_essSup`); see
  `## Formalization Notes`.
- **Expository discussion**: All 13 numbered/named mathematical items and 4 remarks are formalized;
  the unnumbered expository derivation after Remark 3.5 expressing $\mathbb{P}(\kappa > n)$ as an
  expectation over finite-fire coupling times is not set as a theorem/proposition in the source and
  is not separately stated as a theorem here.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`ProbabilisticLemmas.lean`](Papers/arxiv_2411_13419/ProbabilisticLemmas.lean) | Safe infinite products `seqProdProb`, positive linear drift (Lemma 2.2), random-walk fluctuation via Spitzer survival, Hoeffding, and monotone-antitone bounds |
| [`AnalyticEstimates.lean`](Papers/arxiv_2411_13419/AnalyticEstimates.lean) | Constant-delay integral bounds & asymptotics, harmonic sums, `inhomogCounterLaw`, localized conditional Borel–Cantelli, and monotone drift bounds |
| [`ForestFire.lean`](Papers/arxiv_2411_13419/ForestFire.lean) | Pathwise recursion (`originFireTime`, `fireReaches`, `fireArrivalTime`, `siteFireCount`, `siteFireTime`, `treeAppearanceTime`), Remark 1.1 (`arrow_noncrossing_of_lt`), and regime reductions |
| [`ForestFireOccupancy.lean`](Papers/arxiv_2411_13419/ForestFireOccupancy.lean) | Occupancy indicator `siteOccupancy`, right-continuity, `fireReach`, `firstInfFire`, `recordFireIdx`, `recordMax`, locality, and measurability |
| [`ForestFireProcess.lean`](Papers/arxiv_2411_13419/ForestFireProcess.lean) | `IsForestFireProcess`, a.s. infinite site-burn theorem, and canonical product space (`ForestFireSample`, `forestFireMeasure`) |
| [`StoppedFiltration.lean`](Papers/arxiv_2411_13419/StoppedFiltration.lean) | Sub-σ-algebra conditional expectation bounds and `stoppedFiltration` for `ℕ∞`-valued monotone stopping sequences |
| [`IndependenceBridge.lean`](Papers/arxiv_2411_13419/IndependenceBridge.lean) | `driverCoord`, `IsIndepForestFire`, prefix truncation `truncDriver`, and spatial filtrations `siteFiltration` / `recordSpatialFiltration` |
| [`InfiniteFireExistence.lean`](Papers/arxiv_2411_13419/InfiniteFireExistence.lean) | Section 2: `recordFiltration`, Lemma 2.2 (`exists_pos_linear_lower_bound_delta`), Theorem 2.1 (`ae_firstInfFire_lt_top`, `measure_firstInfFire_lt_top_eq_one`), and sample witness |
| [`InstantBurning.lean`](Papers/arxiv_2411_13419/InstantBurning.lean) | Section 3 & 3.1: Theorem 3.1 uniqueness, Remark 3.2, Theorem 3.3 coupling (`firstInfFireTime`, `shiftedRegrowth`, `siteOccupancy_const_delay_add`), Proposition 3.4, Remark 3.5 |
| [`InhomogeneousDelay.lean`](Papers/arxiv_2411_13419/InhomogeneousDelay.lean) | Section 3.2: Theorem 3.6(a)–(c), counterexample `inhomog_part_d_counterexample`, and amended Theorem 3.6(d) |
| [`InstantSpread.lean`](Papers/arxiv_2411_13419/InstantSpread.lean) | Section 4 (Part 1): stretch/jump decomposition, Theorem 4.1 (`ae_firstInfFire_eq_top_zero_delta`), Lemma 4.2, and Lemma 4.3 |
| [`RecordPreFiltration.lean`](Papers/arxiv_2411_13419/RecordPreFiltration.lean) | Pre-next spatial σ-algebra `preNextSpatialSigma` and stopped filtration `recordPreFiltration` |
| [`SuperPolynomialGrowth.lean`](Papers/arxiv_2411_13419/SuperPolynomialGrowth.lean) | Section 4 Lemma 4.6(a): super-polynomial growth `ae_eventually_rpow_le_recordMax` |
| [`DoublyExponentialGrowth.lean`](Papers/arxiv_2411_13419/DoublyExponentialGrowth.lean) | Section 4 Theorem 4.7 & Remark 4.8: second-burn bound, capture, polynomial amplification, and doubly exponential growth + sample witness |
| [`InstantSpreadGrowth.lean`](Papers/arxiv_2411_13419/InstantSpreadGrowth.lean) | Section 4 Conjecture 4.4 (`SecondBurnLogConjecture`), Lemma 4.6(b), and conditional Theorem 4.5 (`O(log n)` first-burn upper bound) |

## Source-to-Lean Correspondence

| Source Item (`revision1__1_.tex`) | Primary Lean Declaration(s) |
|:--- |:--- |
| `eq:nus`, Section 1 (1)–(5) | `originFireTime`, `fireReaches`, `fireArrivalTime`, `siteFireTime`, `siteOccupancy`, `continuousWithinAt_siteOccupancy_Ici` |
| Remark 1.1 (lines 130–132) | `arrow_noncrossing_of_lt` |
| Theorem 2.1 (`t:infirexists`) | `ae_firstInfFire_lt_top`, `measure_firstInfFire_lt_top_eq_one`, `ae_firstInfFire_lt_top_exp_sample` |
| Lemma 2.2 (`lem:lem`) | `exists_pos_linear_lower_bound_prob`, `exists_pos_linear_lower_bound_delta` |
| Theorem 3.1 (`t:no2infirexists`) | `ae_existsUnique_fireReach_eq_top_of_variance_pos`, `ae_existsUnique_fireReach_eq_top_exp_sample` |
| Remark 3.2 | `ae_existsUnique_fireReach_eq_top_const_delay`, `ae_existsUnique_fireReach_eq_top_const_delay_sample` |
| Theorem 3.3 (`t:ed`) | `fireArrivalTime_const_delay_firstInfFire`, `siteOccupancy_const_delay_add`, `isIndepForestFire_shiftedRegrowth` |
| Proposition 3.4 | `probReal_firstInfFire_eq_zero_const_delay_bounds`, `tendsto_probReal_firstInfFire_eq_zero_const_delay_sub` |
| Remark 3.5 | `approxFirstInfProb`, `abs_approxFirstInfProb_sub_div_le_of_half_le`, `abs_approxFirstInfProb_sub_div_le_of_one_third_le` |
| Theorem 3.6(a)–(c) | `ae_firstInfFire_eq_top_of_eventually_delta_le_div`, `ae_firstInfFire_eq_top_of_summable_variance`, `ae_firstInfFire_lt_top_of_eventually_div_le_delta` |
| Theorem 3.6(d) (repaired) | `inhomog_part_d_counterexample`, `ae_firstInfFire_lt_top_of_tendsto_mul_integral_and_essSup` |
| Theorem 4.1 (`t:tau0`) | `ae_firstInfFire_eq_top_zero_delta`, `measureReal_firstInfFire_eq_top_zero_delta` |
| Lemma 4.2 (`Lemma 2`) | `ae_eventually_siteFireTime_recordMax_lt_mul_log` |
| Lemma 4.3 (`Lemma 3`) | `measureReal_siteFireTime_lt_one_sub_mul_log_lt_exp`, `ae_eventually_one_sub_mul_log_le_siteFireTime` |
| Conjecture 4.4 (`conj1`) | `SecondBurnLogConjectureFor`, `SecondBurnLogConjecture` |
| Theorem 4.5 (`Theorem 6`, conditional) | `ae_exists_pos_eventually_siteFireTime_le_mul_log_of_secondBurnLogConjecture` |
| Lemma 4.6(a)–(b) (`lem_mlam`) | `ae_eventually_rpow_le_recordMax`, `ae_eventually_recordMax_succ_le_rpow_of_secondBurnLogConjecture` |
| Theorem 4.7 | `ae_exists_pos_eventually_exp_exp_le_recordMax`, `ae_exists_pos_eventually_exp_exp_le_recordMax_sample` |
| Remark 4.8 (`eqcomplim`) | `ae_eventually_recordMax_rpow_le_recordMax_succ` |
