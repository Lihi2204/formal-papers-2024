# Detecting Self-Organising Patterns in Crowd Motion: Effect of Optimisation Algorithms (`arXiv:2404.16410`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the planar stripe pattern-matching
kernels, two-group objective functions, waveform comparisons, optimization formulations, and
statistical hypothesis tests from Samson Worku and Pratik Mullick, *"Detecting self-organising
patterns in crowd motion: Effect of optimisation algorithms"* (`arXiv:2404.16410`).

## Formalization Notes

The notes below record mathematical and statistical discrepancies identified during the formalization
of Samson Worku and Pratik Mullick, *"Detecting self-organising patterns in crowd motion: Effect of
optimisation algorithms"* (`arXiv:2404.16410`, `main.tex`).

---

### 1. Statement and Numerical Discrepancies

#### Item 1: Two-sided $p$-value for the $180^\circ$ sinusoidal Nelder–Mead one-sample $t$-test (`main.tex:303`)

1. **Source location**: `main.tex` (`arXiv:2404.16410`), Section 3, Table II, line 303 (`180°` row, `sine+NM` columns).
2. **Note**: The caption of Table II (`main.tex:286–287`) defines each $p$-value
   as the two-sided Student's $t$ probability of observing a $t$-statistic at least as extreme as the
   sample $t$-statistic under $H_0 : \mu = 90^\circ$, with significance level $\alpha = 0.05$. For
   $180^\circ$ under `sine+NM`, Table II prints $t(16) = 1.747$ and $p = 0.01$ (without a
   significance asterisk). Under Student's $t$-distribution with $\nu = 16$ degrees of freedom, for
   every $t$ in the three-decimal rounding interval $[1.7465, 1.7475]$, the exact two-sided
   $p$-value
   $$p = 2\bigl(1 - F_{t_{16}}(|t|)\bigr) = I_{\frac{16}{16 + t^2}}(8, 1/2)$$
   equals $0.099801\ldots \in (0.099, 0.101)$ (rounding to $0.100$, strictly above $\alpha = 0.05$,
   and consistent with the adjacent `sine+SA` entry $t(16) = 1.693, p = 0.11$ and the absence of an
   asterisk). The printed value `0.01` appears to be a typographical transposition of `0.10`.
3. **Compiling Lean verification and witness**:
   In `Papers/arxiv_2404_16410/StatisticalTests.lean`:
   - `Papers.arxiv_2404_16410.studentTTwoSidedPValue_sixteen_eq` derives the exact closed-form
     incomplete-beta polynomial formula for `ProbabilityTheory.studentTTwoSidedPValue 16 t`.
   - `Papers.arxiv_2404_16410.errata_table2_180_sineNM_pvalue_bounds` proves that for every
     $t \in [1.7465, 1.7475]$,
     `99 / 1000 < ProbabilityTheory.studentTTwoSidedPValue 16 t` and
     `ProbabilityTheory.studentTTwoSidedPValue 16 t < 101 / 1000`.
   - `Papers.arxiv_2404_16410.errata180SineNMSample` constructs an explicit $17$-trial
     orientation sample `Fin 17 → ℝ` (`16` trials at $90.747^\circ$ and `1` trial at $107.747^\circ$)
     whose exact one-sample $t$-statistic against $90^\circ$ is `1747 / 1000`
     (`Papers.arxiv_2404_16410.oneSampleTStatistic_errata180SineNMSample`), and
     `Papers.arxiv_2404_16410.errata_table2_180_sineNM_sample_pvalue` proves
     `99 / 1000 < oneSampleTPValue errata180SineNMSample 90 < 101 / 1000`,
     `5 / 100 < oneSampleTPValue errata180SineNMSample 90`, and
     `oneSampleTPValue errata180SineNMSample 90 ≠ 1 / 100`.

#### Item 2: Significance count for sinusoidal Simulated Annealing and omitted asterisk at $120^\circ$ (`main.tex:282, 299`)

1. **Source location**: `main.tex` (`arXiv:2404.16410`), Section 3, line 282, and Table II, line 299 (`120°` row, `sine+SA`
   columns).
2. **Note**: Line 282 states that at significance level $\alpha = 0.05$, *"when we
   use a sine wave for the pattern fitting we observe only one case each for NM and SA algorithms
   where the result is statistically significant"*, and Table II omits the significance asterisk `*`
   on the $120^\circ$ `sine+SA` entry $t(16) = -2.204, p = 0.042$. In fact, for $\nu = 16$ and any
   $t \in [-2.2045, -2.2035]$, the exact two-sided Student-$t$ $p$-value is $0.042515\ldots \in
   (0.042, 0.044) < 0.05$, so `sine+SA` exhibits two statistically significant departures from
   $90^\circ$ at $\alpha = 0.05$: $30^\circ$ ($t(17) = -3.625, p = 0.002^*$) and $120^\circ$
   ($t(16) = -2.204, p = 0.042$).
3. **Compiling Lean verification and witness**:
   In `Papers/arxiv_2404_16410/StatisticalTests.lean`:
   - `Papers.arxiv_2404_16410.errata_table2_120_sineSA_significant` proves that for every
     $t \in [-2.2045, -2.2035]$,
     `42 / 1000 < ProbabilityTheory.studentTTwoSidedPValue 16 t` and
     `ProbabilityTheory.studentTTwoSidedPValue 16 t < 44 / 1000` (strictly below `5 / 100`).
   - `Papers.arxiv_2404_16410.errata120SineSASample` constructs an explicit $17$-trial
     orientation sample `Fin 17 → ℝ` whose exact one-sample $t$-statistic against $90^\circ$ is
     `-2204 / 1000` (`Papers.arxiv_2404_16410.oneSampleTStatistic_errata120SineSASample`), and
     `Papers.arxiv_2404_16410.errata_table2_120_sineSA_sample_pvalue` proves
     `42 / 1000 < oneSampleTPValue errata120SineSASample 90 < 44 / 1000` and
     `oneSampleTPValue errata120SineSASample 90 < 5 / 100`.

---

### 2. Minor Notational and Typographical Observations

* **Degrees of freedom at $150^\circ$ under `sine+NM` (`main.tex:301` vs. `main.tex:257–259`)**:
  Table II prints $t(15) = 0.534$ ($p = 0.6$) for `sine+NM` at $150^\circ$, whereas the other three
  strategies at $150^\circ$ (`sine+SA`, `square+NM`, `square+SA`) report $t(16)$ and Table I
  reports $F(1, 32)$ for both $150^\circ$ comparisons ($n = 17$ trials per group, giving $df_2 =
  17 + 17 - 2 = 32$ and $df = 17 - 1 = 16$). Note that for $t = 0.534$, both $\nu = 15$
  ($p \approx 0.6012$) and $\nu = 16$ ($p \approx 0.6007$) round to $0.6$.
* **Square-wave crest/trough prose convention (`main.tex:191–195`)**: Line 193 describes troughs as
  receiving $+1$ and crests as receiving $-1$, whereas Equation (4) defines
  $f' = \operatorname{sgn}[\sin(\frac{2\pi X}{\lambda} + \psi)]$, which assigns $+1$ on regions
  where $\sin > 0$, $-1$ on regions where $\sin < 0$, and $0$ on nodal lines where $\sin = 0$. The
  formalization follows Equation (4) and Equation (5) directly.
* **Angular unit convention (`main.tex:154–158, 181, 226, 282`)**: Stripe orientation $\gamma$ is
  stated in degrees in prose, figures, and tables (such as $\gamma = 90^\circ$ for the
  bisector-normal hypothesis) while entering trigonometric functions in radians; `degToRad` makes
  this conversion explicit.

## Source & Attribution

- **Title**: *Detecting self-organising patterns in crowd motion: Effect of optimisation algorithms*
- **Author(s)**: Samson Worku, Pratik Mullick
- **Copyright**: Copyright © 2024 Samson Worku, Pratik Mullick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.16410 (`arXiv:2404.16410v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Mapping

The source manuscript (`main.tex`, `arXiv:2404.16410`) investigates
self-organising striped patterns in two-group crossing pedestrian flows by comparing two pattern
kernels—a 2D sinusoidal wave $f$ and a 2D square wave $f'$—and two parameter optimization methods—the
Nelder–Mead (NM) simplex algorithm and Simulated Annealing (SA)—evaluated via one-way ANOVAs and
one-sample Student's $t$-tests across 106 crossing-flow trials.

- **Formalized mathematical content**: All mathematical definitions, coordinate transformations,
  pattern kernels, objective functions, global optimality bounds, ideal fit characterizations,
  waveform comparisons, Nelder–Mead simplex stagnation properties, Simulated Annealing
  Metropolis–Hastings transition kernels and zero-temperature convergence, ANOVA / Student-$t$
  identities and distributions, intended-domain 2D crossing-flow crowd witnesses, and compiling
  verifications of Table II statistical discrepancies are formalized inside
  `namespace Papers.arxiv_2404_16410`.
- **Empirical experimental artifacts outside Lean's kernel**: The raw 120 Hz VICON infrared
  motion-capture trajectories recorded from human volunteers in Rennes (116 total trials, 106
  retained) and empirical R execution timings belong to the experimental dataset and external
  numerical runs rather than formal mathematical claims; the corresponding mathematical models,
  trial counts, statistical test statistics, and representative intended-domain crowd configurations
  are formalized in full.

| Module | Source Correspondence (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [`WavePatterns.lean`](Papers/arxiv_2404_16410/WavePatterns.lean) | Sec. 1, Sec. 2.2 (`\label{pat.match}`, Eqs. (1)–(2)), Sec. 2.3 (`\label{pat.match2.0}`, Eq. (4)) | `degToRad`, `stripeTangent`, `stripeNormal`, `rotatedStripeCoord`, `rotatedStripeCoord_bisectorNormal`, `rotate2D`, `rotatedStripeCoord_rotate2D`, `sinusoidWave`, `sinusoidWave_eq_one_iff`, `sinusoidWave_ne_one_of_close`, `squareWave`, `squareWave_eq_one_iff_exists_int_Ioo`, `sinusoidWave_lt_squareWave_of_stripe_Ioo` |
| [`ObjectiveFunctions.lean`](Papers/arxiv_2404_16410/ObjectiveFunctions.lean) | Sec. 2.1, Sec. 2.2 (Eq. (3)), Sec. 2.3 (Eq. (5)), Sec. 3 | `sineObjective`, `squareObjective`, `maxPatternObjective`, `normalizedSineObjective`, `normalizedSquareObjective`, `sineObjective_eq_two_iff`, `squareObjective_eq_two_iff`, `sineObjective_lt_two_of_stripe_spread`, `continuousOn_sineObjective`, `not_continuous_squareObjective_phase`, `exists_strict_supremum_gap_square_vs_sine`, `rennesDay1Group1`, `rennesDay1Group2`, `rennesDay2Group1`, `rennesDay2Group2` |
| [`OptimizationMethods.lean`](Papers/arxiv_2404_16410/OptimizationMethods.lean) | Sec. 2.2, Sec. 2.3, Sec. 3 | `waveParamBox`, `exists_isMaxOn_waveObjectiveSine`, `finite_image_waveObjectiveSquare`, `exists_globalMax_waveObjectiveSquare`, `eventuallyEq_waveObjectiveSquare_of_ne_zero`, `Simplex3`, `nmSortSimplex_sorted`, `nmSortSimplex_vertices_eq`, `nelderMeadStep`, `nelderMeadStep_best_monotone`, `nelderMeadStep_linear_benchmark`, `iterate_nelderMeadStep_ball_constant_cell`, `nelderMeadSuboptimalCellWitness`, `saAcceptanceProb`, `saKernel`, `saKernel_detailedBalance`, `boltzmannProb_stationary`, `tendsto_boltzmannProb_maxSet_one`, `rennesSAEscapeWitness` |
| [`StatisticalTests.lean`](Papers/arxiv_2404_16410/StatisticalTests.lean) | Sec. 1, Sec. 2.1, Sec. 3 (`\label{res.dis}`, Table I `\label{cvalues.stat.test}`, Table II `\label{t.tests}`) | `crossingAngleDeg`, `rennesTrialCount`, `sum_rennesTrialCount`, `anovaGrandMean`, `anovaBetweenSS`, `anovaWithinSS`, `anovaTotalSS_eq_between_add_within`, `anovaFStat`, `anovaEtaSq`, `anovaFStat_eq_twoSampleTStatistic_sq`, `anovaEtaSq_eq_fStat_div`, `anovaPValue_eq_studentTTwoSidedPValue`, `oneSampleTStatistic`, `oneSampleTPValue`, `hasLaw_oneSampleTStatistic_pi_gaussianReal`, `measureReal_oneSampleTPValue_le_eq`, `bisectorNormalSample18`, `errata_table2_180_sineNM_pvalue_bounds`, `errata_table2_120_sineSA_significant` |
| [`../arxiv-2404.16410.lean`](Papers/arxiv_2404_16410/) | Umbrella export | Re-exports all four formalization modules |

## Build and Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2404_16410'
lake exe axioms --module 'Papers.arxiv_2404_16410'
```
