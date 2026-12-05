# Formalization of `arXiv:2412.08277v1`

Lean 4 formalization of Zhengchuan Chen, Yi Qu, Nikolaos Pappas, Chaowei Tang, Min Wang, and
Tony Q. S. Quek, *Analysis of Age of Information for A Discrete-Time hybrid Dual-Queue System*
(`arXiv:2412.08277v1`), in `namespace Papers.arxiv_2412_08277`.

> **Upfront Source-Error Disclosure**:
> The stated average Peak AoI (PAoI) formula in **Theorem 1** (Eq. (15),
> `main.tex:435–437`, repeated at `719–726`), together with the Table II state `(k, 1)` entries
> `V` and `A` (`main.tex:696, 694`), is **false** under the paper's standing zero-wait `Geo-D`
> definitions due to timestamp collisions when Sensor A completes its `k`-th update in slot `T`
> (`Y_{k+1} = 0`) while Sensor B completes in slot `X_1 < T`. Both the un-repaired Eq. (15)
> and its Section III-E equal-rate PAoI descendants (`main.tex:759–760`, `792–793`) are therefore
> refuted rather than proved verbatim; **exact repaired PAoI formulas** and all sound results
> (including Theorem 1 average AoI Eq. (16), Lemma 2, Theorem 2's continuous-time `M-D` AoI and PAoI
> limits, Theorem 3, Table I limits, equal-rate AoI/PAoI limits, and the `D-D` baseline) are proved
> rigorously under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). See
> [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes).

---

## Refuted Key Results

**Refuted Claims (`arXiv:2412.08277v1`)**: `Theorem 1` Average PAoI Eq. (15)
(`main.tex:435–437`, repeated at `main.tex:719–726`), Table II state `(k, 1)`
entries `V` and `A` (`main.tex:696, 694`), and the Section III-E misprinted equal-rate PAoI
expressions (`main.tex:759–760`, `792–793`). Mathematical root causes and intermediate Section
III-B errata are recorded in [Formalization Notes](#formalization-notes).

**Standing-Hypothesis Non-Vacuity Witness**: `Papers.arxiv_2412_08277.geoD_standing_hypotheses_nonvacuous`
(jointly satisfies `IsProbabilityMeasure`, `iIndepFun`, `HasLaw (·) (boolBernoulli p)`,
`0 < p < 1`, `2 ≤ T`, and `st₀.1 ≤ 0`, `st₀.2 ≤ 0` on `canonicalGeoDOmega` with `p = 1/2`,
`T = 2`, `st₀ = (0, 0)`).

**Formal Disproofs (standard Lean axioms only)**:

* `Theorem 1` (Eq. (15), `main.tex:435–437`, `719–726`) PAoI at `T = 2, p = 1/2`:
  `Papers.arxiv_2412_08277.blockValidCount_two_half_integral_eq` (`E[V] = 5/4 ≠ 11/8`),
  `Papers.arxiv_2412_08277.blockPeakSum_two_half_integral_eq` (`E[A] = 4 ≠ 139/32`),
  `Papers.arxiv_2412_08277.geoD_paoi_two_half_rateExpr_counterexample` (`16/5 ≠ 139/44`), and
  `Papers.arxiv_2412_08277.geoD_period_paoi_two_half_counterexample` (every period `m ≥ 1` and
  nonpositive `st₀` on `canonicalGeoDOmega`).
* Universal `T ≥ 2` discrepancies and `T = 1` agreement:
  `Papers.arxiv_2412_08277.geoD_validCount_discrepancy_pos` (`∀ T ≥ 2, p ∈ (0, 1)`),
  `Papers.arxiv_2412_08277.geoD_peakSum_discrepancy_pos` (`∀ T ≥ 2, p ∈ (0, 1)`),
  `Papers.arxiv_2412_08277.geoD_paoi_rateExpr_ne_stated_of_two_le` (`∀ T ≥ 2, ∃ p ∈ (0, 1)`),
  and `Papers.arxiv_2412_08277.geoD_paoi_rateExpr_one` (`T = 1` boundary agreement: both equal `2`).
* Table II (`main.tex:694, 696`) `(k, 1)` cells (`∀ T ≥ 2, 1 ≤ k ≤ T, p ∈ (0, 1)`
  and `T = 3, k = 1, p = 1/2`):
  `Papers.arxiv_2412_08277.stateCondExp_blockValidCount_pos_one_ne_stated`,
  `Papers.arxiv_2412_08277.stateCondExp_blockPeakSum_pos_one_ne_stated`,
  `Papers.arxiv_2412_08277.stateCondExp_blockValidCount_pos_one_counterexample` (`13/9 ≠ 5/3`),
  `Papers.arxiv_2412_08277.stateCondExp_blockPeakSum_pos_one_counterexample`, and
  `Papers.arxiv_2412_08277.peakSum_pos_one_stated_counterexample` (`7 ≠ 8`).
* Section III-E equal-rate PAoI and reduction misprints (`main.tex:759–760`, `792–793`):
  `Papers.arxiv_2412_08277.geoDStatedEqualRatePAoIBugExpr_ne_exact_and_stated`,
  `Papers.arxiv_2412_08277.statedEqualRatePAoIReductionExpr_ne_exact_and_stated`, and
  `Papers.arxiv_2412_08277.statedEqualRatePAoIReduction_limit_neg_and_ne` (at `μ = 1/2` and
  `μ → 0+`).

Downstream results not formalized (depend on refuted `Theorem 1` PAoI Eq. (15)): literal
un-repaired Eq. (15) (`main.tex:435–437`, `719–726`) and the literal Section III-E
equal-rate PAoI formula and reduction ratio derived from Eq. (15) (`main.tex:759–760`,
`792–793`). The **repaired exact PAoI** theorems
(`Papers.arxiv_2412_08277.integral_blockPeakSum_div_validCount_eq`,
`Papers.arxiv_2412_08277.geoD_period_paoi_ratio_eq`, and
`Papers.arxiv_2412_08277.geoD_cesaro_paoi_tendsto`), Theorem 1's average AoI (Eq. (16)),
and Theorem 2's continuous-time `M-D` PAoI limit (for both stated and repaired exact PAoI)
**are** formalized in full.

---

## Module Map

- [Papers/arxiv_2412_08277.lean](Papers/arxiv_2412_08277/): Root module re-exporting all eight
  submodules.
- [SystemModel.lean](Papers/arxiv_2412_08277/SystemModel.lean): Deterministic `ZW/Geo/1` (`zwGeoStep`, `zwGeoState`,
  `zwGeoAoI`), `ZW/D/1` (`zwDStep`, `zwDState`, `zwDAoI`), and `Geo-D` (`geoDStep`, `geoDState`,
  `geoDAoI`, `geoDIsValid`, `geoDPeak`) dynamics, parallel decomposition (`geoDAoI_eq_min`),
  period-1 Markovian coupling (`geoD_period_coupling`), and `ZW/D/1` period sums.
- [Combinatorics.lean](Papers/arxiv_2412_08277/Combinatorics.lean): Bounded integer composition simplex `compSimplex`,
  remainder time `remTime`, first/second/mixed/remainder sums and conditional expectations
  (`compSimplex_sum_*`, `compSimplex_avg_*`), `blockMeasure`, binomial completion-count law
  (`hasLaw_blockCount_binomial`), and conditional uniformity (`condProb_blockEquivComp_eq`).
- [StochasticBaselines.lean](Papers/arxiv_2412_08277/StochasticBaselines.lean): `boolBernoulli`, geometric first-completion
  distribution (`prob_firstCompletion_eq_geometric`), `IsStationaryZWGeoInit`, stationary and
  Cesàro `ZW/Geo/1` AoI/PAoI (`2 / p`), canonical product probability spaces (`canonicalGeoDOmega`,
  `canonicalGeoDMeasure`, `canonicalZWGeoStationaryOmega`, `canonicalZWGeoStationaryMeasure`), and
  period-law invariance (`geoD_period_hasLaw`, `geoD_period_identDistrib`).
- [StateAnalysis.lean](Papers/arxiv_2412_08277/StateAnalysis.lean): Single-period observables (`blockArea`, `blockValidCount`,
  `blockPeakSum`), period coupling bridges (`geoDAoI_period_sum_eq_blockArea`, etc.), exact pathwise
  evaluations across all six `(k, n)` regimes, set integrals and conditional expectations
  (`stateCondExp`, `stateCondExp_block*`) covering all 18 Table II cells, trapezoid expectation
  (`compSimplex_avg_trapezoid`), and `T = 3` counterexamples.
- [GeoDMain.lean](Papers/arxiv_2412_08277/GeoDMain.lean): Binomial summation identities (`binom_sum_*`), exact two-block
  expectations (`integral_blockArea_eq`, `integral_blockValidCount_eq`, `integral_blockPeakSum_eq`,
  `integral_blockPeakSum_div_validCount_eq`), boundary cases (`p = 0`, `p = 1`, `T = 1`),
  period-`m` expectations on general probability spaces (`geoD_period_expected_aoi_eq`,
  `geoD_period_paoi_ratio_eq`), and Cesàro convergence (`geoD_cesaro_aoi_tendsto`,
  `geoD_cesaro_paoi_tendsto`).
- [ContinuousConnection.lean](Papers/arxiv_2412_08277/ContinuousConnection.lean): Rescaled geometric-to-exponential CDF and
  mean convergence (`tendsto_rescaledGeomService_cdf`, `tendsto_integral_rescaledGeomService`),
  continuous-time `ZW/M/1`, `M-M` (`mmAvgAoI_eq`), and `M-D` (`mdAvgAoI_eq`, `mdAvgPAoI_eq`)
  closed forms, equal-rate `M-D` AoI reduction (`md_equal_rate_reduction_ratio`), discrete-time
  `Geo-Geo` AoI/AoSI (`geoGeoAvgAoI_eq`, `geoGeoAvgAoI_add_geoGeoAvgAoSI_eq`, `geoGeoAvgAoSI_eq`),
  and infinitesimal-slot scaling limits (`tendsto_geoDAoIRateExpr_mdAvgAoI`,
  `tendsto_geoDStatedPAoIRateExpr_mdAvgPAoI`, `tendsto_geoDExactPAoIRateExpr_mdAvgPAoI`,
  `tendsto_geoGeoAvgAoI_mmAvgAoI`).
- [DiscussionsAndDD.lean](Papers/arxiv_2412_08277/DiscussionsAndDD.lean): Equal-rate AoI reduction ratios and `μ → 0+`
  limits (`geoD_equalRate_aoiReduction_{zwGeo,zwD}`, `tendsto_geoD_equalRate_aoiReduction_{zwGeo,zwD}`),
  equal-rate PAoI reduction ratios (`geoD{Stated,Exact}PAoIRateExpr_equalRate_reduction`,
  `tendsto_geoD{Stated,Exact}PAoI_equalRate_reduction`), disproofs of misprinted Section III-E
  expressions, Table I AoI boundary values and limits (`geoDAoIRateExpr_*`,
  `tendsto_geoDAoIRateExpr_*`), Section III-E (`main.tex:751`) / Section II-B (`main.tex:254–257`)
  exact PAoI boundary values and limits (`geoDExactPAoIRateExpr_*`,
  `tendsto_geoDExactPAoIRateExpr_*`), and the offset-1 deterministic `D-D` dual-queue baseline
  (`ddAoI`, `ddAoI_period_avg`, `ddAoI_period_avg_rate`).
- [SecIIIErrata.lean](Papers/arxiv_2412_08277/SecIIIErrata.lean): Standing-hypothesis non-vacuity witness
  (`geoD_standing_hypotheses_nonvacuous`), `T = 2, p = 1/2` and universal `T ≥ 2` disproofs of
  Theorem 1's stated PAoI formula (Eq. (15)), `T = 1` boundary match, and sharp repairs
  with counterexamples for all discrepant intermediate formulas in Section III-B.
- [Formalization Notes](#formalization-notes): Itemized record of Theorem 1 PAoI and Section III-B / III-E source discrepancies.

---

## Source Correspondence & Scope

| Source Section | Main Formalized Results | Lean Module(s) |
| --- | --- | --- |
| Sec. I–II (`Dual-Queue Model`, Fig. 1 diagram) | `zwGeoStep`, `zwDStep`, `geoDStep`, `geoDAoI`, `geoDIsValid`, `geoDPeak`, `boolBernoulli`, `prob_firstCompletion_eq_geometric` | `SystemModel`, `StochasticBaselines` |
| Sec. III-A–B & Table II (`State Analysis`, Fig. 2 diagrams, `6` regimes) | `geoDAoI_eq_min`, `geoD_period_coupling`, `stateEvent`, `stateCondExp_block*`, sharp Section III-B repairs | `SystemModel`, `StateAnalysis`, `SecIIIErrata` |
| Sec. III-B–D (`Theorem 1`: Eq. (16), repaired PAoI; Eq. (15) refuted) | `geoD_period_expected_aoi_eq`, `geoD_cesaro_aoi_tendsto`, `geoD_period_paoi_ratio_eq`, `geoD_cesaro_paoi_tendsto`, Theorem 1 PAoI disproofs | `GeoDMain`, `SecIIIErrata` |
| Sec. III-E (`Discussions`: boundary cases `main.tex:751`, equal-rate reductions, `μ → 0+`) | `geoD_equalRate_aoiReduction_*`, `tendsto_geoD_equalRate_aoiReduction_*`, `geoDExactPAoIRateExpr_equalRate_reduction`, `tendsto_geoDExactPAoI_equalRate_reduction`, `geoDExactPAoIRateExpr_*`, `tendsto_geoDExactPAoIRateExpr_*`, misprint disproofs | `DiscussionsAndDD` |
| Sec. IV (`Continuous Connection`: Lemma 2, Theorems 2–3) | `tendsto_rescaledGeomService_cdf`, `mmAvgAoI_eq`, `mdAvgAoI_eq`, `mdAvgPAoI_eq`, `geoGeoAvgAoI_eq`, `geoGeoAvgAoSI_eq`, `tendsto_geoD*`, `tendsto_geoGeoAvgAoI_mmAvgAoI`, `md_equal_rate_reduction_ratio` | `ContinuousConnection` |
| Sec. V (`Numerical Results`: AoI `Table I`, `D-D` baseline) | `geoDAoIRateExpr_*`, `tendsto_geoDAoIRateExpr_*`, `tendsto_zwDAvgAoI_atTop`, `ddAoI_period_avg`, `ddAoI_period_avg_rate` (plots `matfig1`–`matfig7` are empirical simulation plots) | `DiscussionsAndDD` |
| Sec. VI & Appendices A–C (`Lemma 1`) | `compSimplex_sum_*`, `compSimplex_avg_*` (Section VI summarizes prior sections) | `Combinatorics` |

All formalized modules compile cleanly with zero `sorry`s and depend solely on the **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`).

---

## Source & Attribution

- **Title**: *Analysis of Age of Information for A Discrete-Time hybrid Dual-Queue System*
- **Author(s)**: Zhengchuan Chen, Yi Qu, Nikolaos Pappas, Chaowei Tang, Min Wang, Tony Q. S. Quek
- **Copyright**: Copyright © 2024 Zhengchuan Chen, Yi Qu, Nikolaos Pappas, Chaowei Tang, Min Wang, Tony Q. S. Quek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.08277 (`arXiv:2412.08277v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records verified discrepancies in *Analysis of Age of Information for A Discrete-Time
hybrid Dual-Queue System* (`main.tex`, `arXiv:2412.08277v1`),
together with formal disproofs under all standing hypotheses and sharp repairs in
`namespace Papers.arxiv_2412_08277` using only the standard Lean axioms.

---

### 1. Refuted Key Result: Theorem 1 Average PAoI (Eq. (15)) & Table II `(k, 1)` `V`, `A`

- **Compiled locations**: `Theorem 1`, Eq. (15)
  (`main.tex:435–437`, repeated at `main.tex:719–726`), and Table II state
  `(k, 1)` entries `V` (`main.tex:696`) and `A` (`main.tex:694`).
- **Stated claim**: Under the zero-wait `Geo-D` system dynamics, Table II lists
  `E[V | (k, 1)] = 2 - 1 / T` (`main.tex:696`), and Theorem 1 states average PAoI as
  `geoDStatedPAoIRateExpr p T`:
  $$\frac{2T + (1-p)^{2T-1}\bigl(\frac{2}{p} - (\frac{p}{2}-2)(T-1)\bigr) + (1-p)^{T-1}\bigl(2 - \frac{2}{p} - \frac{p}{2} - \frac{Tp}{2} + T^2 p\bigr)}{(1-p)^{2T-1} + (1-p)^{T-1}(T-1)p + Tp}.$$
- **Mathematical root cause**: In state `(k, 1)` (`1 ≤ k ≤ T`), when Sensor A completes its
  `k`-th update right at slot `T` (`Y_{k+1} = 0`, i.e., `remTime T y = 0`) while Sensor B's sole
  completion is at slot `X_1 < T`, both period-1 updates carry the identical generation timestamp
  `T`. At slot `T`, Sensor B's update does not strictly increase the system timestamp `u(t)` over
  `u(t - 1)`, so there is `V = 1` valid update rather than `2`. For every `T ≥ 2`, the event
  `{X_1 < T, Y_{k+1} = 0}` has positive probability `(T - 1) * p^2 * (1 - p)^(T - 1)` in
  `E[V]`. A second discrepancy occurs in the conditional peak sum `E[A | (k, 1)]` (see §2 below).
- **Exact repaired formulas (`SecIIIErrata.lean`, `StateAnalysis.lean`, `GeoDMain.lean`)**:
  - `E[V | (k, 1)] = 2 - 1 / T - k * (T - 1) / T^2` (`stateCondExp_blockValidCount_pos_one`)
  - `E[V] = geoDExactValidCountExpr p T = geoDStatedValidCountExpr p T - (T - 1) * p^2 * (1 - p)^(T - 1)`
    (`integral_blockValidCount_eq`, `geoD_period_expected_valid_eq`)
  - `E[A] = geoDExactPeakSumExpr p T = geoDStatedPeakSumExpr p T - (T - 1) * p * (1 - p)^(T - 1) * ((1 - (1 - p)^T) / 2 + T * p)`
    (`integral_blockPeakSum_eq`, `geoD_period_expected_peak_eq`)
  - Exact average PAoI `E[A] / E[V] = geoDExactPAoIRateExpr p T`
    (`integral_blockPeakSum_div_validCount_eq`, `geoD_period_paoi_ratio_eq`, `geoD_cesaro_paoi_tendsto`).
- **Formal disproofs and standing-hypothesis non-vacuity**:
  - Non-vacuity witness: `Papers.arxiv_2412_08277.geoD_standing_hypotheses_nonvacuous` (joint
    witness on `(canonicalGeoDOmega, canonicalGeoDMeasure ⟨1 / 2, _⟩)`, `T = 2`, `st₀ = (0, 0)`).
  - Two-block stochastic counterexample at `T = 2, p = 1 / 2`:
    - `Papers.arxiv_2412_08277.blockValidCount_two_half_integral_eq` (`E[V] = 5 / 4 ≠ 11 / 8`)
    - `Papers.arxiv_2412_08277.blockPeakSum_two_half_integral_eq` (`E[A] = 4 ≠ 139 / 32`)
    - `Papers.arxiv_2412_08277.geoD_paoi_two_half_rateExpr_counterexample` (`16 / 5 ≠ 139 / 44`)
  - Period-`m` (`m ≥ 1`) stochastic counterexample for all nonpositive `st₀`:
    - `Papers.arxiv_2412_08277.geoD_period_paoi_two_half_counterexample` (`16 / 5 ≠ 139 / 44`)
  - Universal `T ≥ 2` discrepancies and `T = 1` boundary match:
    - `Papers.arxiv_2412_08277.geoD_validCount_discrepancy_pos` (`∀ T ≥ 2, p ∈ (0, 1)`)
    - `Papers.arxiv_2412_08277.geoD_peakSum_discrepancy_pos` (`∀ T ≥ 2, p ∈ (0, 1)`)
    - `Papers.arxiv_2412_08277.geoD_paoi_rateExpr_ne_stated_of_two_le` (`∀ T ≥ 2, ∃ p ∈ (0, 1)`)
    - `Papers.arxiv_2412_08277.geoD_paoi_rateExpr_one` (`T = 1`: exact and stated both equal `2`)
  - Table II `(k, 1)` cell disproofs (`∀ T ≥ 2, 1 ≤ k ≤ T, p ∈ (0, 1)` and `T = 3, k = 1, p = 1 / 2`):
    - `Papers.arxiv_2412_08277.stateCondExp_blockValidCount_pos_one_ne_stated` (`∀ T ≥ 2, 1 ≤ k ≤ T, p ∈ (0, 1)`)
    - `Papers.arxiv_2412_08277.stateCondExp_blockPeakSum_pos_one_ne_stated` (`∀ T ≥ 2, 1 ≤ k ≤ T, p ∈ (0, 1)`)
    - `Papers.arxiv_2412_08277.stateCondExp_blockValidCount_pos_one_counterexample` (`13 / 9 ≠ 5 / 3`)
    - `Papers.arxiv_2412_08277.stateCondExp_blockPeakSum_pos_one_counterexample` (`7 ≠ 8`)
    - `Papers.arxiv_2412_08277.peakSum_pos_one_stated_counterexample` (`7 ≠ 8`)
- **Omitted strictly dependent results**: Literal un-repaired Eq. (15)
  (`main.tex:435–437`, `719–726`) and the literal Section III-E equal-rate PAoI expressions derived
  from it (`main.tex:759–760`, `792–793`; these printed formulas are separately refuted in §3). Note
  that Theorem 1's average AoI (Eq. (16)) and Theorem 2's continuous-time `M-D` PAoI limit
  (both for `geoDStatedPAoIRateExpr` and `geoDExactPAoIRateExpr`) remain valid and are formalized.

---

### 2. Section III-B Intermediate Display Errata

All sharp formulas and explicit counterexamples below are formalized in
`Papers/arxiv_2412_08277/StateAnalysis.lean` and `Papers/arxiv_2412_08277/SecIIIErrata.lean`.

### 2.1 State `(0, n)` (`2 ≤ n ≤ T`): Trapezoid & Area Displays (`main.tex:541–542`, `547`, Eq. (37))

1. **Interior trapezoids `E[Q_i]` (`3 ≤ i ≤ n`, `main.tex:541`)**:
   - **Printed**: `((T + 1) * (T + 2)) / ((n + 1) * (n + 2))` (missing factor `2`).
   - **Exact**: `2 * (T + 1) * (T + 2) / ((n + 1) * (n + 2))`.
   - **Formalization**: `compSimplex_avg_trapezoid`, `compSimplex_avg_trapezoid_ne_stated`,
     `interior_trapezoid_counterexample`, `compSimplex_avg_trapezoid_counterexample.1` (`T = 3, n = 3`:
     exact `2 ≠ 1`).
2. **Remainder trapezoid `E[Q_{n+1}]` (`main.tex:542`)**:
   - **Printed**: `(2 * T * (2 * T + 3) - n^2 - 3 * n * (T + 2)) / (2 * (n + 1) * (n + 2))`.
   - **Exact**: `2 * (T + 1) * (T - n) / ((n + 1) * (n + 2))`, strictly smaller than the printed
     formula by `(T - n) / (2 * (n + 1))` for `1 ≤ n < T`.
   - **Formalization**: `compSimplex_avg_remTrapezoid`, `compSimplex_avg_remTrapezoid_lt_stated`,
     `remTrapezoid_counterexample` (`T = 3, n = 2`: exact `2 / 3 ≠ 5 / 6`).
3. **Prose area `E[Q | (0, n)]` (`main.tex:547`, Eq. (37))**:
   - **Printed**: `(-n^2 + n * (8 * T^2 + 13 * T + 2) + 10 * T^2 + 8 * T - 4) / (2 * (n + 1) * (n + 2))`.
   - **Exact**: `(T + 1) * (-2 + 5 * T + n * (2 + 4 * T)) / ((n + 1) * (n + 2))`, strictly smaller
     by `(T - n) / (2 * (n + 1))` for `2 ≤ n < T`. (Table II's `(0, n)` `Q` cell matches the exact
     formula.)
   - **Formalization**: `stateCondExp_blockArea_zero_ge_two`,
     `stateCondExp_blockArea_zero_ge_two_lt_stated`, `blockArea_zero_ge_two_stated_counterexample`
     (`T = 3, n = 2, p = 1 / 2`: exact `41 / 3 ≠ 83 / 6`).

### 2.2 State `(k, 0)` (`1 ≤ k ≤ T`): Prose Area Display (`main.tex:566`, Eq. (39))

- **Printed**: `T * ((k + 5) * T + 4) / (2 * (k + 1))`.
- **Exact**: `T * (3 + 5 * T + k * (T - 1)) / (2 * (k + 1))`, strictly smaller than the printed
  expression by `T / 2` for all `1 ≤ k ≤ T`. (Table II's `(k, 0)` `Q` cell matches the exact
  formula.)
- **Formalization**: `stateCondExp_blockArea_pos_zero`, `stateCondExp_blockArea_pos_zero_lt_stated`,
  `blockArea_pos_zero_stated_counterexample` (`T = 2, k = 1, p = 1 / 2`: exact `7 ≠ 8`).

### 2.3 State `(k, 1)` (`1 ≤ k ≤ T`): Intermediate Peak & Area Displays (`main.tex:589, 591, 599, 604, 608–622`)

1. **Subcase-1 (`X_1 < T`) first peak (`main.tex:589`)**:
   - **Printed**: `(k * T - k + 5 * T - 3) / (2 * k + 2)`.
   - **Exact**: unconditioned sum over `X_1 < T` divided by `T * C(T, k)` equals
     `(T - 1) * (k * T + 5 * T - 2 * k + 2) / (2 * T * (k + 1))`; conditioned on `X_1 < T` equals
     `(k * T - 2 * k + 5 * T + 2) / (2 * (k + 1))`.
   - **Formalization**: `compSimplex_avg_sub1_peak1_uncond`, `compSimplex_avg_sub1_peak1_cond`,
     `sub1_peak1_counterexample` (`T = 3, k = 1`: `3 ≠ 7 / 2` and `9 / 2 ≠ 7 / 2`).
2. **Subcase-1 (`X_1 < T`) second peak (`main.tex:591`)**:
   - **Printed**: `(T - 1) / 2 + ((T - 1) / T) * (T - k * (T + 1) / (T * (k + 1)))`.
   - **Exact**: unconditioned sum over `X_1 < T` divided by `T * C(T, k)` equals
     `(T - 1) * (k * T + 2 * T - k) / (T * (k + 1))`; conditioned on `X_1 < T` equals
     `(k * T + 2 * T - k) / (k + 1)`.
   - **Formalization**: `compSimplex_avg_sub1_peak2_uncond`, `compSimplex_avg_sub1_peak2_cond`,
     `sub1_peak2_counterexample` (`T = 3, k = 1`: `8 / 3 ≠ 23 / 9` and `4 ≠ 23 / 9`).
3. **Subcase-2 (`X_1 = T`) peak (`main.tex:599`)**:
   - **Printed**: `2 - k * (T + 1) / (T * (k + 1))`.
   - **Exact**: unconditioned sum over `X_1 = T` divided by `T * C(T, k)` equals
     `(k * T + 3 * T - k + 1) / (T * (k + 1))`; conditioned on `X_1 = T` equals
     `(k * T + 3 * T - k + 1) / (k + 1)`.
   - **Formalization**: `compSimplex_avg_sub2_peak1_uncond`, `compSimplex_avg_sub2_peak1_cond`,
     `sub2_peak1_counterexample` (`T = 3, k = 1`: `2 ≠ 4 / 3` and `6 ≠ 4 / 3`).
4. **Prose conditional peak sum `E[A | (k, 1)]` (`main.tex:604`, Table II `main.tex:694`)**:
   - **Printed**: `main.tex:604` prints a `+=` typo and omits outer parentheses around `3 * T - 1`
     (`3T - 1[k(T - 1) + 3T + 1] / (2T(k + 1))`), while Table II (`main.tex:694`) prints the
     parenthesized form `(3 * T - 1) * (k * (T - 1) + 3 * T + 1) / (2 * T * (k + 1))`.
   - **Exact**: strictly smaller than the Table II parenthesized form (due to the timestamp tie when
     `X_1 < T` and `Y_{k+1} = 0`, as well as the peak terms above), proven in
     `stateCondExp_blockPeakSum_pos_one`.
   - **Formalization**: `stateCondExp_blockPeakSum_pos_one_lt_stated`,
     `peakSum_pos_one_stated_counterexample` (`T = 3, k = 1, p = 1 / 2`: exact `7 ≠ 8`).
5. **First trapezoid area term `E[Q_1]` (`main.tex:608–611`, Eq. (47))**:
   - **Printed**: literal integrand `((Y_k + Y_{k+1} + X_1 / 2) * X_1)` (`main.tex:610`, omitting
     `+ 1 / 2`) evaluates to `(T + 1) * (2 * k * T - 5 * k + 14 * T + 7) / (12 * (k + 1))`, while
     the displayed Eq. (47) (`main.tex:611`) prints
     `(T + 1) * (2 * k * T + k + 14 * T + 13) / (12 * (k + 1))`. Both differ from the exact
     expectation `(T + 1) * (2 * k * T - 2 * k + 14 * T + 10) / (12 * (k + 1))`.
   - **Formalization**: `compSimplex_avg_pos_one_q1`, `compSimplex_avg_pos_one_q1_literal`,
     `pos_one_q1_stated_counterexample` (`T = 2, k = 1`: exact `5`, literal `17 / 4`, printed
     `23 / 4`).
6. **Second trapezoid area term `E[Q_2]` (`main.tex:616`, unlabelled display)**:
   - **Printed**: `(3 * k^2 * T - k * T^2 + k + 2 * T^2 - 3 * T - 2) / (6 * (k + 1))`.
   - **Exact**: `(5 * T^2 + 2 * k * T^2 - 3 * k * T - 3 * T + k - 2) / (6 * (k + 1))`, exceeding
     the printed formula by `T * (T - k) / 2` for `1 ≤ k < T`.
   - **Formalization**: `compSimplex_avg_pos_one_q2`,
     `compSimplex_avg_pos_one_q2_stated_lt_exact`, `pos_one_q2_stated_counterexample`
     (`T = 2, k = 1`: exact `5 / 4 ≠ 1 / 4`).
7. **Prose conditional area `E[Q | (k, 1)]` (`main.tex:621–622`, Eq. (49))**:
   - **Printed**: `(2 * k^2 * T + k * T + k + 6 * T^2 + 7 * T + 3) / (4 * k + 4)`.
   - **Exact**: `((4 + k) * T^2 - (k - 3) * T + 1) / (2 * (k + 1))`.
   - **Formalization**: `stateCondExp_blockArea_pos_one`, `blockArea_pos_one_stated_counterexample`
     (`T = 2, k = 1, p = 1 / 2`: exact `25 / 4 ≠ 6`).

### 2.4 State `(k, n)` (`1 ≤ k ≤ T, 2 ≤ n ≤ T`): Prose Area Displays (`main.tex:661–662, 665–669`)

1. **Interior trapezoids `E[Q_i]` (`3 ≤ i ≤ n`, `main.tex:661`)**:
   - **Printed**: `((T + 1) * (T + 2)) / ((n + 1) * (n + 2))` (missing factor `2`, repeating the
     state `(0, n)` discrepancy at `main.tex:541` in §2.1).
   - **Exact**: `2 * (T + 1) * (T + 2) / ((n + 1) * (n + 2))`.
   - **Formalization**: `compSimplex_avg_trapezoid`, `compSimplex_avg_trapezoid_ne_stated`,
     `interior_trapezoid_counterexample` (`T = 3, n = 3`: exact `2 ≠ 1`).
2. **Remainder trapezoid `E[Q_{n+1}]` (`main.tex:662`)**:
   - **Printed**: `(2 * T * (2 * T + 3) - n^2 - 3 * n * (T + 2)) / (2 * (n + 1) * (n + 2))`
     (repeating the state `(0, n)` discrepancy at `main.tex:542` in §2.1).
   - **Exact**: `2 * (T + 1) * (T - n) / ((n + 1) * (n + 2))`, strictly smaller than the printed
     formula by `(T - n) / (2 * (n + 1))` for `1 ≤ n < T`.
   - **Formalization**: `compSimplex_avg_remTrapezoid`, `compSimplex_avg_remTrapezoid_lt_stated`,
     `remTrapezoid_counterexample` (`T = 3, n = 2`: exact `2 / 3 ≠ 5 / 6`).
3. **Summed prose area `E[Q | (k, n)]` (`main.tex:665–669`)**:
   - **Printed**:
     `-(k * (n^2 + n * (-4^2 - 5 * T + 2) - 2 * T^2 + 8 * T + 12) + n^2 - n * (10 * T^2 + 17 * T + 4 - 2 * T * (7 * T + 8))) / (2 * (k + 1) * (n + 1) * (n + 2))`
     (written with `-4^2` typo and sign errors, giving negative values).
   - **Exact**:
     `((T + 1) * (k * (2 * n * T + T - 6) + n * (5 * T + 3) + 7 * T)) / ((k + 1) * (n + 1) * (n + 2))`.
   - **Formalization**: `stateCondExp_blockArea_pos_ge_two`,
     `blockArea_pos_ge_two_stated_counterexample` (`T = 3, k = 1, n = 2, p = 1 / 2`: exact `11`,
     printed `-13 / 24`).

---

### 3. Section III-E Equal-Rate PAoI & Reduction Ratio Misprints (`main.tex:759–760`, `792–793`)

In Section III-E (`Discussions`), setting `p = μ` and `T = 1 / μ`:

1. **Displayed equal-rate PAoI expression (`main.tex:759–760`)**:
   - **Printed**: `geoDStatedEqualRatePAoIBugExpr μ`, containing sign and base misprints such as
     `(μ - 1)^(1 - 2 / μ)`.
   - **Formalization**: `geoDStatedEqualRatePAoIBugExpr_ne_exact_and_stated` proves that at
     `μ = 1 / 2`, the printed expression evaluates to `75 / 16`, disagreeing with both the exact
     repaired formula `geoDExactPAoIRateExpr (1 / 2) 2 = 16 / 5` and even the direct substitution
     into `geoDStatedPAoIRateExpr (1 / 2) 2 = 139 / 44`.
2. **Displayed equal-rate PAoI reduction ratio (`main.tex:792–793`)**:
   - **Printed**: `statedEqualRatePAoIReductionExpr μ`, evaluated at `μ = 1 / 2` to `1 / 52`,
     disagreeing with both the exact reduction `1 / 5` and the direct substitution into
     `geoDStatedPAoIRateExpr` (`37 / 176`) (`statedEqualRatePAoIReductionExpr_ne_exact_and_stated`).
   - **Low-rate `μ → 0+` behavior**: `tendsto_statedEqualRatePAoIReductionExpr` and
     `statedEqualRatePAoIReduction_limit_neg_and_ne` prove that the misprinted expression converges
     to the strictly negative value `-(e + 2) / (e^2 + e + 2) < 0`, whereas both the exact repaired
     formula (`tendsto_geoDExactPAoI_equalRate_reduction`) and the direct substitution into
     `geoDStatedPAoIRateExpr` (`tendsto_geoDStatedPAoI_equalRate_reduction`) converge to the stated
     limiting reduction ratio `(3 * e - 2) / (2 * (e^2 + e + 1))` (`main.tex:796`).
