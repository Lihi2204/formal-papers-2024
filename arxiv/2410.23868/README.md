# Sets and partitions minimising small differences (`arXiv:2410.23868 (v1)`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Sylwia Antoniuk** and **Christian Reiher**, *"Sets and partitions minimising small differences"* (`arXiv:2410.23868 (v1)`, <https://arxiv.org/abs/2410.23868>).

All declarations are isolated inside `namespace Papers.arxiv_2410_23868`, exported by [`Papers/arxiv_2410_23868.lean`](Papers/arxiv_2410_23868/), and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Main Results

Every formalizable definition, fact, claim, lemma, proposition, theorem, and asymptotic identity from Sections 1–4 of `arXiv:2410.23868 (v1)` is formalized and proved:

- **Continuous single-set lower bound (Theorem 1.2)**: for every real $L \ge 1$ and every measurable set $A \subseteq \mathrm{AddCircle}\ L$ of measure $\lambda(A) = \xi L$,
  $$\Phi(A) \ge \bigl(\xi + \sqrt{2\xi^2 - 2\xi + 1} - 1\bigr) L$$
  ([`smallDiffExcess_nonneg_of_measurableSet`](Papers/arxiv_2410_23868/CircleMainTheorems.lean), [`le_smallDiffMeasure_of_measurableSet`](Papers/arxiv_2410_23868/CircleMainTheorems.lean)), together with sharpness for $n$ equidistant intervals of length $\xi L / n$ when $n = \sqrt{2\xi^2 - 2\xi + 1}\,L$ ([`smallDiffMeasure_equidistantCircleIntervals`](Papers/arxiv_2410_23868/CircleMainTheorems.lean)).
- **Continuous partition lower bound (Theorem 1.1)**: for every integer $k \ge 0$, every real $L \ge 1$, and every measurable partition $\mathrm{AddCircle}\ L = A_1 \sqcup \dots \sqcup A_{k+1}$,
  $$\sum_{i=1}^{k+1} \Phi(A_i) \ge \bigl(\sqrt{k^2 + 1} - k\bigr) L$$
  ([`le_sum_smallDiffMeasure_of_partition`](Papers/arxiv_2410_23868/CircleMainTheorems.lean)), together with sharpness for $k + 1$ cyclically alternating families of $n$ equidistant intervals of length $1/\sqrt{k^2 + 1}$ when $n = \frac{\sqrt{k^2 + 1}\,L}{k + 1}$ ([`sum_smallDiffMeasure_cyclicEquidistantPartition`](Papers/arxiv_2410_23868/CircleMainTheorems.lean)).
- **Discrete partition lower bound (Theorem 4.1)**: for all integers $k \ge 0$ and $n \ge m \ge 1$, the minimum number $f(k, m, n)$ of monochromatic edges in a $(k + 1)$-colouring of the $m$-th path power $P_n^m$ satisfies
  $$f(k, m, n) \ge \left(\bigl(\sqrt{k^2 + 1} - k\bigr) m - \frac{1}{2}\right) n - \frac{m^2}{2}$$
  ([`le_minClosePairs`](Papers/arxiv_2410_23868/DiscreteMainTheorem.lean)).
- **Double asymptotic rate (Equation 4.2)**: for every integer $k \ge 0$, $\alpha(k, m) = \lim_{n \to \infty} f(k, m, n) / n$ exists by Fekete subadditivity and satisfies
  $$\lim_{m \to \infty} \frac{\alpha(k, m)}{m} = \sqrt{k^2 + 1} - k$$
  ([`tendsto_minClosePairs_div`](Papers/arxiv_2410_23868/DiscreteAsymptotic.lean), [`limsup_asympClosePairRate_div_le`](Papers/arxiv_2410_23868/DiscreteAsymptotic.lean), [`le_asympClosePairRate`](Papers/arxiv_2410_23868/DiscreteMainTheorem.lean), [`tendsto_asympClosePairRate_div`](Papers/arxiv_2410_23868/DiscreteMainTheorem.lean)).

## Section-to-Module Mapping

| Paper Section (`main.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| §1 (`thm:1`, `thm:main`, sharpness) | [`CircleMainTheorems.lean`](Papers/arxiv_2410_23868/CircleMainTheorems.lean) | `le_sum_smallDiffMeasure_of_partition`, `smallDiffExcess_nonneg_of_measurableSet`, `le_smallDiffMeasure_of_measurableSet`, `smallDiffMeasure_equidistantCircleIntervals`, `sum_smallDiffMeasure_cyclicEquidistantPartition` |
| §2 (`Fact 2.1`, `Lemma 2.5`) | [`LipschitzBound.lean`](Papers/arxiv_2410_23868/LipschitzBound.lean) | `smallDiffWeight`, `two_mul_smallDiffWeight_le_two_sub`, `sqrt_add_one_le_sum_smallDiffWeight`, `le_setIntegral_Icc_of_lipschitzOnWith` |
| §2 (`Eq. 2.1`, `Lemma 2.3`) | [`CircleDensity.lean`](Papers/arxiv_2410_23868/CircleDensity.lean) | `smallDiffMeasure`, `forwardUnitDensity`, `symmUnitDensity`, `integral_forwardUnitDensity`, `setIntegral_symmUnitDensity_eq_two_mul_smallDiffMeasure` |
| §2 (`Eq. 2.2`, approximation, $D_1, D_2$) | [`CircleApprox.lean`](Papers/arxiv_2410_23868/CircleApprox.lean) | `abs_smallDiffMeasure_sub_le`, `le_symmUnitDensity_of_isCircleInterval`, `exists_isFiniteCircleIntervalUnion_symmDiff_lt`, `planarMainStrip`, `planarWrapStrip`, `volume_planarWrapStrip`, `smallDiffMeasure_coe_image_Ico_eq` |
| §2–§3 (interval complements) | [`CircleIntervalComplement.lean`](Papers/arxiv_2410_23868/CircleIntervalComplement.lean) | `compl_isDisjointCircleIntervalUnion` |
| §2–§3 ($\eta(A)$, `Lemmas 2.2, 2.4, 3.1`) | [`IntervalUnionBound.lean`](Papers/arxiv_2410_23868/IntervalUnionBound.lean) | `smallDiffExcess`, `smallDiffExcess_eq_of_partition`, `smallDiffExcess_nonneg_of_disjoint_union_of_large`, `smallDiffExcess_nonneg_of_frontier_eq` |
| §3 (compactness & normal form) | [`CircleConfigCompact.lean`](Papers/arxiv_2410_23868/CircleConfigCompact.lean), [`CircleConfigRepr.lean`](Papers/arxiv_2410_23868/CircleConfigRepr.lean) | `ConfigDomain`, `isCompact_configDomain`, `continuousOn_smallDiffExcess_configCircleSet`, `exists_configDomain_ae_eq` |
| §3 (`Claims 1–2`, `Proposition 3.2`) | [`CircleVariationalClaims.lean`](Papers/arxiv_2410_23868/CircleVariationalClaims.lean), [`CircleEndpointStationarity.lean`](Papers/arxiv_2410_23868/CircleEndpointStationarity.lean), [`CircleVariational.lean`](Papers/arxiv_2410_23868/CircleVariational.lean), [`CircleIntervalUnionExcess.lean`](Papers/arxiv_2410_23868/CircleIntervalUnionExcess.lean) | `claim1_symmUnitDensity_endpoint`, `claim2_symmUnitDensity_mem`, `smallDiffExcess_nonneg_of_isFiniteCircleIntervalUnion` |
| §4 ($\Psi_m$, $f(k,m,n)$, $P_n^m$) | [`DiscretePathPower.lean`](Papers/arxiv_2410_23868/DiscretePathPower.lean) | `closePairCount`, `IsIntIntervalPartition`, `minClosePairs`, `pathPowerGraph`, `monochromaticEdges`, `card_monochromaticEdges_pathPowerGraph`, `minClosePairs_eq_sInf_monochromaticEdges` |
| §4 (Fekete limit & `Eq. 4.1`) | [`DiscreteAsymptotic.lean`](Papers/arxiv_2410_23868/DiscreteAsymptotic.lean) | `minClosePairs_add_le`, `posSubadditive_minClosePairs_add_choose`, `asympClosePairRate`, `tendsto_minClosePairs_div`, `limsup_asympClosePairRate_div_le` |
| §4 (`Theorem 4.1` & `Eq. 4.2`) | [`DiscreteMainTheorem.lean`](Papers/arxiv_2410_23868/DiscreteMainTheorem.lean) | `le_minClosePairs`, `le_asympClosePairRate`, `le_liminf_asympClosePairRate_div`, `tendsto_asympClosePairRate_div` |

## Source & Attribution

- **Title**: *Sets and partitions minimising small differences*
- **Authors**: Sylwia Antoniuk, Christian Reiher
- **Copyright**: Original paper copyright (c) 2024 the author(s)
- **arXiv Identifier**: `arXiv:2410.23868 (v1)` (<https://arxiv.org/abs/2410.23868>)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Modifications**: Mathematical definitions, statements, and proofs from `arXiv:2410.23868 (v1)` were translated and formalized in Lean 4. No endorsement by the original authors is implied.
