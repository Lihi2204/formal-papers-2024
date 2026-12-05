module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert C. Soewongsono, Michael J. Landis,
   "A Diffusion-Based Approach for Simulating Forward-in-Time State-Dependent Speciation and
   Extinction Dynamics", arXiv:2402.00246 (v1), https://arxiv.org/abs/2402.00246. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00246.StochasticTransform
public import Papers.arxiv_2402_00246.GeoSSESimulation
public import Papers.arxiv_2402_00246.TwoRegionStationaryODE

/-!
# Large-Clade Frequency Asymptotics, Stationary Flux Conditions, and Two-Region Rate Regimes

Large-$N$ scaling of GeoSSE event rates and infinitesimal moments, exact asymptotic drift and
variance limits for relative state frequencies, stationary total-flux characterizations and
non-uniform counterexamples, and parameterized two-region GeoSSE rate scenarios yielding uniform
stationary frequencies $(1/3, 1/3, 1/3)$ (`arXiv:2402.00246v1`, Sections 2.6 and 3.2), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_00246.geosseGainRate_const_mul`,
  `Papers.arxiv_2402_00246.geosseLossRate_const_mul`,
  `Papers.arxiv_2402_00246.geosseCountMean_const_mul`,
  `Papers.arxiv_2402_00246.geosseCountVariance_const_mul`: linear clade-size scaling $N_j = N
  \Pi_j$ of GeoSSE gain/loss rates and count moments.
* `Papers.arxiv_2402_00246.tendsto_stateFrequency_variance_atTop`,
  `Papers.arxiv_2402_00246.tendsto_stateFrequency_mean_atTop`,
  `Papers.arxiv_2402_00246.tendsto_stateFrequency_mean_eq_reducedFreqDrift_iff`,
  `Papers.arxiv_2402_00246.eq22_drift_limit_counterexample`: exact $N \to \infty$ variance and
  drift limits for $\Pi_i$, net-diversification characterization of Eq. (22), and counterexample.
* `Papers.arxiv_2402_00246.totalFlux_twoRegionRates_rangeA`,
  `Papers.arxiv_2402_00246.totalFlux_twoRegionRates_rangeB`,
  `Papers.arxiv_2402_00246.totalFlux_twoRegionRates_rangeAB`,
  `Papers.arxiv_2402_00246.reducedFreqDrift_const`,
  `Papers.arxiv_2402_00246.lemma_system_repaired`,
  `Papers.arxiv_2402_00246.lemma_system_counterexample_eq_branch`,
  `Papers.arxiv_2402_00246.lemma_system_counterexample_gt_branch`: explicit two-region total
  fluxes, uniform drift factorization, repaired Lemma 4, and non-uniform counterexamples.
* `Papers.arxiv_2402_00246.ex3ParamRates`, `Papers.arxiv_2402_00246.IsEx3Regime1`,
  `Papers.arxiv_2402_00246.IsEx3Regime2`,
  `Papers.arxiv_2402_00246.not_isEx3Regime1_and_isEx3Regime2`,
  `Papers.arxiv_2402_00246.ex3ParamRates_equal_stat`,
  `Papers.arxiv_2402_00246.ex3ParamRates_tendsto_and_mixing`: disjoint nonempty parameter regimes
  for Example 5, Eq. `\label{eq::equal_stat}`, convergence to $(1/3, 1/3, 1/3)$, and mixing times.

## Source correspondence

* `main.tex`, Section 2.6 (`\label{subsec::derivestationary}`,
  lines 661–784): Eqs. (18)–(23), $\Phi_{\mathrm{total}, i}$, and Lemma 4
  (`\label{lemma::system}`, Eq. `\label{eq::statio_set}`).
* `main.tex`, Section 3.2 (`\label{subsec::resultstationary}`,
  Example 5 `\label{ex::3}`, Eqs. `\label{eq::equal_stat}`, Figs. 9–10, lines 1076–1163).

## Formalization Notes

1. In Section 2.6 Eq. (22) (lines 728–730) of `arXiv:2402.00246v1`, $\lim_{N \to \infty} \mu_{\Pi_i}
   = \hat{\mu}_{\Pi_i} - \Pi_i \sum_{j \in S} \hat{\mu}_{\Pi_j}$ rather than $\hat{\mu}_{\Pi_i}$
   unless $\Pi_i = 0$ or $\sum_{j \in S} \hat{\mu}_{\Pi_j} = 0$ (`eq22_drift_limit_counterexample`);
   at any zero-drift equilibrium $\hat{\mathbb{P}}_j^+ = \hat{\mathbb{P}}_j^-$, net diversification
   vanishes so both drifts agree (`lemma_system_repaired`).
2. In Section 2.6 Lemma 4 (Eq. `\label{eq::statio_set}`, lines 771–776), comparing
   $\Phi_{\mathrm{total}, i}$ with $\hat{\Pi}_i$ holds for uniform $\hat{\Pi}$
   (`lemma_system_repaired`), whereas non-uniform positive equilibria can violate both equality and
   strict-inequality branches (`lemma_system_counterexample_eq_branch`,
   `lemma_system_counterexample_gt_branch`).
-/

public section

open Filter
open scoped BigOperators

namespace Papers.arxiv_2402_00246

section FrequencyScaledRatesAndLimits

/-- Within-region speciation gain rate scales linearly with clade size $N_j = N \Pi_j$. -/
theorem withinSpecGainRate_const_mul {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) (N : ℝ) (freq : RangeState R → ℝ) (i : RangeState R) :
    withinSpecGainRate rates (fun j ↦ N * freq j) i = N * withinSpecGainRate rates freq i := by
  rw [withinSpecGainRate_apply, withinSpecGainRate_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_; split_ifs <;> ring

/-- Dispersal gain rate scales linearly with clade size $N_j = N \Pi_j$. -/
theorem dispersalGainRate_const_mul {R : Type*} [DecidableEq R]
    (rates : GeoSSERates R) (N : ℝ) (freq : RangeState R → ℝ) (i : RangeState R) :
    dispersalGainRate rates (fun j ↦ N * freq j) i = N * dispersalGainRate rates freq i := by
  rw [dispersalGainRate_apply, dispersalGainRate_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ mul_assoc N _ _

/-- Between-region speciation gain rate scales linearly with clade size $N_j = N \Pi_j$. -/
theorem betweenSpecGainRate_const_mul {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) (N : ℝ) (freq : RangeState R → ℝ) (i : RangeState R) :
    betweenSpecGainRate rates (fun j ↦ N * freq j) i = N * betweenSpecGainRate rates freq i := by
  rw [betweenSpecGainRate_apply, betweenSpecGainRate_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring

/-- Local-extinction gain rate scales linearly with clade size $N_j = N \Pi_j$. -/
theorem extinctionGainRate_const_mul {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) (N : ℝ) (freq : RangeState R → ℝ) (i : RangeState R) :
    extinctionGainRate rates (fun j ↦ N * freq j) i = N * extinctionGainRate rates freq i := by
  rw [extinctionGainRate_apply, extinctionGainRate_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ mul_assoc N _ _
  · ring

/-- Within-region speciation loss rate scales linearly with clade size $N_j = N \Pi_j$. -/
theorem withinSpecLossRate_const_mul {R : Type*}
    (rates : GeoSSERates R) (N : ℝ) (freq : RangeState R → ℝ) (i : RangeState R) :
    withinSpecLossRate rates (fun j ↦ N * freq j) i = N * withinSpecLossRate rates freq i := by
  simp only [withinSpecLossRate_apply, mul_zero]

/-- Dispersal loss rate scales linearly with clade size $N_j = N \Pi_j$. -/
theorem dispersalLossRate_const_mul {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) (N : ℝ) (freq : RangeState R → ℝ) (i : RangeState R) :
    dispersalLossRate rates (fun j ↦ N * freq j) i = N * dispersalLossRate rates freq i := by
  rw [dispersalLossRate_apply, dispersalLossRate_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ mul_assoc N _ _

/-- Between-region speciation loss rate scales linearly with clade size $N_j = N \Pi_j$. -/
theorem betweenSpecLossRate_const_mul {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) (N : ℝ) (freq : RangeState R → ℝ) (i : RangeState R) :
    betweenSpecLossRate rates (fun j ↦ N * freq j) i = N * betweenSpecLossRate rates freq i := by
  rw [betweenSpecLossRate_apply, betweenSpecLossRate_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring

/-- Local-extinction loss rate scales linearly with clade size $N_j = N \Pi_j$. -/
theorem extinctionLossRate_const_mul {R : Type*}
    (rates : GeoSSERates R) (N : ℝ) (freq : RangeState R → ℝ) (i : RangeState R) :
    extinctionLossRate rates (fun j ↦ N * freq j) i = N * extinctionLossRate rates freq i := by
  rw [extinctionLossRate_apply, extinctionLossRate_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ mul_assoc N _ _

/-- Total GeoSSE gain rate identity $\mathbb{P}_i^+(N \Pi) = N \hat{\mathbb{P}}_i^+(\Pi)$
(Section 2.6, Eq. (18)). -/
theorem geosseGainRate_const_mul {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) (N : ℝ) (freq : RangeState R → ℝ) (i : RangeState R) :
    geosseGainRate rates (fun j ↦ N * freq j) i = N * geosseGainRate rates freq i := by
  rw [geosseGainRate_apply, geosseGainRate_apply, withinSpecGainRate_const_mul,
    dispersalGainRate_const_mul, betweenSpecGainRate_const_mul, extinctionGainRate_const_mul]; ring

/-- Total GeoSSE loss rate identity $\mathbb{P}_i^-(N \Pi) = N \hat{\mathbb{P}}_i^-(\Pi)$
(Section 2.6, Eq. (19)). -/
theorem geosseLossRate_const_mul {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) (N : ℝ) (freq : RangeState R → ℝ) (i : RangeState R) :
    geosseLossRate rates (fun j ↦ N * freq j) i = N * geosseLossRate rates freq i := by
  rw [geosseLossRate_apply, geosseLossRate_apply, withinSpecLossRate_const_mul,
    dispersalLossRate_const_mul, betweenSpecLossRate_const_mul, extinctionLossRate_const_mul]; ring

/-- GeoSSE count infinitesimal mean scaling $\mu_i(N \Pi) = N (\hat{\mathbb{P}}_i^+(\Pi) -
\hat{\mathbb{P}}_i^-(\Pi))$ (Eq. `\label{eq::mu_mod_geosse}`). -/
theorem geosseCountMean_const_mul {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) (N : ℝ) (freq : RangeState R → ℝ) (i : RangeState R) :
    geosseCountMean rates (fun j ↦ N * freq j) i = N * reducedFreqDrift rates freq i := by
  rw [geosseCountMean_apply, reducedFreqDrift_apply, geosseGainRate_const_mul,
    geosseLossRate_const_mul]; ring

/-- GeoSSE count infinitesimal variance scaling $\sigma_i^2(N \Pi) = N (\hat{\mathbb{P}}_i^+(\Pi) +
\hat{\mathbb{P}}_i^-(\Pi))$ (Eq. `\label{eq::var_mod_geosse}`). -/
theorem geosseCountVariance_const_mul {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) (N : ℝ) (freq : RangeState R → ℝ) (i : RangeState R) :
    geosseCountVariance rates (fun j ↦ N * freq j) i =
      N * (geosseGainRate rates freq i + geosseLossRate rates freq i) := by
  rw [geosseCountVariance_apply, geosseGainRate_const_mul, geosseLossRate_const_mul]; ring

/-- Total species count of $N \Pi$ equals $N$ whenever $\sum_{j \in S} \Pi_j = 1$. -/
theorem speciesTotalCount_const_mul_of_sum_eq_one {R : Type*} [Fintype R]
    (N : ℝ) {freq : RangeState R → ℝ} (hsum : ∑ j : RangeState R, freq j = 1) :
    speciesTotalCount (fun j ↦ N * freq j) = N := by
  rw [speciesTotalCount_apply, ← Finset.mul_sum, hsum, mul_one]

/-- Relative state frequency of $N \Pi$ recovers $\Pi_i$ whenever $\sum_{j \in S} \Pi_j = 1$ and
$N \neq 0$. -/
theorem stateFrequency_const_mul_of_sum_eq_one {R : Type*} [Fintype R]
    {N : ℝ} (hN : N ≠ 0) {freq : RangeState R → ℝ} (hsum : ∑ j : RangeState R, freq j = 1)
    (i : RangeState R) :
    stateFrequency (fun j ↦ N * freq j) i = freq i := by
  rw [stateFrequency_apply, speciesTotalCount_const_mul_of_sum_eq_one N hsum,
    mul_div_cancel_left₀ _ hN]

private lemma stateFrequency_mean_const_mul {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) {N : ℝ} (hN : N ≠ 0) {freq : RangeState R → ℝ}
    (hsum : ∑ j : RangeState R, freq j = 1) (i : RangeState R) :
    multivariateTransformedMean (geosseCountMean rates) (geosseCountVariance rates)
        (fun m ↦ stateFrequency m i) (fun j ↦ N * freq j) =
      (reducedFreqDrift rates freq i -
          freq i * ∑ j : RangeState R, reducedFreqDrift rates freq j) +
        N⁻¹ * (freq i * (∑ j : RangeState R, geosseCountVariance rates freq j) -
          geosseCountVariance rates freq i) := by
  have htot := speciesTotalCount_const_mul_of_sum_eq_one N hsum
  have hmean := (stateFrequency_infinitesimal_mean_variance (geosseCountMean rates)
    (geosseCountVariance rates) i (htot ▸ hN)).1
  rw [hmean, htot, stateFrequency_const_mul_of_sum_eq_one hN hsum i,
    geosseCountMean_const_mul, geosseCountVariance_const_mul, ← geosseCountVariance_apply]
  have hinner : (∑ j : RangeState R,
        (-geosseCountMean rates (fun k ↦ N * freq k) j +
          geosseCountVariance rates (fun k ↦ N * freq k) j / N)) =
      -N * (∑ j : RangeState R, reducedFreqDrift rates freq j) +
        ∑ j : RangeState R, geosseCountVariance rates freq j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [geosseCountMean_const_mul, geosseCountVariance_const_mul, ← geosseCountVariance_apply,
      mul_div_cancel_left₀ _ hN, neg_mul]
  rw [hinner]; field_simp [hN]; ring

private lemma stateFrequency_variance_const_mul {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) {N : ℝ} (hN : N ≠ 0) {freq : RangeState R → ℝ}
    (hsum : ∑ j : RangeState R, freq j = 1) (i : RangeState R) :
    multivariateTransformedVariance (geosseCountVariance rates)
        (fun m ↦ stateFrequency m i) (fun j ↦ N * freq j) =
      N⁻¹ * (geosseCountVariance rates freq i * (1 - 2 * freq i) +
        (freq i) ^ 2 * ∑ j : RangeState R, geosseCountVariance rates freq j) := by
  have htot := speciesTotalCount_const_mul_of_sum_eq_one N hsum
  have hvar := (stateFrequency_infinitesimal_mean_variance (geosseCountMean rates)
    (geosseCountVariance rates) i (htot ▸ hN)).2.1
  rw [hvar, htot, stateFrequency_const_mul_of_sum_eq_one hN hsum i,
    geosseCountVariance_const_mul, ← geosseCountVariance_apply]
  have hsum_var : (∑ j : RangeState R, geosseCountVariance rates (fun k ↦ N * freq k) j) =
      N * ∑ j : RangeState R, geosseCountVariance rates freq j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [geosseCountVariance_const_mul, ← geosseCountVariance_apply]
  rw [hsum_var]; field_simp [hN]

/-- Large-clade limit $\lim_{N \to \infty} \sigma_{\Pi_i}^2(N \Pi) = 0$ of the state-frequency
infinitesimal variance (Section 2.6, Eq. (23)). -/
theorem tendsto_stateFrequency_variance_atTop {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) {freq : RangeState R → ℝ}
    (hsum : ∑ j : RangeState R, freq j = 1) (i : RangeState R) :
    Tendsto (fun N : ℝ ↦ multivariateTransformedVariance (geosseCountVariance rates)
        (fun m ↦ stateFrequency m i) (fun j ↦ N * freq j))
      atTop (nhds 0) := by
  let C := geosseCountVariance rates freq i * (1 - 2 * freq i) +
    (freq i) ^ 2 * ∑ j : RangeState R, geosseCountVariance rates freq j
  have h0 : Tendsto (fun N : ℝ ↦ N⁻¹ * C) atTop (nhds 0) := by
    simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const C
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  exact (stateFrequency_variance_const_mul rates hN.ne' hsum i).symm

/-- Exact large-clade limit $\lim_{N \to \infty} \mu_{\Pi_i}(N \Pi) = \hat{\mu}_{\Pi_i}(\Pi) -
\Pi_i \sum_{j \in S} \hat{\mu}_{\Pi_j}(\Pi)$ of the state-frequency infinitesimal mean from
Lemma 3. -/
theorem tendsto_stateFrequency_mean_atTop {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) {freq : RangeState R → ℝ}
    (hsum : ∑ j : RangeState R, freq j = 1) (i : RangeState R) :
    Tendsto (fun N : ℝ ↦ multivariateTransformedMean (geosseCountMean rates)
        (geosseCountVariance rates) (fun m ↦ stateFrequency m i) (fun j ↦ N * freq j))
      atTop (nhds (reducedFreqDrift rates freq i -
        freq i * ∑ j : RangeState R, reducedFreqDrift rates freq j)) := by
  let L := reducedFreqDrift rates freq i -
    freq i * ∑ j : RangeState R, reducedFreqDrift rates freq j
  let C := freq i * (∑ j : RangeState R, geosseCountVariance rates freq j) -
    geosseCountVariance rates freq i
  have hL : Tendsto (fun N : ℝ ↦ L + N⁻¹ * C) atTop (nhds L) := by
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.mul_const C)
  refine hL.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  exact (stateFrequency_mean_const_mul rates hN.ne' hsum i).symm

/-- Paper's Eq. (22) ($\lim_{N \to \infty} \mu_{\Pi_i}(N \Pi) = \hat{\mu}_{\Pi_i}(\Pi)$) holds if
and only if $\Pi_i = 0$ or net clade diversification $\sum_{j \in S} \hat{\mu}_{\Pi_j}(\Pi)$
vanishes. -/
theorem tendsto_stateFrequency_mean_eq_reducedFreqDrift_iff {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) {freq : RangeState R → ℝ}
    (hsum : ∑ j : RangeState R, freq j = 1) (i : RangeState R) :
    Tendsto (fun N : ℝ ↦ multivariateTransformedMean (geosseCountMean rates)
        (geosseCountVariance rates) (fun m ↦ stateFrequency m i) (fun j ↦ N * freq j))
      atTop (nhds (reducedFreqDrift rates freq i)) ↔
      freq i = 0 ∨ ∑ j : RangeState R, reducedFreqDrift rates freq j = 0 := by
  have hexact := tendsto_stateFrequency_mean_atTop rates hsum i
  refine ⟨fun h ↦ mul_eq_zero.mp ?_, fun h ↦ ?_⟩
  · have heq := tendsto_nhds_unique hexact h; linarith
  · simpa only [mul_eq_zero.mpr h, sub_zero] using hexact

/-- Counterexample to un-corrected Eq. (22) on `TwoRegion` with positive symmetric rates
`twoRegionRates 2 2 1 1 1 1 1` and uniform frequencies $\Pi = (1/3, 1/3, 1/3)$: net clade growth
is $7/3 > 0$, so the large-$N$ drift limit for $\{A\}$ is $5/9 \neq 4/3 = \hat{\mu}_{\Pi_{\{A\}}}$.
-/
theorem eq22_drift_limit_counterexample :
    let r := twoRegionRates 2 2 1 1 1 1 1
    let freq : RangeState TwoRegion → ℝ := fun _ ↦ 1 / 3
    (r.IsSymmetric ∧ r.IsPositive) ∧
      ((∑ j : RangeState TwoRegion, freq j = 1) ∧ 0 < freq rangeA) ∧
      0 < ∑ j : RangeState TwoRegion, reducedFreqDrift r freq j ∧
      reducedFreqDrift r freq rangeA = 4 / 3 ∧
      Tendsto (fun N : ℝ ↦ multivariateTransformedMean (geosseCountMean r)
          (geosseCountVariance r) (fun m ↦ stateFrequency m rangeA) (fun j ↦ N * freq j))
        atTop (nhds (5 / 9)) ∧
      ¬ Tendsto (fun N : ℝ ↦ multivariateTransformedMean (geosseCountMean r)
          (geosseCountVariance r) (fun m ↦ stateFrequency m rangeA) (fun j ↦ N * freq j))
        atTop (nhds (reducedFreqDrift r freq rangeA)) := by
  dsimp only
  let r := twoRegionRates 2 2 1 1 1 1 1
  let freq : RangeState TwoRegion → ℝ := fun _ ↦ 1 / 3
  have hsum : ∑ j : RangeState TwoRegion, freq j = 1 := by
    rw [sum_rangeState_twoRegion]; norm_num [freq]
  have hdA : reducedFreqDrift r freq rangeA = 4 / 3 := by
    rw [reducedFreqDrift_twoRegionRates_rangeA]; norm_num [freq]
  have hnet : ∑ j : RangeState TwoRegion, reducedFreqDrift r freq j = 7 / 3 := by
    rw [sum_rangeState_twoRegion, hdA, reducedFreqDrift_twoRegionRates_rangeB,
      reducedFreqDrift_twoRegionRates_rangeAB]; norm_num [freq]
  have htend59 : Tendsto (fun N : ℝ ↦ multivariateTransformedMean (geosseCountMean r)
      (geosseCountVariance r) (fun m ↦ stateFrequency m rangeA) (fun j ↦ N * freq j))
      atTop (nhds (5 / 9)) := by
    have h := tendsto_stateFrequency_mean_atTop r hsum rangeA
    rw [hdA, hnet] at h; convert h using 2; norm_num [freq]
  refine ⟨⟨twoRegionRates_isSymmetric .., by rw [twoRegionRates_isPositive_iff]; norm_num⟩,
    ⟨hsum, by norm_num [freq]⟩, by linarith, hdA, htend59, ?_⟩
  rw [tendsto_stateFrequency_mean_eq_reducedFreqDrift_iff r hsum rangeA, hnet]; norm_num [freq]

end FrequencyScaledRatesAndLimits

section TotalFluxAndStationarySystem

/-- Explicit total flux $\Phi_{\mathrm{total}, \{A\}} = 2 w_A + b^A_B + e_B - d_{AB} - e_A$ in the
two-region GeoSSE model (Section 2.6, line 760 and Eq. `\label{eq::equal_stat}`). -/
theorem totalFlux_twoRegionRates_rangeA (wA wB eA eB dAB dBA bAB : ℝ) :
    totalFlux (twoRegionRates wA wB eA eB dAB dBA bAB) rangeA =
      2 * wA + bAB + eB - dAB - eA := by
  rw [totalFlux_apply, ← reducedFreqDrift_apply, reducedFreqDrift_twoRegionRates_rangeA]; ring

/-- Explicit total flux $\Phi_{\mathrm{total}, \{B\}} = 2 w_B + b^A_B + e_A - d_{BA} - e_B$ in the
two-region GeoSSE model (Eq. `\label{eq::equal_stat}`). -/
theorem totalFlux_twoRegionRates_rangeB (wA wB eA eB dAB dBA bAB : ℝ) :
    totalFlux (twoRegionRates wA wB eA eB dAB dBA bAB) rangeB =
      2 * wB + bAB + eA - dBA - eB := by
  rw [totalFlux_apply, ← reducedFreqDrift_apply, reducedFreqDrift_twoRegionRates_rangeB]; ring

/-- Explicit total flux $\Phi_{\mathrm{total}, \{A, B\}} = d_{AB} + d_{BA} - b^A_B - (e_A + e_B)$
in the two-region GeoSSE model (Eq. `\label{eq::equal_stat}`). -/
theorem totalFlux_twoRegionRates_rangeAB (wA wB eA eB dAB dBA bAB : ℝ) :
    totalFlux (twoRegionRates wA wB eA eB dAB dBA bAB) rangeAB =
      dAB + dBA - bAB - (eA + eB) := by
  rw [totalFlux_apply, ← reducedFreqDrift_apply, reducedFreqDrift_twoRegionRates_rangeAB]; ring

/-- On any constant vector $c$, the reduced frequency drift factors as
$c \cdot \Phi_{\mathrm{total}, i}$. -/
theorem reducedFreqDrift_const {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) (c : ℝ) (i : RangeState R) :
    reducedFreqDrift rates (fun _ ↦ c) i = c * totalFlux rates i := by
  have hc : (fun _ : RangeState R ↦ c) = fun j ↦ c * (fun _ : RangeState R ↦ (1 : ℝ)) j := by
    ext; simp only [mul_one]
  rw [hc, reducedFreqDrift_apply, geosseGainRate_const_mul, geosseLossRate_const_mul,
    totalFlux_apply]; ring

/-- Zero-drift characterization $\hat{\mu}_{\Pi_i}(\hat{\Pi}) = 0 \iff
\hat{\mathbb{P}}_i^+(\hat{\Pi}) = \hat{\mathbb{P}}_i^-(\hat{\Pi})$ (Section 2.6, line 746). -/
theorem reducedFreqDrift_eq_zero_iff {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) (freqHat : RangeState R → ℝ) (i : RangeState R) :
    reducedFreqDrift rates freqHat i = 0 ↔
      geosseGainRate rates freqHat i = geosseLossRate rates freqHat i := by
  rw [reducedFreqDrift_apply, sub_eq_zero]

/-- On a nonempty region space $R$, the uniform distribution $1 / |S|$ satisfies
$\hat{\mathbb{P}}_i^+ = \hat{\mathbb{P}}_i^-$ for all $i \in S$ if and only if every total flux
$\Phi_{\mathrm{total}, i}$ vanishes. -/
theorem geosseGainRate_uniform_eq_lossRate_iff_totalFlux_eq_zero
    {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R] (rates : GeoSSERates R) :
    (∀ i : RangeState R,
        geosseGainRate rates (fun _ ↦ 1 / (Fintype.card (RangeState R) : ℝ)) i =
          geosseLossRate rates (fun _ ↦ 1 / (Fintype.card (RangeState R) : ℝ)) i) ↔
      ∀ i : RangeState R, totalFlux rates i = 0 := by
  obtain ⟨r₀⟩ := ‹Nonempty R›
  have hne : Nonempty (RangeState R) := ⟨⟨{r₀}, Finset.singleton_nonempty r₀⟩⟩
  have hc : (1 / (Fintype.card (RangeState R) : ℝ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine forall_congr' fun i ↦ ?_
  rw [← reducedFreqDrift_eq_zero_iff, reducedFreqDrift_const, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hc, fun h ↦ Or.inr h⟩

/-- Repaired Lemma 4: (1) $\hat{\mu}_{\Pi_i}(\hat{\Pi}) = 0 \iff
\hat{\mathbb{P}}_i^+(\hat{\Pi}) = \hat{\mathbb{P}}_i^-(\hat{\Pi})$; (2) when gain equals loss across
all $i \in S$, net clade diversification $\sum_j \hat{\mu}_{\Pi_j}(\hat{\Pi})$ vanishes so both the
reduced ODE drift and the exact $N \to \infty$ frequency drift limit vanish; and (3) for uniform
$\hat{\Pi}_i = 1 / |S|$, gain-loss balance implies $\Phi_{\mathrm{total}, i} = 0$ and pairwise flux
equality $\Phi_{\mathrm{total}, i} = \Phi_{\mathrm{total}, j}$. -/
theorem lemma_system_repaired {R : Type*} [Fintype R] [DecidableEq R]
    (rates : GeoSSERates R) {freqHat : RangeState R → ℝ}
    (hsum : ∑ i : RangeState R, freqHat i = 1) :
    (∀ i : RangeState R,
        reducedFreqDrift rates freqHat i = 0 ↔
          geosseGainRate rates freqHat i = geosseLossRate rates freqHat i) ∧
      ((∀ i : RangeState R, geosseGainRate rates freqHat i = geosseLossRate rates freqHat i) →
        (∑ j : RangeState R, reducedFreqDrift rates freqHat j = 0) ∧
          (∀ i : RangeState R, reducedFreqDrift rates freqHat i = 0) ∧
          ∀ i : RangeState R,
            Tendsto (fun N : ℝ ↦ multivariateTransformedMean (geosseCountMean rates)
                (geosseCountVariance rates) (fun m ↦ stateFrequency m i)
                (fun j ↦ N * freqHat j))
              atTop (nhds 0)) ∧
      ((∀ i : RangeState R, freqHat i = 1 / (Fintype.card (RangeState R) : ℝ)) →
        (∀ i : RangeState R, geosseGainRate rates freqHat i = geosseLossRate rates freqHat i) →
        (∀ i : RangeState R, totalFlux rates i = 0) ∧
          ∀ i j : RangeState R, totalFlux rates i = totalFlux rates j) := by
  refine ⟨reducedFreqDrift_eq_zero_iff rates freqHat, fun hstat ↦ ?_, fun hunif hstat ↦ ?_⟩
  · have hzero : ∀ i : RangeState R, reducedFreqDrift rates freqHat i = 0 :=
      fun i ↦ (reducedFreqDrift_eq_zero_iff rates freqHat i).mpr (hstat i)
    have hnet : ∑ j : RangeState R, reducedFreqDrift rates freqHat j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hzero j
    refine ⟨hnet, hzero, fun i ↦ ?_⟩
    simpa only [hzero i, hnet, mul_zero, sub_zero] using
      tendsto_stateFrequency_mean_atTop rates hsum i
  · have hc_ne : (1 / (Fintype.card (RangeState R) : ℝ)) ≠ 0 := fun hc0 ↦ by
      have h0 : ∑ i : RangeState R, freqHat i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ (hunif i).trans hc0
      linarith
    have hflux0 : ∀ i : RangeState R, totalFlux rates i = 0 := fun i ↦ by
      have hdrift := (reducedFreqDrift_eq_zero_iff rates freqHat i).mpr (hstat i)
      rw [funext hunif, reducedFreqDrift_const] at hdrift
      exact (mul_eq_zero.mp hdrift).resolve_left hc_ne
    exact ⟨hflux0, fun i j ↦ (hflux0 i).trans (hflux0 j).symm⟩

/-- Explicit state-frequency constructor on `RangeState TwoRegion` assigning `(pA, pB, pAB)` to
`(rangeA, rangeB, rangeAB)`. -/
def twoRegionFreq (pA pB pAB : ℝ) (s : RangeState TwoRegion) : ℝ :=
  if s = rangeA then pA else if s = rangeB then pB else pAB

lemma twoRegionFreq_def (pA pB pAB : ℝ) :
    twoRegionFreq pA pB pAB =
      fun s ↦ if s = rangeA then pA else if s = rangeB then pB else pAB := by rfl

@[simp] lemma twoRegionFreq_rangeA (pA pB pAB : ℝ) : twoRegionFreq pA pB pAB rangeA = pA := by
  simp only [twoRegionFreq, ↓reduceIte]

@[simp] lemma twoRegionFreq_rangeB (pA pB pAB : ℝ) : twoRegionFreq pA pB pAB rangeB = pB := by
  simp only [twoRegionFreq, rangeA_ne_rangeB.symm, ↓reduceIte]

@[simp] lemma twoRegionFreq_rangeAB (pA pB pAB : ℝ) : twoRegionFreq pA pB pAB rangeAB = pAB := by
  simp only [twoRegionFreq, rangeA_ne_rangeAB.symm, rangeB_ne_rangeAB.symm, ↓reduceIte]

/-- Counterexample refuting the equality branch ($\hat{\Pi}_i = \hat{\Pi}_j \implies
\Phi_{\mathrm{total}, i} = \Phi_{\mathrm{total}, j}$) of Lemma 4 (Eq. `\label{eq::statio_set}`)
under all standing positivity, symmetry, simplex, and stationary balance hypotheses. -/
theorem lemma_system_counterexample_eq_branch :
    let r := twoRegionRates 1 1 2 2 1 3 1
    let freq0 := twoRegionFreq (1 / 3) (1 / 3) (1 / 3)
    let freqHat := twoRegionFreq (1 / 2) (1 / 4) (1 / 4)
    (r.IsSymmetric ∧ r.IsPositive) ∧
      ((∑ i : RangeState TwoRegion, freq0 i = 1) ∧ ∀ i : RangeState TwoRegion, 0 ≤ freq0 i) ∧
      ((∑ i : RangeState TwoRegion, freqHat i = 1) ∧ ∀ i : RangeState TwoRegion, 0 < freqHat i) ∧
      (∀ i : RangeState TwoRegion, geosseGainRate r freqHat i = geosseLossRate r freqHat i) ∧
      (0 < denomA r ∧ stationaryFreqA r = freqHat rangeA ∧ stationaryFreqB r = freqHat rangeB ∧
        stationaryFreqAB r = freqHat rangeAB) ∧
      (freqHat rangeB = freqHat rangeAB ∧ totalFlux r rangeB = 0 ∧ totalFlux r rangeAB = -1 ∧
        totalFlux r rangeB ≠ totalFlux r rangeAB) := by
  dsimp only
  let r := twoRegionRates 1 1 2 2 1 3 1
  let freq0 := twoRegionFreq (1 / 3) (1 / 3) (1 / 3)
  let freqHat := twoRegionFreq (1 / 2) (1 / 4) (1 / 4)
  refine ⟨⟨twoRegionRates_isSymmetric .., by rw [twoRegionRates_isPositive_iff]; norm_num⟩,
    ⟨by rw [sum_rangeState_twoRegion]; norm_num [freq0],
      fun i ↦ by rcases rangeState_twoRegion_cases i with rfl | rfl | rfl <;> norm_num [freq0]⟩,
    ⟨by rw [sum_rangeState_twoRegion]; norm_num [freqHat],
      fun i ↦ by rcases rangeState_twoRegion_cases i with rfl | rfl | rfl <;> norm_num [freqHat]⟩,
    fun i ↦ ?_, ?_, ?_⟩
  · rw [← reducedFreqDrift_eq_zero_iff]
    rcases rangeState_twoRegion_cases i with rfl | rfl | rfl
    · rw [reducedFreqDrift_twoRegionRates_rangeA]; norm_num [freqHat]
    · rw [reducedFreqDrift_twoRegionRates_rangeB]; norm_num [freqHat]
    · rw [reducedFreqDrift_twoRegionRates_rangeAB]; norm_num [freqHat]
  · simp only [denomA_apply, stationaryFreqAB_apply, stationaryFreqA_apply,
      stationaryFreqB_apply, numA_apply, twoRegionRates_w_A, twoRegionRates_w_B,
      twoRegionRates_e_A, twoRegionRates_e_B, twoRegionRates_d_A_B, twoRegionRates_d_B_A,
      twoRegionRates_b_A_B, twoRegionFreq_rangeA, twoRegionFreq_rangeB, twoRegionFreq_rangeAB]
    norm_num
  · rw [totalFlux_twoRegionRates_rangeB, totalFlux_twoRegionRates_rangeAB]; norm_num [freqHat]

/-- Counterexample refuting the strict-inequality branches ($\hat{\Pi}_i > \hat{\Pi}_j \implies
\Phi_{\mathrm{total}, i} > \Phi_{\mathrm{total}, j}$) of Lemma 4 (Eq. `\label{eq::statio_set}`)
under all standing positivity, symmetry, simplex, and stationary balance hypotheses. -/
theorem lemma_system_counterexample_gt_branch :
    let r := twoRegionRates 4 4 8 13 (81 / 11) 16 8
    let freq0 := twoRegionFreq (1 / 3) (1 / 3) (1 / 3)
    let freqHat := twoRegionFreq (11 / 20) (4 / 20) (5 / 20)
    (r.IsSymmetric ∧ r.IsPositive) ∧
      ((∑ i : RangeState TwoRegion, freq0 i = 1) ∧ ∀ i : RangeState TwoRegion, 0 ≤ freq0 i) ∧
      ((∑ i : RangeState TwoRegion, freqHat i = 1) ∧ ∀ i : RangeState TwoRegion, 0 < freqHat i) ∧
      (∀ i : RangeState TwoRegion, geosseGainRate r freqHat i = geosseLossRate r freqHat i) ∧
      (0 < denomA r ∧ stationaryFreqA r = freqHat rangeA ∧ stationaryFreqB r = freqHat rangeB ∧
        stationaryFreqAB r = freqHat rangeAB) ∧
      (freqHat rangeB < freqHat rangeAB ∧ totalFlux r rangeAB = -62 / 11 ∧
        totalFlux r rangeB = -5 ∧ totalFlux r rangeAB < totalFlux r rangeB) := by
  dsimp only
  let r := twoRegionRates 4 4 8 13 (81 / 11) 16 8
  let freq0 := twoRegionFreq (1 / 3) (1 / 3) (1 / 3)
  let freqHat := twoRegionFreq (11 / 20) (4 / 20) (5 / 20)
  refine ⟨⟨twoRegionRates_isSymmetric .., by rw [twoRegionRates_isPositive_iff]; norm_num⟩,
    ⟨by rw [sum_rangeState_twoRegion]; norm_num [freq0],
      fun i ↦ by rcases rangeState_twoRegion_cases i with rfl | rfl | rfl <;> norm_num [freq0]⟩,
    ⟨by rw [sum_rangeState_twoRegion]; norm_num [freqHat],
      fun i ↦ by rcases rangeState_twoRegion_cases i with rfl | rfl | rfl <;> norm_num [freqHat]⟩,
    fun i ↦ ?_, ?_, ?_⟩
  · rw [← reducedFreqDrift_eq_zero_iff]
    rcases rangeState_twoRegion_cases i with rfl | rfl | rfl
    · rw [reducedFreqDrift_twoRegionRates_rangeA]; norm_num [freqHat]
    · rw [reducedFreqDrift_twoRegionRates_rangeB]; norm_num [freqHat]
    · rw [reducedFreqDrift_twoRegionRates_rangeAB]; norm_num [freqHat]
  · simp only [denomA_apply, stationaryFreqAB_apply, stationaryFreqA_apply,
      stationaryFreqB_apply, numA_apply, twoRegionRates_w_A, twoRegionRates_w_B,
      twoRegionRates_e_A, twoRegionRates_e_B, twoRegionRates_d_A_B, twoRegionRates_d_B_A,
      twoRegionRates_b_A_B, twoRegionFreq_rangeA, twoRegionFreq_rangeB, twoRegionFreq_rangeAB]
    norm_num
  · rw [totalFlux_twoRegionRates_rangeAB, totalFlux_twoRegionRates_rangeB]; norm_num [freqHat]

end TotalFluxAndStationarySystem

section Example5EqualStationaryScenarios

/-- Parameterized two-region GeoSSE rate constructor solving the uniform stationary system
$\hat{\Pi} = (1/3, 1/3, 1/3)$ in terms of $(b^A_B, d_{AB}, d_{BA}, e_B)$ (Section 3.2, Example 5,
lines 1110–1112 and 1122–1124). -/
noncomputable def ex3ParamRates (bAB dAB dBA eB : ℝ) : GeoSSERates TwoRegion :=
  twoRegionRates ((1 / 2) * (-2 * bAB + 2 * dAB + dBA - 2 * eB))
    ((1 / 2) * (-dAB + 2 * eB)) (-bAB + dAB + dBA - eB) eB dAB dBA bAB

lemma ex3ParamRates_def (bAB dAB dBA eB : ℝ) :
    ex3ParamRates bAB dAB dBA eB =
      twoRegionRates ((1 / 2) * (-2 * bAB + 2 * dAB + dBA - 2 * eB))
        ((1 / 2) * (-dAB + 2 * eB)) (-bAB + dAB + dBA - eB) eB dAB dBA bAB := by rfl

/-- First positivity parameter regime for Example 5 (Eq. `\label{eq::2geosse_param_ex3}`). -/
def IsEx3Regime1 (bAB dAB dBA eB : ℝ) : Prop :=
  0 < bAB ∧ bAB ≤ dAB - eB ∧ eB < dAB ∧ dAB < 2 * eB ∧ 0 < dBA ∧ 0 < eB

lemma isEx3Regime1_def :
    IsEx3Regime1 = fun bAB dAB dBA eB ↦
      0 < bAB ∧ bAB ≤ dAB - eB ∧ eB < dAB ∧ dAB < 2 * eB ∧ 0 < dBA ∧ 0 < eB := by rfl

@[simp] lemma isEx3Regime1_iff (bAB dAB dBA eB : ℝ) :
    IsEx3Regime1 bAB dAB dBA eB ↔
      0 < bAB ∧ bAB ≤ dAB - eB ∧ eB < dAB ∧ dAB < 2 * eB ∧ 0 < dBA ∧ 0 < eB := by rfl

/-- Alternative positivity parameter regime for Example 5
(Eq. `\label{eq::2geosse_param_ex3_alt}`). -/
def IsEx3Regime2 (bAB dAB dBA eB : ℝ) : Prop :=
  0 < bAB ∧ 0 < dAB ∧ dAB ≤ eB ∧ 2 * (bAB - dAB + eB) < dBA ∧ 0 < eB

lemma isEx3Regime2_def :
    IsEx3Regime2 = fun bAB dAB dBA eB ↦
      0 < bAB ∧ 0 < dAB ∧ dAB ≤ eB ∧ 2 * (bAB - dAB + eB) < dBA ∧ 0 < eB := by rfl

@[simp] lemma isEx3Regime2_iff (bAB dAB dBA eB : ℝ) :
    IsEx3Regime2 bAB dAB dBA eB ↔
      0 < bAB ∧ 0 < dAB ∧ dAB ≤ eB ∧ 2 * (bAB - dAB + eB) < dBA ∧ 0 < eB := by rfl

/-- Parameter regimes `IsEx3Regime1` and `IsEx3Regime2` are mutually exclusive ($e_B < d_{AB}$ vs
$d_{AB} \le e_B$). -/
theorem not_isEx3Regime1_and_isEx3Regime2 (bAB dAB dBA eB : ℝ) :
    ¬ (IsEx3Regime1 bAB dAB dBA eB ∧ IsEx3Regime2 bAB dAB dBA eB) := by
  rintro ⟨h1, h2⟩; rw [isEx3Regime1_iff] at h1; rw [isEx3Regime2_iff] at h2; linarith

/-- Concrete rational parameter witnesses from Figure 9 (`main.tex` line 1144) showing that
`IsEx3Regime1` is nonempty. -/
theorem isEx3Regime1_fig9_witnesses :
    IsEx3Regime1 (4 / 1000) (15 / 1000) (173 / 1000) (8 / 1000) ∧
      IsEx3Regime1 (1 / 1000) (14 / 1000) (310 / 1000) (9 / 1000) ∧
      ∃ bAB dAB dBA eB : ℝ, IsEx3Regime1 bAB dAB dBA eB := by
  have hL : IsEx3Regime1 (4 / 1000) (15 / 1000) (173 / 1000) (8 / 1000) := by
    rw [isEx3Regime1_iff]; norm_num
  have hR : IsEx3Regime1 (1 / 1000) (14 / 1000) (310 / 1000) (9 / 1000) := by
    rw [isEx3Regime1_iff]; norm_num
  exact ⟨hL, hR, 4 / 1000, 15 / 1000, 173 / 1000, 8 / 1000, hL⟩

/-- Concrete rational parameter witnesses from Figure 10 (`main.tex` line 1160) showing that
`IsEx3Regime2` is nonempty. -/
theorem isEx3Regime2_fig10_witnesses :
    IsEx3Regime2 (89 / 1000) (1 / 1000) (405 / 1000) (8 / 1000) ∧
      IsEx3Regime2 (371 / 1000) (6 / 1000) (843 / 1000) (8 / 1000) ∧
      ∃ bAB dAB dBA eB : ℝ, IsEx3Regime2 bAB dAB dBA eB := by
  have hL : IsEx3Regime2 (89 / 1000) (1 / 1000) (405 / 1000) (8 / 1000) := by
    rw [isEx3Regime2_iff]; norm_num
  have hR : IsEx3Regime2 (371 / 1000) (6 / 1000) (843 / 1000) (8 / 1000) := by
    rw [isEx3Regime2_iff]; norm_num
  exact ⟨hL, hR, 89 / 1000, 1 / 1000, 405 / 1000, 8 / 1000, hL⟩

private lemma ex3ParamRates_isPositive_of_regime {bAB dAB dBA eB : ℝ}
    (hreg : IsEx3Regime1 bAB dAB dBA eB ∨ IsEx3Regime2 bAB dAB dBA eB) :
    (ex3ParamRates bAB dAB dBA eB).IsPositive := by
  rw [ex3ParamRates_def, twoRegionRates_isPositive_iff]
  rcases hreg with ⟨hb, hbd, hed, hd2, hdBA, heB⟩ | ⟨hb, hdAB, hde, hdBA, heB⟩
  · exact ⟨by linarith, by linarith, by linarith, heB, by linarith, hdBA, hb⟩
  · exact ⟨by linarith, by linarith, by linarith, heB, hdAB, by linarith, hb⟩

/-- Every `(bAB, dAB, dBA, eB)` in `IsEx3Regime1` or `IsEx3Regime2` yields a symmetric strictly
positive rate bundle solving all equations of Eq. `\label{eq::equal_stat}`, with $\mathrm{denom}_A
> 0$ and theoretical stationary frequencies $(1/3, 1/3, 1/3)$. -/
theorem ex3ParamRates_equal_stat {bAB dAB dBA eB : ℝ}
    (hreg : IsEx3Regime1 bAB dAB dBA eB ∨ IsEx3Regime2 bAB dAB dBA eB) :
    let r := ex3ParamRates bAB dAB dBA eB
    r.IsSymmetric ∧ r.IsPositive ∧
      (∀ i : RangeState TwoRegion,
        geosseGainRate r (fun _ ↦ 1 / 3) i = geosseLossRate r (fun _ ↦ 1 / 3) i) ∧
      (totalFlux r rangeA = 0 ∧ totalFlux r rangeB = 0 ∧ totalFlux r rangeAB = 0 ∧
        totalFlux r rangeA = totalFlux r rangeB ∧ totalFlux r rangeB = totalFlux r rangeAB) ∧
      0 < denomA r ∧
      (stationaryFreqA r = 1 / 3 ∧ stationaryFreqB r = 1 / 3 ∧ stationaryFreqAB r = 1 / 3) := by
  dsimp only
  have hsym : (ex3ParamRates bAB dAB dBA eB).IsSymmetric := by
    rw [ex3ParamRates_def]; exact twoRegionRates_isSymmetric ..
  have hpos : (ex3ParamRates bAB dAB dBA eB).IsPositive := ex3ParamRates_isPositive_of_regime hreg
  have hzero : ∀ i : RangeState TwoRegion,
      reducedFreqDrift (ex3ParamRates bAB dAB dBA eB) (fun _ ↦ (1 / 3 : ℝ)) i = 0 := by
    intro i; rw [ex3ParamRates_def]
    rcases rangeState_twoRegion_cases i with rfl | rfl | rfl
    · rw [reducedFreqDrift_twoRegionRates_rangeA]; ring
    · rw [reducedFreqDrift_twoRegionRates_rangeB]; ring
    · rw [reducedFreqDrift_twoRegionRates_rangeAB]; ring
  have hgain_loss : ∀ i : RangeState TwoRegion,
      geosseGainRate (ex3ParamRates bAB dAB dBA eB) (fun _ ↦ 1 / 3) i =
        geosseLossRate (ex3ParamRates bAB dAB dBA eB) (fun _ ↦ 1 / 3) i :=
    fun i ↦ (reducedFreqDrift_eq_zero_iff _ _ i).mp (hzero i)
  have hfA : totalFlux (ex3ParamRates bAB dAB dBA eB) rangeA = 0 := by
    rw [ex3ParamRates_def, totalFlux_twoRegionRates_rangeA]; ring
  have hfB : totalFlux (ex3ParamRates bAB dAB dBA eB) rangeB = 0 := by
    rw [ex3ParamRates_def, totalFlux_twoRegionRates_rangeB]; ring
  have hfAB : totalFlux (ex3ParamRates bAB dAB dBA eB) rangeAB = 0 := by
    rw [ex3ParamRates_def, totalFlux_twoRegionRates_rangeAB]; ring
  obtain ⟨_, hdenom, hsA, hsB, hsAB⟩ :=
    denomA_pos_and_stationary_third_of_reducedFreqDrift_zero hsym hpos hzero
  exact ⟨hsym, hpos, hgain_loss, ⟨hfA, hfB, hfAB, hfA.trans hfB.symm, hfB.trans hfAB.symm⟩,
    hdenom, ⟨hsA, hsB, hsAB⟩⟩

/-- End-to-end asymptotic convergence and finite mixing-time guarantee for Example 5: under either
`IsEx3Regime1` or `IsEx3Regime2`, for every initial state $(\Pi_A^0, \Pi_B^0, \Pi_{AB}^0)$, all
three closed-form ODE trajectories converge to $1/3$ as $t \to \infty$ and admit a finite
$\varepsilon$-stationary mixing time $T^* > \Delta t$ for all $\Delta t > 0$ and $\varepsilon > 0$.
-/
theorem ex3ParamRates_tendsto_and_mixing {bAB dAB dBA eB : ℝ}
    (hreg : IsEx3Regime1 bAB dAB dBA eB ∨ IsEx3Regime2 bAB dAB dBA eB) (piA0 piB0 : ℝ) :
    let r := ex3ParamRates bAB dAB dBA eB
    twoRegionTrajectory r piA0 piB0 0 = ![piA0, piB0] ∧
      (∀ piAB0 : ℝ, piA0 + piB0 + piAB0 = 1 →
        twoRegionTrajectoryAB r piA0 piB0 0 = piAB0) ∧
      Tendsto (fun t ↦ twoRegionTrajectory r piA0 piB0 t 0) atTop (nhds (1 / 3)) ∧
      Tendsto (fun t ↦ twoRegionTrajectory r piA0 piB0 t 1) atTop (nhds (1 / 3)) ∧
      Tendsto (fun t ↦ twoRegionTrajectoryAB r piA0 piB0 t) atTop (nhds (1 / 3)) ∧
      ∀ {dt eps : ℝ}, 0 < dt → 0 < eps →
        ∃ TStar : ℝ, dt < TStar ∧ ∀ t ≥ TStar,
          IsEpsStationaryAt (fun s ↦ twoRegionTrajectory r piA0 piB0 s 0) dt eps t ∧
          IsEpsStationaryAt (fun s ↦ twoRegionTrajectory r piA0 piB0 s 1) dt eps t ∧
          IsEpsStationaryAt (fun s ↦ twoRegionTrajectoryAB r piA0 piB0 s) dt eps t ∧
          |twoRegionTrajectory r piA0 piB0 t 0 - 1 / 3| < eps ∧
          |twoRegionTrajectory r piA0 piB0 t 1 - 1 / 3| < eps ∧
          |twoRegionTrajectoryAB r piA0 piB0 t - 1 / 3| < eps := by
  dsimp only
  obtain ⟨_, hpos, _, _, hdenom, hsA, hsB, hsAB⟩ := ex3ParamRates_equal_stat hreg
  obtain ⟨htA, htB, htAB⟩ := lemma_solve_tendsto_stationary hpos hdenom piA0 piB0
  rw [hsA] at htA; rw [hsB] at htB; rw [hsAB] at htAB
  refine ⟨twoRegionTrajectory_zero hpos piA0 piB0,
    fun _ hsum ↦ twoRegionTrajectoryAB_zero hpos hsum, htA, htB, htAB, ?_⟩
  intro dt eps hdt heps
  obtain ⟨TStar, hT, hmix⟩ := exists_stationary_mixing_time hpos hdenom piA0 piB0 hdt heps
  rw [hsA, hsB, hsAB] at hmix
  exact ⟨TStar, hT, hmix⟩

end Example5EqualStationaryScenarios

end Papers.arxiv_2402_00246
