# Clearing Time Randomization and Transaction Fees for Auction Market Design

Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of:

> Thibaut Mastrolia and Tianrui Xu, *"Clearing time randomization and transaction fees for auction market design"*, `arXiv:2405.09764v1` (2024), https://arxiv.org/abs/2405.09764.

## Source & Attribution

- **Title**: *Clearing time randomization and transaction fees for auction market design*
- **Author(s)**: Thibaut Mastrolia, Tianrui Xu
- **Copyright**: Copyright © 2024 Thibaut Mastrolia, Tianrui Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09764 (`arXiv:2405.09764v1`); arXiv q-fin.TR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the analytical model, theorems, propositions, remarks, and appendix decompositions in `arXiv:2405.09764v1` (`main-final-arxiv.tex`, compiled lines 1–1103) under standard Lean axioms:

- **Clearing-price mechanism and volume maximization** (Section 2.2, Proposition 2.1): characterizes both the no-trader clearing price $P^{cl,\emptyset}_T = \frac{1}{N_T}\sum_{i=1}^{N_T} P_i$ and the strategic-seller clearing price $P^{cl}_T$ as the unique supply-demand equilibrium and volume maximizer, establishes the indicator representation, expands the strategic payoff quadratically, and verifies the Appendix B line-intercept geometry.
- **Probabilistic auction model, filtrations, and canonical law** (Sections 2.1, 2.4, 2.6, 3.1): constructs the Poisson–Gaussian probability model (`AuctionParams`, `AuctionSpace`, `IsAuctionLaw`), proves mutual independence of post-$t$ arrivals, unrevealed limit prices, $P^*$, and submission noise $Z$ from $\mathcal{F}_t$ (and of post-$t$ market observables from the full-information $\sigma$-algebra $\mathcal{F}_t \vee \sigma(P^*)$), constructs canonical product realizations under homogeneous and fee-modulated intensities $e^{-\xi(t)}\,dt$, and defines the empirical daily price, sample variance, Abdi–Ranaldo bid-ask spread estimators, and calibrated Apple and Alphabet parameter sets.
- **Optimal strategic arrival timing** (Section 2.3.1, Theorem 2.3, Appendix A.1): establishes the Markov/tower conditional expectation formula for the strategic seller's expected payoff, proves the Appendix A.1 Poisson-mixture and three-dimensional Gaussian integral expansion, establishes continuity and existence of a measurable minimal-argmax selector on compact action intervals (including $[\mu_g^* - 4\sigma, \mu_g^* + 4\sigma]$), and proves that the strategic seller's value function $V^\circ(\tau)$ is nondecreasing in arrival time $\tau \in [0, T]$.
- **Market quality and full-information benchmark** (Sections 2.3.2, 2.5.1, Appendix A.2): derives the closed-form no-trader market quality $MQ^\emptyset = \sigma^2\left(1 + \frac{1 - e^{-T\lambda}}{T\lambda}\right)$ and proves strict monotonicity in $\lambda > 0$ (Remark 2.4), proves that a full-information two-sided strategic trader optimally arrives at $\hat{\tau} = T$ with $\bar{\mu} = \frac{N_T(N_T+1)P^* - (N_T-1)\sum_{i=1}^{N_T} P_i}{2N_T}$ and improves market quality to $MQ(\hat{\tau}) = \frac{1}{4}MQ^\emptyset < MQ^\emptyset$ (Theorem 2.5), analyzes the one-sided boundary regime $P^{cl,\emptyset}_T < P^*$ (Remark 2.6), and proves the Appendix A.2 conditional spread disintegration.
- **Bilevel mechanism design with randomized clearing and transaction fees** (Sections 3.1–3.4): formalizes deterministic and two-point Bernoulli clearing-time distributions $\tau^{cl}$, linear ($\xi_\ell(t) = at$) and quadratic ($\xi_s(t) = at^2$) arrival-time fee schedules, the strategic seller's fee-modulated payoff and Bernoulli arrival-time discounting, the reservation utility constraint `(R)`, discrete-time average fee bounds, and the exchange's trader-focused and revenue-efficiency bilevel objectives (including Remark 3.2).

Monte Carlo simulation tables and numerical plots in Sections 2.5.2, 2.6, and 3.2–3.4 (evaluated on calibrated Apple and Alphabet stock parameters) are numerical illustrations rather than deductive theorems; the analytical objectives, estimators, and parameter definitions underlying those experiments are formalized in full.

## Module Structure

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv-2405.09764.lean`](Papers/arxiv_2405_09764/) | All | Top-level umbrella re-exporting all modules |
| [`ClearingPrice.lean`](Papers/arxiv_2405_09764/ClearingPrice.lean) | Sec. 2.1–2.2, 2.5.1, App. B | `noTraderClearingPrice`, `clearingPrice`, `clearingPrice_max_volume`, `stratPayoffOfSum_eq_quadratic`, `fullInfoOptMean`, `illustration_midpoint` |
| [`MarketModel.lean`](Papers/arxiv_2405_09764/MarketModel.lean) | Sec. 2.1, 2.3.2 | `AuctionParams`, `AuctionSpace`, `IsAuctionLaw`, `historyFiltration`, `fullInfoSigma`, `indep_futureCoord_historyFiltration`, `condExp_comp_futureCoord_ae_eq` |
| [`CanonicalModel.lean`](Papers/arxiv_2405_09764/CanonicalModel.lean) | Sec. 2.1, 2.4, 2.6, 3.1 | `canonicalAuctionSpace`, `canonicalAuctionMeasure`, `isAuctionLaw_canonical`, `homogeneousIntensity`, `feeIntensity`, `abdiRanaldoSpread`, `appleCalibration`, `alphabetCalibration` |
| [`OptimalArrival.lean`](Papers/arxiv_2405_09764/OptimalArrival.lean) | Sec. 2.3.1, 2.4, App. A.1 | `condStratPayoff`, `condExp_stratPayoff_ae_eq`, `condStratPayoff_eq_tsum_gaussian`, `optMeanOn`, `optMeanBox`, `stratOptimalValueOn_mono` |
| [`MarketQuality.lean`](Papers/arxiv_2405_09764/MarketQuality.lean) | Sec. 2.3.2, 2.5.1, App. A.2 | `noTraderMarketQuality`, `marketQuality`, `riskAverseMarketQuality`, `noTraderMarketQuality_eq`, `noTraderMarketQuality_strictAnti_lam`, `twoSided_fullInfo_marketQuality`, `oneSided_neg_of_noTrader_lt_PStar` |
| [`BilevelDesign.lean`](Papers/arxiv_2405_09764/BilevelDesign.lean) | Sec. 3.1–3.4 | `linearFee`, `quadraticFee`, `bernoulliClearingTime`, `feeStratPayoff`, `feeStratArrivalValue_bernoulliClearingTime`, `satisfiesReservationConstraint`, `discreteAvgFee`, `traderFocusedValue`, `revenueEfficiencyValue`, `marketQualityCost_eq_add_feeGain` |
