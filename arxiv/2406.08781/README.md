# Outage Probability in Network Coding Based Cooperative Wireless Networks over Nakagami-$m$ Fading Channels

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source document: Elias Benamira, Fatiha Merazka, and Güneş Karabulut Kurt, *Outage Probability in Network Coding Based Cooperative Wireless Networks over Nakagami-$m$ Fading Channels*, `conference.tex` (`arXiv:2406.08781v1`).

---

### Note 1: Omitted expectation operator in the Nakagami-$m$ shape parameter identity

1. **Exact source location**: `conference.tex`, Section 2, unnumbered display following Eq. (3) (`lines 97–100`).
2. **Note**: Following the Nakagami-$m$ envelope PDF Eq. (3), the paper writes
   $$\mu = E(\mathcal{X}^2) \quad \text{and} \quad m = \frac{\mu^2}{(\mathcal{X}^2 - \mu)^2} \ge \frac{1}{2},$$
   omitting the expectation operator $E[\cdot]$ in the denominator. Under the paper's standing channel model ($\mathcal{X}$ following a Nakagami-$m$ distribution with shape $m \ge 1/2$ and second moment $\mu = E[\mathcal{X}^2] > 0$), $\mathcal{X}^2$ is a non-degenerate Gamma random variable with variance $\mathrm{Var}(\mathcal{X}^2) = E[(\mathcal{X}^2 - \mu)^2] = \mu^2 / m$, whereas the unaveraged quotient $\mu^2 / (\mathcal{X}^2 - \mu)^2$ is a random variable that varies with $\mathcal{X}$ rather than equaling the constant $m$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2406_08781/NakagamiLink.lean`):
   - `Papers.arxiv_2406_08781.nakagami_pointwise_ratio_ne_shape`: for $m = 2 \ge 1/2$ and any $\mu > 0$, the point $x = \sqrt{2\mu}$ lies in the support of `TauCeti.Probability.nakagamiMeasure 2 μ` and satisfies $\mu^2 / (x^2 - \mu)^2 = 1 \ne 2$.
4. **Sharp amended formulation** (`Papers/arxiv_2406_08781/NakagamiLink.lean`):
   - `Papers.arxiv_2406_08781.nakagami_second_moment`, `Papers.arxiv_2406_08781.nakagami_sq_variance`, and `Papers.arxiv_2406_08781.nakagami_shape_eq_mean_sq_div_variance` establish $\mu = E[\mathcal{X}^2]$, $\mathrm{Var}(\mathcal{X}^2) = \mu^2 / m$, and the exact shape identity $m = \mu^2 / \mathrm{Var}(\mathcal{X}^2) = \mu^2 / E[(\mathcal{X}^2 - \mu)^2]$ for all $m > 0$ and $\mu > 0$.

---

### Note 2: Union-sum vs. exact inclusion-exclusion outage probability for independent non-disjoint events

1. **Exact source location**: `conference.tex`, Section 3, Eqs. (7)–(8) (`lines 128–135`), Eqs. (14)–(17) (`lines 172–202`), Theorem 1 (Eqs. (21)–(23), `lines 261–280`), and Theorem 2 (Eq. (24), `lines 285–297`).
2. **Note**: For the target pair $(S_1, D_1)$, Eq. (5) expresses the end-to-end outage event as
   $$E_{S_1 D_1} = E_{S_2 D_1} \cap \Big(E_{R_2 D_1} \cup E_{R_1 R_2} \cup \big(E_{S_1 R_1} \cap E_{S_2 R_1}\big)\Big)$$
   (and analogously with $N - 1$ partner direct links, $M - 1$ inter-relay links, and $N$ source-to-relay links in the extended network). In passing from Eq. (6) to Eqs. (7)–(8) under mutually independent links, the paper replaces the probability of the union of the three mutually independent, non-disjoint events $E_{R_2 D_1}$, $E_{R_1 R_2}$, and $E_{S_1 R_1} \cap E_{S_2 R_1}$ by the sum of their probabilities:
   $$P_{\mathrm{out}}^{\mathrm{approx}} = P_{\mathrm{out}}^{S_2 D_1}\Big(P_{\mathrm{out}}^{R_2 D_1} + P_{\mathrm{out}}^{R_1 R_2} + P_{\mathrm{out}}^{S_1 R_1} P_{\mathrm{out}}^{S_2 R_1}\Big),$$
   and similarly writes $p^N(M + p^{N-1})$ in Theorem 1 and the product-of-sums expression in Theorem 2. Under the paper's standing assumptions (independent Nakagami-$m$ fading links with $m \ge 1/2$, positive SNR, and positive target rate $R_t > 0$), each link outage probability $p_{ij}$ lies strictly in $(0, 1)$, so the events inside the union overlap with strictly positive probability. Consequently, the union-sum expression strictly exceeds the exact outage probability $\Pr(E_{S_1 D_1})$ for all positive parameters and can exceed $1$ in the low-SNR regime (whereas any probability lies in $[0, 1]$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2406_08781/OutageProbability.lean`):
   - `Papers.arxiv_2406_08781.prob_twoPairOutageEvent_lt_approx` and `Papers.arxiv_2406_08781.prob_extOutageEvent_lt_approx` prove strict inequality $\Pr(E_{S_1 D_1}) < P_{\mathrm{out}}^{\mathrm{approx}}$ for all positive link parameters and $R_t > 0$.
   - `Papers.arxiv_2406_08781.twoPairOutageApproxIID_gt_one_at_zero_dB` and `Papers.arxiv_2406_08781.prob_twoPairOutageEvent_ne_approx_at_zero_dB` construct a concrete `CooperativeNakagamiChannel` (`canonicalNakagamiChannel` with $m = 1 \ge 1/2$, $\mu = 1$, $P = 1$, $\sigma^2 = 1$, $R_t = 1$, satisfying every standing assumption of the paper) for which $p = 1 - e^{-1} > 0.618$, yielding $\Pr(E_{S_1 D_1}) < 1 < p^2(2 + p)$ and therefore $\Pr(E_{S_1 D_1}) \ne p^2(2 + p)$.
4. **Sharp amended formulations** (`Papers/arxiv_2406_08781/OutageProbability.lean` and `Papers/arxiv_2406_08781/DiversityOrder.lean`):
   - Exact inclusion-exclusion outage probabilities `Papers.arxiv_2406_08781.prob_twoPairOutageEvent_eq` and `Papers.arxiv_2406_08781.prob_extOutageEvent_eq` (with i.i.d. specializations `prob_twoPairOutageEvent_iid_eq` and `prob_extOutageEvent_iid_eq`):
     $$\Pr(E_{S_1 D_1}) = p_{S_2 D_1}\Big(1 - (1 - p_{R_2 D_1})(1 - p_{R_1 R_2})(1 - p_{S_1 R_1} p_{S_2 R_1})\Big),$$
     $$\Pr(E_{S_1 D_1}^{(N, M)}) = \left(\prod_{i=2}^N p_{S_i D_1}\right)\left(1 - (1 - p_{R_M D_1})\prod_{j=1}^{M-1}(1 - p_{R_j R_{j+1}})\left(1 - \prod_{k=1}^N p_{S_k R_1}\right)\right).$$
   - High-SNR asymptotic equivalence: `Papers.arxiv_2406_08781.tendsto_prob_extOutageEvent_div_approx_one` proves that the ratio of the exact outage probability to the union-sum expression converges to $1$ as $\bar{\gamma} \to \infty$, and `DiversityOrder.lean` proves that both expressions achieve the exact same high-SNR diversity orders (`diversityOrder_extOutageExactIID`, `diversityOrder_extOutageApproxIID`, `diversityOrder_extOutageExact`, `diversityOrder_extOutageApprox`).

---

### Note 3: Target-rate subscript typo $2^{R_1} - 1$ in Eq. (15)

1. **Exact source location**: `conference.tex`, Section 3, Eq. (15) (`lines 182–188`).
2. **Note**: In substituting $\gamma_{\mathrm{th}} = 2^{R_t} - 1$ from Eq. (12) into Eq. (14), Eq. (15) prints $2^{R_1} - 1$ in place of $2^{R_t} - 1$ across all five link terms ($R_1$ denotes the first relay node elsewhere in the paper, whereas $R_t$ denotes the target spectral efficiency in Eqs. (10)–(12), Eq. (16), and Eqs. (20)–(24)). Whenever $R_1 \ne R_t$ ($R_1, R_t \ge 0$), evaluating Eq. (15) at $R_1$ gives a strictly different value from evaluating it at $R_t$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2406_08781/OutageProbability.lean`):
   - `Papers.arxiv_2406_08781.twoPairOutageApprox_rate_mismatch`: for any positive link parameters and $R_1, R_t \ge 0$ with $R_1 \ne R_t$, `twoPairOutageApprox ... R_1 ≠ twoPairOutageApprox ... R_t` (by strict monotonicity in the rate argument, `strictMonoOn_twoPairOutageApprox_rate`).
4. **Sharp amended formulation** (`Papers/arxiv_2406_08781/OutageProbability.lean`):
   - `Papers.arxiv_2406_08781.twoPairOutageApprox` uses `snrThreshold R_t = 2 ^ R_t - 1`, matching Eq. (12), Eq. (14), and its i.i.d. specialization Eq. (16) (`twoPairOutageApprox_iid`).

## Source & Attribution

- **Title**: *Outage Probability in Network Coding Based Cooperative Wireless Networks over Nakagami-m Fading Channels*
- **Author(s)**: Elias Benamira, Fatiha Merazka, Güneş Karabulut Kurt
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2406.08781 (`arXiv:2406.08781v1`); arXiv cs.IT (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

This formalization covers all mathematical definitions, channel models, analytical outage probability expressions, high-SNR diversity order theorems, and link-sensitivity inequalities in Elias Benamira, Fatiha Merazka, and Güneş Karabulut Kurt's preprint `arXiv:2406.08781v1` (`conference.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s, all inside `namespace Papers.arxiv_2406_08781`:

1. **Nakagami-$m$ Fading Link Model and Single-Link Outage (`NakagamiLink.lean`)**:
   - Paper parameterization of the Nakagami-$m$ envelope PDF (`Eq. (3)`), second moment $\mu = E[\mathcal{X}^2]$, variance $\mathrm{Var}(\mathcal{X}^2) = \mu^2 / m$, and the exact moment identity $m = \mu^2 / \mathrm{Var}(\mathcal{X}^2)$ (alongside a support witness showing that omitting the expectation operator fails pointwise).
   - Instantaneous link SNR $\gamma_{ij} = P_i |\mathcal{X}_{ij}|^2 / \sigma_{ij}^2$, its Gamma law $\mathrm{Gamma}(m_{ij}, m_{ij} / \bar{\gamma}_{ij})$ and PDF (`Eq. (4)`), the Rician shape approximation $m = (K + 1)^2 / (2 K + 1) \ge 1$, and the Rayleigh ($m = 1$) exponential specialization.
   - Mutual information $I_{ij} = \log_2(1 + \gamma_{ij})$ (`Eq. (9)`), SNR threshold $\gamma_{\mathrm{th}} = 2^{R_t} - 1$ (`Eq. (10)`–`(11)`), single-link outage probability $P_{\mathrm{out}}^{ij} = 1 - \Gamma(m_{ij}, m_{ij}\gamma_{\mathrm{th}}/\bar{\gamma}_{ij}) / \Gamma(m_{ij})$ (`Eq. (12)`–`(13)`), Erlang and Rayleigh closed forms, and strict monotonicity in rate $R_t$, average SNR $\bar{\gamma}$, and integer fading order $m$.

2. **Cooperative Network Topologies, Protocol, and Equivalent SNR (`SystemModel.lean`)**:
   - Directed network topologies for the two-source-destination-pair, two-relay cooperative network (`Fig. 1`) and its extended $N$-pair, $M$-relay generalization (`Fig. 2`), with explicit equivalences between the $(2, 2)$ specialization and the two-pair graph.
   - Baseband link transmission (`Eq. (1.1)`), BPSK modulation/demodulation over $\mathbb{F}_2$, coherent CSI matched-filter estimation $\mathcal{E}(y) = y h^*$, XOR network coding at $R_1$, amplify-and-forward relaying at $R_2, \dots, R_M$, destination XOR decoding (`Eq. (1)`–`(2)`), and exact noiseless recovery theorems.
   - Superposed destination signal $\tilde{y}_{D_1}$ (`Eq. (25)`), general and equal-channel equivalent instantaneous SNRs $\gamma_{S_1 D_1}^{\mathrm{eq}}$ (`Eq. (18)`, `Eq. (26)`), and simulated outage probabilities $P_{\mathrm{out}}^{\mathrm{sim}}$ (`Eq. (19)`–`(20)`, `Eq. (27)`).

3. **Analytical Outage Probability Expressions (`OutageProbability.lean`)**:
   - Independent Nakagami-$m$ cooperative channel ensemble `CooperativeNakagamiChannel` and its canonical product-measure realization `canonicalNakagamiChannel`.
   - Exact inclusion-exclusion outage probabilities for the end-to-end outage event (`Eq. (5)`–`(6)`) in both the $2$-pair $2$-relay network and the extended $N$-pair $M$-relay network (`Theorem 1`, `Theorem 2`), alongside the paper's union-sum closed-form formulas (`Eq. (7)`–`(8)`, `Eq. (14)`–`(17)`, `Eq. (21)`–`(24)`).
   - Strict inequality proving that the union-sum formula overestimates the exact outage probability for all positive parameters and $R_t > 0$ (and exceeds $1$ at $0\,\mathrm{dB}$ SNR for $m = 1, R_t = 1$), together with a proof that their ratio converges to $1$ as $\bar{\gamma} \to \infty$.

4. **High-SNR Diversity Order and Link Sensitivity (`Asymptotics.lean`, `DiversityOrder.lean`)**:
   - High-SNR diversity order $d = -\lim_{\mathrm{SNR}\to\infty} \log P_{\mathrm{out}}(\mathrm{SNR}) / \log \mathrm{SNR}$ (`Eq. (28)`), algebraic product/sum/parallel-outage diversity laws, and small-argument incomplete Gamma sandwich bounds.
   - Exact high-SNR diversity orders $d = 2m$ (`Eq. (17)`, `Eq. (29)`) and $d = N m$ (`Theorem 1`, `Eq. (23)`, `Eq. (29)`), proved for all real $m > 0$ (generalizing the paper's integer-$m$ symbolic validation) and for both the exact inclusion-exclusion and union-sum outage formulas, as well as the heterogeneous per-link diversity order (`Theorem 2`, `Eq. (24)`).
   - Rate/SNR monotonicity and link-group sensitivity theorems (`Figs. 3–6`), establishing why boosting the partner direct link $(S_2 \to D_1)$ increases the diversity order from $2m$ to $3m$ whereas boosting relay or source-relay links preserves diversity order $2m$ with strict outage ordering `direct < relay < source-relay pair < single source-relay`.

*Scope note on numerical simulations*: Section 4 (`Figs. 3–6`) also reports MATLAB Monte-Carlo empirical bit-error-rate and outage curves ($10^3 \times 10^4$ random trials). Those empirical simulation plots are not formal mathematical theorems; the analytical outage expressions, equivalent-SNR outage definitions, diversity orders, and link-sensitivity inequalities plotted in `Figs. 3–6` are all formally proved.

## Section-to-Module Mapping

| Source Section / Label (`conference.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, `Eq. (1.1)`, `Eq. (1)`–`(2)`, `Fig. 1` | [SystemModel.lean](Papers/arxiv_2406_08781/SystemModel.lean) | `TwoPairNode`, `TwoPairLink`, `bpskMod`, `bpskDemod`, `channelOutput`, `csiEstimate`, `ncXor`, `afAmplification`, `afRelayOutput`, `decodeD1`, `decodeD2`, `decodeD1_noiseless_eq`, `decodeD2_noiseless_eq` |
| Section 2, `Eq. (3)`–`(4)` | [NakagamiLink.lean](Papers/arxiv_2406_08781/NakagamiLink.lean) | `nakagamiPDFReal_eq_paper`, `nakagami_second_moment`, `nakagami_sq_variance`, `nakagami_shape_eq_mean_sq_div_variance`, `nakagami_pointwise_ratio_ne_shape`, `linkSNR`, `avgLinkSNR`, `hasLaw_linkSNR_gammaMeasure`, `gammaPDFReal_snr_eq_paper`, `ricianShapeFactor`, `rayleigh_snr_law` |
| Section 3, `Eq. (9)`–`(13)` | [NakagamiLink.lean](Papers/arxiv_2406_08781/NakagamiLink.lean) | `linkMutualInfo`, `snrThreshold`, `linkMutualInfo_lt_iff_snr_lt`, `linkOutageProb`, `linkOutageProb_eq_regularizedGamma`, `linkOutageProb_eq_integral`, `prob_snr_lt_eq_linkOutageProb`, `prob_mutualInfo_lt_eq_linkOutageProb` |
| Section 3, `Eq. (18)`–`(20)`, `Eq. (25)`–`(27)`, `Fig. 2` | [SystemModel.lean](Papers/arxiv_2406_08781/SystemModel.lean) | `ExtendedPairLink`, `ExtendedNetworkNode`, `ExtendedNetworkLink`, `twoPairToD1Equiv`, `twoPairNetworkEquiv`, `afChainSignal`, `decodeMultiD1`, `decodeMultiD1_noiseless_eq`, `superposedSignalD1`, `equivSNR`, `equivSNRIID`, `equivSNR_eq_iid`, `simOutageProb`, `simOutageProbIID`, `simOutageProb_eq_iid` |
| Section 3, `Eq. (5)`–`(8)`, `Eq. (14)`–`(17)`, `Theorem 1` (`Eq. (21)`–`(22)`), `Theorem 2` (`Eq. (24)`) | [OutageProbability.lean](Papers/arxiv_2406_08781/OutageProbability.lean) | `CooperativeNakagamiChannel`, `canonicalNakagamiChannel`, `twoPairOutageEvent`, `twoPairOutageExact`, `twoPairOutageApprox`, `twoPairOutageApproxIID`, `prob_twoPairOutageEvent_eq`, `prob_twoPairOutageEvent_lt_approx`, `prob_twoPairOutageEvent_ne_approx_at_zero_dB`, `twoPairOutageApprox_rate_mismatch`, `extOutageEvent`, `extOutageExact`, `extOutageApprox`, `extOutageApproxHetero`, `extOutageApproxIID`, `prob_extOutageEvent_eq`, `prob_extOutageEvent_lt_approx`, `tendsto_prob_extOutageEvent_div_approx_one` |
| Section 3, `Eq. (17)`, `Eq. (23)`, `Eq. (28)`–`(29)` | [Asymptotics.lean](Papers/arxiv_2406_08781/Asymptotics.lean), [DiversityOrder.lean](Papers/arxiv_2406_08781/DiversityOrder.lean) | `diversityOrder`, `HasDiversityOrder`, `regularizedGamma_le_rpow_div`, `exp_neg_mul_rpow_div_le_regularizedGamma`, `diversityOrder_linkOutageProb`, `extDiversityOrder`, `twoPairDiversityOrder`, `diversityOrder_twoPairOutageExactIID`, `diversityOrder_twoPairOutageApproxIID`, `diversityOrder_extOutageExact`, `diversityOrder_extOutageApprox`, `diversityOrder_extOutageExactIID`, `diversityOrder_extOutageApproxIID` |
| Section 4, `Figs. 3–6` | [Asymptotics.lean](Papers/arxiv_2406_08781/Asymptotics.lean), [DiversityOrder.lean](Papers/arxiv_2406_08781/DiversityOrder.lean) | `boostDirectApprox`, `boostRelayApprox`, `boostSourceRelayApprox`, `boostDirectExact`, `boostRelayExact`, `boostSourceRelayExact`, `strictMonoOn_extOutageExactIID_rate`, `strictAntiOn_extOutageExactIID_snr`, `twoPairDiversityOrder_fig5_values`, `twoPairOutageApprox_boost_ordering`, `twoPairOutageExact_boost_ordering` |
