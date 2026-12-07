# Estimating the Expected Social Welfare and Cost of Random Serial Dictatorship

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ioannis Caragiannis and Sebastian Homrighausen, *"Estimating the Expected Social Welfare and Cost of Random Serial Dictatorship"* (`arXiv:2405.14316`). Every compiled algorithm, claim, lemma, and theorem in `main.tex` — including the `#P`-hardness theorem of Section 3 (via an unconditional formalization of Saban–Sethuraman 2015 and Valiant's permanent theorem from `CslibFrontier`) — is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Estimating the Expected Social Welfare and Cost of Random Serial Dictatorship*
- **Author(s)**: Ioannis Caragiannis, Sebastian Homrighausen
- **Copyright**: Copyright © 2024 Ioannis Caragiannis, Sebastian Homrighausen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.14316 (`arXiv:2405.14316v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers:

- **Mechanism & assignment model:** `Cslib.GameTheory.RandomAssignment.serialDictatorship`, `Profile`, `rsd` (`CslibFrontier.GameTheory.RandomAssignment.RandomSerialDictatorship`), and `Cslib.Probability.PMF.uniformOfFintype` (`Cslib.Probability.PMF`).
- **Median & probability infrastructure:** `Cslib.median` (`CslibFrontier.Foundations.Data.Finset.Median`), `MeasureTheory.Measure.pi`, `ProbabilityTheory.iIndepFun`, and `ProbabilityTheory.variance` (`Mathlib`).
- **Complexity & `#P`-hardness:** `Cslib.Complexity.ZeroOnePermanent`, `encBoolTable`, `zeroOnePermanent_sharpPMetricComplete` (`CslibFrontier.Computability.Complexity.Problems.Permanent.{Basic,Valiant}`), `MetricReducible`, `SharpPMetricHard` (`...Classes.SharpP.Metric`), `CountingTuringReducible`, `CountingTuringHard`, `PolyTimeOracleProgram.of_batchNatBits`, `CountingTuringReducible.computableInPolyTime_of_decoder` (`...Reduction.CountingTuring`), and `Turing.MultiTapeTM.ComputableInPolyTime` + `Decoder` (`...Machines.Turing.MultiTape.*`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2405_14316` | Thin umbrella exporting all submodules |
| `Papers.arxiv_2405_14316.Defs` | `ValueInstance`, `MetricCostInstance`, `rsdSW`, `rsdSC`, Algorithms 1–2, first-agent reduction |
| `Papers.arxiv_2405_14316.Concentration` | Lemmas 1–4, 9–10 (Bernstein, Bhatia–Davis, Chebyshev–Cantelli, Chernoff, Hoeffding, Chebyshev) and median amplification |
| `Papers.arxiv_2405_14316.ReverseChernoff` | Lemma 5 (Klein–Young reverse Chernoff bound, plus extended `η ∈ (0, 1]` version) |
| `Papers.arxiv_2405_14316.SocialWelfare` | Section 4 (Lemma 6, Theorems 2–3), Appendix Theorem 6, non-vacuity and zero-welfare witnesses |
| `Papers.arxiv_2405_14316.SocialCost` | Section 5 (Theorem 4, Lemma 7, Claims 1–3, Lemma 8, Theorem 5), Appendix Theorems 7–8, non-vacuity and zero-cost witnesses |
| `Papers.arxiv_2405_14316.Section3BitPacking` | Discrete profile/value/metric-cost tables, `bipartiteMetricSpace`, Section 3 bit-packing identities |
| `Papers.arxiv_2405_14316.Section3Reduction` | Binary encodings, total `Decoder`s, 1-query polynomial-time metric reductions (`main.tex:230-260`) |
| `Papers.arxiv_2405_14316.SabanSethuramanCore` | Forward-difference factorial-polynomial recovery, line-graph `#BPM → #IS_n(L(G))`, strict RSD gadget |
| `Papers.arxiv_2405_14316.SabanSethuramanPrefix` | Prefix invariance, factorial-polynomial lottery expansion, vertex blocks, single-block bijection |
| `Papers.arxiv_2405_14316.SabanSethuramanChar` | Necessary and sufficient characterization of good prefixes in the Saban–Sethuraman gadget |
| `Papers.arxiv_2405_14316.SabanSethuraman` | Minimum-prefix counting bijection and master recovery of `ZeroOnePermanent` |
| `Papers.arxiv_2405_14316.Hardness` | Polynomial-time batch reduction, Theorem 1 (`#P`-hardness for SW & metric SC), `FP`-collapse corollaries |

## Paper Coverage

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Lemma 1 (`lem:bernstein_inequality`, L177) | `Papers.arxiv_2405_14316.bernstein_inequality` |
| Lemma 2 (`lem:bhatia_davis_inequality`, L187) | `Papers.arxiv_2405_14316.bhatia_davis_inequality` |
| Lemma 3 (`lem:chebyshev-cantelli`, L196) | `Papers.arxiv_2405_14316.chebyshev_cantelli_sq`, `chebyshev_cantelli`, `chebyshev_cantelli_counterexample_zero_var` |
| Lemma 4 (`lem:chernoff`, L204) | `Papers.arxiv_2405_14316.chernoff_upper_bound_le`, `chernoff_upper_bound` |
| Lemma 5 (`lem:reverse-chernoff`, L214) | `Papers.arxiv_2405_14316.reverse_chernoff_bound`, `reverse_chernoff_bound_extended` |
| Theorem 1 (`sec:hardness`, L262) | `Papers.arxiv_2405_14316.expectedSW_and_expectedSC_sharpP_hard`, `expectedSW_countingTuringHard`, `expectedSC_countingTuringHard`, `metricReducible_rsdLotteryEntry_scaledExpectedSW`, `metricReducible_rsdLotteryEntry_scaledExpectedSC`, `rsdLotteryEntry_countingTuringHard`, `ssQueriesSC_isBipartiteMetric` |
| Algorithm 1 (`alg:approx_sw_of_rsd`, L271) | `Papers.arxiv_2405_14316.alg1SW`, `alg1SC`, `alg1Prob` |
| Lemma 6 (`lem:bound_approx_sw_of_rsd_with_max_sw`, L285) | `Papers.arxiv_2405_14316.optSW_le_mul_rsdSW` |
| Theorem 2 (`thm:sw_rsd_upper_bound`, L299) | `Papers.arxiv_2405_14316.sw_rsd_upper_bound`, `sw_rsd_upper_bound_weak`, `sw_rsd_upper_bound_counterexample_zero` |
| Theorem 3 (`thm:sw_rsd_lower_bound`, L335) | `Papers.arxiv_2405_14316.sw_rsd_lower_bound`, `swLowerBoundInstance` |
| Algorithm 2 (`alg:approx_sc_of_rsd`, L357) | `Papers.arxiv_2405_14316.alg2SC`, `alg2Prob` |
| Theorem 4 (`thm:rsd_lower_bound_sc`, L375) | `Papers.arxiv_2405_14316.rsd_lower_bound_sc`, `rsd_lower_bound_sc_quantitative`, `scLowerBoundInstance` |
| Lemma 7 (`lem:exp-sc-square`, L404) | `Papers.arxiv_2405_14316.exp_sc_square_le` |
| Claim 1 (`cl:sum-of-best-bound`, L430) | `Papers.arxiv_2405_14316.sum_best_cost_le_optSC`, `sum_best_cost_sq_le_optSC_sq` |
| Claim 2 (`cl:exp-soc-cost-bound`, L444) | `Papers.arxiv_2405_14316.exp_soc_cost_reduce_bound`, `rsdSC_le_mul_optSC` |
| Claim 3 (`cl:soc-cost-opt-bound`, L462) | `Papers.arxiv_2405_14316.optSC_reduce_le` |
| Lemma 8 (`lem:sc_rsd_single_instance`, L505) | `Papers.arxiv_2405_14316.sc_rsd_single_instance_over`, `sc_rsd_single_instance_under` |
| Theorem 5 (`thm:sc_rsd_upper_bound`, L524) | `Papers.arxiv_2405_14316.sc_rsd_upper_bound`, `sc_rsd_upper_bound_weak`, `sc_rsd_upper_bound_counterexample_zero` |
| Lemma 9 (`lem:hoeffding`, L573) | `Papers.arxiv_2405_14316.hoeffding_inequality` |
| Theorem 6 (`thm:weaker-bound`, L578) | `Papers.arxiv_2405_14316.sw_rsd_weaker_bound`, `sw_rsd_weaker_bound_weak` |
| Theorem 7 (`thm:sc_rsd_upper_bound_Bernstein`, L599) | `Papers.arxiv_2405_14316.sc_rsd_upper_bound_Bernstein`, `sc_rsd_upper_bound_Bernstein_weak`, `socialCost_sd_le_two_pow_sub_one_mul_optSC`, `socialCost_sd_le_two_pow_mul_optSC` |
| Lemma 10 (`lem:chebyshev`, L636) | `Papers.arxiv_2405_14316.chebyshev_inequality` |
| Theorem 8 (`thm:sc_rsd_upper_bound_Chebyshev`, L644) | `Papers.arxiv_2405_14316.sc_rsd_upper_bound_Chebyshev`, `sc_rsd_upper_bound_Chebyshev_weak` |

## Formalization Notes

1. **Strict `<` in $\epsilon$-approximation at zero expectation (`main.tex:171, 299-301, 505-508, 524-527, 578-580, 599-601, 644-646`, `arXiv:2405.14316`):**
   Section 2 (`main.tex:171`) defines an $\epsilon$-approximation via strict inequalities $(1 - \epsilon) \cdot \mathrm{rsd}(\mathcal{I}) < A < (1 + \epsilon) \cdot \mathrm{rsd}(\mathcal{I})$. On a degenerate instance with identically zero valuations (`rsdSW I = 0`) or zero metric distances (`rsdSC I = 0`), every sample output is $0$, so the strict inequality $0 < 0$ fails with probability $1$ regardless of sample size $k$. This boundary case is witnessed under standard Lean axioms by `Papers.arxiv_2405_14316.sw_rsd_upper_bound_counterexample_zero` and `Papers.arxiv_2405_14316.sc_rsd_upper_bound_counterexample_zero`. For every estimation upper bound (Theorems 2, 5, 6, 7, 8 and Lemma 8), we prove both the strict-inequality version under the sharp positivity condition `0 < rsdSW I` / `0 < rsdSC I` and the unconditional non-strict `IsWeakEpsApprox` (`≤`) version (which holds for all instances including zero expectation).

2. **Zero-variance boundary case in Chebyshev–Cantelli (`lem:chebyshev-cantelli`, `main.tex:196-202`, `arXiv:2405.14316`):**
   The $t \cdot \sigma$ parameterization $\Pr[X - \mathbb{E}[X] \ge t\sigma] \le 1/(1 + t^2)$ with strict/weak inequality $\ge$ evaluates to $\Pr[0 \ge 0] = 1 \le 1/(1 + t^2)$ when $\mathrm{Var}[X] = 0$ and $t > 0$, which fails for every $t > 0$. This is witnessed under standard Lean axioms by `Papers.arxiv_2405_14316.chebyshev_cantelli_counterexample_zero_var`. We formalize both the unconditional additive-deviation form `Papers.arxiv_2405_14316.chebyshev_cantelli_sq` ($\Pr[X - \mathbb{E}[X] \ge a] \le \mathrm{Var}[X]/(\mathrm{Var}[X] + a^2)$ for $a > 0$) and the sharp $t\sigma$ form `Papers.arxiv_2405_14316.chebyshev_cantelli` under `0 < variance X`.

## Implementation Notes

- In the proof of Theorem 3 (`thm:sw_rsd_lower_bound`, `main.tex:335-351`), Lemma 5 (`lem:reverse-chernoff`, stated for $\eta \in (0, 1/2]$ at `main.tex:216`) is invoked at $\eta = \epsilon$ for $\epsilon \in (0, 1]$. We prove both the stated $\eta \in (0, 1/2]$ lemma (`reverse_chernoff_bound`) and the extended $\eta \in (0, 1]$ bound (`reverse_chernoff_bound_extended`), so Theorem 3 holds on the full range $\epsilon \in (0, 1]$.
- In the Section 3 metric-cost bit-packing discussion (`main.tex:258`), the prose describes the high-order bit block of $n! \cdot \mathbb{E}[\mathrm{SC}(\mathrm{SD}(\mathcal{I}, \pi))]$ as encoding $n^2$; because each of the $n!$ permutations contributes $n \cdot 2^{n^2 B(n)}$, the exact high-order coefficient is $n \cdot n!$ (still an exact multiple of $2^{n^2 B(n)}$, so every lower bit block recovers $L_{ij}$ verbatim as proved in `section3MetricCostTable_extract`).
