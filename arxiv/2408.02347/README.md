# Improved Bounds for High-Dimensional Equivalence and Product Testing using Subcube Queries

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Tomer Adar, Eldar Fischer, and Amit
Levi, *"Improved Bounds for High-Dimensional Equivalence and Product Testing using Subcube
Queries"* (`arXiv:2408.02347`), verified unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Improved Bounds for High-Dimensional Equivalence and Product Testing using Subcube Queries*
- **Author(s)**: Tomer Adar, Eldar Fischer, Amit Levi
- **Copyright**: Copyright © 2024 Tomer Adar, Eldar Fischer, Amit Levi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.02347 (`arXiv:2408.02347`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2408_02347` and are exported via
`Papers/arxiv_2408_02347.lean`:

- `Papers/arxiv_2408_02347/Defs.lean`: Bernoulli distributions, product distributions, total-variation /
  KL / single-bit `χ²` / slice-wise divergences, oracle execution semantics (`evalOracle`,
  `acceptProb`, `IsEpsTester`, `IsEquivTester`), and all ten oracle access models
  (Definitions 4.1–4.12, 5.1–5.2, 7.1–7.4).
- `Papers/arxiv_2408_02347/Divergences.lean`: `SingleBitDivergence` instances, Observation 5.3,
  slice-wise TV bound, KL chain rules (Lemmas 5.10–5.11), folklore KL bounds (Lemmas 5.12–5.13),
  and Lemma 5.14.
- `Papers/arxiv_2408_02347/Soundness.lean`: Pinsker's inequality, nice-distribution slice-wise `χ²`
  lower bound (Lemma 5.15), probability-tree clamping, and soundness Lemma 5.4.
- `Papers/arxiv_2408_02347/CostCap.lean`: worst-case cost truncation (`capCost`) and inductive
  expected-cost Markov deviation bound.
- `Papers/arxiv_2408_02347/SingleBitTest.lean`: binomial Chernoff bounds, Lemmas 5.16–5.18, explicit
  Algorithm 2 (`singleBitChiSqProg`, `singleBitChiSqTest`), and Lemma 5.5.
- `Papers/arxiv_2408_02347/Levin.lean`: dyadic layer-cake bound, Levin work-balance procedure
  (`levinProg`, Lemma 5.6), and explicit Appendix Algorithm 1 (`levinAlg1`).
- `Papers/arxiv_2408_02347/Equivalence.lean`: stateless oracle simulation (`simProg`), Lemma 5.7
  (`closeness_linearithmic_delta_test`), Theorem 5.8 (`closeness_linearithmic`), Appendix
  Algorithm 3 (`binEquivAlg3`), and Corollary 5.9 (`interval_linear_tilde`).
- `Papers/arxiv_2408_02347/GeneralEquiv.lean`: binary-form relabeling and single-query oracle
  simulations (Lemma 7.6 / `simulation_of_binary_form`) and Theorem 7.5 (`closeness_omegas`).
- `Papers/arxiv_2408_02347/ProductUpperBound.lean`: Observations 8.1–8.3, Theorem 8.4
  (`ubnd_product`), and explicit Appendix Algorithm 4 (`binProductAlg4`).
- `Papers/arxiv_2408_02347/BinomUniformity.lean`: Wallis central binomial bound, Lemma 6.6
  (`binom_bound`), Lemma 6.7 (`marginal_ratio_to_dtv`), query-bounded `sampleSpec` to i.i.d.
  Markov-kernel reduction (`sampleProg_to_iid_kernel`), and Ingster `χ²` proof of Lemma 6.2
  (`bayesnets_sqrt_lbnd_uniformity`).
- `Papers/arxiv_2408_02347/ProductHardDist.lean`: pair distributions `ν_b` (`pairDist`),
  paired hard family (`pairedDist`, `hardProductDist`), and Lemma 6.3 (`sqrt_n_far_from_product`).
- `Papers/arxiv_2408_02347/ProductLowerBound.lean`: Lemma 6.4 (`lbnd_sqrt_n_hard`), Lemma 6.5
  (`product_lbnd_sqrt_simulation_of_a_pair`), Theorem 6.1 (`lbnd_independence`), and joint
  non-vacuity witness (`lbnd_independence_nonvacuous`).

## Main Results

Every compiled definition, observation, lemma, theorem, corollary, and explicit algorithm in
`main.tex` is formalized 1:1 under `Papers.arxiv_2408_02347`
(numbers follow the compiled LaTeX output where Sections 4–8 share a per-section counter and
Section 3 previews restatable headline theorems):

### Headline Theorems and Corollary (Previewed in Section 3; Proved in Sections 5–8)

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2408_02347.*`) |
| :--- | :--- |
| Theorem 5.8 (`th:closeness-linearithmic`, L242/L410) | `closeness_linearithmic`, `binEquivTest`, `binEquivBudget` |
| Corollary 5.9 (`cor:interval-linear-tilde`, L248/L416) | `interval_linear_tilde`, `intervalEquivTest`, `intervalEquivBudget` |
| Theorem 6.1 (`th:lbnd-independence`, L254/L611) | `lbnd_independence`, `lbnd_independence_nonvacuous` |
| Theorem 7.5 (`th:closeness-omegas`, L260/L821) | `closeness_omegas`, `generalEquivTest`, `generalEquivBudget` |
| Theorem 8.4 (`th:ubnd-product`, L266/L877) | `ubnd_product`, `generalProductTest`, `generalProductBudget` |

### Core Definitions (Sections 4, 5, 7)

| Source Definition (`main.tex`) | Lean Declaration (`Papers.arxiv_2408_02347.*`) |
| :--- | :--- |
| Definition 4.1: Bernoulli distribution (L275) | `bernoulliPMF` |
| Definition 4.2: Statistical divergences `d_TV`, `D_KL` (L279) | `tvDist`, `klDivNat`, `klDiv` |
| Definition 4.3: Conditional distribution `μ\|_B` (L283) | `condDist` |
| Definition 4.4: Index-restricted distribution `μ\|_I` (L287) | `restrictDist`, `coordMarginal` |
| Definition 4.5: Binary subcube oracle (L296) | `BinSubcubeQuery`, `binSubcubeSpec`, `binSubcubeOracle` |
| Definition 4.6: Binary prefix oracle (L302) | `BinPrefixQuery`, `IsBinPrefixQuery`, `binPrefixSpec`, `binPrefixOracle` |
| Definition 4.7: Binary marginal subcube oracle (L306) | `BinMargSubcubeQuery`, `binMargSubcubeSpec`, `binMargSubcubeOracle` |
| Definition 4.8: Binary marginal prefix oracle (L310) | `BinMargPrefixQuery`, `binMargPrefixSpec`, `binMargPrefixOracle` |
| Definition 4.9: Interval oracle (L316) | `IntervalQuery`, `intervalSpec`, `intervalOracle` |
| Definition 4.10: `EQUIVALENCE` property (L322) | `EquivalenceProperty`, `tvDist_eq_sInf_add` |
| Definition 4.11: `PRODUCT` property (L326) | `productDist`, `IsProductDist`, `ProductProperty`, `marginalsProduct` |
| Definition 4.12: `ε`-test (L330) | `evalOracle`, `acceptProb`, `IsEpsTester`, `IsEquivTester` |
| Definition 5.1: Single-bit divergence (L342) | `SingleBitDivergence`, `singleBitTV`, `singleBitKL`, `singleBitChiSq` |
| Definition 5.2: Slice-wise divergence (L351) | `prefixCondBit`, `prefixCondBitProb`, `slicewiseDiv` |
| Definition 7.1: General subcube oracle (L801) | `SubcubeQuery`, `subcubeSpec`, `subcubeOracle` |
| Definition 7.2: General prefix oracle (L807) | `PrefixQuery`, `IsPrefixSubcubeQuery`, `prefixSpec`, `prefixOracle` |
| Definition 7.3: General marginal subcube oracle (L812) | `MargSubcubeQuery`, `margSubcubeSpec`, `margSubcubeOracle` |
| Definition 7.4: General marginal prefix oracle (L816) | `MargPrefixQuery`, `margPrefixSpec`, `margPrefixOracle` |

### Observations, Lemmas, and Appendix Algorithms (Sections 5–8 & Appendix A)

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2408_02347.*`) |
| :--- | :--- |
| Observation 5.3 (`obs:closeness-linearithmic-fd-completeness`, L365) | `slicewiseChiSq_self` |
| Lemma 5.4 (`lemma:closeness-linearithmic-fd-soundness`, L371) | `slicewiseChiSq_ge_tvDist_sq_div`, `slicewiseChiSq_ge_tvDist_sq_div_nat` |
| Lemma 5.5 (`lemma:single-bit-chi-square-test`, L378) | `single_bit_chi_square_test`, `singleBitChiSqTest` |
| Lemma 5.6 (`lemma:levin`, L385) | `levin_work_balance`, `levinProg`, `levinBudget` |
| Lemma 5.7 (`lemma:closeness-linearitmic-Delta-test`, L391) | `closeness_linearithmic_delta_test`, `slicewiseChiSqTest` |
| Lemma 5.10: Basic KL chain rule (L426) | `klDivNat_chain_rule`, `klDiv_chain_rule` |
| Lemma 5.11: Repeated KL chain rule (`lemma:chain-rule-dkl-01n`, L430) | `klDivNat_eq_slicewiseKLNat`, `klDiv_eq_slicewiseKL` |
| Lemma 5.12: Folklore KL bound (L440) | `singleBitKLNat_le_sq_div` |
| Lemma 5.13: KL bound for `aq` (`lemma:KL-bound-aq-q`, L443) | `singleBitKLNat_mul_le` |
| Lemma 5.14: Chi-square vs. KL (`lemma:chi-square-pseudolinear-with-dkl`, L450) | `singleBitChiSq_ge_kl_div_logb`, `singleBitChiSq_ge_klNat_div_log` |
| Lemma 5.15: Nice-distribution soundness (`lemma:closeness-linearithmic-fd-soundness-if-nice`, L478) | `slicewiseChiSq_ge_of_nice`, `slicewiseChiSq_ge_of_nice_nat` |
| Lemma 5.16: Chi-square helper 1 (`lemma:chi-square-helper-1`, L527) | `chiSquare_helper_1` |
| Lemma 5.17: Chi-square helper 2 (`lemma:chi-square-helper-2`, L557) | `chiSquare_helper_2` |
| Lemma 5.18: Chi-square helper 3 (`lemma:chi-square-helper-3`, L577) | `chiSquare_helper_3` |
| Lemma 6.2: Uniformity lower bound (`lemma:bayesnets-sqrt-lbnd-uniformity`, L616) | `bayesnets_sqrt_lbnd_uniformity`, `biasedProduct_sample_lower_bound` |
| Lemma 6.3: Hard family far from product (`lemma:sqrt-N-far-from-product`, L634) | `sqrt_n_far_from_product`, `hardProductDist` |
| Lemma 6.4: Unconditional sample lower bound (`lemma:lbnd-sqrt-N-hard`, L640) | `lbnd_sqrt_n_hard` |
| Lemma 6.5: Pair subcube simulation (`lemma:product-lbnd-sqrt-simulation-of-a-pair`, L651) | `product_lbnd_sqrt_simulation_of_a_pair`, `simPairSubcube` |
| Lemma 6.6: Central binomial tail (`lemma:binom-bound`, L690) | `binom_bound` |
| Lemma 6.7: Marginal bias to TV (`lemma:marginal-ratio-to-dtv`, L715) | `marginal_ratio_to_dtv` |
| Lemma 7.6: Binary form simulation (`lemma:simulation-of-binary-form`, L825) | `simulation_of_binary_form`, `binaryEncode`, `binaryForm` |
| Observation 8.1 (L861) | `obs_far_from_product_implies_far_from_marginals` |
| Observation 8.2 (`obs:simulation-of-marginal-of-binary-product`, L866) | `obs_simulation_of_marginal_of_binary_product` |
| Observation 8.3 (`obs:simulation-of-marginal-of-product`, L872) | `obs_simulation_of_marginal_of_product` |
| Appendix Algorithm 1 (`alg:levin`, L902) | `levinAlg1`, `levinAlg1Budget`, `levinAlg1_correct` |
| Appendix Algorithm 2 (`alg:chi-square-single`, L940) | `singleBitChiSqProg`, `singleBitChiSqTest`, `single_bit_chi_square_test` |
| Appendix Algorithm 3 (`alg:equivalence-linearithmic`, L971) | `binEquivAlg3`, `binEquivAlg3Budget`, `binEquivAlg3_correct` |
| Appendix Algorithm 4 (`alg:binary-productness-linearithmic`, L997) | `binProductAlg4`, `binProductAlg4Budget`, `binProductAlg4_correct` |

## Formalization Notes

During formalization of `arXiv:2408.02347`, three minor typographical discrepancies in intermediate
lemma statements were observed and resolved without affecting any headline theorem:

1. **Basic KL chain rule expectation distribution (Lemma 5.10, `main.tex:427`, `arXiv:2408.02347`)**:
   The displayed basic chain rule writes the conditional expectation over `x ~ X(τ)` instead of
   `x ~ X(μ)`. The theorem `Papers.arxiv_2408_02347.basic_chain_rule_literal_counterexample`
   (`Divergences.lean`) constructs a concrete 2-point example over `Bool × Bool` where the literal
   `x ~ X(τ)` formula fails, while `Papers.arxiv_2408_02347.klDivNat_chain_rule` and
   `Papers.arxiv_2408_02347.klDiv_chain_rule` establish the standard identity with `x ~ X(μ)`
   and recover the repeated chain rule (Lemma 5.11, `lemma:chain-rule-dkl-01n`) verbatim.
2. **Logarithm base in folklore KL upper bounds (Lemmas 5.12–5.13, `main.tex:440, 443`, `arXiv:2408.02347`)**:
   The inequalities `KL(p, q) ≤ (p - q)² / (q (1 - q))` and `KL(aq, q) ≤ (a - 1)² q / (1 - q)`
   hold verbatim for the natural logarithm (`klDivNat` / `singleBitKLNat_le_sq_div`,
   `singleBitKLNat_mul_le`), whereas with base-2 logarithms they require the factor `1 / ln 2`.
   `Papers.arxiv_2408_02347.singleBitKL_base2_literal_counterexample` (`Divergences.lean`)
   verifies the base-2 counterexample at `p = 1/1000`, `q = 1/4`. Downstream Lemma 5.14
   (`singleBitChiSq_ge_kl_div_logb`) and Lemma 5.4 (`slicewiseChiSq_ge_tvDist_sq_div`) hold
   verbatim for both base-2 and natural logarithms (since `log₂(x) / log₂(y) = ln(x) / ln(y)`).
3. **Omitted sample-count factor `N` in displayed Chernoff bounds (Lemmas 5.16–5.17, `main.tex:530, 560`, `arXiv:2408.02347`)**:
   The statements of `lemma:chi-square-helper-1` and `lemma:chi-square-helper-2` print
   `exp(-(1/12) χ²(p, q))` and `exp(-(1/8) χ²(p, q))` without the sample count `N` in the exponent,
   whereas the proofs (`main.tex:541, 551, 571`) and `lemma:chi-square-helper-3` (Lemma 5.18, `main.tex:578`)
   carry the factor `N`. `Papers.arxiv_2408_02347.chiSquare_helper_literal_counterexample`
   (`SingleBitTest.lean`) refutes the literal `N`-free statements at `N = 0, p = 0, q = 1/2`, and
   `chiSquare_helper_1` / `chiSquare_helper_2` prove the intended `N`-scaled bounds.
