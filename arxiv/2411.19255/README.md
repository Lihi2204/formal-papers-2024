# Moderate, Large and Super Large Deviations Principles for Poisson Process with Uniform Catastrophes (`arXiv:2411.19255`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of A. Logachov, O. Logachova, and A. Yambartsev, *Moderate, large and super large deviations principles for Poisson process with uniform catastrophes* (`arXiv:2411.19255`, *Communications in Mathematics*, Volume 33 (2025), Issue 1, `cimart.tex`).

## Scope & Verification

All compiled definitions, intermediate constructions, auxiliary lemmas, coupling theorems, and main theorems (Theorems 2.4–2.7, Lemmas 4.1–4.4, and Corollary 4.5) are formalized and proved in `namespace Papers.arxiv_2411_19255` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms. The process carrier `UniformCatastropheModel` is instantiated on a concrete product probability space (`canonicalCatastropheModel`, built on `TauCeti.Probability` exponential renewal processes and `Measure.infinitePi`), and all three deviation principles are stated both in the paper's `SatisfiesLDP` formulation and via canonical `TauCeti.Probability.HasLDP` and `TauCeti.Probability.IsGoodRateFunction`.

## Module Map

| Module | Contents | Source (`cimart.tex`) |
| --- | --- | --- |
| `Papers/arxiv_2411_19255/Defs.lean` | Embedded Markov chain transitions (`catastropheTransitionProb`), pathwise regular-and-catastrophe trajectory representation (`xiFrom`, `xi`, `xiScaled`), `UniformCatastropheModel`, and measurability | Lines 48–71, 299–310, 813 |
| `Papers/arxiv_2411_19255/RegimesAndRates.lean` | Definitions 2.1–2.3 (`SatisfiesLLDP`, `IsExpTight`, `SatisfiesLDP`), `TauCeti.Probability.HasLDP` equivalences, scaling regimes (\ref{1.2})–(\ref{15.11.2024-1}), and rate functions (`linearRate`, `moderateRate`, `superRate`, `poissonIncrementRate`) | Lines 110–152, 167–235, 251–285, 800–805 |
| `Papers/arxiv_2411_19255/ModelConstruction.lean` | Product-space construction `(CatastropheOmega, catastropheMeasure)`, `canonicalCatastropheModel`, and `exists_uniformCatastropheModel` | Lines 48–71, 299–310 |
| `Papers/arxiv_2411_19255/RateAndLDP.lean` | `LLDP + ET ⇒ LDP`, tail-to-LDP master theorem for nonnegative families, rate-function goodness and variational bounds, and Lemma 4.3 | Lines 160–164, 619–623, 670–708, 760, 796–811 |
| `Papers/arxiv_2411_19255/Auxiliary.lean` | Lemma 4.1, companion upper-tail Poisson Chernoff bound, Lemma 4.2, and single-step coupling jump estimates | Lines 379–386, 457–460, 545–553, 767–794, 826–902 |
| `Papers/arxiv_2411_19255/Coupling.lean` | Coupled processes `tildeXi` and `hatXi`, finite-dimensional distributional equality, Lemma 4.4, and Corollary 4.5 | Lines 815–948 |
| `Papers/arxiv_2411_19255/CatastropheBlock.lean` | History-measurable factorization, catastrophe-block probability bounds (`prob_catastrophe_block_le`, `prob_stay_above_block_le`), and shared Poisson tail bounds | Lines 378–563, 662–680 |
| `Papers/arxiv_2411_19255/LinearAndSuperlinear.lean` | Theorem 2.4 (`\label{t2.1}`, LLN), Theorem 2.5 (`\label{t1.1}`, linear LDP), and Theorem 2.7 (`\label{t2.3}`, superlinear SLDP) | Lines 238–260, 275–293, 709–760 |
| `Papers/arxiv_2411_19255/ModerateDeviations.lean` | Section 3.2 `P_1` and `P_2` upper bounds, lower bound, Theorem 2.6 (`\label{t2.2}`, sublinear MDP), and non-vacuity witnesses across all three regimes | Lines 261–273, 295–708 |
| `Papers/arxiv_2411_19255.lean` | Public umbrella exporting all nine modules | — |

## Main Results Correspondence

| Paper Result | Lean Declaration (`Papers.arxiv_2411_19255.*`) |
| --- | --- |
| Definition 2.1 (LLDP) | `SatisfiesLLDP` |
| Definition 2.2 (Exponential Tightness) | `IsExpTight`, `isExpTight_iff_isExponentiallyTight` |
| Definition 2.3 (LDP) | `SatisfiesLDP`, `satisfiesLDP_iff_hasLDP` |
| `LLDP and ET ⇒ LDP` | `satisfiesLDP_of_satisfiesLLDP_of_isExpTight` |
| Theorem 2.4 (`\label{t2.1}`, LLN) | `theorem_2_1_lln_ae`, `theorem_2_1_lln`, `theorem_2_1_lln_limUnder` |
| Theorem 2.5 (`\label{t1.1}`, Linear LDP) | `theorem_1_1_linear_ldp`, `theorem_1_1_linear_hasLDP` |
| Theorem 2.6 (`\label{t2.2}`, Sublinear MDP) | `theorem_2_2_moderate_ldp`, `theorem_2_2_moderate_hasLDP` |
| Theorem 2.7 (`\label{t2.3}`, Superlinear SLDP) | `theorem_2_3_superlinear_ldp`, `theorem_2_3_superlinear_hasLDP` |
| Lemma 4.1 | `lemma_5_4_poisson_lower_tail`, `lemma_5_4_poisson_lower_tail_ennreal` |
| Lemma 4.2 | `lemma_5_2_uniform_catastrophe_sum_le` |
| Lemma 4.3 | `lemma_5_3_poisson_increment_ldp`, `lemma_5_3_poisson_increment_hasLDP` |
| Lemma 4.4 | `lemma_5_1_coupling` |
| Corollary 4.5 | `corollary_1_tail_shift_gt`, `corollary_1_tail_shift_ge` |

## Source & Attribution

- **Title**: *Moderate, large and super large deviations principles for Poisson process with uniform catastrophes*
- **Author(s)**: A. Logachov, O. Logachova, A. Yambartsev
- **Copyright**: Copyright © 2025 A. Logachov, O. Logachova, A. Yambartsev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19255 (`arXiv:2411.19255v3`); DOI: https://doi.org/10.46298/cm.14900; Communications in Mathematics, Volume 33 (2025), Issue 1 (April 10, 2025) cm:14900
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
