# Agnostic Tomography of Stabilizer Product States (`arXiv:2404.03813`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Agnostic Tomography of Stabilizer Product States*
- **Author(s)**: Sabee Grewal, Vishnu Iyer, William Kretschmer, Daniel Liang
- **Copyright**: Copyright © 2024 Sabee Grewal, Vishnu Iyer, William Kretschmer, Daniel Liang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03813 (`arXiv:2404.03813`); DOI: https://doi.org/10.22331/q-2026-03-13-2027
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes every compiled definition, fact, lemma, algorithm, theorem, corollary, and complexity bound of *Agnostic Tomography of Stabilizer Product States* (`arXiv:2404.03813`, `main.tex`) in Lean 4 under `namespace Papers.arxiv_2404_03813`. All results—including the tight Massart (1990) Dvoretzky–Kiefer–Wolfowitz inequality (Fact 2.2) and the Kaas–Buhrman (1980) binomial median theorem used in Lemma 3.4—are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorem axioms.

## Module Structure

- `Papers/arxiv_2404_03813/PauliWeyl.lean` — Single-qubit and `n`-qubit Pauli/Weyl operators, symplectic inner product, local commutation `[[P, Q]]`, local span `⟨⟨S⟩⟩`, and stabilizer product group extensions (Sections 2.2, 2.4, Appendix A.1).
- `Papers/arxiv_2404_03813/BinomialMedian.lean` — Elementary proof of the Kaas–Buhrman binomial median inequality (`Pr[Bin(m, p) ≥ ⌊m p⌋] ≥ 1/2`, cited in Section 3.1).
- `Papers/arxiv_2404_03813/DKW.lean` — Elementary discrete reverse-martingale proof of the tight DKW–Massart inequality (Fact 2.2) and categorical `ℓ_∞` estimation (Lemma 2.3).
- `Papers/arxiv_2404_03813/Probability.lean` — Binary entropy in bits `H(p)` and the multiplicative Chernoff lower tail (Fact 2.1).
- `Papers/arxiv_2404_03813/Stabilizer.lean` — Stabilizer states, the 6 single-qubit stabilizer states, `n`-qubit stabilizer product states `StabProd_n`, stabilizer product fidelity, projective `S`-basis POVMs, and the signed stabilizer expansion (Section 2.3).
- `Papers/arxiv_2404_03813/BellDifference.lean` — Pure- and mixed-state Pauli/Weyl distributions, 4-copy projective Bell difference POVM, pure/mixed agreement, and Lemmas 3.1, 3.2, A.1, A.2, A.3.
- `Papers/arxiv_2404_03813/Algorithm.lean` — Agnostic tomography (Definition 1.1), Lemma 3.3, Algorithm 1 (`stabilizerProductAlg`), Lemma 3.4, Theorem 3.5, Corollary A.4, and unpromised proper agnostic tomography.
- `Papers/arxiv_2404_03813/Complexity.lean` — Section 3.2 time and sample complexity bounds, Theorem 1.2 (`main_theorem`), the 2-qubit GHZ example (`main.tex:280`), and joint non-vacuity witnesses on a strictly mixed noisy GHZ state.

## Formalized Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2404_03813.*`) |
| :--- | :--- |
| Definition 1.1 (`main.tex:255-262`) | `IsAgnosticTomography`, `IsProperAgnosticTomography` |
| GHZ example (`main.tex:280`) | `ghz2`, `ghz2_reduced_qubit0`, `stabProdFidelityPure_ghz2` |
| Theorem 1.2 (`thm:main_informal`, `main.tex:303-315`) | `main_theorem`, `witness_main_theorem` |
| Fact 2.1 (`fact:chernoff`, `main.tex:399-404`) | `chernoff_lower_tail` |
| Fact 2.2 (`fact:dkw`, `main.tex:416-422`) | `dkw_inequality` |
| Lemma 2.3 (`lem:infinity_estimation`, `main.tex:426-440`) | `infinity_estimation`, `infinity_estimation_fintype` |
| Sections 2.2–2.4 (`main.tex:443-558`) | `weylOp`, `IsStabilizerState`, `stabProdState`, `stabProdBasisPOVM`, `localSpan`, `card_localSpan`, `extensionsOfLocalSpan`, `card_extensionsOfLocalSpan` |
| Algorithm 1 (`alg:fidelity-estimation`, `main.tex:563-616`) | `AlgParams`, `algParams`, `candidateGroupsFromBatch`, `allCandidateGroups`, `stabilizerProductAlg` |
| Lemma 3.1 (`fact:q-psi-trivial-upper`, `main.tex:623-633`) | `bellDiffDistPure_le_inv_two_pow` |
| Lemma 3.2 (`lem:fidelity_q`, `main.tex:637-661`) | `sum_bellDiffDistPure_stab_ge` |
| Lemma 3.3 (`lem:sampling_conditional`, `main.tex:665-705`) | `sampling_conditional_of_bounds`, `sampling_conditional`, `sampling_conditional_mixed` |
| Kaas–Buhrman median bound (`main.tex:740`) | `binomial_ge_floor_mean_ge_half`, `iid_count_ge_floor_ge_half` |
| Lemma 3.4 (`lem:inner_succeeds_1/4`, `main.tex:734-745`) | `inner_succeeds_quarter_of_bounds`, `inner_succeeds_quarter`, `inner_succeeds_quarter_mixed` |
| Theorem 3.5 (`thm:alg-correctness`, `main.tex:749-786`) | `alg_correctness_pure`, `isProperAgnosticTomography_stabilizerProductAlg` |
| Section 3.2 Time Complexity (`main.tex:788-836`) | `algGroupBudget`, `algSampleComplexity`, `algRuntime`, `choose_mClique_k_le`, `algGroupBudget_quasipoly`, `runtime_quasipoly_with_promise`, `runtime_quasipoly_bounded_tau` |
| Lemma A.1 (`fact:sum-of-p-mixed`, `main.tex:915-935`) | `sum_pauliDistMixed_eq_purity` |
| Lemma A.2 (`fact:q-pho-trivial-upper-mixed`, `main.tex:952-969`) | `bellDiffDistMixed_le_purity_div` |
| Lemma A.3 (`lem:fidelity_q_mixed`, `main.tex:978-1025`) | `sum_bellDiffDistMixed_stab_ge` |
| Corollary A.4 (`main.tex:1029-1035`) | `alg_correctness_mixed`, `witness_alg_correctness_mixed` |

## Formalization Notes

- **Pure-state normalization in `IsAgnosticTomography` (`Papers/arxiv_2404_03813/Algorithm.lean`)**: Consistent with Definition 1.1 (`main.tex:255-262`), `IsAgnosticTomography` requires the output vector `decode d` in the success event to have unit norm (`‖decode d‖ = 1`), preventing unnormalized vectors from inflating `⟨decode d|ρ|decode d⟩`.
- **Boundary hypotheses in `main_theorem` (`Papers/arxiv_2404_03813/Complexity.lean`)**: `main_theorem` states the asymptotic runtime bound `n^{C (1 + log(1/ε))} (log(1/δ))^2` for `n ≥ 2` and `0 < δ ≤ 1/2` to avoid `1^x = 1` and `log(1) = 0` degeneracies, while unpromised proper agnostic tomography correctness (`isProperAgnosticTomography_stabilizerProductAlg`) holds for all `n ≥ 1` and `0 < δ < 1`.
- **Symbolic resource model (`Papers/arxiv_2404_03813/Complexity.lean`)**: Sample and time complexity bounds (`algSampleComplexity`, `algRuntime`) formalize the Section 3.2 resource formulas (`main.tex:791-807`), including the `4 m_outer m_clique` Bell-sampling cost and `O(n k^2)` clique-checking overhead alongside `S`-basis estimation.
