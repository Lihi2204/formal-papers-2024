# Formalization of `arXiv:2404.13989`: *Three Simple Reduction Formulas for the Denumerant Functions*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Feihu Liu, Guoce Xin, and Chen Zhang, *Three Simple Reduction Formulas for the Denumerant Functions* (`arXiv:2404.13989v2`, April 22, 2024; DOI [`10.1007/s11139-024-00955-x`](https://doi.org/10.1007/s11139-024-00955-x)).

All compiled definitions, lemmas, propositions, theorems, and corollaries in `main.tex` (`arXiv:2404.13989v2`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero extra axioms.

## Source & Attribution

- **Title**: *Three Simple Reduction Formulas for the Denumerant Functions*
- **Author(s)**: Feihu Liu, Guoce Xin, Chen Zhang
- **Copyright**: Copyright © 2024 Feihu Liu, Guoce Xin, Chen Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.13989 (`arXiv:2404.13989v2`); DOI: https://doi.org/10.1007/s11139-024-00955-x
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Supporting Reusable Library Modules (`PaperLib`)

- `PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius`: canonical Sylvester denumerant `Nat.denumerant` and formal generating series `Nat.denumerantSeries`.
- `PaperLib.NumberTheory.Denumerant.Basic`: `Nat.linearDenumerant` and the constant-weight weak-composition evaluation (`Nat.linearDenumerant_const_one`).
- `PaperLib.NumberTheory.Denumerant.Residue`: bridges between `Nat.denumerant`, `Nat.linearDenumerant`, and `Finset.weightedFinsuppAntidiag`, weak-composition evaluation (`Nat.denumerant_const_one`), deletion recurrences, Laurent series constant-term and residue extraction, and the complex analytic residue representation at $z = 0$.
- `PaperLib.NumberTheory.BernoulliPolynomial.BernoulliBarnes`: multivariable Bernoulli–Barnes generating power series `PowerSeries.bernoulliBarnesSeries` (bridged to `PowerSeries.norlundBernoulliSeries`), formal logarithm identities (`PowerSeries.logOf_bernoulliPowerSeries` derived via `PowerSeries.dividedExp`), Bernoulli–Barnes polynomials `Polynomial.bernoulliBarnes` (bridged to `Polynomial.weightedNorlundBernoulli`) with algebraic/differential/low-degree identities, and the complex analytic kernel `Bernoulli.bernoulliBarnesGenKernel`.

### Paper Modules (`Papers.arxiv_2404_13989`)

- [Papers/arxiv_2404_13989.lean](Papers/arxiv_2404_13989/): umbrella module re-exporting all paper modules.
- [ResidueLemmas.lean](Papers/arxiv_2404_13989/ResidueLemmas.lean): constant-term and residue representations of `Nat.denumerant` (Eq. (1)), holomorphic change of variables for residues (Lemma 2.1), zero-vs-nonzero pole residue identity (Lemma 2.2), root-of-unity factorization and vanishing of residues at $\zeta \ne 1$, the $\lambda = e^s$ evaluation in terms of Bernoulli–Barnes polynomials (Eq. (3)), and residue-at-infinity vanishing (Eq. (4)).
- [MainTheorems.lean](Papers/arxiv_2404_13989/MainTheorems.lean): Theorem 1.1 (`mainThm1`), Theorem 1.2 (`mainThm2`), and Theorem 1.3 (`mainThm3`).
- [RecursiveFormula.lean](Papers/arxiv_2404_13989/RecursiveFormula.lean): Section 3 power-sum formal logarithm (`recLogSeries`), recursive ODE coefficients (`recCoeff`), and Theorem 3.1 (`recursiveFormula`).
- [Corollaries.lean](Papers/arxiv_2404_13989/Corollaries.lean): Corollary 2.3 (`corr23_two`, `corr23_three`), Corollary 2.4 (`corr45_four`, `corr45_five`), Corollaries 4.1–4.3 for $k = 2, 3, 4, 5$ (`cor_sertoz_two`, `cor_sertozOzluk_three`, `cor_sec4_four`, `cor_sec4_five`), Corollary 5.1 (`corr51`), Brown–Chou–Shiue specializations (`brownChouShiue_sum`, `brownChouShiue_sum_add_one`, `brownChouShiue_sum_add_one_of_two_le`), and intended-domain non-vacuity witnesses on `{2, 3, 5}`, `{2, 3, 5, 7}`, and `{2, 3, 5, 7, 11}`.

## Summary of Formalized Results

| Paper Item | Lean Declaration (`Papers.arxiv_2404_13989.*`) |
| :--- | :--- |
| Theorem 1.1 | `mainThm1` (generalized to arbitrary `r : ℕ`) |
| Theorem 1.2 | `mainThm2` |
| Theorem 1.3 | `mainThm3` |
| Eq. (1) | `ctDenumerant_ct`, `ctDenumerant_laurent`, `ctDenumerant_residue` |
| Lemma 2.1 | `lemma_resMeromor` |
| Lemma 2.2 | `lemma_resNonegit` |
| Eq. (3) | `neg_residue_one_eq_bernoulliBarnes_sum` |
| Corollary 2.3 | `corr23_two`, `corr23_three` |
| Corollary 2.4 | `corr45_four`, `corr45_five` |
| Theorem 3.1 | `recLogSeries`, `recCoeff`, `recursiveFormula` |
| Corollaries 4.1–4.3 ($k = 2, 3, 4, 5$) | `cor_sertoz_two`, `cor_sertozOzluk_three`, `cor_sec4_four`, `cor_sec4_five` |
| Eq. (4) | `residueAtInfty_div_prod_one_sub_eq_zero` |
| Corollary 5.1 | `corr51` |
| Section 5 Brown–Chou–Shiue formulas | `brownChouShiue_sum`, `brownChouShiue_sum_add_one`, `brownChouShiue_sum_add_one_of_two_le` |

## Formalization Notes

All compiled mathematical statements in `main.tex` (`arXiv:2404.13989v2`, April 22, 2024) are formalized faithfully under standard Lean axioms. Routine tacit standing conditions from the source proofs—namely pairwise distinct nonzero poles $\xi_i$ in Lemma 2.2, distinctness of the elements of the set $A = \{a_1, \dots, a_k\}$ in Theorem 1.2 and Corollaries 4.2–4.3 for $k \ge 3$, and $k \ge 2$ in Theorem 3.1 (the Section 3 recursive formula involving $f_{k - 2}$)—are stated explicitly in the corresponding Lean signatures.
