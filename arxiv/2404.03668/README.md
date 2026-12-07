# Formalization of *A Note on the Ideals $E^a$ Which Are Discrete* (`arXiv:2404.03668v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of H. Khabaoui, K. El Fahri, and J. H'michane, *"A note on the ideals $E^a$ which are discrete"* (`arXiv:2404.03668v1`). All definitions, supporting operator-theoretic results, and both main theorems (`Theorem 1.1` and `Theorem 1.2`) in `main.tex` are proved without `sorry` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: H. Khabaoui, K. El Fahri, and J. H'michane, *"A note on the ideals $E^a$ which are discrete"*, `arXiv:2404.03668v1` (`main.tex`).

## Source & Attribution

- **Title**: *A Note on the Ideals E^a Which Are Discrete*
- **Author(s)**: H. Khabaoui, K. El Fahri, J. H'michane
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2404.03668 (`arXiv:2404.03668v1`); arXiv math.FA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled results formalized**: 100% of compiled theorems in `main.tex` — Theorem 1.1 and Theorem 1.2 — together with full proofs of every cited operator-theoretic prerequisite from Meyer–Nieberg (Theorem 2.4.2, Proposition 3.7.23), Wickstead (1996), Aqzzouz–Nouira–Zraoula (Theorem 2.10), and Khabaoui et al. (Theorem 3.5 and Corollary 3.1).
- **Formalization notes**: None (see `## Formalization Notes`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2404_03668.lean` | Root umbrella re-exporting all submodules. |
| `Papers/arxiv_2404_03668/Defs.lean` | `IsLwccOp`, `IsAMCompactOp`, order-interval approximation of bounded `Lwc`-sets, Theorem 3.5 of [Khabaoui 2023] (`isLwccOp_iff_isAMCompactOp_restrict_orderContinuousPart`, `isLwccOp_iff_isAMCompactOp_of_hasOrderContinuousNorm`), and Corollary 3.1 of [Khabaoui 2023] (`isCompact_Icc_of_isAtomic_of_hasOrderContinuousNorm`, `tendsto_norm_of_isLwcSet_of_weakNull_of_isAtomic_orderContinuousPart`, `isLwcSet_and_weakNull_abs_of_isAtomic_orderContinuousPart`, `isLwccOp_of_isAtomic_orderContinuousPart`). |
| `Papers/arxiv_2404_03668/AMCompactDominated.lean` | `isLwccOp_of_isAMCompactOp`, Meyer–Nieberg Proposition 3.7.23 (`isAMCompactOp_of_isRegularOp_of_isAMCompactOp_dualMap`), and Aqzzouz–Nouira–Zraoula Theorem 2.10 (`isAMCompactOp_of_nonneg_of_le_of_hasOrderContinuousNorm`). |
| `Papers/arxiv_2404_03668/WicksteadConstruction.lean` | Meyer–Nieberg Theorem 2.4.2 (`exists_disjoint_norm_one_le_of_not_hasOrderContinuousNorm`), Wickstead's Rademacher dyadic tree construction on non-discrete $E^a$ (`exists_lwc_weakNull_and_weakStar_of_not_isAtomic_orderContinuousPart`), and the $c_0$-factorization operators `wicksteadC0Op`, `disjointSeriesC0Op`, regularity/domination (`wicksteadComposite_bounds_and_isRegularOp`), Schur/Dunford–Pettis dual factorization (`isDunfordPettis_and_isLwccOp_dualMap_wicksteadComposite`), and failure of `Lwcc` (`not_isLwccOp_wicksteadComposite`). |
| `Papers/arxiv_2404_03668/MainResults.lean` | Theorem 1.1 (`theorem_1_1_duarecip`), Theorem 1.2 (`theorem_1_2_Ae`), order-continuity of `OrderedDual C₀(ℕ, ℝ)` (`hasOrderContinuousNorm_orderedDual_c0_nat`), and infinite-dimensional non-vacuity instantiations (`nonvacuous_theorem_1_1_c0_nat`, `nonvacuous_theorem_1_2_c0_nat`). |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_2404_03668`) |
|:--- |:--- |
| Theorem 1.1 (`\label{duarecip}`, `main.tex:51-61`) | `Papers.arxiv_2404_03668.theorem_1_1_duarecip` |
| Theorem 1.2 (`\label{Ae}`, `main.tex:96-106`) | `Papers.arxiv_2404_03668.theorem_1_2_Ae` |
