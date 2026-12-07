# On a Conjecture by Hayashi on Finite Connected Quandles (`arXiv:2405.11660`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of **António Lages and Pedro Lopes**, *"On a Conjecture by Hayashi on Finite Connected Quandles"*, `arXiv:2405.11660` (published in *Ars Mathematica Contemporanea*, DOI `10.26493/1855-3974.3529.4e5`), proving that Hayashi's Conjecture holds for every finite connected quandle whose cycle-length profile has length `c ∈ {3, 4, 5}` (and unconditionally for all `c ≤ 5`).

## Source & Attribution

- **Title**: *On a Conjecture by Hayashi on Finite Connected Quandles*
- **Author(s)**: António Lages, Pedro Lopes
- **Copyright**: Copyright © 2024 António Lages, Pedro Lopes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11660 (`arXiv:2405.11660v2`); DOI: https://doi.org/10.26493/1855-3974.3529.4e5; *Ars Mathematica Contemporanea*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Open conjecture predicate (not a kernel axiom):** `Papers.arxiv_2405_11660.HayashiConjectureProp` is defined via the canonical `Prop` predicate `Quandle.HayashiConjecture` in [`PaperLib/Algebra/Quandle/CycleStructure.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Quandle/CycleStructure.lean), bridged to list-ordered profile divisibility (`Quandle.IsHayashi`) via `Quandle.hayashiConjecture_iff_forall_isHayashi` in [`PaperLib/Algebra/Quandle/CycleProfile.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Quandle/CycleProfile.lean).

## Scope & Module Overview

This package formalizes all definitions, lemmas, propositions, theorems, corollaries, and concrete quandle examples in Sections 1–4 of `hayashi-AMC-rev2.tex`:

- [`Papers.arxiv_2405_11660.Basic`](Papers/arxiv_2405_11660/Basic.lean):
  - Right-quandle multiplication `rightOp`, `quandleEquivRightOps` (Definition 1.1), right/left translations `rightTranslation`, `leftTranslation`, `rightMulGroup`, connectedness invariance of right-translation cycle lengths and left-translation injectivity patterns (Lemma 1.1), permutation-tuple equivalence `equivRightTranslations` (Theorem 1.1), strict-profile Latin criterion `isLatin_of_strictMono_profile` (Theorem 1.2), and `HayashiConjectureProp` (Conjecture 1.1).
  - Rehman's subquandle generation lemma `rehman_compl_rightFold_eq_univ` (Lemma 2.1), union dichotomy `rehman_eq_top_or_eq_top_of_union` (Lemma 2.2), fixed-point subquandles `zpowFixedPointsSubquandle` (Lemma 2.3), generalized LCM divisibility obstruction `lcm_dvd_or_dvd_of_union_eq` / `listLcm_dvd_or_dvd_of_union_eq` (Theorem 2.1), and quasi-Hayashi corollary `lcm_not_dvd_max_dvd_or_dvd` (Corollary 2.1).
- [`Papers.arxiv_2405_11660.CycleDecomposition`](Papers/arxiv_2405_11660/CycleDecomposition.lean):
  - Cumulative profile sums and cycle blocks `cumLen`, `blockStart`, `blockEnd`, `cycleBlock`, `CycleDecomposition`, `exists_cycleDecomposition`, `CycleDecomposition.cycleSet`, `CycleDecomposition.cycleUnion`, `CycleDecomposition.cycleElem` (Definition 2.2).
  - Five right-translation conjugation and commutation identities `CycleDecomposition.perm_one` through `CycleDecomposition.perm_five` (Theorem 2.2).
  - Divisibility constraints on pairwise cycle products `CycleDecomposition.dvd_lcm_of_mem_cycleSet` (Proposition 2.1), `CycleDecomposition.prodSet_subset_cycleUnion_dvd_lcm` (Corollary 2.2), `CycleDecomposition.prodSet_subset_cycleUnion_not_dvd` (Corollary 2.3), `CycleDecomposition.prodSet_subset_cycleUnion_of_isLatin` (Corollary 2.4), singleton-row fiber counts `CycleDecomposition.prodSet_subset_singleton_cycleSet` (Corollary 2.5), and `CycleDecomposition.IsCycleQuandleTable`.
- [`Papers.arxiv_2405_11660.TwoEqualLengths`](Papers/arxiv_2405_11660/TwoEqualLengths.lean):
  - Injectivity-pattern bound `maxInjectivityPattern_le_two_of_twoEqual` and `getLast_injectivityPattern_le_two_of_twoEqual` (Proposition 2.2) and nonexistence of length-5 profiles with two equal nontrivial lengths and pairwise non-divisibility `no_quandle_profile_length_five_with_twoEqual` (Corollary 2.6).
- [`Papers.arxiv_2405_11660.CaseSummaryAndSmall`](Papers/arxiv_2405_11660/CaseSummaryAndSmall.lean):
  - Trivial-profile connectedness obstruction, reduction of `≤ 2` strict-increase cases (`summary_small_lt_cases`), reduction of three distinct nontrivial lengths (`isHayashi_of_three_nontrivial_lengths_not_all_nondiv`, Lemma 3.1), Hayashi's conjecture for `c = 3` (`isHayashi_of_profile_length_three`, Proposition 3.1), and Hayashi's conjecture for `c = 4` (`isHayashi_of_profile_length_four`, Proposition 3.2).
  - The explicit `9`-element quandle `Q_{9,4}` (Table 1, profile `[1, 2, 6]`), product sets (`q94_prodSet_two_one`, `q94_prodSet_one_zero`), and Example 2.1's cycle quandle table witness (`q94CycleDecomp`, `q94Table2`, `q94Table2_isCycleQuandleTable`, Table 2).
- [`Papers.arxiv_2405_11660.CaseFiveProof`](Papers/arxiv_2405_11660/CaseFiveProof.lean):
  - Proof of `Case 1` (`1 = ℓ₁ = ℓ₂ < ℓ₃ < ℓ₄ < ℓ₅`: `case1_cycleQuandleTable`, `case1_table_clash`, `isHayashi_of_profile_length_five_case1`; Lemma 3.2, Claim 3.1, Claim 3.2), `Case 5` (`1 = ℓ₁ < ℓ₂ < ℓ₃ < ℓ₄ < ℓ₅`: `case5_subcase_one_false`, `case5_subcase_two_false`, `case5_subcase_three_table`, `case5_subcase_three_false`, `isHayashi_of_profile_length_five_case5`; Lemma 3.3), Hayashi's conjecture for `c = 5` (`isHayashi_of_profile_length_five`, Proposition 3.3), Main Theorem `hayashi_of_profile_length_in` for `c ∈ {3, 4, 5}` and `hayashi_of_profile_length_le_five` for `c ≤ 5` (Theorem 1.3), and concrete finite connected quandle witnesses (`dihedralThree_*`, `dihedralFive_*`, `affineOrder12_*` with order `12` and profile `[1, 2, 3, 6]`, and `affineOrder15_*` with order `15` and profile `[1, 2, 4, 4, 4]`, matching the invariants of `Q_{12,4}` and `Q_{15,3}`).
- [`Papers.arxiv_2405_11660`](Papers/arxiv_2405_11660/):
  - Root package umbrella re-exporting all five modules.

### Upstream `PaperLib` Modules Added

- [`PaperLib.Algebra.Quandle.CycleProfile`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Quandle/CycleProfile.lean): Right/left translations, permutation cycle lengths and injectivity patterns, connected quandle profiles, equivalence between `Quandle.IsHayashi` and `Quandle.HayashiConjecture`, and the Lages–Lopes–Vojtěchovský strict-profile Latin theorem.
- [`PaperLib.Algebra.Quandle.Obstructions`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Quandle/Obstructions.lean): Fixed-point subracks, Rehman's subquandle generation and LCM divisibility obstructions, and the Lages–Lopes `(1, 1, ℓ)` (`ℓ = 4`) length constraint.

## Formalization Notes

None.
