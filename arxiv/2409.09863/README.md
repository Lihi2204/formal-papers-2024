# Formalization of *Elated Numbers* (`arXiv:2409.09863`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Elated Numbers*
- **Author(s)**: N. Bradley Fox, Nathan H. Fox, Helen G. Grundman, Rachel Lynn, Changningphaabi Namoijam, Mary Vanderschoot
- **Copyright**: Copyright © 2024 N. Bradley Fox, Nathan H. Fox, Helen G. Grundman, Rachel Lynn, Changningphaabi Namoijam, Mary Vanderschoot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09863 (`arXiv:2409.09863v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical results in *Elated Numbers* (`arXiv:2409.09863`), placed in `namespace Papers.arxiv_2409_09863` and exported through `Papers/arxiv_2409_09863.lean`.

All theorems, lemmas, corollaries, remarks, and Tables 1–5 from Sections 1–5 of the paper are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 6 of the paper lists open problems without claimed theorems.

## Module Map

| Module | Paper Content | Key Declarations |
| --- | --- | --- |
| `Defs.lean` | Section 1 definitions, examples ($21$, $46$), Lemmas 1–3 | `S₂`, `E₂`, `IsHappy`, `IsElated`, `elatedCycles`, `IsElatedHeight`, `IsBasic`, `IsFullyBasic`, `minPreimage`, `DigitEquiv`, `S₂_mul_pow_add`, `E₂_mul_pow_add`, `E₂_modEq_two_of_odd_leadingDigit`, `E₂_modEq_zero_of_even_leadingDigit`, `IsElated.odd_and_odd_leadingDigit`, `isElated_21`, `not_isElated_46` |
| `Cycles.lean` | Section 2: Lemma 4, Theorem 5, Table 1 | `E₂_lt_self`, `exists_iterate_E₂_mem_elatedCycles`, `elatedCycles_finite`, `isElated_two`, `elatedCycles_two`..`elatedCycles_ten`, `table1_cycles` |
| `Sequences.lean` | Section 3: Theorem 6, Lemma 7, Theorems 8–9, Corollary 10 | `isGoodSet_iff`, `Egood_explicit`, `exists_d_consecutive_elatedAttracted`, `exists_d_consecutive_isElated`, `exists_consecutive_elatedAttracted_of_even`, `exists_consecutive_not_isElated` |
| `Heights.lean` | Section 4: minimal heights, Theorems 11–13, Corollaries 14–15, Theorem 16, Corollary 17 | `minElated`, `minHappy`, `minElated_two_succ`, `minElated_three_succ`, `nonTopCount_lt_two_mul`, `minHappy_nonTopCount_lt`, `minElated_nonLeadingNonTopCount_lt`, `aStar`, `cBase`, `minPreimage_eq_append`, `minPreimagePrefix_periodic` |
| `Table3.lean` | Section 4: Table 3 and Corollary 18 | `aStar_three`..`aStar_ten`, `cBase_three`..`cBase_ten`, `table3_aStar_cBase`, `minPreimage_ten_eq_append` |
| `SmallBaseHeights.lean` | Section 4: Table 2 and Remark on $b \in \{2, 3\}$ | `table2_base2`..`table2_base10`, `table2_smallbaseheights`, `minElated_eq_minHappy_two`, `minElated_eq_minHappy_three`, `minElated_eq_minHappy_of_two_or_three` |
| `Base10Tables.lean` | Section 5: Table 4, Table 5, and Lemma 19 | `minElated_ten_0`..`minElated_ten_12`, `table4_minElated_ten`, `minPreimage_ten_487`..`minPreimage_ten_731`, `table5_minPreimage`, `isBasic_height_12_lt_iff` |
| `Base10DigitRemark.lean` | Section 5: Remark on non-leading non-9 digits of $\varepsilon_k$ | `minElated_ten_nonLeadingNonTopCount_lt_eight`, `minElated_ten_nonLeadingNonNine_six_or_seven` |
| `Base10HeightTools.lean` | Section 5: digit-equivalence, tail-permutation, and divisibility-by-8/9 tools | `exists_basic_digitEquiv_of_lt`, `not_dvd_nine_of_digitEquiv`, `digits_eq_of_perm_eight_nine_dvd_eight`, `eq_replicate_nine_append_888_of_perm_dvd_eight`, `eq_of_digitEquiv_four_prefix_nine_tail` |
| `Base10Height13_14.lean` | Section 5: Theorems 20 and 21 | `isBasic_height_13_lt_iff`, `minElated_ten_13`, `height13`, `n14`, `dvd_eight_n14_num`, `dvd_81_n14_num`, `n14_exact`, `isBasic_height_14_lt_iff`, `minElated_ten_14`, `height14` |
| `Base10Height15_16.lean` | Section 5: Theorems 22 and 23 | `n15`, `dvd_seven_minElated_ten_14`, `dvd_81_n15_num`, `n15_exact`, `isBasic_height_15_lt_iff`, `minElated_ten_15`, `height15`, `n16`, `dvd_nine_minElated_ten_15`, `dvd_81_n16_num`, `n16_exact`, `minElated_ten_16`, `height16` |
