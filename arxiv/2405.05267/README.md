# $v$-Palindromes: An Analogy to the Palindromes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chris Bispels, Muhammet Boran, Steven J. Miller, Eliel Sosis, and Daniel
Tsai, *$v$-Palindromes: An Analogy to the Palindromes* (`arXiv:2405.05267v1`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *$v$-Palindromes: An Analogy to the Palindromes*
- **Author(s)**: Chris Bispels, Muhammet Boran, Steven J. Miller, Eliel Sosis, Daniel Tsai
- **Copyright**: Copyright © 2024 Chris Bispels, Muhammet Boran, Steven J. Miller, Eliel Sosis,
  Daniel Tsai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.05267 (`arXiv:2405.05267v1`); arXiv math.HO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, conjectures (as `Prop` predicates), numerical
examples, the $377$-term base-$10$ non-$v$-palindrome run $[199, 575]$, and all $18$ rows of
Table 1 ($\min(\mathbb{V}_b)$ for $2 \le b \le 19$) from `arXiv:2405.05267v1` are formalized and
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and no additional axioms.

All declarations live in `namespace Papers.arxiv_2405_05267`, exported through
`Papers/arxiv_2405_05267.lean`.

## Section-to-Module Map

| Paper section | Source reference | Module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction & Definitions) | `main.tex` | `Papers/arxiv_2405_05267/Defs.lean` | `digitReverse`, `lt_of_mul_eq_digitReverse`, `factorizationSum`, `factorizationSum_isAdditive`, `IsVPalindrome`, `vPalindromes`, `digitReverse_eq_self_iff_isBasePalindrome`, `isVPalindrome_section_one_examples`, `repeatConcat` |
| Section 2 (Base-10 $v$-palindromes) | `main.tex` | `Papers/arxiv_2405_05267/PrimeBases.lean` | `eighteen_mul_palindrome_mem_vPalindromes_ten`, `eighteen_mul_repunit_mem_vPalindromes_ten`, `repeatConcat_eighteen_mem_vPalindromes_ten`, `eighteen_mul_pow_add_one_mem_vPalindromes_ten` |
| Section 3 (General-base periodicity & infinitude) | `main.tex` | `Papers/arxiv_2405_05267/Periodic.lean` | `exists_period_repeatConcat_mem_vPalindromes`, `minRepeatPeriod`, `minRepeatConcat`, `repeatIndicator`, `assocPeriodicFn`, `assocPeriodicFn_unique`, `divIndicator`, `assocPeriodicFn_eq_sum_divIndicator`, `minRepeatPeriod_and_minRepeatConcat_of_sum_divIndicator`, `infinite_vPalindromes_of_nonempty` |
| Section 4 (Bases $p+1$ and $p^2+1$) | `main.tex` | `Papers/arxiv_2405_05267/PrimeBases.lean` | `digitReverse_succ_two_mul`, `factorizationSum_two_mul_prime_eq_sq`, `two_mul_prime_mem_vPalindromes_succ`, `repeatConcat_two_mul_prime_mem_vPalindromes_iff`, `ofDigits_one_replicate_sub_one`, `ofDigits_sub_one_replicate_one`, `two_mul_prime_mul_repunit_mem_vPalindromes_succ`, `two_mul_sq_mul_palindrome_mem_vPalindromes_sq_add_one`, `two_mul_sq_mem_vPalindromes_sq_add_one`, `repeatConcat_two_mul_sq_mem_vPalindromes_sq_add_one`, `two_mul_sq_mul_repunit_mem_vPalindromes_sq_add_one` |
| Section 5 (Infinitely many bases) | `main.tex` | `Papers/arxiv_2405_05267/InfiniteBases.lean` | `factorizationSum_five_eq_six`, `factorizationSum_five_mul_eq_six_mul`, `IsPermissibleTriple`, `two_digit_mem_vPalindromes_of_isPermissibleTriple`, `existsUnique_rat_system`, `minPermissibleMultiplier`, `permissibleMultiplierSet`, `isPermissibleTriple_iff_mem_permissibleMultiplierSet`, `exists_isPermissibleTriple_of_coprime_sq_sub_one`, `minPermissibleMultiplier_thirty_mul`, `isPermissibleTriple_thirty_mul`, `two_digit_thirty_mul_mem_vPalindromes`, `nonempty_vPalindromes_of_mod_330`, `infinite_bases_nonempty_vPalindromes`, `ncard_bases_nonempty_vPalindromes_ge` |
| Section 6 (Further problems & Table 1) | `main.tex` (`\label{sec:further}`, `\label{conj:1}`–`\label{conj:3}`) | `Papers/arxiv_2405_05267/InfiniteBases.lean` | `NoPrimeBaseTenVPalindromeConjecture`, `InfiniteSquarefreeBaseTenVPalindromesConjecture`, `UniqueFactorizationSumReverseBaseTenConjecture`, `forty_nine_eq_factorizationSum_digitReverse`, `not_mem_vPalindromes_ten_Icc_199_575`, `factorizationSum_five_six_eight_nine`, `factorizationSum_seven_ten_twelve_eighteen`, `minVPalindrome`, `table_one_minVPalindromes` |
